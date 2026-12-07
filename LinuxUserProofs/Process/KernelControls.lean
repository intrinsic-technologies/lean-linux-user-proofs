import LinuxUserProofs.VM.Reply
import LinuxUserProofs.Process.ProfileControls

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine

private theorem checked_cpu {p : Machine.Platform} {s u : KernelState} {log}
    (body : Syscalls.SysM (BitVec 64)) (answers : List Syscalls.Answer)
    (accepted : (match Syscalls.run s.external answers body (Engine.cpuInfo p) with
      | .error stop => Step.Result.ofStop .unsupportedForm stop
      | .ok result => Rseq.guardTransition s.external result.kernel fun () =>
          .next {s with external := result.kernel} result.events) = .next u log) :
    u = {s with external := u.external} := by
  split at accepted
  · rename_i stop _
    cases stop <;> contradiction
  · unfold Rseq.guardTransition at accepted
    split at accepted
    · cases accepted; rfl
    · contradiction

private theorem unguard {s : KernelState} {events : List Event} {d : Bool} {r : Step.Result}
    (h : (if d then Step.Result.reject else r) = .next s events) : r = .next s events := by
  cases d with
  | false => exact h
  | true => contradiction

theorem resume_cpu {p : Machine.Platform} {s u : KernelState} {t ans log}
    (accepted : Engine.step p s (.resume t ans) = .next u log) :
    u = {s with external := u.external} := by
  change (if _ then Step.Result.reject else if _ then .reject else if _ then .reject else _) = _ at accepted
  exact checked_cpu (p := p) (Syscalls.resume t) ans (unguard (unguard (unguard accepted)))

theorem trigger_cpu {p : Machine.Platform} {s u : KernelState} {id ans log}
    (accepted : Engine.step p s (.trigger id ans) = .next u log) :
    u = {s with external := u.external} := by
  simp only [Engine.step] at accepted
  split at accepted <;> try contradiction
  exact checked_cpu (p := p) (Syscalls.trigger id) ans accepted

theorem network_cpu {p : Machine.Platform} {s u : KernelState} {id event log}
    (accepted : Engine.step p s (.network id event) = .next u log) :
    u = {s with external := u.external} := by
  simp only [Engine.step] at accepted
  split at accepted <;> try contradiction
  exact checked_cpu (p := p) (Syscalls.network id event) [] accepted

theorem reapExternal_cpu {p : Machine.Platform} {s u : KernelState} {pid log}
    (accepted : Engine.step p s (.reapExternal pid) = .next u log) :
    u = {s with external := u.external} := by
  simp only [Engine.step] at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  cases accepted; rfl

private theorem onUserReturn_cpu {s u : KernelState} {tid events log}
    (step : Rseq.onUserReturn tid (.next s events) = .next u log) :
    u = {s with external := u.external} := by
  cases result : Rseq.refreshIfNotified s.external tid with
  | error stop =>
    simp only [Rseq.onUserReturn,result] at step
    cases stop <;> contradiction
  | ok k =>
    simp only [Rseq.onUserReturn,result] at step
    cases step; rfl

theorem quiet_delivery_controls {p : Machine.Platform} {s u : KernelState} {t task es log interrupted growths}
    (found : s.external.task? t = some task) (quiet : task.signalPending = false)
    (accepted : Engine.deliverSignals p s t es interrupted growths = .next u log)
    (template : ThreadContext) : HostControls template u s := by
  simp only [Engine.deliverSignals,found,quiet,Bool.false_eq_true,ite_false] at accepted
  have finish {a : KernelState} (result : Rseq.onUserReturn t (.next a es) = .next u log)
      (base : HostControls template a s) : HostControls template u s := by
    have eq := onUserReturn_cpu result
    have frame := congrArg (fun m : KernelState => Generated.norm (attemptState (template.installUser m) [])) eq
    exact Eq.trans frame base
  have installed (c : ThreadContext) (ip : BitVec 64) :
      HostControls template {c.install s with Next_IP := ip} s := rfl
  cases interrupted with
  | none => exact finish (a := s) accepted rfl
  | some pair =>
    obtain ⟨num,code⟩ := pair
    apply finish (a := Engine.settleInterrupted s num code none) accepted
    unfold Engine.settleInterrupted
    exact installed _ _

theorem returning_controls {p : Machine.Platform} {s u : KernelState} {t k value es log}
    (caller : KernelData.PendingSyscall k t) (pending : k.pendingSyscall? t = some caller)
    (quiet : caller.task.signalPending = false)
    (accepted : Engine.completeSyscall p s t ⟨.returns value,k,es⟩ = .next u log)
    (template : ThreadContext) : HostControls template u s := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,pending] at accepted
  split at accepted <;> try contradiction
  split at accepted
  · exact (LinuxUserProofs.VM.gap_ite_ne_next accepted).elim
  let resumed := Engine.resumeSyscall {s with external := k} caller (Engine.returnFromSyscall caller.entry value)
  have found : resumed.external.task? t = some {caller.task with phase := .user} := by
    simp only [resumed,Engine.resumeSyscall,task?_setTask,ite_true]
  have h := quiet_delivery_controls (s := resumed) found quiet accepted template
  exact h

def QuietCompletion (tid : Tid) (r : Syscalls.Result) : Prop :=
  match r.outcome with
  | .returns _ => ∀ caller : KernelData.PendingSyscall r.kernel tid,
      r.kernel.pendingSyscall? tid = some caller → caller.task.signalPending = false
  | .executes _ _ => ∀ task, r.kernel.currentTask? = some task → task.signalPending = false
  | .blocked | .exits => True
  | .restores _ _ => False

theorem completion_controls {p : Machine.Platform} {s u : KernelState} {tid log}
    {result : Syscalls.Result} (quiet : QuietCompletion tid result)
    (accepted : Engine.completeSyscall p s tid result = .next u log)
    (template : ThreadContext) : HostControls template u s := by
  obtain ⟨outcome,k,events⟩ := result
  cases outcome with
  | returns value =>
    cases pending : k.pendingSyscall? tid with
    | none =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,pending] at accepted
      split at accepted <;> try contradiction
      split at accepted
      · exact (LinuxUserProofs.VM.gap_ite_ne_next accepted).elim
      · contradiction
    | some caller => exact returning_controls caller pending (quiet caller pending) accepted template
  | restores => exact False.elim quiet
  | blocked | exits =>
    simp only [Engine.completeSyscall,Rseq.guardTransition] at accepted
    repeat' first | contradiction | cases accepted; rfl | split at accepted
  | executes entry stack =>
    simp only [Engine.completeSyscall,Rseq.guardTransition] at accepted
    split at accepted <;> try contradiction
    cases cur : k.current <;> simp only [cur] at accepted <;> try contradiction
    rename_i selected
    cases current : k.currentTask? <;> simp only [current] at accepted <;> try contradiction
    rename_i task
    cases old : s.external.task? tid <;> simp only [old] at accepted <;> try contradiction
    split at accepted <;> try contradiction
    have found : k.task? selected = some task := by
      simpa only [KernelData.currentTask?,cur,Option.bind_some] using current
    let fresh := (Loader.startThread p entry stack).installUser {s with external := k}
    have h := quiet_delivery_controls (s := fresh) found (quiet task current) accepted template
    exact h

theorem reply_controls {p : Machine.Platform} {s u : KernelState} {tid answers log}
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (allow : Engine.seccompVerdict s.external call = .allow)
    (quiet : ∀ result, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo p) = .ok result → QuietCompletion tid result)
    (accepted : Engine.step p s (.reply answers) = .next u log)
    (template : ThreadContext) : HostControls template u s := by
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
    pending,Engine.replySyscall,allow] at accepted
  cases run : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo p) with
  | error stop =>
    rw [run] at accepted
    cases stop <;> contradiction
  | ok result =>
    rw [run] at accepted
    exact completion_controls (quiet result run) accepted template

end LinuxUserProofs.EngineProjection
