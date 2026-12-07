import LinuxUserProofs.Process.WaitFrame
import LinuxUserProofs.VM.GrowingStacks

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUser.Syscalls

def afterBlock (k : KernelData) (tid : Tid) : KernelData :=
  if k.pendingExecs.contains tid then {k with current := none}
  else {Rseq.scheduleRefreshFor k tid with current := none}

private theorem completed_block {p : Machine.Platform} {s u : KernelState} {tid : Tid} {k : KernelData}
    {task : Task} {entry : SyscallEntry} {wait : Wait} {events log : List Event}
    (current : k.current = some tid) (found : k.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (actual : Engine.completeSyscall p s tid ⟨.blocked, k, events⟩ = .next u log) :
    u = {s with external := afterBlock k tid} ∧ log = events := by
  simp only [Engine.completeSyscall, Rseq.guardTransition] at actual
  split at actual <;> try contradiction
  cases pending : k.pendingExecs.contains tid <;>
    simp only [pending, current, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, Bool.true_and,
      ite_false, ite_true, found, afterBlock] at actual ⊢ <;>
    cases task <;> simp_all

private theorem blocked_wrapper (body : SysM Outcome) {ctx last : Context}
    (ran : body.run ctx = .ok (.blocked, last)) :
    (withDriverReleaseOnReturn body).run ctx = .ok (.blocked, last) := by
  unfold withDriverReleaseOnReturn
  rw [StateT.run_bind, ran]
  rfl

theorem wait4_live_result (k : KernelData) (gate : Tid) (raw : RawArguments) (task : Task)
    (entry : SyscallEntry) (proc : Process) (options : raw.arg3.setWidth 32 = 0)
    (positive : 0 < (raw.arg1.setWidth 32).toInt)
    (current : k.current = some gate) (found : k.task? gate = some task) (call : task.phase = .syscall entry)
    (group : k.process? ⟨(raw.arg1.setWidth 32).toNat⟩ = some proc)
    (parent : proc.parentThread = some gate) (live : proc.exitStatus = none)
    (answers : List Answer) (cpu : CpuInfo) :
    let child : Tid := ⟨(raw.arg1.setWidth 32).toNat⟩
    let next := k.setTask gate {task with phase := .blocked entry (.child (.pid child) raw.arg2 raw.arg4)}
    Syscalls.execute k Wait4.number raw answers cpu =
      if answers.isEmpty then .ok ⟨.blocked, next, []⟩ else .error (.input .extra) := by
  intro child next
  have body := wait4_live k gate raw task entry proc options positive current found call group parent live
    answers cpu (some [])
  have growing := VM.growingStacks_run_ok (Wait4.execute raw) ⟨k, answers, [], none, cpu⟩
    ⟨next, answers, [], some [], cpu⟩ .blocked body
  have wrapped := blocked_wrapper _ growing
  have dispatch : catalog.lookup Wait4.number = some (fun args => growingStacks (Wait4.execute args)) := by rfl
  simp only [Syscalls.execute, dispatch, runOutcome, wrapped]
  cases answers <;> rfl

theorem wait4_block_frame {p : Machine.Platform} {s u : KernelState} {gate : Tid} {t : Task}
    {e : SyscallEntry} {proc : Process} {answers : List Answer} {log : List Event}
    (current : s.external.current = some gate) (found : s.external.task? gate = some t) (phase : t.phase = .syscall e)
    (unfiltered : t.seccompFilters = []) (number : Engine.syscallNumber e.context = Wait4.number)
    (options : (Engine.syscallArguments e.context).arg3.setWidth 32 = 0)
    (positive : 0 < ((Engine.syscallArguments e.context).arg1.setWidth 32).toInt)
    (group : s.external.process? ⟨((Engine.syscallArguments e.context).arg1.setWidth 32).toNat⟩ = some proc)
    (parent : proc.parentThread = some gate) (live : proc.exitStatus = none)
    (actual : Engine.step p s (.reply answers) = .next u log) :
    let args := Engine.syscallArguments e.context
    let child : Tid := ⟨(args.arg1.setWidth 32).toNat⟩
    let k := s.external.setTask gate {t with phase := .blocked e (.child (.pid child) args.arg2 args.arg4)}
    answers = [] ∧ log = [] ∧ u = {s with external := afterBlock k gate} := by
  intro args child k
  obtain ⟨ref, lookup, task, entry⟩ := pendingSyscall?_of current found phase
  have result := wait4_live_result s.external gate args t e proc options positive current found phase group parent live
    answers (Engine.cpuInfo p)
  have verdict : Engine.seccompVerdict s.external ref = .allow := by simp [Engine.seccompVerdict, task, unfiltered]
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, lookup,
    Engine.replySyscall, verdict, entry, number] at actual
  rw [result] at actual
  cases answers with
  | cons _ _ => contradiction
  | nil =>
    have active : k.task? gate = some {t with phase := .blocked e (.child (.pid child) args.arg2 args.arg4)} := by
      simp [k, task?_setTask]
    obtain ⟨state, events⟩ := completed_block (show k.current = some gate from current) active rfl actual
    exact ⟨rfl, events, state⟩

end LinuxUserProofs.TwoProcessFrame
