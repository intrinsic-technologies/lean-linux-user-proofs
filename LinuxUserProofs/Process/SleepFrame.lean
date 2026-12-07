import LinuxUserProofs.Step.Tasks
import LinuxUserProofs.VM.ExitRelease
import LinuxUserProofs.VM.GrowingStacks
import LinuxUserProofs.VM.KvmRelease

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUser.Syscalls

private theorem setReleased_same (context : Context) (kernel : KernelData)
    (same : kernel.sockets = context.kernel.sockets) :
    setReleased kernel context = .ok ((), {context with kernel}) :=
  VM.setReleased_sameSockets _ _ same

theorem sleep_expired (k : KernelData) (sleep : Sleep) (sec ns : Nat) (time : TimeState)
    (range : sec < 2^64)
    (observed : k.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (reached : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (rest : List Answer) (log : List Event) (growth : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (Time.Nanosleep.resume sleep).run ⟨k, .value sec :: .value ns :: rest, log, growth, cpu⟩ =
      .ok (.returns 0, ⟨{k with time}, rest, log, growth, cpu⟩) := by
  let ctx : Context := ⟨k, .value sec :: .value ns :: rest, log, growth, cpu⟩
  let last : Context := ⟨{k with time}, rest, log, growth, cpu⟩
  let sample : TimeSpec := ⟨BitVec.ofNat 64 sec, ns⟩
  have atDeadline : Time.readAtOrAfter sleep.deadline ctx = .ok (sample, last) := by
    simp [Time.readAtOrAfter, Time.readTime, readAnswer, setTime, modifyKernel, setKernel, bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
      pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      Except.bind, Except.pure, observed, Nat.not_le_of_gt range, Int.not_lt.mpr reached, ctx, last, sample]
  change (((fun _ : TimeSpec => ()) <$> Time.readAtOrAfter sleep.deadline >>= fun _ =>
    pure (Outcome.returns 0)) : SysM Outcome).run ctx = .ok (_, last)
  rw [StateT.run_bind, StateT.run_map, show (Time.readAtOrAfter sleep.deadline).run ctx = _ from atDeadline]
  rfl

def sleepCaller (k : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) : KernelData :=
  ({k with current := some tid} : KernelData).setTask tid {task with phase := .syscall entry}

def afterSleep (k : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) (time : TimeState) : KernelData :=
  let observed := {sleepCaller k tid task entry with time}
  {observed.setTask tid {task with phase := .parked (entry.complete 0)} with current := k.current}

theorem resume_sleep_body (k : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry)
    (sleep : Sleep) (sec ns : Nat) (time : TimeState)
    (found : k.task? tid = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (other : k.current ≠ some tid) (range : sec < 2^64)
    (observed : k.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (reached : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (rest : List Answer) (log : List Event) (growth : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (resumeStep tid).run ⟨k, .value sec :: .value ns :: rest, log, growth, cpu⟩ =
      .ok (0, ⟨afterSleep k tid task entry time, rest, log, growth, cpu⟩) := by
  let calling := sleepCaller k tid task entry
  let sampled := {calling with time}
  let mid : Context := ⟨sampled, rest, log, growth, cpu⟩
  have tick := sleep_expired calling sleep sec ns time range observed reached rest log growth cpu
  change Time.Nanosleep.resume sleep ⟨calling, .value sec :: .value ns :: rest, log, growth, cpu⟩ =
    .ok (.returns 0, mid) at tick
  have temporary : ({k with current := some tid}.setTask tid {task with phase := .syscall entry}) = calling := rfl
  have normal : Errno.restartCode? 0#64 = none := by decide
  simp [resumeStep, found, blocked, other, waitOperations, setKernel, getCurrentTask,
    getCurrent, modifyCurrentTask, modifyKernel, Wait.releaseOrder, Wait.references,
    readIfNext, peekAnswer?, pure, StateT.pure, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run, Except.bind, Except.pure, tick, temporary]
  rw [normal]
  simp [afterSleep, mid, sampled, calling, sleepCaller, KernelData.setTask,
    KernelData.currentTask?, KernelData.task?, StateT.bind, StateT.get, StateT.modifyGet, StateT.pure]
  rw [setReleased_same] <;> rfl

theorem afterSleep_other_task (k : KernelData) (tid other : Tid) (task : Task) (entry : SyscallEntry)
    (time : TimeState) (diff : tid ≠ other) : (afterSleep k tid task entry time).task? other = k.task? other := by
  change (KernelData.setTask _ tid _).task? other = _
  rw [task?_setTask, ite_eq_right diff]
  change (KernelData.setTask _ tid _).task? other = _
  rw [task?_setTask, ite_eq_right diff]
  rfl

private theorem resume_return_result (k final : KernelData) (tid : Tid) (task done : Task)
    (answers : List Answer) (cpu : CpuInfo) (found : k.task? tid = some task)
    (body : (resumeStep tid).run ⟨k, answers, [], some [], cpu⟩ = .ok (0, ⟨final, [], [], some [], cpu⟩))
    (updated : final.task? tid = some done) (finished : (done.phase matches .blocked _ _) = false)
    (noDriver : VM.NoKvm final) :
    Syscalls.run k answers (resume tid) cpu = .ok ⟨.returns 0, final, []⟩ := by
  let ctx : Context := ⟨k, answers, [], some [], cpu⟩
  let last : Context := ⟨final, [], [], some [], cpu⟩
  change resumeStep tid ⟨k, answers, [], some [], cpu⟩ = .ok (0, last) at body
  have release := VM.releaseUnheld_run_of_allKvmReferenced task.space last noDriver.allKvmReferenced
  have wrapped : (withDriverReleaseOnCompletion tid (resumeStep tid)).run ctx = .ok (0, last) := by
    simp [withDriverReleaseOnCompletion, ctx, found, body, show last.kernel = final from rfl, updated,
      Driver.releaseUnheld, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure]
    cases hp : done.phase <;> simp_all [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
  have whole := VM.growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ last 0 wrapped
  have action : resume tid ⟨k, answers, [], none, cpu⟩ = .ok (0, ⟨final, [], [], none, cpu⟩) := whole
  simp [Syscalls.run, runOutcome, StateT.run, Functor.map, StateT.map, action, bind, Except.bind, pure, Except.pure]

theorem resume_sleep_result (k : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry)
    (sleep : Sleep) (sec ns : Nat) (time : TimeState) (cpu : CpuInfo)
    (found : k.task? tid = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (other : k.current ≠ some tid) (range : sec < 2^64)
    (observed : k.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (reached : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (noKvm : VM.NoKvm k) :
    Syscalls.run k [.value sec, .value ns] (resume tid) cpu =
      .ok ⟨.returns 0, afterSleep k tid task entry time, []⟩ := by
  let ctx : Context := ⟨k, [.value sec, .value ns], [], some [], cpu⟩
  let final := afterSleep k tid task entry time
  let last : Context := ⟨final, [], [], some [], cpu⟩
  have body : resumeStep tid ctx = .ok (0, last) :=
    resume_sleep_body k tid task entry sleep sec ns time found blocked other range observed reached [] [] _ cpu
  have parked : final.task? tid = some {task with phase := .parked (entry.complete 0)} := by
    change (KernelData.setTask _ tid _).task? tid = _
    simp [task?_setTask]
  have noDriver : VM.NoKvm final := ⟨noKvm.files, noKvm.vms⟩
  exact resume_return_result k final tid task _ _ cpu found body parked rfl noDriver

private theorem accepted_else {c : Prop} [Decidable c] {out : Step.Result} {s : KernelState} {es : List Event}
    (ok : (if c then Step.Result.reject else out) = .next s es) : out = .next s es := by
  split at ok <;> first | contradiction | exact ok

theorem sleep_resume_frame {p : Machine.Platform} {s u : KernelState} {tid : Tid} {task : Task}
    {entry : SyscallEntry} {sleep : Sleep} {sec ns : Nat} {time : TimeState} {events}
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (other : s.external.current ≠ some tid) (range : sec < 2^64)
    (observed : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (reached : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (noKvm : VM.NoKvm s.external)
    (step : Engine.step p s (.resume tid [.value sec, .value ns]) = .next u events) :
    u = {s with external := afterSleep s.external tid task entry time} ∧ events = [] := by
  have ran := resume_sleep_result s.external tid task entry sleep sec ns time (Engine.cpuInfo p)
    found blocked other range observed reached noKvm
  simp only [Engine.step] at step
  have ok := accepted_else (accepted_else (accepted_else step))
  simp only [ran, Rseq.guardTransition] at ok
  split at ok <;> first | contradiction | exact Step.Result.next.inj ok.symm

def afterSleepInterrupt (k : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) : KernelData :=
  { (sleepCaller k tid task entry).setTask tid {task with phase := .interrupted entry .ERESTARTNOHAND} with
    current := k.current }

theorem afterSleepInterrupt_other_task (k : KernelData) (tid other : Tid) (task : Task)
    (entry : SyscallEntry) (diff : tid ≠ other) :
    (afterSleepInterrupt k tid task entry).task? other = k.task? other := by
  change (KernelData.setTask _ tid _).task? other = _
  rw [task?_setTask, ite_eq_right diff]
  change (KernelData.setTask _ tid _).task? other = _
  rw [task?_setTask, ite_eq_right diff]
  rfl

theorem interrupted_sleep_result (k : KernelData) (tid : Tid) (t : Task) (entry : SyscallEntry)
    (sleep : Sleep) (cpu : CpuInfo) (found : k.task? tid = some t)
    (blocked : t.phase = .blocked entry (.sleep sleep)) (other : k.current ≠ some tid)
    (signal : t.signalPending = true) (absolute : sleep.remainder = none) (noKvm : VM.NoKvm k) :
    Syscalls.run k [.interrupt] (resume tid) cpu = .ok ⟨.returns 0, afterSleepInterrupt k tid t entry, []⟩ := by
  let final := afterSleepInterrupt k tid t entry
  let done := {t with phase := Task.Phase.interrupted entry .ERESTARTNOHAND}
  have restart : Errno.restartCode? Errno.ERESTARTNOHAND.result = some .ERESTARTNOHAND := by decide
  have finished : final.task? tid = some done := by
    change (KernelData.setTask _ tid _).task? tid = _
    simp [task?_setTask, done]
  apply resume_return_result k final tid t done [.interrupt] cpu found _ finished rfl ⟨noKvm.files, noKvm.vms⟩
  have different : Errno.ERESTARTNOHAND.result ≠ Errno.ERESTART_RESTARTBLOCK.result := by decide
  simp [resumeStep, found, blocked, other, signal, absolute, different, waitOperations, Time.Nanosleep.interrupt,
    setKernel, getCurrentTask, getCurrent, KernelData.currentTask?, task?_setTask,
    modifyCurrentTask, modifyKernel, restart, Wait.releaseOrder, Wait.references,
    readIfNext, peekAnswer?, pure, StateT.pure, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, Except.bind,
    Except.pure, readAnswer, set, MonadStateOf.set, StateT.set, discard, Functor.mapConst, StateT.map,
    final, afterSleepInterrupt, sleepCaller]
  rw [setReleased_same] <;> rfl

theorem sleep_interrupt_frame {p : Machine.Platform} {s u : KernelState} {tid : Tid} {t : Task}
    {entry : SyscallEntry} {sleep : Sleep} {events} (found : s.external.task? tid = some t)
    (blocked : t.phase = .blocked entry (.sleep sleep)) (other : s.external.current ≠ some tid)
    (signal : t.signalPending = true) (absolute : sleep.remainder = none) (noKvm : VM.NoKvm s.external)
    (step : Engine.step p s (.resume tid [.interrupt]) = .next u events) :
    u = {s with external := afterSleepInterrupt s.external tid t entry} ∧ events = [] := by
  have ran := interrupted_sleep_result s.external tid t entry sleep (Engine.cpuInfo p) found blocked other signal absolute noKvm
  simp only [Engine.step] at step
  have ok := accepted_else (accepted_else (accepted_else step))
  simp only [ran, Rseq.guardTransition] at ok
  split at ok <;> first | contradiction | exact Step.Result.next.inj ok.symm

end LinuxUserProofs.TwoProcessFrame
