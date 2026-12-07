import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUser.Syscalls

def killedChild (k : KernelData) (tid : Tid) (g : Process) : KernelData :=
  let woken := k.modifyTask tid fun t => { t with sharedSignalWake := true }
  let queued := woken.modifyProcess tid.toProcessId fun p =>
    { p with sharedPending := g.sharedPending ++ [Signal.Info.unqueued Signal.SIGKILL] }
  queued.modifyProcess tid.toProcessId fun p => { p with groupExit := some (.killed Signal.SIGKILL false) }

private theorem wake_child (k : KernelData) (tid : Tid) (task : Task) (proc : Process)
    (found : k.task? tid = some task) (group : k.process? tid.toProcessId = some proc)
    (leader : task.process = tid.toProcessId) (live : task.exitWork = none)
    (unblocked : Signal.member task.blockedSignals Signal.SIGKILL = false) :
    k.wakeForSignal tid.toProcessId tid Signal.SIGKILL =
      (k.modifyTask tid (fun t => { t with sharedSignalWake := true }), some tid) := by
  simp [KernelData.wakeForSignal, KernelData.wantsSignal, group, found, leader, live, unblocked]

theorem kill_live (k : KernelData) (raw : RawArguments) (tid : Tid) (sender task : Task) (proc : Process)
    (pid : (raw.arg1.setWidth 32).toNat = tid.val)
    (positive : 0 < (raw.arg1.setWidth 32).toInt)
    (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (signal : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (active : k.currentTask? = some sender) (cap : sender.credentials.capabilities.kill = true)
    (found : k.task? tid = some task) (group : k.process? tid.toProcessId = some proc)
    (leader : task.process = tid.toProcessId) (other : tid.toProcessId ≠ sender.process)
    (nonInit : tid.toProcessId ≠ .namespaceInit) (alive : task.exitWork = none)
    (unblocked : Signal.member task.blockedSignals Signal.SIGKILL = false)
    (uncommitted : proc.groupExit = none) (unreaped : proc.exitStatus = none)
    (fresh : proc.sharedPending.any (·.number == Signal.SIGKILL) = false)
    (rest : List Answer) (cpu : CpuInfo) :
    (Kill.execute raw).run ⟨k, rest, [], none, cpu⟩ =
      .ok (.returns 0, ⟨killedChild k tid proc, rest, [], none, cpu⟩) := by
  have normal : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := by
    intro eq
    rw [eq] at positive
    exact (by decide : ¬ 0 < (BitVec.intMin 32).toInt) positive
  have who : (⟨(raw.arg1.setWidth 32).toNat⟩ : Tid) = tid := by cases tid; simp_all
  have targetGroup : k.signalGroup? tid = some tid.toProcessId := by
    simp [KernelData.signalGroup?, found, leader]
  have wake := wake_child k tid task proc found group leader alive unblocked
  have notInit : k.unkillable tid.toProcessId = false := by simp [KernelData.unkillable, nonInit]
  have disposition : Signal.defaultAction Signal.SIGKILL = .terminate false := by decide
  simp only [Kill.execute, beq_eq_false_iff_ne.mpr normal, Int.not_le.mpr bounded, decide_false,
    Bool.or_self, Bool.false_eq_true, ite_false, Int.not_le.mpr positive, signal, who]
  simp only [getCurrentTask, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.run, Except.bind, Except.pure, active, targetGroup, group, found,
    Option.map_some]
  simp [killedChild, uncommitted, unreaped, notInit, nonInit, unblocked, disposition,
    SendSignal.action, SendSignal.ignored, SendSignal.discardInitStop, SendSignal.queueEntry,
    fresh, wake, other, Ne.symm other, get, getThe, MonadStateOf.get, pure,
    bind, modifyKernel, setKernel, modify, modifyGet, MonadStateOf.modifyGet]
  simp only [show ¬ Signal.NSIG < Signal.SIGKILL by decide, ite_false]
  split
  · rename_i denied
    change (_ || sender.credentials.capabilities.kill) = false at denied
    simp [cap] at denied
  · simp [show Signal.SIGKILL ≠ 0 by decide, show Signal.SIGKILL ≠ Signal.SIGCONT by decide,
      show Signal.unblockable Signal.SIGKILL = true by decide, Signal.SIG_DFL,
      bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    rfl

theorem killedChild_status (k : KernelData) (tid : Tid) (p : Process)
    (found : k.process? tid.toProcessId = some p) :
    ((killedChild k tid p).process? tid.toProcessId).bind (·.groupExit) = some (.killed Signal.SIGKILL false) := by
  change k.processes[tid.toProcessId]? = some p at found
  simp [killedChild, KernelData.process?, KernelData.modifyProcess, KernelData.modifyTask, found]

theorem killedChild_resources (k : KernelData) (tid : Tid) (p : Process) :
    let next := killedChild k tid p
    next.spaces = k.spaces ∧ next.backing = k.backing ∧ next.fileTables = k.fileTables ∧
      next.openFiles = k.openFiles ∧ next.fileSystem = k.fileSystem ∧ next.pipes = k.pipes ∧
      next.fsContexts = k.fsContexts ∧ next.sockets = k.sockets :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LinuxUserProofs.TwoProcessFrame
