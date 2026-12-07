import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser

theorem notify_gate (k : KernelData) {pid : ProcessId} {child parent : Process}
    {owner : Tid} {gate : Task} (group : k.process? pid = some child)
    (parentTid : child.parentThread = some owner) (recipient : k.task? owner = some gate)
    (parentGroup : k.process? gate.process = some parent)
    (defaultAction : parent.action Signal.SIGCHLD = {})
    (unblocked : Signal.member gate.blockedSignals Signal.SIGCHLD = false) :
    k.prepareParentNotification pid = .ok (k, false) := by
  have ignored : ({} : Signal.Action).ignores Signal.SIGCHLD = true := by decide
  have notIgn : (0 : BitVec 64) ≠ Signal.SIG_IGN := by decide
  cases parent.groupExit.isSome <;> cases parent.sharedPending.any (·.number == Signal.SIGCHLD) <;>
    simp_all [KernelData.prepareParentNotification, pure, Except.pure]

theorem notify_external (k : KernelData) {pid : ProcessId} {child : Process}
    (group : k.process? pid = some child) (external : child.parentThread = none)
    (known : child.externalParent.isSome = true) :
    k.prepareParentNotification pid = .ok (k, false) := by
  cases hp : child.externalParent with
  | none => simp [hp] at known
  | some parent => simp [KernelData.prepareParentNotification, group, external, hp, pure, Except.pure]

theorem publish_exit (k : KernelData) (pid : ProcessId) (status reported : ExitStatus)
    (quiet : (k.modifyProcess pid fun p => {p with groupExit := some status, leaderExitStatus := some reported}).prepareParentNotification pid = .ok
        (k.modifyProcess pid fun p => {p with groupExit := some status, leaderExitStatus := some reported}, false)) :
    k.finishProcess pid status reported = .ok
      (k.modifyProcess pid fun p => {p with groupExit := some status, leaderExitStatus := some reported},
       [.exit pid status]) := by
  simp [KernelData.finishProcess, quiet, bind, Except.bind, pure, Except.pure]

end LinuxUserProofs.TwoProcessFrame
