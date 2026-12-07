import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUser.Syscalls

theorem wait_live (k : KernelData) (gate child : Tid) (task : Task) (entry : SyscallEntry)
    (proc : Process) (address usage : BitVec 64)
    (current : k.current = some gate) (found : k.task? gate = some task)
    (call : task.phase = .syscall entry) (group : k.process? child.toProcessId = some proc)
    (parent : proc.parentThread = some gate) (live : proc.exitStatus = none)
    (rest : List Answer) (cpu : CpuInfo) (growth : Option (List (AddressSpaceId × Nat)) := none) :
    (Wait4.resume (.pid child) address usage).run ⟨k, rest, [], growth, cpu⟩ =
      .ok (.blocked, ⟨k.setTask gate {task with phase := .blocked entry (.child (.pid child) address usage)},
        rest, [], growth, cpu⟩) := by
  have active : k.currentTask? = some task := by simp [KernelData.currentTask?, current, found]
  have owner : k.parentProcess? proc = some task.process := by
    simp [KernelData.parentProcess?, parent, found]
  unfold Wait4.resume
  conv => lhs; arg 1; whnf
  simp [getCurrentTask, active, group, owner, live, block, getSyscallEntry, call, modifyCurrentTask,
    getCurrent, current, modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, StateT.run, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]

theorem wait4_live (k : KernelData) (gate : Tid) (raw : RawArguments) (task : Task)
    (entry : SyscallEntry) (proc : Process) (options : raw.arg3.setWidth 32 = 0)
    (positive : 0 < (raw.arg1.setWidth 32).toInt)
    (current : k.current = some gate) (found : k.task? gate = some task)
    (call : task.phase = .syscall entry)
    (group : k.process? ⟨(raw.arg1.setWidth 32).toNat⟩ = some proc)
    (parent : proc.parentThread = some gate) (live : proc.exitStatus = none)
    (rest : List Answer) (cpu : CpuInfo) (growth : Option (List (AddressSpaceId × Nat)) := none) :
    let child : Tid := ⟨(raw.arg1.setWidth 32).toNat⟩
    (Wait4.execute raw).run ⟨k, rest, [], growth, cpu⟩ =
      .ok (.blocked, ⟨k.setTask gate {task with phase := .blocked entry (.child (.pid child) raw.arg2 raw.arg4)},
        rest, [], growth, cpu⟩) := by
  intro child
  have normal : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := by
    intro eq
    rw [eq] at positive
    exact (by decide : ¬ 0 < (BitVec.intMin 32).toInt) positive
  have different : (raw.arg1.setWidth 32).toInt ≠ -1 := by omega
  have reduce : Wait4.execute raw = Wait4.resume (.pid child) raw.arg2 raw.arg4 := by
    unfold Wait4.execute
    simp only [options, Bool.false_eq_true, ite_false,
      beq_eq_false_iff_ne.mpr normal, beq_eq_false_iff_ne.mpr different, positive, ite_true,
      pure_bind]
    rfl
  rw [reduce]
  exact wait_live k gate child task entry proc _ _ current found call group parent live rest cpu growth

theorem reap_resources (k : KernelData) (child : ProcessId) :
    let next := k.reapProcess child
    next.spaces = k.spaces ∧ next.backing = k.backing ∧ next.fileTables = k.fileTables ∧
      next.openFiles = k.openFiles ∧ next.fileSystem = k.fileSystem ∧ next.pipes = k.pipes ∧
      next.fsContexts = k.fsContexts := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LinuxUserProofs.TwoProcessFrame
