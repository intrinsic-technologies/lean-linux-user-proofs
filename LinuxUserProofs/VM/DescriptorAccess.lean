import LinuxUser.Syscalls.Files.Descriptor

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

theorem descriptorContext_run (k : KernelData) (table : FileTable) (descriptor : DescriptorNumber)
    (entry : DescriptorEntry) (file : OpenFile) (context : Context)
    (entryFound : table.descriptors.get? descriptor = some entry)
    (openFound : k.openFiles.openFiles.get? entry.openFileId = some file) :
    (descriptorContext? k table descriptor).run context =
      pure (some ⟨descriptor, entry, file, entryFound, openFound⟩, context) := by
  unfold descriptorContext?
  split
  · next none => rw [entryFound] at none; cases none
  · next entry' found =>
    have same : entry' = entry := Option.some.inj (found.symm.trans entryFound)
    subst same
    split
    · next none => rw [openFound] at none; cases none
    · next file' found' =>
      have same : file' = file := Option.some.inj (found'.symm.trans openFound)
      subst same
      rfl

theorem checkUserAccessFor_run (task : Task) (access : AddressSpace.Access) (address count : Nat)
    (context : Context) (space : AddressSpace)
    (found : context.kernel.space? task.space = some space)
    (full : space.accessiblePrefix context.kernel.backing access address count = count) :
    (checkUserAccessFor task access address count).run context = .ok ((), context) := by
  have stops : context.kernel.pastEndStop? task.space access address count = none := by
    simp [KernelData.pastEndStop?, found, full, guard]
  have body : checkUserAccessFor task access address count = (do
      if ((← get).kernel.pastEndStop? task.space access address count).isSome then
        throw (.gap KernelData.pastEndGapReason)
      let context ← get
      let kernel := context.kernel
      let some space := kernel.space? task.space | return
      if space.accessiblePrefix kernel.backing access address count == count then return
      let .grows start count _ _ := StackGrowth.accessOutcome kernel task.space
          ((kernel.limits? task).getD {}) access address count
        | return
      let some failed := context.failedGrowths | throw (.gap StackGrowth.copyGapReason)
      let stack := (task.space, start + count)
      if failed.contains stack then return
      if ← readSucceedsOr Errno.EFAULT then
        throw (.input (.grewStack task.space.val start count (← get).answers.length))
      modify fun context => { context with failedGrowths := some (stack :: failed) } : SysM Unit) :=
    rfl
  rw [body]
  simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, stops, found,
    full, pure, StateT.pure, Except.pure, Except.bind]

theorem checkUserAccess_run (k : KernelData) (space : AddressSpace) (access : AddressSpace.Access)
    (address count : Nat) (answers : List Answer) (selected : k.currentSpace? = some space)
    (full : space.accessiblePrefix k.backing access address count = count) :
    (checkUserAccess access address count).run ⟨k, answers, [], growths, cpu⟩ =
      .ok ((), ⟨k, answers, [], growths, cpu⟩) := by
  cases taskFound : k.currentTask? with
  | none => simp [KernelData.currentSpace?, taskFound] at selected
  | some task =>
    have found : k.space? task.space = some space := by
      simpa [KernelData.currentSpace?, taskFound] using selected
    have ran :=
      checkUserAccessFor_run task access address count ⟨k, answers, [], growths, cpu⟩ space found
        full
    simp only [StateT.run] at ran
    simp [checkUserAccess, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, taskFound, ran, pure, Except.pure, Except.bind]

end LinuxUserProofs.VM
