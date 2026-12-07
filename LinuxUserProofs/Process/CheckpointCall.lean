import LinuxUserProofs.Process.FileMmapPair
import LinuxUserProofs.VM.DescriptorAccess
import LinuxUser.Syscalls

namespace LinuxUserProofs.EngineProjection
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory

theorem mmap_read_toAnswers {cpu : CpuInfo} (kernel : KernelData)
    (arguments : Memory.Mmap.Arguments) {form : Memory.Mmap.Form}
    (choice : Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments form)
    (rest : List Answer) :
    (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments form).run
      { kernel, answers := choice.toAnswers ++ rest, cpu } = .ok (choice, { kernel, answers := rest, cpu }) := by
  cases choice with
  | allocated address =>
    simp [Memory.Mmap.Choice.read, Memory.Mmap.Choice.toAnswers, readAnswer, address.property]
    rfl
  | failed error allowed =>
    cases replaces : arguments.replaces <;>
      simp [Memory.Mmap.Choice.read, Memory.Mmap.Choice.toAnswers, readAnswer, replaces] <;>
      rw [dite_eq_left (by simpa using allowed)] <;> rfl
  | failedAfterUnmap error replaces allowed =>
    simp [Memory.Mmap.Choice.read, Memory.Mmap.Choice.toAnswers, readAnswer, replaces]
    rw [dite_eq_left (by simpa using allowed)]
    rfl

structure MmapRegularSite (k : KernelData) (args : Mmap.Arguments) (file : FileId) where
  task : Task
  table : FileTable
  entry : DescriptorEntry
  description : OpenFile
  metadata : FileMetadata
  size : Nat
  pages : Std.TreeMap Nat BackingStore.PageId
  current : k.currentTask? = some task
  space : k.currentSpace? = some (LinuxUserProofs.Memory.space k)
  files : k.currentFileTable? = some table
  fd : table.descriptors.get? (args.descriptor.toNat % 2^32) = some entry
  opened : k.openFiles.openFiles.get? entry.openFileId = some description
  target : description.target = .file file
  usable : description.hasFlag Files.OpenFlags.O_PATH = false
  stat : k.fileSystem.metadata.get? file = some metadata
  kind : metadata.kind = .regular
  contents : k.fileSystem.contents.get? file = some (.known size pages)
  ordinary : k.fileSystem.mayBeOnHugetlbfs file = false

abbrev MmapRegularSite.source {k args file} (site : MmapRegularSite k args file) : Mmap.Source :=
  .file file site.metadata site.description

abbrev MmapRegularSite.form {k args file} (site : MmapRegularSite k args file) : Mmap.Form :=
  Mmap.Form.ofFile args site.source.waits
    (site.source.preUnmapRefused (LinuxUserProofs.Memory.space k) k.capMmapFloor args)

theorem checkpoint_not_hugetlbfs {fs : FileSystem} {file : FileId} {metadata : FileMetadata}
    (stat : fs.metadata.get? file = some metadata) (tmpfs : metadata.fileSystemType = some .tmpfs) :
    fs.mayBeOnHugetlbfs file = false := by
  have row : fs.metadata[file]? = some metadata := stat
  simp [FileSystem.mayBeOnHugetlbfs, row, tmpfs]

private theorem dispatch_regular {k args file} (site : MmapRegularSite k args file) (c : Context) (atK : c.kernel = k)
    (flags : args.flags = Mmap.Arguments.MAP_PRIVATE) :
    (Mmap.execute args).run c = (Mmap.executeFile args).run c := by
  subst k
  have fixed : args.replaces = false := by simp only [Mmap.Arguments.replaces,Mmap.Arguments.hasFlag,flags]; decide
  have anon : args.hasFlag Mmap.Arguments.MAP_ANONYMOUS = false := by simp only [Mmap.Arguments.hasFlag,flags]; decide
  have ordinary : Mmap.supported args = false := by simp [Mmap.supported,anon]
  have grows : Mmap.growsDownSupported args = false := by simp [Mmap.growsDownSupported,anon]
  simp only [Mmap.execute,getCurrentTask,getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,site.current,site.files,
    fixed,Bool.false_and,Bool.false_eq_true,anon,Bool.not_false,↓reduceIte,pure_bind]
  rw [VM.descriptorContext_run c.kernel site.table _ site.entry site.description c site.fd site.opened]
  simp only [pure_bind,Files.FileOperations.mmapRoute,site.target,ordinary,grows,Bool.not_false,↓reduceIte]

private theorem resolve_regular {k args file} (site : MmapRegularSite k args file) (c : Context) :
    (Mmap.Source.resolve k site.table args).run c = .ok (.file file site.metadata site.description,c) := by
  unfold Mmap.Source.resolve
  rw [StateT.run_bind,VM.descriptorContext_run k site.table _ site.entry site.description c site.fd site.opened]
  simp only [pure_bind,Files.FileOperations.mmapRoute,site.usable,Bool.false_eq_true,↓reduceIte,site.target,site.stat,site.kind,site.contents,StateT.run_pure]
  rfl

def MmapRegularSite.choiceEffect {k args file} (site : MmapRegularSite k args file)
    (choice : Mmap.Choice (LinuxUserProofs.Memory.space k) k.placementFloor args site.form) :
    Except Stop Effect :=
  match Mmap.selectFile k site.task.space (LinuxUserProofs.Memory.space k) args (.file file site.metadata site.description) choice with
  | .error failure => .ok failure
  | .ok (f,address,mayWrite) =>
    match Mmap.chargeGap? k f with
    | some reason => .error (.gap reason)
    | none => .ok (Mmap.installFile k site.task.space args f address mayWrite ⟨0,Nat.zero_le _⟩)

theorem MmapRegularSite.run {k args file} (site : MmapRegularSite k args file)
    (flags : args.flags = Mmap.Arguments.MAP_PRIVATE) (readOnly : args.protection = 1) (offset : args.offset = 0)
    (answers : List Answer) (cpu : CpuInfo) :
    let c : Context := {kernel := k,answers,cpu}
    (Mmap.execute args).run c = (do
      let (choice,next) ← (Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor args site.form).run c
      let eff ← site.choiceEffect choice
      return (eff.value,{next with kernel := eff.kernel})) := by
  intro c
  have supported : Mmap.fileSupported args = true := by
    simp only [Mmap.fileSupported,Mmap.Arguments.mappingType,Mmap.Arguments.hasFlag,flags]; decide
  have aligned : args.offset.toNat % BackingStore.pageSize = 0 := by simp [offset]
  have nx : args.permissions.execute = false := by simp only [Mmap.Arguments.permissions,readOnly]; decide
  have fixed : args.replaces = false := by simp only [Mmap.Arguments.replaces,Mmap.Arguments.hasFlag,flags]; decide
  have sync (f : FileId) : Mmap.syncRefused k f args = false := by
    simp only [Mmap.syncRefused,Mmap.Arguments.hasFlag,flags]; rfl
  have copies : Mmap.populatesCopies args = false := by
    simp only [Mmap.populatesCopies,Mmap.populates,Mmap.Arguments.hasFlag,flags]; rfl
  rw [dispatch_regular site c rfl flags]
  simp only [c,Mmap.executeFile,supported,Bool.not_true,Bool.false_eq_true,↓reduceIte,getCurrentTask,getAddressSpace,
    getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,site.current,site.space,site.files,aligned,bne_self_eq_false,pure_bind]
  change ((Mmap.Source.resolve k site.table args).run c >>= _) = _
  rw [resolve_regular site c]
  simp only [bind,Except.bind,nx,fixed,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  change ((Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor args site.form).run c >>= _) = _
  cases parsed : (Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor args site.form).run c with
  | error stop => rfl
  | ok value =>
    obtain ⟨ch,next⟩ := value
    simp only [bind,Except.bind,choiceEffect,site.ordinary,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    cases selected : Mmap.selectFile k site.task.space (LinuxUserProofs.Memory.space k) args
      (.file file site.metadata site.description) ch with
    | error eff => rfl
    | ok target =>
      obtain ⟨f,addr,writable⟩ := target
      simp only [sync,Bool.false_eq_true,↓reduceIte]
      cases charge : Mmap.chargeGap? k f with
      | some reason => rfl
      | none =>
        simp only [Mmap.PopulatedCount.read,copies,Bool.not_false,↓reduceIte,StateT.bind,StateT.pure,
          applyEffect,setKernel,Mmap.installFile,Effect.returning,modify,modifyGet,bind,Except.bind,pure,Except.pure]
        rfl

theorem MmapRegularSite.install {k args file} (site : MmapRegularSite k args file)
    (flags : args.flags = Mmap.Arguments.MAP_PRIVATE) (readOnly : args.protection = 1) (offset : args.offset = 0)
    (choice : Mmap.Choice (LinuxUserProofs.Memory.space k) k.placementFloor args site.form)
    {address mayWrite} (selected : Mmap.selectFile k site.task.space (LinuxUserProofs.Memory.space k) args
      (.file file site.metadata site.description) choice = .ok (file,address,mayWrite))
    (charge : Mmap.chargeGap? k file = none) (rest : List Answer) (cpu : CpuInfo) :
    (Mmap.execute args).run {kernel := k,answers := choice.toAnswers ++ rest,cpu} =
      .ok (BitVec.ofNat 64 address,{
        kernel := Mmap.mapFilePages k site.task.space args file address mayWrite ⟨0,Nat.zero_le _⟩
        answers := rest,cpu}) := by
  rw [site.run flags readOnly offset,mmap_read_toAnswers]
  simp only [bind,Except.bind,choiceEffect,selected,charge,Mmap.installFile,Effect.returning]
  rfl

end LinuxUserProofs.EngineProjection
