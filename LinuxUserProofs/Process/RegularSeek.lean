import LinuxUserProofs.VM.DescriptorAccess
import LinuxUser.Syscalls.Files.Lseek

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

inductive SeekOrigin where
  | current | fileEnd

def SeekOrigin.whence : SeekOrigin → BitVec 32
  | .current => Lseek.Arguments.SEEK_CUR
  | .fileEnd => Lseek.Arguments.SEEK_END

def SeekOrigin.value (off size maximum : Nat) : SeekOrigin → BitVec 64
  | .current => BitVec.ofNat 64 off
  | .fileEnd => if size ≤ maximum then BitVec.ofNat 64 size else Errno.EINVAL.result

def SeekOrigin.kernel {table} {k : KernelData} (f : FileContext k table) (size maximum : Nat) : SeekOrigin → KernelData
  | .current => k
  | .fileEnd => if size ≤ maximum then k.setOpenFileOffset f.entry.openFileId f.openFile size else k

structure SeekFile (k : KernelData) (raw : RawArguments) (size maximum : Nat) where
  table : FileTable
  file : FileContext k table
  files : k.currentFileTable? = some table
  descriptor : (raw.arg1.setWidth 32).toNat = file.descriptor
  opened : file.openFile.hasFlag OpenFlags.O_PATH = false
  regular : file.metadata.kind = .regular
  tmpfs : file.metadata.fileSystemType = some .tmpfs
  bounds : file.metadata.maxBytes = .known (.exact maximum)
  length : (k.fileSystem.contents.get? file.file).bind FileContents.size? = some size

theorem SeekFile.run {raw size maximum} {ctx : Context} (atFile : SeekFile ctx.kernel raw size maximum)
    (lookedUpFile : fileContext? ctx.kernel atFile.file.toDescriptorContext = some atFile.file)
    (origin : SeekOrigin) (zero : raw.arg2 = 0) (mode : raw.arg3.setWidth 32 = origin.whence) :
    (Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)).run ctx =
      .ok (.returns (origin.value atFile.file.openFile.offset size maximum),
        {ctx with kernel := origin.kernel atFile.file size maximum}) := by
  have table : getFileTable.run ctx = pure (atFile.table,ctx) := by
    simp [getFileTable,StateT.run_bind,atFile.files]
  have lookup : (descriptorContext? ctx.kernel atFile.table atFile.file.descriptor).run ctx =
      pure (some atFile.file.toDescriptorContext,ctx) := by
    exact VM.descriptorContext_run _ _ _ _ _ _ atFile.file.descriptorPresent atFile.file.openFilePresent
  have route : FileOperations.llseekRoute atFile.file.toDescriptorContext = .file := by
    simp [FileOperations.llseekRoute,atFile.file.targetIsFile]
  have proceed : (gapOnDeviceNodeOrDevtmpfsFile "lseek" atFile.file.metadata).run ctx = .ok ((),ctx) := by
    simp only [gapOnDeviceNodeOrDevtmpfsFile,atFile.regular,atFile.tmpfs,reachesDevtmpfsFile]
    rfl
  change (Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)).run ctx =
    .ok (.returns (origin.value atFile.file.openFile.offset size maximum),{ctx with kernel := origin.kernel atFile.file size maximum})
  cases origin <;>
    simp only [Lseek.execute,Lseek.Arguments.decode,StateT.run_map,StateT.run_bind,StateT.run_get,pure_bind,
      table,atFile.descriptor,lookup,atFile.opened,Bool.false_eq_true,ite_false,mode,SeekOrigin.whence,
      route,lookedUpFile,atFile.regular,zero,SeekOrigin.value,SeekOrigin.kernel,
      Lseek.Arguments.SEEK_CUR,Lseek.Arguments.SEEK_END,Lseek.Arguments.SEEK_HOLE,Lseek.Arguments.SEEK_DATA,
      Lseek.Arguments.SEEK_SET,atFile.bounds,atFile.length]
  all_goals simp (config := {decide := true}) [StateT.run_bind,proceed]
  · rfl
  · change (Outcome.returns <$> (match Lseek.checkedOffset maximum size 0 with
        | none => applyEffect (.returning Errno.EINVAL.result ctx.kernel)
        | some offset => if maximum < offset then throw (Stop.gap _) else
            applyEffect (.returning (BitVec.ofNat 64 offset) (ctx.kernel.setOpenFileOffset atFile.file.entry.openFileId atFile.file.openFile offset)))).run ctx = _
    have nonnegative : ¬ (size : Int) < 0 := by omega
    by_cases bounded : size ≤ maximum
    · simp [Lseek.checkedOffset,nonnegative,bounded,Nat.not_lt.mpr bounded]
      rfl
    · simp [Lseek.checkedOffset,nonnegative,bounded,Nat.lt_of_not_ge bounded]
      rfl

end LinuxUserProofs.EngineProjection
