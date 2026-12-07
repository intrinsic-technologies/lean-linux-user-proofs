import LinuxUserProofs.VM.DescriptorAccess
import LinuxUser.Syscalls.Files.Lseek
import LinuxUser.Syscalls.Ioctl

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

inductive StreamQuery (raw : RawArguments) where
  | seek (whence : raw.arg3.setWidth 32 = Lseek.Arguments.SEEK_CUR)
  | winsize (request : (raw.arg2.setWidth 32).setWidth 64 = Ioctl.TIOCGWINSZ)

def StreamQuery.number {raw} : StreamQuery raw → BitVec 64
  | .seek _ => Lseek.number
  | .winsize _ => Ioctl.number

def StreamQuery.result {raw} : StreamQuery raw → BitVec 64
  | .seek _ => Errno.ESPIPE.result
  | .winsize _ => Errno.ENOTTY.result

def StreamQuery.handler {raw} : StreamQuery raw → SysM Outcome
  | .seek _ => Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)
  | .winsize _ => Ioctl.execute (Ioctl.Arguments.decode raw)

theorem StreamQuery.run {raw} (q : StreamQuery raw) (ctx : Context) {table}
    (files : ctx.kernel.currentFileTable? = some table) (d : DescriptorContext ctx.kernel table)
    (fd : (raw.arg1.setWidth 32).toNat = d.descriptor) {id}
    (pipe : d.openFile.target = .pipe id) (opened : d.openFile.hasFlag OpenFlags.O_PATH = false) :
    q.handler.run ctx = .ok (.returns q.result, ctx) := by
  have tables : getFileTable.run ctx = pure (table,ctx) := by
    simp [getFileTable, StateT.run_bind, files]
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = pure (some d,ctx) := by
    cases d with
    | mk n e f entry known => exact VM.descriptorContext_run _ _ _ _ _ _ entry known
  cases q with
  | seek whence =>
    simp only [handler, result, Lseek.execute, Lseek.Arguments.decode, StateT.run_map,
      StateT.run_bind, StateT.run_get, pure_bind, tables, fd, lookup, opened, Bool.false_eq_true,
      ite_false, whence, FileOperations.llseekRoute, pipe]
    rfl
  | winsize request =>
    simp only [handler, result, Ioctl.execute, Ioctl.Arguments.decode, StateT.run_bind,
      StateT.run_get, pure_bind, tables, fd, lookup, opened, request, FileOperations.ioctl, pipe]
    rfl

end LinuxUserProofs.EngineProjection
