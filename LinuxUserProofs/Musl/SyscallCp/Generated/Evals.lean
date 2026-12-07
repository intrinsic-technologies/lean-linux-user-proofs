import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Musl.SyscallCp.Generated.Fn.__syscall_cp
import LinuxUserProofs.Musl.SyscallCp.Generated.Fn.__syscall_cp_c
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad

namespace LinuxUserProofs.Musl.SyscallCp.Generated

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__syscall_cp_c

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components movR64M64Effect_components
  retEffect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b1_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b1 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b2_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b2 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__syscall_cp_c

namespace Fn.__syscall_cp

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__syscall_cp

end LinuxUserProofs.Musl.SyscallCp.Generated
