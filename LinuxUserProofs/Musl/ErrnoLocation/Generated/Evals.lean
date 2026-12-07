import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call

namespace LinuxUserProofs.Musl.ErrnoLocation.Generated

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__errno_location

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64SegM64Effect_components addR64Imm8Effect_components
  retEffect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__errno_location

end LinuxUserProofs.Musl.ErrnoLocation.Generated
