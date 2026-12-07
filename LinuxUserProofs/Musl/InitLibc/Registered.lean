import LinuxUserProofs.Musl.InitLibc.Proof
import LinuxUserProofs.Musl.InitLibc.SecurePrefix

namespace LinuxUserProofs.Musl

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs.VM
open LibcStartMain.Generated.Fn.__init_libc

theorem InitLibc.secureSegment : InitLibc.SecureSegment :=
  InitLibc.secureSegment_of_afterPoll InitLibc.afterPoll

@[vm_spec "__init_libc"]
theorem initLibc_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "__init_libc" = some ⟨fn, π⟩) (placed : code.Placed π img.code)
    (linked : initLibcEnv.Linked π img.code) (holds : initLibcEnv.HoldsCalls img π) :
    SatisfiesCalls img "__init_libc" (initLibcSpec img (InitLibcSyms.of π)) :=
  InitLibc.contract_of_secureSegment InitLibc.secureSegment
    img π entry placed linked holds

end LinuxUserProofs.Musl
