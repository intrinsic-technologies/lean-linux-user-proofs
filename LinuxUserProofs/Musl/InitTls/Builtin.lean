import LinuxUserProofs.Musl.InitTls.Proof
import LinuxUserProofs.Musl.InitTls.CopyLayout
import LinuxUserProofs.Musl.InitTls.ThreadPointer

namespace LinuxUserProofs.Musl

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs.VM
open InitTls.Generated.Fn.__init_tls

@[vm_spec "__init_tls"]
theorem initTls_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "__init_tls" = some ⟨fn, π⟩) (placed : code.Placed π img.code)
    (linked : initTlsEnv.Linked π img.code) (holds : initTlsEnv.HoldsCalls img π) :
    SatisfiesCalls img "__init_tls" (initTlsSpec (InitTlsSyms.of π) img.code) :=
  InitTls.builtinInitTlsOfSegments InitTls.builtinCopyLayout initTls_threadPointer_segment
    img π entry placed linked holds

end LinuxUserProofs.Musl
