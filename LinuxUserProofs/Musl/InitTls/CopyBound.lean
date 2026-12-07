import LinuxUserProofs.Musl.InitTls

namespace LinuxUserProofs.Musl

open X86Proofs.VM LinuxUser

theorem initTlsDeployed_of_copyTls (img : Image KernelData) (π πc πm : Placement)
    (copy : img.entry "__copy_tls" = some ⟨InitTls.Generated.Fn.__copy_tls.fn, πc⟩)
    (placed : InitTls.Generated.Fn.__copy_tls.code.Placed πc img.code)
    (memcpy : img.entry "memcpy" = some ⟨Memcpy.Generated.Fn.memcpy.fn, πm⟩)
    (libc : π.sym "__libc" = πc.sym "__libc") :
    InitTlsDeployed img π := by
  refine ⟨fun n => 48 * n + 32, fun _ _ le => Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _, ?_⟩
  have bound := copyTls_bounded img πc πm copy placed memcpy
  rw [← libc] at bound
  exact bound

end LinuxUserProofs.Musl
