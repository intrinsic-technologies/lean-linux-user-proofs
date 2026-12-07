import LinuxUserProofs.Musl.InitLibc.MappedProof
import LinuxUserProofs.Musl.LibcStartMain.Proof

namespace LinuxUserProofs.Musl.LibcStartMainProof

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated

theorem mappedInitLibcSteps {img : Image KernelData} {π πl : Placement}
    (entry : img.entry "__libc_start_main" = some ⟨Fn.__libc_start_main.fn,π⟩)
    (placed : Fn.__libc_start_main.code.Placed π img.code)
    (libEntry : img.entry "__init_libc" = some ⟨Fn.__init_libc.fn,πl⟩)
    {E : CallsSpec} (c : LibcStartMainCall E.Ctx)
    (pre : (libcStartMainMappedSpec img (LibcStartMainSyms.of π) E).pre c c.args c.mem)
    (stack : List (Frame KernelData)) :
    ∃ t args lib, Thread.enterFn img "__libc_start_main" c.args c.mem stack = some t ∧
      c.AtInitLibc args (atCall c π) ∧
      Thread.enterFn img "__init_libc" args (atCall c π)
        (.call "__libc_start_main" 1 (some ⟨64,π.pc Fn.__libc_start_main.code 10⟩) :: stack) = some lib ∧
      StepsN img 10 t lib := by
  have hf := Image.func_of_entry entry
  have hl := Image.func_of_entry libEntry
  obtain ⟨args,run,atLibc⟩ := block0 hf placed pre.2.2 stack
  have enter := (Thread.enterFn_of_func hl args (atCall c π)
    (Frame.call "__libc_start_main" 1 (some ⟨64,π.pc Fn.__libc_start_main.code 10⟩) :: stack)).trans
    (Thread.enter_of_blocks hl (b := 0) (body := Fn.__init_libc.b0 πl) rfl ..)
  rw [enter] at run
  refine ⟨_,args,_,(Thread.enterFn_of_func hf ..).trans
    (Thread.enter_of_blocks hf (b := 0) (body := Fn.__libc_start_main.b0 π) rfl ..),atLibc,enter,?_⟩
  exact StepsN.of_blockStep (F := Fn.__libc_start_main.ir π) hf run

end LinuxUserProofs.Musl.LibcStartMainProof
