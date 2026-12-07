import LinuxUserProofs.VM.BlockTactics
import LinuxUserProofs.VM.PureCallBound
import LinuxUserProofs.Musl.ErrnoLocation.Generated
import X86Proofs.VM.Registry

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.Musl.ErrnoLocation.Generated

noncomputable def errnoSlot (m : KernelData) (fs : BitVec 64) : BitVec 64 :=
  memLoad m fs 64 + 0x34

def errnoLocationSpec : FnSpec KernelData where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ Readable m (args[53].get 64) 8 ∧
    Readable m (args[4].get 64) 8 ∧ (memLoad m (args[4].get 64) 64).toNat < Memory.userLimit
  post c o := o.values[0] = ⟨64, errnoSlot c.2 (c.1[53].get 64)⟩ ∧
    o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    VM.RegistersKeptBut [0, 4] c.1 o.values ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧ o.store = c.2

@[vm_spec "__errno_location"]
theorem errnoLocation_satisfies (img : Image KernelData) (π : Placement)
    (h : img.entry "__errno_location" = some ⟨Fn.__errno_location.fn, π⟩) :
    Satisfies img "__errno_location" errnoLocationSpec := by
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, hfs, hrsp, hret⟩
  have hF : img.func "__errno_location" = some (Fn.__errno_location.ir π) :=
    Image.func_of_entry h
  refine ⟨_, ?o, (Thread.enterFn_of_func hF args mem []).trans
    (Thread.enter_of_blocks hF rfl args mem []), .done ?step, ?post⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__errno_location.b0_eval]
    simp only [hfs, hrsp, hret, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  case post =>
    exact ⟨rfl, rfl, by program_kept_but, rfl, rfl⟩

theorem errnoLocation_bounded (img : Image KernelData) (π : Placement)
    (h : img.entry "__errno_location" = some ⟨Fn.__errno_location.fn, π⟩) :
    VM.PureCallBound img "__errno_location" errnoLocationSpec (fun _ => 3) := by
  have hf : img.func "__errno_location" = some (Fn.__errno_location.ir π) := Image.func_of_entry h
  apply VM.PureCallBound.of_terminal_block hf
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, hfs, hrsp, hret⟩ t he v
  rw [Thread.enterFn_of_func hf, Thread.enter_of_blocks hf rfl] at he
  cases he
  rw [Thread.blockStep_enter hf, Fn.__errno_location.b0_eval]
  simp only [hfs, hrsp, hret, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
  exact fun h => nomatch h

end LinuxUserProofs.Musl
