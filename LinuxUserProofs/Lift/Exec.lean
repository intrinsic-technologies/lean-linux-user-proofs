import X86Proofs.Lift.Footprint
import LinuxUserProofs.Step.Effect

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

instance : WriteGuard KernelData where
  WritesOk code cs mem :=
    ∀ x ∈ code, ∀ cell, MemoryLayout.Touches mem (· = x.1) cell →
      ∀ c ∈ cs, ¬ MemoryLayout.Touches mem c.Covers cell
  writesOk_of_noMem _ _ mem h _ _ _ _ c hc ht := MemoryLayout.touches_empty
    (MemoryLayout.touches_mono (σ := KernelData) (m := mem)
      (fun x hx => absurd hx (h c hc x)) ht)

theorem writesOk_kernel (code : CodeMap) (e : Effect) (mem : KernelData) :
    WriteGuard.WritesOk code e.components mem ↔ e.AvoidsCells code mem :=
  Iff.rfl

theorem regRead_attemptState (r : Reg) (s : KernelState) (bits : List Bool) :
    r.read (attemptState s bits) = r.read s := by
  cases r <;> rfl

theorem at_attemptState {ρ : RegMap} {n : Nat} {regs : Values Value n} {s : KernelState}
    (h : At ρ regs s) (bits : List Bool) : At ρ regs (attemptState s bits) := fun i j hj =>
  let ⟨hjn, hval⟩ := h i j hj
  ⟨hjn, hval.trans (regRead_attemptState _ s bits).symm⟩

end LinuxUserProofs
