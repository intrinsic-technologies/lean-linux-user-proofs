import LinuxUserProofs.VM.BlockTactics

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser

abbrev Range := BitVec 64 × Nat

def KeptApart (m₀ m : KernelData) (writes : List Range) : Prop :=
  (∃ backing, m = { m₀ with backing := backing }) ∧
    ∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit → (∀ w ∈ writes, Apart m₀ a 8 w.1 w.2) →
      memLoad m a 64 = memLoad m₀ a 64

namespace KeptApart

variable {m₀ m₁ m₂ m : KernelData} {W W' : List Range}

theorem space (h : KeptApart m₀ m W) : Memory.space m = Memory.space m₀ := by
  obtain ⟨backing, rfl⟩ := h.1
  rfl

theorem refl (m : KernelData) (W : List Range) : KeptApart m m W :=
  ⟨⟨m.backing, rfl⟩, fun _ _ _ => rfl⟩

theorem mono (h : KeptApart m₀ m W) (hsub : ∀ w ∈ W, w ∈ W') : KeptApart m₀ m W' :=
  ⟨h.1, fun a ha hap => h.2 a ha fun w hw => hap w (hsub w hw)⟩

theorem trans (h₁ : KeptApart m₀ m₁ W) (h₂ : KeptApart m₁ m₂ W') : KeptApart m₀ m₂ (W ++ W') :=
  ⟨by obtain ⟨b₁, rfl⟩ := h₁.1; obtain ⟨b₂, rfl⟩ := h₂.1; exact ⟨b₂, rfl⟩,
    fun a ha hap => by
      rw [h₂.2 a ha fun w hw => Apart.of_space h₁.space (hap w (List.mem_append_right _ hw)),
        h₁.2 a ha fun w hw => hap w (List.mem_append_left _ hw)]⟩

theorem store (m : KernelData) (b v : BitVec 64) : KeptApart m (memStore m b v) [(b, 8)] :=
  ⟨memStore_kernel_eq m b v, fun _ ha hap =>
    memLoad_memStore_apart_kernel m v ha (hap (b, 8) (List.mem_singleton_self _))⟩

theorem load (h : KeptApart m₀ m W) {a : BitVec 64} (hr : Readable m₀ a 8)
    (hap : ∀ w ∈ W, Apart m₀ a 8 w.1 w.2) : memLoad m a 64 = memLoad m₀ a 64 :=
  h.2 a hr.1 hap

theorem readable (h : KeptApart m₀ m W) {a : BitVec 64} {n : Nat} (hr : Readable m₀ a n) :
    Readable m a n :=
  ⟨hr.1, Accessible.of_space h.space hr.2⟩

theorem writable (h : KeptApart m₀ m W) {code : CodeMap} {a : BitVec 64} {n : Nat}
    (hw : Writable code m₀ a n) : Writable code m a n :=
  ⟨hw.1, Accessible.of_space h.space hw.2.1, fun x hx => Apart.of_space h.space (hw.2.2 x hx)⟩

theorem apart (h : KeptApart m₀ m W) {a b : BitVec 64} {n k : Nat} (hap : Apart m₀ a n b k) :
    Apart m a n b k :=
  Apart.of_space h.space hap

end KeptApart

def ApartAll (m : KernelData) (reads : List (BitVec 64)) (writes : List Range) : Prop :=
  ∀ a ∈ reads, ∀ w ∈ writes, Apart m a 8 w.1 w.2

def LoadsKept (base before after : KernelData) (ws : List Range) : Prop :=
  ∀ (a : BitVec 64) (bits : Nat), a.toNat + bits / 8 ≤ Memory.userLimit →
    (∀ w ∈ ws, Apart base a (bits / 8) w.1 w.2) →
    memLoad after a bits = memLoad before a bits

namespace LoadsKept

theorem store {base m : KernelData} (hs : Memory.space m = Memory.space base)
    (a : BitVec 64) {n : Nat} (v : BitVec n) :
    LoadsKept base m (memStore m a v) [(a, n / 8)] :=
  fun _ _ low apart => memLoad_memStore_apart_kernel m v low
    (Apart.of_space hs (apart _ (List.mem_singleton_self _)))

theorem trans {base a b c : KernelData} {xs ys : List Range}
    (f : LoadsKept base a b xs) (g : LoadsKept base b c ys) : LoadsKept base a c (xs ++ ys) :=
  fun addr bits low apart => (g addr bits low fun w hw => apart w (List.mem_append_right _ hw)).trans
    (f addr bits low fun w hw => apart w (List.mem_append_left _ hw))

end LoadsKept

def calleeSaved : List (Fin Reg.count) := [3, 5, 12, 13, 14, 15, 22, 39, 50, 51, 53]

def DestinationInjective (m : KernelData) (dst : BitVec 64) (len : Nat) : Prop :=
  Injective m fun a => dst.toNat ≤ a ∧ a < dst.toNat + len

end LinuxUserProofs.Musl
