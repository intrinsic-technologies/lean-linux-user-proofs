import LinuxUserProofs.Lift.Eval

namespace LinuxUserProofs.Lift

open LinuxUser X86Proofs X86.Machine

def CellAgree (X Y : KernelData) (c : Nat × Nat) : Prop :=
  X.backing.read c.1 c.2 = Y.backing.read c.1 c.2

theorem CellAgree.writeByte {X Y : KernelData} (hs : Memory.space Y = Memory.space X)
    (x : Nat) (b : UInt8) {c : Nat × Nat} (hc : c.2 < BackingStore.pageSize)
    (h : CellAgree X Y c ∨ Memory.location (Memory.space X) x = some c) :
    CellAgree (LinuxUser.Machine.Platform.writeByte X x b)
      (LinuxUser.Machine.Platform.writeByte Y x b) c := by
  unfold CellAgree
  rw [Memory.writeByte_backing, Memory.writeByte_backing, hs]
  unfold Memory.writeByte
  cases hl : Memory.location (Memory.space X) x with
  | none => exact h.resolve_right (by rw [hl]; exact nofun)
  | some p =>
    obtain ⟨pg, off⟩ := p
    have ho := Memory.location_offset _ _ _ _ hl
    rw [Memory.read_write _ _ _ _ _ _ ho hc, Memory.read_write _ _ _ _ _ _ ho hc]
    split
    · rfl
    · rename_i ne
      exact h.resolve_right (by rw [hl]; intro e; exact ne (Option.some.inj e))

theorem CellAgree.foldl_write (items : List Nat) (addr : BitVec 64) (bf : Nat → UInt8) :
    ∀ (X Y : KernelData), Memory.space Y = Memory.space X → ∀ {c : Nat × Nat},
      c.2 < BackingStore.pageSize →
      (CellAgree X Y c ∨ ∃ i ∈ items,
        Memory.location (Memory.space X) (addr + BitVec.ofNat 64 i).toNat = some c) →
      CellAgree
        (items.foldl (fun m i => PhysicalMemory.write m (addr + BitVec.ofNat 64 i) (bf i)) X)
        (items.foldl (fun m i => PhysicalMemory.write m (addr + BitVec.ofNat 64 i) (bf i)) Y)
        c := by
  induction items with
  | nil => intro X Y _ c _ h; exact h.resolve_right (by simp)
  | cons j rest ih =>
    intro X Y hs c hc h
    simp only [List.foldl_cons]
    apply ih _ _ (by
      change Memory.space (LinuxUser.Machine.Platform.writeByte Y _ _) =
        Memory.space (LinuxUser.Machine.Platform.writeByte X _ _)
      rw [Memory.writeByte_space, Memory.writeByte_space, hs]) hc
    change CellAgree (LinuxUser.Machine.Platform.writeByte X _ _)
        (LinuxUser.Machine.Platform.writeByte Y _ _) c ∨
      ∃ i ∈ rest, Memory.location (Memory.space (LinuxUser.Machine.Platform.writeByte X _ _))
        (addr + BitVec.ofNat 64 i).toNat = some c
    rw [Memory.writeByte_space]
    rcases h with a | ⟨i, hi, hl⟩
    · exact .inl (CellAgree.writeByte hs _ _ hc (.inl a))
    · rcases List.mem_cons.1 hi with rfl | hi'
      · exact .inl (CellAgree.writeByte hs _ _ hc (.inr hl))
      · exact .inr ⟨i, hi', hl⟩

structure LoadFrame (foot : List (BitVec 64 × Nat)) (m m' : KernelData) : Prop where
  space : Memory.space m' = Memory.space m
  load : ∀ (a : BitVec 64) (n : Nat), a.toNat + n / 8 ≤ Memory.userLimit →
    (∀ r ∈ foot, Apart m a (n / 8) r.1 r.2) → memLoad m' a n = memLoad m a n

theorem LoadFrame.memStore_congr {foot : List (BitVec 64 × Nat)} {X Y : KernelData}
    (fr : LoadFrame foot X Y) (d : BitVec 64) {w : Nat} (v : BitVec w) :
    LoadFrame foot (X86Proofs.memStore X d v) (X86Proofs.memStore Y d v) := by
  refine ⟨by rw [space_memStore, space_memStore, fr.space], fun a n hl out => ?_⟩
  apply memLoad_congr
  intro i hi
  have ax : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold Memory.userLimit at hl
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  have lim : (a + BitVec.ofNat 64 i).toNat < Memory.userLimit := by rw [ax]; omega
  have before : memLoad Y (a + BitVec.ofNat 64 i) 8 = memLoad X (a + BitVec.ofNat 64 i) 8 := by
    refine fr.load (a + BitVec.ofNat 64 i) 8 (by rw [ax]; omega) fun r hr => ?_
    intro j hj k hk cell left right
    have o := out r hr
    unfold Apart at o
    rw [space_memStore] at o
    have hj0 : j = 0 := by omega
    subst j
    simpa using o i hi k hk cell (by simpa using left) right
  have bb := memByte_of_memLoad_eq before 0 (by decide)
  simp only [BitVec.add_zero] at bb
  rw [memByte_kernel _ _ lim, memByte_kernel _ _ lim, fr.space] at bb
  rw [memByte_kernel _ _ lim, memByte_kernel _ _ lim, space_memStore, space_memStore, fr.space]
  unfold Memory.byte at bb ⊢
  cases hc : Memory.location (Memory.space X) (a + BitVec.ofNat 64 i).toNat with
  | none => rfl
  | some c =>
    rw [hc] at bb
    obtain ⟨pg, off⟩ := c
    simp only at bb ⊢
    have ho := Memory.location_offset _ _ _ _ hc
    unfold X86Proofs.memStore
    exact CellAgree.foldl_write _ d _ Y X fr.space.symm (c := (pg, off)) ho (.inl bb)

end LinuxUserProofs.Lift
