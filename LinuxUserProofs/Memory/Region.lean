import LinuxUserProofs.Lift.Eval

namespace LinuxUserProofs

open X86Proofs LinuxUser X86.UserProcess

section SpaceOnly

variable {m m' : KernelData} {a b : BitVec 64} {n k : Nat}

theorem Readable.of_space (h : Memory.space m' = Memory.space m) (r : Readable m a n) :
    Readable m' a n := ⟨r.1, Accessible.of_space h r.2⟩

theorem Writable.of_space {code : CodeMap} (h : Memory.space m' = Memory.space m)
    (r : Writable code m a n) : Writable code m' a n :=
  ⟨r.1, Accessible.of_space h r.2.1, fun x hx => Apart.of_space h (r.2.2 x hx)⟩

theorem Injective.of_space {S : Nat → Prop} (h : Memory.space m' = Memory.space m)
    (r : Injective m S) : Injective m' S := by unfold Injective; rw [h]; exact r

theorem Injective.mono {S T : Nat → Prop} (h : Injective m S) (st : ∀ x, T x → S x) :
    Injective m T := fun x y hx hy ne cell hc => h x y (st x hx) (st y hy) ne cell hc

theorem Accessible.memStore_iff {acc : X86.Helpers.Memory_Access_Type} (c : BitVec 64)
    {w : Nat} (v : BitVec w) :
    Accessible acc (X86Proofs.memStore m c v) a n ↔ Accessible acc m a n := by
  unfold Accessible; rw [space_memStore]

theorem Readable.memStore_iff (c : BitVec 64) {w : Nat} (v : BitVec w) :
    Readable (X86Proofs.memStore m c v) a n ↔ Readable m a n := by
  unfold Readable; rw [Accessible.memStore_iff]

theorem Apart.memStore_iff (c : BitVec 64) {w : Nat} (v : BitVec w) :
    Apart (X86Proofs.memStore m c v) a n b k ↔ Apart m a n b k := by
  unfold Apart; rw [space_memStore]

theorem Writable.memStore_iff {code : CodeMap} (c : BitVec 64) {w : Nat} (v : BitVec w) :
    Writable code (X86Proofs.memStore m c v) a n ↔ Writable code m a n := by
  unfold Writable; simp only [Accessible.memStore_iff, Apart.memStore_iff]

end SpaceOnly

theorem Memory.userAddressLimit_le_userLimit :
    AddressSpace.userAddressLimit ≤ Memory.userLimit := by
  simp only [AddressSpace.userAddressLimit, Memory.userLimit, BackingStore.pageSize]
  omega

section Sub

variable {mem : KernelData} {a b a' b' : BitVec 64} {n m n' m' : Nat}

theorem Apart.sub_both (h : Apart mem a n b m) (ha : a.toNat + n ≤ Memory.userLimit)
    (hb : b.toNat + m ≤ Memory.userLimit)
    (ha1 : a.toNat ≤ a'.toNat) (ha2 : a'.toNat + n' ≤ a.toNat + n)
    (hb1 : b.toNat ≤ b'.toNat) (hb2 : b'.toNat + m' ≤ b.toNat + m) :
    Apart mem a' n' b' m' :=
  ((h.sub hb hb1 hb2).symm.sub ha ha1 ha2).symm

theorem Apart.sub_fst (h : Apart mem a n b m) (ha : a.toNat + n ≤ Memory.userLimit)
    (ha1 : a.toNat ≤ a'.toNat) (ha2 : a'.toNat + n' ≤ a.toNat + n) : Apart mem a' n' b m :=
  (h.symm.sub ha ha1 ha2).symm

theorem Apart.sub_snd (h : Apart mem a n b m) (hb : b.toNat + m ≤ Memory.userLimit)
    (hb1 : b.toNat ≤ b'.toNat) (hb2 : b'.toNat + m' ≤ b.toNat + m) : Apart mem a n b' m' :=
  h.sub hb hb1 hb2

theorem Apart.sub_fst_symm (h : Apart mem b m a n) (ha : a.toNat + n ≤ Memory.userLimit)
    (ha1 : a.toNat ≤ a'.toNat) (ha2 : a'.toNat + n' ≤ a.toNat + n) : Apart mem a' n' b m :=
  Apart.sub_fst h.symm ha ha1 ha2

theorem Apart.sub_snd_symm (h : Apart mem b m a n) (hb : b.toNat + m ≤ Memory.userLimit)
    (hb1 : b.toNat ≤ b'.toNat) (hb2 : b'.toNat + m' ≤ b.toNat + m) : Apart mem a n b' m' :=
  Apart.sub_snd h.symm hb hb1 hb2

theorem Apart.sub_both_symm (h : Apart mem b m a n) (ha : a.toNat + n ≤ Memory.userLimit)
    (hb : b.toNat + m ≤ Memory.userLimit)
    (ha1 : a.toNat ≤ a'.toNat) (ha2 : a'.toNat + n' ≤ a.toNat + n)
    (hb1 : b.toNat ≤ b'.toNat) (hb2 : b'.toNat + m' ≤ b.toNat + m) :
    Apart mem a' n' b' m' :=
  Apart.sub_both h.symm ha hb ha1 ha2 hb1 hb2

theorem Writable.accessible_sub {code : CodeMap} {k : Nat} (h : Writable code mem a n)
    (hb : a.toNat ≤ b.toNat) (hk : b.toNat + k ≤ a.toNat + n) : Accessible .Memory_Write mem b k :=
  (h.sub hb hk).2.1

theorem Readable.accessible_sub {k : Nat} (h : Readable mem a n)
    (hb : a.toNat ≤ b.toNat) (hk : b.toNat + k ≤ a.toNat + n) : Accessible .Memory_Read mem b k :=
  (h.sub hb hk).2

end Sub

section Window

variable {mem : KernelData} {a b : BitVec 64} {n m : Nat}

theorem Injective.apart_window {S : Nat → Prop} (h : Injective mem S)
    {lo hi : Nat} (hS : ∀ x, lo ≤ x → x < hi → S x) (hhi : hi ≤ Memory.userLimit)
    (ha1 : lo ≤ a.toNat) (ha2 : a.toNat + n ≤ hi) (hb1 : lo ≤ b.toNat) (hb2 : b.toNat + m ≤ hi)
    (hap : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) : Apart mem a n b m :=
  h.apart (by omega) (by omega) (fun i hi' => hS _ (by omega) (by omega))
    (fun j hj => hS _ (by omega) (by omega)) hap

theorem Injective.apart_interval {lo hi : Nat}
    (h : Injective mem (fun x => lo ≤ x ∧ x < hi)) (hhi : hi ≤ Memory.userLimit)
    (ha1 : lo ≤ a.toNat) (ha2 : a.toNat + n ≤ hi) (hb1 : lo ≤ b.toNat) (hb2 : b.toNat + m ≤ hi)
    (hap : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) : Apart mem a n b m :=
  Injective.apart_window h (fun _ h1 h2 => ⟨h1, h2⟩) hhi ha1 ha2 hb1 hb2 hap

theorem Injective.apart_all (h : Injective mem (fun _ => True))
    (ha : a.toNat + n ≤ Memory.userLimit) (hb : b.toNat + m ≤ Memory.userLimit)
    (hap : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) : Apart mem a n b m :=
  h.apart ha hb (fun _ _ => trivial) (fun _ _ => trivial) hap

end Window

structure Owned (code : CodeMap) (mem : KernelData) (base : BitVec 64) (len : Nat) : Prop where
  readable : Readable mem base len
  writable : Writable code mem base len
  injective : Injective mem (fun x => base.toNat ≤ x ∧ x < base.toNat + len)

namespace Owned

variable {code : CodeMap} {mem mem' : KernelData} {base a b : BitVec 64} {len n m : Nat}

theorem bound (h : Owned code mem base len) : base.toNat + len ≤ Memory.userLimit := h.readable.1

theorem of_space (s : Memory.space mem' = Memory.space mem) (h : Owned code mem base len) :
    Owned code mem' base len :=
  ⟨Readable.of_space s h.readable, Writable.of_space s h.writable, Injective.of_space s h.injective⟩

theorem memStore_iff (c : BitVec 64) {w : Nat} (v : BitVec w) :
    Owned code (X86Proofs.memStore mem c v) base len ↔ Owned code mem base len :=
  ⟨fun h => h.of_space (space_memStore mem c v).symm,
    fun h => h.of_space (space_memStore mem c v)⟩

theorem sub (h : Owned code mem base len) (h1 : base.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ base.toNat + len) : Owned code mem a n :=
  ⟨h.readable.sub h1 h2, h.writable.sub h1 h2,
    Injective.mono h.injective fun x hx => ⟨by omega, by omega⟩⟩

theorem read (h : Owned code mem base len) (h1 : base.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ base.toNat + len) : Readable mem a n := h.readable.sub h1 h2

theorem write (h : Owned code mem base len) (h1 : base.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ base.toNat + len) : Writable code mem a n := h.writable.sub h1 h2

theorem accessible (h : Owned code mem base len) (h1 : base.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ base.toNat + len) : Accessible .Memory_Write mem a n :=
  (h.write h1 h2).2.1

theorem accessible_read (h : Owned code mem base len) (h1 : base.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ base.toNat + len) : Accessible .Memory_Read mem a n :=
  (h.read h1 h2).2

theorem apart (h : Owned code mem base len)
    (ha1 : base.toNat ≤ a.toNat) (ha2 : a.toNat + n ≤ base.toNat + len)
    (hb1 : base.toNat ≤ b.toNat) (hb2 : b.toNat + m ≤ base.toNat + len)
    (hap : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) : Apart mem a n b m :=
  Injective.apart_window h.injective (fun _ h1 h2 => ⟨h1, h2⟩) h.bound ha1 ha2 hb1 hb2 hap

end Owned

theorem memLoad_memStore_eq_kernel (mem : KernelData) {a b : BitVec 64} {n : Nat} (v : BitVec n)
    (heq : b = a) (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hacc : Accessible .Memory_Write mem a (n / 8)) (hlow : a.toNat + n / 8 ≤ Memory.userLimit) :
    memLoad (X86Proofs.memStore mem b v) a n = v := by
  subst heq
  exact memLoad_memStore_kernel [] mem b hn h128 v ⟨hlow, hacc, fun x hx => absurd hx (by simp)⟩

theorem memLoad_memStore_kernel_of_accessible (mem : KernelData) (a : BitVec 64) {n : Nat}
    (v : BitVec n) (hn : n % 8 = 0) (h128 : n ≤ 128) (hacc : Accessible .Memory_Write mem a (n / 8))
    (hlow : a.toNat + n / 8 ≤ Memory.userLimit) :
    memLoad (X86Proofs.memStore mem a v) a n = v :=
  memLoad_memStore_eq_kernel mem v rfl hn h128 hacc hlow

namespace Coord

variable {code : CodeMap} {mem : KernelData} {x a b c0 c1 c2 : BitVec 64} {len n m : Nat}

theorem toNat_off (hb : (x + c0).toNat + len ≤ Memory.userLimit) (ha : a = x + c1)
    (h : (c1 - c0).toNat ≤ len) : a.toNat = (x + c0).toNat + (c1 - c0).toNat := by
  have e : a = (x + c0) + (c1 - c0) := by
    rw [ha, BitVec.add_assoc, BitVec.add_comm c0, BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt]
  unfold Memory.userLimit at hb
  omega

theorem readable_sub (h : Readable mem (x + c0) len) (ha : a = x + c1)
    (p : (c1 - c0).toNat + n ≤ len) : Readable mem a n := by
  have := toNat_off h.1 ha (by omega)
  exact h.sub (by omega) (by omega)

theorem writable_sub (h : Writable code mem (x + c0) len) (ha : a = x + c1)
    (p : (c1 - c0).toNat + n ≤ len) : Writable code mem a n := by
  have := toNat_off h.1 ha (by omega)
  exact h.sub (by omega) (by omega)

theorem writable_accessible (h : Writable code mem (x + c0) len) (ha : a = x + c1)
    (p : (c1 - c0).toNat + n ≤ len) : Accessible .Memory_Write mem a n :=
  (writable_sub h ha p).2.1

theorem readable_accessible (h : Readable mem (x + c0) len) (ha : a = x + c1)
    (p : (c1 - c0).toNat + n ≤ len) : Accessible .Memory_Read mem a n :=
  (readable_sub h ha p).2

theorem owned_read (h : Owned code mem (x + c0) len) (ha : a = x + c1)
    (p : (c1 - c0).toNat + n ≤ len) : Readable mem a n := readable_sub h.readable ha p

theorem owned_write (h : Owned code mem (x + c0) len) (ha : a = x + c1)
    (p : (c1 - c0).toNat + n ≤ len) : Writable code mem a n := writable_sub h.writable ha p

theorem owned_accessible (h : Owned code mem (x + c0) len) (ha : a = x + c1)
    (p : (c1 - c0).toNat + n ≤ len) : Accessible .Memory_Write mem a n :=
  writable_accessible h.writable ha p

theorem owned_accessible_read (h : Owned code mem (x + c0) len) (ha : a = x + c1)
    (p : (c1 - c0).toNat + n ≤ len) : Accessible .Memory_Read mem a n :=
  readable_accessible h.readable ha p

theorem owned_apart (h : Owned code mem (x + c0) len) (ha : a = x + c1) (hb : b = x + c2)
    (p : (c1 - c0).toNat + n ≤ len ∧ (c2 - c0).toNat + m ≤ len ∧
      ((c1 - c0).toNat + n ≤ (c2 - c0).toNat ∨ (c2 - c0).toNat + m ≤ (c1 - c0).toNat)) :
    Apart mem a n b m := by
  have e1 := toNat_off h.bound ha (by omega)
  have e2 := toNat_off h.bound hb (by omega)
  exact h.apart (by omega) (by omega) (by omega) (by omega) (by omega)

theorem injective_all_apart (h : Injective mem (fun _ => True))
    (hw : (x + c0).toNat + len ≤ Memory.userLimit) (ha : a = x + c1) (hb : b = x + c2)
    (p : (c1 - c0).toNat + n ≤ len ∧ (c2 - c0).toNat + m ≤ len ∧
      ((c1 - c0).toNat + n ≤ (c2 - c0).toNat ∨ (c2 - c0).toNat + m ≤ (c1 - c0).toNat)) :
    Apart mem a n b m := by
  have e1 := toNat_off hw ha (by omega)
  have e2 := toNat_off hw hb (by omega)
  exact Injective.apart_all h (by omega) (by omega) (by omega)

theorem readable_zero (h : Readable mem x len) : Readable mem (x + 0#64) len := by
  rwa [BitVec.add_zero]

theorem writable_zero (h : Writable code mem x len) : Writable code mem (x + 0#64) len := by
  rwa [BitVec.add_zero]

theorem owned_zero (h : Owned code mem x len) : Owned code mem (x + 0#64) len := by
  rwa [BitVec.add_zero]

theorem self_add_zero (a : BitVec 64) : a = a + 0#64 := (BitVec.add_zero a).symm

end Coord

end LinuxUserProofs
