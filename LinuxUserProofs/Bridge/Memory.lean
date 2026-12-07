import LinuxUserProofs.Memory.Location
import X86Proofs.Core.Operand

namespace LinuxUserProofs.Bridge

open X86 X86.Machine X86Proofs LinuxUser

def Bytes (watch : BitVec 64 → Prop) (ram : Ram) (space : AddressSpace)
    (backing : BackingStore) : Prop :=
  ∀ a, watch a → a.toNat < Memory.userLimit ∧ ∃ m, space.mappingAt? a.toNat = some m ∧
    m.pagePermissions.allows .read = true ∧
    ram[a]? = some (Memory.byte space backing a.toNat)

theorem Bytes.of_frame {watch r space old new} (h : Bytes watch r space old)
    (same : ∀ a, watch a → Memory.byte space new a.toNat = Memory.byte space old a.toNat) :
    Bytes watch r space new := by
  intro a ha
  simpa only [same a ha] using h a ha

def NoWriteAlias (watch : BitVec 64 → Prop) (space : AddressSpace) (w : BitVec 64) : Prop :=
  ∀ a, watch a → w ≠ a → ∀ loc, Memory.location space w.toNat = some loc →
    Memory.location space a.toNat ≠ some loc

theorem Bytes.write {watch r k} (h : Bytes watch r (Memory.space k) k.backing)
    (w : BitVec 64) (value : UInt8) (sep : NoWriteAlias watch (Memory.space k) w) :
    let u := PhysicalMemory.write k w value
    Bytes watch (PhysicalMemory.write r w value) (Memory.space u) u.backing := by
  change Bytes watch (r.insert w value) (Memory.space (Machine.Platform.writeByte k w.toNat value))
    (Machine.Platform.writeByte k w.toNat value).backing
  rw [Memory.writeByte_space, Memory.writeByte_backing]
  intro a ha
  obtain ⟨low, m, mapped, read, byte⟩ := h a ha
  refine ⟨low, m, mapped, read, ?_⟩
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases eq : w = a
  · subst a
    obtain ⟨page, hp⟩ := Memory.backed_of_page_permissions read
    have loc := Memory.location_of_mapping (Memory.space k) w.toNat m page mapped hp
    have inside := Memory.location_offset _ _ _ _ loc
    simp [Memory.byte, Memory.writeByte, loc, Memory.read_write _ _ _ _ _ _ inside inside]
  · simpa [eq, Memory.byte_writeByte_of_location_ne _ _ _ _ _ (sep a ha eq)] using byte

theorem Bytes.store {watch r k} (h : Bytes watch r (Memory.space k) k.backing)
    (addr : BitVec 64) {n : Nat} (v : BitVec n)
    (sep : ∀ i < n / 8, NoWriteAlias watch (Memory.space k) (addr + BitVec.ofNat 64 i)) :
    Bytes watch (memStore r addr v) (Memory.space (memStore k addr v)) (memStore k addr v).backing := by
  let w (i : Nat) := addr + BitVec.ofNat 64 i
  let byte (i : Nat) := UInt8.ofNat (v.toNat >>> (8 * i))
  suffices loop : ∀ (xs : List Nat) (r : Ram) (k : KernelData),
      Bytes watch r (Memory.space k) k.backing →
      (∀ i ∈ xs, NoWriteAlias watch (Memory.space k) (w i)) →
      let u := xs.foldl (fun k i => PhysicalMemory.write k (w i) (byte i)) k
      Bytes watch (xs.foldl (fun r i => PhysicalMemory.write r (w i) (byte i)) r)
        (Memory.space u) u.backing from
    loop _ r k h (fun i hi => sep i (List.mem_range.mp hi))
  intro xs
  induction xs with
  | nil => exact fun _ _ h _ => h
  | cons i xs ih =>
    intro r k h fresh
    apply ih _ _ (h.write _ _ (fresh i List.mem_cons_self))
    intro j hj
    simpa only [show ∀ k w v, Memory.space (PhysicalMemory.write k w v) = Memory.space k from
      fun k w v => Memory.writeByte_space k w.toNat v] using fresh j (List.mem_cons_of_mem i hj)

theorem Bytes.load {watch r k} (h : Bytes watch r (Memory.space k) k.backing)
    (addr : BitVec 64) (n : Nat) (inside : ∀ i < n / 8, watch (addr + BitVec.ofNat 64 i)) :
    memLoad r addr n = memLoad k addr n := by
  have bytes : ∀ i ∈ List.range (n / 8), memByte r (addr + BitVec.ofNat 64 i) =
      memByte k (addr + BitVec.ofNat 64 i) := by
    intro i hi
    obtain ⟨low, _, _, _, eq⟩ := h _ (inside i (List.mem_range.mp hi))
    unfold memByte
    change (addr + BitVec.ofNat 64 i).toNat < 2^47 at low
    simp only [Memory.physicalRead_eq, low, ↓reduceIte, Memory.readByte_eq]
    change Option.getD (r[_]?) _ = _
    simp only [eq]
  unfold memLoad
  generalize List.range (n / 8) = xs at bytes ⊢
  generalize (0 : BitVec n) = acc
  induction xs generalizing acc with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons, bytes i List.mem_cons_self]
    exact ih (fun j hj => bytes j (List.mem_cons_of_mem i hj)) _

end LinuxUserProofs.Bridge
