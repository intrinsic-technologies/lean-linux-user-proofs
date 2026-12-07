import LinuxUser.KernelState

open _root_.LinuxUser

namespace LinuxUserProofs.Memory

def spaceId (state : KernelData) : AddressSpaceId :=
  (state.currentTask?.map (·.space)).getD default

def space (state : KernelData) : AddressSpace :=
  state.currentSpace?.getD { }

def userLimit : Nat :=
  2 ^ 47

def location (space : AddressSpace) (address : Nat) : Option (BackingStore.PageId × Nat) :=
  (space.resolve address).map fun (_, page, offset) => (page, offset)

def byte (space : AddressSpace) (backing : BackingStore) (address : Nat) : UInt8 :=
  match location space address with
  | some (page, offset) => backing.read page offset
  | none => 0

def writeByte (space : AddressSpace) (backing : BackingStore) (address : Nat) (value : UInt8) :
    BackingStore :=
  match location space address with
  | some (page, offset) => backing.write page offset value
  | none => backing

theorem backed_of_page_permissions {mapping : AddressSpace.Mapping}
    {access : AddressSpace.Access} (allowed : mapping.pagePermissions.allows access = true) :
    ∃ page, mapping.backing = some page := by
  cases present : mapping.backing with
  | none => cases access <;>
    simp [AddressSpace.Mapping.pagePermissions, AddressSpace.Permissions.allows, present] at allowed
  | some page => exact ⟨page, rfl⟩

theorem byte_sum_bound (bytes : Nat → UInt8) (address count : Nat) :
    (List.range count).foldl (fun value offset => value + (bytes (address + offset)).toNat * 2 ^ (8 * offset)) 0 < 2 ^ (8 * count) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have byte : (bytes (address + count)).toNat + 1 ≤ 256 := by
      have := (bytes (address + count)).toNat_lt
      omega
    have upper := Nat.mul_le_mul_right (2 ^ (8 * count)) byte
    calc
      _ < 2 ^ (8 * count) + (bytes (address + count)).toNat * 2 ^ (8 * count) := Nat.add_lt_add_right ih _
      _ = ((bytes (address + count)).toNat + 1) * 2 ^ (8 * count) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 256 * 2 ^ (8 * count) := upper
      _ = 2 ^ (8 * (count + 1)) := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

theorem byte_assembly (bytes : Nat → UInt8) (address count : Nat) (bound : count ≤ 8) :
    (List.range count).foldl (fun value offset => value ||| (BitVec.ofNat 64 (bytes (address + offset)).toNat <<< (8 * offset))) 0 =
      BitVec.ofNat 64 ((List.range count).foldl (fun value offset => value + (bytes (address + offset)).toNat * 2 ^ (8 * offset)) 0) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (by omega)]
    have sumBound := byte_sum_bound bytes address count
    have powBound : 2 ^ (8 * count) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have small : (List.range count).foldl (fun value offset => value + (bytes (address + offset)).toNat * 2 ^ (8 * offset)) 0 < 2 ^ 64 := Nat.lt_of_lt_of_le sumBound powBound
    have byteBound : (bytes (address + count)).toNat < 2 ^ 64 := by
      have := (bytes (address + count)).toNat_lt
      omega
    have shiftedBound : (bytes (address + count)).toNat * 2 ^ (8 * count) < 2 ^ 64 := by
      have nextBound := byte_sum_bound bytes address (count + 1)
      have nextPow : 2 ^ (8 * (count + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [List.range_succ, List.foldl_append] at nextBound
      simp only [List.foldl_cons, List.foldl_nil] at nextBound
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt byteBound, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt shiftedBound]
    rw [Nat.or_comm, Nat.mul_comm (bytes (address + count)).toNat, ← Nat.two_pow_add_eq_or_of_lt sumBound]
    rw [Nat.mul_comm, Nat.add_comm]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by
      have nextBound := byte_sum_bound bytes address (count + 1)
      simpa only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] using nextBound)
      (Nat.pow_le_pow_right (by omega) (by omega)))).symm

end LinuxUserProofs.Memory
