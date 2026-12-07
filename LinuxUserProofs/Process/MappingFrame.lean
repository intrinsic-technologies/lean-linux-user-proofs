import LinuxUserProofs.Step.TwoProcessFrame
import LinuxUserProofs.Step.Tasks
import LinuxUserProofs.Memory.Location

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUserProofs.Memory

def AllocatedSpace (k : KernelData) (sp : AddressSpace) : Prop :=
  ∀ a page off, location sp a = some (page, off) → page < k.backing.nextPage

theorem modifySpace_peer (k : KernelData) {id other : AddressSpaceId} (diff : id ≠ other)
    (f : AddressSpace → AddressSpace) :
    (k.modifySpace id f).space? other = k.space? other := by
  simp [KernelData.modifySpace, KernelData.space?, Std.TreeMap.getElem?_modify, diff]

theorem unmap_peer (k : KernelData) {id other : AddressSpaceId} (diff : id ≠ other)
    (start count : Nat) :
    let u := k.unmapPages id start count
    u.space? other = k.space? other ∧ u = { k with spaces := u.spaces } :=
  ⟨modifySpace_peer k diff _, rfl⟩

theorem mapFreshPages_peer (k : KernelData) {id other : AddressSpaceId} (diff : id ≠ other)
    (sp : AddressSpace) (allocated : AllocatedSpace k sp) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    let u := k.mapFreshPages id start count permissions kind growsDown
    u.space? other = k.space? other ∧ u = { k with backing := u.backing, spaces := u.spaces } ∧
      ∀ a, byte sp u.backing a = byte sp k.backing a := by
  refine ⟨modifySpace_peer _ diff _, rfl, ?_⟩
  intro a
  unfold byte
  cases loc : location sp a with
  | none => rfl
  | some place =>
    obtain ⟨page, off⟩ := place
    have inside := location_offset _ _ _ _ loc
    have old := allocated _ _ _ loc
    change (((k.backing.allocate count).2).clearPages k.backing.nextPage count).read page off = _
    rw [LinuxUserProofs.Memory.read_clearPages]
    have below : page * BackingStore.pageSize + off < k.backing.nextPage * BackingStore.pageSize := by
      calc
        _ < page * BackingStore.pageSize + BackingStore.pageSize := Nat.add_lt_add_left inside _
        _ = (page + 1) * BackingStore.pageSize := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ old
    rw [ite_eq_left (Or.inl below)]
    rfl

theorem copyFilePage_peer (k : KernelData) {id other : AddressSpaceId} (diff : id ≠ other)
    (peer : AddressSpace) (allocated : AllocatedSpace k peer) {virtualPage : Nat} {u : KernelData}
    (copied : k.copyFilePage id virtualPage = some u) :
    u.space? other = k.space? other ∧ u = { k with backing := u.backing, spaces := u.spaces } ∧
      ∀ a, byte peer u.backing a = byte peer k.backing a := by
  unfold KernelData.copyFilePage at copied
  cases source : k.space? id with
  | none => simp [source] at copied
  | some sp =>
    simp only [source, Option.bind_eq_bind, Option.bind_some] at copied
    unfold AddressSpace.copyFilePage at copied
    split at copied <;> try contradiction
    split at copied <;> try contradiction
    rename_i bp fp _ _ _
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at copied
    subst u
    refine ⟨modifySpace_peer _ diff _, rfl, fun a => ?_⟩
    unfold byte
    cases loc : location peer a with
    | none => rfl
    | some pair =>
      obtain ⟨page, off⟩ := pair
      change ((k.backing.allocate 1).2.copyPage bp k.backing.nextPage).read page off = _
      rw [LinuxUserProofs.Memory.read_copyPage]
      have h : (page * BackingStore.pageSize + off) / BackingStore.pageSize = page :=
        LinuxUserProofs.Memory.pageOf_eq_of_lt _ _ (location_offset _ _ _ _ loc)
      rw [h, ite_eq_right (Nat.ne_of_lt (allocated _ _ _ loc))]
      rfl

end LinuxUserProofs.TwoProcessFrame
