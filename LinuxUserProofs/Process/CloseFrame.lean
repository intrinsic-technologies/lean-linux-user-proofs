import LinuxUser.Syscalls.Files.Close

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUser.Syscalls

private theorem tableCompare (a b : FileTableId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFileTableId.ord]

local instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [tableCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [tableCompare] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg FileTableId.mk (Std.compare_eq_iff_eq.mp ((tableCompare _ _).symm.trans h))

theorem heldByDescriptor (k : KernelData) {id : FileTableId} {table : FileTable}
    (tableFound : k.fileTable? id = some table) {fd : DescriptorNumber} {entry : DescriptorEntry}
    (found : table.descriptors.get? fd = some entry) : k.openFileHeldByDescriptorOrWait entry.openFileId = true := by
  apply Bool.or_eq_true_iff.mpr
  left
  refine List.any_eq_true.mpr ⟨(id, table),
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr tableFound, ?_⟩
  exact List.any_eq_true.mpr ⟨(fd, entry), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, by simp⟩

theorem held_of_descriptor (k : KernelData) {id : FileTableId} {table : FileTable}
    (tableFound : k.fileTable? id = some table) {fd : DescriptorNumber} {entry : DescriptorEntry}
    (found : table.descriptors.get? fd = some entry) : k.openFileHeld entry.openFileId = true := by
  exact Bool.or_eq_true_iff.mpr (.inl (heldByDescriptor _ tableFound found))

theorem erase_other_table (k : KernelData) (owner peer : FileTableId) (fd : DescriptorNumber)
    (different : owner ≠ peer) :
    (k.modifyFileTable owner (·.erase fd)).fileTable? peer = k.fileTable? peer := by
  change (k.fileTables.modify owner _).get? peer = _
  simp only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify,
    Std.compare_eq_iff_eq, different, ite_false]

theorem close_duplicate (k : KernelData) (caller : Task) {old child : FileTable}
    (d : Files.DescriptorContext k old) {peer : FileTableId} (different : caller.fileTable ≠ peer)
    (table : k.fileTable? peer = some child) {fd : DescriptorNumber} {entry : DescriptorEntry}
    (found : child.descriptors.get? fd = some entry) (same : entry.openFileId = d.entry.openFileId) :
    let closed := k.modifyFileTable caller.fileTable (·.erase d.descriptor)
    closed.fileTable? peer = some child ∧ closed.pipeReleaseGap? d.entry.openFileId = none ∧
      Files.Close.effect k caller d .complete = .returning 0 closed := by
  intro closed
  have peerTable : closed.fileTable? peer = some child := by
    exact (erase_other_table _ _ _ _ different).trans table
  have held := held_of_descriptor closed peerTable found
  rw [same] at held
  have clear : closed.pipeReleaseGap? d.entry.openFileId = none := by
    simp [KernelData.pipeReleaseGap?, held]
  exact ⟨peerTable, clear, by
    change Effect.returning 0 (closed.releaseOpenFile d.entry.openFileId) = .returning 0 closed
    simp [KernelData.releaseOpenFile, held]⟩

end LinuxUserProofs.TwoProcessFrame
