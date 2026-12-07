import LinuxUserProofs.VM.Open

namespace LinuxUserProofs.VM
open LinuxUser

local macro "searchIds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.KernelState `LinuxUser.KernelData.nextUnused.go))

private theorem scanned (used : Std.HashSet Nat) (fuel start : Nat)
    (hit : searchIds used fuel start ∈ used) :
    ∀ i ≤ fuel, start + i ∈ used := by
  induction fuel generalizing start with
  | zero => intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; exact hit
  | succ fuel ih =>
    change (if used.contains start then searchIds used fuel (start + 1) else start) ∈ used at hit
    split at hit
    · rename_i first
      intro i hi
      cases i with
      | zero => exact first
      | succ i => simpa only [Nat.add_assoc, Nat.add_comm 1 i] using ih (start + 1) hit i (by omega)
    · rename_i skip
      exact (skip hit).elim

theorem freshOpenFile_unused (k : KernelData) : k.freshOpenFile ∉ k.openFileIdsInUse := by
  let used := k.openFileIdsInUse
  let start := k.openFiles.nextOpenFile
  intro hit
  have all := scanned used used.size start hit
  have sub : List.range' start (used.size + 1) ⊆ used.toList := by
    intro n hn
    obtain ⟨i, lt, rfl⟩ := List.mem_range'.mp hn
    exact Std.HashSet.mem_toList.mpr (by simpa using all i (by omega))
  have bound := (List.nodup_range' (s := start) (n := used.size + 1)).length_le_of_subset sub
  simp [Std.HashSet.length_toList] at bound
  omega

private theorem keepFold {α} {step : Std.HashSet Nat → α → Std.HashSet Nat} {n : Nat}
    (keep : ∀ s a, n ∈ s → n ∈ step s a) (xs : List α) {s} (mem : n ∈ s) :
    n ∈ xs.foldl step s := by
  induction xs generalizing s with
  | nil => exact mem
  | cons a xs ih => exact ih (keep s a mem)

private theorem hitFold {α} {step : Std.HashSet Nat → α → Std.HashSet Nat} {n : Nat}
    (keep : ∀ s a, n ∈ s → n ∈ step s a) {a : α} (hit : ∀ s, n ∈ step s a)
    {xs : List α} (member : a ∈ xs) (s) : n ∈ xs.foldl step s := by
  induction xs generalizing s with
  | nil => cases member
  | cons b xs ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact keepFold keep xs (hit s)
    · exact ih later _

local macro "collectWait" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.KernelState `LinuxUser.KernelData.insertWaitOpenFileIds))

private theorem keepOption {α : Type} {n : Nat} {s : Std.HashSet Nat} {f : α → Std.HashSet Nat}
    (o : Option α) (base : n ∈ s) (branch : ∀ x, n ∈ f x) : n ∈ o.elim s f := by
  cases o with
  | none => exact base
  | some x => exact branch x

private theorem keepInsert {a b : Nat} {s : Std.HashSet Nat} (h : a ∈ s) : a ∈ s.insert b :=
  Std.HashSet.mem_insert.mpr (.inr h)

local macro "keepIds" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact Std.HashSet.mem_insert_self
    | apply keepInsert
    | apply keepOption
    | apply keepFold
    | intro)

private theorem waitKeeps {n : Nat} (s : Std.HashSet Nat) (wait : Wait) (h : n ∈ s) :
    n ∈ collectWait s wait := by
  exact keepFold (fun _ _ kept => keepInsert kept) wait.openFileIdsInUse h

namespace FileTableOrder

private theorem ftCompare (a b : FileTableId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFileTableId.ord]

scoped instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [ftCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [ftCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

scoped instance : Std.LawfulEqCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg FileTableId.mk ((Std.compare_eq_iff_eq).mp ((ftCompare _ _).symm.trans h))

end FileTableOrder

open scoped FileTableOrder

private theorem optionalWaitKeeps {id : OpenFileId} {used : Std.HashSet OpenFileId}
    (wait : Option Wait) (h : id ∈ used) : id ∈ wait.elim used (collectWait used) :=
  keepOption wait h (fun w => waitKeeps _ w h)

set_option maxHeartbeats 900000 in
theorem mem_openFileIdsInUse (k : KernelData) {id : OpenFileId}
    (named : (∃ f, k.openFiles.openFiles.get? id = some f) ∨
      (∃ tableId table fd entry, k.fileTables.get? tableId = some table ∧
        table.descriptors.get? fd = some entry ∧ entry.openFileId = id)) :
    id ∈ k.openFileIdsInUse := by
  unfold KernelData.openFileIdsInUse Driver.State.insertOpenFileIds
  simp only [Std.TreeMap.foldl_eq_foldl_toList]
  apply keepFold
  · intro s e h; keepIds
  apply keepFold
  · intro s e h
    apply optionalWaitKeeps
    split <;> first | exact h | exact waitKeeps _ _ h | exact optionalWaitKeeps _ h
  rcases named with ⟨f, found⟩ | ⟨tableId, table, fd, entry, selected, atFd, rfl⟩
  · apply keepFold
    · intro s e h; keepIds
    apply hitFold (a := (id, f)) _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    · intro s e h; split <;> keepIds
    · intro s; split <;> keepIds
  · apply hitFold (a := (tableId, table)) _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr selected)
    · intro s e h; keepIds
    · intro s
      apply hitFold (a := (fd, entry)) _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atFd)
      · intro s e h; exact keepInsert h
      · intro s; exact Std.HashSet.mem_insert_self

theorem freshOpenFile_get? (k : KernelData) :
    k.openFiles.openFiles.get? k.freshOpenFile = none := by
  cases found : k.openFiles.openFiles.get? k.freshOpenFile with
  | none => rfl
  | some f => exact (freshOpenFile_unused k (mem_openFileIdsInUse k (.inl ⟨f, found⟩))).elim

theorem descriptor_ne_freshOpenFile {k : KernelData} {tableId table fd entry}
    (selected : k.fileTables.get? tableId = some table) (atFd : table.descriptors.get? fd = some entry) :
    entry.openFileId ≠ k.freshOpenFile := by
  intro eq
  exact freshOpenFile_unused k (mem_openFileIdsInUse k (.inr ⟨tableId, table, fd, entry, selected, atFd, eq⟩))

end LinuxUserProofs.VM
