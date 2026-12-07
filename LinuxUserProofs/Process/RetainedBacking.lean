import LinuxUser.ProcessExit
import LinuxUserProofs.VM.ImagePages

namespace LinuxUserProofs.EngineProjection

open LinuxUser

private def addPages (held : Std.TreeSet Nat) (sp : AddressSpace) : Std.TreeSet Nat :=
  sp.pages.foldl (fun acc _ p => p.backing.elim acc (fun id => acc.insert id)) held

def backingAfterRelease (k : KernelData) : BackingStore :=
  let files : Std.TreeSet Nat := .ofList k.fileSystem.pages
  let mapped := k.spaces.foldl (fun held _ sp => addPages held sp) files
  let held := k.withDriverPages mapped
  {k.backing with pages := k.backing.pages.filter fun id _ =>
    !k.backing.allocated id || held.contains id || k.driverHoldsPage id}

private theorem fold_contains {α : Type} (p : Nat) (f : Std.TreeSet Nat → α → Std.TreeSet Nat)
    (preserves : ∀ s a, p ∈ s → p ∈ f s a) (xs : List α) (s : Std.TreeSet Nat) :
    p ∈ s ∨ (∃ a ∈ xs, ∀ t, p ∈ f t a) → p ∈ xs.foldl f s := by
  induction xs generalizing s with
  | nil => simp
  | cons a rest ih =>
    intro h
    apply ih
    rcases h with already | ⟨b, mem, adds⟩
    · exact .inl (preserves _ _ already)
    · rcases List.mem_cons.mp mem with rfl | later
      · exact .inl (adds s)
      · exact .inr ⟨b, later, adds⟩

private theorem page_in_add (s : Std.TreeSet Nat) (sp : AddressSpace) (p : Nat) :
    p ∈ s ∨ (∃ (v : Nat) (data : AddressSpace.Page), sp.pages[v]? = some data ∧ data.backing = some p) → p ∈ addPages s sp := by
  unfold addPages
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  intro h
  apply fold_contains p _ (by
    intro t v mem
    cases v.2.backing <;> simp [Option.elim, mem])
  rcases h with mem | ⟨v, data, found, backing⟩
  · exact .inl mem
  · exact .inr ⟨(v, data), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
      fun t => by simp [backing, Option.elim]⟩

private theorem driver_keeps (k : KernelData) (s : Std.TreeSet Nat) (p : Nat) (mem : p ∈ s) :
    p ∈ k.withDriverPages s := by
  unfold KernelData.withDriverPages
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact fold_contains p _ (by intros; simp_all) _ _ (.inl mem)

private theorem read_kept (k : KernelData) (p off : Nat) (inside : off < BackingStore.pageSize)
    (held : p ∈ k.withDriverPages
      (k.spaces.foldl (fun acc _ sp => addPages acc sp) (.ofList k.fileSystem.pages))) :
    (backingAfterRelease k).read p off = k.backing.read p off := by
  unfold backingAfterRelease BackingStore.read
  rw [VM.pageOf_of_lt p off inside, Std.TreeMap.getElem?_filter']
  have kept : (k.withDriverPages
      (k.spaces.foldl (fun acc _ sp => addPages acc sp) (.ofList k.fileSystem.pages))).contains p = true := held
  cases k.backing.pages[p]? <;> simp [kept, Option.filter]

private theorem spaceIdCmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]

local instance : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_swap := by intros; simp only [spaceIdCmp]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [spaceIdCmp] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg AddressSpaceId.mk (Std.compare_eq_iff_eq.mp ((spaceIdCmp _ _).symm.trans h))

theorem release_mapped (k : KernelData) (id : AddressSpaceId) (sp : AddressSpace)
    (found : k.space? id = some sp) (v : Nat) (data : AddressSpace.Page)
    (mapped : sp.pages[v]? = some data) (p off : Nat) (backed : data.backing = some p)
    (inside : off < BackingStore.pageSize) :
    (backingAfterRelease k).read p off = k.backing.read p off := by
  apply read_kept _ _ _ inside
  apply driver_keeps
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact fold_contains p _ (fun s x mem => page_in_add s x.2 p (.inl mem)) _ _
    (.inr ⟨(id, sp), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
     fun s => page_in_add s sp p (.inr ⟨v, data, mapped, backed⟩)⟩)

theorem release_virtual (k : KernelData) (id : AddressSpaceId) (sp : AddressSpace)
    (found : k.space? id = some sp) (access : AddressSpace.Access) (addr : Nat) :
    sp.readByte? (backingAfterRelease k) access addr = sp.readByte? k.backing access addr := by
  cases pg : sp.pages[addr / BackingStore.pageSize]? with
  | none =>
    simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
      Std.TreeMap.get?_eq_getElem?, pg]
  | some data =>
    cases region : sp.region? (addr / BackingStore.pageSize) with
    | none =>
      simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
        Std.TreeMap.get?_eq_getElem?, pg, region]
    | some v =>
      cases has : data.backing with
      | none =>
        simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
          Std.TreeMap.get?_eq_getElem?, pg, region, AddressSpace.Region.mapping, has]
      | some page =>
        have same := release_mapped k id sp found _ data pg page (addr % BackingStore.pageSize) has
          (Nat.mod_lt _ (by decide))
        simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
          Std.TreeMap.get?_eq_getElem?, pg, region, AddressSpace.Region.mapping, has, same]

theorem release_operand_byte (k : KernelData) (id : AddressSpaceId) (sp : AddressSpace)
    (found : k.space? id = some sp) (addr : Nat) :
    Memory.byte sp (backingAfterRelease k) addr = Memory.byte sp k.backing addr := by
  cases pg : sp.pages[addr / BackingStore.pageSize]? with
  | none => simp [Memory.byte, Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
      Std.TreeMap.get?_eq_getElem?, pg]
  | some data =>
    cases region : sp.region? (addr / BackingStore.pageSize) with
    | none => simp [Memory.byte, Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
        Std.TreeMap.get?_eq_getElem?, pg, region]
    | some pair =>
      cases has : data.backing with
      | none => simp [Memory.byte, Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
          Std.TreeMap.get?_eq_getElem?, pg, region, AddressSpace.Region.mapping, has]
      | some page =>
        have same := release_mapped k id sp found _ data pg page (addr % BackingStore.pageSize) has
          (Nat.mod_lt _ (by decide))
        simp [Memory.byte, Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
          Std.TreeMap.get?_eq_getElem?, pg, region, AddressSpace.Region.mapping, has, same]

theorem release_file_page (k : KernelData) (p off : Nat) (filePage : p ∈ k.fileSystem.pages)
    (inside : off < BackingStore.pageSize) :
    (backingAfterRelease k).read p off = k.backing.read p off := by
  apply read_kept _ _ _ inside
  apply driver_keeps
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact fold_contains p _ (fun s x mem => page_in_add s x.2 p (.inl mem)) _ _
    (.inl (by simpa using filePage))

end LinuxUserProofs.EngineProjection
