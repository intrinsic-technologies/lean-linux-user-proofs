import LinuxUser.Loader.Image
import LinuxUserProofs.Memory.Location

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Loader

variable {β : Type}

theorem getElem?_foldl_range_insert (n start : Nat) (g : Nat → β) (m : Std.TreeMap Nat β)
    (k : Nat) :
    ((List.range n).foldl (fun m o => m.insert (start + o) (g o)) m)[k]? =
      if start ≤ k ∧ k < start + n then some (g (k - start)) else m[k]? := by
  induction n with
  | zero => simp only [List.range_zero, List.foldl_nil]; split <;> first | rfl | omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.TreeMap.getElem?_insert, ih]
    by_cases hk : k = start + n
    · subst hk
      simp
    · have : ¬compare (start + n) k = .eq := fun he => hk (Nat.compare_eq_eq.mp he).symm
      simp only [this, ite_false]
      congr 1
      apply propext
      omega

theorem getKeyGE?_eq_find? (t : Std.TreeMap Nat β) (k : Nat) :
    t.getKeyGE? k = t.keys.find? fun a => (compare a k).isGE := by
  change Std.DTreeMap.Internal.Impl.getKeyGE? k t.inner.inner =
    (Std.DTreeMap.Internal.Impl.keys t.inner.inner).find? _
  rw [Std.DTreeMap.Internal.Impl.getKeyGE?_eq_getEntryGE?,
    Std.DTreeMap.Internal.Impl.getEntryGE?_eq_find? t.inner.wf.ordered,
    Std.DTreeMap.Internal.Impl.keys_eq_keys, Std.Internal.List.keys_eq_map, List.find?_map]
  rfl

theorem mapRegion_pages (space : AddressSpace) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (hc : region.pageCount ≠ 0) (P : Nat) :
    (space.mapRegion start region pageAt).pages[P]? =
      if start ≤ P ∧ P < start + region.pageCount then some (pageAt (P - start))
      else space.pages[P]? := by
  have : (region.pageCount == 0) = false := by simpa using hc
  simp only [AddressSpace.mapRegion, AddressSpace.unmapPages, this, Bool.false_eq_true, ite_false]
  rw [getElem?_foldl_range_insert, Std.TreeMap.getElem?_filter']
  split
  · rfl
  · rename_i h
    cases hp : space.pages[P]? with
    | none => rfl
    | some d =>
      simp only [Option.filter_some]
      have : (decide (P < start) || decide (start + region.pageCount ≤ P)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      simp [this]

theorem mapRegion_zero (space : AddressSpace) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (hc : region.pageCount = 0) :
    space.mapRegion start region pageAt = space := by
  simp [AddressSpace.mapRegion, hc]

theorem getElem?_erasePages (pages : Std.TreeMap Nat BackingStore.PageBytes) (low high page : Nat) :
    (BackingStore.erasePages pages low high)[page]? =
      if low ≤ page ∧ page < high then none else pages[page]? := by
  have none_of_find {t : Std.TreeMap Nat BackingStore.PageBytes} {k : Nat}
      (found : t.getKeyGE? k = none) (a : Nat) (above : k ≤ a) : t[a]? = none := by
    rw [getKeyGE?_eq_find?, List.find?_eq_none] at found
    refine Std.TreeMap.getElem?_eq_none fun member => ?_
    rw [← Std.TreeMap.mem_keys] at member
    exact found a member (Nat.isGE_compare.mpr above)
  have none_below {t : Std.TreeMap Nat BackingStore.PageBytes} {k key : Nat}
      (found : t.getKeyGE? k = some key) (a : Nat) (above : k ≤ a) (below : a < key) :
      t[a]? = none := by
    rw [getKeyGE?_eq_find?, List.find?_eq_some_iff_append] at found
    obtain ⟨_, before, after, keys, earlier⟩ := found
    refine Std.TreeMap.getElem?_eq_none fun member => ?_
    rw [← Std.TreeMap.mem_keys] at member
    have ordered := Std.TreeMap.ordered_keys (t := t)
    rw [keys, List.pairwise_append, List.pairwise_cons] at ordered
    rw [keys, List.mem_append, List.mem_cons] at member
    rcases member with early | same | late
    · have := earlier a early
      simp only [Nat.isGE_compare.mpr above, Bool.not_true, Bool.false_eq_true] at this
    · omega
    · have := Nat.compare_eq_lt.mp (ordered.2.1.1 a late)
      omega
  have atLeast {t : Std.TreeMap Nat BackingStore.PageBytes} {k key : Nat}
      (found : t.getKeyGE? k = some key) : k ≤ key := by
    rw [getKeyGE?_eq_find?, List.find?_eq_some_iff_append] at found
    exact Nat.isGE_compare.mp found.1
  fun_induction BackingStore.erasePages pages low high with
  | case1 pages low key found inside ih =>
    rw [ih, Std.TreeMap.getElem?_erase]
    by_cases hk : key = page
    · subst hk
      have : compare key key = .eq := Nat.compare_eq_eq.mpr rfl
      simp only [this, ite_true]
      split <;> first | rfl | omega
    · have : ¬compare key page = .eq := fun h => hk (Nat.compare_eq_eq.mp h)
      simp only [this, ite_false]
      by_cases hlow : low ≤ page ∧ page < key
      · rw [none_below found page hlow.1 hlow.2]
        split <;> split <;> first | rfl | omega
      · split <;> split <;> first | rfl | omega
  | case2 pages low key found outside =>
    have := atLeast found
    split
    · exact none_below found page (by omega) (by omega)
    · rfl
  | case3 pages low found =>
    split
    · exact none_of_find found page (by omega)
    · rfl

theorem pageOf_of_lt (page off : Nat) (hoff : off < BackingStore.pageSize) :
    BackingStore.pageOf page off = page := by
  unfold BackingStore.pageOf
  rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoff, Nat.add_zero]

theorem read_clearPages_outside (store : BackingStore) (start count page off : Nat)
    (hoff : off < BackingStore.pageSize) (hout : ¬(start ≤ page ∧ page < start + count)) :
    (store.clearPages start count).read page off = store.read page off := by
  unfold BackingStore.read
  simp only [BackingStore.clearPages, getElem?_erasePages, pageOf_of_lt page off hoff, hout,
    ite_false]

theorem read_clearPages_inside (store : BackingStore) (start count page off : Nat)
    (hoff : off < BackingStore.pageSize) (hin : start ≤ page ∧ page < start + count) :
    (store.clearPages start count).read page off = 0 := by
  unfold BackingStore.read
  simp only [BackingStore.clearPages, getElem?_erasePages, pageOf_of_lt page off hoff, hin,
    and_self, ite_true]

theorem writeRegion_nextPage (store : BackingStore) (first offset : Nat) (bytes : List UInt8) :
    (writeRegion store first offset bytes).nextPage = store.nextPage := by
  unfold writeRegion
  generalize bytes.zipIdx = L
  induction L generalizing store with
  | nil => rfl
  | cons x rest ih => exact ih _

theorem writeRegions_nextPage (first : Nat) :
    ∀ (runs : List (Nat × List UInt8)) (store : BackingStore),
      (runs.foldl (fun backing (x : Nat × List UInt8) => writeRegion backing first x.1 x.2)
        store).nextPage = store.nextPage
  | [], _ => rfl
  | x :: rest, store => by
    rw [List.foldl_cons, writeRegions_nextPage first rest, writeRegion_nextPage]

theorem mapFresh_nextPage (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    (mapFresh img start pages permissions runs kind growsDown).backing.nextPage =
      img.backing.nextPage + pages :=
  writeRegions_nextPage _ runs _

end LinuxUserProofs.VM
