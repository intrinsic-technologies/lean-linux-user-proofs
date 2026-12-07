import LinuxUserProofs.VM.StackGrowth

namespace LinuxUserProofs.VM

open LinuxUser LinuxUserProofs

private theorem predecessor_cases {β : Type} (t : Std.TreeMap Nat β) (p : Nat) :
    (∀ k, k ≤ p → t[k]? = none) ∨
    ∃ f r, t[f]? = some r ∧ f ≤ p ∧ ∀ k, f < k → k ≤ p → t[k]? = none := by
  induction p with
  | zero =>
    cases found : t[0]? with
    | none => exact Or.inl fun k low => (Nat.eq_zero_of_le_zero low) ▸ found
    | some r => exact Or.inr ⟨0, r, found, by omega, by intros; omega⟩
  | succ p ih =>
    cases found : t[p+1]? with
    | some r => exact Or.inr ⟨p+1, r, found, by omega, by intros; omega⟩
    | none =>
      rcases ih with empty | ⟨f,r,entry,bound,last⟩
      · exact Or.inl fun k low => if eq : k = p+1 then eq ▸ found else empty k (by omega)
      · exact Or.inr ⟨f,r,entry,by omega,fun k gt low =>
          if eq : k = p+1 then eq ▸ found else last k gt (by omega)⟩

private theorem predecessor_none {β : Type} (t : Std.TreeMap Nat β) (p : Nat)
    (empty : ∀ k, k ≤ p → t[k]? = none) : t.getEntryLE? p = none := by
  change Std.DTreeMap.Internal.Impl.Const.getEntryLE? p t.inner.inner = _
  rw [Std.DTreeMap.Internal.Impl.Const.getEntryLE?_eq_map,
    Std.DTreeMap.Internal.Impl.getEntryLE?_eq_findRev? t.inner.wf.ordered,
    List.findRev?_eq_find?_reverse]
  have none : t.inner.inner.toListModel.reverse.find?
      (fun e => (compare e.1 p).isLE) = none := by
    apply List.find?_eq_none.mpr
    intro e mem ok
    have entry : (e.1,e.2) ∈ t.toList := by
      change _ ∈ Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner
      rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
      exact List.mem_map.mpr ⟨e, List.mem_reverse.mp mem, rfl⟩
    have present := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp entry
    rw [empty _ (Nat.isLE_compare.mp ok)] at present
    cases present
  rw [none]
  rfl

private def keptRegion (start k : Nat) (r : AddressSpace.Region) : AddressSpace.Region :=
  if k < start then {r with pageCount := min r.pageCount (start - k)} else r

private theorem outside_kept_region (f start count k : Nat) (r q : AddressSpace.Region)
    (apart : k < start ∨ start + count < k) :
    (k,q) ∈ r.outside f start count ↔ f = k ∧ q = keptRegion start k r := by
  by_cases same : f = k
  · subst f
    simp only [true_and]
    by_cases left : k < start
    · by_cases before : k + r.pageCount ≤ start
      · rw [outside_of_apart r (Or.inl before)]
        simp [keptRegion, left, Nat.min_eq_left (show r.pageCount ≤ start-k by omega)]
      · have endpoint : ¬start + count ≤ k := by omega
        have advance : r.kind.advance 0 = r.kind := by
          cases r.kind <;> simp [AddressSpace.BackingKind.advance]
        simp only [AddressSpace.Region.outside, Bool.or_eq_true, decide_eq_true_eq, before,
          endpoint, or_self, ↓reduceIte, left, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, true_and, keptRegion, AddressSpace.Region.slice, advance,
          Nat.min_eq_right (show start-k ≤ r.pageCount by omega)]
        split <;> simp [show k ≠ start+count by omega]
    · have after : start+count < k := by omega
      rw [outside_of_apart r (Or.inr (Nat.le_of_lt after))]
      simp [keptRegion, left]
  · simp only [same, false_and, iff_false]
    intro member
    rcases (mem_outside member).2.2.2 with eq | ⟨eq,_⟩ <;> omega

private theorem mapPages_kept_region (space : AddressSpace) (start backing count k : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (down : Bool)
    (nonzero : count ≠ 0) (apart : k < start ∨ start + count < k) :
    (space.mapPages start backing count perm kind down).regions[k]? =
      (space.regions[k]?).map (keptRegion start k) := by
  unfold AddressSpace.mapPages
  rw [mapRegion_regions _ _ _ _ nonzero]
  simp only [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, show ¬start=k by omega, ↓reduceIte]
  cases original : space.regions[k]? with
  | none =>
    rw [getElem?_foldl_insert_of_not_mem]
    · rfl
    · intro e member eq
      obtain ⟨⟨f,r⟩, source, piece⟩ := List.mem_flatMap.mp member
      have piece' : (k,e.2) ∈ r.outside f start count := by simpa only [← eq] using piece
      have fk := ((outside_kept_region _ _ _ _ _ _ apart).mp piece').1
      subst f
      have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp source
      rw [original] at entry
      cases entry
  | some r =>
    apply getElem?_foldl_insert_of_unique
    · exact List.mem_flatMap.mpr ⟨(k,r),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr original,
        (outside_kept_region k start count k r _ apart).mpr ⟨rfl,rfl⟩⟩
    · intro q member
      obtain ⟨⟨f,r'⟩, source, piece⟩ := List.mem_flatMap.mp member
      obtain ⟨rfl, shape⟩ := (outside_kept_region _ _ _ _ _ _ apart).mp piece
      have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp source
      rw [original] at entry
      cases entry
      exact shape

theorem mergedStack_mapping_outside (space : AddressSpace) (start backing count : Nat)
    (old : AddressSpace.Region) (found : space.regions[start+count]? = some old)
    (anon : old.kind = .privateAnonymous) (down : old.growsDown = true) (positive : 0 < count)
    (p : Nat) (apart : p < start ∨ start+count ≤ p) :
    let mapped := space.mapPages start backing count old.permissions .privateAnonymous true
    let extended : AddressSpace.Region :=
      { pageCount := count + old.pageCount, permissions := old.permissions, growsDown := true }
    let grown := {mapped with regions := (mapped.regions.erase (start+count)).insert start extended}
    grown.mapping? p = space.mapping? p := by
  intro mapped extended grown
  have page : grown.pages[p]? = space.pages[p]? := by
    dsimp only [grown, mapped, AddressSpace.mapPages]
    rw [mapRegion_pages _ _ _ _ (Nat.ne_of_gt positive)]
    exact ite_eq_right (by change ¬(start ≤ p ∧ p < start + count); omega)
  have kept (k : Nat) (outside : k < start ∨ start+count < k) :
      grown.regions[k]? = (space.regions[k]?).map (keptRegion start k) := by
    simp only [grown, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, Nat.compare_eq_eq,
      show ¬start=k by omega, show ¬start+count=k by omega, ↓reduceIte]
    exact mapPages_kept_region space start backing count k old.permissions .privateAnonymous
      true (Nat.ne_of_gt positive) outside
  have inside (k : Nat) (low : start < k) (hi : k ≤ start+count) : grown.regions[k]? = none := by
    simp only [grown, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, Nat.compare_eq_eq,
      show ¬start=k by omega, ↓reduceIte]
    split
    · rfl
    · rename_i diff
      have owned : Owns mapped start
          { pageCount := count, permissions := old.permissions, growsDown := true } :=
        owns_mapRegion_new space start _ _ positive
      cases entry : mapped.regions[k]? with
      | none => rfl
      | some r =>
        rcases owned.2.2 k r entry (by omega) with below | above
        · omega
        · change start + count ≤ k at above
          omega
  have first : grown.regions[start]? = some extended := Std.TreeMap.getElem?_insert_self
  unfold AddressSpace.mapping? AddressSpace.region?
  simp only [Std.TreeMap.get?_eq_getElem?, page]
  rcases predecessor_cases space.regions p with empty | ⟨f,r,entry,bound,last⟩
  · have lo : p < start := by
      rcases apart with h | h
      · exact h
      · have contra := empty _ h
        rw [found] at contra
        cases contra
    have noNew := predecessor_none grown.regions p fun k le => by
      rw [kept k (Or.inl (by omega)), empty k le]; rfl
    rw [noNew, predecessor_none _ _ empty]
  · have oldMax := getEntryLE?_of_max space.regions entry bound (by
      intro k q present low
      apply Nat.le_of_not_gt
      intro above
      rw [last _ above low] at present
      cases present)
    rw [oldMax]
    by_cases lo : p < start
    · have fk : f < start := by omega
      have newMax := getEntryLE?_of_max grown.regions
        (show grown.regions[f]? = some (keptRegion start f r) by rw [kept f (Or.inl fk),entry]; rfl)
        bound (by
          intro k q present le
          apply Nat.le_of_not_gt
          intro above
          rw [kept k (Or.inl (by omega)), last k above le] at present
          cases present)
      rw [newMax]
      have same : (p < f+min r.pageCount (start-f)) ↔ p < f+r.pageCount := by omega
      simp only [keptRegion, fk, ↓reduceIte, Option.filter_some, same]
      split <;> rfl
    · have hi : start+count ≤ p := by omega
      have bf : start+count ≤ f := by
        apply Nat.le_of_not_gt
        intro gt
        have contra := last _ gt hi
        rw [found] at contra
        cases contra
      by_cases eq : f = start+count
      · subst f
        rw [found] at entry
        cases entry
        have newMax := getEntryLE?_of_max grown.regions first (show start ≤ p by omega) (by
          intro k q present le
          apply Nat.le_of_not_gt
          intro above
          by_cases middle : k ≤ start+count
          · rw [inside k above middle] at present
            cases present
          · rw [kept k (Or.inr (by omega)), last k (by omega) le] at present
            cases present)
        rw [newMax]
        have same : p < start+(count+old.pageCount) ↔ p < start+count+old.pageCount := by omega
        simp only [extended, Option.filter_some, same]
        split
        · cases space.pages[p]? <;> simp only [bind, Option.bind, pure, AddressSpace.Region.mapping,
            anon, down, AddressSpace.BackingKind.advance]
        · rfl
      · have far : start+count < f := by omega
        have newEntry : grown.regions[f]? = some r := by
          rw [kept f (Or.inr far), entry]
          simp [keptRegion, show ¬f < start by omega]
        have newMax := getEntryLE?_of_max grown.regions newEntry bound (by
          intro k q present le
          apply Nat.le_of_not_gt
          intro above
          rw [kept k (Or.inr (by omega)), last k above le] at present
          cases present)
        rw [newMax]

end LinuxUserProofs.VM
