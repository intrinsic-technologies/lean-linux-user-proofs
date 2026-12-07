import LinuxUser.Memory.AddressSpace
import Std.Data.DTreeMap.Internal.WF.Lemmas

open _root_.LinuxUser Std

namespace LinuxUserProofs.Memory.Regions

theorem get?_mappings (space : AddressSpace) (page : Nat) :
    space.mappings.get? page = space.mapping? page := by
  simp only [AddressSpace.mappings, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_filterMap', AddressSpace.mapping?]
  cases space.pages[page]? <;> cases space.region? page <;> rfl

theorem getEntryLE?_eq_findRev? {β : Type} (t : TreeMap Nat β) (q : Nat) :
    t.getEntryLE? q = t.toList.findRev? (fun e => e.1 ≤ q) := by
  unfold TreeMap.getEntryLE? DTreeMap.Const.getEntryLE? TreeMap.toList DTreeMap.Const.toList
  rw [DTreeMap.Internal.Impl.Const.getEntryLE?_eq_map,
    DTreeMap.Internal.Impl.getEntryLE?_eq_findRev? t.inner.wf.ordered,
    DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
  simp only [List.findRev?_eq_find?_reverse, ← List.map_reverse, List.find?_map, Function.comp_def]
  congr 2
  funext e
  simp [compare, compareOfLessAndEq]
  split <;> simp_all
  all_goals first | omega | (split <;> simp_all <;> omega)

theorem region?_eq_some (space : AddressSpace) (page : Nat)
    (entry : Nat × AddressSpace.Region) (found : space.region? page = some entry) :
    entry ∈ space.regions.toList ∧ entry.1 ≤ page ∧ page < entry.1 + entry.2.pageCount := by
  unfold AddressSpace.region? at found
  rw [getEntryLE?_eq_findRev?, List.findRev?_eq_find?_reverse] at found
  obtain ⟨present, inside⟩ := Option.filter_eq_some_iff.mp found
  exact ⟨by simpa using List.mem_of_find?_eq_some present,
    by simpa using List.find?_some present, of_decide_eq_true inside⟩

theorem insertedPages_get (pages : Std.TreeMap Nat AddressSpace.Page) (start page : Nat)
    (pageAt : Nat → AddressSpace.Page) :
    ∀ count, ((List.range count).foldl
      (fun pages offset => pages.insert (start + offset) (pageAt offset)) pages).get? page =
        if start ≤ page ∧ page < start + count then some (pageAt (page - start))
        else pages.get? page
  | 0 => by
    simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
    rw [ite_eq_right (by omega)]
  | count + 1 => by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
    rw [← Std.TreeMap.get?_eq_getElem?, insertedPages_get pages start page pageAt count]
    by_cases last : start + count = page
    · have index : page - start = count := by omega
      have inside : start ≤ page ∧ page < start + (count + 1) := by omega
      simp [last, inside, index]
    · by_cases inside : start ≤ page ∧ page < start + count
      · have larger : start ≤ page ∧ page < start + (count + 1) := by omega
        simp [last, inside, larger]
      · have outside : ¬(start ≤ page ∧ page < start + (count + 1)) := by omega
        simp [last, inside, outside]

theorem unmapPages_page (space : AddressSpace) (start count page : Nat) :
    (space.unmapPages start count).pages.get? page =
      if page < start ∨ start + count ≤ page then space.pages.get? page else none := by
  unfold AddressSpace.unmapPages
  split
  · rename_i zero
    have countZero : count = 0 := by simpa using zero
    subst count
    have outside : page < start ∨ start ≤ page := by omega
    simp [outside]
  · simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter']
    by_cases outside : page < start ∨ start + count ≤ page
    · cases space.pages[page]? <;> simp [← Bool.decide_or, outside]
    · simp [← Bool.decide_or, outside]

theorem mapRegion_page (space : AddressSpace) (start page : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page) :
    (space.mapRegion start region pageAt).pages.get? page =
      if start ≤ page ∧ page < start + region.pageCount then some (pageAt (page - start))
      else space.pages.get? page := by
  unfold AddressSpace.mapRegion
  split
  · rename_i zero
    have countZero : region.pageCount = 0 := by simpa using zero
    have outside : ¬(start ≤ page ∧ page < start + region.pageCount) := by omega
    simp [outside]
  · rw [insertedPages_get, unmapPages_page]
    by_cases inside : start ≤ page ∧ page < start + region.pageCount
    · simp [inside]
    · have outside : page < start ∨ start + region.pageCount ≤ page := by omega
      simp [inside, outside]

theorem mappingAt?_eq_mappings (space : AddressSpace) (address : Nat) :
    space.mappingAt? address = space.mappings.get? (address / BackingStore.pageSize) :=
  (get?_mappings space (address / BackingStore.pageSize)).symm

theorem predecessor_contains {β : Type} (length : β → Nat) (xs : List (Nat × β)) (q : Nat)
    (ordered : xs.Pairwise (fun a b => a.1 + length a.2 ≤ b.1)) :
    (xs.findRev? (fun e => e.1 ≤ q)).filter (fun e => q < e.1 + length e.2) =
      xs.find? (fun e => e.1 ≤ q && q < e.1 + length e.2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := (List.pairwise_cons.mp ordered).1
    have ht := (List.pairwise_cons.mp ordered).2
    rw [List.findRev?]
    cases h : xs.findRev? (fun e => e.1 ≤ q) with
    | some b =>
      have hb : b ∈ xs := by
        have := List.mem_of_find?_eq_some (by simpa using h)
        simpa using this
      have hq : b.1 ≤ q := by
        have := List.find?_some (by simpa using h)
        simpa using this
      have outside : ¬ q < a.1 + length a.2 := by have := ha b hb; omega
      have ih := ih ht
      rw [h] at ih
      simpa [List.find?_cons, outside] using ih
    | none =>
      have noneStart : ∀ b ∈ xs, ¬ b.1 ≤ q := by
        have hn : xs.reverse.find? (fun e => e.1 ≤ q) = none := by simpa using h
        intro b hb
        simpa using (List.find?_eq_none.mp hn b (by simpa using hb))
      have noneContains : xs.find? (fun e => e.1 ≤ q && q < e.1 + length e.2) = none := by
        apply List.find?_eq_none.mpr
        intro b hb
        simp [noneStart b hb]
      by_cases start : a.1 ≤ q <;> by_cases stop : q < a.1 + length a.2 <;>
        simp [start, stop, noneContains] <;> omega

theorem getEntryLE?_contains {β : Type} (length : β → Nat) (t : TreeMap Nat β) (q : Nat)
    (ordered : t.toList.Pairwise (fun a b => a.1 + length a.2 ≤ b.1)) :
    (t.getEntryLE? q).filter (fun e => q < e.1 + length e.2) =
      t.toList.find? (fun e => e.1 ≤ q && q < e.1 + length e.2) := by
  rw [getEntryLE?_eq_findRev?]
  exact predecessor_contains length t.toList q ordered

theorem region?_eq_find? (space : AddressSpace)
    (ordered : space.regions.toList.Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1)) (page : Nat) :
    space.region? page = space.regions.toList.find?
      (fun (first, region) => first ≤ page && page < first + region.pageCount) :=
  getEntryLE?_contains AddressSpace.Region.pageCount space.regions page ordered

theorem slice_mapping (region : AddressSpace.Region) (offset count page : Nat)
    (data : AddressSpace.Page) :
    (region.slice offset count).mapping page data = region.mapping (offset + page) data := by
  cases kind : region.kind <;>
    simp [AddressSpace.Region.slice, AddressSpace.Region.mapping,
      AddressSpace.BackingKind.advance, kind, Nat.add_assoc]

theorem regions_fold_ordered (regions : List (Nat × AddressSpace.Region))
    (previousEnd count : Nat) (valid : Bool)
    (ordered : (regions.foldl (fun (previousEnd, valid, count) (start, region) =>
      (start + region.pageCount, valid && 0 < region.pageCount && previousEnd ≤ start,
        count + region.pageCount)) (previousEnd, valid, count)).2.1 = true) :
    valid = true ∧
      (∀ entry ∈ regions, previousEnd ≤ entry.1 ∧ 0 < entry.2.pageCount) ∧
      regions.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1) := by
  induction regions generalizing previousEnd count valid with
  | nil => simpa using ordered
  | cons entry rest ih =>
    simp only [List.foldl_cons] at ordered
    obtain ⟨head, later, pairwise⟩ := ih _ _ _ ordered
    simp only [Bool.and_eq_true, decide_eq_true_eq] at head
    refine ⟨head.1.1, ?_, List.pairwise_cons.mpr ⟨?_, pairwise⟩⟩
    · intro other member
      rcases List.mem_cons.mp member with same | member
      · subst other
        exact ⟨head.2, head.1.2⟩
      · obtain ⟨after, positive⟩ := later other member
        exact ⟨by omega, positive⟩
    · intro other member
      exact (later other member).1

theorem valid_regions (space : AddressSpace) (valid : space.valid = true) :
    (∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount) ∧
      space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1) := by
  unfold AddressSpace.valid at valid
  simp only [Bool.and_eq_true] at valid
  obtain ⟨_, positive, ordered⟩ := regions_fold_ordered space.regions.toList 0 0 true valid.1.1
  exact ⟨fun entry member => (positive entry member).2, ordered⟩

theorem ordered_region_unique (regions : List (Nat × AddressSpace.Region))
    (ordered : regions.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (left right : Nat × AddressSpace.Region) (leftMember : left ∈ regions)
    (rightMember : right ∈ regions) (page : Nat)
    (leftCovers : left.1 ≤ page ∧ page < left.1 + left.2.pageCount)
    (rightCovers : right.1 ≤ page ∧ page < right.1 + right.2.pageCount) :
    left = right := by
  induction regions with
  | nil => simp at leftMember
  | cons head tail ih =>
    obtain ⟨before, ordered⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp leftMember with rfl | leftTail
    · rcases List.mem_cons.mp rightMember with rfl | rightTail
      · rfl
      · have := before right rightTail
        omega
    · rcases List.mem_cons.mp rightMember with rfl | rightTail
      · have := before left leftTail
        omega
      · exact ih ordered leftTail rightTail

theorem region?_of_mem (space : AddressSpace)
    (ordered : space.regions.toList.Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (entry : Nat × AddressSpace.Region) (member : entry ∈ space.regions.toList)
    (page : Nat) (covers : entry.1 ≤ page ∧ page < entry.1 + entry.2.pageCount) :
    space.region? page = some entry := by
  rw [region?_eq_find? space ordered page]
  cases found : space.regions.toList.find?
      (fun (start, region) => start ≤ page && page < start + region.pageCount) with
  | none =>
    have absent := List.find?_eq_none.mp found entry member
    simp [covers] at absent
  | some actual =>
    have actualMember := List.mem_of_find?_eq_some found
    have actualCovers := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at actualCovers
    have same := ordered_region_unique space.regions.toList ordered
      actual entry actualMember member page actualCovers covers
    rw [same]

theorem insert_regions_forall (regions : Std.TreeMap Nat AddressSpace.Region)
    (property : Nat → AddressSpace.Region → Prop)
    (holds : ∀ first region, regions.get? first = some region → property first region)
    (first : Nat) (region : AddressSpace.Region) (inserted : property first region) :
    ∀ key value, (regions.insert first region).get? key = some value → property key value := by
  intro key value found
  by_cases same : first = key
  · subst key
    have equal : region = value := by simpa using found
    subst value
    exact inserted
  · exact holds key value (by
      simpa [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, same] using found)

theorem outside_away (region : AddressSpace.Region) (first start count : Nat)
    (piece : Nat × AddressSpace.Region) (member : piece ∈ region.outside first start count) :
    piece.1 + piece.2.pageCount ≤ start ∨ start + count ≤ piece.1 := by
  by_cases outside : first + region.pageCount ≤ start ∨ start + count ≤ first
  · simp only [AddressSpace.Region.outside, ← Bool.decide_or, decide_eq_true_eq,
      ite_eq_left outside, List.mem_singleton] at member
    subst piece
    exact outside
  · simp only [AddressSpace.Region.outside, ← Bool.decide_or, decide_eq_true_eq,
      ite_eq_right outside, List.mem_append] at member
    rcases member with left | right
    · by_cases before : first < start
      · simp only [ite_eq_left before, List.mem_singleton] at left
        subst piece
        simp only [AddressSpace.Region.slice]
        omega
      · simp [before] at left
    · by_cases after : start + count < first + region.pageCount
      · simp only [ite_eq_left after, List.mem_singleton] at right
        subst piece
        exact Or.inr (Nat.le_refl _)
      · simp [after] at right

theorem outside_contained (region : AddressSpace.Region) (positive : 0 < region.pageCount)
    (first start count : Nat) (piece : Nat × AddressSpace.Region)
    (member : piece ∈ region.outside first start count) :
    first ≤ piece.1 ∧ 0 < piece.2.pageCount ∧
      piece.1 + piece.2.pageCount ≤ first + region.pageCount := by
  by_cases outside : first + region.pageCount ≤ start ∨ start + count ≤ first
  · simp only [AddressSpace.Region.outside, ← Bool.decide_or, decide_eq_true_eq,
      ite_eq_left outside, List.mem_singleton] at member
    subst piece
    exact ⟨Nat.le_refl _, positive, Nat.le_refl _⟩
  · simp only [AddressSpace.Region.outside, ← Bool.decide_or, decide_eq_true_eq,
      ite_eq_right outside, List.mem_append] at member
    rcases member with left | right
    · by_cases before : first < start
      · simp only [ite_eq_left before, List.mem_singleton] at left
        subst piece
        simp only [AddressSpace.Region.slice]
        omega
      · simp [before] at left
    · by_cases after : start + count < first + region.pageCount
      · simp only [ite_eq_left after, List.mem_singleton] at right
        subst piece
        simp only [AddressSpace.Region.slice]
        omega
      · simp [after] at right

theorem outside_ordered (region : AddressSpace.Region) (first start count : Nat) :
    (region.outside first start count).Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1) := by
  by_cases outside : first + region.pageCount ≤ start ∨ start + count ≤ first
  · simp [AddressSpace.Region.outside, ← Bool.decide_or, outside]
  · by_cases before : first < start <;>
      by_cases after : start + count < first + region.pageCount <;>
      simp [AddressSpace.Region.outside, ← Bool.decide_or, outside, before, after,
        AddressSpace.Region.slice] <;> omega

theorem outside_mapping (region : AddressSpace.Region) (first start count : Nat)
    (piece : Nat × AddressSpace.Region) (member : piece ∈ region.outside first start count)
    (page : Nat) (covered : piece.1 ≤ page) (data : AddressSpace.Page) :
    piece.2.mapping (page - piece.1) data = region.mapping (page - first) data := by
  by_cases outside : first + region.pageCount ≤ start ∨ start + count ≤ first
  · simp only [AddressSpace.Region.outside, ← Bool.decide_or, decide_eq_true_eq,
      ite_eq_left outside, List.mem_singleton] at member
    subst piece
    rfl
  · simp only [AddressSpace.Region.outside, ← Bool.decide_or, decide_eq_true_eq,
      ite_eq_right outside, List.mem_append] at member
    rcases member with left | right
    · by_cases before : first < start
      · simp only [ite_eq_left before, List.mem_singleton] at left
        subst piece
        simp only [slice_mapping, Nat.zero_add]
      · simp [before] at left
    · by_cases after : start + count < first + region.pageCount
      · simp only [ite_eq_left after, List.mem_singleton] at right
        subst piece
        change (region.slice (start + count - first)
          (first + region.pageCount - (start + count))).mapping (page - (start + count)) data = _
        rw [slice_mapping]
        congr 1
        simp only at covered
        omega
      · simp [after] at right

theorem outside_covers (region : AddressSpace.Region) (first start count page : Nat)
    (covered : first ≤ page ∧ page < first + region.pageCount)
    (away : page < start ∨ start + count ≤ page) :
    ∃ piece ∈ region.outside first start count,
      piece.1 ≤ page ∧ page < piece.1 + piece.2.pageCount := by
  by_cases outside : first + region.pageCount ≤ start ∨ start + count ≤ first
  · exact ⟨(first, region), by simp [AddressSpace.Region.outside, ← Bool.decide_or, outside], covered⟩
  · by_cases before : page < start
    · have left : first < start := by omega
      refine ⟨(first, region.slice 0 (start - first)), ?_, ?_⟩
      · simp [AddressSpace.Region.outside, ← Bool.decide_or, outside, left]
      · simp only [AddressSpace.Region.slice]
        omega
    · have right : start + count < first + region.pageCount := by omega
      refine ⟨(start + count, region.slice (start + count - first)
        (first + region.pageCount - (start + count))), ?_, ?_⟩
      · simp [AddressSpace.Region.outside, ← Bool.decide_or, outside, right]
      · simp only [AddressSpace.Region.slice]
        omega

theorem fragments_ordered (regions : List (Nat × AddressSpace.Region))
    (positive : ∀ entry ∈ regions, 0 < entry.2.pageCount)
    (ordered : regions.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (start count : Nat) :
    (regions.flatMap fun entry => entry.2.outside entry.1 start count).Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun entry _ => outside_ordered entry.2 entry.1 start count, ?_⟩
  apply ordered.imp_of_mem
  intro left right leftMember rightMember before piece pieceMember other otherMember
  have leftBounds := outside_contained left.2 (positive left leftMember)
    left.1 start count piece pieceMember
  have rightBounds := outside_contained right.2 (positive right rightMember)
    right.1 start count other otherMember
  omega

theorem fold_regions_member (entries : List (Nat × AddressSpace.Region))
    (distinct : entries.Pairwise (fun left right => ¬compare left.1 right.1 = .eq))
    (first : Nat) (region : AddressSpace.Region) :
    ((entries.foldl (fun regions entry => regions.insert entry.1 entry.2)
      ({} : Std.TreeMap Nat AddressSpace.Region)).get? first = some region) ↔
      (first, region) ∈ entries := by
  constructor
  · have all : ∀ first region,
        ((entries.foldl (fun regions entry => regions.insert entry.1 entry.2)
          ({} : Std.TreeMap Nat AddressSpace.Region)).get? first = some region) →
        (first, region) ∈ entries := by
      refine List.foldlRecOn (motive := fun regions : Std.TreeMap Nat AddressSpace.Region compare =>
        ∀ first region, regions.get? first = some region → (first, region) ∈ entries)
        entries _ ?_ ?_
      · intro first region found
        simp at found
      · intro regions holds entry member
        exact insert_regions_forall regions (fun first region => (first, region) ∈ entries)
          holds entry.1 entry.2 member
    exact all first region
  · intro member
    have same := Std.TreeMap.Equiv.getElem?_eq
      (Std.TreeMap.ofList_equiv_foldl (l := entries) (cmp := compare)) (k := first)
    rw [Std.TreeMap.get?_eq_getElem?, ← same]
    exact Std.TreeMap.getElem?_ofList_of_mem (by simp) distinct member

theorem ordered_regions_distinct (entries : List (Nat × AddressSpace.Region))
    (positive : ∀ entry ∈ entries, 0 < entry.2.pageCount)
    (ordered : entries.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)) :
    entries.Pairwise (fun left right => ¬compare left.1 right.1 = .eq) := by
  apply ordered.imp_of_mem
  intro left right leftMember _ before
  have := positive left leftMember
  simp only [Std.compare_eq_iff_eq]
  omega

theorem ordered_region_before (entries : List (Nat × AddressSpace.Region))
    (ordered : entries.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (left right : Nat × AddressSpace.Region) (leftMember : left ∈ entries)
    (rightMember : right ∈ entries) (before : left.1 < right.1) :
    left.1 + left.2.pageCount ≤ right.1 := by
  induction entries with
  | nil => simp at leftMember
  | cons head tail ih =>
    obtain ⟨earlier, ordered⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp leftMember with rfl | leftTail
    · rcases List.mem_cons.mp rightMember with rfl | rightTail
      · omega
      · exact earlier right rightTail
    · rcases List.mem_cons.mp rightMember with rfl | rightTail
      · have := earlier left leftTail
        omega
      · exact ih ordered leftTail rightTail

theorem fold_regions_ordered (entries : List (Nat × AddressSpace.Region))
    (positive : ∀ entry ∈ entries, 0 < entry.2.pageCount)
    (ordered : entries.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)) :
    ((entries.foldl (fun regions entry => regions.insert entry.1 entry.2)
      ({} : Std.TreeMap Nat AddressSpace.Region)).toList).Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1) := by
  have distinct := ordered_regions_distinct entries positive ordered
  apply Std.TreeMap.ordered_keys_toList.imp_of_mem
  intro left right leftMember rightMember before
  have leftInput := (fold_regions_member entries distinct left.1 left.2).mp
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp leftMember)
  have rightInput := (fold_regions_member entries distinct right.1 right.2).mp
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp rightMember)
  exact ordered_region_before entries ordered left right leftInput rightInput (by simpa only [Nat.compare_eq_lt] using before)

theorem fragments_positive (entries : List (Nat × AddressSpace.Region))
    (positive : ∀ entry ∈ entries, 0 < entry.2.pageCount) (start count : Nat)
    (piece : Nat × AddressSpace.Region)
    (member : piece ∈ entries.flatMap fun entry => entry.2.outside entry.1 start count) :
    0 < piece.2.pageCount := by
  obtain ⟨original, originalMember, pieceMember⟩ := List.mem_flatMap.mp member
  exact (outside_contained original.2 (positive original originalMember)
    original.1 start count piece pieceMember).2.1

theorem unmapPages_regions_member (space : AddressSpace) (start count : Nat)
    (nonempty : 0 < count)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (piece : Nat × AddressSpace.Region) :
    piece ∈ (space.unmapPages start count).regions.toList ↔
      ∃ original ∈ space.regions.toList, piece ∈ original.2.outside original.1 start count := by
  unfold AddressSpace.unmapPages
  have nonzero : (count == 0) = false := by simp; omega
  simp only [nonzero, Bool.false_eq_true, ↓reduceIte]
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  rw [← Std.TreeMap.get?_eq_getElem?, fold_regions_member]
  · exact List.mem_flatMap
  · exact ordered_regions_distinct _ (fragments_positive _ positive start count)
      (fragments_ordered _ positive ordered start count)

theorem unmapPages_regions_ordered (space : AddressSpace) (start count : Nat)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)) :
    (space.unmapPages start count).regions.toList.Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1) := by
  unfold AddressSpace.unmapPages
  split
  · exact ordered
  · exact fold_regions_ordered _ (fragments_positive _ positive start count)
      (fragments_ordered _ positive ordered start count)

theorem unmapPages_regions_positive (space : AddressSpace) (start count : Nat)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)) :
    ∀ entry ∈ (space.unmapPages start count).regions.toList, 0 < entry.2.pageCount := by
  by_cases zero : count = 0
  · subst count
    simpa [AddressSpace.unmapPages] using positive
  · intro entry member
    obtain ⟨original, originalMember, pieceMember⟩ :=
      (unmapPages_regions_member space start count (by omega) positive ordered entry).mp member
    exact (outside_contained original.2 (positive original originalMember)
      original.1 start count entry pieceMember).2.1

theorem unmapPages_regions_away (space : AddressSpace) (start count : Nat)
    (positive : 0 < count) :
    ∀ first region, (space.unmapPages start count).regions.get? first = some region →
      first + region.pageCount ≤ start ∨ start + count ≤ first := by
  unfold AddressSpace.unmapPages
  have nonzero : (count == 0) = false := by simp; omega
  simp only [nonzero, Bool.false_eq_true, ↓reduceIte]
  refine List.foldlRecOn (motive := fun regions : Std.TreeMap Nat AddressSpace.Region compare =>
    ∀ first region, regions.get? first = some region →
      first + region.pageCount ≤ start ∨ start + count ≤ first) _ _ ?_ ?_
  · intro first region found
    simp at found
  · intro regions holds entry member
    apply insert_regions_forall _ _ holds
    obtain ⟨original, _, piece⟩ := List.mem_flatMap.mp member
    exact outside_away original.2 original.1 start count entry piece

theorem unmapped_mapping_none (space : AddressSpace) (page : Nat)
    (unmapped : space.Unmapped page 1) : space.mappings.get? page = none := by
  simp only [AddressSpace.Unmapped, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at unmapped
  rw [get?_mappings]
  unfold AddressSpace.mapping?
  cases stored : space.pages.get? page with
  | none => rfl
  | some data =>
    cases found : space.region? page with
    | none => rfl
    | some entry =>
      have ⟨member, covered⟩ := region?_eq_some space page entry found
      have away := unmapped entry member
      simp only [beq_iff_eq] at away
      omega

theorem unmapPages_mapping (space : AddressSpace) (start count page : Nat)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)) :
    (space.unmapPages start count).mappings.get? page =
      if page < start ∨ start + count ≤ page then space.mappings.get? page else none := by
  by_cases zero : count = 0
  · subst count
    have outside : page < start ∨ start ≤ page := by omega
    simp [AddressSpace.unmapPages, outside]
  · have nonempty : 0 < count := by omega
    simp only [get?_mappings]
    by_cases outside : page < start ∨ start + count ≤ page
    · rw [ite_eq_left outside]
      unfold AddressSpace.mapping?
      rw [unmapPages_page, ite_eq_left outside]
      cases stored : space.pages.get? page with
      | none => rfl
      | some data =>
        cases found : space.region? page with
        | none =>
          cases remaining : (space.unmapPages start count).region? page with
          | none => rfl
          | some piece =>
            have ⟨member, covers⟩ := region?_eq_some _ page piece remaining
            obtain ⟨original, originalMember, pieceMember⟩ :=
              (unmapPages_regions_member space start count nonempty positive ordered piece).mp member
            have bounds := outside_contained original.2 (positive original originalMember)
              original.1 start count piece pieceMember
            have originalCovers : original.1 ≤ page ∧ page < original.1 + original.2.pageCount := by omega
            have present := region?_of_mem space ordered original originalMember page originalCovers
            rw [found] at present
            contradiction
        | some original =>
          have ⟨member, covers⟩ := region?_eq_some space page original found
          obtain ⟨piece, pieceMember, pieceCovers⟩ :=
            outside_covers original.2 original.1 start count page covers outside
          have remaining := region?_of_mem (space.unmapPages start count)
            (unmapPages_regions_ordered space start count positive ordered) piece
            ((unmapPages_regions_member space start count nonempty positive ordered piece).mpr
              ⟨original, member, pieceMember⟩) page pieceCovers
          rw [remaining]
          change some (piece.2.mapping (page - piece.1) data) =
            some (original.2.mapping (page - original.1) data)
          rw [outside_mapping original.2 original.1 start count piece pieceMember page pieceCovers.1 data]
    · rw [ite_eq_right outside]
      unfold AddressSpace.mapping?
      rw [unmapPages_page, ite_eq_right outside]
      rfl

theorem insert_regions_member (regions : Std.TreeMap Nat AddressSpace.Region)
    (first : Nat) (region : AddressSpace.Region) (entry : Nat × AddressSpace.Region) :
    entry ∈ (regions.insert first region).toList ↔
      (first, region) = entry ∨ (first ≠ entry.1 ∧ entry ∈ regions.toList) := by
  rcases entry with ⟨key, value⟩
  simp only [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_insert,
    Std.compare_eq_iff_eq]
  by_cases same : first = key
  · simp [same, Prod.ext_iff]
  · simp [same, Prod.ext_iff]

theorem insert_regions_ordered (regions : Std.TreeMap Nat AddressSpace.Region)
    (ordered : regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (first : Nat) (region : AddressSpace.Region)
    (away : ∀ entry ∈ regions.toList,
      entry.1 + entry.2.pageCount ≤ first ∨ first + region.pageCount ≤ entry.1) :
    (regions.insert first region).toList.Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1) := by
  apply Std.TreeMap.ordered_keys_toList.imp_of_mem
  intro left right leftMember rightMember before
  have before : left.1 < right.1 := Nat.compare_eq_lt.mp before
  rcases (insert_regions_member regions first region left).mp leftMember with rfl | ⟨_, leftOld⟩
  · rcases (insert_regions_member regions first region right).mp rightMember with rfl | ⟨_, rightOld⟩
    · omega
    · have := away right rightOld
      change first + region.pageCount ≤ right.1
      omega
  · rcases (insert_regions_member regions first region right).mp rightMember with rfl | ⟨_, rightOld⟩
    · have := away left leftOld
      omega
    · exact ordered_region_before regions.toList ordered left right leftOld rightOld before

theorem mapRegion_regions_positive (space : AddressSpace) (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)) :
    ∀ entry ∈ (space.mapRegion start region pageAt).regions.toList, 0 < entry.2.pageCount := by
  unfold AddressSpace.mapRegion
  split
  · exact positive
  · rename_i nonzero
    intro entry member
    rcases (insert_regions_member _ start region entry).mp member with rfl | ⟨_, old⟩
    · change 0 < region.pageCount
      simp only [beq_iff_eq] at nonzero
      omega
    · exact unmapPages_regions_positive space start region.pageCount positive ordered entry old

theorem mapRegion_regions_ordered (space : AddressSpace) (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)) :
    (space.mapRegion start region pageAt).regions.toList.Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1) := by
  unfold AddressSpace.mapRegion
  split
  · exact ordered
  · rename_i nonzero
    apply insert_regions_ordered _ (unmapPages_regions_ordered space start region.pageCount positive ordered)
    intro entry member
    exact unmapPages_regions_away space start region.pageCount
      (by simp only [beq_iff_eq] at nonzero; omega) entry.1 entry.2
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)

theorem region?_insert (space : AddressSpace) (first : Nat) (region : AddressSpace.Region)
    (nonempty : 0 < region.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (away : ∀ entry ∈ space.regions.toList,
      entry.1 + entry.2.pageCount ≤ first ∨ first + region.pageCount ≤ entry.1) (page : Nat) :
    ({ space with regions := space.regions.insert first region } : AddressSpace).region? page =
      if first ≤ page ∧ page < first + region.pageCount then some (first, region)
      else space.region? page := by
  have outputOrdered := insert_regions_ordered space.regions ordered first region away
  by_cases inside : first ≤ page ∧ page < first + region.pageCount
  · rw [ite_eq_left inside]
    exact region?_of_mem _ outputOrdered (first, region)
      ((insert_regions_member _ first region _).mpr (Or.inl rfl)) page inside
  · rw [ite_eq_right inside]
    cases found : space.region? page with
    | none =>
      cases output : ({ space with regions := space.regions.insert first region } : AddressSpace).region? page with
      | none => rfl
      | some entry =>
        have ⟨member, covers⟩ := region?_eq_some _ page entry output
        rcases (insert_regions_member _ first region entry).mp member with rfl | ⟨_, old⟩
        · exact False.elim (inside covers)
        · have original := region?_of_mem space ordered entry old page covers
          rw [found] at original
          contradiction
    | some entry =>
      have ⟨member, covers⟩ := region?_eq_some space page entry found
      have different : first ≠ entry.1 := by
        have := away entry member
        omega
      exact region?_of_mem _ outputOrdered entry
        ((insert_regions_member _ first region entry).mpr (Or.inr ⟨different, member⟩)) page covers

theorem mapRegion_mapping (space : AddressSpace) (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page) (page : Nat)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1)) :
    (space.mapRegion start region pageAt).mappings.get? page =
      if start ≤ page ∧ page < start + region.pageCount then
        some (region.mapping (page - start) (pageAt (page - start)))
      else space.mappings.get? page := by
  by_cases zero : region.pageCount = 0
  · have outside : ¬(start ≤ page ∧ page < start + region.pageCount) := by omega
    rw [ite_eq_right outside]
    simp [AddressSpace.mapRegion, zero]
  · have nonempty : 0 < region.pageCount := by omega
    have located : (space.mapRegion start region pageAt).region? page =
        if start ≤ page ∧ page < start + region.pageCount then some (start, region)
        else (space.unmapPages start region.pageCount).region? page := by
      simp only [AddressSpace.mapRegion, zero, beq_iff_eq, ↓reduceIte]
      exact region?_insert (space.unmapPages start region.pageCount) start region nonempty
        (unmapPages_regions_ordered space start region.pageCount positive ordered)
        (fun entry member => unmapPages_regions_away space start region.pageCount nonempty
          entry.1 entry.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)) page
    simp only [get?_mappings]
    by_cases inside : start ≤ page ∧ page < start + region.pageCount
    · rw [ite_eq_left inside]
      unfold AddressSpace.mapping?
      rw [mapRegion_page, ite_eq_left inside, located, ite_eq_left inside]
      rfl
    · rw [ite_eq_right inside]
      have outside : page < start ∨ start + region.pageCount ≤ page := by omega
      have cleared := unmapPages_mapping space start region.pageCount page positive ordered
      simp only [get?_mappings, ite_eq_left outside] at cleared
      rw [← cleared]
      unfold AddressSpace.mapping?
      rw [mapRegion_page, ite_eq_right inside, located, ite_eq_right inside,
        unmapPages_page, ite_eq_left outside]

theorem mapPages_mapping (space : AddressSpace) (start backing count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (page : Nat)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (growsDown : Bool := false) :
    (space.mapPages start backing count permissions kind growsDown).mappings.get? page =
      if start ≤ page ∧ page < start + count then
        some (({ pageCount := count, permissions, kind, growsDown } : AddressSpace.Region).mapping
          (page - start) { backing := some (backing + (page - start)) })
      else space.mappings.get? page :=
  mapRegion_mapping space start _ _ page positive ordered

theorem mapPages_regions_positive (space : AddressSpace) (start backing count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (growsDown : Bool := false) :
    ∀ entry ∈ (space.mapPages start backing count permissions kind growsDown).regions.toList,
      0 < entry.2.pageCount :=
  mapRegion_regions_positive space start _ _ positive ordered

theorem mapPages_regions_ordered (space : AddressSpace) (start backing count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (positive : ∀ entry ∈ space.regions.toList, 0 < entry.2.pageCount)
    (ordered : space.regions.toList.Pairwise (fun left right => left.1 + left.2.pageCount ≤ right.1))
    (growsDown : Bool := false) :
    (space.mapPages start backing count permissions kind growsDown).regions.toList.Pairwise
      (fun left right => left.1 + left.2.pageCount ≤ right.1) :=
  mapRegion_regions_ordered space start _ _ positive ordered

end LinuxUserProofs.Memory.Regions
