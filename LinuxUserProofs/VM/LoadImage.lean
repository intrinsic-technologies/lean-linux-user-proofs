import LinuxUserProofs.VM.Process
import LinuxUserProofs.VM.ImagePages
import LinuxUserPrelude.Entry.Load

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Loader

section TreeMap

variable {β : Type}

theorem findRev?_of_max (l : List (Nat × β)) (hsorted : l.Pairwise fun a b => a.1 < b.1)
    {e : Nat × β} {k : Nat} (he : e ∈ l) (hk : e.1 ≤ k)
    (hmax : ∀ e' ∈ l, e'.1 ≤ k → e'.1 ≤ e.1) :
    l.findRev? (fun x => (compare x.1 k).isLE) = some e := by
  induction l with
  | nil => exact nomatch he
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsorted
    rcases List.mem_cons.mp he with rfl | hrest
    · have hnone : rest.findRev? (fun x => (compare x.1 k).isLE) = none := by
        rw [List.findRev?_eq_find?_reverse, List.find?_eq_none]
        intro x hx hp
        have hx' : x ∈ rest := List.mem_reverse.mp hx
        have hlt := hsorted.1 x hx'
        have hle := hmax x (List.mem_cons_of_mem _ hx') (Nat.isLE_compare.mp hp)
        omega
      simp only [List.findRev?, hnone, Nat.isLE_compare.mpr hk, ite_true]
    · have := ih hsorted.2 hrest (fun e' he' => hmax e' (List.mem_cons_of_mem _ he'))
      simp only [List.findRev?, this]

theorem getEntryLE?_of_max (t : Std.TreeMap Nat β) {f k : Nat} {r : β} (hf : t[f]? = some r)
    (hk : f ≤ k) (hmax : ∀ k' v, t[k']? = some v → k' ≤ k → k' ≤ f) :
    t.getEntryLE? k = some (f, r) := by
  have hlist : t.getEntryLE? k = t.toList.findRev? (fun x => (compare x.1 k).isLE) := by
    change Std.DTreeMap.Internal.Impl.Const.getEntryLE? k t.inner.inner = _
    rw [Std.DTreeMap.Internal.Impl.Const.getEntryLE?_eq_map,
      Std.DTreeMap.Internal.Impl.getEntryLE?_eq_findRev? t.inner.wf.ordered]
    change _ = (Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner).findRev? _
    rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.findRev?_eq_find?_reverse,
      List.findRev?_eq_find?_reverse, ← List.map_reverse, List.find?_map]
    rfl
  rw [hlist]
  refine findRev?_of_max _ ?_ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hf) hk ?_
  · exact (Std.TreeMap.ordered_keys_toList (t := t)).imp fun h => Nat.compare_eq_lt.mp h
  · intro e' he' hle
    exact hmax e'.1 e'.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp he') hle

theorem getElem?_foldl_insert (L : List (Nat × β)) (m : Std.TreeMap Nat β) {k : Nat} {v : β}
    (h : (L.foldl (fun m (x : Nat × β) => m.insert x.1 x.2) m)[k]? = some v) :
    (k, v) ∈ L ∨ m[k]? = some v := by
  induction L generalizing m with
  | nil => exact .inr h
  | cons a rest ih =>
    rcases ih (m.insert a.1 a.2) h with hl | hm
    · exact .inl (List.mem_cons_of_mem _ hl)
    · rw [Std.TreeMap.getElem?_insert] at hm
      split at hm
      · rename_i heq
        cases hm
        exact .inl (by rw [← Nat.compare_eq_eq.mp heq]; exact List.mem_cons_self)
      · exact .inr hm

theorem getElem?_foldl_insert_of_not_mem (L : List (Nat × β)) (m : Std.TreeMap Nat β) {k : Nat}
    (h : ∀ x ∈ L, x.1 ≠ k) :
    (L.foldl (fun m (x : Nat × β) => m.insert x.1 x.2) m)[k]? = m[k]? := by
  induction L generalizing m with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      Std.TreeMap.getElem?_insert]
    have : ¬compare a.1 k = .eq := fun he => h a List.mem_cons_self (Nat.compare_eq_eq.mp he)
    simp only [this, ite_false]

theorem getElem?_foldl_insert_of_unique (L : List (Nat × β)) (m : Std.TreeMap Nat β) {k : Nat}
    {v : β} (hmem : (k, v) ∈ L) (huniq : ∀ w, (k, w) ∈ L → w = v) :
    (L.foldl (fun m (x : Nat × β) => m.insert x.1 x.2) m)[k]? = some v := by
  induction L generalizing m with
  | nil => exact nomatch hmem
  | cons a rest ih =>
    rw [List.foldl_cons]
    by_cases hrest : (k, v) ∈ rest
    · exact ih _ hrest (fun w hw => huniq w (List.mem_cons_of_mem _ hw))
    · have ha : a = (k, v) := by
        rcases List.mem_cons.mp hmem with h | h
        · exact h.symm
        · exact absurd h hrest
      subst ha
      rw [getElem?_foldl_insert_of_not_mem]
      · simp
      · intro x hx hxk
        have := huniq x.2 (List.mem_cons_of_mem _ (by rw [← hxk]; exact hx))
        exact hrest (by rw [← this, ← hxk]; exact hx)

theorem entryGT_iff {β : Type} (t : Std.TreeMap Nat β) (P f : Nat) (r : β) :
    t.getEntryGT? P = some (f,r) ↔ t[f]? = some r ∧ P < f ∧
      ∀ k v, t[k]? = some v → P < k → f ≤ k := by
  have list : t.getEntryGT? P = t.toList.find? (fun x => (compare x.1 P).isGT) := by
    change Std.DTreeMap.Internal.Impl.Const.getEntryGT? P t.inner.inner = _
    rw [Std.DTreeMap.Internal.Impl.Const.getEntryGT?_eq_map,
      Std.DTreeMap.Internal.Impl.getEntryGT?_eq_find? t.inner.wf.ordered]
    change _ = (Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner).find? _
    rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.find?_map]
    rfl
  have sorted := (Std.TreeMap.ordered_keys_toList (t := t)).imp (fun h => Nat.compare_eq_lt.mp h)
  rw [list, List.find?_eq_some_iff_append]
  simp only [Ordering.isGT_iff_eq_gt, Nat.compare_eq_gt]
  constructor
  · rintro ⟨gt,a,b,eq,none⟩
    have mem : (f,r) ∈ t.toList := eq ▸ List.mem_append_right _ (.head _)
    refine ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem, gt, ?_⟩
    intro k v hk above
    have elem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk
    rw [eq, List.mem_append] at elem
    rcases elem with early | later
    · have no := none (k,v) early
      have : (compare k P).isLE = true := by simpa using no
      exact False.elim ((Nat.not_le_of_lt above) (Nat.isLE_compare.mp this))
    · rw [eq, List.pairwise_append] at sorted
      rcases List.mem_cons.mp later with he | rest
      · cases he; exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp sorted.2.1).1 (k,v) rest)
  · rintro ⟨hf,gt,least⟩
    obtain ⟨a,b,eq⟩ := List.append_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hf)
    refine ⟨gt,a,b,eq,?_⟩
    intro e he
    obtain ⟨k,v⟩ := e
    have mem : (k,v) ∈ t.toList := eq ▸ List.mem_append_left _ he
    rw [eq, List.pairwise_append] at sorted
    have lower := sorted.2.2 (k,v) he (f,r) (.head _)
    have before : ¬P < k := fun h => (Nat.not_le_of_lt lower)
      (least k v (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem) h)
    simpa using (Nat.isLE_compare.mpr (Nat.le_of_not_gt before))

end TreeMap

theorem mapRegion_regions (space : AddressSpace) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (hc : region.pageCount ≠ 0) :
    (space.mapRegion start region pageAt).regions =
      ((space.regions.toList.flatMap fun (x : Nat × AddressSpace.Region) =>
          x.2.outside x.1 start region.pageCount).foldl
        (fun (m : Std.TreeMap Nat AddressSpace.Region) (x : Nat × AddressSpace.Region) =>
          m.insert x.1 x.2) {}).insert start region := by
  have : (region.pageCount == 0) = false := by simpa using hc
  simp only [AddressSpace.mapRegion, AddressSpace.unmapPages, this, Bool.false_eq_true, ite_false]

@[simp] theorem slice_pageCount (region : AddressSpace.Region) (offset count : Nat) :
    (region.slice offset count).pageCount = count :=
  rfl

theorem outside_of_apart (region : AddressSpace.Region) {first start count : Nat}
    (h : first + region.pageCount ≤ start ∨ start + count ≤ first) :
    region.outside first start count = [(first, region)] := by
  unfold AddressSpace.Region.outside
  have : (decide (first + region.pageCount ≤ start) || decide (start + count ≤ first)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h
  simp only [this, ite_true]

theorem mem_outside {region q : AddressSpace.Region} {first start count k : Nat}
    (h : (k, q) ∈ region.outside first start count) :
    (k + q.pageCount ≤ start ∨ start + count ≤ k) ∧ first ≤ k ∧
      k + q.pageCount ≤ first + region.pageCount ∧
      (k = first ∨ (k = start + count ∧ 0 < q.pageCount)) := by
  unfold AddressSpace.Region.outside at h
  by_cases hd : first + region.pageCount ≤ start ∨ start + count ≤ first
  · have : (decide (first + region.pageCount ≤ start) || decide (start + count ≤ first)) =
        true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hd
    simp only [this, ite_true, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
  · have : (decide (first + region.pageCount ≤ start) || decide (start + count ≤ first)) =
        false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ite_false, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, ?_, ?_, .inl rfl⟩ <;> (try simp only [slice_pageCount]) <;> omega
      · exact nomatch h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, ?_, ?_, .inr ⟨rfl, ?_⟩⟩ <;> (try simp only [slice_pageCount]) <;> omega
      · exact nomatch h

def Owns (space : AddressSpace) (f : Nat) (r : AddressSpace.Region) : Prop :=
  space.regions[f]? = some r ∧ 0 < r.pageCount ∧
    ∀ k q, space.regions[k]? = some q → k ≠ f → k + q.pageCount ≤ f ∨ f + r.pageCount ≤ k

theorem owns_mapRegion_new (space : AddressSpace) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (hc : 0 < region.pageCount) :
    Owns (space.mapRegion start region pageAt) start region := by
  rw [Owns, mapRegion_regions _ _ _ _ (by omega)]
  refine ⟨by simp, hc, fun k q hk hne => ?_⟩
  rw [Std.TreeMap.getElem?_insert] at hk
  have : ¬compare start k = .eq := fun h => hne (Nat.compare_eq_eq.mp h).symm
  simp only [this, ite_false] at hk
  rcases getElem?_foldl_insert _ _ hk with hmem | hempty
  · obtain ⟨⟨first, reg⟩, -, hpiece⟩ := List.mem_flatMap.mp hmem
    exact (mem_outside hpiece).1
  · simp at hempty

theorem owns_mapRegion_apart {space : AddressSpace} {f : Nat} {r : AddressSpace.Region}
    (h : Owns space f r) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page)
    (hapart : start + region.pageCount ≤ f ∨ f + r.pageCount ≤ start) :
    Owns (space.mapRegion start region pageAt) f r := by
  by_cases hc : region.pageCount = 0
  · rwa [mapRegion_zero _ _ _ _ hc]
  obtain ⟨hf, hpos, hother⟩ := h
  have hsf : start ≠ f := by omega
  have hr : r.outside f start region.pageCount = [(f, r)] := outside_of_apart r (by omega)
  rw [Owns, mapRegion_regions _ _ _ _ hc]
  refine ⟨?_, hpos, ?_⟩
  · rw [Std.TreeMap.getElem?_insert, ite_eq_right_iff.mpr (fun h => absurd (Nat.compare_eq_eq.mp h) hsf)]
    apply getElem?_foldl_insert_of_unique
    · exact List.mem_flatMap.mpr ⟨(f, r), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hf,
        by rw [hr]; exact List.mem_singleton_self _⟩
    · intro w hw
      obtain ⟨⟨first, reg⟩, hreg, hpiece⟩ := List.mem_flatMap.mp hw
      dsimp only at hpiece
      have hreg' := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hreg
      by_cases hfirst : first = f
      · subst hfirst
        rw [hf] at hreg'
        cases hreg'
        rw [hr] at hpiece
        simp only [List.mem_singleton, Prod.mk.injEq] at hpiece
        exact hpiece.2
      · obtain ⟨-, hle, hsub, hkey⟩ := mem_outside hpiece
        rcases hother first reg hreg' hfirst with h1 | h1 <;> omega
  · intro k q hk hne
    rw [Std.TreeMap.getElem?_insert] at hk
    split at hk
    · rename_i heq
      cases hk
      have := Nat.compare_eq_eq.mp heq
      subst this
      omega
    · rcases getElem?_foldl_insert _ _ hk with hmem | hempty
      · obtain ⟨⟨first, reg⟩, hreg, hpiece⟩ := List.mem_flatMap.mp hmem
        dsimp only at hpiece
        have hreg' := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hreg
        by_cases hfirst : first = f
        · subst hfirst
          rw [hf] at hreg'
          cases hreg'
          rw [hr] at hpiece
          simp only [List.mem_singleton, Prod.mk.injEq] at hpiece
          exact absurd hpiece.1 hne
        · obtain ⟨-, hle, hsub, -⟩ := mem_outside hpiece
          rcases hother first reg hreg' hfirst with h1 | h1 <;> omega
      · simp at hempty

theorem owns_mapRegion_suffix {space : AddressSpace} {f : Nat} {r : AddressSpace.Region}
    (own : Owns space f r) (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page)
    (cut : f < region.pageCount) (inside : region.pageCount < f + r.pageCount) :
    Owns (space.mapRegion 0 region pageAt) region.pageCount
      (r.slice (region.pageCount - f) (f + r.pageCount - region.pageCount)) := by
  obtain ⟨entry,pos,others⟩ := own
  have parts : r.outside f 0 region.pageCount =
      [(region.pageCount,r.slice (region.pageCount - f) (f + r.pageCount - region.pageCount))] := by
    simp [AddressSpace.Region.outside, Nat.not_le_of_gt cut,inside,show ¬f + r.pageCount ≤ 0 by omega]
  have away {k q} (member : (k,q) ∈ space.regions.toList.flatMap (fun x =>
      x.2.outside x.1 0 region.pageCount)) :
      (k = region.pageCount ∧ q = r.slice (region.pageCount - f) (f + r.pageCount - region.pageCount)) ∨
        k + q.pageCount ≤ f ∨ f + r.pageCount ≤ k := by
    obtain ⟨⟨first,old⟩,atOld,piece⟩ := List.mem_flatMap.mp member
    have before := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp atOld
    dsimp only at piece
    by_cases same : first = f
    · subst first
      rw [entry] at before
      cases before
      simpa only [parts,List.mem_singleton,Prod.mk.injEq] using Or.inl piece
    · obtain ⟨_,lo,hi,_⟩ := mem_outside piece
      rcases others first old before same with left | right
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
  rw [Owns,mapRegion_regions _ _ _ _ (by omega)]
  refine ⟨?_,by simp; omega,?_⟩
  · rw [Std.TreeMap.getElem?_insert,ite_eq_right (by intro h; have := Nat.compare_eq_eq.mp h; omega)]
    apply getElem?_foldl_insert_of_unique
    · exact List.mem_flatMap.mpr ⟨(f,r),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr entry,
        by rw [parts]; exact List.mem_singleton_self _⟩
    · intro q mem
      rcases away mem with h | lower | upper
      · exact h.2
      · omega
      · omega
  · intro k q found ne
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      have key := Nat.compare_eq_eq.mp same
      cases found
      exact .inl (by omega)
    · rcases getElem?_foldl_insert _ _ found with member | empty
      · rcases away member with h | lower | upper
        · exact (ne h.1).elim
        · exact .inl (by omega)
        · exact .inr (by simp; omega)
      · simp at empty

theorem region?_of_owns {space : AddressSpace} {f : Nat} {r : AddressSpace.Region}
    (h : Owns space f r) {P : Nat} (hlo : f ≤ P) (hhi : P < f + r.pageCount) :
    space.region? P = some (f, r) := by
  obtain ⟨hf, -, hother⟩ := h
  unfold AddressSpace.region?
  rw [getEntryLE?_of_max _ hf hlo]
  · simp [hhi]
  · intro k' v hk' hle
    by_cases hk : k' = f
    · omega
    · rcases hother k' v hk' hk with h1 | h1 <;> omega

theorem mapping?_of_owns {space : AddressSpace} {f : Nat} {r : AddressSpace.Region}
    (h : Owns space f r) {P : Nat} (hlo : f ≤ P) (hhi : P < f + r.pageCount)
    {data : AddressSpace.Page} (hp : space.pages[P]? = some data) :
    space.mapping? P = some (r.mapping (P - f) data) := by
  unfold AddressSpace.mapping?
  rw [Std.TreeMap.get?_eq_getElem?, hp, region?_of_owns h hlo hhi]
  rfl

theorem read_write_key (store : BackingStore) (page offset page' offset' : Nat) (value : UInt8)
    (hoff : offset < BackingStore.pageSize) (hoff' : offset' < BackingStore.pageSize) :
    (store.write page offset value).read page' offset' =
      if page * BackingStore.pageSize + offset = page' * BackingStore.pageSize + offset' then value
      else store.read page' offset' := by
  rw [Memory.read_write _ _ _ _ _ _ hoff hoff']
  by_cases h : page * BackingStore.pageSize + offset = page' * BackingStore.pageSize + offset'
  · rw [ite_eq_left ((Memory.key_eq _ _ _ _ hoff hoff').mp h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((Memory.key_eq _ _ _ _ hoff hoff').mpr h')), ite_eq_right h]

theorem read_writes (first offset page off : Nat) (hoff : off < BackingStore.pageSize) :
    ∀ (bytes : List UInt8) (start : Nat) (store : BackingStore),
      ((bytes.zipIdx start).foldl (fun backing (x : UInt8 × Nat) =>
          backing.write (first + (offset + x.2) / BackingStore.pageSize)
            ((offset + x.2) % BackingStore.pageSize) x.1) store).read page off =
        if first * BackingStore.pageSize + offset + start ≤ page * BackingStore.pageSize + off ∧
            page * BackingStore.pageSize + off <
              first * BackingStore.pageSize + offset + start + bytes.length then
          bytes.getD (page * BackingStore.pageSize + off -
            (first * BackingStore.pageSize + offset + start)) 0
        else store.read page off
  | [], start, store => by
    have : ¬(first * BackingStore.pageSize + offset + start ≤ page * BackingStore.pageSize + off ∧
        page * BackingStore.pageSize + off <
          first * BackingStore.pageSize + offset + start + ([] : List UInt8).length) := by
      simp only [List.length_nil]; omega
    simp only [List.zipIdx_nil, List.foldl_nil, this, ite_false]
  | value :: rest, start, store => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [read_writes first offset page off hoff rest (start + 1),
      read_write_key _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) hoff]
    have key : (first + (offset + start) / BackingStore.pageSize) * BackingStore.pageSize +
        (offset + start) % BackingStore.pageSize =
          first * BackingStore.pageSize + offset + start := by
      unfold BackingStore.pageSize; omega
    rw [key]
    simp only [List.length_cons]
    by_cases here : first * BackingStore.pageSize + offset + start = page * BackingStore.pageSize + off
    · have notRest : ¬(first * BackingStore.pageSize + offset + (start + 1) ≤
          page * BackingStore.pageSize + off ∧ page * BackingStore.pageSize + off <
            first * BackingStore.pageSize + offset + (start + 1) + rest.length) := by omega
      have whole : first * BackingStore.pageSize + offset + start ≤
          page * BackingStore.pageSize + off ∧ page * BackingStore.pageSize + off <
            first * BackingStore.pageSize + offset + start + (rest.length + 1) := by omega
      have index : page * BackingStore.pageSize + off -
          (first * BackingStore.pageSize + offset + start) = 0 := by omega
      rw [ite_eq_right notRest, ite_eq_left here, ite_eq_left whole, index]
      rfl
    · rw [ite_eq_right here]
      by_cases later : first * BackingStore.pageSize + offset + (start + 1) ≤
          page * BackingStore.pageSize + off ∧ page * BackingStore.pageSize + off <
            first * BackingStore.pageSize + offset + (start + 1) + rest.length
      · have whole : first * BackingStore.pageSize + offset + start ≤
            page * BackingStore.pageSize + off ∧ page * BackingStore.pageSize + off <
              first * BackingStore.pageSize + offset + start + (rest.length + 1) := by omega
        have index : page * BackingStore.pageSize + off -
            (first * BackingStore.pageSize + offset + start) =
              (page * BackingStore.pageSize + off -
                (first * BackingStore.pageSize + offset + (start + 1))) + 1 := by omega
        rw [ite_eq_left later, ite_eq_left whole, index]
        rfl
      · have outside : ¬(first * BackingStore.pageSize + offset + start ≤
            page * BackingStore.pageSize + off ∧ page * BackingStore.pageSize + off <
              first * BackingStore.pageSize + offset + start + (rest.length + 1)) := by omega
        rw [ite_eq_right later, ite_eq_right outside]

theorem read_writeRegion (store : BackingStore) (first offset : Nat) (bytes : List UInt8)
    (page off : Nat) (hoff : off < BackingStore.pageSize) :
    (writeRegion store first offset bytes).read page off =
      if first * BackingStore.pageSize + offset ≤ page * BackingStore.pageSize + off ∧
          page * BackingStore.pageSize + off < first * BackingStore.pageSize + offset + bytes.length
      then bytes.getD (page * BackingStore.pageSize + off - (first * BackingStore.pageSize + offset)) 0
      else store.read page off := by
  have := read_writes first offset page off hoff bytes 0 store
  simp only [Nat.add_zero] at this
  exact this

theorem read_writeRegion_below (store : BackingStore) (first offset : Nat) (bytes : List UInt8)
    (page off : Nat) (hoff : off < BackingStore.pageSize) (hbelow : page < first) :
    (writeRegion store first offset bytes).read page off = store.read page off := by
  rw [read_writeRegion _ _ _ _ _ _ hoff, ite_eq_right]
  unfold BackingStore.pageSize at *
  intro h
  have : page * 4096 + off < first * 4096 := by
    have : page + 1 ≤ first := hbelow
    have : (page + 1) * 4096 ≤ first * 4096 := Nat.mul_le_mul_right _ this
    omega
  omega

theorem read_writeRegions_below (first page off : Nat) (hoff : off < BackingStore.pageSize)
    (hbelow : page < first) :
    ∀ (runs : List (Nat × List UInt8)) (store : BackingStore),
      (runs.foldl (fun backing (x : Nat × List UInt8) => writeRegion backing first x.1 x.2)
        store).read page off = store.read page off
  | [], _ => rfl
  | x :: rest, store => by
    rw [List.foldl_cons, read_writeRegions_below first page off hoff hbelow rest,
      read_writeRegion_below _ _ _ _ _ _ hoff hbelow]

theorem mapFresh_space (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    (mapFresh img start pages permissions runs kind growsDown).space =
      img.space.mapPages (start / pageSize) img.backing.nextPage pages permissions kind
        growsDown :=
  rfl

theorem read_mapFresh_below (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool) (page off : Nat)
    (hoff : off < BackingStore.pageSize) (hbelow : page < img.backing.nextPage) :
    (mapFresh img start pages permissions runs kind growsDown).backing.read page off =
      img.backing.read page off := by
  change (runs.foldl (fun backing (x : Nat × List UInt8) =>
      writeRegion backing img.backing.nextPage x.1 x.2)
    (({ img.backing with nextPage := img.backing.nextPage + pages } : BackingStore).clearPages
      img.backing.nextPage pages)).read page off = _
  rw [read_writeRegions_below _ _ _ hoff hbelow, read_clearPages_outside _ _ _ _ _ hoff (by omega)]
  rfl

theorem read_mapFresh_run (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (bytes : List UInt8)
    (kind : AddressSpace.BackingKind) (growsDown : Bool) (j off : Nat)
    (hoff : off < BackingStore.pageSize)
    (hin : j * BackingStore.pageSize + off < bytes.length) :
    (mapFresh img start pages permissions [(0, bytes)] kind growsDown).backing.read
        (img.backing.nextPage + j) off =
      bytes.getD (j * BackingStore.pageSize + off) 0 := by
  change (writeRegion (({ img.backing with nextPage := img.backing.nextPage + pages } :
      BackingStore).clearPages img.backing.nextPage pages) img.backing.nextPage 0 bytes).read
      (img.backing.nextPage + j) off = _
  rw [read_writeRegion _ _ _ _ _ _ hoff, ite_eq_left]
  · congr 1
    rw [Nat.add_mul]
    omega
  · rw [Nat.add_mul]
    omega

def ByteHeld (img : Loader.Image) (f n a : Nat) (b : UInt8) : Prop :=
  ∃ r data bp, Owns img.space f r ∧ r.pageCount = n ∧ f ≤ a / BackingStore.pageSize ∧
    a / BackingStore.pageSize < f + n ∧ img.space.pages[a / BackingStore.pageSize]? = some data ∧
    data.backing = some bp ∧
    (r.mapping (a / BackingStore.pageSize - f) data).pagePermissions.execute = true ∧
    bp < img.backing.nextPage ∧ img.backing.read bp (a % BackingStore.pageSize) = b

theorem ByteHeld.mapping {img : Loader.Image} {f n a : Nat} {b : UInt8} (h : ByteHeld img f n a b) :
    ∃ m, img.space.mappingAt? a = some m ∧ m.pagePermissions.execute = true ∧
      Memory.byte img.space img.backing a = b := by
  obtain ⟨r, data, bp, hown, hn, hlo, hhi, hpage, hbp, hexec, -, hread⟩ := h
  have hm : img.space.mappingAt? a = some (r.mapping (a / BackingStore.pageSize - f) data) :=
    mapping?_of_owns hown hlo (by omega) hpage
  refine ⟨_, hm, hexec, ?_⟩
  rw [Memory.byte, Memory.location_of_mapping _ _ _ bp hm hbp]
  exact hread

theorem ByteHeld.mapFresh_apart {img : Loader.Image} {f n a : Nat} {b : UInt8}
    (h : ByteHeld img f n a b) (start pages : Nat) (permissions : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (growsDown : Bool)
    (hapart : start / pageSize + pages ≤ f ∨ f + n ≤ start / pageSize) :
    ByteHeld (mapFresh img start pages permissions runs kind growsDown) f n a b := by
  obtain ⟨r, data, bp, hown, rfl, hlo, hhi, hpage, hbp, hexec, hlt, hread⟩ := h
  refine ⟨r, data, bp, ?_, rfl, hlo, hhi, ?_, hbp, hexec, ?_, ?_⟩
  · rw [mapFresh_space]
    exact owns_mapRegion_apart hown _ _ _ (by simp only; omega)
  · rw [mapFresh_space]
    unfold AddressSpace.mapPages
    by_cases hc : pages = 0
    · rw [mapRegion_zero _ _ _ _ hc]
      exact hpage
    · rw [mapRegion_pages _ _ _ _ hc,
        ite_eq_right (by simp only [BackingStore.pageSize] at *; omega)]
      exact hpage
  · rw [mapFresh_nextPage]
    exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
  · rw [read_mapFresh_below _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) hlt]
    exact hread

theorem byteHeld_mapFresh (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (bytes : List UInt8) {a : Nat} {b : UInt8}
    (hstart : start % BackingStore.pageSize = 0) (hpages : 0 < pages) (hlo : start ≤ a)
    (hhi : a < start + pages * BackingStore.pageSize) (hexec : permissions.execute = true)
    (hin : a - start < bytes.length) (hb : bytes.getD (a - start) 0 = b)
    (kind : AddressSpace.BackingKind := .other) :
    ByteHeld (mapFresh img start pages permissions [(0, bytes)] kind false)
      (start / BackingStore.pageSize) pages a b := by
  have hj : (a / BackingStore.pageSize - start / BackingStore.pageSize) * BackingStore.pageSize +
      a % BackingStore.pageSize = a - start := by
    simp only [BackingStore.pageSize] at *; omega
  refine ⟨{ pageCount := pages, permissions, kind, growsDown := false },
    { backing := some (img.backing.nextPage +
      (a / BackingStore.pageSize - start / BackingStore.pageSize)) },
    img.backing.nextPage + (a / BackingStore.pageSize - start / BackingStore.pageSize),
    ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [mapFresh_space]
    exact owns_mapRegion_new _ _ _ _ hpages
  · simp only [BackingStore.pageSize] at *; omega
  · simp only [BackingStore.pageSize] at *
    omega
  · rw [mapFresh_space]
    unfold AddressSpace.mapPages
    rw [mapRegion_pages _ _ _ _ (by simp only; omega), ite_eq_left]
    · rfl
    · simp only [Loader.pageSize, BackingStore.pageSize] at *
      omega
  · cases kind <;> simp [AddressSpace.Region.mapping, AddressSpace.Mapping.pagePermissions,
      AddressSpace.BackingKind.advance, hexec]
  · rw [mapFresh_nextPage]
    refine Nat.add_lt_add_left ?_ _
    simp only [BackingStore.pageSize] at *
    omega
  · rw [read_mapFresh_run _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (by rw [hj]; exact hin), hj]
    exact hb

def fileStart (segment : LoadSegment) : Nat :=
  segment.offset - (segment.vaddr - pageStart segment.vaddr)

def filePresent (program : Executable) (segment : LoadSegment) : Nat :=
  min (if segment.permissions.write ∧ segment.filesz < segment.memsz then
      segment.vaddr + segment.filesz - pageStart segment.vaddr
    else segment.fileRegionEnd - pageStart segment.vaddr) (pageAlign program.size - fileStart segment)

def fileBytes (program : Executable) (segment : LoadSegment) : List UInt8 :=
  (List.range (filePresent program segment)).map fun index =>
    program.mappedByte (fileStart segment + index)

theorem mapFile_eq (program : Executable) (img : Loader.Image) (segment : LoadSegment) :
    mapFile program img segment =
      if pageStart segment.vaddr < segment.fileRegionEnd then
        mapFresh img (pageStart segment.vaddr)
          ((segment.fileRegionEnd - pageStart segment.vaddr) / pageSize) segment.permissions
          [(0, fileBytes program segment)] .elfImage
      else img :=
  rfl

theorem pageStart_mod (x : Nat) : pageStart x % BackingStore.pageSize = 0 := by
  unfold pageStart Loader.pageSize
  exact Nat.mul_mod_left _ _

theorem pageAlign_mod (x : Nat) : pageAlign x % BackingStore.pageSize = 0 := by
  unfold pageAlign Loader.pageSize
  exact Nat.mul_mod_left _ _

theorem fileRegionEnd_mod (segment : LoadSegment) :
    segment.fileRegionEnd % BackingStore.pageSize = 0 := by
  unfold LoadSegment.fileRegionEnd
  split
  · exact pageStart_mod _
  · exact pageAlign_mod _

theorem bssEnd_mod (segment : LoadSegment) : segment.bssEnd % BackingStore.pageSize = 0 :=
  pageAlign_mod _

theorem pageStart_le_fileRegionEnd (segment : LoadSegment) :
    pageStart segment.vaddr ≤ segment.fileRegionEnd := by
  unfold LoadSegment.fileRegionEnd
  split
  · exact Nat.le_refl _
  · unfold pageStart pageAlign Loader.pageSize BackingStore.pageSize
    omega

def SegmentHolds (program : Executable) (segment : LoadSegment) (a : Nat) (b : UInt8) : Bool :=
  decide (pageStart segment.vaddr ≤ a) && decide (a < segment.fileRegionEnd) &&
    segment.permissions.execute &&
    decide (a - pageStart segment.vaddr < filePresent program segment) &&
    program.mappedByte (fileStart segment + (a - pageStart segment.vaddr)) == b

def SegmentApart (segment later : LoadSegment) : Bool :=
  decide (max later.fileRegionEnd later.bssEnd ≤ pageStart segment.vaddr) ||
    decide (segment.fileRegionEnd ≤ pageStart later.vaddr)

def LoadsHold (program : Executable) (a : Nat) (b : UInt8) : List LoadSegment → Bool
  | [] => false
  | segment :: later =>
    (SegmentHolds program segment a b && later.all (SegmentApart segment)) ||
      LoadsHold program a b later

theorem byteHeld_mapSegment (program : Executable) (img : Loader.Image) (segment : LoadSegment)
    {a : Nat} {b : UInt8} (h : SegmentHolds program segment a b = true) :
    ByteHeld (mapSegment program img segment) (pageStart segment.vaddr / BackingStore.pageSize)
      ((segment.fileRegionEnd - pageStart segment.vaddr) / BackingStore.pageSize) a b := by
  simp only [SegmentHolds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hlo, hhi⟩, hexec⟩, hin⟩, hb⟩ := h
  have hs := pageStart_mod segment.vaddr
  have he := fileRegionEnd_mod segment
  have hfile := byteHeld_mapFresh (kind := .elfImage) img (pageStart segment.vaddr)
    ((segment.fileRegionEnd - pageStart segment.vaddr) / pageSize) segment.permissions
    (fileBytes program segment) hs
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega) hlo
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega) hexec
    (by simp only [fileBytes, List.length_map, List.length_range]; exact hin)
    (by simp only [fileBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hin, Option.map_some, Option.getD_some]; exact hb)
  unfold mapSegment mapBss
  rw [mapFile_eq, ite_eq_left (show pageStart segment.vaddr < segment.fileRegionEnd by omega)]
  split
  · refine hfile.mapFresh_apart _ _ _ _ _ _ (.inr ?_)
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  · exact hfile

theorem ByteHeld.mapSegment_apart {program : Executable} {img : Loader.Image}
    {segment later : LoadSegment} {a : Nat} {b : UInt8}
    (h : ByteHeld img (pageStart segment.vaddr / BackingStore.pageSize)
      ((segment.fileRegionEnd - pageStart segment.vaddr) / BackingStore.pageSize) a b)
    (hapart : SegmentApart segment later = true) :
    ByteHeld (mapSegment program img later) (pageStart segment.vaddr / BackingStore.pageSize)
      ((segment.fileRegionEnd - pageStart segment.vaddr) / BackingStore.pageSize) a b := by
  simp only [SegmentApart, Bool.or_eq_true, decide_eq_true_eq] at hapart
  have hs := pageStart_mod segment.vaddr
  have he := fileRegionEnd_mod segment
  have hle := pageStart_le_fileRegionEnd segment
  have hs' := pageStart_mod later.vaddr
  have he' := fileRegionEnd_mod later
  have hb' := bssEnd_mod later
  have hle' := pageStart_le_fileRegionEnd later
  have hfile : ByteHeld (mapFile program img later)
      (pageStart segment.vaddr / BackingStore.pageSize)
      ((segment.fileRegionEnd - pageStart segment.vaddr) / BackingStore.pageSize) a b := by
    rw [mapFile_eq]
    split
    · refine h.mapFresh_apart _ _ _ _ _ _ ?_
      simp only [Loader.pageSize, BackingStore.pageSize] at *
      omega
    · exact h
  unfold mapSegment mapBss
  split
  · refine hfile.mapFresh_apart _ _ _ _ _ _ ?_
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  · exact hfile

theorem byteHeld_foldl (program : Executable) {a : Nat} {b : UInt8}
    (g : Loader.Image → LoadSegment → Loader.Image)
    (hg : ∀ img segment, g img segment = mapSegment program img segment) :
    ∀ (segments : List LoadSegment) (img : Loader.Image), LoadsHold program a b segments = true →
      ∃ f n, ByteHeld (segments.foldl g img) f n a b
  | [], _, h => nomatch h
  | segment :: later, img, h => by
    simp only [LoadsHold, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [List.foldl_cons]
    rcases h with ⟨hholds, hall⟩ | hlater
    · refine ⟨pageStart segment.vaddr / BackingStore.pageSize,
        (segment.fileRegionEnd - pageStart segment.vaddr) / BackingStore.pageSize, ?_⟩
      have hheld := byteHeld_mapSegment program img segment hholds
      rw [← hg] at hheld
      generalize g img segment = img' at hheld
      clear hholds
      induction later generalizing img' with
      | nil => exact hheld
      | cons next rest ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hall
        rw [List.foldl_cons]
        refine ih hall.2 _ ?_
        rw [hg]
        exact hheld.mapSegment_apart hall.1
    · exact byteHeld_foldl program g hg later _ hlater

def stackImage (program : Executable) (input : Input) (launch : Launch) (choice : Choice) : Loader.Image :=
  mapFresh { backing := launch.inherited.backing } (layout program input launch choice).bottom
    (((layout program input launch choice).top - (layout program input launch choice).bottom) /
      pageSize)
    { read := true, write := true, execute := program.executableStack }
    ((([(input.execfn, (layout program input launch choice).execfn)] ++
        input.envp.zip (layout program input launch choice).envp ++
        (layout program input launch choice).arguments.zip
          (layout program input launch choice).argv).map
        fun (string, address) => (address - (layout program input launch choice).bottom,
          string ++ [0])) ++
      [((layout program input launch choice).platform -
          (layout program input launch choice).bottom, platformName ++ [0]),
        ((layout program input launch choice).random -
          (layout program input launch choice).bottom, choice.random),
        ((layout program input launch choice).stackPointer -
          (layout program input launch choice).bottom,
          (layout program input launch choice).table.flatMap word)]) (growsDown := true)

theorem image_eq_stack (program : Executable) (input : Input) (launch : Launch) (choice : Choice) :
    let mapped := program.loads.foldl (fun s segment => mapSegment program s
      (segment.shift (bias program choice))) (stackImage program input launch choice)
    let loaded := Loader.image program input launch choice none
    loaded = { mapped with space := { mapped.space with
      programBreak := loaded.space.programBreak, executable := loaded.space.executable,
      imageDataBytes := loaded.space.imageDataBytes, interpreter := loaded.space.interpreter } } :=
  rfl

theorem bias_eq_zero {program : Executable} (htype : program.type ≠ ET_DYN) (choice : Choice) :
    bias program choice = 0 := by
  simp [bias, Executable.isPie, htype]

theorem byteHeld_image (program : Executable) (input : Input) (launch : Launch) (choice : Choice)
    (htype : program.type ≠ ET_DYN) {a : Nat} {b : UInt8}
    (h : LoadsHold program a b (program.loads.map (·.shift 0)) = true) :
    ∃ f n, ByteHeld (Loader.image program input launch choice none) f n a b := by
  have shifted : ∀ img, program.loads.foldl (fun s segment => mapSegment program s
      (segment.shift (bias program choice))) img =
      (program.loads.map (·.shift 0)).foldl (mapSegment program) img := by
    intro img
    rw [bias_eq_zero htype, List.foldl_map]
  obtain ⟨f, n, held⟩ := byteHeld_foldl program (mapSegment program) (fun _ _ => rfl) _
    (stackImage program input launch choice) h
  rw [← shifted] at held
  rw [image_eq_stack program input launch choice]
  exact ⟨f, n, held⟩

theorem build_space (p : Machine.Platform) (program : Executable) (input : Input)
    (launch : Launch) (choice : Choice) (tid : Tid) :
    (build p program input launch choice tid none).external.space? ⟨0⟩ =
      some (Loader.image program input launch choice none).space :=
  rfl

theorem build_backing (p : Machine.Platform) (program : Executable) (input : Input)
    (launch : Launch) (choice : Choice) (tid : Tid) :
    (build p program input launch choice tid none).external.backing =
      (Loader.image program input launch choice none).backing :=
  rfl

def CodeByteLoaded (program : Executable) (x : BitVec 64 × UInt8) : Bool :=
  decide (x.1.toNat < Memory.userLimit) &&
    LoadsHold program x.1.toNat x.2 (program.loads.map (·.shift 0))

def CodeLoaded {α : Type} [Elf.ByteSource α] (file : α) (code : X86.UserProcess.CodeMap) : Bool :=
  match LinuxUserPrelude.readExecutable file with
  | .ok program =>
    program.type != ET_DYN && program.interpreterHeader.isNone && code.all (CodeByteLoaded program)
  | .error _ => false

def EntryOf {α : Type} [Elf.ByteSource α] (file : α) (a : BitVec 64) : Bool :=
  match LinuxUserPrelude.readExecutable file with
  | .ok program =>
    program.type != ET_DYN && program.interpreterHeader.isNone && BitVec.ofNat 64 program.entry == a
  | .error _ => false

theorem codeInSpace_of_build {img : X86Proofs.VM.Image KernelData} (p : Machine.Platform)
    (program : Executable) (input : Input) (launch : Launch) (choice : Choice) (tid : Tid)
    (htype : program.type ≠ ET_DYN) (hcode : ∀ x ∈ img.code, CodeByteLoaded program x = true) :
    CodeInSpace img (build p program input launch choice tid none).external ⟨0⟩ := by
  refine ⟨_, build_space p program input launch choice tid, fun x hx => ?_⟩
  have h := hcode x hx
  simp only [CodeByteLoaded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlimit, hloads⟩ := h
  obtain ⟨f, n, hheld⟩ := byteHeld_image program input launch choice htype hloads
  obtain ⟨m, hm, hexec, hbyte⟩ := hheld.mapping
  exact ⟨hlimit, m, hm, hexec, by rw [build_backing]; exact hbyte⟩

theorem load_ok {p : Machine.Platform} {program : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {t : Tid} {s : KernelState}
    (h : Loader.load p program input launch choice t = .ok s)
    (static : program.interpreterHeader = none) :
    Loader.failure program input launch choice none = none ∧
      s = build p program input launch choice t none := by
  have opened : openLaunchInterpreter program launch = .ok none := by
    simp [openLaunchInterpreter, Executable.interpreterPath, static] <;> rfl
  unfold Loader.load at h
  split at h
  · exact nomatch h
  cases early : (layout program input launch choice).launchFailure program input launch with
  | some reason => simp [early] at h
  | none =>
    cases late : (layout program input launch choice).imageFailure program launch choice none with
    | some reason => simp [early, opened, late] at h
    | none =>
      cases tail : mainTailFailure program input launch with
      | some reason => simp [early, opened, late, tail] at h
      | none =>
        simp [early, opened, late, tail] at h
        exact ⟨by simp [Loader.failure, Layout.failure, early, late], h.symm⟩

theorem load_of_checks {p : Machine.Platform} {program : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {t : Tid}
    (tid : ¬(t.val = 0 ∨ t.val ≥ pidMaxLimit)) (static : program.interpreterHeader.isNone = true)
    (passed : Loader.failure program input launch choice none = none)
    (tail : mainTailFailure program input launch = none) :
    Loader.load p program input launch choice t = .ok (build p program input launch choice t none) := by
  have static : program.interpreterHeader = none := Option.isNone_iff_eq_none.mp static
  have opened : openLaunchInterpreter program launch = .ok none := by
    simp [openLaunchInterpreter, Executable.interpreterPath, static] <;> rfl
  have ⟨early, late⟩ : (layout program input launch choice).launchFailure program input launch = none ∧
      (layout program input launch choice).imageFailure program launch choice none = none := by
    unfold Loader.failure Layout.failure at passed
    cases h1 : (layout program input launch choice).launchFailure program input launch <;> simp_all
  unfold Loader.load
  rw [ite_eq_right tid]
  simp only [early, opened, late, tail]

theorem load_ok_eq_build {p : Machine.Platform} {program : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {t : Tid} {s : KernelState}
    (h : Loader.load p program input launch choice t = .ok s)
    (static : program.interpreterHeader = none) :
    s = build p program input launch choice t none :=
  (load_ok h static).2

theorem load_ok_build {p : Machine.Platform} {program : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {t : Tid} {s : KernelState}
    (h : Loader.load p program input launch choice t = .ok s) :
    ∃ interpreter, s = build p program input launch choice t interpreter := by
  unfold Loader.load at h
  split at h
  · exact nomatch h
  cases early : (layout program input launch choice).launchFailure program input launch with
  | some reason => simp [early] at h
  | none =>
    cases opened : openLaunchInterpreter program launch with
    | error reason => simp [early, opened] at h
    | ok interpreter =>
      refine ⟨interpreter, ?_⟩
      cases late : (layout program input launch choice).imageFailure program launch choice
          interpreter with
      | some reason => simp [early, opened, late] at h
      | none =>
        cases tail : mainTailFailure program input launch with
        | some reason => simp [early, opened, late, tail] at h
        | none =>
          simp [early, opened, late, tail] at h
          exact h.symm

theorem failure_of_load {p : Machine.Platform} {program : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {t : Tid} {s : KernelState}
    (h : Loader.load p program input launch choice t = .ok s) :
    ∃ interpreter, Loader.failure program input launch choice interpreter = none := by
  unfold Loader.load at h
  split at h
  · exact nomatch h
  cases early : (layout program input launch choice).launchFailure program input launch with
  | some reason => simp [early] at h
  | none =>
    cases opened : openLaunchInterpreter program launch with
    | error reason => simp [early, opened] at h
    | ok interpreter =>
      refine ⟨interpreter, ?_⟩
      cases late : (layout program input launch choice).imageFailure program launch choice
          interpreter with
      | some reason => simp [early, opened, late] at h
      | none => simp [Loader.failure, Layout.failure, early, late]

theorem codeInSpace_of_loadedWith {α : Type} [Elf.ByteSource α] {img : X86Proofs.VM.Image KernelData}
    {p : Machine.Platform} {file : α} {input : Input} {launch : Launch} {s : KernelState} {t : Tid}
    (h : LinuxUserPrelude.LoadedWith p file input launch s t)
    (hcode : CodeLoaded file img.code = true) :
    CodeInSpace img s.external ⟨0⟩ := by
  obtain ⟨program, choice, hread, -, hload⟩ := h
  simp only [CodeLoaded, hread, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none,
    List.all_eq_true] at hcode
  have hs := load_ok_eq_build hload hcode.1.2
  subst hs
  exact codeInSpace_of_build _ program input launch choice t hcode.1.1 hcode.2

end LinuxUserProofs.VM
