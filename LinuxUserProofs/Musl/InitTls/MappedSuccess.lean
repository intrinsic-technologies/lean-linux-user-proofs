import LinuxUserProofs.Memory.AddressSpace
import LinuxUserProofs.Memory.Regions
import LinuxUserProofs.Musl.InitTls.MappedProof

namespace LinuxUserProofs.Musl.InitTls
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM

section Fresh

private theorem region?_eq (sp : AddressSpace) (P : Nat) :
    sp.region? P = (sp.regions.getEntryLE? P).filter fun x => P < x.1 + x.2.pageCount := rfl

private theorem mapping?_eq (sp : AddressSpace) (P : Nat) :
    sp.mapping? P = (sp.pages[P]?).bind fun data =>
      (sp.region? P).bind fun x => some (x.2.mapping (P - x.1) data) := by
  rw [← Std.TreeMap.get?_eq_getElem?]; rfl

private theorem findRev_spec {β : Type} (l : List (Nat × β)) (P f : Nat) (r : β)
    (sorted : l.Pairwise (fun a b => a.1 < b.1))
    (found : l.findRev? (fun x => (compare x.1 P).isLE) = some (f,r)) :
    (f,r) ∈ l ∧ f ≤ P ∧ ∀ k q, (k,q) ∈ l → k ≤ P → k ≤ f := by
  induction l with
  | nil => cases found
  | cons x tail ih =>
    rw [List.pairwise_cons] at sorted
    simp only [List.findRev?] at found
    cases rest : tail.findRev? (fun x => (compare x.1 P).isLE) with
    | some y =>
      simp only [rest] at found
      cases found
      obtain ⟨member, bound, maximal⟩ := ih sorted.2 rest
      refine ⟨List.mem_cons_of_mem _ member, bound, ?_⟩
      intro k q mem le
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        have lt := sorted.1 _ member
        omega
      · exact maximal k q mem le
    | none =>
      simp only [rest] at found
      split at found
      · rename_i allowed
        cases found
        refine ⟨List.mem_cons_self, Nat.isLE_compare.mp allowed, ?_⟩
        intro k q mem le
        rcases List.mem_cons.mp mem with eq | mem
        · cases eq; exact Nat.le_refl _
        · have no := rest
          rw [List.findRev?_eq_find?_reverse, List.find?_eq_none] at no
          have bad := no (k,q) (List.mem_reverse.mpr mem)
          exact False.elim (bad (Nat.isLE_compare.mpr le))
      · cases found

private theorem entryLE_spec {β : Type} (t : Std.TreeMap Nat β) (P f : Nat) (r : β)
    (found : t.getEntryLE? P = some (f,r)) :
    t[f]? = some r ∧ f ≤ P ∧ ∀ k q, t[k]? = some q → k ≤ P → k ≤ f := by
  have eq : t.getEntryLE? P = t.toList.findRev? (fun x => (compare x.1 P).isLE) := by
    change Std.DTreeMap.Internal.Impl.Const.getEntryLE? P t.inner.inner = _
    rw [Std.DTreeMap.Internal.Impl.Const.getEntryLE?_eq_map,
      Std.DTreeMap.Internal.Impl.getEntryLE?_eq_findRev? t.inner.wf.ordered]
    change _ = (Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner).findRev? _
    rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.findRev?_eq_find?_reverse,
      List.findRev?_eq_find?_reverse, ← List.map_reverse, List.find?_map]
    rfl
  rw [eq] at found
  have sorted := (Std.TreeMap.ordered_keys_toList (t := t)).imp (fun h => Nat.compare_eq_lt.mp h)
  obtain ⟨mem, bound, maximal⟩ := findRev_spec t.toList P f r sorted found
  exact ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem, bound,
    fun k q hk le => maximal k q (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk) le⟩

private theorem flatMap_self {γ : Type} (l : List γ) (g : γ → List γ) (h : ∀ x ∈ l, g x = [x]) :
    l.flatMap g = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

private theorem refold {β : Type} (t : Std.TreeMap Nat β) (k : Nat) :
    (t.toList.foldl (fun (m : Std.TreeMap Nat β) (x : Nat × β) => m.insert x.1 x.2) {})[k]? = t[k]? := by
  cases hk : t[k]? with
  | some v =>
    apply getElem?_foldl_insert_of_unique _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk)
    intro w hw
    have := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hw
    exact Option.some.inj (this.symm.trans hk)
  | none =>
    cases hn : (t.toList.foldl (fun (m : Std.TreeMap Nat β) (x : Nat × β) => m.insert x.1 x.2) {})[k]? with
    | none => rfl
    | some v =>
      rcases getElem?_foldl_insert _ _ hn with hm | he
      · have := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
        rw [hk] at this; cases this
      · simp at he

private theorem unmapped_apart {sp : AddressSpace} {start count : Nat} (h : sp.Unmapped start count)
    (pos : 0 < count) {f : Nat} {r : AddressSpace.Region} (hf : sp.regions[f]? = some r) :
    f + r.pageCount ≤ start ∨ start + count ≤ f := by
  have test := List.all_eq_true.mp h (f, r) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hf)
  have nz : (count == 0) = false := by simp; omega
  simpa only [nz, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] using test

variable {sp : AddressSpace} {start first count : Nat} {perms : AddressSpace.Permissions}

private abbrev freshRegion (count : Nat) (perms : AddressSpace.Permissions) : AddressSpace.Region :=
  { pageCount := count, permissions := perms, kind := .privateAnonymous, growsDown := false }

private abbrev freshSpace (sp : AddressSpace) (start first count : Nat) (perms : AddressSpace.Permissions) :
    AddressSpace :=
  sp.mapPages start first count perms .privateAnonymous false

private theorem fresh_regions (h : sp.Unmapped start count) (pos : 0 < count) (k : Nat) :
    (freshSpace sp start first count perms).regions[k]? =
      if k = start then some (freshRegion count perms) else sp.regions[k]? := by
  change (sp.mapRegion start (freshRegion count perms) _).regions[k]? = _
  rw [mapRegion_regions _ _ _ _ (by simp; omega), Std.TreeMap.getElem?_insert]
  have pieces : (sp.regions.toList.flatMap fun (x : Nat × AddressSpace.Region) =>
      x.2.outside x.1 start (freshRegion count perms).pageCount) = sp.regions.toList := by
    apply flatMap_self
    intro x hx
    exact outside_of_apart x.2 (unmapped_apart h pos (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx))
  rw [pieces, refold]
  by_cases e : k = start
  · subst e; simp
  · have : ¬compare start k = .eq := fun h' => e (Nat.compare_eq_eq.mp h').symm
    simp only [this, ite_false, e]

private theorem fresh_region? (h : sp.Unmapped start count) (pos : 0 < count) {P f : Nat}
    {r : AddressSpace.Region} (old : sp.region? P = some (f, r)) :
    (freshSpace sp start first count perms).region? P = some (f, r) ∧
      ¬(start ≤ P ∧ P < start + count) := by
  rw [region?_eq, Option.filter_eq_some_iff] at old
  obtain ⟨found, within⟩ := old
  simp only [decide_eq_true_eq] at within
  obtain ⟨hf, le, maximal⟩ := entryLE_spec _ _ _ _ found
  have side := unmapped_apart h pos hf
  have outside : ¬(start ≤ P ∧ P < start + count) := by omega
  refine ⟨?_, outside⟩
  rw [region?_eq, Option.filter_eq_some_iff]
  refine ⟨getEntryLE?_of_max _ ?_ le ?_, by simpa using within⟩
  · rw [fresh_regions h pos, ite_eq_right (by omega)]; exact hf
  · intro k v hk hle
    rw [fresh_regions h pos] at hk
    split at hk
    · omega
    · exact maximal k v hk hle

theorem fresh_mapping_old (h : sp.Unmapped start count) (pos : 0 < count) {P : Nat}
    {mp : AddressSpace.Mapping} (old : sp.mapping? P = some mp) :
    (freshSpace sp start first count perms).mapping? P = some mp ∧ ¬(start ≤ P ∧ P < start + count) := by
  rw [mapping?_eq] at old
  obtain ⟨data, hdata, rest⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨⟨f, r⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨region, outside⟩ := fresh_region? (first := first) (perms := perms) h pos hr
  refine ⟨?_, outside⟩
  have pages : (freshSpace sp start first count perms).pages[P]? = sp.pages[P]? := by
    change (sp.mapRegion start (freshRegion count perms) _).pages[P]? = _
    rw [mapRegion_pages _ _ _ _ (by simp; omega), ite_eq_right outside]
  rw [mapping?_eq, pages, hdata, region]
  exact eq

theorem fresh_mapping_new (pos : 0 < count) {P : Nat} (lo : start ≤ P) (hi : P < start + count) :
    (freshSpace sp start first count perms).mapping? P =
      some ((freshRegion count perms).mapping (P - start) { backing := some (first + (P - start)) }) := by
  have owns := owns_mapRegion_new sp start (freshRegion count perms)
    (fun offset => ({ backing := some (first + offset) } : AddressSpace.Page)) pos
  apply mapping?_of_owns owns lo hi
  change (sp.mapRegion start (freshRegion count perms) _).pages[P]? = _
  rw [mapRegion_pages _ _ _ _ (by simp; omega), ite_eq_left ⟨lo, hi⟩]

private theorem fresh_region_outside (h : sp.Unmapped start count) (pos : 0 < count) {P : Nat}
    (out : ¬(start ≤ P ∧ P < start + count)) :
    (freshSpace sp start first count perms).region? P = sp.region? P := by
  cases old : sp.region? P with
  | some entry =>
    obtain ⟨f,r⟩ := entry
    exact (fresh_region? h pos old).1
  | none =>
    cases new : (freshSpace sp start first count perms).region? P with
    | none => rfl
    | some entry =>
      obtain ⟨f,r⟩ := entry
      rw [region?_eq, Option.filter_eq_some_iff] at new
      obtain ⟨entry,limit⟩ := new
      have inside := of_decide_eq_true limit
      obtain ⟨has,bound,maximal⟩ := entryLE_spec _ _ _ _ entry
      rw [fresh_regions h pos] at has
      split at has
      · rename_i same
        cases has
        exact False.elim (out ⟨same ▸ bound,same ▸ inside⟩)
      · have before : sp.regions.getEntryLE? P = some (f,r) := by
          apply getEntryLE?_of_max _ has bound
          intro j v hj le
          by_cases eq : j = start
          · subst j
            exact maximal _ _ ((fresh_regions h pos _).trans (ite_eq_left rfl)) le
          · exact maximal _ _ ((fresh_regions h pos _).trans ((ite_eq_right eq).trans hj)) le
        rw [region?_eq, before] at old
        simp only [Option.filter_some,limit,↓reduceIte] at old
        contradiction

theorem fresh_mapping_outside (h : sp.Unmapped start count) (pos : 0 < count) {P : Nat}
    (out : ¬(start ≤ P ∧ P < start + count)) :
    (freshSpace sp start first count perms).mapping? P = sp.mapping? P := by
  have pages : (freshSpace sp start first count perms).pages[P]? = sp.pages[P]? := by
    change (sp.mapRegion start (freshRegion count perms) _).pages[P]? = _
    rw [mapRegion_pages _ _ _ _ (by simp; omega), ite_eq_right out]
  rw [mapping?_eq, mapping?_eq, pages, fresh_region_outside h pos out]


private theorem entryLT_prev {β : Type} (t : Std.TreeMap Nat β) {P : Nat} {r : β}
    (pos : 0 < P) (found : t[P-1]? = some r) : t.getEntryLT? P = some (P-1,r) := by
  have list : t.getEntryLT? P = t.toList.findRev? (fun x => (compare x.1 P).isLT) := by
    change Std.DTreeMap.Internal.Impl.Const.getEntryLT? P t.inner.inner = _
    rw [Std.DTreeMap.Internal.Impl.Const.getEntryLT?_eq_map,
      Std.DTreeMap.Internal.Impl.getEntryLT?_eq_findRev? t.inner.wf.ordered]
    change _ = (Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner).findRev? _
    rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.findRev?_eq_find?_reverse,
      List.findRev?_eq_find?_reverse, ← List.map_reverse, List.find?_map]
    rfl
  have expected := getEntryLE?_of_max t found (Nat.le_refl (P-1)) (fun _ _ _ h => h)
  rw [LinuxUserProofs.Memory.Regions.getEntryLE?_eq_findRev?] at expected
  rw [list, ←expected]
  congr 1
  funext x
  rw [Bool.eq_iff_iff]
  simp only [Ordering.isLT_iff_eq_lt, Nat.compare_eq_lt,decide_eq_true_eq]
  omega

private theorem pages_mem_fresh (sp : AddressSpace) (start first count : Nat)
    (perms : AddressSpace.Permissions) (pos : 0 < count) (p : Nat) (hp : p ∈ sp.pages) :
    p ∈ (freshSpace sp start first count perms).pages := by
  have someOld := Std.TreeMap.isSome_getElem?_iff_mem.mpr hp
  apply Std.TreeMap.isSome_getElem?_iff_mem.mp
  change ((sp.mapRegion start (freshRegion count perms) _).pages[p]?).isSome = true
  rw [mapRegion_pages _ _ _ _ (by simp; omega)]
  split
  · rfl
  · exact someOld

theorem location_before_fresh {x page off : Nat} (empty : sp.Unmapped start count)
    (pos : 0 < count) (old : page < first)
    (located : Memory.location (freshSpace sp start first count perms) x = some (page,off)) :
    Memory.location sp x = some (page,off) := by
  let P := x / BackingStore.pageSize
  by_cases inside : start ≤ P ∧ P < start + count
  · have mp := fresh_mapping_new (sp := sp) (first := first) (perms := perms) pos inside.1 inside.2
    have loc := Memory.location_of_mapping _ x _ _ mp rfl
    have eq := congrArg Prod.fst (Option.some.inj (loc.symm.trans located))
    change first + (P - start) = page at eq
    omega
  · cases found : (freshSpace sp start first count perms).mapping? P with
    | none =>
      change Option.map _ (((freshSpace sp start first count perms).mapping? P).bind _) = _ at located
      simp [found] at located
    | some mp =>
      have prev := (fresh_mapping_outside empty pos inside).symm.trans found
      change Option.map _ ((sp.mapping? P).bind _) = _
      change Option.map _ (((freshSpace sp start first count perms).mapping? P).bind _) = _ at located
      simpa only [found,prev] using located

end Fresh

section Mapped

theorem mapFresh_current {k : KernelData} {task : Task} {sp : AddressSpace}
    (taskAt : k.currentTask? = some task) (spaceAt : k.space? task.space = some sp)
    (start count : Nat) (perms : AddressSpace.Permissions) :
    let m := k.mapFreshPages task.space start count perms .privateAnonymous false
    m.currentSpace? = some (freshSpace sp start k.backing.nextPage count perms) ∧
      m.backing = ({ k.backing with nextPage := k.backing.nextPage + count } : BackingStore).clearPages
        k.backing.nextPage count ∧
      m.current = k.current ∧ m.tasks = k.tasks := by
  have cmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
    cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]
  letI : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) := {
    eq_swap := by intro a b; rw [cmp, cmp]; exact Std.OrientedCmp.eq_swap
    isLE_trans := by intro a b c; rw [cmp, cmp, cmp]; exact Std.TransCmp.isLE_trans }
  refine ⟨?_, rfl, rfl, rfl⟩
  have taskAt' : (k.mapFreshPages task.space start count perms .privateAnonymous false).currentTask? = some task :=
    taskAt
  change (k.mapFreshPages task.space start count perms .privateAnonymous false).currentTask?.bind _ = _
  rw [taskAt', Option.bind_some]
  change (k.spaces.modify task.space _).get? task.space = _
  have oldAt : k.spaces[task.space]? = some sp := spaceAt
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self, oldAt]
  rfl

open LinuxUserProofs.Memory (accessiblePrefix_eq_accessiblePrefixScan accessiblePrefixScan getElem?_mappings)

theorem grows_before_mapFreshPages {k : KernelData} {task : Task} {sp : AddressSpace}
    {start count x : Nat} {limits : ResourceLimits} {lo n : Nat}
    {perms kind} (current : k.currentTask? = some task) (space : k.space? task.space = some sp)
    (empty : sp.Unmapped start count) (pos : 0 < count)
    (positivePage : 0 < x / BackingStore.pageSize)
    (before : ∃ m, sp.mapping? (x / BackingStore.pageSize - 1) = some m)
    (grows : StackGrowth.outcome
      (k.mapFreshPages task.space start count ⟨true,true,false⟩) task.space limits x = .grows lo n perms kind) :
    StackGrowth.outcome k task.space limits x = .grows lo n perms kind := by
  let rw : AddressSpace.Permissions := ⟨true,true,false⟩
  let P := x / BackingStore.pageSize
  let first := k.backing.nextPage
  let dst := freshSpace sp start first count rw
  let after := k.mapFreshPages task.space start count rw
  have atTask : after.currentTask? = some task := current
  have sel : after.space? task.space = some dst := by
    have eq := (mapFresh_current current space start count rw).1
    change after.currentTask?.bind _ = _ at eq
    simpa only [atTask,Option.bind_some] using eq
  have h : StackGrowth.outcome after task.space limits x = .grows lo n perms kind := grows
  have absent := stackGrowth_grows_unmapped sel h
  rw [Std.TreeMap.contains_eq_isSome_getElem?,getElem?_mappings] at absent
  have absentOld : sp.mappings.contains P = false := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?,getElem?_mappings]
    cases was : sp.mapping? P with
    | none => rfl
    | some r =>
      have same := (fresh_mapping_old (first := first) (perms := rw) empty pos was).1
      change (dst.mapping? P).isSome = false at absent
      rw [same] at absent
      contradiction
  obtain ⟨prev,was⟩ := before
  have prevOld : sp.mappings[P-1]? = some prev := (getElem?_mappings ..).trans was
  have prevNew : dst.mappings[P-1]? = some prev :=
    (getElem?_mappings ..).trans (fresh_mapping_old empty pos was).1
  refine stackGrowth_grows_of_le_pages space sel rfl rfl absentOld
    ((entryLT_prev sp.mappings positivePage prevOld).trans (entryLT_prev dst.mappings positivePage prevNew).symm)
    ?_ (userPageCount_le_of_subset (pages_mem_fresh sp start first count rw pos)) h
  intro f r upper down
  obtain ⟨atF,above,minimal⟩ := (entryGT_iff dst.mappings P f r).mp upper
  rw [getElem?_mappings] at atF
  have outside : ¬(start ≤ f ∧ f < start+count) := by
    rintro ⟨a,b⟩
    have fresh : dst.mapping? f = _ := fresh_mapping_new (first := first) (sp := sp) (perms := rw) pos a b
    rw [fresh] at atF
    cases atF
    contradiction
  have eq := fresh_mapping_outside (first := first) (perms := rw) empty pos outside
  have prior := eq.symm.trans atF
  refine ⟨(entryGT_iff sp.mappings P f r).mpr ⟨(getElem?_mappings ..).trans prior,above,?_⟩,?_⟩
  · intro j v hj pj
    rw [getElem?_mappings] at hj
    exact minimal j v ((getElem?_mappings ..).trans (fresh_mapping_old empty pos hj).1) pj
  · exact (fresh_region_outside empty pos outside).symm

theorem allocated_geometry {c : InitTlsCall} {s : InitTlsSyms} {y : KernelState} {addr : Nat}
    {mapped : KernelData} {code : CodeMap} (allocated : c.Allocated s y addr mapped)
    (ok : TlsNeedsMapping s code c) :
    addr % BackingStore.pageSize = 0 ∧
      addr + Syscalls.Memory.Range.byteLength (c.tlsSize s) ≤ Syscalls.Memory.Range.taskSize ∧
      (Memory.space y.external).Unmapped (addr / BackingStore.pageSize)
        (Syscalls.Memory.Range.pageCount (c.tlsSize s)) ∧
      (c.tlsSize s).toNat ≤ Syscalls.Memory.Range.byteLength (c.tlsSize s) ∧
      0 < Syscalls.Memory.Range.pageCount (c.tlsSize s) := by
  let len := c.tlsSize s
  let a := Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs len)
  have h : a.Candidate (Memory.space y.external) y.external.placementFloor addr := allocated.2.1
  have notFixed : ¬a.fixed = true :=
    (by decide +kernel : ¬(Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).fixed = true)
  have limit : a.addressLimit = Syscalls.Memory.Range.taskSize :=
    (by decide +kernel : (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).addressLimit =
      Syscalls.Memory.Range.taskSize)
  have large : builtinTlsSize < len.toNat := ok.large
  unfold builtinTlsSize at large
  have cover : len.toNat ≤ Syscalls.Memory.Range.byteLength len := by
    change len.toNat ≤ ((len.toNat + 4096 - 1) / 4096) * 4096
    omega
  have positive : 0 < Syscalls.Memory.Range.pageCount len := by
    change 0 < (len.toNat + 4096 - 1) / 4096
    omega
  have bytes : 0 < Syscalls.Memory.Range.byteLength len := by
    change 0 < Syscalls.Memory.Range.pageCount len * 4096
    omega
  rw [Syscalls.Memory.Mmap.Arguments.Candidate, ite_eq_right notFixed, limit,
    ite_eq_left (show 0 < Syscalls.Memory.Range.byteLength a.length ∧
      Syscalls.Memory.Range.byteLength a.length ≤ Syscalls.Memory.Range.taskSize from ⟨bytes, ok.request⟩)] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2, cover, positive⟩

end Mapped

section Transfer

private theorem location_congr {sp sp' : AddressSpace} {x : Nat}
    (h : sp'.mappingAt? x = sp.mappingAt? x) : Memory.location sp' x = Memory.location sp x := by
  show Option.map _ (Option.bind (sp'.mappingAt? x) _) = Option.map _ (Option.bind (sp.mappingAt? x) _)
  rw [h]

private abbrev rw : AddressSpace.Permissions := ⟨true, true, false⟩

private theorem fresh_allows (n first : Nat) (access : Helpers.Memory_Access_Type)
    (h : access = .Memory_Read ∨ access = .Memory_Write) :
    (((freshRegion count rw).mapping n { backing := some first }).pagePermissions.allows
      (LinuxUser.Machine.Platform.access access)) = true := by
  rcases h with rfl | rfl <;> rfl

variable {sp : AddressSpace} {K : KernelData} {start first count : Nat}

private theorem old_byte (hK : Memory.space K = freshSpace sp start first count rw)
    (empty : sp.Unmapped start count) (pos : 0 < count) {x : Nat} {mp : AddressSpace.Mapping}
    (old : sp.mappingAt? x = some mp) :
    (Memory.space K).mappingAt? x = some mp ∧ Memory.location (Memory.space K) x = Memory.location sp x ∧
      ¬(start ≤ x / BackingStore.pageSize ∧ x / BackingStore.pageSize < start + count) := by
  obtain ⟨same, outside⟩ := fresh_mapping_old (first := first) (perms := rw) empty pos old
  have eq : (Memory.space K).mappingAt? x = sp.mappingAt? x := by
    rw [hK]; exact same.trans old.symm
  exact ⟨eq.trans old, location_congr eq, outside⟩

private theorem fresh_byte (hK : Memory.space K = freshSpace sp start first count rw)
    (pos : 0 < count) {x : Nat} (lo : start ≤ x / BackingStore.pageSize)
    (hi : x / BackingStore.pageSize < start + count) :
    (∀ access, access = .Memory_Read ∨ access = .Memory_Write → ∃ mp,
      (Memory.space K).mappingAt? x = some mp ∧
        mp.pagePermissions.allows (LinuxUser.Machine.Platform.access access) = true) ∧
      Memory.location (Memory.space K) x =
        some (first + (x / BackingStore.pageSize - start), x % BackingStore.pageSize) := by
  have map : (Memory.space K).mappingAt? x = some ((freshRegion count rw).mapping
      (x / BackingStore.pageSize - start) { backing := some (first + (x / BackingStore.pageSize - start)) }) := by
    rw [hK]; exact fresh_mapping_new pos lo hi
  exact ⟨fun access h => ⟨_, map, fresh_allows _ _ access h⟩, Memory.location_of_mapping _ _ _ _ map rfl⟩

def MappedRange (sp : AddressSpace) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, ∃ mp, sp.mappingAt? (a.toNat + i) = some mp

theorem MappedRange.of_accessible {m : KernelData} {access a n} (h : Accessible access m a n) :
    MappedRange (Memory.space m) a n := fun i hi => (h i hi).imp fun _ h => h.1

private theorem toNat_add_ofNat {a : BitVec 64} {n i : Nat} (low : a.toNat + n ≤ Memory.userLimit)
    (hi : i < n) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  have : Memory.userLimit = 2 ^ 47 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]

variable (hK : Memory.space K = freshSpace sp start first count rw)
  (empty : sp.Unmapped start count) (pos : 0 < count)
include hK empty pos

theorem fresh_accessible {access a n} (h : ∀ i < n, ∃ mp, sp.mappingAt? (a.toNat + i) = some mp ∧
      mp.pagePermissions.allows (LinuxUser.Machine.Platform.access access) = true) :
    Accessible access K a n := by
  intro i hi
  obtain ⟨mp, found, allows⟩ := h i hi
  exact ⟨mp, (old_byte hK empty pos found).1, allows⟩

theorem fresh_noFilePages {a : BitVec 64} {n : Nat} (nonempty : 0 < n)
    (mapped : MappedRange sp a n) (old : NoFilePages sp a.toNat n) :
    NoFilePages (Memory.space K) a.toNat n := by
  intro page lo hi mp found
  let i := page * BackingStore.pageSize - a.toNat
  change a.toNat / 4096 ≤ page at lo
  change page ≤ (a.toNat + n - 1) / 4096 at hi
  have inside : i < n := by change page * 4096 - a.toNat < n; omega
  have index : (a.toNat + i) / BackingStore.pageSize = page := by
    change (a.toNat + (page * 4096 - a.toNat)) / 4096 = page
    omega
  obtain ⟨prev, lookup⟩ := mapped i inside
  have same := (old_byte hK empty pos lookup).1
  change sp.mapping? ((a.toNat + i) / BackingStore.pageSize) = some prev at lookup
  change (Memory.space K).mapping? ((a.toNat + i) / BackingStore.pageSize) = some prev at same
  rw [index] at lookup same
  exact Option.some.inj (found.symm.trans same) ▸ old page lo hi prev lookup

theorem fresh_apart {a b : BitVec 64} {n k : Nat} {m : KernelData} (hm : Memory.space m = sp)
    (la : a.toNat + n ≤ Memory.userLimit) (lb : b.toNat + k ≤ Memory.userLimit)
    (ma : MappedRange sp a n) (mb : MappedRange sp b k) (h : Apart m a n b k) : Apart K a n b k := by
  intro i hi j hj cell ha hb
  obtain ⟨mpa, fa⟩ := ma i hi
  obtain ⟨mpb, fb⟩ := mb j hj
  rw [toNat_add_ofNat la hi, (old_byte hK empty pos fa).2.1] at ha
  rw [toNat_add_ofNat lb hj, (old_byte hK empty pos fb).2.1] at hb
  have h' := h i hi j hj cell
  rw [hm, toNat_add_ofNat la hi, toNat_add_ofNat lb hj] at h'
  exact h' ha hb

theorem fresh_injective {m : KernelData} (hm : Memory.space m = sp) {a : BitVec 64} {n : Nat}
    (_la : a.toNat + n ≤ Memory.userLimit) (ma : MappedRange sp a n)
    (h : DestinationInjective m a n) : DestinationInjective K a n := by
  intro x y hx hy ne cell lx ly
  obtain ⟨mx, fx⟩ := ma (x - a.toNat) (by omega)
  obtain ⟨my, fy⟩ := ma (y - a.toNat) (by omega)
  rw [show a.toNat + (x - a.toNat) = x by omega] at fx
  rw [show a.toNat + (y - a.toNat) = y by omega] at fy
  rw [(old_byte hK empty pos fx).2.1] at lx
  rw [(old_byte hK empty pos fy).2.1] at ly
  rw [← hm] at lx ly
  exact h x y hx hy ne cell lx ly

variable {addr L : Nat} (aligned : addr % BackingStore.pageSize = 0)
  (startAt : start = addr / BackingStore.pageSize) (cover : L ≤ count * BackingStore.pageSize)
  (low : addr + count * BackingStore.pageSize ≤ Memory.userLimit)
  (below : ∀ x cell, Memory.location sp x = some cell → cell.1 < first)
include aligned startAt cover low

private theorem block_byte {j : Nat} (hj : j < L) :
    (BitVec.ofNat 64 addr + BitVec.ofNat 64 j).toNat = addr + j ∧
      start ≤ (addr + j) / BackingStore.pageSize ∧ (addr + j) / BackingStore.pageSize < start + count := by
  have : Memory.userLimit = 2 ^ 47 := rfl
  have ps : BackingStore.pageSize = 4096 := rfl
  rw [ps] at aligned startAt cover low
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := addr) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  · rw [ps]; subst startAt; exact Nat.div_le_div_right (by omega)
  · rw [ps]; subst startAt; omega

theorem fresh_block_readable : Readable K (BitVec.ofNat 64 addr) L := by
  have : Memory.userLimit = 2 ^ 47 := rfl
  have ps : BackingStore.pageSize = 4096 := rfl
  have toN : (BitVec.ofNat 64 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [ps] at cover; omega)]
  refine ⟨by rw [toN]; omega, fun i hi => ?_⟩
  obtain ⟨eq, lo, hi'⟩ := block_byte hK empty pos aligned startAt cover low (j := i) hi
  rw [toN]
  exact (fresh_byte hK pos lo hi').1 _ (.inl rfl)

include below in
theorem fresh_block_apart {a : BitVec 64} {n : Nat} (la : a.toNat + n ≤ Memory.userLimit)
    (ma : MappedRange sp a n) : Apart K a n (BitVec.ofNat 64 addr) L := by
  intro i hi j hj cell ha hb
  obtain ⟨mp, found⟩ := ma i hi
  rw [toNat_add_ofNat la hi, (old_byte hK empty pos found).2.1] at ha
  obtain ⟨eq, lo, hi'⟩ := block_byte hK empty pos aligned startAt cover low (j := j) hj
  rw [eq, (fresh_byte hK pos lo hi').2] at hb
  have old := below _ _ ha
  rw [← Option.some.inj hb] at old
  exact absurd old (Nat.not_lt.mpr (Nat.le_add_right _ _))

include below in
theorem fresh_block_writable {code : CodeMap}
    (codeMapped : ∀ x ∈ code, x.1.toNat < Memory.userLimit ∧ ∃ mp, sp.mappingAt? x.1.toNat = some mp) :
    Writable code K (BitVec.ofNat 64 addr) L := by
  obtain ⟨lim, rd⟩ := fresh_block_readable hK empty pos aligned startAt cover low
  refine ⟨lim, fun i hi => ?_, fun x hx => ?_⟩
  · have ps : BackingStore.pageSize = 4096 := rfl
    have toN : (BitVec.ofNat 64 addr).toNat = addr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : Memory.userLimit = 2 ^ 47 := rfl; rw [ps] at cover; omega)]
    obtain ⟨eq, lo, hi'⟩ := block_byte hK empty pos aligned startAt cover low (j := i) hi
    rw [toN]
    exact (fresh_byte hK pos lo hi').1 _ (.inr rfl)
  · obtain ⟨xl, mp, found⟩ := codeMapped x hx
    apply fresh_block_apart hK empty pos aligned startAt cover low below (by omega)
    intro i hi
    have : i = 0 := by omega
    subst this
    exact ⟨mp, found⟩

theorem fresh_block_injective : DestinationInjective K (BitVec.ofNat 64 addr) L := by
  have ps : BackingStore.pageSize = 4096 := rfl
  have toN : (BitVec.ofNat 64 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : Memory.userLimit = 2 ^ 47 := rfl; rw [ps] at cover; omega)]
  intro x y hx hy ne cell lx ly
  rw [toN] at hx hy
  obtain ⟨_, xlo, xhi⟩ := block_byte hK empty pos aligned startAt cover low (j := x - addr) (by omega)
  obtain ⟨_, ylo, yhi⟩ := block_byte hK empty pos aligned startAt cover low (j := y - addr) (by omega)
  rw [show addr + (x - addr) = x by omega] at xlo xhi
  rw [show addr + (y - addr) = y by omega] at ylo yhi
  rw [(fresh_byte hK pos xlo xhi).2] at lx
  rw [(fresh_byte hK pos ylo yhi).2] at ly
  have e := (Option.some.inj lx).trans (Option.some.inj ly).symm
  simp only [Prod.mk.injEq] at e
  rw [ps] at e xlo ylo
  omega

omit aligned startAt cover low in
include below in
theorem fresh_load {y : KernelData} (hy : Memory.space y = sp)
    (hb : K.backing = ({ y.backing with nextPage := first + count } : BackingStore).clearPages first count)
    {a : BitVec 64} {bits : Nat} (la : a.toNat + bits / 8 ≤ Memory.userLimit)
    (ma : MappedRange sp a (bits / 8)) : memLoad K a bits = memLoad y a bits := by
  apply memLoad_congr
  intro i hi
  have lt : (a + BitVec.ofNat 64 i).toNat < Memory.userLimit := by
    rw [toNat_add_ofNat la hi]; omega
  rw [memByte_kernel _ _ lt, memByte_kernel _ _ lt, toNat_add_ofNat la hi]
  obtain ⟨mp, found⟩ := ma i hi
  unfold Memory.byte
  rw [(old_byte hK empty pos found).2.1, hy]
  cases loc : Memory.location sp (a.toNat + i) with
  | none => rfl
  | some cell =>
    obtain ⟨page, off⟩ := cell
    dsimp only
    rw [hb, read_clearPages_outside _ _ _ _ _ (Memory.location_offset _ _ _ _ loc)
      (fun h => absurd (below _ _ loc) (Nat.not_lt.mpr h.1))]
    rfl

end Transfer

noncomputable abbrev mappedWrites (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) : List Range :=
  c.staticWrites s ++ [(block, (c.tlsSize s).toNat)]

theorem mappedWrites_eq (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) :
    mappedWrites c s block = [(c.rsp - 80, 80), (s.libc, 1), (s.libc + 0x10, 0x20), (s.mainTls, 48),
      (s.defaultStacksize, 4), (block, (c.tlsSize s).toNat)] := rfl

structure MappedWritesOk (c : InitTlsCall) (s : InitTlsSyms) (code : CodeMap) (block : BitVec 64)
    (M : KernelData) : Prop where
  written : ∀ w ∈ mappedWrites c s block, Readable M w.1 w.2 ∧ Writable code M w.1 w.2 ∧
    DestinationInjective M w.1 w.2
  apart : (mappedWrites c s block).Pairwise fun w w' => Apart M w.1 w.2 w'.1 w'.2
  readsApart : ∀ r ∈ c.reads s, ∀ w ∈ mappedWrites c s block, Apart M r.1 r.2 w.1 w.2
  aligned : block.toNat % BackingStore.pageSize = 0
  fits : block.toNat + (c.tlsSize s).toNat ≤ Syscalls.Memory.Range.taskSize

theorem MappedWritesOk.of_space {c s code block} {M M' : KernelData}
    (h : MappedWritesOk c s code block M) (hs : Memory.space M' = Memory.space M) :
    MappedWritesOk c s code block M' where
  written w hw := by
    obtain ⟨r, wr, i⟩ := h.written w hw
    exact ⟨⟨r.1, Accessible.of_space hs r.2⟩, ⟨wr.1, Accessible.of_space hs wr.2.1,
      fun x hx => (wr.2.2 x hx).of_space hs⟩, fun x y hx hy ne cell h1 h2 => by
        rw [hs] at h1 h2; exact i x y hx hy ne cell h1 h2⟩
  apart := h.apart.imp fun a => a.of_space hs
  readsApart r hr w hw := (h.readsApart r hr w hw).of_space hs
  aligned := h.aligned
  fits := h.fits

theorem allocated_space {img : Image KernelData} {c : InitTlsCall} {s : InitTlsSyms} {y : State img}
    {tid stack regs addr mapped}
    (start : MmapEntry c s y.machine.external tid regs)
    (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (ok : InitTlsOk s img.code c (TlsNeedsMapping s img.code c) (c.staticWrites s))
    (images : TlsMmapCode img.code c.mem (Memory.space c.mem))
    (allocated : c.Allocated s y.machine addr mapped) :
    Memory.space mapped = freshSpace (Memory.space c.mem) (addr / BackingStore.pageSize)
        c.mem.backing.nextPage (Syscalls.Memory.Range.pageCount (c.tlsSize s)) rw ∧
      mapped.backing = ({ y.machine.external.backing with nextPage :=
          c.mem.backing.nextPage + Syscalls.Memory.Range.pageCount (c.tlsSize s) } : BackingStore).clearPages
        c.mem.backing.nextPage (Syscalls.Memory.Range.pageCount (c.tlsSize s)) ∧
      Memory.space y.machine.external = Memory.space c.mem ∧
      mapped.current = some tid ∧ mapped.tasks = y.machine.external.tasks ∧
      CallsReady mapped ∧ CallsKeptApart c.mem y.machine.external tid id (c.staticWrites s) ∧
      c.mem.current = some tid := by
  obtain ⟨ready, eq, next, _, frame, current⟩ := start.kernel hp.current ok images
  obtain ⟨task, sc, found, _⟩ := hp.entry
  let k := y.machine.external
  have taskAt : k.currentTask? = some task := by
    change y.machine.external.current.bind y.machine.external.task? = some task
    rw [hp.current]
    exact found
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp (eq ▸ ok.fits.space)
  have spaceAt : k.space? task.space = some sp := by
    have h : k.currentSpace? = some sp := hsp
    simpa only [KernelData.currentSpace?, taskAt, Option.bind_some] using h
  have spEq : Memory.space k = sp := by
    change y.machine.external.currentSpace?.getD {} = sp
    rw [hsp]
    rfl
  have spC : Memory.space c.mem = sp := by
    simp only [Memory.space, ← eq, hsp, Option.getD_some]
  have perms : (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs (c.tlsSize s))).permissions = rw :=
    (by decide +kernel : (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).permissions = rw)
  have hm := allocated.2.2.2.1
  rw [taskAt, perms] at hm
  simp only [Option.map_some, Option.getD_some] at hm
  obtain ⟨cs, bk, cur, tasks⟩ := mapFresh_current taskAt spaceAt (addr / BackingStore.pageSize)
    (Syscalls.Memory.Range.pageCount (c.tlsSize s)) rw
  rw [← hm] at cs bk cur tasks
  have memSpace : Memory.space mapped = freshSpace sp (addr / BackingStore.pageSize) k.backing.nextPage
      (Syscalls.Memory.Range.pageCount (c.tlsSize s)) rw := by
    simp only [Memory.space, cs, Option.getD_some]
  rw [next] at memSpace bk
  refine ⟨spC ▸ memSpace, bk, spEq.trans spC.symm, cur.trans hp.current, tasks, ?_, frame, current⟩
  subst hm
  exact ⟨ready.quiet,
    ⟨ready.kvm.files, ready.kvm.vms⟩,
    fun t a h => ready.noHandler t a ((HandlerAt.congr rfl rfl).mp h)⟩

private def Within (a : BitVec 64) (n : Nat) (w : Range) : Prop :=
  w.1.toNat ≤ a.toNat ∧ a.toNat + n ≤ w.1.toNat + w.2

private theorem readable_of_space {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    {a : BitVec 64} {n : Nat} (h : Readable m₀ a n) : Readable m a n :=
  ⟨h.1, Accessible.of_space hs h.2⟩

private theorem writable_of_space {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    {code : CodeMap} {a : BitVec 64} {n : Nat} (h : Writable code m₀ a n) : Writable code m a n :=
  ⟨h.1, Accessible.of_space hs h.2.1, fun x hx => (h.2.2 x hx).of_space hs⟩

private theorem injective_of_space {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    {S : Nat → Prop} (h : Injective m₀ S) : Injective m S := by
  intro x y hx hy ne cell h1 h2
  rw [hs] at h1 h2
  exact h x y hx hy ne cell h1 h2

private theorem pairwise_mem {α : Type} {R : α → α → Prop} (hs : ∀ x y, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y
  | [], _, x, hx, _, _, _ => by simp at hx
  | a :: l, h, x, hx, y, hy, ne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact absurd (ex.trans ey.symm) ne
    · subst ex; exact h.1 y hy'
    · subst ey; exact hs _ _ (h.1 x hx')
    · exact pairwise_mem hs h.2 x hx' y hy' ne

private theorem apart_sub2 {m : KernelData} {x y a b : BitVec 64} {n k p q : Nat}
    (h : Apart m x n y k) (lx : x.toNat + n ≤ Memory.userLimit) (ly : y.toNat + k ≤ Memory.userLimit)
    (ha : Within a p (x, n)) (hb : Within b q (y, k)) : Apart m a p b q :=
  ((h.sub ly hb.1 hb.2).symm.sub lx ha.1 ha.2).symm

private theorem apart_in {m : KernelData} {W : List Range}
    (hr : ∀ w ∈ W, Readable m w.1 w.2) (hi : ∀ w ∈ W, DestinationInjective m w.1 w.2)
    (hp : W.Pairwise fun w w' => Apart m w.1 w.2 w'.1 w'.2)
    {w w' : Range} (hw : w ∈ W) (hw' : w' ∈ W) {a b : BitVec 64} {n k : Nat}
    (ha : Within a n w) (hb : Within b k w')
    (hd : w = w' → a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) : Apart m a n b k := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  by_cases e : w = w'
  · subst e
    have lw := (hr w hw).1
    exact (hi w hw).apart (by omega) (by omega) (fun i _ => ⟨by omega, by omega⟩)
      (fun j _ => ⟨by omega, by omega⟩) (hd rfl)
  · exact apart_sub2 (pairwise_mem (fun _ _ h => Apart.symm h) hp w hw w' hw' e) (hr w hw).1
      (hr w' hw').1 ⟨a1, a2⟩ ⟨b1, b2⟩

private theorem injective_sub {m : KernelData} {x a : BitVec 64} {n k : Nat}
    (h : DestinationInjective m x n) (ha : Within a k (x, n)) : DestinationInjective m a k :=
  fun p q hp hq ne cell h1 h2 => by
    obtain ⟨a1, a2⟩ := ha
    change x.toNat ≤ a.toNat at a1
    change a.toNat + k ≤ x.toNat + n at a2
    exact h p q ⟨by have := hp.1; omega, by have := hp.2; omega⟩
      ⟨by have := hq.1; omega, by have := hq.2; omega⟩ ne cell h1 h2

private theorem within_le {a b : BitVec 64} {n k : Nat} (h1 : b.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ b.toNat + k) : Within a n (b, k) := ⟨h1, h2⟩

private theorem ne_snd {a b : BitVec 64} {n k : Nat} (h : n ≠ k) {P : Prop} : (a, n) = (b, k) → P :=
  fun e => absurd (congrArg Prod.snd e) h

local macro "wi" : term => `(within_le (by (try dsimp only); omega) (by (try dsimp only); omega))

theorem mappedCopyLayout {c : InitTlsCall} {s : InitTlsSyms} {code : CodeMap} {block : BitVec 64}
    (ok : InitTlsOk s code c (TlsNeedsMapping s code c) (c.staticWrites s))
    (v : Values Value Reg.count) (m : KernelData)
    (hr : ∀ w ∈ mappedWrites c s block, Readable m w.1 w.2)
    (hwr : ∀ w ∈ mappedWrites c s block, Writable code m w.1 w.2)
    (hi : ∀ w ∈ mappedWrites c s block, DestinationInjective m w.1 w.2)
    (hp : (mappedWrites c s block).Pairwise fun w w' => Apart m w.1 w.2 w'.1 w'.2)
    (imgR : Readable m (c.image s) (c.len s).toNat)
    (hra : ∀ w ∈ mappedWrites c s block, Apart m (c.image s) (c.len s).toNat w.1 w.2)
    (aligned : block.toNat % BackingStore.pageSize = 0)
    (fitsTask : block.toNat + (c.tlsSize s).toNat ≤ Syscalls.Memory.Range.taskSize) :
    let cc : CopyTlsCall := ⟨v, m, c.mods s⟩
    v[22].get 1 = 0 → (∀ i : Fin Reg.count, i ∈ [3,5,12,13] → v[i] = ⟨64,v[i].get 64⟩) →
    cc.rsp = c.rsp - 32 → cc.block = block →
    cc.td s.libc = tlsTd block (c.tlsSize s) (c.align s) →
    (memLoad m cc.rsp 64).toNat < Memory.userLimit →
    memLoad m (s.libc+16) 64 = c.tlsHead s → memLoad m s.mainTls 64 = memLoad c.mem s.mainTls 64 →
    memLoad m (s.mainTls+8) 64 = c.image s → memLoad m (s.mainTls+16) 64 = c.len s →
    memLoad m (s.mainTls+40) 64 = c.size s →
    CopyTlsOk s.libc code cc ∧ cc.CopiesApart s.libc ∧
    ∀ w ∈ cc.pushes ++ cc.loop s.libc ++ cc.final s.libc,
      ((c.rsp-80).toNat ≤ w.1.toNat ∧ w.1.toNat+w.2 ≤ (c.rsp-80).toNat+48) ∨
      (block.toNat ≤ w.1.toNat ∧ w.1.toNat+w.2 ≤ block.toNat+(c.tlsSize s).toNat) := by
  intro cc hdf hwide hrsp hblock htd hlow hhead hlink himage hlen hoff
  generalize tdDef : tlsTd block (c.tlsSize s) (c.align s) = td at htd
  have mF : (c.rsp - 80, 80) ∈ mappedWrites c s block := by simp [mappedWrites_eq]
  have mL : (s.libc + 0x10, 0x20) ∈ mappedWrites c s block := by simp [mappedWrites_eq]
  have mM : (s.mainTls, 48) ∈ mappedWrites c s block := by simp [mappedWrites_eq]
  have mB : (block, (c.tlsSize s).toNat) ∈ mappedWrites c s block := by simp [mappedWrites_eq]
  have lF : (c.rsp - 80).toNat + 80 ≤ Memory.userLimit := (hr _ mF).1
  have lB : block.toNat + (c.tlsSize s).toNat ≤ Memory.userLimit := (hr _ mB).1
  have lL : (s.libc + 16).toNat + 32 ≤ Memory.userLimit := (hr _ mL).1
  have lM : s.mainTls.toNat + 48 ≤ Memory.userLimit := (hr _ mM).1
  obtain ⟨f3, f4⟩ := ok.fits.fits block aligned fitsTask
  rw [tdDef] at f3 f4
  change block.toNat + 16 + (c.size s).toNat ≤ td.toNat at f3
  change td.toNat + 0xb0 ≤ block.toNat + (c.tlsSize s).toNat at f4
  have f5 := ok.fits.length
  have large : 336 < (c.tlsSize s).toNat := ok.fits.large
  have hU : Memory.userLimit = 2 ^ 47 := rfl
  rw [hU] at lF lB lL lM
  have eB8 : (block + 8).toNat = block.toNat + 8 := by bv_omega
  have eT8 : (td + 8).toNat = td.toNat + 8 := by bv_omega
  have eTZ : (td - c.size s).toNat = td.toNat - (c.size s).toNat := by bv_omega
  have eP0 : (c.rsp - 32).toNat = (c.rsp - 80).toNat + 48 := by bv_omega
  have eP8 : (c.rsp - 32 - 8).toNat = (c.rsp - 80).toNat + 40 := by bv_omega
  have eP16 : (c.rsp - 32 - 16).toNat = (c.rsp - 80).toNat + 32 := by bv_omega
  have eP24 : (c.rsp - 32 - 24).toNat = (c.rsp - 80).toNat + 24 := by bv_omega
  have eP32 : (c.rsp - 32 - 32).toNat = (c.rsp - 80).toNat + 16 := by bv_omega
  have eP48 : c.rsp - 32 - 48 = c.rsp - 80 := by bv_omega
  have eL24 : (s.libc + 24).toNat = (s.libc + 16).toNat + 8 := by bv_omega
  have eL32 : (s.libc + 32).toNat = (s.libc + 16).toNat + 16 := by bv_omega
  have eL40 : (s.libc + 40).toNat = (s.libc + 16).toNat + 24 := by bv_omega
  have eM8 : (s.mainTls + 8).toNat = s.mainTls.toNat + 8 := by bv_omega
  have eM16 : (s.mainTls + 16).toNat = s.mainTls.toNat + 16 := by bv_omega
  have eM40 : (s.mainTls + 40).toNat = s.mainTls.toNat + 40 := by bv_omega
  have hP : cc.pushes = [(c.rsp - 32 - 8, 8), (c.rsp - 32 - 16, 8), (c.rsp - 32 - 24, 8),
      (c.rsp - 32 - 32, 8)] := by rw [CopyTlsCall.pushes, hrsp]
  have hSv : cc.saved = [c.rsp - 32 - 32, c.rsp - 32 - 24, c.rsp - 32 - 16, c.rsp - 32 - 8,
      c.rsp - 32] := by rw [CopyTlsCall.saved, hrsp]
  have hFi : cc.final s.libc = [(block, 8), (td + 8, 8)] := by
    rw [CopyTlsCall.final, hblock, htd]
  have hLo : cc.loop s.libc = loopWrites (block + 8) (c.rsp - 80) td (c.mods s) := by
    rw [CopyTlsCall.loop, hblock, hrsp, htd, eP48]
  have hmods : cc.mods = c.mods s := rfl
  have AP := @apart_in m _ hr hi hp
  have rd : ∀ {w : Range} {a : BitVec 64} {n : Nat}, w ∈ mappedWrites c s block → Within a n w →
      Readable m a n := fun hw h => (hr _ hw).sub h.1 h.2
  have wr : ∀ {w : Range} {a : BitVec 64} {n : Nat}, w ∈ mappedWrites c s block → Within a n w →
      Writable code m a n := fun hw h => (hwr _ hw).sub h.1 h.2
  have nFL : (c.rsp - 80, 80) = (s.libc + 0x10, 0x20) → False := ne_snd (by decide)
  have nFB : (c.rsp - 80, 80) = (block, (c.tlsSize s).toNat) → False := ne_snd (by omega)
  have nLF : (s.libc + 0x10, 0x20) = (c.rsp - 80, 80) → False := ne_snd (by decide)
  have nLB : (s.libc + 0x10, 0x20) = (block, (c.tlsSize s).toNat) → False := ne_snd (by omega)
  have nMF : (s.mainTls, 48) = (c.rsp - 80, 80) → False := ne_snd (by decide)
  have nMB : (s.mainTls, 48) = (block, (c.tlsSize s).toNat) → False := ne_snd (by omega)
  have nBF : (block, (c.tlsSize s).toNat) = (c.rsp - 80, 80) → False := ne_snd (by omega)
  have pushesOk : ∀ w ∈ cc.pushes, Writable code m w.1 8 ∧ Readable m w.1 8 := by
    rw [hP]
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨wr mF wi, rd mF wi⟩
  have libcOk : ∀ k ∈ ([16, 24, 32, 40] : List (BitVec 64)), Readable m (s.libc + k) 8 := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact rd mL wi
  have pushesApart₀ : ApartAll m [s.libc + 16, s.libc + 24, s.libc + 32, s.libc + 40, c.rsp - 32]
      cc.pushes := by
    rw [hP]
    intro a ha w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hw
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first
        | exact AP mL mF wi wi (fun h => (nLF h).elim)
        | exact AP mF mF wi wi (fun _ => by (try dsimp only); omega)
  have savedApart : ApartAll m [cc.rsp - 8] [(cc.rsp - 16, 8), (cc.rsp - 24, 8), (cc.rsp - 32, 8)] ∧
      ApartAll m [cc.rsp - 16] [(cc.rsp - 24, 8), (cc.rsp - 32, 8)] ∧
      ApartAll m [cc.rsp - 24] [(cc.rsp - 32, 8)] := by
    rw [hrsp]
    refine ⟨?_, ?_, ?_⟩ <;> intro a ha w hw <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hw <;> subst ha <;>
      rcases hw with rfl | rfl | rfl <;> exact AP mF mF wi wi (fun _ => by (try dsimp only); omega)
  have finalApart : ApartAll m cc.saved (cc.final s.libc) := by
    rw [hSv, hFi]
    intro a ha w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hw
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      exact AP mF mB wi wi (fun h => (nFB h).elim)
  have finalPair : Apart m cc.block 8 (cc.td s.libc + 8) 8 := by
    rw [hblock, htd]; exact AP mB mB wi wi (fun _ => by (try dsimp only); omega)
  have dtv : Writable code m cc.block 8 := by rw [hblock]; exact wr mB wi
  have dtvLink : Writable code m (cc.td s.libc + 8) 8 := by rw [htd]; exact wr mB wi
  have finalIn : ∀ w ∈ cc.pushes ++ cc.final s.libc,
      ((c.rsp - 80).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (c.rsp - 80).toNat + 48) ∨
      (block.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ block.toNat + (c.tlsSize s).toNat) := by
    rw [hP, hFi]
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl)
    all_goals first | exact .inl ⟨by simp only; omega, by simp only; omega⟩
                    | exact .inr ⟨by simp only; omega, by simp only; omega⟩
  have ht : (c.tls s).isSome := ok.fits.module
  have hm1 : c.mods s = [⟨s.mainTls, c.image s, c.len s, c.size s⟩] := by
    simp [InitTlsCall.mods, ht]
  have IA : ∀ {w : Range} {b : BitVec 64} {k : Nat}, w ∈ mappedWrites c s block → Within b k w →
      Apart m (c.image s) (c.len s).toNat b k :=
    fun hw h => (hra _ hw).sub (hr _ hw).1 h.1 h.2
  have chainM : memLoad c.mem s.mainTls 64 = 0 := by
    simpa [ht] using ok.chain
  have hhead' : c.tlsHead s = s.mainTls := by simp [InitTlsCall.tlsHead, ht]
  have hLo' : cc.loop s.libc = [(block + 8, 8), (c.rsp - 80, 8),
      (td - c.size s, (c.len s).toNat)] := by
    rw [hLo, hm1]; rfl
  refine ⟨⟨hdf, hwide, ok.codeLow, ?_, hlow, pushesOk, libcOk, ?_, ?_, dtv, dtvLink, ?_,
    savedApart, ?_, finalApart, finalPair⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrsp]; exact rd mF wi
  ·
    rw [hmods, hm1, hhead]
    refine ⟨hhead', ok.mainTls, ?_, himage, hlen, hoff, ?_⟩
    · intro a ha
      simp only [TlsModule.fields, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> exact rd mM wi
    · show memLoad m s.mainTls 64 = 0
      rw [hlink, chainM]
  ·
    rw [hmods, hm1, hblock, hrsp, htd, eP48]
    exact ⟨wr mB wi, wr mF wi, rd mF wi, imgR, wr mB wi, IA mB wi,
      AP mF mB wi wi (fun h => (nFB h).elim), trivial⟩
  ·
    intro a ha w hw
    rw [hmods, hm1] at ha
    simp only [fieldsOf, TlsModule.fields, List.append_nil, List.mem_append] at ha
    rcases ha with ha | ha
    · exact pushesApart₀ a (by rw [hrsp] at ha; exact ha) w hw
    · rw [hP] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hw
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
        exact AP mM mF wi wi (fun h => (nMF h).elim)
  ·
    rw [hLo', hSv, hmods, hm1]
    intro a ha w hw
    simp only [fieldsOf, TlsModule.fields, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ha hw
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      first
        | exact AP mL mB wi wi (fun h => (nLB h).elim)
        | exact AP mL mF wi wi (fun h => (nLF h).elim)
        | exact AP mF mB wi wi (fun h => (nFB h).elim)
        | exact AP mF mF wi wi (fun _ => by (try dsimp only); omega)
        | exact AP mM mB wi wi (fun h => (nMB h).elim)
        | exact AP mM mF wi wi (fun h => (nMF h).elim)
  ·
    rw [hblock, htd, hmods, hm1, hFi,
      show copyTargets (block + 8) td [⟨s.mainTls, c.image s, c.len s, c.size s⟩] ++
        [(block, 8), (td + 8, 8)] = [(block + 8, 8),
        (td - c.size s, (c.len s).toNat), (block, 8), (td + 8, 8)] from rfl]
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))) <;> intro w hw <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl | rfl | rfl <;>
      exact AP mB mB wi wi (fun _ => by (try dsimp only); omega)
  ·
    rw [hmods, hm1, htd]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact injective_sub (hi _ mB) wi
  ·
    rw [hmods, hm1, hP, hblock, htd, hFi, hrsp, eP48]
    intro p hp w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [copyTargets, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact IA mF wi | exact IA mB wi
  ·
    rw [hmods, hm1, hblock, htd, hrsp, eP48]
    intro w hw
    simp only [copyTargets, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact AP mB mF wi wi (fun h => (nBF h).elim)
  ·
    intro w hw
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · exact finalIn w (List.mem_append_left _ hw)
    · rw [hLo'] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact .inr ⟨by simp only; omega, by simp only; omega⟩
      · exact .inl ⟨by simp only; omega, by simp only; omega⟩
      · exact .inr ⟨by simp only; omega, by simp only; omega⟩
    · exact finalIn w (List.mem_append_right _ hw)

end LinuxUserProofs.Musl.InitTls
