import LinuxUserProofs.Memory.AddressSpace
import LinuxUserProofs.Step.Engine
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.VM.SyscallCommon
import LinuxUserProofs.Lift.Eval

namespace LinuxUserProofs.VM

open LinuxUser LinuxUserProofs

private theorem spaceId_compare (a b : AddressSpaceId) :
    compare a b = compare a.val b.val := by
  cases a; cases b
  simp [compare, instOrdAddressSpaceId.ord]

local instance : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_swap {a b} := by
    rw [spaceId_compare, spaceId_compare]
    exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} := by
    rw [spaceId_compare, spaceId_compare, spaceId_compare]
    exact Std.TransCmp.isLE_trans

theorem space_mem_of_found {k : KernelData} {sid : AddressSpaceId} {space : AddressSpace}
    (found : k.space? sid = some space) : (sid, space) ∈ k.spaces.toList := by
  letI : Std.LawfulEqCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) := {
    eq_of_compare := fun {a b} eq => by
      rw [spaceId_compare, Std.compare_eq_iff_eq] at eq
      cases a; cases b; simp_all }
  exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found

theorem stackGrowth_sameTasks (s : KernelData) (spaceId : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    SameTasks s (StackGrowth.grow s spaceId start count permissions kind) := by
  unfold StackGrowth.grow
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem stackGrowth_grows_unmapped {s : KernelData} {spaceId : AddressSpaceId}
    {limits : ResourceLimits} {address start count : Nat}
    {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    {space : AddressSpace} (hspace : s.space? spaceId = some space)
    (hgrow : StackGrowth.outcome s spaceId limits address =
      .grows start count permissions kind) :
    space.mappings.contains (address / BackingStore.pageSize) = false := by
  cases hm : space.mappings.contains (address / BackingStore.pageSize) with
  | false => rfl
  | true => simp [StackGrowth.outcome, hspace, hm] at hgrow

theorem stackGrowth_grows_of_le_pages {k k' : KernelData} {id : AddressSpaceId}
    {sp dst : AddressSpace} {limits : ResourceLimits} {x start count : Nat}
    {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (old : k.space? id = some sp) (new : k'.space? id = some dst)
    (minAddr : k.mmapMinAddrAtLeast = k'.mmapMinAddrAtLeast)
    (guardGap : k.stackGuardGap = k'.stackGuardGap)
    (hole : sp.mappings.contains (x / BackingStore.pageSize) = false)
    (lower : sp.mappings.getEntryLT? (x / BackingStore.pageSize) =
      dst.mappings.getEntryLT? (x / BackingStore.pageSize))
    (upper : ∀ f r, dst.mappings.getEntryGT? (x / BackingStore.pageSize) = some (f,r) →
      r.growsDown = true → sp.mappings.getEntryGT? (x / BackingStore.pageSize) = some (f,r) ∧
        sp.region? f = dst.region? f)
    (fewer : sp.userPageCount ≤ dst.userPageCount)
    (grew : StackGrowth.outcome k' id limits x = .grows start count permissions kind) :
    StackGrowth.outcome k id limits x = .grows start count permissions kind := by
  have hole' := stackGrowth_grows_unmapped new grew
  simp only [StackGrowth.outcome,new,hole',Bool.false_eq_true,↓reduceIte] at grew
  simp only [StackGrowth.outcome,old,hole,Bool.false_eq_true,↓reduceIte]
  cases next : dst.mappings.getEntryGT? (x / BackingStore.pageSize) with
  | none => rw [next] at grew; contradiction
  | some above =>
    obtain ⟨f,r⟩ := above
    rw [next] at grew
    cases down : r.growsDown with
    | false => simp [down] at grew
    | true =>
      obtain ⟨before,region⟩ := upper f r next down
      have size : StackGrowth.stackEnd sp f = StackGrowth.stackEnd dst f :=
        congrArg (fun o => match o with | some (a, (r : AddressSpace.Region)) => a + r.pageCount | none => f) region
      simp only [down,Bool.not_true,Bool.false_eq_true,↓reduceIte] at grew
      simp only [before,down,Bool.not_true,Bool.false_eq_true,↓reduceIte,lower,minAddr,guardGap,size]
      split at grew
      · contradiction
      · rename_i no
        rw [ite_eq_right]
        · exact grew
        · intro bad
          apply no
          simp only [Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at bad ⊢
          rcases bad with ((a|b)|⟨l,hl,hlt⟩)|d
          · exact .inl (.inl (.inl a))
          · exact .inl (.inl (.inr b))
          · exact .inl (.inr ⟨l,hl,by omega⟩)
          · exact .inr d

theorem userPageCount_eq (sp : AddressSpace) :
    sp.userPageCount =
      (sp.pages.keys.filter (· < AddressSpace.userAddressLimit / BackingStore.pageSize)).length := by
  unfold AddressSpace.userPageCount
  rw [Std.Iter.length_toList_eq_length.symm]
  simp only [Std.Slice.toList_iter, Std.TreeMap.toList_rci]
  rw [← Std.TreeMap.length_toList, ← Std.TreeMap.map_fst_toList_eq_keys, List.filter_map,
    List.length_map, List.length_eq_countP_add_countP
      (fun e : Nat × _ =>
        (compare e.fst (AddressSpace.userAddressLimit / BackingStore.pageSize)).isGE),
    List.countP_eq_length_filter, List.countP_eq_length_filter, Nat.add_sub_cancel_left]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp]
  rcases Nat.lt_or_ge e.1 (AddressSpace.userAddressLimit / BackingStore.pageSize) with h | h
  · simp [h, Nat.compare_eq_lt.mpr h]
  · have : ¬ e.1 < AddressSpace.userAddressLimit / BackingStore.pageSize := by omega
    simp [this, Ordering.isGE, Nat.compare_eq_lt]

theorem userPageCount_le_of_subset {sp dst : AddressSpace}
    (h : ∀ p, p ∈ sp.pages → p ∈ dst.pages) : sp.userPageCount ≤ dst.userPageCount := by
  rw [userPageCount_eq, userPageCount_eq]
  apply List.Nodup.length_le_of_subset (sp.pages.nodup_keys.filter _ : List.Nodup _)
  intro p hp
  rw [List.mem_filter, Std.TreeMap.mem_keys] at hp ⊢
  exact ⟨h p hp.1, hp.2⟩

theorem stackGrowth_backing (s : KernelData) (spaceId : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (hcount : count ≠ 0) :
    (StackGrowth.grow s spaceId start count permissions kind).backing =
      ({ s.backing with nextPage := s.backing.nextPage + count } : BackingStore).clearPages
        s.backing.nextPage count := by
  simp only [StackGrowth.grow, beq_iff_eq, hcount, ite_false, KernelData.modifySpace,
    KernelData.mapFreshPages, KernelData.allocateZeroed, KernelData.allocate,
    BackingStore.allocate]

theorem stackGrowth_nextPage (s : KernelData) (spaceId : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow s spaceId start count permissions kind).backing.nextPage =
      s.backing.nextPage + count := by
  by_cases hc : count = 0
  · subst count
    simp [StackGrowth.grow]
  · rw [stackGrowth_backing s spaceId start count permissions kind hc]
    rfl

theorem stackGrowth_read_below (s : KernelData) (spaceId : AddressSpaceId)
    (start count page offset : Nat) (permissions : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) (hpage : page < s.backing.nextPage)
    (hoff : offset < BackingStore.pageSize) :
    (StackGrowth.grow s spaceId start count permissions kind).backing.read page offset =
      s.backing.read page offset := by
  by_cases hc : count = 0
  · subst count
    simp [StackGrowth.grow]
  · rw [stackGrowth_backing s spaceId start count permissions kind hc,
      VM.read_clearPages_outside _ _ _ _ _ hoff (by omega)]
    rfl

theorem stackGrowth_pages (s : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (hspace : s.space? spaceId = some space)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    ∃ grown, (StackGrowth.grow s spaceId start count permissions kind).space? spaceId = some grown ∧
      grown.pages = (space.mapPages start s.backing.nextPage count permissions kind true).pages := by
  by_cases hc : count = 0
  · subst count
    refine ⟨space, ?_, ?_⟩
    · simpa only [StackGrowth.grow, beq_self_eq_true, ite_true] using hspace
    · simp [AddressSpace.mapPages, AddressSpace.mapRegion]
  · change s.spaces[spaceId]? = some space at hspace
    simp only [StackGrowth.grow, beq_iff_eq, hc, ite_false, KernelData.space?,
      KernelData.mapFreshPages, KernelData.allocateZeroed, KernelData.allocate,
      BackingStore.allocate, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify_self, hspace, Option.map_some]
    split
    · split <;> exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩

theorem stackGrowth_pagesAllocated (s : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (hspace : s.space? spaceId = some space)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (ha : ∀ (P bp : Nat), (space.pages[P]?).bind (·.backing) = some bp → bp < s.backing.nextPage) :
    ∃ grown, (StackGrowth.grow s spaceId start count permissions kind).space? spaceId = some grown ∧
      ∀ (P bp : Nat), (grown.pages[P]?).bind (·.backing) = some bp →
        bp < (StackGrowth.grow s spaceId start count permissions kind).backing.nextPage := by
  obtain ⟨grown, hg, hp⟩ := stackGrowth_pages s spaceId space hspace start count permissions kind
  refine ⟨grown, hg, ?_⟩
  intro P bp hbp
  rw [stackGrowth_nextPage]
  rw [hp] at hbp
  unfold AddressSpace.mapPages at hbp
  by_cases hc : count = 0
  · rw [mapRegion_zero _ _ _ _ hc] at hbp
    exact Nat.lt_of_lt_of_le (ha P bp hbp) (Nat.le_add_right _ _)
  · rw [mapRegion_pages _ _ _ _ hc] at hbp
    split at hbp
    · rename_i hin
      change start ≤ P ∧ P < start + count at hin
      simp only [Option.bind_some, Option.some.injEq] at hbp
      change s.backing.nextPage + (P-start) = bp at hbp
      rw [← hbp]
      exact Nat.add_lt_add_left (by omega) _
    · exact Nat.lt_of_lt_of_le (ha P bp hbp) (Nat.le_add_right _ _)

theorem stackGrowth_allocated (s : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (hspace : s.space? spaceId = some space)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (ha : ∀ (P bp : Nat), (space.pages[P]?).bind (·.backing) = some bp → bp < s.backing.nextPage) :
    ∃ grown, (StackGrowth.grow s spaceId start count permissions kind).space? spaceId = some grown ∧
      ∀ address bp offset, Memory.location grown address = some (bp, offset) →
        bp < (StackGrowth.grow s spaceId start count permissions kind).backing.nextPage := by
  obtain ⟨grown, hg, hall⟩ := stackGrowth_pagesAllocated s spaceId space hspace start count permissions kind ha
  refine ⟨grown, hg, ?_⟩
  intro address bp offset hl
  rw [location_eq_backingPage] at hl
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hl
  have heq : p = bp := congrArg Prod.fst he
  subst p
  obtain ⟨data, hd, hb⟩ := backingPage_page hp
  rw [Std.TreeMap.get?_eq_getElem?] at hd
  apply hall (address / BackingStore.pageSize) bp
  rw [hd]
  exact hb

theorem stackGrowth_owns_below (s : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (hspace : s.space? spaceId = some space)
    (start count f : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (r : AddressSpace.Region) (hown : Owns space f r) (hbelow : f + r.pageCount ≤ start) :
    ∃ grown, (StackGrowth.grow s spaceId start count permissions kind).space? spaceId = some grown ∧
      Owns grown f r := by
  by_cases hc : count = 0
  · subst count
    exact ⟨space, by simpa only [StackGrowth.grow, beq_self_eq_true, ite_true] using hspace, hown⟩
  · have hm := owns_mapRegion_apart hown start
      ({ pageCount := count, permissions, kind, growsDown := true } : AddressSpace.Region)
      (fun offset => { backing := some (s.backing.nextPage + offset) }) (Or.inr hbelow)
    change Owns (space.mapPages start s.backing.nextPage count permissions kind true) f r at hm
    change s.spaces[spaceId]? = some space at hspace
    simp only [StackGrowth.grow, beq_iff_eq, hc, ite_false, KernelData.space?,
      KernelData.mapFreshPages, KernelData.allocateZeroed, KernelData.allocate,
      BackingStore.allocate, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify_self, hspace, Option.map_some]
    split
    · rename_i added previous ha hp
      split
      · exact ⟨_, rfl, hm⟩
      · refine ⟨_, rfl, ?_, hm.2.1, ?_⟩
        · have hsf : start ≠ f := by have := hm.2.1; omega
          have hef : start+count ≠ f := by have := hm.2.1; omega
          simpa only [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase,
            Nat.compare_eq_eq, hsf, hef, ite_false] using hm.1
        · intro k q hk hkf
          simp only [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase,
            Nat.compare_eq_eq] at hk
          split at hk
          · rename_i heq
            exact Or.inr (heq ▸ hbelow)
          · split at hk
            · cases hk
            · exact hm.2.2 k q hk hkf
    · exact ⟨_, rfl, hm⟩

theorem stackGrowth_mapping_below (s : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (hspace : s.space? spaceId = some space)
    (start count f P : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (r : AddressSpace.Region) (hown : Owns space f r) (hbelow : f + r.pageCount ≤ start)
    (hlo : f ≤ P) (hhi : P < f + r.pageCount) :
    ∃ grown, (StackGrowth.grow s spaceId start count permissions kind).space? spaceId = some grown ∧
      grown.mapping? P = space.mapping? P := by
  obtain ⟨grown, hg, ho⟩ := stackGrowth_owns_below s spaceId space hspace start count f permissions kind r hown hbelow
  obtain ⟨same, hs, hp⟩ := stackGrowth_pages s spaceId space hspace start count permissions kind
  rw [hg] at hs
  cases hs
  refine ⟨grown, hg, ?_⟩
  have hpages : grown.pages[P]? = space.pages[P]? := by
    rw [hp]
    unfold AddressSpace.mapPages
    by_cases hc : count = 0
    · rw [mapRegion_zero _ _ _ _ hc]
    · rw [mapRegion_pages _ _ _ _ hc, ite_eq_right (by omega)]
  simp only [AddressSpace.mapping?, Std.TreeMap.get?_eq_getElem?, hpages,
    region?_of_owns ho hlo hhi, region?_of_owns hown hlo hhi]

theorem stackGrowth_codeInSpace {img : X86Proofs.VM.Image KernelData}
    (s : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (hspace : s.space? spaceId = some space) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (hcode : VM.CodeInSpace img s spaceId)
    (halloc : ∀ address bp offset, Memory.location space address = some (bp, offset) →
      bp < s.backing.nextPage)
    (howners : ∀ x ∈ img.code, ∃ f r, VM.Owns space f r ∧
      f ≤ x.1.toNat / BackingStore.pageSize ∧
      x.1.toNat / BackingStore.pageSize < f + r.pageCount ∧ f + r.pageCount ≤ start) :
    VM.CodeInSpace img (StackGrowth.grow s spaceId start count permissions kind) spaceId := by
  obtain ⟨grown, hg, _⟩ := stackGrowth_pages s spaceId space hspace start count permissions kind
  obtain ⟨old, ho, hb⟩ := hcode
  rw [hspace] at ho
  cases ho
  refine ⟨grown, hg, ?_⟩
  intro x hx
  obtain ⟨f, r, hown, hlo, hhi, hbelow⟩ := howners x hx
  obtain ⟨same, hs, hm⟩ := stackGrowth_mapping_below s spaceId space hspace start count f
    (x.1.toNat / BackingStore.pageSize) permissions kind r hown hbelow hlo hhi
  rw [hg] at hs
  cases hs
  obtain ⟨hlimit, mapping, hmap, hexec, hbyte⟩ := hb x hx
  have heq : grown.mappingAt? x.1.toNat = space.mappingAt? x.1.toNat := hm
  refine ⟨hlimit, mapping, heq.trans hmap, hexec, ?_⟩
  have hloc : Memory.location grown x.1.toNat = Memory.location space x.1.toNat := by
    simp only [Memory.location, AddressSpace.resolve, heq]
  rw [Memory.byte, hloc]
  cases hl : Memory.location space x.1.toNat with
  | none => simpa only [Memory.byte, hl] using hbyte
  | some cell =>
    change (StackGrowth.grow s spaceId start count permissions kind).backing.read cell.1 cell.2 = x.2
    rw [stackGrowth_read_below s spaceId start count cell.1 cell.2 permissions kind
      (halloc _ _ _ hl) (Memory.location_offset _ _ _ _ hl)]
    simpa only [Memory.byte, hl] using hbyte

set_option backward.isDefEq.lazyWhnfCore false in
theorem stackGrowth_newMapping (s : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (hspace : s.space? spaceId = some space)
    (start count P : Nat) (permissions : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) (hlo : start ≤ P) (hhi : P < start + count) :
    ∃ grown m, (StackGrowth.grow s spaceId start count permissions kind).space? spaceId = some grown ∧
      grown.mapping? P = some m ∧ m.backing = some (s.backing.nextPage + (P-start)) ∧
      m.permissions = permissions ∧ m.growsDown = true ∧
      m.kind = kind.advance (P-start) ∧ m.fileState = .file := by
  have hc : count ≠ 0 := by omega
  have hn := owns_mapRegion_new space start
    ({ pageCount := count, permissions, kind, growsDown := true } : AddressSpace.Region)
    (fun offset => { backing := some (s.backing.nextPage + offset) }) (show 0 < count by omega)
  change Owns (space.mapPages start s.backing.nextPage count permissions kind true) start
    { pageCount := count, permissions, kind, growsDown := true } at hn
  change s.spaces[spaceId]? = some space at hspace
  simp only [StackGrowth.grow, beq_iff_eq, hc, ite_false, KernelData.space?,
    KernelData.mapFreshPages, KernelData.allocateZeroed, KernelData.allocate,
    BackingStore.allocate, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify_self, hspace, Option.map_some]
  rw [hn.1]
  have hp : (space.mapPages start s.backing.nextPage count permissions kind true).pages[P]? =
      some { backing := some (s.backing.nextPage + (P-start)) } := by
    unfold AddressSpace.mapPages
    rw [mapRegion_pages _ _ _ _ hc]
    exact ite_eq_left ⟨hlo, hhi⟩
  have hm := mapping?_of_owns hn hlo hhi hp
  cases he : (space.mapPages start s.backing.nextPage count permissions kind true).regions[start+count]? with
  | none =>
    simp only
    exact ⟨_, _, rfl, hm, rfl, rfl, rfl, rfl, rfl⟩
  | some previous =>
    simp only
    split
    · exact ⟨_, _, rfl, hm, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨_, ({ pageCount := count, permissions, kind, growsDown := true } :
        AddressSpace.Region).mapping (P-start) { backing := some (s.backing.nextPage + (P-start)) },
        rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
      unfold AddressSpace.mapping?
      rw [Std.TreeMap.get?_eq_getElem?, hp]
      let merged : AddressSpace.Region :=
        { pageCount := count + previous.pageCount, permissions, kind, growsDown := true,
          wipeOnFork := previous.wipeOnFork }
      have hreg : ({ (space.mapPages start s.backing.nextPage count permissions kind true) with
          regions := ((space.mapPages start s.backing.nextPage count permissions kind
            true).regions.erase (start+count)).insert start merged } : AddressSpace).region? P =
          some (start, merged) := by
        unfold AddressSpace.region?
        rw [getEntryLE?_of_max _ (r := merged) (by simp) hlo]
        · have hin : P < start + (count + previous.pageCount) := by omega
          simp [hin, merged]
        · intro k r hk hkp
          rw [Std.TreeMap.getElem?_insert] at hk
          split at hk
          · rename_i heq
            exact Nat.le_of_eq (Nat.compare_eq_eq.mp heq).symm
          · rw [Std.TreeMap.getElem?_erase] at hk
            split at hk
            · cases hk
            · have hor := hn.2.2 k r hk (by intro hks; subst k; simp_all)
              simp only at hor
              omega
      rw [hreg]
      rfl

private theorem advance_add (kind : AddressSpace.BackingKind) (a b : Nat) :
    (kind.advance a).advance b = kind.advance (a + b) := by
  cases kind <;> simp [AddressSpace.BackingKind.advance,Nat.add_assoc]

private theorem prefix_owner {space : AddressSpace} {f P : Nat} {r : AddressSpace.Region}
    (own : Owns space f r) (lo : f ≤ P) (hi : P < f + r.pageCount)
    (first count : Nat) (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (endBefore : count ≤ P) :
    let mapped := space.mapPages 0 first count perms kind true
    ∃ g q, Owns mapped g q ∧ count ≤ g ∧ g ≤ P ∧ P < g + q.pageCount ∧
      ∀ data, q.mapping (P-g) data = r.mapping (P-f) data := by
  dsimp only
  by_cases before : count ≤ f
  · exact ⟨f,r,owns_mapRegion_apart own 0 _ _ (.inl (by simpa only [Nat.zero_add] using before)),before,lo,hi,fun _ => rfl⟩
  · have cut := Nat.lt_of_not_ge before
    have suffix := owns_mapRegion_suffix own
      ({pageCount := count,permissions := perms,kind,growsDown := true} : AddressSpace.Region)
      (fun offset => {backing := some (first+offset)}) cut (Nat.lt_of_le_of_lt endBefore hi)
    refine ⟨count,_,suffix,Nat.le_refl _,endBefore,by change P < count + (f + r.pageCount - count); omega,?_⟩
    intro data
    simp only [AddressSpace.Region.slice,AddressSpace.Region.mapping,advance_add]
    rw [show count-f+(P-count) = P-f by omega]

private theorem merge_prefix_mapping (space : AddressSpace) (count P f : Nat)
    (added previous r : AddressSpace.Region) (pos : 0 < count)
    (newOwn : Owns space 0 added) (size : added.pageCount = count)
    (oldOwn : Owns space f r) (lo : count ≤ f) (inside : f ≤ P) (hi : P < f+r.pageCount)
    (previousAt : space.regions[count]? = some previous)
    (canMerge : ({added with wipeOnFork := previous.wipeOnFork}).mayMerge previous = true) :
    let merged := {added with wipeOnFork := previous.wipeOnFork, pageCount := count + previous.pageCount}
    let dst := {space with regions := (space.regions.erase count).insert 0 merged}
    dst.mapping? P = space.mapping? P := by
  intro merged dst
  have lookup := region?_of_owns oldOwn inside hi
  by_cases same : count = f
  · subst f
    have eq := Option.some.inj (previousAt.symm.trans oldOwn.1)
    subst r
    have atP : dst.region? P = some (0,merged) := by
      unfold AddressSpace.region?
      rw [getEntryLE?_of_max _ (r := merged) (by simp [dst]) (Nat.zero_le _)]
      · simp [merged,hi]
      · intro k q found atMost
        change ((space.regions.erase count).insert 0 merged)[k]? = some q at found
        simp only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq] at found
        split at found
        · omega
        · split at found
          · cases found
          · rename_i ne
            have a := newOwn.2.2 k q found (by omega)
            have b := oldOwn.2.2 k q found (by omega)
            rw [size] at a
            omega
    simp only [AddressSpace.Region.mayMerge,Bool.and_eq_true,beq_iff_eq] at canMerge
    have perms : added.permissions = previous.permissions := canMerge.1.1.1.1
    have gd : added.growsDown = previous.growsDown := canMerge.1.1.1.2
    have fk : added.kind.advance count = previous.kind := size ▸ canMerge.2
    simp only [AddressSpace.mapping?,atP,lookup]
    change (space.pages.get? P >>= _) = (space.pages.get? P >>= _)
    cases raw : space.pages.get? P with
    | none => rfl
    | some data =>
      change some (merged.mapping (P-0) data) = some (previous.mapping (P-count) data)
      simp [AddressSpace.Region.mapping,merged,perms,gd,←fk,advance_add,Nat.add_sub_of_le inside]
  · have gt : count < f := by omega
    have atP : dst.region? P = some (f,r) := by
      unfold AddressSpace.region?
      rw [getEntryLE?_of_max _ (r := r) (by
        change ((space.regions.erase count).insert 0 merged)[f]? = some r
        simpa only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,same,
          show 0 ≠ f by omega,↓reduceIte] using oldOwn.1) inside]
      · simp [hi]
      · intro k q found atMost
        change ((space.regions.erase count).insert 0 merged)[k]? = some q at found
        simp only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq] at found
        split at found
        · omega
        · split at found
          · cases found
          · by_cases eq : k = f
            · omega
            · have := oldOwn.2.2 k q found eq
              omega
    simp only [AddressSpace.mapping?,atP,lookup]
    rfl

theorem stackGrowth_mapping_above_zero (s : KernelData) (id : AddressSpaceId)
    (space : AddressSpace) (spaceFound : s.space? id = some space)
    (count P f : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (r : AddressSpace.Region) (own : Owns space f r) (lo : f ≤ P) (hi : P < f+r.pageCount)
    (above : count ≤ P) (pos : 0 < count) :
    ∃ dst, (StackGrowth.grow s id 0 count permissions kind).space? id = some dst ∧
      dst.mapping? P = space.mapping? P := by
  let base := space.mapPages 0 s.backing.nextPage count permissions kind true
  let add : AddressSpace.Region := {pageCount := count,permissions,kind,growsDown := true}
  have newOwn : Owns base 0 add := owns_mapRegion_new space 0 add _ pos
  obtain ⟨g,q,owner,above',lo',hi',same⟩ := prefix_owner own lo hi s.backing.nextPage count permissions kind above
  have original : base.mapping? P = space.mapping? P := by
    have raw : base.pages[P]? = space.pages[P]? := by
      change (space.mapRegion 0 add _).pages[P]? = _
      rw [mapRegion_pages _ _ _ _ (by exact Nat.ne_of_gt pos),ite_eq_right (by change ¬(0 ≤ P ∧ P < 0+count); omega)]
    simp only [AddressSpace.mapping?,Std.TreeMap.get?_eq_getElem?,raw,
      region?_of_owns (space := base) owner lo' hi',region?_of_owns own lo hi]
    cases space.pages[P]? <;> simp [same]
  change s.spaces[id]? = some space at spaceFound
  simp only [StackGrowth.grow,beq_iff_eq,Nat.ne_of_gt pos,ite_false,KernelData.space?,
    KernelData.mapFreshPages,KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,
    KernelData.modifySpace,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,spaceFound,
    Option.map_some,Nat.zero_add]
  change ∃ dst, some (match base.regions[0]?,base.regions[count]? with
    | some a,some b => if !({a with wipeOnFork := b.wipeOnFork}).mayMerge b then base else
        {base with regions := (base.regions.erase count).insert 0 {a with wipeOnFork := b.wipeOnFork,pageCount := count+b.pageCount}}
    | _,_ => base) = some dst ∧ dst.mapping? P = _
  rw [newOwn.1]
  cases prev : base.regions[count]? with
  | none => exact ⟨_,rfl,original⟩
  | some prevR =>
    dsimp only
    split
    · exact ⟨_,rfl,original⟩
    · rename_i yes
      have merge : ({add with wipeOnFork := prevR.wipeOnFork}).mayMerge prevR = true := by simpa using yes
      exact ⟨_,rfl,(merge_prefix_mapping base count P g add prevR q pos newOwn rfl owner above' lo'
        hi' prev merge).trans original⟩

theorem stackGrowth_zero_range {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {limits : ResourceLimits} {addr start count perms kind}
    (spaceFound : k.space? id = some sp) (zero : addr / BackingStore.pageSize = 0)
    (grow : StackGrowth.outcome k id limits addr = .grows start count perms kind) :
    start = 0 ∧ 0 < count ∧ ∀ P m, sp.mapping? P = some m → count ≤ P := by
  have hole := stackGrowth_grows_unmapped spaceFound grow
  rw [zero] at hole
  simp only [StackGrowth.outcome,spaceFound,zero,hole,Bool.false_eq_true,↓reduceIte] at grow
  cases next : sp.mappings.getEntryGT? 0 with
  | none => rw [next] at grow; contradiction
  | some pair =>
    obtain ⟨f,r⟩ := pair
    simp only [next] at grow
    cases down : r.growsDown with
    | false => simp [down] at grow
    | true =>
      simp only [down,Bool.not_true,Bool.false_eq_true,↓reduceIte] at grow
      split at grow
      · contradiction
      · cases grow
        obtain ⟨_,pos,least⟩ := (entryGT_iff _ _ _ _).mp next
        refine ⟨rfl,by simpa using pos,?_⟩
        intro P m mapped
        have entry : sp.mappings[P]? = some m := (LinuxUserProofs.Memory.getElem?_mappings _ _).trans mapped
        have ne : P ≠ 0 := by
          intro eq
          subst P
          have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some entry)
          have := Std.TreeMap.contains_iff_mem.mpr member
          simp_all
        simpa using least P m entry (Nat.pos_of_ne_zero ne)

theorem stackGrowth_code_zero {img : X86Proofs.VM.Image KernelData}
    {s : KernelData} {id : AddressSpaceId} {sp : AddressSpace} {limits : ResourceLimits}
    {addr count perms kind} (spaceFound : s.space? id = some sp)
    (zero : addr / BackingStore.pageSize = 0)
    (grow : StackGrowth.outcome s id limits addr = .grows 0 count perms kind)
    (code : CodeInSpace img s id)
    (owners : ∀ x ∈ img.code, ∃ f r, Owns sp f r ∧ f ≤ x.1.toNat / BackingStore.pageSize ∧
      x.1.toNat / BackingStore.pageSize < f+r.pageCount)
    (allocated : ∀ x ∈ img.code, ∀ cell, Memory.location sp x.1.toNat = some cell → cell.1 < s.backing.nextPage) :
    let k := StackGrowth.grow s id 0 count perms kind
    CodeInSpace img k id ∧ ∀ dst, k.space? id = some dst → ∀ x ∈ img.code,
      (0 < x.1.toNat / BackingStore.pageSize ∧
       Memory.location dst x.1.toNat = Memory.location sp x.1.toNat) := by
  intro k
  obtain ⟨_,pos,above⟩ := stackGrowth_zero_range spaceFound zero grow
  obtain ⟨old,found,bytes⟩ := code
  rw [spaceFound] at found
  cases found
  obtain ⟨dst,chosen,_⟩ := stackGrowth_pages s id sp spaceFound 0 count perms kind
  have keep (x) (hx : x ∈ img.code) : 0 < x.1.toNat / BackingStore.pageSize ∧
      dst.mappingAt? x.1.toNat = sp.mappingAt? x.1.toNat ∧
      Memory.location dst x.1.toNat = Memory.location sp x.1.toNat := by
    obtain ⟨f,r,owned,lo,hi⟩ := owners x hx
    obtain ⟨_,m,hm,_,_⟩ := bytes x hx
    have endBefore := above _ m hm
    obtain ⟨same,hs,hm'⟩ := stackGrowth_mapping_above_zero s id sp spaceFound count _ f perms kind r owned lo hi endBefore pos
    rw [chosen] at hs
    cases hs
    have eq : dst.mappingAt? x.1.toNat = sp.mappingAt? x.1.toNat := hm'
    exact ⟨by omega,eq,by simp only [Memory.location,AddressSpace.resolve,eq]⟩
  constructor
  · refine ⟨dst,chosen,?_⟩
    intro x hx
    obtain ⟨bound,mp,hm,exec,byte⟩ := bytes x hx
    obtain ⟨_,map,loc⟩ := keep x hx
    refine ⟨bound,mp,map.trans hm,exec,?_⟩
    simp only [Memory.byte,loc] at byte ⊢
    cases atCell : Memory.location sp x.1.toNat with
    | none => simpa only [atCell] using byte
    | some cell =>
      change (StackGrowth.grow s id 0 count perms kind).backing.read cell.1 cell.2 = _
      rw [stackGrowth_read_below s id 0 count cell.1 cell.2 perms kind (allocated x hx cell atCell)
        (Memory.location_offset _ _ _ _ atCell)]
      simpa only [atCell] using byte
  · intro out entry x hx
    have same := Option.some.inj (entry.symm.trans chosen)
    subst out
    exact ⟨(keep x hx).1,(keep x hx).2.2⟩

theorem mapPages_backing_injective (space : AddressSpace) (start first count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool)
    (allocated : ∀ (P bp : Nat), (space.pages[P]?).bind (·.backing) = some bp → bp < first)
    (unique : ∀ (P Q bp : Nat), (space.pages[P]?).bind (·.backing) = some bp →
      (space.pages[Q]?).bind (·.backing) = some bp → P = Q) :
    ∀ (P Q bp : Nat),
      ((space.mapPages start first count permissions kind growsDown).pages[P]?).bind (·.backing) = some bp →
      ((space.mapPages start first count permissions kind growsDown).pages[Q]?).bind (·.backing) = some bp → P = Q := by
  intro P Q bp hp hq
  unfold AddressSpace.mapPages at hp hq
  by_cases zero : count = 0
  · rw [mapRegion_zero _ _ _ _ zero] at hp hq
    exact unique P Q bp hp hq
  · rw [mapRegion_pages _ _ _ _ zero] at hp hq
    by_cases pin : start ≤ P ∧ P < start + count
    · rw [ite_eq_left pin] at hp
      simp only [Option.bind_some, Option.some.injEq] at hp
      by_cases qin : start ≤ Q ∧ Q < start + count
      · rw [ite_eq_left qin] at hq
        simp only [Option.bind_some, Option.some.injEq] at hq
        have offsets := Nat.add_left_cancel (hp.trans hq.symm)
        omega
      · rw [ite_eq_right qin] at hq
        have old := allocated Q bp hq
        have fresh : first ≤ bp := hp ▸ Nat.le_add_right first (P-start)
        exact False.elim (Nat.not_lt_of_ge fresh old)
    · rw [ite_eq_right pin] at hp
      by_cases qin : start ≤ Q ∧ Q < start + count
      · rw [ite_eq_left qin] at hq
        simp only [Option.bind_some, Option.some.injEq] at hq
        have old := allocated P bp hp
        have fresh : first ≤ bp := hq ▸ Nat.le_add_right first (Q-start)
        exact False.elim (Nat.not_lt_of_ge fresh old)
      · rw [ite_eq_right qin] at hq
        exact unique P Q bp hp hq

theorem location_backing_page {space : AddressSpace} {address bp offset : Nat}
    (located : Memory.location space address = some (bp, offset)) :
    (space.pages[address / BackingStore.pageSize]?).bind (·.backing) = some bp := by
  cases page : space.pages[address / BackingStore.pageSize]? with
  | none =>
    simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
      Std.TreeMap.get?_eq_getElem?, page, bind, pure] at located
  | some data =>
    cases region : space.region? (address / BackingStore.pageSize) with
    | none =>
      simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
        Std.TreeMap.get?_eq_getElem?, page, region, bind, pure] at located
    | some pair =>
      obtain ⟨start, r⟩ := pair
      cases backing : data.backing with
      | none =>
        simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
          Std.TreeMap.get?_eq_getElem?, page, region, bind, pure, AddressSpace.Region.mapping, backing] at located
      | some bp' =>
        simp only [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
          Std.TreeMap.get?_eq_getElem?, page, region, bind, pure,
          Option.bind_some, AddressSpace.Region.mapping, backing, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at located
        simp only [Option.bind_some, backing]
        exact congrArg some located.1

theorem injective_of_page_backing {mem : KernelData}
    (unique : ∀ (P Q bp : Nat), ((Memory.space mem).pages[P]?).bind (·.backing) = some bp →
      ((Memory.space mem).pages[Q]?).bind (·.backing) = some bp → P = Q) :
    Injective mem (fun _ => True) := by
  intro a b _ _ different cell ha hb
  have pages := unique (a / BackingStore.pageSize) (b / BackingStore.pageSize) cell.1
    (location_backing_page ha) (location_backing_page hb)
  have oa := Memory.location_offset_eq _ _ _ ha
  have ob := Memory.location_offset_eq _ _ _ hb
  simp only [BackingStore.pageSize] at pages oa ob
  exact different (by omega)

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

theorem region_mem_of_lookup {space : AddressSpace} {page start : Nat} {r : AddressSpace.Region}
    (found : space.region? page = some (start, r)) : space.regions[start]? = some r := by
  unfold AddressSpace.region? at found
  cases entry : space.regions.getEntryLE? page with
  | none => rw [entry] at found; cases found
  | some pair =>
    obtain ⟨f, reg⟩ := pair
    rw [entry] at found
    simp only [Option.filter_some] at found
    split at found
    · cases found; exact (entryLE_spec _ _ _ _ entry).1
    · cases found

private theorem outside_left (r : AddressSpace.Region) (k start count : Nat)
    (low : k < start) :
    ∃ q, (k,q) ∈ r.outside k start count ∧ q.pageCount = min r.pageCount (start-k) ∧
      ∀ q', (k,q') ∈ r.outside k start count → q' = q := by
  by_cases before : k + r.pageCount ≤ start
  · have outside := outside_of_apart r (start := start) (count := count) (first := k) (Or.inl before)
    refine ⟨r, by rw [outside]; exact List.mem_singleton_self _, ?_, ?_⟩
    · omega
    · intro q member
      rw [outside] at member
      exact congrArg Prod.snd (List.mem_singleton.mp member)
  · have after : ¬start + count ≤ k := by omega
    simp only [AddressSpace.Region.outside, Bool.or_eq_true, decide_eq_true_eq,
      before, after, or_self, ↓reduceIte, low]
    refine ⟨r.slice 0 (start-k), ?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_singleton_self _)
    · rw [slice_pageCount]
      omega
    · intro q member
      rcases List.mem_append.mp member with left | right
      · exact congrArg Prod.snd (List.mem_singleton.mp left)
      · split at right
        · have eq := congrArg Prod.fst (List.mem_singleton.mp right)
          omega
        · cases right

private theorem mapPages_region_left (space : AddressSpace) (start first count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool)
    (nonzero : count ≠ 0) (k : Nat) (r : AddressSpace.Region)
    (found : space.regions[k]? = some r) (low : k < start) :
    ∃ q, (space.mapPages start first count permissions kind grows).regions[k]? = some q ∧
      q.pageCount = min r.pageCount (start-k) := by
  obtain ⟨q, member, size, only⟩ := outside_left r k start count low
  refine ⟨q, ?_, size⟩
  unfold AddressSpace.mapPages
  rw [mapRegion_regions _ _ _ _ nonzero]
  simp only [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, show ¬start=k by omega, ↓reduceIte]
  apply getElem?_foldl_insert_of_unique
  · exact List.mem_flatMap.mpr ⟨(k,r), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, member⟩
  · intro q' member'
    obtain ⟨⟨f,r'⟩, present, piece⟩ := List.mem_flatMap.mp member'
    dsimp only at piece
    have info := mem_outside piece
    have eq : f = k := by rcases info.2.2.2 with h | h <;> omega
    subst f
    have present := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present
    rw [found] at present
    cases present
    exact only q' piece

private theorem mapPages_region_right (space : AddressSpace) (start first count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool)
    (nonzero : count ≠ 0) (old : AddressSpace.Region) (owned : Owns space (start+count) old)
    (k : Nat) (r : AddressSpace.Region) (found : space.regions[k]? = some r)
    (low : start+count ≤ k) :
    (space.mapPages start first count permissions kind grows).regions[k]? = some r := by
  have outside := outside_of_apart r (start := start) (count := count) (first := k) (Or.inr low)
  unfold AddressSpace.mapPages
  rw [mapRegion_regions _ _ _ _ nonzero]
  simp only [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, show ¬start=k by omega, ↓reduceIte]
  apply getElem?_foldl_insert_of_unique
  · exact List.mem_flatMap.mpr ⟨(k,r), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
      by rw [outside]; exact List.mem_singleton_self _⟩
  · intro q member
    obtain ⟨⟨f,r'⟩, present, piece⟩ := List.mem_flatMap.mp member
    have hp := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present
    dsimp only at piece
    have info := mem_outside piece
    by_cases eq : f = k
    · subst f
      rw [found] at hp
      cases hp
      rw [outside] at piece
      exact congrArg Prod.snd (List.mem_singleton.mp piece)
    · have kend : k = start+count := by rcases info.2.2.2 with h | h <;> omega
      have neq : f ≠ start+count := by omega
      rcases owned.2.2 f r' hp neq with below | above
      · have pos : 0 < q.pageCount := by rcases info.2.2.2 with h | h <;> omega
        omega
      · have pos := owned.2.1
        omega

private theorem mapPages_region_origin (space : AddressSpace) (start first count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool)
    (nonzero : count ≠ 0) (k : Nat) (q : AddressSpace.Region)
    (found : (space.mapPages start first count permissions kind grows).regions[k]? = some q)
    (different : k ≠ start) :
    ∃ (f : Nat) (r : AddressSpace.Region), space.regions[f]? = some r ∧ (k,q) ∈ r.outside f start count := by
  unfold AddressSpace.mapPages at found
  rw [mapRegion_regions _ _ _ _ nonzero] at found
  simp only [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq,
    show ¬start=k by omega, ↓reduceIte] at found
  rcases getElem?_foldl_insert _ _ found with member | impossible
  · obtain ⟨⟨f,r⟩, present, piece⟩ := List.mem_flatMap.mp member
    exact ⟨f,r,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present,piece⟩
  · simp at impossible

private theorem location_info (space : AddressSpace) (a bp off : Nat)
    (located : Memory.location space a = some (bp,off)) :
    ∃ f r, space.regions.getEntryLE? (a/BackingStore.pageSize) = some (f,r) ∧
      a/BackingStore.pageSize < f+r.pageCount := by
  have raw := location_backing_page located
  cases page : space.pages[a/BackingStore.pageSize]? with
  | none => simp [page] at raw
  | some data =>
    unfold Memory.location AddressSpace.resolve AddressSpace.mappingAt? AddressSpace.mapping? at located
    rw [Std.TreeMap.get?_eq_getElem?, page] at located
    cases region : space.region? (a/BackingStore.pageSize) with
    | none => simp [region, bind, pure] at located
    | some pair =>
      unfold AddressSpace.region? at region
      cases entry : space.regions.getEntryLE? (a/BackingStore.pageSize) with
      | none => simp [entry] at region
      | some pair' =>
        obtain ⟨f,r⟩ := pair'
        simp only [entry, Option.filter_some] at region
        split at region
        · rename_i bound
          exact ⟨f,r,rfl,of_decide_eq_true bound⟩
        · cases region

private theorem location_of_entry (space : AddressSpace) (a bp : Nat)
    (raw : (space.pages[a/BackingStore.pageSize]?).bind (·.backing) = some bp)
    (f : Nat) (r : AddressSpace.Region)
    (entry : space.regions.getEntryLE? (a/BackingStore.pageSize) = some (f,r))
    (cover : a/BackingStore.pageSize < f+r.pageCount) :
    Memory.location space a = some (bp,a%BackingStore.pageSize) := by
  cases page : space.pages[a/BackingStore.pageSize]? with
  | none => simp [page] at raw
  | some data =>
    simp only [page, Option.bind_some] at raw
    have region : space.region? (a/BackingStore.pageSize) = some (f,r) := by
      simp only [AddressSpace.region?, entry, Option.filter_some, decide_eq_true cover, ↓reduceIte]
    simp [Memory.location,AddressSpace.resolve,AddressSpace.mappingAt?,AddressSpace.mapping?,
      Std.TreeMap.get?_eq_getElem?,page,region,bind,pure,AddressSpace.Region.mapping,raw]

private theorem mapPages_old_location (space : AddressSpace) (start first count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool)
    (nonzero : count ≠ 0) (old : AddressSpace.Region) (owned : Owns space (start+count) old)
    (a bp off : Nat)
    (outside : ¬(start ≤ a/BackingStore.pageSize ∧ a/BackingStore.pageSize < start+count))
    (located : Memory.location (space.mapPages start first count permissions kind grows) a = some (bp,off)) :
    Memory.location space a = some (bp,off) := by
  have raw := location_backing_page located
  have offset := Memory.location_offset_eq _ _ _ located
  dsimp only at offset
  unfold AddressSpace.mapPages at raw
  rw [mapRegion_pages _ _ _ _ nonzero, ite_eq_right outside] at raw
  obtain ⟨f,r,entry,cover⟩ := location_info _ a bp off located
  obtain ⟨present,low,maximal⟩ := entryLE_spec _ _ _ _ entry
  have freshOwn : Owns (space.mapPages start first count permissions kind grows) start
      {pageCount:=count,permissions,kind,growsDown:=grows} := by
    exact owns_mapRegion_new space start
      ({pageCount:=count,permissions,kind,growsDown:=grows} : AddressSpace.Region)
      (fun offset => ({backing := some (first + offset)} : AddressSpace.Page)) (Nat.pos_of_ne_zero nonzero)
  have different : f ≠ start := by
    intro eq
    subst f
    rw [freshOwn.1] at present
    cases present
    exact outside ⟨low,cover⟩
  obtain ⟨f0,r0,original,piece⟩ := mapPages_region_origin space start first count permissions kind grows
    nonzero f r present different
  have parts := mem_outside piece
  have same : f0 = f := by
    by_cases left : a/BackingStore.pageSize < start
    · rcases parts.2.2.2 with h | h <;> omega
    · have right : start+count ≤ a/BackingStore.pageSize := by omega
      have ownerFound := mapPages_region_right space start first count permissions kind grows nonzero old owned
        (start+count) old owned.1 (Nat.le_refl _)
      have after := maximal (start+count) old ownerFound right
      by_cases eq : f0 = f
      · exact eq
      · have endKey : f = start+count := by rcases parts.2.2.2 with h | h <;> omega
        have neq : f0 ≠ start+count := by omega
        rcases owned.2.2 f0 r0 original neq with below | above
        · have positive : 0 < r.pageCount := by rcases parts.2.2.2 with h | h <;> omega
          omega
        · have positive := owned.2.1
          omega
  subst f0
  have oldMax : ∀ k q, space.regions[k]? = some q → k ≤ a/BackingStore.pageSize → k ≤ f := by
    intro k q found le
    by_cases left : a/BackingStore.pageSize < start
    · obtain ⟨q',found',_⟩ := mapPages_region_left space start first count permissions kind grows nonzero
        k q found (by omega)
      exact maximal k q' found' le
    · have right : start+count ≤ a/BackingStore.pageSize := by omega
      by_cases below : k < start+count
      · have ownerFound := mapPages_region_right space start first count permissions kind grows nonzero old owned
          (start+count) old owned.1 (Nat.le_refl _)
        have endLe := maximal (start+count) old ownerFound right
        omega
      · exact maximal k q (mapPages_region_right space start first count permissions kind grows nonzero old owned
          k q found (by omega)) le
  have oldEntry := getEntryLE?_of_max space.regions original low oldMax
  have oldCover : a/BackingStore.pageSize < f+r0.pageCount := by
    have bounded := parts.2.2.1
    omega
  have result := location_of_entry space a bp raw f r0 oldEntry oldCover
  rw [offset]
  exact result

private theorem owned_location (space : AddressSpace) (f : Nat) (r : AddressSpace.Region)
    (owned : Owns space f r) (a bp : Nat) (low : f ≤ a/BackingStore.pageSize)
    (high : a/BackingStore.pageSize < f+r.pageCount)
    (raw : (space.pages[a/BackingStore.pageSize]?).bind (·.backing) = some bp) :
    Memory.location space a = some (bp,a%BackingStore.pageSize) := by
  have entry := getEntryLE?_of_max space.regions owned.1 low (by
    intro k q found bound
    by_cases same : k = f
    · exact Nat.le_of_eq same
    · rcases owned.2.2 k q found same with left | right <;> omega)
  exact location_of_entry space a bp raw f r entry high

private theorem merged_old_location (space : AddressSpace) (start first count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (nonzero : count ≠ 0) (old : AddressSpace.Region) (owned : Owns space (start+count) old)
    (a bp off : Nat)
    (outside : ¬(start ≤ a/BackingStore.pageSize ∧ a/BackingStore.pageSize < start+count))
    (located : Memory.location
      ({space.mapPages start first count permissions kind true with
        regions := ((space.mapPages start first count permissions kind true).regions.erase (start+count)).insert start
          {pageCount:=count+old.pageCount,permissions,kind,growsDown:=true,
            wipeOnFork:=old.wipeOnFork}} : AddressSpace) a = some (bp,off)) :
    Memory.location space a = some (bp,off) := by
  let base := space.mapPages start first count permissions kind true
  let extended : AddressSpace.Region :=
    {pageCount:=count+old.pageCount,permissions,kind,growsDown:=true,wipeOnFork:=old.wipeOnFork}
  let grown : AddressSpace := {base with regions := (base.regions.erase (start+count)).insert start extended}
  change Memory.location grown a = some (bp,off) at located
  have offset := Memory.location_offset_eq _ _ _ located
  dsimp only at offset
  have rawBase := location_backing_page located
  change (base.pages[a/BackingStore.pageSize]?).bind (·.backing) = some bp at rawBase
  have rawOld := rawBase
  dsimp only [base] at rawOld
  unfold AddressSpace.mapPages at rawOld
  rw [mapRegion_pages _ _ _ _ nonzero, ite_eq_right outside] at rawOld
  obtain ⟨f,r,entry,cover⟩ := location_info grown a bp off located
  obtain ⟨present,low,maximal⟩ := entryLE_spec _ _ _ _ entry
  have inserted : grown.regions[start]? = some extended := by simp [grown]
  by_cases eq : f = start
  · subst f
    rw [inserted] at present
    cases present
    have right : start+count ≤ a/BackingStore.pageSize := by omega
    have high : a/BackingStore.pageSize < start+count+old.pageCount := by
      change a/BackingStore.pageSize < start+(count+old.pageCount) at cover
      omega
    rw [offset]
    exact owned_location space (start+count) old owned a bp right high rawOld
  · have baseFound : base.regions[f]? = some r := by
      change (((base.regions.erase (start+count)).insert start extended)[f]?) = some r at present
      simp only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,
        show ¬start=f by omega,↓reduceIte] at present
      split at present
      · cases present
      · exact present
    have freshOwn : Owns base start {pageCount:=count,permissions,kind,growsDown:=true} :=
      owns_mapRegion_new space start
        ({pageCount:=count,permissions,kind,growsDown:=true} : AddressSpace.Region)
        (fun offset => ({backing:=some (first+offset)} : AddressSpace.Page)) (Nat.pos_of_ne_zero nonzero)
    have endLe : a/BackingStore.pageSize < start+count ∨ start+count ≤ f := by
      by_cases before : a/BackingStore.pageSize < start+count
      · exact Or.inl before
      · have startLe := maximal start extended inserted (by omega)
        rcases freshOwn.2.2 f r baseFound eq with left | right
        · omega
        · exact Or.inr right
    have baseMax : ∀ k q, base.regions[k]? = some q → k ≤ a/BackingStore.pageSize → k ≤ f := by
      intro k q found bound
      by_cases atStart : k = start
      · subst k
        exact maximal start extended inserted bound
      · by_cases atEnd : k = start+count
        · rcases endLe with left | right <;> omega
        · have kept : grown.regions[k]? = some q := by
            simp only [grown,Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,
              show ¬start=k by omega,show ¬start+count=k by omega,↓reduceIte]
            exact found
          exact maximal k q kept bound
    have baseEntry := getEntryLE?_of_max base.regions baseFound low baseMax
    have baseLocation := location_of_entry base a bp rawBase f r baseEntry cover
    rw [← offset] at baseLocation
    exact mapPages_old_location space start first count permissions kind true nonzero old owned a bp off outside baseLocation

theorem stackGrowth_location_split (s : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (spaceFound : s.space? spaceId = some space)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (region : AddressSpace.Region) (owned : Owns space (start + count) region) :
    ∃ grown, (StackGrowth.grow s spaceId start count permissions kind).space? spaceId = some grown ∧
      ∀ address bp off, Memory.location grown address = some (bp,off) →
        ((start ≤ address/BackingStore.pageSize ∧ address/BackingStore.pageSize < start+count) ∧
          bp = s.backing.nextPage + (address/BackingStore.pageSize-start) ∧
          off = address%BackingStore.pageSize) ∨ Memory.location space address = some (bp,off) := by
  by_cases zero : count = 0
  · subst count
    refine ⟨space, by simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using spaceFound, ?_⟩
    intro a bp off located
    exact Or.inr located
  · let base := space.mapPages start s.backing.nextPage count permissions kind true
    let extended : AddressSpace.Region :=
      {pageCount:=count+region.pageCount,permissions,kind,growsDown:=true,wipeOnFork:=region.wipeOnFork}
    have ownedFresh : Owns base start {pageCount:=count,permissions,kind,growsDown:=true} :=
      owns_mapRegion_new space start
        ({pageCount:=count,permissions,kind,growsDown:=true} : AddressSpace.Region)
        (fun offset => ({backing:=some (s.backing.nextPage+offset)} : AddressSpace.Page)) (Nat.pos_of_ne_zero zero)
    have ownedOld := mapPages_region_right space start s.backing.nextPage count permissions kind true zero region owned
      (start+count) region owned.1 (Nat.le_refl _)
    have alternatives : ∃ grown,
        (StackGrowth.grow s spaceId start count permissions kind).space? spaceId = some grown ∧
        (grown = base ∨ grown = {base with regions := (base.regions.erase (start+count)).insert start extended}) := by
      have present : s.spaces[spaceId]? = some space := spaceFound
      simp only [StackGrowth.grow,beq_iff_eq,zero,ite_false,KernelData.space?,
        KernelData.mapFreshPages,KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,
        KernelData.modifySpace,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,present,Option.map_some]
      change ∃ grown, (some (match base.regions[start]?,base.regions[start+count]? with
        | some added,some previous =>
            if !({added with wipeOnFork := previous.wipeOnFork} : AddressSpace.Region).mayMerge previous
            then base else
            {base with
              regions := (base.regions.erase (start+count)).insert start
                {added with wipeOnFork := previous.wipeOnFork, pageCount:=count+previous.pageCount}}
        | _,_ => base)) = some grown ∧ _
      rw [ownedFresh.1,ownedOld]
      dsimp only
      split
      · exact ⟨base,rfl,Or.inl rfl⟩
      · exact ⟨_,rfl,Or.inr rfl⟩
    obtain ⟨grown,found,alternatives⟩ := alternatives
    refine ⟨grown,found,?_⟩
    intro a bp off located
    have raw := location_backing_page located
    have offset := Memory.location_offset_eq _ _ _ located
    dsimp only at offset
    have pages : grown.pages = base.pages := by rcases alternatives with rfl | rfl <;> rfl
    rw [pages] at raw
    change ((space.mapPages start s.backing.nextPage count permissions kind true).pages[a/BackingStore.pageSize]?).bind (·.backing) = some bp at raw
    unfold AddressSpace.mapPages at raw
    rw [mapRegion_pages _ _ _ _ zero] at raw
    by_cases inside : start ≤ a/BackingStore.pageSize ∧ a/BackingStore.pageSize < start+count
    · rw [ite_eq_left inside] at raw
      simp only [Option.bind_some,Option.some.injEq] at raw
      exact Or.inl ⟨inside,raw.symm,offset⟩
    · right
      rcases alternatives with rfl | rfl
      · exact mapPages_old_location space start s.backing.nextPage count permissions kind true zero region owned a bp off inside located
      · exact merged_old_location space start s.backing.nextPage count permissions kind zero region owned a bp off inside located

theorem stackGrowth_injective (s : KernelData) (task : Task)
    (current : s.currentTask? = some task) (space : AddressSpace)
    (spaceFound : s.space? task.space = some space)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (region : AddressSpace.Region) (owned : Owns space (start + count) region)
    (allocated : ∀ (P bp : Nat), (space.pages[P]?).bind (·.backing) = some bp → bp < s.backing.nextPage)
    (addresses : Nat → Prop) (unique : Injective s addresses) :
    Injective (StackGrowth.grow s task.space start count permissions kind) addresses := by
  obtain ⟨grown, found, locations⟩ := stackGrowth_location_split s task.space space spaceFound start count permissions kind region owned
  have same := stackGrowth_sameTasks s task.space start count permissions kind
  have tasks : (StackGrowth.grow s task.space start count permissions kind).task? = s.task? := by
    funext tid
    simp only [KernelData.task?, same.tasks]
  have current' : (StackGrowth.grow s task.space start count permissions kind).currentTask? = some task := by
    simpa only [KernelData.currentTask?, same.current, tasks] using current
  have oldSpace : Memory.space s = space := by
    have spaceOfTask : s.space? task.space = some space := spaceFound
    simp only [Memory.space, KernelData.currentSpace?, current, Option.bind_some, spaceOfTask,
      Option.getD_some]
  have newSpace : Memory.space (StackGrowth.grow s task.space start count permissions kind) = grown := by
    simp only [Memory.space, KernelData.currentSpace?, current', Option.bind_some, found, Option.getD_some]
  intro a b ha hb different cell locA locB
  rw [newSpace] at locA locB
  rcases locations a cell.1 cell.2 locA with ⟨insideA, freshA, offsetA⟩ | oldA
  · rcases locations b cell.1 cell.2 locB with ⟨insideB, freshB, offsetB⟩ | oldB
    · have pages := Nat.add_left_cancel (freshA.symm.trans freshB)
      have offsets := offsetA.symm.trans offsetB
      simp only [BackingStore.pageSize] at pages offsets insideA insideB
      exact different (by omega)
    · have old := allocated (b/BackingStore.pageSize) cell.1 (location_backing_page oldB)
      have fresh : s.backing.nextPage ≤ cell.1 := by rw [freshA]; exact Nat.le_add_right _ _
      exact False.elim (Nat.not_lt_of_ge fresh old)
  · rcases locations b cell.1 cell.2 locB with ⟨insideB, freshB, offsetB⟩ | oldB
    · have old := allocated (a/BackingStore.pageSize) cell.1 (location_backing_page oldA)
      have fresh : s.backing.nextPage ≤ cell.1 := by rw [freshB]; exact Nat.le_add_right _ _
      exact False.elim (Nat.not_lt_of_ge fresh old)
    · rw [←oldSpace] at oldA oldB
      exact unique a b ha hb different cell oldA oldB

theorem stackGrowth_user_injective (s : KernelData) (task : Task)
    (current : s.currentTask? = some task) (space : AddressSpace)
    (spaceFound : s.space? task.space = some space)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (region : AddressSpace.Region) (owned : Owns space (start + count) region)
    (allocated : ∀ (P bp : Nat), (space.pages[P]?).bind (·.backing) = some bp → bp < s.backing.nextPage)
    (unique : Injective s (fun address => address < Memory.userLimit)) :
    Injective (StackGrowth.grow s task.space start count permissions kind)
      (fun address => address < Memory.userLimit) :=
  stackGrowth_injective s task current space spaceFound start count permissions kind region owned allocated _ unique

theorem stackGrowth_full_injective (s : KernelData) (task : Task)
    (current : s.currentTask? = some task) (space : AddressSpace)
    (spaceFound : s.space? task.space = some space)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (region : AddressSpace.Region) (owned : Owns space (start + count) region)
    (allocated : ∀ (P bp : Nat), (space.pages[P]?).bind (·.backing) = some bp → bp < s.backing.nextPage)
    (unique : Injective s (fun _ => True)) :
    Injective (StackGrowth.grow s task.space start count permissions kind) (fun _ => True) :=
  stackGrowth_injective s task current space spaceFound start count permissions kind region owned allocated _ unique

theorem interpreterMapped_mapFreshPages (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    (k.mapFreshPages id start count permissions kind growsDown).interpreterMapped =
      k.interpreterMapped := by
  letI : Std.LawfulEqCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) := {
    eq_of_compare := fun {a b} eq => by
      rw [spaceId_compare, Std.compare_eq_iff_eq] at eq
      cases a; cases b; simp_all }
  have interp : ∀ (space : AddressSpace) (first : Nat),
      (space.mapPages start first count permissions kind growsDown).interpreter =
        space.interpreter := by
    intro space first
    unfold AddressSpace.mapPages AddressSpace.mapRegion
    split
    · rfl
    · dsimp only
      unfold AddressSpace.unmapPages
      split <;> rfl
  funext file
  unfold KernelData.interpreterMapped
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Prod.exists, beq_iff_eq]
  constructor
  · rintro ⟨a, sp, mem, h⟩
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some] at mem
    change ((k.allocateZeroed count).2.spaces.modify id _)[a]? = some sp at mem
    rw [Std.TreeMap.getElem?_modify] at mem
    split at mem
    · rename_i same
      obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      obtain ⟨sp₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp mem
      exact ⟨id, sp₀, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h₀, (interp _ _).symm.trans h⟩
    · exact ⟨a, sp, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr mem, h⟩
  · rintro ⟨a, sp, mem, h⟩
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some] at mem
    by_cases same : compare id a = .eq
    · obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      refine ⟨id, sp.mapPages start (k.allocateZeroed count).1 count permissions kind growsDown,
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, (interp _ _).trans h⟩
      change ((k.allocateZeroed count).2.spaces.modify id _)[id]? = _
      rw [Std.TreeMap.getElem?_modify, ite_eq_left same]
      change (k.spaces[id]?).map _ = _
      rw [mem]
      rfl
    · refine ⟨a, sp, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, h⟩
      change ((k.allocateZeroed count).2.spaces.modify id _)[a]? = _
      rw [Std.TreeMap.getElem?_modify, ite_eq_right same]
      exact mem

end LinuxUserProofs.VM
