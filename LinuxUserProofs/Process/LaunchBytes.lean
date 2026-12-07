import LinuxUserProofs.Process.ChildSpace
import LinuxUserProofs.Process.LaunchRegions
import LinuxUserProofs.Process.PairedMemory
import LinuxUserProofs.VM.ImagePages

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Loader

private structure ImagePair (baseA baseB used : Nat) (a b : Image) : Prop where
  nextA : a.backing.nextPage = baseA + used
  nextB : b.backing.nextPage = baseB + used
  pages : ∀ (v : Nat), (a.space.pages[v]? = none ∧ b.space.pages[v]? = none) ∨
    ∃ i < used, a.space.pages[v]? = some ({ backing := some (baseA + i) } : AddressSpace.Page) ∧
      b.space.pages[v]? = some ({ backing := some (baseB + i) } : AddressSpace.Page)
  bytes : ∀ i < used, ∀ off < BackingStore.pageSize,
    a.backing.read (baseA + i) off = b.backing.read (baseB + i) off

private theorem run_bytes (a b : BackingStore) (baseA baseB used i off : Nat)
    (inside : off < BackingStore.pageSize)
    (same : a.read (baseA + i) off = b.read (baseB + i) off)
    (start : Nat) (xs : List UInt8) :
    (writeRegion a (baseA + used) start xs).read (baseA + i) off =
    (writeRegion b (baseB + used) start xs).read (baseB + i) off := by
  unfold writeRegion
  generalize xs.zipIdx = writes
  induction writes generalizing a b with
  | nil => exact same
  | cons x rest ih =>
    obtain ⟨value, index⟩ := x
    apply ih
    dsimp only
    simp only [pageSize]
    rw [Memory.read_write _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) inside,
      Memory.read_write _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) inside]
    simp [Nat.add_assoc, same]

private theorem runs_bytes (a b : BackingStore) (baseA baseB used i off : Nat)
    (inside : off < BackingStore.pageSize)
    (same : a.read (baseA + i) off = b.read (baseB + i) off)
    (runs : List (Nat × List UInt8)) :
    (runs.foldl (fun s x => writeRegion s (baseA + used) x.1 x.2) a).read (baseA + i) off =
    (runs.foldl (fun s x => writeRegion s (baseB + used) x.1 x.2) b).read (baseB + i) off := by
  induction runs generalizing a b with
  | nil => exact same
  | cons x rest ih => exact ih _ _ (run_bytes _ _ _ _ _ _ _ inside same x.1 x.2)

private theorem mapped_page (s : AddressSpace) (start first count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool)
    (v : Nat) (nonempty : count ≠ 0) :
    (s.mapPages start first count perms kind grows).pages[v]? =
      if start ≤ v ∧ v < start + count then some {backing := some (first + (v - start))}
      else s.pages[v]? :=
  VM.mapRegion_pages s start {pageCount := count, permissions := perms, kind, growsDown := grows}
    _ nonempty v

private theorem ImagePair.fresh {baseA baseB used : Nat} {a b : Image}
    (h : ImagePair baseA baseB used a b) (start count : Nat) (perms : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (grows : Bool) :
    ImagePair baseA baseB (used + count)
      (mapFresh a start count perms runs kind grows) (mapFresh b start count perms runs kind grows) := by
  obtain ⟨ha, hb, pages, bytes⟩ := h
  constructor
  · rw [VM.mapFresh_nextPage, ha, Nat.add_assoc]
  · rw [VM.mapFresh_nextPage, hb, Nat.add_assoc]
  · intro v
    change ((a.space.mapPages _ _ _ _ _ _).pages[v]? = none ∧
      (b.space.mapPages _ _ _ _ _ _).pages[v]? = none) ∨ _
    by_cases empty : count = 0
    · subst count
      simpa [mapFresh, AddressSpace.mapPages, AddressSpace.mapRegion] using pages v
    · simp only [mapFresh, BackingStore.allocate, mapped_page _ _ _ _ _ _ _ _ empty, ha, hb]
      by_cases inNew : start / pageSize ≤ v ∧ v < start / pageSize + count
      · right
        refine ⟨used + (v - start / pageSize), by omega, ?_, ?_⟩ <;>
          simp [inNew, Nat.add_assoc]
      · simp only [inNew, ite_false]
        rcases pages v with none | ⟨i, hi, foundA, foundB⟩
        · exact .inl none
        · exact .inr ⟨i, by omega, foundA, foundB⟩
  · intro i hi off inside
    change (runs.foldl _ ((a.backing.allocate count).2.clearPages a.backing.nextPage count)).read _ _ =
      (runs.foldl _ ((b.backing.allocate count).2.clearPages b.backing.nextPage count)).read _ _
    simp only [BackingStore.allocate, ha, hb]
    apply runs_bytes _ _ _ _ _ _ _ inside
    by_cases old : i < used
    · rw [VM.read_clearPages_outside _ _ _ _ _ inside (by omega),
        VM.read_clearPages_outside _ _ _ _ _ inside (by omega)]
      exact bytes i old off inside
    · rw [VM.read_clearPages_inside _ _ _ _ _ inside (by omega),
        VM.read_clearPages_inside _ _ _ _ _ inside (by omega)]

private theorem ImagePair.segment {baseA baseB used : Nat} {a b : Image}
    (h : ImagePair baseA baseB used a b) (exe : Executable) (seg : LoadSegment) :
    ∃ n, ImagePair baseA baseB n (mapSegment exe a seg) (mapSegment exe b seg) := by
  have file : ∃ n, ImagePair baseA baseB n (mapFile exe a seg) (mapFile exe b seg) := by
    by_cases maps : pageStart seg.vaddr < seg.fileRegionEnd
    · simp only [mapFile, maps, ite_true]
      exact ⟨_, h.fresh ..⟩
    · simpa only [mapFile, maps, ite_false] using (Exists.intro used h)
  obtain ⟨n, mapped⟩ := file
  unfold mapSegment mapBss
  split
  · exact ⟨_, mapped.fresh ..⟩
  · exact ⟨_, mapped⟩

private theorem images_paired (layout : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (a b : BackingStore) (file : Option FileId) :
    ∃ n, ImagePair a.nextPage b.nextPage n (layout.image exe input choice a file none)
      (layout.image exe input choice b file none) := by
  have init : ImagePair a.nextPage b.nextPage 0 {backing := a} {backing := b} :=
    ⟨rfl, rfl, fun _ => .inl ⟨rfl, rfl⟩, by intros; omega⟩
  have segs (loads : List LoadSegment) (n : Nat) (x y : Image) (start : ImagePair a.nextPage b.nextPage n x y) :
      ∃ m, ImagePair a.nextPage b.nextPage m
        (loads.foldl (fun img seg => mapSegment exe img (seg.shift (bias exe choice))) x)
        (loads.foldl (fun img seg => mapSegment exe img (seg.shift (bias exe choice))) y) := by
    induction loads generalizing x y n with
    | nil => exact ⟨_, start⟩
    | cons seg rest ih =>
      obtain ⟨m, h⟩ := start.segment exe (seg.shift (bias exe choice))
      exact ih m _ _ h
  unfold Layout.image
  obtain ⟨n, h⟩ := segs exe.loads _ _ _ (init.fresh layout.bottom ((layout.top - layout.bottom) / pageSize)
    {read := true, write := true, execute := exe.executableStack} _ .privateAnonymous true)
  exact ⟨n, h.nextA, h.nextB, h.pages, h.bytes⟩

theorem launch_child_space (layout : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (a b : BackingStore) (file : Option FileId) :
    let x := layout.image exe input choice a file none
    let y := layout.image exe input choice b file none
    ∃ n, ChildSpace (PageRenaming.allocation a.nextPage b.nextPage n) x.space y.space x.backing y.backing := by
  intro x y
  obtain ⟨n, h⟩ := images_paired layout exe input choice a b file
  change ImagePair a.nextPage b.nextPage n x y at h
  obtain ⟨regions, executable, brk⟩ := launch_regions layout exe input choice a b file
  refine ⟨n, regions, executable, brk, rfl, ?_, ?_⟩
  · intro v
    rcases h.pages v with ⟨pa, pb⟩ | ⟨i, hi, pa, pb⟩ <;> rw [pa, pb] <;> rfl
  · intro v p q pa pb hp hq ha hb
    rcases h.pages v with ⟨noPage, _⟩ | ⟨i, hi, ja, sb⟩
    · rw [noPage] at hp; contradiction
    · obtain rfl := Option.some.inj (hp.symm.trans ja)
      obtain rfl := Option.some.inj (hq.symm.trans sb)
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      exact ⟨⟨i, hi, rfl, rfl⟩, fun off => h.bytes i hi off.val off.isLt⟩

theorem launch_bytes (layout : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (a b : BackingStore) (file : Option FileId) (access : AddressSpace.Access) (addr : Nat) :
    let x := layout.image exe input choice a file none
    let y := layout.image exe input choice b file none
    x.space.readByte? x.backing access addr = y.space.readByte? y.backing access addr := by
  intro x y
  obtain ⟨n, h⟩ := images_paired layout exe input choice a b file
  change ImagePair a.nextPage b.nextPage n x y at h
  have region : x.space.region? (addr / BackingStore.pageSize) = y.space.region? (addr / BackingStore.pageSize) := by
    unfold AddressSpace.region?
    rw [(launch_regions layout exe input choice a b file).1]
  rcases h.pages (addr / BackingStore.pageSize) with ⟨pa, pb⟩ | ⟨i, hi, pa, pb⟩
  · simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
      Std.TreeMap.get?_eq_getElem?, pa, pb]
  · have eq := h.bytes i hi (addr % BackingStore.pageSize) (Nat.mod_lt _ (by decide))
    cases r : y.space.region? (addr / BackingStore.pageSize) with
    | none =>
      simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
        Std.TreeMap.get?_eq_getElem?, pa, pb, region, r]
    | some value =>
      obtain ⟨v, reg⟩ := value
      simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
        Std.TreeMap.get?_eq_getElem?, pa, pb, region, r, AddressSpace.Region.mapping, eq]

private theorem ImagePair.locations {baseA baseB used : Nat} {x y : Image}
    (h : ImagePair baseA baseB used x y) (regions : x.space.regions = y.space.regions) (addr : Nat) :
    (Memory.location x.space addr = none ∧ Memory.location y.space addr = none) ∨
    ∃ i < used, Memory.location x.space addr = some (baseA + i, addr % BackingStore.pageSize) ∧
      Memory.location y.space addr = some (baseB + i, addr % BackingStore.pageSize) := by
  have region : x.space.region? (addr / BackingStore.pageSize) = y.space.region? (addr / BackingStore.pageSize) := by
    simp only [AddressSpace.region?, regions]
  rcases h.pages (addr / BackingStore.pageSize) with ⟨pa, pb⟩ | ⟨i, hi, pa, pb⟩
  · left
    simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
      Std.TreeMap.get?_eq_getElem?, pa, pb]
  · cases r : y.space.region? (addr / BackingStore.pageSize) with
    | none =>
      left
      simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
        Std.TreeMap.get?_eq_getElem?, pa, pb, region, r]
    | some val =>
      refine .inr ⟨i, hi, ?_⟩
      simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
        Std.TreeMap.get?_eq_getElem?, pa, pb, region, r, AddressSpace.Region.mapping]

theorem launch_memory (layout : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (a b : BackingStore) (file : Option FileId) :
    let x := layout.image exe input choice a file none
    let y := layout.image exe input choice b file none
    MemoryAgrees x.space y.space x.backing y.backing := by
  intro x y
  obtain ⟨n, h⟩ := images_paired layout exe input choice a b file
  change ImagePair a.nextPage b.nextPage n x y at h
  have regions := (launch_regions layout exe input choice a b file).1
  constructor
  · intro v w
    rcases h.locations regions v with ⟨va, vb⟩ | ⟨i, _, va, vb⟩ <;>
      rcases h.locations regions w with ⟨wa, wb⟩ | ⟨j, _, wa, wb⟩ <;>
      simp [Aliases, va, vb, wa, wb]
  · intro v
    rcases h.locations regions v with ⟨va, vb⟩ | ⟨i, hi, va, vb⟩
    · simp [Memory.byte, va, vb]
    · simpa only [Memory.byte, va, vb] using h.bytes i hi (v % BackingStore.pageSize) (Nat.mod_lt _ (by decide))

theorem launch_pte_range (layout : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (store : BackingStore) (file : Option FileId) {v page : Nat} {p : AddressSpace.Page}
    (found : (layout.image exe input choice store file none).space.pages[v]? = some p)
    (backed : p.backing = some page) :
    store.nextPage ≤ page ∧ page < (layout.image exe input choice store file none).backing.nextPage := by
  obtain ⟨n,h⟩ := images_paired layout exe input choice store store file
  rcases h.pages v with absent | ⟨i,bound,atPage,_⟩
  · simp [found] at absent
  · obtain rfl := Option.some.inj (found.symm.trans atPage)
    obtain rfl := Option.some.inj backed
    rw [h.nextA]
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left bound _⟩

theorem launch_fresh (layout : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (store : BackingStore) (file : Option FileId) (addr page off : Nat) :
    let image := layout.image exe input choice store file none
    Memory.location image.space addr = some (page, off) →
      store.nextPage ≤ page ∧ page < image.backing.nextPage := by
  intro image loc
  obtain ⟨n, h⟩ := images_paired layout exe input choice store store file
  change ImagePair store.nextPage store.nextPage n image image at h
  rcases h.locations rfl addr with ⟨absent, _⟩ | ⟨i, hi, mapped, _⟩
  · simp [loc] at absent
  · rw [loc] at mapped
    have eqPage : page = store.nextPage + i := (Prod.mk.inj (Option.some.inj mapped)).1
    rw [eqPage, h.nextA]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩

theorem launch_separates (layout : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (store : BackingStore) (file : Option FileId) (gate : AddressSpace)
    (allocated : ∀ v p off, Memory.location gate v = some (p, off) → p < store.nextPage)
    (gateAddr engineAddr : Nat) :
    TwoProcessFrame.SeparatedAt gate (layout.image exe input choice store file none).space gateAddr engineAddr := by
  rintro ⟨page, off⟩ left right
  exact (Nat.not_le_of_lt (allocated _ _ _ left)) ((launch_fresh layout exe input choice store file _ _ _ right).1)

end LinuxUserProofs.EngineProjection
