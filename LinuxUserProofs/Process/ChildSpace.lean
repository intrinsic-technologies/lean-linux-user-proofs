import LinuxUserProofs.Process.PairedAccess
import LinuxUserProofs.Step.DataModel

namespace LinuxUserProofs.EngineProjection

open LinuxUser

structure PageRenaming where
  maps : Nat → Nat → Prop
  uniqueRight : ∀ {a b c}, maps a b → maps a c → b = c
  uniqueLeft : ∀ {a b c}, maps a c → maps b c → a = b

def PageRenaming.allocation (a b n : Nat) : PageRenaming where
  maps := fun p q => ∃ i < n, p = a + i ∧ q = b + i
  uniqueRight := by rintro _ _ _ ⟨i, _, h, h'⟩ ⟨j, _, k, k'⟩; omega
  uniqueLeft := by rintro _ _ _ ⟨i, _, h, h'⟩ ⟨j, _, k, k'⟩; omega

def pageView (p : AddressSpace.Page) : AddressSpace.Page :=
  {p with backing := p.backing.map (fun _ => 0)}

structure ChildSpace (rho : PageRenaming) (a b : AddressSpace) (real stand : BackingStore) : Prop where
  regions : a.regions = b.regions
  executable : a.executable = b.executable
  programBreak : a.programBreak = b.programBreak
  imageDataBytes : a.imageDataBytes = b.imageDataBytes
  pages : ∀ (v : Nat), a.pages[v]?.map pageView = b.pages[v]?.map pageView
  backed : ∀ (v : Nat) (p q : AddressSpace.Page) (pa pb : Nat), a.pages[v]? = some p → b.pages[v]? = some q →
    p.backing = some pa → q.backing = some pb →
    rho.maps pa pb ∧ ∀ off : Fin BackingStore.pageSize, real.read pa off = stand.read pb off

theorem ChildSpace.reback {rho a b real stand} (h : ChildSpace rho a b real stand)
    (next : BackingStore)
    (kept : ∀ (v : Nat) (p : AddressSpace.Page) (pa : Nat), a.pages[v]? = some p → p.backing = some pa →
      ∀ off : Fin BackingStore.pageSize, next.read pa off = real.read pa off) :
    ChildSpace rho a b next stand := by
  refine ⟨h.regions, h.executable, h.programBreak, h.imageDataBytes, h.pages, ?_⟩
  intro v p q pa pb hp hq ha hb
  obtain ⟨renamed, bytes⟩ := h.backed v p q pa pb hp hq ha hb
  exact ⟨renamed, fun off => (kept v p pa hp ha off).trans (bytes off)⟩

private theorem ChildSpace.pageViewsEquiv {rho a b real stand} (h : ChildSpace rho a b real stand) :
    (a.pages.map fun _ => pageView).Equiv (b.pages.map fun _ => pageView) := by
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro v
  simpa only [Std.TreeMap.getElem?_map] using h.pages v

theorem ChildSpace.page_count {rho a b real stand} (h : ChildSpace rho a b real stand) : a.pages.size = b.pages.size := by
  simpa only [Std.TreeMap.size_map] using h.pageViewsEquiv.size_eq

theorem ChildSpace.userPageCount {rho a b real stand} (h : ChildSpace rho a b real stand) :
    a.userPageCount = b.userPageCount := by
  have keys : a.pages.keys = b.pages.keys := by
    simpa only [Std.TreeMap.keys_map] using h.pageViewsEquiv.keys_eq
  let limit := AddressSpace.userAddressLimit / BackingStore.pageSize
  have suffix (space : AddressSpace) : space.pages[limit...*].iter.length =
      (space.pages.keys.filter fun page => (compare page limit).isGE).length := by
    rw [← Std.Iter.length_toList_eq_length]
    simp only [Std.Slice.toList_iter, Std.TreeMap.toList_rci,
      ← Std.TreeMap.map_fst_toList_eq_keys, List.filter_map, List.length_map, Function.comp_def]
  change a.pages.size - a.pages[limit...*].iter.length = b.pages.size - b.pages[limit...*].iter.length
  rw [suffix a, suffix b, h.page_count, keys]

theorem ChildSpace.write {rho a b real stand} (h : ChildSpace rho a b real stand)
    {left right : Nat} (target : rho.maps left right) (offset : Fin BackingStore.pageSize) (value : UInt8) :
    ChildSpace rho a b (real.write left offset value) (stand.write right offset value) := by
  refine ⟨h.regions, h.executable, h.programBreak, h.imageDataBytes, h.pages, ?_⟩
  intro v p q pa pb hp hq ha hb
  obtain ⟨renamed, bytes⟩ := h.backed v p q pa pb hp hq ha hb
  refine ⟨renamed, fun off => ?_⟩
  have same : left = pa ↔ right = pb := ⟨fun e => rho.uniqueRight (e ▸ target) renamed,
    fun e => rho.uniqueLeft (e ▸ target) renamed⟩
  rw [Memory.read_write _ _ _ _ _ _ offset.isLt off.isLt, Memory.read_write _ _ _ _ _ _ offset.isLt off.isLt]
  simp only [Prod.mk.injEq, same, bytes off]

def translationView (m : AddressSpace.Mapping) : AddressSpace.Permissions × Bool :=
  (m.pagePermissions, m.present)

private theorem region_translation_view (r : AddressSpace.Region) (off : Nat) (p : AddressSpace.Page) :
    translationView (r.mapping off (pageView p)) = translationView (r.mapping off p) := by
  cases p with
  | mk backing state =>
    cases backing <;> cases kind : r.kind.advance off <;> cases state <;>
      simp [pageView, translationView, AddressSpace.Region.mapping, AddressSpace.Mapping.pagePermissions,
        AddressSpace.Mapping.present, kind]

private theorem mapping_view (a : AddressSpace) (v : Nat) :
    (a.mapping? v).map translationView =
      (a.pages[v]?.map pageView).bind fun p => (a.region? v).map fun r =>
        translationView (r.2.mapping (v-r.1) p) := by
  unfold AddressSpace.mapping?
  simp only [Std.TreeMap.get?_eq_getElem?]
  cases hp : a.pages[v]? with
  | none => rfl
  | some p =>
    cases hr : a.region? v with
    | none => rfl
    | some r => exact congrArg some (region_translation_view r.2 _ p).symm

theorem ChildSpace.translation {rho a b real stand} (h : ChildSpace rho a b real stand) (addr : Nat) :
    (a.mappingAt? addr).map translationView = (b.mappingAt? addr).map translationView := by
  change (a.mapping? _).map translationView = (b.mapping? _).map translationView
  rw [mapping_view, mapping_view, h.pages]
  simp only [AddressSpace.region?, h.regions]

private theorem location_table (a : AddressSpace) (x : Nat) :
    Memory.location a x =
      if (a.region? (x / BackingStore.pageSize)).isSome then
        ((a.pages[x / BackingStore.pageSize]?).bind (·.backing)).map (fun p => (p, x % BackingStore.pageSize))
      else none := by
  cases pg : a.pages[x / BackingStore.pageSize]? with
  | none => simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
      Std.TreeMap.get?_eq_getElem?, pg]
  | some p =>
    cases reg : a.region? (x / BackingStore.pageSize) <;> cases hk : p.backing <;>
      simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, AddressSpace.mapping?,
        Std.TreeMap.get?_eq_getElem?, pg, reg, AddressSpace.Region.mapping, hk]

theorem ChildSpace.locations {rho a b real stand} (h : ChildSpace rho a b real stand) (x : Nat) :
    (Memory.location a x = none ∧ Memory.location b x = none) ∨
    ∃ pa pb, Memory.location a x = some (pa, x % BackingStore.pageSize) ∧
      Memory.location b x = some (pb, x % BackingStore.pageSize) ∧ rho.maps pa pb ∧
      ∀ off : Fin BackingStore.pageSize, real.read pa off = stand.read pb off := by
  let v := x / BackingStore.pageSize
  have sameReg : a.region? v = b.region? v := by simp [AddressSpace.region?, h.regions]
  have same := h.pages v
  have regEq : a.region? (x / BackingStore.pageSize) = b.region? (x / BackingStore.pageSize) := sameReg
  simp only [location_table, regEq]
  cases hr : b.region? v with
  | none => exact .inl ⟨rfl, rfl⟩
  | some reg =>
    cases lp : a.pages[v]? <;> cases rp : b.pages[v]? <;> simp only [lp, rp, Option.map_some, Option.map_none] at same
    · exact .inl ⟨rfl, rfl⟩
    · contradiction
    · contradiction
    · rename_i p q
      have backs := congrArg AddressSpace.Page.backing (Option.some.inj same)
      cases ha : p.backing <;> cases hb : q.backing <;> simp only [pageView, ha, hb, Option.map_some, Option.map_none] at backs
      · exact .inl ⟨by simp [ha], by simp [hb]⟩
      · contradiction
      · contradiction
      · exact .inr ⟨_, _, by simp [ha], by simp [hb], h.backed _ _ _ _ _ lp rp ha hb⟩

theorem ChildSpace.writeByte {rho a b real stand} (h : ChildSpace rho a b real stand) (x : Nat) (value : UInt8) :
    ChildSpace rho a b (Memory.writeByte a real x value) (Memory.writeByte b stand x value) := by
  rcases h.locations x with ⟨ja, sb⟩ | ⟨pa, pb, ja, sb, renamed, _⟩
  · simpa only [Memory.writeByte, ja, sb] using h
  · simpa only [Memory.writeByte, ja, sb] using
      h.write renamed ⟨x % BackingStore.pageSize, Nat.mod_lt _ (by decide)⟩ value

theorem ChildSpace.byte {rho a b real stand} (h : ChildSpace rho a b real stand) (x : Nat) :
    Memory.byte a real x = Memory.byte b stand x := by
  rcases h.locations x with ⟨ja, sb⟩ | ⟨pa, pb, ja, sb, renamed, bytes⟩
  · simp [Memory.byte, ja, sb]
  · simpa only [Memory.byte, ja, sb] using bytes ⟨x % BackingStore.pageSize, Nat.mod_lt _ (by decide)⟩

theorem ChildSpace.aliases {rho a b real stand} (h : ChildSpace rho a b real stand) (x y : Nat) :
    Aliases a x y ↔ Aliases b x y := by
  rcases h.locations x with ⟨ja, sb⟩ | ⟨xa, xb, ja, sb, mx, _⟩
  · simp [Aliases, ja, sb]
  rcases h.locations y with ⟨ka, tb⟩ | ⟨ya, yb, ka, tb, my, _⟩
  · simp [Aliases, ka, tb]
  have ids : xa = ya ↔ xb = yb :=
    ⟨fun eq => rho.uniqueRight (eq ▸ mx) my, fun eq => rho.uniqueLeft (eq ▸ mx) my⟩
  simp [Aliases, ja, sb, ka, tb, Prod.mk.injEq, ids, eq_comm]

theorem ChildSpace.executionMemory {rho} {j s : KernelData}
    (h : ChildSpace rho (Memory.space j) (Memory.space s) j.backing s.backing) : ExecutionMemory j s := by
  refine ⟨⟨h.aliases, h.byte⟩, fun x => ?_⟩
  have equal := h.translation x
  cases ja : (Memory.space j).mappingAt? x <;> cases sb : (Memory.space s).mappingAt? x <;>
    simp only [ja, sb, Option.map_none, Option.map_some] at equal
  · simp [ExecutableAt, ja, sb]
  · contradiction
  · contradiction
  · have bits := congrArg (fun v : AddressSpace.Permissions × Bool => v.1.execute) (Option.some.inj equal)
    simpa only [ExecutableAt, ja, sb, Option.some.injEq, exists_eq_left', translationView] using
      iff_of_eq (congrArg (· = true) bits)

theorem ChildSpace.physicalRead {rho} {j s : KernelData}
    (h : ChildSpace rho (Memory.space j) (Memory.space s) j.backing s.backing) (address : BitVec 64) :
    X86.Machine.PhysicalMemory.read j address = X86.Machine.PhysicalMemory.read s address := by
  simp only [Memory.physicalRead_eq, Memory.readByte_eq, h.byte]

theorem ChildSpace.physicalWrite {rho} {j s : KernelData}
    (h : ChildSpace rho (Memory.space j) (Memory.space s) j.backing s.backing) (address : BitVec 64) (v : UInt8) :
    let a := X86.Machine.PhysicalMemory.write j address v
    let b := X86.Machine.PhysicalMemory.write s address v
    ChildSpace rho (Memory.space a) (Memory.space b) a.backing b.backing := by
  change ChildSpace rho (Memory.space (Machine.Platform.writeByte j _ v)) (Memory.space (Machine.Platform.writeByte s _ v))
    (Machine.Platform.writeByte j _ v).backing (Machine.Platform.writeByte s _ v).backing
  simpa only [Memory.writeByte_space, Memory.writeByte_backing] using h.writeByte address.toNat v

end LinuxUserProofs.EngineProjection
