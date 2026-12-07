import LinuxUser.Attempt
import LinuxUserProofs.Memory
import LinuxUser.Machine.ThreadContext
import Std.Data.TreeMap

open _root_.LinuxUser

open LinuxUserProofs.Memory (byte location writeByte)

namespace LinuxUserProofs.Memory

theorem key_eq (page page' offset offset' : Nat) (inside : offset < BackingStore.pageSize)
    (inside' : offset' < BackingStore.pageSize) :
    page * BackingStore.pageSize + offset = page' * BackingStore.pageSize + offset' ↔
      (page, offset) = (page', offset') :=
  by
  unfold BackingStore.pageSize at inside inside' ⊢
  constructor
  · intro same
    have : page = page' ∧ offset = offset' := by omega
    rw [this.1, this.2]
  · intro same
    cases same
    rfl

theorem pageBytes_get_set (bytes : BackingStore.PageBytes)
    (offset offset' : Fin BackingStore.pageSize) (value : UInt8) :
    (bytes.set offset value).get offset' =
      if offset = offset' then value else bytes.get offset' := by
  simp only [BackingStore.PageBytes.get, BackingStore.PageBytes.set,
    ByteArray.getElem_eq_getElem_data, ByteArray.data_set, Array.getElem_set, Fin.val_inj]

theorem pageBytes_get_zeros (offset : Fin BackingStore.pageSize) :
    BackingStore.PageBytes.zeros.get offset = 0 := by
  simp [BackingStore.PageBytes.get, BackingStore.PageBytes.zeros,
    ByteArray.getElem_eq_getElem_data]

theorem backingAddress_eq_iff (page offset page' offset' : Nat) :
    page * BackingStore.pageSize + offset = page' * BackingStore.pageSize + offset' ↔
      BackingStore.pageOf page offset = BackingStore.pageOf page' offset' ∧
        BackingStore.offsetOf page offset = BackingStore.offsetOf page' offset' := by
  simp only [BackingStore.pageOf, BackingStore.offsetOf, Fin.ext_iff]
  constructor
  · intro same
    rw [same]
    exact ⟨rfl, rfl⟩
  · intro ⟨pages, offsets⟩
    rw [← Nat.div_add_mod (page * BackingStore.pageSize + offset) BackingStore.pageSize,
      ← Nat.div_add_mod (page' * BackingStore.pageSize + offset') BackingStore.pageSize,
      pages, offsets]

theorem read_write (store : BackingStore) (page offset page' offset' : Nat) (value : UInt8)
    (inside : offset < BackingStore.pageSize) (inside' : offset' < BackingStore.pageSize) :
    (store.write page offset value).read page' offset' =
      if (page, offset) = (page', offset') then value else store.read page' offset' :=
  by
  simp only [← key_eq page page' offset offset' inside inside']
  unfold BackingStore.read BackingStore.write
  simp only [Std.TreeMap.getElem?_alter, Std.compare_eq_iff_eq, backingAddress_eq_iff]
  by_cases samePage : BackingStore.pageOf page offset = BackingStore.pageOf page' offset'
  · rw [samePage]
    cases store.pages[BackingStore.pageOf page' offset']? <;>
      simp [pageBytes_get_set, pageBytes_get_zeros]
  · simp [samePage]

theorem location_of_mapping (space : AddressSpace) (address : Nat) (mapping : AddressSpace.Mapping)
    (page : BackingStore.PageId) (mapped : space.mappingAt? address = some mapping)
    (backed : mapping.backing = some page) :
    location space address = some (page, address % BackingStore.pageSize) := by
  simp [location, AddressSpace.resolve, mapped, backed]

theorem location_offset (space : AddressSpace) (address : Nat) (page offset : Nat)
    (located : location space address = some (page, offset)) : offset < BackingStore.pageSize := by
  unfold location AddressSpace.resolve at located
  cases mapped : space.mappingAt? address with
  | none => simp [mapped] at located
  | some mapping =>
    cases backed : mapping.backing with
    | none => simp [mapped, backed] at located
    | some backingPage =>
      simp only [mapped, backed, Option.bind_some, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at located
      rw [← located.2]
      exact Nat.mod_lt _ (by decide)

theorem location_offset_eq (space : AddressSpace) (address : Nat) (place : Nat × Nat)
    (located : location space address = some place) : place.2 = address % BackingStore.pageSize :=
  by
  unfold location AddressSpace.resolve at located
  cases mapped : space.mappingAt? address with
  | none => simp [mapped] at located
  | some mapping =>
    cases backed : mapping.backing with
    | none => simp [mapped, backed] at located
    | some page =>
      simp only [mapped, backed, Option.bind_some, Option.map_some, Option.some.injEq] at located
      exact congrArg Prod.snd located.symm

theorem location_ne_of_offset_ne (space : AddressSpace) (address other : Nat)
    (different : address % BackingStore.pageSize ≠ other % BackingStore.pageSize)
    (place : Nat × Nat) (located : location space address = some place) :
    location space other ≠ some place := by
  intro same
  exact
    different
      ((location_offset_eq space address place located).symm.trans
        (location_offset_eq space other place same))

theorem byte_writeByte_of_separate (space peer : AddressSpace) (backing : BackingStore)
    (address : Nat) (value : UInt8) (other : Nat)
    (distinct : ∀ place, location space address = some place → location peer other ≠ some place) :
    byte peer (writeByte space backing address value) other = byte peer backing other :=
  by
  unfold byte
  cases located : location peer other with
  | none => rfl
  | some place =>
    obtain ⟨page, offset⟩ := place
    simp only
    unfold writeByte
    cases written : location space address with
    | none => rfl
    | some target =>
      obtain ⟨page', offset'⟩ := target
      simp only
      have different : ¬(page', offset') = (page, offset) := fun same =>
        distinct _ written (located.trans (congrArg some same.symm))
      rw [read_write _ _ _ _ _ _ (location_offset _ _ _ _ written)
          (location_offset _ _ _ _ located)]
      simp only [different, ↓reduceIte]

theorem byte_writeByte_of_location_ne (space : AddressSpace) (backing : BackingStore)
    (address : Nat) (value : UInt8) (other : Nat)
    (distinct : ∀ place, location space address = some place → location space other ≠ some place) :
    byte space (writeByte space backing address value) other = byte space backing other :=
  byte_writeByte_of_separate space space backing address value other distinct

theorem space_present (s : KernelData) (address : Nat) (mapping : AddressSpace.Mapping)
    (mapped : (LinuxUserProofs.Memory.space s).mappingAt? address = some mapping) :
    s.currentSpace? = some (LinuxUserProofs.Memory.space s) := by
  cases hCurrentSpace : s.currentSpace? with
  |
    none =>
    have impossible : ({ } : AddressSpace).mappingAt? address = some mapping := by
      simpa [LinuxUserProofs.Memory.space, hCurrentSpace] using mapped
    simp [AddressSpace.mappingAt?, AddressSpace.mapping?] at impossible
  | some space => simp [LinuxUserProofs.Memory.space, hCurrentSpace]

theorem physicalRead_of_lt (kernel : KernelData) (address : BitVec 64)
    (low : address.toNat < 2 ^ 47) :
    X86.Machine.PhysicalMemory.read kernel address =
      some (Machine.Platform.readByte kernel address.toNat) := by
  show (if address.toNat < 2 ^ 47 then _ else _) = _
  simp only [low, ↓reduceIte]

theorem physicalRead_eq (kernel : KernelData) (address : BitVec 64) :
    X86.Machine.PhysicalMemory.read kernel address =
      if address.toNat < 2 ^ 47 then some (Machine.Platform.readByte kernel address.toNat)
      else some ((Machine.Platform.tssByte? address.toNat).getD
        (Machine.Platform.readByte kernel address.toNat)) := by
  show (if address.toNat < 2 ^ 47 then _ else _) = _
  split <;> rfl

theorem readByte_eq (kernel : KernelData) (address : Nat) :
    Machine.Platform.readByte kernel address =
      byte (LinuxUserProofs.Memory.space kernel) kernel.backing address :=
  by
  unfold Machine.Platform.readByte LinuxUserProofs.Memory.space
  cases selected : kernel.currentSpace? with
  | none => rfl
  | some space =>
    simp only [Option.getD_some]
    unfold AddressSpace.readByte byte location
    cases space.resolve address with
    | none => rfl
    | some resolved => obtain ⟨_, page, offset⟩ := resolved; rfl

theorem fetch_of_mapping (kernel : KernelData) (address : Nat) (mapping : AddressSpace.Mapping)
    (mapped : (LinuxUserProofs.Memory.space kernel).mappingAt? address = some mapping)
    (execute : mapping.pagePermissions.execute = true) :
    Attempt.fetch kernel address =
      some (byte (LinuxUserProofs.Memory.space kernel) kernel.backing address) :=
  by
  unfold Attempt.fetch
  rw [space_present kernel address mapping mapped]
  simp [mapped, execute]
  unfold AddressSpace.readByte byte location
  cases (LinuxUserProofs.Memory.space kernel).resolve address with
  | none => rfl
  | some resolved => obtain ⟨_, page, offset⟩ := resolved; rfl

theorem writeByte_eq (kernel : KernelData) (address : Nat) (value : UInt8) :
    Machine.Platform.writeByte kernel address value =
      { kernel with
        backing :=
          writeByte (LinuxUserProofs.Memory.space kernel) kernel.backing address value } :=
  by
  unfold Machine.Platform.writeByte LinuxUserProofs.Memory.space
  cases selected : kernel.currentSpace? with
  | none => rfl
  | some space =>
    simp only [Option.getD_some]
    unfold AddressSpace.writeByte writeByte location
    cases space.resolve address with
    | none => rfl
    | some resolved => obtain ⟨_, page, offset⟩ := resolved; rfl

@[simp]
theorem writeByte_space (kernel : KernelData) (address : Nat) (value : UInt8) :
    LinuxUserProofs.Memory.space (Machine.Platform.writeByte kernel address value) =
      LinuxUserProofs.Memory.space kernel :=
  by
  rw [writeByte_eq]
  rfl

theorem writeByte_backing (kernel : KernelData) (address : Nat) (value : UInt8) :
    (Machine.Platform.writeByte kernel address value).backing =
      writeByte (LinuxUserProofs.Memory.space kernel) kernel.backing address value :=
  by rw [writeByte_eq]

section BackingStoreReads

open _root_.LinuxUser.BackingStore (pageSize PageBytes pageOf offsetOf erasePages)

private theorem getKeyGE?_eq_find? {α β : Type _} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    (t : Std.TreeMap α β cmp) (k : α) :
    t.getKeyGE? k = t.keys.find? fun a => (cmp a k).isGE := by
  letI : Ord α := ⟨cmp⟩
  change Std.DTreeMap.Internal.Impl.getKeyGE? k t.inner.inner =
    (Std.DTreeMap.Internal.Impl.keys t.inner.inner).find? _
  rw [Std.DTreeMap.Internal.Impl.getKeyGE?_eq_getEntryGE?,
    Std.DTreeMap.Internal.Impl.getEntryGE?_eq_find? t.inner.wf.ordered,
    Std.DTreeMap.Internal.Impl.keys_eq_keys, Std.Internal.List.keys_eq_map, List.find?_map]
  rfl

private theorem getElem?_eq_none_of_getKeyGE?_eq_none {α β : Type _} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (t : Std.TreeMap α β cmp) (k : α)
    (found : t.getKeyGE? k = none) (a : α) (above : (cmp a k).isGE) : t[a]? = none := by
  rw [getKeyGE?_eq_find?, List.find?_eq_none] at found
  refine Std.TreeMap.getElem?_eq_none fun member => ?_
  rw [← Std.TreeMap.mem_keys] at member
  exact found a member above

private theorem isGE_of_getKeyGE?_eq_some {α β : Type _} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    (t : Std.TreeMap α β cmp) (k key : α) (found : t.getKeyGE? k = some key) :
    (cmp key k).isGE := by
  rw [getKeyGE?_eq_find?, List.find?_eq_some_iff_append] at found
  exact found.1

private theorem getElem?_eq_none_of_getKeyGE?_eq_some {α β : Type _} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (t : Std.TreeMap α β cmp) (k key : α)
    (found : t.getKeyGE? k = some key) (a : α) (above : (cmp a k).isGE)
    (below : cmp a key = .lt) : t[a]? = none := by
  rw [getKeyGE?_eq_find?, List.find?_eq_some_iff_append] at found
  obtain ⟨_, before, after, keys, earlier⟩ := found
  refine Std.TreeMap.getElem?_eq_none fun member => ?_
  rw [← Std.TreeMap.mem_keys] at member
  have ordered := t.ordered_keys
  rw [keys, List.pairwise_append, List.pairwise_cons] at ordered
  rw [keys, List.mem_append, List.mem_cons] at member
  rcases member with early | same | late
  · simpa [above] using earlier a early
  · subst same
    simp [Std.ReflCmp.compare_self] at below
  · have := ordered.2.1.1 a late
    rw [Std.OrientedCmp.eq_swap (cmp := cmp), below] at this
    simp at this

theorem pageOf_eq_of_lt (page offset : Nat) (inside : offset < pageSize) :
    pageOf page offset = page := by
  rw [pageOf, Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt inside, Nat.add_zero]

theorem val_offsetOf_of_lt (page offset : Nat) (inside : offset < pageSize) :
    (offsetOf page offset).1 = offset := by
  show (page * pageSize + offset) % pageSize = offset
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt inside]

private theorem getElem?_erasePages (pages : Std.TreeMap Nat PageBytes) (low high page : Nat) :
    (erasePages pages low high)[page]? =
      if low ≤ page ∧ page < high then none else pages[page]? := by
  fun_induction erasePages pages low high with
  | case1 pages low key found inside ih =>
    rw [ih, Std.TreeMap.getElem?_erase]
    have gap (above : low ≤ page) (below : page < key) : pages[page]? = none :=
      getElem?_eq_none_of_getKeyGE?_eq_some pages low key found page
        (by simpa [Nat.isGE_compare] using above) (Nat.compare_eq_lt.mpr below)
    repeat' split
    all_goals
      first
      | rfl
      | (rename_i h _; exact absurd (Nat.compare_eq_eq.mp h) (by omega))
      | exact (gap (by omega) (by omega)).symm
      | (rename_i _ h _
         exact gap (by omega) (by have := mt Nat.compare_eq_eq.mpr h; omega))
  | case2 pages low key found outside =>
    have atLeast : low ≤ key := by
      simpa [Nat.isGE_compare] using isGE_of_getKeyGE?_eq_some pages low key found
    split
    · exact getElem?_eq_none_of_getKeyGE?_eq_some pages low key found page
        (by simpa [Nat.isGE_compare] using (by omega : low ≤ page))
        (Nat.compare_eq_lt.mpr (by omega))
    · rfl
  | case3 pages low found =>
    split
    · exact getElem?_eq_none_of_getKeyGE?_eq_none pages low found page
        (by simpa [Nat.isGE_compare] using (by omega : low ≤ page))
    · rfl

theorem read_clearPages (store : BackingStore) (start count page offset : Nat) :
    (store.clearPages start count).read page offset =
      if page * pageSize + offset < start * pageSize ∨
          (start + count) * pageSize ≤ page * pageSize + offset then
        store.read page offset else 0 := by
  have positive : 0 < pageSize := by decide
  have range : (start ≤ pageOf page offset ∧ pageOf page offset < start + count) ↔
      ¬(page * pageSize + offset < start * pageSize ∨
        (start + count) * pageSize ≤ page * pageSize + offset) := by
    rw [pageOf, Nat.le_div_iff_mul_le positive, Nat.div_lt_iff_lt_mul positive]
    omega
  unfold BackingStore.read BackingStore.clearPages
  simp only [getElem?_erasePages]
  by_cases cleared : start ≤ pageOf page offset ∧ pageOf page offset < start + count
  · simp [cleared, range.mp cleared]
  · simp [cleared, Decidable.of_not_not (mt range.mpr cleared)]

theorem read_copyPage (store : BackingStore) (source target page offset : Nat) :
    (store.copyPage source target).read page offset =
      if (page * pageSize + offset) / pageSize = target then
        store.read source ((page * pageSize + offset) % pageSize)
      else store.read page offset := by
  have inside : (page * pageSize + offset) % pageSize < pageSize := Nat.mod_lt _ (by decide)
  have sameOffset : offsetOf source ((page * pageSize + offset) % pageSize) = offsetOf page offset :=
    Fin.ext (val_offsetOf_of_lt source _ inside)
  unfold BackingStore.read BackingStore.copyPage
  rw [pageOf_eq_of_lt source _ inside, sameOffset]
  change _ = if pageOf page offset = target then _ else _
  by_cases here : pageOf page offset = target <;>
    cases store.pages[source]? <;>
      simp [here, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, eq_comm (a := target)]

end BackingStoreReads

end LinuxUserProofs.Memory
