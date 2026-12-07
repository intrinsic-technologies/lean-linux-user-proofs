import LinuxUserProofs.Process.KernelAccessPair
import LinuxUser.Memory.StackGrowth

namespace LinuxUserProofs.EngineProjection

open LinuxUser

private abbrev Table := Std.TreeMap Nat AddressSpace.Mapping

private abbrev entryView (x : Nat × AddressSpace.Mapping) := (x.1, mappingView x.2)

private theorem view_list {rho a b real stand} (h : ChildSpace rho a b real stand) :
    a.mappings.toList.map entryView = b.mappings.toList.map entryView := by
  have same : (a.mappings.map (fun _ m => mappingView m)).Equiv (b.mappings.map (fun _ m => mappingView m)) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro v
    simp only [Std.TreeMap.getElem?_map, LinuxUserProofs.Memory.getElem?_mappings, h.mappings]
  simpa only [Std.TreeMap.toList_map, entryView] using same.toList_eq

private theorem gt_list (t : Table) (q : Nat) :
    t.getEntryGT? q = t.toList.find? (fun x => (compare x.1 q).isGT) := by
  change Std.DTreeMap.Internal.Impl.Const.getEntryGT? q t.inner.inner = _
  rw [Std.DTreeMap.Internal.Impl.Const.getEntryGT?_eq_map,
    Std.DTreeMap.Internal.Impl.getEntryGT?_eq_find? t.inner.wf.ordered]
  change _ = (Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner).find? _
  rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.find?_map]
  rfl

theorem mapping_of_next {sp : AddressSpace} {v next : Nat} {m : AddressSpace.Mapping}
    (lookup : sp.mappings.getEntryGT? v = some (next,m)) : sp.mapping? next = some m := by
  rw [gt_list] at lookup
  have member := List.mem_of_find?_eq_some lookup
  simpa only [LinuxUserProofs.Memory.getElem?_mappings] using
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)

private theorem lt_list (t : Table) (q : Nat) :
    t.getEntryLT? q = t.toList.reverse.find? (fun x => (compare x.1 q).isLT) := by
  change Std.DTreeMap.Internal.Impl.Const.getEntryLT? q t.inner.inner = _
  rw [Std.DTreeMap.Internal.Impl.Const.getEntryLT?_eq_map,
    Std.DTreeMap.Internal.Impl.getEntryLT?_eq_findRev? t.inner.wf.ordered]
  change _ = (Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner).reverse.find? _
  rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.findRev?_eq_find?_reverse,
    ← List.map_reverse, List.find?_map]
  rfl

private theorem neighbors {rho a b real stand} (h : ChildSpace rho a b real stand) (v : Nat) :
    a.mappings.contains v = b.mappings.contains v ∧
    (a.mappings.getEntryGT? v).map entryView = (b.mappings.getEntryGT? v).map entryView ∧
    (a.mappings.getEntryLT? v).map entryView = (b.mappings.getEntryLT? v).map entryView := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Std.TreeMap.contains_eq_isSome_getElem?, LinuxUserProofs.Memory.getElem?_mappings,
      Option.isSome_map] using congrArg Option.isSome (h.mappings v)
  · simpa only [gt_list, List.find?_map, Function.comp_def, entryView] using
      congrArg (List.find? fun x : Nat × AddressSpace.Mapping => (compare x.1 v).isGT) (view_list h)
  · simpa only [lt_list, ← List.map_reverse, List.find?_map, Function.comp_def, entryView] using
      congrArg (fun xs => xs.reverse.find? (fun x : Nat × AddressSpace.Mapping => (compare x.1 v).isLT)) (view_list h)

theorem ChildSpace.stackOutcome {rho a b} {j s : KernelData} {ji si : AddressSpaceId}
    (space : ChildSpace rho a b j.backing s.backing) (left : j.space? ji = some a) (right : s.space? si = some b)
    (minimum : j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast) (guardGap : j.stackGuardGap = s.stackGuardGap)
    (limits : ResourceLimits) (addr : Nat) :
    StackGrowth.outcome j ji limits addr = StackGrowth.outcome s si limits addr := by
  obtain ⟨contains, above, below⟩ := neighbors space (addr / BackingStore.pageSize)
  simp only [StackGrowth.outcome, left, right, contains, minimum, guardGap, space.userPageCount]
  split
  · rfl
  have ends (p : Nat) : StackGrowth.stackEnd a p = StackGrowth.stackEnd b p := by
    simp only [StackGrowth.stackEnd, AddressSpace.region?, space.regions]
  cases jn : a.mappings.getEntryGT? (addr / BackingStore.pageSize) <;>
    cases sn : b.mappings.getEntryGT? (addr / BackingStore.pageSize) <;>
    simp only [jn, sn, Option.map_none, Option.map_some] at above
  · rfl
  · contradiction
  · contradiction
  · rename_i x y
    have top := Option.some.inj above
    have key := congrArg Prod.fst top
    change x.1 = y.1 at key
    have down : x.2.growsDown = y.2.growsDown := congrArg (fun z => z.2.growsDown) top
    have perms : x.2.permissions = y.2.permissions := congrArg (fun z => z.2.permissions) top
    have kind : x.2.kind = y.2.kind := congrArg (fun z => z.2.kind) top
    cases jp : a.mappings.getEntryLT? (addr / BackingStore.pageSize) <;>
      cases sp : b.mappings.getEntryLT? (addr / BackingStore.pageSize) <;>
      simp only [jp, sp, Option.map_none, Option.map_some] at below
    · simp only [key, down, perms, kind, ends, Option.any_none]
    · contradiction
    · contradiction
    · rename_i u w
      have bot := Option.some.inj below
      have prev := congrArg Prod.fst bot
      change u.1 = w.1 at prev
      have grows : u.2.growsDown = w.2.growsDown := congrArg (fun z => z.2.growsDown) bot
      have prot : u.2.permissions = w.2.permissions := congrArg (fun z => z.2.permissions) bot
      simp only [key, down, perms, kind, ends, Option.any_some, prev, grows, prot]

theorem ChildSpace.stackAccessOutcome {rho a b} {j s : KernelData} {ji si : AddressSpaceId}
    (space : ChildSpace rho a b j.backing s.backing) (left : j.space? ji = some a) (right : s.space? si = some b)
    (ja : MappedPagesAllocated a j.backing) (sa : MappedPagesAllocated b s.backing)
    (minimum : j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast) (guardGap : j.stackGuardGap = s.stackGuardGap)
    (limits : ResourceLimits) (access : AddressSpace.Access) (addr len : Nat) :
    StackGrowth.accessOutcome j ji limits access addr len = StackGrowth.accessOutcome s si limits access addr len := by
  simp only [StackGrowth.accessOutcome, left, right, space.accessiblePrefix ja sa,
    space.stackOutcome left right minimum guardGap]

end LinuxUserProofs.EngineProjection
