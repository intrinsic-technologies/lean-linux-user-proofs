import LinuxUserProofs.Process.StackGrowthPair
import LinuxUserProofs.Step.Growth
import LinuxUserProofs.Process.ReadonlyFilePair
import LinuxUserProofs.VM.ImagePages
import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.EngineProjection

open LinuxUser

def PageRenaming.extend (rho : PageRenaming) (left right count : Nat) : PageRenaming where
  maps := fun p q => (p < left ∧ q < right ∧ rho.maps p q) ∨
    (PageRenaming.allocation left right count).maps p q
  uniqueRight := by
    intro p q r x y
    rcases x with ⟨hp,hq,m⟩ | ⟨i,_,hi,qi⟩ <;> rcases y with ⟨hp',hr,m'⟩ | ⟨j,_,hj,rj⟩
    · exact rho.uniqueRight m m'
    all_goals omega
  uniqueLeft := by
    intro p q r x y
    rcases x with ⟨hp,hr,m⟩ | ⟨i,_,pi,ri⟩ <;> rcases y with ⟨hq,hr',m'⟩ | ⟨j,_,qj,rj⟩
    · exact rho.uniqueLeft m m'
    all_goals omega

def PtesAllocated (sp : AddressSpace) (store : BackingStore) : Prop :=
  ∀ (v : Nat) (p : AddressSpace.Page) (id : Nat), sp.pages[v]? = some p → p.backing = some id → id < store.nextPage

theorem ptesAllocated_of_valid {sp : AddressSpace} {store : BackingStore} (valid : sp.valid = true)
    (alloc : MappedPagesAllocated sp store) : PtesAllocated sp store := by
  intro v p id page backed
  have covered := (Bool.and_eq_true_iff.mp valid).2
  have member : (v,p) ∈ sp.pages.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr page
  obtain ⟨⟨start,r⟩, inside, _⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp covered _ member)
  have mapped : sp.mapping? v = some (r.mapping (v-start) p) := by
    simp only [AddressSpace.mapping?, Std.TreeMap.get?_eq_getElem?, page, inside, Option.bind_eq_bind, Option.bind_some]
    rfl
  exact of_decide_eq_true (alloc v _ id mapped backed)

private theorem fresh_pte (start count : Nat) (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (grows : Bool) (sp : AddressSpace) (base v : Nat) :
      (sp.mapPages start base count perms kind grows).pages[v]? =
        if start ≤ v ∧ v < start + count then some ({backing := some (base + (v-start))} : AddressSpace.Page)
        else sp.pages[v]? := by
  by_cases zero : count = 0
  · subst count
    simp [AddressSpace.mapPages, AddressSpace.mapRegion]
    omega
  · exact VM.mapRegion_pages sp start _ _ zero v

theorem PtesAllocated.mapFresh {sp store} (allocated : PtesAllocated sp store)
    (start count : Nat) (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool) :
    PtesAllocated (sp.mapPages start store.nextPage count perms kind grows)
      ((store.allocate count).2.clearPages store.nextPage count) := by
  intro v page id found backed
  rw [fresh_pte] at found
  change id < store.nextPage + count
  split at found
  · obtain rfl := Option.some.inj found
    obtain rfl := Option.some.inj backed
    omega
  · have bound := allocated v page id found backed
    omega

theorem ChildSpace.mapFresh {rho a b real stand} (space : ChildSpace rho a b real stand)
    (left : PtesAllocated a real) (right : PtesAllocated b stand)
    (start count : Nat) (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool) :
    ChildSpace (rho.extend real.nextPage stand.nextPage count)
      (a.mapPages start real.nextPage count perms kind grows) (b.mapPages start stand.nextPage count perms kind grows)
      ((real.allocate count).2.clearPages real.nextPage count)
      ((stand.allocate count).2.clearPages stand.nextPage count) := by
  constructor
  · cases count <;> simp [AddressSpace.mapPages, AddressSpace.mapRegion, AddressSpace.unmapPages, space.regions]
  · cases count <;> simpa [AddressSpace.mapPages, AddressSpace.mapRegion, AddressSpace.unmapPages] using space.executable
  · cases count <;> simpa [AddressSpace.mapPages, AddressSpace.mapRegion, AddressSpace.unmapPages] using space.programBreak
  · cases count <;> simpa [AddressSpace.mapPages, AddressSpace.mapRegion, AddressSpace.unmapPages] using space.imageDataBytes
  · intro v
    rw [fresh_pte, fresh_pte]
    split
    · rfl
    · exact space.pages v
  · intro v p q pa pb ja sb ap bq
    rw [fresh_pte] at ja sb
    by_cases inserted : start ≤ v ∧ v < start+count
    · simp only [inserted] at ja sb
      obtain rfl := Option.some.inj ja
      obtain rfl := Option.some.inj sb
      obtain rfl := Option.some.inj ap
      obtain rfl := Option.some.inj bq
      refine ⟨.inr ⟨v-start, by omega, rfl, rfl⟩, fun off => ?_⟩
      rw [VM.read_clearPages_inside _ _ _ _ _ off.isLt ⟨by omega, by omega⟩,
        VM.read_clearPages_inside _ _ _ _ _ off.isLt ⟨by omega, by omega⟩]
    · simp only [inserted, ite_false] at ja sb
      obtain ⟨renamed, bytes⟩ := space.backed _ _ _ _ _ ja sb ap bq
      have l := left v p pa ja ap
      have r := right v q pb sb bq
      refine ⟨.inl ⟨l,r,renamed⟩, fun off => ?_⟩
      rw [VM.read_clearPages_outside _ _ _ _ _ off.isLt (by omega),
        VM.read_clearPages_outside _ _ _ _ _ off.isLt (by omega)]
      exact bytes off

private def mergedRegions (rs : Std.TreeMap Nat AddressSpace.Region) (start count : Nat) :=
  match rs.get? start, rs.get? (start + count) with
  | some added, some previous =>
    let added := {added with wipeOnFork := previous.wipeOnFork}
    if !added.mayMerge previous then rs else
      (rs.erase (start + count)).insert start {added with pageCount := count + previous.pageCount}
  | _, _ => rs

private def finish (start count : Nat) (m : AddressSpace) : AddressSpace :=
  match m.regions.get? start, m.regions.get? (start + count) with
  | some a, some p =>
    let a := {a with wipeOnFork := p.wipeOnFork}
    if !a.mayMerge p then m else {m with regions := (m.regions.erase (start+count)).insert start {a with pageCount := count+p.pageCount}}
  | _, _ => m

private theorem finish_eq (m : AddressSpace) (start count : Nat) :
    finish start count m = {m with regions := mergedRegions m.regions start count} := by
  unfold finish mergedRegions
  cases m.regions.get? start <;> cases m.regions.get? (start + count) <;> first | rfl | skip
  rename_i a p
  cases h : ({a with wipeOnFork := p.wipeOnFork} : AddressSpace.Region).mayMerge p <;> simp [h]

private theorem growSpace {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace} (found : k.space? id = some sp)
    (start count : Nat) (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (nonzero : count ≠ 0) :
    let m := sp.mapPages start k.backing.nextPage count perms kind true
    (StackGrowth.grow k id start count perms kind).space? id = some {m with regions := mergedRegions m.regions start count} ∧
    (StackGrowth.grow k id start count perms kind).backing = (k.backing.allocate count).2.clearPages k.backing.nextPage count := by
  intro m
  have installed : (k.mapFreshPages id start count perms kind true).space? id = some m := by
    simp only [KernelData.mapFreshPages, KernelData.allocateZeroed, KernelData.allocate, BackingStore.allocate,
      LinuxUserProofs.space?_modifySpace_self]
    change (k.space? id).map _ = some m
    rw [found]
    rfl
  simp only [StackGrowth.grow, beq_iff_eq, nonzero, ite_false]
  constructor
  · change ((k.mapFreshPages id start count perms kind true).modifySpace id (finish start count)).space? id = _
    rw [LinuxUserProofs.space?_modifySpace_self, installed]
    exact congrArg some (finish_eq m start count)
  · rfl

private def permissionsOK (p : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) : Prop :=
  ∀ file, kind = .privateFile file → p.write = false

private theorem permissions_advance {p kind} (ok : permissionsOK p kind) (offset : Nat) :
    permissionsOK p (kind.advance offset) := by
  intro file atFile
  cases kind <;> first | contradiction | exact ok _ rfl

private theorem outside_permissions {old part : AddressSpace.Region} {first start count key}
    (ok : permissionsOK old.permissions old.kind) (member : (key,part) ∈ old.outside first start count) :
    permissionsOK part.permissions part.kind := by
  by_cases far : first + old.pageCount ≤ start ∨ start + count ≤ first
  · simp [AddressSpace.Region.outside,far] at member
    rw [member.2]
    exact ok
  · simp [AddressSpace.Region.outside,far] at member
    rcases member with left | right
    · rw [left.2.2]; exact permissions_advance ok _
    · rw [right.2.2]; exact permissions_advance ok _

theorem PrivateFilesReadOnly.unmapPages {sp : AddressSpace} (original : PrivateFilesReadOnly sp)
    (start count : Nat) : PrivateFilesReadOnly (sp.unmapPages start count) := by
  intro key region file found target
  change (sp.unmapPages start count).regions[key]? = some region at found
  by_cases zero : count = 0
  · simpa [AddressSpace.unmapPages,zero] using original key region file (by simpa [AddressSpace.unmapPages,zero] using found) target
  · have nz : (count == 0) = false := by simpa using zero
    simp only [AddressSpace.unmapPages,nz,Bool.false_eq_true,ite_false] at found
    let pieces := sp.regions.toList.flatMap fun x => x.2.outside x.1 start count
    have kept (xs : List (Nat × AddressSpace.Region)) (rs : Std.TreeMap Nat AddressSpace.Region)
        (baseOK : ∀ (k : Nat) (r : AddressSpace.Region), rs[k]? = some r → permissionsOK r.permissions r.kind)
        (each : ∀ x ∈ xs, permissionsOK x.2.permissions x.2.kind) {k : Nat} {r : AddressSpace.Region}
        (held : (xs.foldl (fun m x => m.insert x.1 x.2) rs)[k]? = some r) :
        permissionsOK r.permissions r.kind := by
      induction xs generalizing rs with
      | nil => exact baseOK k r held
      | cons head tail ih =>
        apply ih (rs.insert head.1 head.2) _ (fun x h => each x (List.mem_cons_of_mem _ h)) held
        intro i val inserted
        rw [Std.TreeMap.getElem?_insert] at inserted
        split at inserted
        · cases inserted; exact each head List.mem_cons_self
        · exact baseOK i val inserted
    apply kept pieces {} (by intro k r h; simp at h) _ found file target
    intro x member
    obtain ⟨⟨first,old⟩,belongs,part⟩ := List.mem_flatMap.mp member
    exact outside_permissions (fun fp => original first old fp (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp belongs)) part

theorem PrivateFilesReadOnly.splitAt {sp : AddressSpace} (original : PrivateFilesReadOnly sp)
    (page : Nat) : PrivateFilesReadOnly (sp.splitAt page) := by
  intro key region file found target
  change (sp.splitAt page).regions[key]? = some region at found
  unfold AddressSpace.splitAt at found
  cases located : sp.region? page with
  | none => simp only [located] at found; exact original key region file found target
  | some pair =>
    obtain ⟨first,old⟩ := pair
    simp only [located] at found
    split at found
    · exact original key region file found target
    · have ok : permissionsOK old.permissions old.kind := fun f =>
        original first old f (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
          (LinuxUserProofs.Memory.Regions.region?_eq_some sp page _ located).1)
      rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found; exact permissions_advance ok _ file target
      · rw [Std.TreeMap.getElem?_insert] at found
        split at found
        · cases found; exact permissions_advance ok _ file target
        · exact original key region file found target

theorem PrivateFilesReadOnly.splitRange {sp : AddressSpace} (original : PrivateFilesReadOnly sp)
    (start count : Nat) : PrivateFilesReadOnly (sp.splitRange start count) := by
  unfold AddressSpace.splitRange
  split
  · exact original
  · exact (original.splitAt start).splitAt (start + count)

private theorem mapped_readOnly {sp : AddressSpace} (original : PrivateFilesReadOnly sp)
    (start base count : Nat) {perms kind} (allowed : permissionsOK perms kind) :
    PrivateFilesReadOnly (sp.mapPages start base count perms kind true) := by
  intro key region file found target
  change (sp.mapPages start base count perms kind true).regions[key]? = some region at found
  unfold AddressSpace.mapPages at found
  by_cases zero : count = 0
  · rw [VM.mapRegion_zero _ _ _ _ zero] at found
    exact original key region file found target
  · have nz : (count == 0) = false := by simpa using zero
    simp only [AddressSpace.mapRegion,nz,Bool.false_eq_true,ite_false,
      Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact allowed file target
    · exact original.unmapPages start count key region file found target

private theorem merge_readOnly {m : AddressSpace} (original : PrivateFilesReadOnly m) (start count : Nat) :
    PrivateFilesReadOnly {m with regions := mergedRegions m.regions start count} := by
  cases ha : m.regions.get? start with
  | none => simpa only [mergedRegions,ha] using original
  | some a =>
    cases hp : m.regions.get? (start+count) with
    | none => simpa only [mergedRegions,ha,hp] using original
    | some p =>
      cases merge : ({a with wipeOnFork := p.wipeOnFork} : AddressSpace.Region).mayMerge p with
      | false => simpa only [mergedRegions,ha,hp,merge,Bool.not_false,ite_true] using original
      | true =>
        intro key region file found target
        simp only [mergedRegions,ha,hp,merge,Bool.not_true,Bool.false_eq_true,ite_false,
          Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at found
        split at found
        · cases found; exact original start a file ha target
        · rw [Std.TreeMap.getElem?_erase] at found
          split at found
          · contradiction
          · exact original key region file found target

private theorem outcome_permissions {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {limits address start count perms kind} (atSpace : k.space? id = some sp)
    (original : PrivateFilesReadOnly sp)
    (outcome : StackGrowth.outcome k id limits address = .grows start count perms kind) :
    permissionsOK perms kind := by
  simp only [StackGrowth.outcome,atSpace] at outcome
  split at outcome <;> try contradiction
  split at outcome <;> try contradiction
  rename_i index next located
  split at outcome <;> try contradiction
  split at outcome <;> try contradiction
  obtain ⟨_,_,rfl,rfl⟩ := StackGrowth.Outcome.grows.inj outcome
  have mapping := mapping_of_next located
  unfold AddressSpace.mapping? at mapping
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at mapping
  obtain ⟨page,_,⟨first,r⟩,inside,rfl⟩ := mapping
  have member := (LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ inside).1
  exact permissions_advance (fun file => original first r file (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)) _

theorem stackGrowth_resources {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {limits address start count perms kind} (atSpace : k.space? id = some sp)
    (outcome : StackGrowth.outcome k id limits address = .grows start count perms kind)
    (allocated : PtesAllocated sp k.backing) :
    ∃ grown, (StackGrowth.grow k id start count perms kind).space? id = some grown ∧
      PtesAllocated grown (StackGrowth.grow k id start count perms kind).backing ∧
      (PrivateFilesReadOnly sp → PrivateFilesReadOnly grown) := by
  by_cases zero : count = 0
  · subst count
    exact ⟨sp,by simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using atSpace,
      by simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using allocated,fun h => h⟩
  · obtain ⟨found,bytes⟩ := growSpace atSpace start count perms kind zero
    refine ⟨_,found,?_,fun original => ?_⟩
    · rw [bytes]
      exact allocated.mapFresh start count perms kind true
    · exact merge_readOnly (mapped_readOnly original start _ count (outcome_permissions atSpace original outcome)) start count

theorem ChildSpace.stackGrow {rho a b} {j s : KernelData} {ji si : AddressSpaceId}
    (paired : ChildSpace rho a b j.backing s.backing) (left : j.space? ji = some a) (right : s.space? si = some b)
    (ja : PtesAllocated a j.backing) (sa : PtesAllocated b s.backing) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    let u := StackGrowth.grow j ji start count perms kind
    let v := StackGrowth.grow s si start count perms kind
    ∃ rho' x y, u.space? ji = some x ∧ v.space? si = some y ∧ ChildSpace rho' x y u.backing v.backing := by
  intro u v
  by_cases zero : count = 0
  · subst count
    exact ⟨rho,a,b,left,right,paired⟩
  obtain ⟨x, jbytes⟩ := growSpace left start count perms kind zero
  obtain ⟨y, sbytes⟩ := growSpace right start count perms kind zero
  have grown := paired.mapFresh ja sa start count perms kind true
  refine ⟨rho.extend j.backing.nextPage s.backing.nextPage count,_,_,x,y,?_⟩
  change ChildSpace _ _ _ (StackGrowth.grow j ji start count perms kind).backing
    (StackGrowth.grow s si start count perms kind).backing
  rw [jbytes, sbytes]
  exact ⟨congrArg (fun rs => mergedRegions rs start count) grown.regions,
    grown.executable, grown.programBreak, grown.imageDataBytes, grown.pages, grown.backed⟩

private theorem grow_tables (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    let u := StackGrowth.grow k id start count perms kind
    u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.hostFacts = k.hostFacts := by
  unfold StackGrowth.grow
  split <;> exact ⟨rfl,rfl,rfl⟩

private theorem grow_task (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (tid : Tid) :
    (StackGrowth.grow k id start count perms kind).task? tid = k.task? tid :=
  congrArg (fun table => table.get? tid) (grow_tables k id start count perms kind).1

theorem retry_resources {k u : KernelData} {tid trap fails t sp}
    (grown : Attempt.growStack? k tid trap fails = some u) (task : k.task? tid = some t)
    (mapped : k.space? t.space = some sp) (alloc : PtesAllocated sp k.backing) :
    u.mmapMinAddrAtLeast = k.mmapMinAddrAtLeast ∧ u.stackGuardGap = k.stackGuardGap ∧
    u.task? tid = some {t with phase := .user} ∧
    u.limits? {t with phase := .user} = k.limits? t ∧
    ∃ after, u.space? t.space = some after ∧ PtesAllocated after u.backing ∧
      (PrivateFilesReadOnly sp → PrivateFilesReadOnly after) := by
  obtain ⟨_,_,old,start,count,perms,kind,found,outcome,rfl⟩ := growStack?_eq_some grown
  obtain rfl := Option.some.inj (found.symm.trans task)
  obtain ⟨_,procs,host⟩ := grow_tables k old.space start count perms kind
  refine ⟨?_,?_,?_,?_,stackGrowth_resources mapped outcome alloc⟩
  · exact congrArg (fun hf => ({k with hostFacts := hf} : KernelData).mmapMinAddrAtLeast) host
  · exact congrArg (fun hf => ({k with hostFacts := hf} : KernelData).stackGuardGap) host
  · simp only [task?_modifyTask,ite_true,grow_task,found,Option.map_some]
  · exact congrArg (fun ps => (ps.get? old.process).map Process.limits) procs

theorem ChildSpace.growStack {rho a b} {j s : KernelData} {tid : Tid} {jt st : Task}
    (paired : ChildSpace rho a b j.backing s.backing)
    (jl : j.task? tid = some jt) (sl : s.task? tid = some st)
    (left : j.space? jt.space = some a) (right : s.space? st.space = some b)
    (ja : PtesAllocated a j.backing) (sa : PtesAllocated b s.backing)
    (minimum : j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast) (guardGap : j.stackGuardGap = s.stackGuardGap)
    (limits : (j.limits? jt).getD {} = (s.limits? st).getD {}) (trap : Trap) (fails : Bool) :
    Option.Rel (fun (u v : KernelData) =>
      u.task? tid = some {jt with phase := .user} ∧ v.task? tid = some {st with phase := .user} ∧
      ∃ rho' x y, u.space? jt.space = some x ∧ v.space? st.space = some y ∧ ChildSpace rho' x y u.backing v.backing)
      (Attempt.growStack? j tid trap fails) (Attempt.growStack? s tid trap fails) := by
  have outcomes := paired.stackOutcome left right minimum guardGap ((s.limits? st).getD {}) trap.cr2.toNat
  simp only [Attempt.growStack?, guard, jl, sl, Option.bind_eq_bind, Option.bind_some, limits, outcomes]
  split
  · cases StackGrowth.outcome s st.space ((s.limits? st).getD {}) trap.cr2.toNat with
    | notStack | refuses => exact .none
    | grows start count perms kind =>
      obtain ⟨rho',x,y,hx,hy,space⟩ := paired.stackGrow left right ja sa start count perms kind
      apply Option.Rel.some
      refine ⟨?_, ?_, rho', x, y, hx, hy, space⟩
      · simp only [task?_modifyTask, ite_true, grow_task, jl, Option.map_some]
      · simp only [task?_modifyTask, ite_true, grow_task, sl, Option.map_some]
  · exact .none

end LinuxUserProofs.EngineProjection
