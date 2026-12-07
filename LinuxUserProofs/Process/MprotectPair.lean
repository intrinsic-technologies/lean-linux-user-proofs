import LinuxUserProofs.Process.MunmapPair
import LinuxUser.Syscalls.Memory.Mprotect

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls.Memory

private def kinds (sp : AddressSpace) := sp.mappings.toList.map
  fun p => (p.1,p.2.kind)

private theorem lookup_kind (sp : AddressSpace) (page : Nat) :
    (sp.mapping? page).map AddressSpace.Mapping.kind =
    (sp.pages[page]?.map pageView).bind fun _ => (sp.region? page).map fun r => r.2.kind.advance (page-r.1) := by
  unfold AddressSpace.mapping?
  simp only [Std.TreeMap.get?_eq_getElem?]
  cases sp.pages[page]? <;> cases sp.region? page <;> rfl

theorem ChildSpace.mappingKind {rho a b j s} (rel : ChildSpace rho a b j s) (page : Nat) :
    (a.mapping? page).map AddressSpace.Mapping.kind = (b.mapping? page).map AddressSpace.Mapping.kind := by
  rw [lookup_kind,lookup_kind,rel.pages]
  simp only [AddressSpace.region?,rel.regions]

private theorem same_kinds {rho a b j s} (rel : ChildSpace rho a b j s) : kinds a = kinds b := by
  let f := fun (_ : Nat) (m : AddressSpace.Mapping) => m.kind
  have lookup (sp : AddressSpace) (page : Nat) : sp.mappings[page]? = sp.mapping? page :=
    LinuxUserProofs.Memory.Regions.get?_mappings sp page
  have eqv : (a.mappings.map f).Equiv (b.mappings.map f) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro page
    simp only [Std.TreeMap.getElem?_map,lookup]
    exact rel.mappingKind page
  simpa only [kinds,Std.TreeMap.toList_map,f] using Std.TreeMap.equiv_iff_toList_eq.mp eqv

private def mayProtect (p : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :=
  match kind with
  | .sharedFile _ false => !p.write
  | _ => true

private theorem scan_kinds (sp : AddressSpace) (start count : Nat) (allow : AddressSpace.BackingKind → Bool) :
    mappedPrefix sp start count (fun m => allow m.kind) =
      (kinds sp).foldl (fun n p => if p.1 == start + n && n < count && allow p.2 then n+1 else n) 0 := by
  simp only [mappedPrefix,Std.TreeMap.foldl_eq_foldl_toList,kinds,List.foldl_map]

theorem ChildSpace.mprotect_available {rho a b j s} (rel : ChildSpace rho a b j s) (args : Mprotect.Arguments) :
    Mprotect.availablePages a args = Mprotect.availablePages b args := by
  change mappedPrefix a _ _ (fun m => mayProtect args.permissions m.kind) =
    mappedPrefix b _ _ (fun m => mayProtect args.permissions m.kind)
  rw [scan_kinds,scan_kinds,same_kinds rel]

theorem ChildSpace.mappedPrefix_eq {rho a b j s} (rel : ChildSpace rho a b j s) (start count : Nat) :
    mappedPrefix a start count = mappedPrefix b start count := by
  change mappedPrefix a start count (fun m => (fun _ => true) m.kind) =
    mappedPrefix b start count (fun m => (fun _ => true) m.kind)
  rw [scan_kinds a start count (fun _ => true),scan_kinds b start count (fun _ => true),same_kinds rel]

private theorem support_kinds (sp : AddressSpace) (args : Mprotect.Arguments) :
    Mprotect.supported sp args =
      ((Mprotect.validate args).isSome || args.length == 0 ||
        (!args.grows Mprotect.PROT_GROWSDOWN && !args.grows Mprotect.PROT_GROWSUP &&
        (kinds sp).all fun (page,kind) => page < args.address.toNat / BackingStore.pageSize ||
          args.address.toNat / BackingStore.pageSize + Range.pageCount args.length ≤ page ||
          kind.anonymous || kind.filePage?.isSome || kind == .elfImage)) := by
  simp only [Mprotect.supported,kinds,List.all_map,Function.comp_def]

theorem ChildSpace.mprotect_supported {rho a b j s} (rel : ChildSpace rho a b j s) (args : Mprotect.Arguments) :
    Mprotect.supported a args = Mprotect.supported b args := by
  rw [support_kinds,support_kinds,same_kinds rel]

private def unchanged (sp : AddressSpace) (start count : Nat) (change : AddressSpace.Region → AddressSpace.Region) :=
  count == 0 || !sp.regions.toList.any fun (first,r) =>
    first < start + count && start < first + r.pageCount && change r != r

private def splitChanged (sp : AddressSpace) (page : Nat) (change : AddressSpace.Region → AddressSpace.Region) :=
  if (sp.region? page).any fun (_,r) => change r != r then sp.splitAt page else sp

private def clipped (sp : AddressSpace) (start count : Nat) (change : AddressSpace.Region → AddressSpace.Region) :=
  (splitChanged sp start change |> fun cut => splitChanged cut (start + count) change)

private theorem splitChanged_pair {rho a b j s} (rel : ChildSpace rho a b j s) (v : Nat) (change) :
    ChildSpace rho (splitChanged a v change) (splitChanged b v change) j s := by
  have reg : a.region? v = b.region? v := by simp only [AddressSpace.region?,rel.regions]
  unfold splitChanged
  rw [reg]
  split
  · exact rel.splitAt v
  · exact rel

private theorem modify_eq (sp : AddressSpace) (start count : Nat) (change) :
    sp.modifyRegions start count change = if unchanged sp start count change then sp else
      let cut := clipped sp start count change
      {cut with regions := cut.regions.map fun first r =>
        if start ≤ first && first < start + count then change r else r} := rfl

theorem ChildSpace.modifyRegions {rho a b j s} (rel : ChildSpace rho a b j s) (start count : Nat) (change) :
    ChildSpace rho (a.modifyRegions start count change) (b.modifyRegions start count change) j s := by
  have cut : ChildSpace rho (clipped a start count change) (clipped b start count change) j s :=
    splitChanged_pair (splitChanged_pair rel start change) (start + count) change
  have same : unchanged a start count change = unchanged b start count change := by simp only [unchanged,rel.regions]
  rw [modify_eq,modify_eq,same]
  by_cases skip : unchanged b start count change = true <;> simp only [skip,Bool.false_eq_true,↓reduceIte]
  · exact rel
  · exact ⟨congrArg (fun rs : Std.TreeMap Nat AddressSpace.Region => rs.map fun first r =>
        if start ≤ first && first < start + count then change r else r) cut.regions,
      cut.executable,cut.programBreak,cut.imageDataBytes,cut.pages,cut.backed⟩

private theorem splitChanged_pages (sp : AddressSpace) (v : Nat) (change) :
    (splitChanged sp v change).pages = sp.pages := by
  unfold splitChanged
  split
  · unfold AddressSpace.splitAt
    split <;> first | rfl | split <;> rfl
  · rfl

theorem PtesAllocated.modifyRegions {sp store} (prior : PtesAllocated sp store) (start count : Nat) (change) :
    PtesAllocated (sp.modifyRegions start count change) store := by
  rw [modify_eq]
  split
  · exact prior
  · simpa only [PtesAllocated,clipped,splitChanged_pages] using prior

abbrev ProtectionChoice (sp : AddressSpace) (args : Mprotect.Arguments) :=
  RangeChoice (Mprotect.availablePages sp args) (Mprotect.mayFailWith args)

def ChildSpace.mprotectChoice {rho a b j s} (rel : ChildSpace rho a b j s) {args} :
    ProtectionChoice a args → ProtectionChoice b args
  | .complete => .complete
  | .failed errno n ok => .failed errno ⟨n.val, (rel.mprotect_available args) ▸ n.property⟩ ok

theorem ChildSpace.mprotect_answers {rho a b j s} (rel : ChildSpace rho a b j s) {args} (c : ProtectionChoice a args) :
    (rel.mprotectChoice c).toAnswers = c.toAnswers := by cases c <;> rfl

def protectedSpace (sp : AddressSpace) (args : Mprotect.Arguments) (c : ProtectionChoice sp args) : AddressSpace :=
  if (Mprotect.validate args).isSome || args.length == 0 then sp else
    let first := args.address.toNat / BackingStore.pageSize
    match c with
    | .complete => sp.protectPages first (Mprotect.availablePages sp args) args.permissions
    | .failed error processed _ =>
      let changed := sp.protectPages first processed.val args.permissions
      if error == Syscalls.Errno.ENOMEM || error == Syscalls.Errno.EINVAL then
        changed.splitRange first (Range.pageCount args.length) else changed

theorem ChildSpace.protectedSpace {rho a b j s} (rel : ChildSpace rho a b j s) {args} (c : ProtectionChoice a args) :
    ChildSpace rho (EngineProjection.protectedSpace a args c) (EngineProjection.protectedSpace b args (rel.mprotectChoice c)) j s := by
  unfold EngineProjection.protectedSpace
  split
  · exact rel
  · cases c with
    | complete =>
      simp only [ChildSpace.mprotectChoice,rel.mprotect_available]
      exact rel.modifyRegions _ _ _
    | failed errno n ok =>
      simp only [ChildSpace.mprotectChoice]
      split
      · exact (rel.modifyRegions _ _ _).splitRange _ _
      · exact rel.modifyRegions _ _ _

theorem PtesAllocated.protectedSpace {sp store} (prior : PtesAllocated sp store) {args} (c : ProtectionChoice sp args) :
    PtesAllocated (EngineProjection.protectedSpace sp args c) store := by
  unfold EngineProjection.protectedSpace
  split
  · exact prior
  · cases c with
    | complete => exact prior.modifyRegions _ _ _
    | failed errno n ok =>
      by_cases keep : (errno == Syscalls.Errno.ENOMEM || errno == Syscalls.Errno.EINVAL) = true <;>
        simp only [keep,Bool.false_eq_true,↓reduceIte]
      · exact (prior.modifyRegions _ _ _).splitRange _ _
      · exact prior.modifyRegions _ _ _

end LinuxUserProofs.EngineProjection
