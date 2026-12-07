import LinuxUserProofs.Process.CheckpointPages
import LinuxUserProofs.Process.MprotectPair
import LinuxUser.Memory.FileMapping

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUserProofs.VM

private abbrev Kind := AddressSpace.BackingKind
private abbrev Page := AddressSpace.Page

private def source (file : FileId) (kind : Kind) : Option Nat :=
  kind.filePage?.bind fun page => if page.file == file then some page.index else none

private def listed (k : KernelData) (file : FileId) := k.spaces.foldl (init := []) fun indices _ space =>
  space.mappings.foldl (init := indices) fun indices _ m =>
    match m.kind.filePage? with
    | some p => if p.file == file then p.index :: indices else indices
    | none => indices

private theorem empty_fold {α β : Type} (rows : List α) (acc : List β) (add : List β → α → List β)
    (quiet : α → Bool) (one : ∀ old row, (add old row).isEmpty = (old.isEmpty && quiet row)) :
    (rows.foldl add acc).isEmpty = (acc.isEmpty && rows.all quiet) := by
  induction rows generalizing acc with
  | nil => simp
  | cons head tail ih => simp only [List.foldl_cons,ih,one,List.all_cons,Bool.and_assoc]

private theorem listed_empty (k : KernelData) (file : FileId) :
    (listed k file).isEmpty = k.spaces.toList.all (fun row =>
      row.2.mappings.toList.all (fun pair => (source file pair.2.kind).isNone)) := by
  unfold listed
  rw [Std.TreeMap.foldl_eq_foldl_toList,empty_fold]
  · rfl
  · intro acc row
    rw [Std.TreeMap.foldl_eq_foldl_toList,empty_fold]
    intro old entry
    cases fp : entry.2.kind.filePage? with
    | none => simp [source,fp]
    | some page =>
      by_cases same : page.file = file <;> simp [source,fp,same]

private theorem fill_dense {k : KernelData} {file size table} (contents : k.fileSystem.contents.get? file = some (.known size table))
    (dense : ∀ i < BackingStore.pageCount size, (table.get? i).isSome = true) (xs : List Nat) :
    k.fillHoles file xs = k := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    unfold KernelData.fillHoles at ih ⊢
    rw [List.foldl_cons,contents]
    by_cases below : i < BackingStore.pageCount size
    · simpa only [dense i below,Bool.or_true,↓reduceIte] using ih
    · simpa only [Nat.le_of_not_gt below,decide_true,Bool.true_or,↓reduceIte] using ih

private def updated (file : FileId) (size : Nat) (table : Std.TreeMap Nat BackingStore.PageId) (kind : Option Kind) (data : Page) : Page :=
  match kind with
  | some (.privateFile p) =>
    if p.file != file then data
    else if BackingStore.pageCount size ≤ p.index then { backing := none, fileState := .file }
    else if data.fileState == .copy then data else { backing := table.get? p.index, fileState := .file }
  | some (.sharedFile p _) =>
    if p.file != file then data
    else if BackingStore.pageCount size ≤ p.index then {data with backing := none} else {data with backing := table.get? p.index}
  | _ => data

private def rewritten (sp : AddressSpace) (file : FileId) (size : Nat) (table : Std.TreeMap Nat BackingStore.PageId) : AddressSpace :=
  {sp with pages := sp.pages.map fun i data => updated file size table ((sp.mapping? i).map (·.kind)) data}

private theorem sync_dense {k : KernelData} {file size table} (contents : k.fileSystem.contents.get? file = some (.known size table))
    (dense : ∀ i < BackingStore.pageCount size, (table.get? i).isSome = true) :
    k.syncFile file = if (listed k file).isEmpty then k else
      {k with spaces := k.spaces.map fun _ sp => rewritten sp file size table} := by
  unfold KernelData.syncFile
  simp only [fill_dense contents dense,contents]
  rfl

theorem syncFile_dense_tables {k : KernelData} {file size table}
    (contents : k.fileSystem.contents.get? file = some (.known size table))
    (dense : ∀ i < BackingStore.pageCount size, (table.get? i).isSome = true) :
    k.syncFile file = {k with spaces := (k.syncFile file).spaces} := by
  rw [sync_dense contents dense]; split <;> rfl

private theorem sync_backing {k : KernelData} {file size table}
    (contents : k.fileSystem.contents.get? file = some (.known size table))
    (dense : ∀ i < BackingStore.pageCount size, (table.get? i).isSome = true) :
    (k.syncFile file).backing = k.backing := by
  rw [sync_dense contents dense]; split <;> rfl

private theorem quiet_kind {file size table k} {sp : AddressSpace} {sid}
    (empty : (listed k file).isEmpty = true) (row : k.space? sid = some sp) (i : Nat) (data : Page) :
    updated file size table ((sp.mapping? i).map (·.kind)) data = data := by
  rw [listed_empty] at empty
  have holds := List.all_eq_true.mp empty (sid,sp) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row)
  cases site : sp.mapping? i with
  | none => rfl
  | some m =>
    have member : sp.mappings[i]? = some m := (LinuxUserProofs.Memory.Regions.get?_mappings sp i).trans site
    have absent := List.all_eq_true.mp holds (i,m) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr member)
    cases kind : m.kind <;> simp [source,kind,AddressSpace.BackingKind.filePage?] at absent <;>
      simp_all [updated]

private theorem sync_image {k : KernelData} {file size table sid sp} (row : k.space? sid = some sp)
    (contents : k.fileSystem.contents.get? file = some (.known size table))
    (dense : ∀ i < BackingStore.pageCount size, (table.get? i).isSome = true) :
    ∃ out, (k.syncFile file).space? sid = some out ∧
      out.regions = sp.regions ∧ out.executable = sp.executable ∧ out.programBreak = sp.programBreak ∧
      out.imageDataBytes = sp.imageDataBytes ∧ ∀ i, out.pages[i]? = sp.pages[i]?.map
        (updated file size table ((sp.mapping? i).map (·.kind))) := by
  rw [sync_dense contents dense]
  cases empty : (listed k file).isEmpty
  · refine ⟨rewritten sp file size table,?_,rfl,rfl,rfl,rfl,?_⟩
    · change (k.spaces.map _)[sid]? = some _
      rw [Std.TreeMap.getElem?_map,show k.spaces[sid]? = some sp from row]; rfl
    · intro i; exact Std.TreeMap.getElem?_map
  · refine ⟨sp,row,rfl,rfl,rfl,rfl,?_⟩
    intro i
    cases sp.pages[i]? with
    | none => rfl
    | some data => exact congrArg some (quiet_kind empty row i data).symm

private theorem updated_bound {store : BackingStore} {table : Std.TreeMap Nat BackingStore.PageId}
    (boundFile : ∀ {i p : Nat}, table[i]? = some p → p < store.nextPage) (file size kind)
    {page : Page} (bound : ∀ id, page.backing = some id → id < store.nextPage) (id : Nat)
    (found : (updated file size table kind page).backing = some id) : id < store.nextPage := by
  unfold updated at found
  split at found <;> repeat' split at found
  all_goals first | exact bound id found | exact boundFile found | contradiction

theorem PtesAllocated.syncFile {k : KernelData} {file size table sid sp out}
    (row : k.space? sid = some sp) (after : (k.syncFile file).space? sid = some out)
    (contents : k.fileSystem.contents.get? file = some (.known size table))
    (dense : ∀ i < BackingStore.pageCount size, (table.get? i).isSome = true)
    (boundFile : ∀ {i p : Nat}, table[i]? = some p → p < k.backing.nextPage) (allocated : PtesAllocated sp k.backing) :
    PtesAllocated out (k.syncFile file).backing := by
  obtain ⟨sp',image,_,_,_,_,pages⟩ := sync_image row contents dense
  obtain rfl := Option.some.inj (after.symm.trans image)
  rw [sync_backing contents dense]
  intro i data id atPage found
  rw [pages,Option.map_eq_some_iff] at atPage
  obtain ⟨old,atOld,rfl⟩ := atPage
  exact updated_bound boundFile _ _ _ (allocated i old · atOld) _ found

private structure RelatedPage (rho : PageRenaming) (j s : BackingStore) (p q : Page) : Prop where
  view : pageView p = pageView q
  backed : ∀ pi qi, p.backing = some pi → q.backing = some qi →
    rho.maps pi qi ∧ ∀ off : Fin BackingStore.pageSize, j.read pi off = s.read qi off

private theorem paired_update {rho size left right j s p q} (pages : FilePagesMatch rho size left right j s)
    (old : RelatedPage rho j s p q) (file : FileId) (kind : Option Kind) :
    RelatedPage rho j s (updated file size left kind p) (updated file size right kind q) := by
  have same : p.fileState = q.fileState := (congrArg AddressSpace.Page.fileState old.view : (pageView p).fileState = (pageView q).fileState)
  have missing (state : AddressSpace.FilePageState) :
      RelatedPage rho j s ⟨none,state⟩ ⟨none,state⟩ := ⟨rfl,fun _ _ h _ => by contradiction⟩
  have present (i state) (inFile : i < BackingStore.pageCount size) :
      RelatedPage rho j s ⟨left.get? i,state⟩ ⟨right.get? i,state⟩ := by
    obtain ⟨pi,qi,lp,rp,ren,bytes⟩ := pages.populated i inFile
    change RelatedPage rho j s ⟨left[i]?,state⟩ ⟨right[i]?,state⟩
    rw [lp,rp]
    exact ⟨rfl,fun _ _ x y => (Option.some.inj x) ▸ (Option.some.inj y) ▸ ⟨ren,bytes⟩⟩
  cases kind with
  | none => exact old
  | some k =>
    cases k with
    | privateFile f =>
      by_cases target : f.file = file
      · by_cases inside : f.index < BackingStore.pageCount size
        · by_cases copy : p.fileState = .copy
          · simpa [updated,target,Nat.not_le_of_gt inside,← same,copy] using old
          · simpa [updated,target,Nat.not_le_of_gt inside,← same,copy] using present f.index .file inside
        · simpa [updated,target,Nat.le_of_not_gt inside] using missing .file
      · simpa [updated,target] using old
    | sharedFile f mode =>
      by_cases target : f.file = file
      · by_cases inside : f.index < BackingStore.pageCount size
        · simpa [updated,target,Nat.not_le_of_gt inside,same] using present f.index q.fileState inside
        · simpa [updated,target,Nat.le_of_not_gt inside,same] using missing q.fileState
      · simpa [updated,target] using old
    | _ => exact old

theorem ChildSpace.syncFile {j s ji si a b rho file size left right}
    (jr : KernelData.space? j ji = some a) (sr : KernelData.space? s si = some b)
    (rel : ChildSpace rho a b j.backing s.backing)
    (jl : j.fileSystem.contents.get? file = some (.known size left))
    (sl : s.fileSystem.contents.get? file = some (.known size right))
    (pages : FilePagesMatch rho size left right j.backing s.backing) :
    ∃ u v, (j.syncFile file).space? ji = some u ∧ (s.syncFile file).space? si = some v ∧
      ChildSpace rho u v (j.syncFile file).backing (s.syncFile file).backing := by
  obtain ⟨jd,sd⟩ := pages.dense
  obtain ⟨u,ju,jreg,jx,jb,jdta,jmap⟩ := sync_image jr jl jd
  obtain ⟨v,sv,sreg,sx,sb,sdta,smap⟩ := sync_image sr sl sd
  refine ⟨u,v,ju,sv,?_⟩
  rw [sync_backing jl jd,sync_backing sl sd]
  have localPair (x p q) (lp : a.pages[x]? = some p) (rq : b.pages[x]? = some q) :
      RelatedPage rho j.backing s.backing (updated file size left ((a.mapping? x).map (·.kind)) p)
        (updated file size right ((b.mapping? x).map (·.kind)) q) := by
    rw [rel.mappingKind]
    apply paired_update pages
    refine ⟨?_,fun pi qi => rel.backed x p q pi qi lp rq⟩
    exact Option.some.inj (by simpa only [lp,rq,Option.map_some] using rel.pages x)
  refine ⟨jreg.trans (rel.regions.trans sreg.symm),jx.trans (rel.executable.trans sx.symm),
    jb.trans (rel.programBreak.trans sb.symm),jdta.trans (rel.imageDataBytes.trans sdta.symm),?_,?_⟩
  · intro x
    rw [jmap,smap]
    have bef := rel.pages x
    cases lp : a.pages[x]? <;> cases rq : b.pages[x]? <;>
      simp only [lp,rq,Option.map_none,Option.map_some,Option.some.injEq] at bef ⊢
    all_goals first | rfl | contradiction | exact (localPair x _ _ lp rq).view
  · intro x p q pi qi lp rq bp bq
    rw [jmap,Option.map_eq_some_iff] at lp
    rw [smap,Option.map_eq_some_iff] at rq
    obtain ⟨_,jfound,rfl⟩ := lp
    obtain ⟨_,sfound,rfl⟩ := rq
    exact (localPair x _ _ jfound sfound).backed pi qi bp bq

end LinuxUserProofs.EngineProjection
