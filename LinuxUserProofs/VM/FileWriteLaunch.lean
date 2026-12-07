import LinuxUserProofs.VM.WriteFileObservable
import LinuxUserProofs.VM.LoadFiles
import LinuxUserProofs.VM.LoadStack

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Loader LinuxUserPrelude

private def NoFileRegions (space : AddressSpace) : Prop :=
  ∀ {i : Nat} {r : AddressSpace.Region}, space.regions[i]? = some r → r.kind.filePage? = none

private theorem advance_noFile {kind : AddressSpace.BackingKind} (noFile : kind.filePage? = none)
    (offset : Nat) : (kind.advance offset).filePage? = none := by
  cases kind <;> first | rfl | contradiction

private theorem outside_noFile {r part : AddressSpace.Region} {first start count i : Nat}
    (noFile : r.kind.filePage? = none) (member : (i, part) ∈ r.outside first start count) :
    part.kind.filePage? = none := by
  by_cases far : first + r.pageCount ≤ start ∨ start + count ≤ first
  · simp [AddressSpace.Region.outside, far] at member
    exact member.2 ▸ noFile
  · simp [AddressSpace.Region.outside, far] at member
    rcases member with left | right
    · rw [left.2.2]; exact advance_noFile noFile _
    · rw [right.2.2]; exact advance_noFile noFile _

private theorem noFile_mapFresh {img : Loader.Image} (prior : NoFileRegions img.space)
    (start pages : Nat) (perm : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (down : Bool) (safe : kind.filePage? = none) :
    NoFileRegions (mapFresh img start pages perm runs kind down).space := by
  rw [mapFresh_space]
  intro i region found
  unfold AddressSpace.mapPages at found
  by_cases zero : pages = 0
  · rw [mapRegion_zero _ _ _ _ zero] at found
    exact prior found
  · rw [mapRegion_regions _ _ _ _ zero, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact safe
    · rcases getElem?_foldl_insert _ _ found with member | absent
      · obtain ⟨⟨f, r⟩, hr, part⟩ := List.mem_flatMap.mp member
        exact outside_noFile (prior (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hr)) part
      · simp at absent

private theorem noFile_image (program : Executable) (input : Input) (launch : Launch) (choice : Choice) :
    NoFileRegions (Loader.image program input launch choice none).space := by
  have stack : NoFileRegions (stackImage program input launch choice).space :=
    noFile_mapFresh (by intro i r found; exact nomatch found) _ _ _ _ _ _ rfl
  have segment (img : Loader.Image) (seg : LoadSegment) (h : NoFileRegions img.space) :
      NoFileRegions (mapSegment program img seg).space := by
    have mapped : NoFileRegions (mapFile program img seg).space := by
      rw [mapFile_eq]
      split
      · exact noFile_mapFresh h _ _ _ _ _ _ rfl
      · exact h
    unfold mapSegment mapBss
    split
    · intro i r lookup
      exact noFile_mapFresh (img := mapFile program img seg) @mapped _ _ _ _ .privateAnonymous false rfl lookup
    · exact @mapped
  have fold (segs : List LoadSegment) (img : Loader.Image) (h : NoFileRegions img.space) :
      NoFileRegions (segs.foldl (fun acc seg => mapSegment program acc (seg.shift (bias program choice))) img).space := by
    induction segs generalizing img with
    | nil => exact h
    | cons _ _ ih => exact ih _ (segment _ _ h)
  intro i r found
  rw [image_eq_stack] at found
  exact fold program.loads _ stack found

private theorem noFile_mapping {space : AddressSpace} (regions : NoFileRegions space)
    {i : Nat} {m : AddressSpace.Mapping} (mem : (i, m) ∈ space.mappings.toList) :
    m.kind.filePage? = none := by
  have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  simp only [AddressSpace.mappings, Std.TreeMap.getElem?_filterMap'] at lookup
  cases page : space.pages[i]? with
  | none => simp [page] at lookup
  | some data =>
    cases reg : space.region? i with
    | none => simp [page, reg] at lookup
    | some pair =>
      obtain ⟨f, r⟩ := pair
      simp [page, reg] at lookup
      subst m
      exact advance_noFile (regions (region_mem_of_lookup reg)) _

theorem FileWriteInvariant.of_loadedWith {α : Type} [Elf.ByteSource α] {p : Machine.Platform}
    {programBytes : α} {input : Input} {launch : Launch} {t : Tid} {s : KernelState}
    {file size pages} (loaded : LoadedWith p programBytes input launch s t)
    (valid : s.external.valid = true)
    (found : s.external.fileSystem.contents.get? file = some (.known size pages))
    (exclusive : FilePagesExclusive s file) (canonical : FileContentsCanonical s file)
    (hstatic : ∀ program, LinuxUserPrelude.readExecutable programBytes = .ok program →
      program.interpreterHeader = none) :
    FileWriteInvariant s.external file size pages := by
  obtain ⟨program, choice, hread, _, loaded⟩ := loaded
  have inherited := inherited_pages_allocated_of_load loaded
  obtain rfl := load_ok_eq_build loaded (hstatic program hread)
  let img := Loader.image program input launch choice none
  apply FileWriteInvariant.of_exclusive valid found exclusive canonical
  · intro sid space lookup addr bp backing
    have member := space_mem_of_found lookup
    change (sid, space) ∈ [(⟨0⟩, img.space)] at member
    cases List.mem_singleton.mp member
    obtain ⟨data, page, ref⟩ := backingPage_page backing
    have selected : (img.space.pages[addr / BackingStore.pageSize]?).bind (·.backing) = some bp := by
      change img.space.pages[addr / BackingStore.pageSize]? = some data at page
      simp [page, ref]
    refine ⟨image_backing_allocated _ _ _ _ _ _ selected, ?_⟩
    intro i hit
    have before : bp ∈ launch.inherited.fileSystem.pages := by
      apply List.mem_flatMap.mpr
      refine ⟨(file, .known size pages), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, ?_⟩
      exact List.mem_map.mpr ⟨(i, bp), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit, rfl⟩
    exact (image_inherited_backing program input launch choice).2 _ bp
      (of_decide_eq_true (List.all_eq_true.mp inherited bp before)) selected
  · rintro ⟨sid, space⟩ member ⟨i, m⟩ mem page ref
    change (sid, space) ∈ [(⟨0⟩, img.space)] at member
    cases List.mem_singleton.mp member
    have absent := noFile_mapping (noFile_image program input launch choice) mem
    rw [absent] at ref
    cases ref

end LinuxUserProofs.VM
