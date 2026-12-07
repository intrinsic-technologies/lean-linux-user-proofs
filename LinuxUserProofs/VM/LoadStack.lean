import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.VM.SyscallCommon
import LinuxUserProofs.VM.StackGrowth

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Loader

def PageHeld (img : Loader.Image) (f : Nat) (r : AddressSpace.Region) (P : Nat) : Prop :=
  Owns img.space f r ∧ f ≤ P ∧ P < f + r.pageCount ∧
    ∃ data bp, img.space.pages[P]? = some data ∧ data.backing = some bp ∧
      bp < img.backing.nextPage

theorem PageHeld.mapFresh_apart {img : Loader.Image} {f P : Nat} {r : AddressSpace.Region}
    (h : PageHeld img f r P) (start pages : Nat) (permissions : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (growsDown : Bool)
    (hapart : start / pageSize + pages ≤ f ∨ f + r.pageCount ≤ start / pageSize) :
    PageHeld (mapFresh img start pages permissions runs kind growsDown) f r P := by
  obtain ⟨hown, hlo, hhi, data, bp, hpage, hbp, hlt⟩ := h
  refine ⟨?_, hlo, hhi, data, bp, ?_, hbp, ?_⟩
  · rw [mapFresh_space]
    exact owns_mapRegion_apart hown _ _ _ (by simp only; omega)
  · rw [mapFresh_space]
    unfold AddressSpace.mapPages
    by_cases hc : pages = 0
    · rw [mapRegion_zero _ _ _ _ hc]
      exact hpage
    · rw [mapRegion_pages _ _ _ _ hc, ite_eq_right (by simp only [pageSize] at *; omega)]
      exact hpage
  · rw [mapFresh_nextPage]
    exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)

theorem fileRegionEnd_le_bssEnd (segment : LoadSegment) (h : segment.filesz ≤ segment.memsz) :
    segment.fileRegionEnd ≤ segment.bssEnd := by
  unfold LoadSegment.fileRegionEnd LoadSegment.bssEnd pageAlign pageStart Loader.pageSize
    BackingStore.pageSize
  split <;> omega

theorem PageHeld.mapSegment_apart {program : Executable} {img : Loader.Image} {f P : Nat}
    {r : AddressSpace.Region} {segment : LoadSegment} (h : PageHeld img f r P)
    (hsize : segment.filesz ≤ segment.memsz)
    (hapart : segment.bssEnd ≤ pageStart segment.vaddr ∨
      segment.bssEnd ≤ f * BackingStore.pageSize ∨
      (f + r.pageCount) * BackingStore.pageSize ≤ pageStart segment.vaddr) :
    PageHeld (mapSegment program img segment) f r P := by
  have hs := pageStart_mod segment.vaddr
  have he := fileRegionEnd_mod segment
  have hb := bssEnd_mod segment
  have hle := pageStart_le_fileRegionEnd segment
  have hfb := fileRegionEnd_le_bssEnd segment hsize
  have hfile : PageHeld (mapFile program img segment) f r P := by
    rw [mapFile_eq]
    split
    · refine h.mapFresh_apart _ _ _ _ _ _ ?_
      simp only [Loader.pageSize, BackingStore.pageSize] at *
      rcases hapart with h1 | h1 | h1
      · omega
      · left
        have := Nat.div_le_div_right (c := 4096) h1
        rw [Nat.mul_div_cancel _ (by decide)] at this
        omega
      · right
        have := Nat.div_le_div_right (c := 4096) h1
        rw [Nat.mul_div_cancel _ (by decide)] at this
        exact this
    · exact h
  unfold mapSegment mapBss
  split
  · rename_i hbss
    refine hfile.mapFresh_apart _ _ _ _ _ _ ?_
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    rcases hapart with h1 | h1 | h1
    · omega
    · left
      have := Nat.div_le_div_right (c := 4096) h1
      rw [Nat.mul_div_cancel _ (by decide)] at this
      omega
    · right
      have := Nat.div_le_div_right (c := 4096) h1
      rw [Nat.mul_div_cancel _ (by decide)] at this
      omega
  · exact hfile

theorem PageHeld.foldl {f P : Nat} {r : AddressSpace.Region}
    (g : Loader.Image → LoadSegment → Loader.Image) :
    ∀ (segments : List LoadSegment) (img : Loader.Image),
      (∀ img segment, segment ∈ segments → PageHeld img f r P →
        PageHeld (g img segment) f r P) →
      PageHeld img f r P → PageHeld (segments.foldl g img) f r P
  | [], _, _, h => h
  | segment :: later, img, hg, h => by
    rw [List.foldl_cons]
    exact PageHeld.foldl g later _ (fun img s hs => hg img s (List.mem_cons_of_mem _ hs))
      (hg img segment List.mem_cons_self h)

section Stack

variable (program : Executable) (input : Input) (launch : Launch) (choice : Choice)

def stackRegion : AddressSpace.Region :=
  { pageCount := ((layout program input launch choice).top -
      (layout program input launch choice).bottom) / pageSize
    permissions := { read := true, write := true, execute := program.executableStack }
    kind := .privateAnonymous
    growsDown := true }

theorem layout_top_mod (hpossible : choice.Possible program) :
    (layout program input launch choice).top % pageSize = 0 :=
  hpossible.stackAligned

theorem layout_bottom_mod (hpossible : choice.Possible program) :
    (layout program input launch choice).bottom % pageSize = 0 := by
  have htop := hpossible.stackAligned
  simp only [layout, pageStart, stackExpand, Loader.pageSize, BackingStore.pageSize] at *
  omega

theorem layout_bottom_le :
    (layout program input launch choice).bottom ≤
        (layout program input launch choice).top -
          min (launch.execStackLimit / pageSize * pageSize)
            ((layout program input launch choice).top -
              pageStart (layout program input launch choice).low + stackExpand) ∧
      (layout program input launch choice).bottom ≤
        (layout program input launch choice).stackPointer ∧
      (layout program input launch choice).bottom ≤ (layout program input launch choice).top := by
  have hsp : (layout program input launch choice).bottom ≤
      pageStart (layout program input launch choice).stackPointer := by
    simp only [layout]
    exact Nat.min_le_right _ _
  have hstart : pageStart (layout program input launch choice).stackPointer ≤
      (layout program input launch choice).stackPointer := Nat.div_mul_le_self _ _
  have hexp : (layout program input launch choice).bottom ≤
      (layout program input launch choice).top -
        min (launch.execStackLimit / pageSize * pageSize)
          ((layout program input launch choice).top -
            pageStart (layout program input launch choice).low + stackExpand) := by
    simp only [layout]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  exact ⟨hexp, Nat.le_trans hsp hstart, Nat.le_trans hexp (Nat.sub_le _ _)⟩

theorem placeDown_le (top : Nat) : ∀ strings, (placeDown top strings).2 ≤ top
  | [] => Nat.le_refl _
  | string :: rest => by
    have := placeDown_le top rest
    simp only [placeDown, List.foldr_cons] at this ⊢
    omega

theorem layout_stackPointer_lt (hpossible : choice.Possible program) :
    (layout program input launch choice).stackPointer <
      (layout program input launch choice).top := by
  have hroom : (stackRandomPages + 2) * pageSize < taskSize := by decide
  have hrange := hpossible.stackRange
  have henvp := placeDown_le (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp
  have hargv := placeDown_le (placeDown (choice.stackTop - 8 - (input.execfn.length + 1))
    input.envp).2 (if input.argv.isEmpty then [[]] else input.argv)
  simp only [layout]
  omega

theorem pageHeld_stackImage {P : Nat}
    (hlo : (layout program input launch choice).bottom / pageSize ≤ P)
    (hhi : P < (layout program input launch choice).bottom / pageSize +
      (stackRegion program input launch choice).pageCount) :
    PageHeld (stackImage program input launch choice)
      ((layout program input launch choice).bottom / pageSize)
      (stackRegion program input launch choice) P := by
  have hcount : (stackRegion program input launch choice).pageCount =
      ((layout program input launch choice).top - (layout program input launch choice).bottom) /
        pageSize := rfl
  have hpos : 0 < (stackRegion program input launch choice).pageCount := by omega
  rw [hcount] at hhi hpos
  refine ⟨?_, hlo, hhi, { backing := some (launch.inherited.backing.nextPage +
      (P - (layout program input launch choice).bottom / pageSize)) },
    launch.inherited.backing.nextPage + (P - (layout program input launch choice).bottom / pageSize),
    ?_, rfl, ?_⟩
  · rw [stackImage, mapFresh_space]
    exact owns_mapRegion_new _ _ _ _ (by exact hpos)
  · rw [stackImage, mapFresh_space]
    unfold AddressSpace.mapPages
    rw [mapRegion_pages _ _ _ _ (by simp only; omega), ite_eq_left]
    simp only
    omega
  · rw [stackImage, mapFresh_nextPage]
    exact Nat.add_lt_add_left (by omega) _

end Stack

theorem launchFailure_of_failure {program : Executable} {input : Input} {launch : Launch}
    {choice : Choice} {interpreter : Option Interpreter}
    (h : Loader.failure program input launch choice interpreter = none) :
    (layout program input launch choice).launchFailure program input launch = none := by
  unfold Loader.failure Layout.failure at h
  cases h1 : (layout program input launch choice).launchFailure program input launch <;> simp_all

theorem segments_of_failure {program : Executable} {input : Input} {launch : Launch}
    {choice : Choice} {interpreter : Option Interpreter}
    (h : Loader.failure program input launch choice interpreter = none) :
    ∀ segment ∈ program.loads, segment.filesz ≤ segment.memsz ∧
      ¬ ((segment.shift (bias program choice)).pages.1 <
          (segment.shift (bias program choice)).pages.2 ∧
        (segment.shift (bias program choice)).pages.1 < (layout program input launch choice).top ∧
        (layout program input launch choice).bottom <
          (segment.shift (bias program choice)).pages.2 + launch.stackGuardGap) := by
  intro segment hmem
  have late : (layout program input launch choice).imageFailure program launch choice
      interpreter = none := by
    unfold Loader.failure Layout.failure at h
    cases h1 : (layout program input launch choice).launchFailure program input launch <;> simp_all
  unfold Layout.imageFailure at late
  have hsegs := List.findSome?_eq_none_iff.mp late
    (program.loads.findSome? (segmentFailure program launch (bias program choice))) (by simp)
  have hstack := List.findSome?_eq_none_iff.mp late
    (failsIf (program.loads.any fun segment =>
        let (start, finish) := (segment.shift (bias program choice)).pages
        (layout program input launch choice).overlapsStack launch start finish)
      (.unsupported "a segment overlaps the stack or its guard gap")) (by simp)
  refine ⟨?_, ?_⟩
  · have hseg := List.findSome?_eq_none_iff.mp (by simpa using hsegs) segment hmem
    unfold segmentFailure at hseg
    simp only [List.findSome?_eq_none_iff, List.mem_cons, List.mem_nil_iff, or_false, id_eq,
      forall_eq_or_imp, forall_eq, failsIf] at hseg
    obtain ⟨-, -, -, -, h5⟩ := hseg
    split at h5
    · exact absurd h5 (by simp)
    · rename_i hc
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      exact (Classical.not_not.mp hc).2.1
  · simp only [id_eq, failsIf] at hstack
    split at hstack
    · exact absurd hstack (by simp)
    · rename_i hc
      simp only [Layout.overlapsStack, List.any_eq_true, not_exists, not_and,
        decide_eq_true_eq] at hc
      exact fun ⟨h1, h2, h3⟩ => hc segment hmem h1 h2 h3

theorem stack_mapped {program : Executable} {input : Input} {launch : Launch} {choice : Choice}
    {tid : Tid} {s : KernelState} (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none) :
    ∃ space, s.external.space? ⟨0⟩ = some space ∧
      ∀ a, (layout program input launch choice).bottom ≤ a →
        a < (layout program input launch choice).top →
        ∃ m, space.mappingAt? a = some m ∧
          m.permissions = { read := true, write := true, execute := program.executableStack } ∧
          m.growsDown = true ∧
          ∃ page, m.backing = some page ∧ page < s.external.backing.nextPage := by
  obtain ⟨hfail, rfl⟩ := load_ok hload static
  refine ⟨_, build_space _ program input launch choice tid, fun a hlo hhi => ?_⟩
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hle := (layout_bottom_le program input launch choice).2.2
  have hheld0 := pageHeld_stackImage program input launch choice (P := a / BackingStore.pageSize)
  generalize hf : (layout program input launch choice).bottom / pageSize = f at hheld0
  have hP : f ≤ a / BackingStore.pageSize ∧
      a / BackingStore.pageSize < f + (stackRegion program input launch choice).pageCount := by
    have hcount : (stackRegion program input launch choice).pageCount =
        ((layout program input launch choice).top - (layout program input launch choice).bottom) /
          pageSize := rfl
    rw [← hf, hcount]
    simp only [Loader.pageSize, BackingStore.pageSize] at hb ht ⊢
    omega
  have hheld := hheld0 hP.1 hP.2
  have hfinal : PageHeld (program.loads.foldl (fun s segment => mapSegment program s
      (segment.shift (bias program choice))) (stackImage program input launch choice)) f
      (stackRegion program input launch choice) (a / BackingStore.pageSize) := by
    refine PageHeld.foldl _ program.loads _ (fun img segment hmem hp => ?_) hheld
    obtain ⟨hsize, hapart⟩ := segments_of_failure hfail segment hmem
    simp only [LoadSegment.pages] at hapart
    refine hp.mapSegment_apart (segment := segment.shift (bias program choice)) hsize ?_
    have hbss : (segment.shift (bias program choice)).bssEnd =
        pageAlign ((segment.shift (bias program choice)).vaddr +
          (segment.shift (bias program choice)).memsz) := rfl
    rw [hbss]
    have hcount : (stackRegion program input launch choice).pageCount =
        ((layout program input launch choice).top - (layout program input launch choice).bottom) /
          pageSize := rfl
    simp only [Loader.pageSize, BackingStore.pageSize] at hb ht hcount
    have hfp : f * BackingStore.pageSize = (layout program input launch choice).bottom := by
      rw [← hf]
      simp only [Loader.pageSize, BackingStore.pageSize]
      omega
    have htp : (f + (stackRegion program input launch choice).pageCount) *
        BackingStore.pageSize = (layout program input launch choice).top := by
      rw [← hf, hcount]
      simp only [Loader.pageSize, BackingStore.pageSize]
      omega
    rw [hfp, htp]
    omega
  obtain ⟨hown, hlo', hhi', data, bp, hpage, hbp, hlt⟩ := hfinal
  have hm := mapping?_of_owns hown hlo' hhi' hpage
  refine ⟨_, hm, rfl, rfl, bp, hbp, ?_⟩
  rw [build_backing]
  exact hlt

theorem stack_loadedWith {α : Type} [Elf.ByteSource α] {file : α} {input : Input}
    {launch : Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid)
    (hstatic : ∀ program, LinuxUserPrelude.readExecutable file = .ok program →
      program.interpreterHeader = none) :
    ∃ program choice, LinuxUserPrelude.readExecutable file = .ok program ∧
      choice.Possible program ∧
      (Machine.ThreadContext.capture s).get .rsp =
        BitVec.ofNat 64 (layout program input launch choice).stackPointer ∧
      (layout program input launch choice).bottom ≤
        (layout program input launch choice).stackPointer ∧
      (layout program input launch choice).stackPointer <
        (layout program input launch choice).top ∧
      ∃ space, s.external.space? ⟨0⟩ = some space ∧
        ∀ a, (layout program input launch choice).bottom ≤ a →
          a < (layout program input launch choice).top →
          ∃ m, space.mappingAt? a = some m ∧ m.permissions.allows .write = true ∧
            m.growsDown = true ∧ m.backing.any s.external.backing.allocated = true := by
  obtain ⟨program, choice, hread, hpossible, hload⟩ := h
  have static := hstatic program hread
  obtain ⟨space, hspace, hmapped⟩ := stack_mapped hpossible hload static
  refine ⟨program, choice, hread, hpossible, ?_,
    (layout_bottom_le program input launch choice).2.1,
    layout_stackPointer_lt program input launch choice hpossible, space, hspace,
    fun a hlo hhi => ?_⟩
  · obtain rfl := load_ok_eq_build hload static
    simp [build, Machine.ThreadContext.capture, Machine.ThreadContext.installUser,
      Machine.ThreadContext.install, Loader.startThread, Machine.ThreadContext.get,
      Machine.ThreadContext.set]
  · obtain ⟨m, hm, hperm, hgrows, page, hpage, hlt⟩ := hmapped a hlo hhi
    refine ⟨m, hm, by rw [hperm]; rfl, hgrows, ?_⟩
    rw [hpage]
    simp [BackingStore.allocated, hlt]

section

theorem mapFresh_low_backing (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool) (P bp : Nat)
    (hbp : bp < img.backing.nextPage) :
    ((mapFresh img start pages permissions runs kind growsDown).space.pages[P]?).bind
        (·.backing) = some bp → (img.space.pages[P]?).bind (·.backing) = some bp := by
  rw [mapFresh_space]
  unfold AddressSpace.mapPages
  by_cases hz : pages = 0
  · rw [mapRegion_zero _ _ _ _ hz]
    exact id
  · rw [mapRegion_pages _ _ _ _ hz]
    split
    · simp only [Option.bind_some, Option.some.injEq]
      intro he
      exact False.elim ((Nat.not_lt_of_ge (he ▸ Nat.le_add_right img.backing.nextPage
        (P - start / pageSize))) hbp)
    · exact id

theorem mapSegment_nextPage_le (program : Executable) (img : Loader.Image) (segment : LoadSegment) :
    img.backing.nextPage ≤ (mapSegment program img segment).backing.nextPage := by
  have hf : img.backing.nextPage ≤ (mapFile program img segment).backing.nextPage := by
    rw [mapFile_eq]
    split
    · rw [mapFresh_nextPage]
      exact Nat.le_add_right _ _
    · exact Nat.le_refl _
  unfold mapSegment mapBss
  split
  · rw [mapFresh_nextPage]
    exact Nat.le_trans hf (Nat.le_add_right _ _)
  · exact hf

theorem mapSegment_low_backing (program : Executable) (img : Loader.Image)
    (segment : LoadSegment) (P bp : Nat) (hbp : bp < img.backing.nextPage) :
    ((mapSegment program img segment).space.pages[P]?).bind (·.backing) = some bp →
      (img.space.pages[P]?).bind (·.backing) = some bp := by
  have hf : img.backing.nextPage ≤ (mapFile program img segment).backing.nextPage := by
    rw [mapFile_eq]
    split
    · rw [mapFresh_nextPage]
      exact Nat.le_add_right _ _
    · exact Nat.le_refl _
  have hb : ((mapSegment program img segment).space.pages[P]?).bind (·.backing) = some bp →
      ((mapFile program img segment).space.pages[P]?).bind (·.backing) = some bp := by
    unfold mapSegment mapBss
    split
    · exact mapFresh_low_backing _ _ _ _ _ _ _ P bp (Nat.lt_of_lt_of_le hbp hf)
    · exact id
  intro hp
  have hp' := hb hp
  rw [mapFile_eq] at hp'
  split at hp'
  · exact mapFresh_low_backing _ _ _ _ _ _ _ P bp hbp hp'
  · exact hp'

theorem foldl_low_backing (program : Executable) (segments : List LoadSegment)
    (img : Loader.Image) (P bp : Nat) (hbp : bp < img.backing.nextPage) :
    ((segments.foldl (mapSegment program) img).space.pages[P]?).bind (·.backing) = some bp →
      (img.space.pages[P]?).bind (·.backing) = some bp := by
  induction segments generalizing img with
  | nil => exact id
  | cons segment later ih =>
    rw [List.foldl_cons]
    intro hp
    exact mapSegment_low_backing program img segment P bp hbp
      (ih _ (Nat.lt_of_lt_of_le hbp (mapSegment_nextPage_le program img segment)) hp)

theorem mapFresh_page_eq (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool) (P : Nat)
    (hapart : P < start / pageSize ∨ start / pageSize + pages ≤ P) :
    (mapFresh img start pages permissions runs kind growsDown).space.pages[P]? =
      img.space.pages[P]? := by
  rw [mapFresh_space]
  unfold AddressSpace.mapPages
  by_cases hz : pages = 0
  · rw [mapRegion_zero _ _ _ _ hz]
  · rw [mapRegion_pages _ _ _ _ hz, ite_eq_right]
    simpa only using (show ¬ (start / pageSize ≤ P ∧ P < start / pageSize + pages) by omega)

theorem mapSegment_page_eq (program : Executable) (img : Loader.Image) (segment : LoadSegment)
    (P : Nat) (hsize : segment.filesz ≤ segment.memsz)
    (hapart : P * pageSize < pageStart segment.vaddr ∨ segment.bssEnd ≤ P * pageSize) :
    (mapSegment program img segment).space.pages[P]? = img.space.pages[P]? := by
  have hs := pageStart_mod segment.vaddr
  have he := fileRegionEnd_mod segment
  have hb := bssEnd_mod segment
  have hfb := fileRegionEnd_le_bssEnd segment hsize
  have hle := pageStart_le_fileRegionEnd segment
  have hfile : (mapFile program img segment).space.pages[P]? = img.space.pages[P]? := by
    rw [mapFile_eq]
    split
    · apply mapFresh_page_eq
      simp only [Loader.pageSize, BackingStore.pageSize] at *
      omega
    · rfl
  unfold mapSegment mapBss
  split
  · rw [mapFresh_page_eq]
    · exact hfile
    · simp only [Loader.pageSize, BackingStore.pageSize] at *
      omega
  · exact hfile

theorem foldl_page_eq (program : Executable) (segments : List LoadSegment)
    (img : Loader.Image) (P : Nat)
    (hs : ∀ segment ∈ segments, segment.filesz ≤ segment.memsz ∧
      (P * pageSize < pageStart segment.vaddr ∨ segment.bssEnd ≤ P * pageSize)) :
    (segments.foldl (mapSegment program) img).space.pages[P]? = img.space.pages[P]? := by
  induction segments generalizing img with
  | nil => rfl
  | cons segment later ih =>
    rw [List.foldl_cons, ih _ (fun s h => hs s (List.mem_cons_of_mem _ h))]
    exact mapSegment_page_eq program img segment P (hs segment List.mem_cons_self).1
      (hs segment List.mem_cons_self).2

theorem image_gap_pages (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hfail : Loader.failure program input launch choice none = none)
    (P : Nat)
    (segments : ∀ segment ∈ program.loads,
      (segment.shift (bias program choice)).bssEnd ≤ P * pageSize)
    (upper : P < (layout program input launch choice).bottom / pageSize) :
    (Loader.image program input launch choice none).space.pages[P]? = none := by
  rw [image_eq_stack]
  have heq := foldl_page_eq program
    (program.loads.map fun segment => segment.shift (bias program choice))
    (stackImage program input launch choice) P
  rw [List.foldl_map] at heq
  rw [heq]
  · unfold stackImage
    rw [mapFresh_page_eq _ _ _ _ _ _ _ _ (Or.inl upper)]
    rfl
  · intro shifted member
    obtain ⟨segment, hseg, rfl⟩ := List.mem_map.mp member
    exact ⟨(segments_of_failure hfail segment hseg).1, Or.inr (segments segment hseg)⟩

theorem image_stack_page_eq (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (P : Nat)
    (hlo : (layout program input launch choice).bottom / pageSize ≤ P)
    (hhi : P < (layout program input launch choice).top / pageSize) :
    (Loader.image program input launch choice none).space.pages[P]? =
      (stackImage program input launch choice).space.pages[P]? := by
  rw [image_eq_stack]
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have heq := foldl_page_eq program
    (program.loads.map fun segment => segment.shift (bias program choice))
    (stackImage program input launch choice) P
  rw [List.foldl_map] at heq
  apply heq
  intro shifted hmem
  obtain ⟨segment, hseg, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hsize, hapart⟩ := segments_of_failure hfail segment hseg
  refine ⟨hsize, ?_⟩
  simp only [LoadSegment.pages] at hapart
  have hstart := pageStart_mod (segment.shift (bias program choice)).vaddr
  have hend := bssEnd_mod (segment.shift (bias program choice))
  change _ ∨ pageAlign ((segment.shift (bias program choice)).vaddr +
    (segment.shift (bias program choice)).memsz) ≤ P * pageSize
  simp only [Loader.pageSize, BackingStore.pageSize] at *
  omega

theorem stack_backing_lt (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (a bp : Nat)
    (hlo : (layout program input launch choice).bottom ≤ a)
    (hhi : a < (layout program input launch choice).top)
    (hpage : backingPage (Loader.image program input launch choice none).space a = some bp) :
    bp < (stackImage program input launch choice).backing.nextPage := by
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hPlo : (layout program input launch choice).bottom / pageSize ≤ a / BackingStore.pageSize := by
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  have hPhi : a / BackingStore.pageSize < (layout program input launch choice).top / pageSize := by
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  have hheld := pageHeld_stackImage program input launch choice hPlo
    (show a / BackingStore.pageSize < (layout program input launch choice).bottom / pageSize +
      (stackRegion program input launch choice).pageCount from by
      change _ < _ + ((layout program input launch choice).top -
        (layout program input launch choice).bottom) / pageSize
      simp only [Loader.pageSize, BackingStore.pageSize] at *
      omega)
  obtain ⟨_, _, _, data, original, hp, hbp, hlt⟩ := hheld
  obtain ⟨page, hget, hback⟩ := backingPage_page hpage
  rw [Std.TreeMap.get?_eq_getElem?, image_stack_page_eq program input launch choice hpossible
    hfail _ hPlo hPhi, hp] at hget
  cases hget
  rw [hback] at hbp
  cases hbp
  exact hlt

theorem mapFresh_empty_page_range (backing : BackingStore) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool) (P bp : Nat)
    (hp : ((mapFresh { backing } start pages permissions runs kind growsDown).space.pages[P]?).bind
      (·.backing) = some bp) : start / pageSize ≤ P ∧ P < start / pageSize + pages := by
  rw [mapFresh_space] at hp
  unfold AddressSpace.mapPages at hp
  by_cases hz : pages = 0
  · rw [mapRegion_zero _ _ _ _ hz] at hp
    simp at hp
  · rw [mapRegion_pages _ _ _ _ hz] at hp
    split at hp
    · assumption
    · simp at hp

theorem code_backing_ge (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (hstack : program.executableStack = false) (a bp : Nat) (m : AddressSpace.Mapping)
    (hm : (Loader.image program input launch choice none).space.mappingAt? a = some m)
    (hexec : m.pagePermissions.execute = true)
    (hpage : backingPage (Loader.image program input launch choice none).space a = some bp) :
    (stackImage program input launch choice).backing.nextPage ≤ bp := by
  apply Nat.le_of_not_gt
  intro hlow
  obtain ⟨hfail, heq⟩ := load_ok hload static
  obtain ⟨data, hp, hb⟩ := backingPage_page hpage
  rw [Std.TreeMap.get?_eq_getElem?] at hp
  have hp' : ((Loader.image program input launch choice none).space.pages[a / BackingStore.pageSize]?).bind
      (·.backing) = some bp := by rw [hp]; exact hb
  rw [image_eq_stack] at hp'
  have hfold := foldl_low_backing program
    (program.loads.map fun segment => segment.shift (bias program choice))
    (stackImage program input launch choice) (a / BackingStore.pageSize) bp hlow
  rw [List.foldl_map] at hfold
  have horig := hfold hp'
  have hrange := mapFresh_empty_page_range launch.inherited.backing _ _ _ _ _ _ _ bp horig
  have hbottom := layout_bottom_mod program input launch choice hpossible
  have htop := layout_top_mod program input launch choice hpossible
  have hlo : (layout program input launch choice).bottom ≤ a := by
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  have hhi : a < (layout program input launch choice).top := by
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  obtain ⟨space, hspace, hmaps⟩ := stack_mapped hpossible hload static
  rw [heq, build_space] at hspace
  cases hspace
  obtain ⟨mapping, hmapping, hperm, _, _⟩ := hmaps a hlo hhi
  rw [hm] at hmapping
  cases hmapping
  have hexec' : m.pagePermissions.execute = false := by
    simp only [AddressSpace.Mapping.pagePermissions, hperm, hstack]
    cases m.backing <;> cases m.kind <;> cases m.fileState <;> rfl
  rw [hexec'] at hexec
  contradiction

theorem layout_stackPointer_lower (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) :
    choice.stackTop - 13000000 ≤ (layout program input launch choice).stackPointer := by
  have early : (layout program input launch choice).launchFailure program input launch = none := by
    unfold Loader.failure Layout.failure at hfail
    cases h1 : (layout program input launch choice).launchFailure program input launch <;>
      simp_all
  unfold Layout.launchFailure at early
  have hargs := List.findSome?_eq_none_iff.mp early
    (failsIf ((layout program input launch choice).limit ≤
        (layout program input launch choice).pointers ∨
      (layout program input launch choice).limit - (layout program input launch choice).pointers <
        (layout program input launch choice).top - 8 - (layout program input launch choice).low)
      (.refused Syscalls.Errno.E2BIG.val "the strings exceed the argument limit (bprm_stack_limits)"))
    (by simp)
  simp only [id_eq] at hargs
  have hargs' : ¬ ((layout program input launch choice).limit ≤
      (layout program input launch choice).pointers ∨
      (layout program input launch choice).limit - (layout program input launch choice).pointers <
        (layout program input launch choice).top - 8 - (layout program input launch choice).low) := by
    unfold failsIf at hargs
    split at hargs
    · contradiction
    · rename_i hc
      simpa only [Bool.not_eq_true, decide_eq_false_iff_not] using hc
  have hlimit : (layout program input launch choice).limit ≤ 6291456 := by
    change argumentLimit launch.stackLimit ≤ _
    simp only [argumentLimit, stackLimitDefault, argMax]
    omega
  have halign := hpossible.align
  have hrandom := hpossible.random
  have hlength : platformName.length = 6 := by decide +kernel
  have hsp : (layout program input launch choice).stackPointer =
      (((layout program input launch choice).low - choice.stackAlign) / 16 * 16 -
        7 - 16 - 352 - ((layout program input launch choice).pointers + 24)) / 16 * 16 := by
    have harguments : (if input.argv.isEmpty then [[]] else input.argv).length =
        max input.argv.length 1 := by
      cases input.argv <;> simp
    change _ = _
    simp only [layout, auxv, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil, hrandom, hlength, argumentPointerBytes,
      harguments]
    omega
  rw [hsp]
  change ¬ ((layout program input launch choice).limit ≤ _ ∨
    (layout program input launch choice).limit - (layout program input launch choice).pointers <
      choice.stackTop - 8 - (layout program input launch choice).low) at hargs'
  omega

theorem pageHeld_image_stack (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (P : Nat)
    (hlo : (layout program input launch choice).bottom / pageSize ≤ P)
    (hhi : P < (layout program input launch choice).top / pageSize) :
    PageHeld (Loader.image program input launch choice none)
      ((layout program input launch choice).bottom / pageSize)
      (stackRegion program input launch choice) P := by
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hcount : (stackRegion program input launch choice).pageCount =
      ((layout program input launch choice).top - (layout program input launch choice).bottom) /
        pageSize := rfl
  have h0 := pageHeld_stackImage program input launch choice hlo
    (show P < (layout program input launch choice).bottom / pageSize +
      (stackRegion program input launch choice).pageCount by
      rw [hcount]
      simp only [Loader.pageSize, BackingStore.pageSize] at *
      omega)
  have hfinal : PageHeld (program.loads.foldl
      (fun img segment => mapSegment program img (segment.shift (bias program choice)))
      (stackImage program input launch choice))
      ((layout program input launch choice).bottom / pageSize)
      (stackRegion program input launch choice) P := by
    refine PageHeld.foldl
      (fun img segment => mapSegment program img (segment.shift (bias program choice)))
      program.loads (stackImage program input launch choice) ?_ h0
    intro img segment hmem hp
    obtain ⟨hsize, hapart⟩ := segments_of_failure hfail segment hmem
    refine hp.mapSegment_apart (segment := segment.shift (bias program choice)) hsize ?_
    simp only [LoadSegment.pages] at hapart
    have hstart := pageStart_mod (segment.shift (bias program choice)).vaddr
    have hend := bssEnd_mod (segment.shift (bias program choice))
    change pageAlign ((segment.shift (bias program choice)).vaddr +
      (segment.shift (bias program choice)).memsz) % pageSize = 0 at hend
    change _ ∨ pageAlign ((segment.shift (bias program choice)).vaddr +
      (segment.shift (bias program choice)).memsz) ≤ _ ∨ _
    rw [hcount]
    simp only [LoadSegment.bssEnd] at *
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  rw [image_eq_stack]
  exact hfinal

theorem image_stack_mapping (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (a : Nat)
    (hlo : (layout program input launch choice).bottom ≤ a)
    (hhi : a < (layout program input launch choice).top) :
    ∃ m, (Loader.image program input launch choice none).space.mappingAt? a = some m ∧
      m.pagePermissions.write = true ∧
      ∃ bp, m.backing = some bp ∧
        bp < (stackImage program input launch choice).backing.nextPage := by
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hp := pageHeld_image_stack program input launch choice hpossible hfail
    (a / BackingStore.pageSize)
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
  obtain ⟨hown, hplo, hphi, data, bp, hget, hback, _⟩ := hp
  have hm : (Loader.image program input launch choice none).space.mappingAt? a =
      some ((stackRegion program input launch choice).mapping
        (a / BackingStore.pageSize - (layout program input launch choice).bottom / pageSize) data) :=
    mapping?_of_owns hown hplo hphi hget
  refine ⟨_, hm, ?_, bp, ?_, ?_⟩
  · simp only [AddressSpace.Region.mapping, stackRegion, AddressSpace.Mapping.pagePermissions, hback,
      AddressSpace.BackingKind.advance]
  · exact hback
  · apply stack_backing_lt program input launch choice hpossible hfail a bp hlo hhi
    simp only [backingPage, hm, Option.bind_some]
    exact hback

theorem placeDown_low_le (top : Nat) (strings : List (List UInt8)) :
    (placeDown top strings).2 ≤ top := by
  induction strings with
  | nil => exact Nat.le_refl _
  | cons string later ih =>
    change (placeDown top later).2 - (string.length + 1) ≤ top
    exact Nat.le_trans (Nat.sub_le _ _) ih

theorem layout_stackPointer_le (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) : (layout program input launch choice).stackPointer ≤ choice.stackTop := by
  have he := placeDown_low_le (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp
  have ha := placeDown_low_le
    (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2
    (if input.argv.isEmpty then [[]] else input.argv)
  simp only [layout]
  omega

theorem mapFresh_backing_allocated (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool)
    (ha : ∀ (P bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp →
      bp < img.backing.nextPage) (P bp : Nat)
    (hp : ((mapFresh img start pages permissions runs kind growsDown).space.pages[P]?).bind
      (·.backing) = some bp) :
    bp < (mapFresh img start pages permissions runs kind growsDown).backing.nextPage := by
  rw [mapFresh_nextPage]
  rw [mapFresh_space] at hp
  unfold AddressSpace.mapPages at hp
  by_cases hz : pages = 0
  · rw [mapRegion_zero _ _ _ _ hz] at hp
    exact Nat.lt_of_lt_of_le (ha P bp hp) (Nat.le_add_right _ _)
  · rw [mapRegion_pages _ _ _ _ hz] at hp
    split at hp
    · rename_i hi
      simp only [Option.bind_some, Option.some.injEq] at hp
      change start / pageSize ≤ P ∧ P < start / pageSize + pages at hi
      change img.backing.nextPage + (P - start / pageSize) = bp at hp
      rw [← hp]
      exact Nat.add_lt_add_left (by omega) _
    · exact Nat.lt_of_lt_of_le (ha P bp hp) (Nat.le_add_right _ _)

theorem mapSegment_backing_allocated (program : Executable) (img : Loader.Image)
    (segment : LoadSegment)
    (ha : ∀ (P bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp →
      bp < img.backing.nextPage) :
    ∀ (P bp : Nat), ((mapSegment program img segment).space.pages[P]?).bind (·.backing) = some bp →
      bp < (mapSegment program img segment).backing.nextPage := by
  have hf : ∀ (P bp : Nat), ((mapFile program img segment).space.pages[P]?).bind (·.backing) = some bp →
      bp < (mapFile program img segment).backing.nextPage := by
    rw [mapFile_eq]
    split
    · exact mapFresh_backing_allocated _ _ _ _ _ _ _ ha
    · exact ha
  unfold mapSegment mapBss
  split
  · exact mapFresh_backing_allocated _ _ _ _ _ _ _ hf
  · exact hf

theorem image_backing_allocated (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (P bp : Nat)
    (hp : ((Loader.image program input launch choice none).space.pages[P]?).bind (·.backing) = some bp) :
    bp < (Loader.image program input launch choice none).backing.nextPage := by
  have hstack : ∀ (P bp : Nat), ((stackImage program input launch choice).space.pages[P]?).bind
      (·.backing) = some bp → bp < (stackImage program input launch choice).backing.nextPage := by
    apply mapFresh_backing_allocated
    intro P bp hp
    simp at hp
  have hfold : ∀ (segments : List LoadSegment) (img : Loader.Image),
      (∀ (P bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp → bp < img.backing.nextPage) →
      ∀ (P bp : Nat), ((segments.foldl (mapSegment program) img).space.pages[P]?).bind
        (·.backing) = some bp → bp < (segments.foldl (mapSegment program) img).backing.nextPage := by
    intro segments
    induction segments with
    | nil => intro img ha; exact ha
    | cons segment rest ih =>
      intro img ha
      exact ih _ (mapSegment_backing_allocated program img segment ha)
  have he := congrArg (fun img : Loader.Image => (img.space.pages, img.backing))
    (image_eq_stack program input launch choice)
  have hpages := congrArg Prod.fst he
  have hback := congrArg Prod.snd he
  dsimp only at hpages hback
  rw [hpages] at hp
  rw [hback]
  have hf := hfold (program.loads.map fun segment => segment.shift (bias program choice))
    (stackImage program input launch choice) hstack
  rw [List.foldl_map] at hf
  exact hf P bp hp

theorem mappingAt_mapFresh (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool) (a : Nat)
    (hstart : start % pageSize = 0) (hlo : start ≤ a) (hhi : a < start + pages * pageSize) :
    (mapFresh img start pages permissions runs kind growsDown).space.mappingAt? a =
      some (({ pageCount := pages, permissions, kind, growsDown } : AddressSpace.Region).mapping
        (a / BackingStore.pageSize - start / pageSize)
        { backing := some (img.backing.nextPage + (a / BackingStore.pageSize - start / pageSize)) }) := by
  have hpos : 0 < pages := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul, Nat.add_zero] at hhi
    omega
  have hplo : start / pageSize ≤ a / BackingStore.pageSize := by
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  have hphi : a / BackingStore.pageSize < start / pageSize + pages := by
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  have hown := owns_mapRegion_new img.space (start / pageSize)
    ({ pageCount := pages, permissions, kind, growsDown } : AddressSpace.Region)
    (fun offset => ({ backing := some (img.backing.nextPage + offset) } : AddressSpace.Page)) hpos
  have hget : (mapFresh img start pages permissions runs kind growsDown).space.pages[a / BackingStore.pageSize]? =
      some { backing := some (img.backing.nextPage + (a / BackingStore.pageSize - start / pageSize)) } := by
    rw [mapFresh_space]
    unfold AddressSpace.mapPages
    rw [mapRegion_pages _ _ _ _ (Nat.ne_of_gt hpos), ite_eq_left ⟨hplo, hphi⟩]
  have hown' : Owns (mapFresh img start pages permissions runs kind growsDown).space
      (start / pageSize) ({ pageCount := pages, permissions, kind, growsDown } : AddressSpace.Region) := by
    rw [mapFresh_space]
    exact hown
  exact mapping?_of_owns hown' hplo hphi hget

theorem mappingAt_mapFresh_apart (img : Loader.Image) (f : Nat) (r : AddressSpace.Region)
    (hown : Owns img.space f r) (a : Nat) (hlo : f ≤ a / BackingStore.pageSize)
    (hhi : a / BackingStore.pageSize < f + r.pageCount)
    (start pages : Nat) (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool)
    (hapart : start / pageSize + pages ≤ f ∨ f + r.pageCount ≤ start / pageSize) :
    (mapFresh img start pages permissions runs kind growsDown).space.mappingAt? a = img.space.mappingAt? a := by
  have hp := mapFresh_page_eq img start pages permissions runs kind growsDown (a / BackingStore.pageSize)
    (by rcases hapart with h | h <;> omega)
  have hown' : Owns (mapFresh img start pages permissions runs kind growsDown).space f r := by
    rw [mapFresh_space]
    exact owns_mapRegion_apart hown _ _ _ hapart
  cases hg : img.space.pages[a / BackingStore.pageSize]? with
  | none =>
    simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, Std.TreeMap.get?_eq_getElem?,
      hp, hg]
    rfl
  | some data =>
    have hm : img.space.mappingAt? a = some (r.mapping (a / BackingStore.pageSize - f) data) :=
      mapping?_of_owns hown hlo hhi hg
    rw [hm]
    exact mapping?_of_owns hown' hlo hhi (hp.trans hg)

theorem byteHeld_foldl_below (program : Executable) {a : Nat} {b : UInt8}
    (g : Loader.Image → LoadSegment → Loader.Image)
    (hg : ∀ img segment, g img segment = mapSegment program img segment) (bound : Nat) :
    ∀ (segments : List LoadSegment) (img : Loader.Image),
      (∀ segment ∈ segments, segment.fileRegionEnd ≤ bound) →
      LoadsHold program a b segments = true →
      ∃ f n, ByteHeld (segments.foldl g img) f n a b ∧ f + n ≤ bound / BackingStore.pageSize
  | [], _, _, h => nomatch h
  | segment :: later, img, hb, h => by
    simp only [LoadsHold, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [List.foldl_cons]
    rcases h with ⟨hholds, hall⟩ | hlater
    · refine ⟨pageStart segment.vaddr / BackingStore.pageSize,
        (segment.fileRegionEnd - pageStart segment.vaddr) / BackingStore.pageSize, ?_, ?_⟩
      · have hheld := byteHeld_mapSegment program img segment hholds
        rw [← hg] at hheld
        generalize g img segment = img' at hheld
        clear hholds hb
        induction later generalizing img' with
        | nil => exact hheld
        | cons next rest ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hall
          rw [List.foldl_cons]
          refine ih hall.2 _ ?_
          rw [hg]
          exact hheld.mapSegment_apart hall.1
      · have hs := pageStart_mod segment.vaddr
        have he := fileRegionEnd_mod segment
        have hle := pageStart_le_fileRegionEnd segment
        have hlim := hb segment List.mem_cons_self
        simp only [BackingStore.pageSize] at hs he hle hlim ⊢
        omega
    · exact byteHeld_foldl_below program g hg bound later _
        (fun segment hs => hb segment (List.mem_cons_of_mem _ hs)) hlater

theorem byteHeld_image_below (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (htype : program.type ≠ ET_DYN) (bound : Nat)
    (hb : ∀ segment ∈ program.loads.map (·.shift 0), segment.fileRegionEnd ≤ bound) {a : Nat}
    {b : UInt8} (h : LoadsHold program a b (program.loads.map (·.shift 0)) = true) :
    ∃ f n, ByteHeld (Loader.image program input launch choice none) f n a b ∧
      f + n ≤ bound / BackingStore.pageSize := by
  have shifted : ∀ img, program.loads.foldl (fun s segment => mapSegment program s
      (segment.shift (bias program choice))) img =
      (program.loads.map (·.shift 0)).foldl (mapSegment program) img := by
    intro img
    rw [bias_eq_zero htype, List.foldl_map]
  obtain ⟨f, n, held, below⟩ := byteHeld_foldl_below program (mapSegment program) (fun _ _ => rfl)
    bound _ (stackImage program input launch choice) hb h
  rw [← shifted] at held
  rw [image_eq_stack program input launch choice]
  exact ⟨f, n, held, below⟩

theorem mapFresh_backing_injective (img : Loader.Image) (start pages : Nat)
    (permissions : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (growsDown : Bool)
    (allocated : ∀ (P bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp → bp < img.backing.nextPage)
    (unique : ∀ (P Q bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp →
      (img.space.pages[Q]?).bind (·.backing) = some bp → P = Q) :
    ∀ (P Q bp : Nat), ((mapFresh img start pages permissions runs kind growsDown).space.pages[P]?).bind (·.backing) = some bp →
      ((mapFresh img start pages permissions runs kind growsDown).space.pages[Q]?).bind (·.backing) = some bp → P = Q := by
  rw [mapFresh_space]
  exact mapPages_backing_injective img.space _ _ _ _ _ _ allocated unique

theorem mapSegment_backing_injective (program : Executable) (img : Loader.Image)
    (segment : LoadSegment)
    (allocated : ∀ (P bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp → bp < img.backing.nextPage)
    (unique : ∀ (P Q bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp →
      (img.space.pages[Q]?).bind (·.backing) = some bp → P = Q) :
    ∀ (P Q bp : Nat), ((mapSegment program img segment).space.pages[P]?).bind (·.backing) = some bp →
      ((mapSegment program img segment).space.pages[Q]?).bind (·.backing) = some bp → P = Q := by
  have af : ∀ (P bp : Nat), ((mapFile program img segment).space.pages[P]?).bind (·.backing) = some bp →
      bp < (mapFile program img segment).backing.nextPage := by
    rw [mapFile_eq]
    split
    · exact mapFresh_backing_allocated _ _ _ _ _ _ _ allocated
    · exact allocated
  have uf : ∀ (P Q bp : Nat), ((mapFile program img segment).space.pages[P]?).bind (·.backing) = some bp →
      ((mapFile program img segment).space.pages[Q]?).bind (·.backing) = some bp → P = Q := by
    rw [mapFile_eq]
    split
    · exact mapFresh_backing_injective _ _ _ _ _ _ _ allocated unique
    · exact unique
  unfold mapSegment mapBss
  split
  · exact mapFresh_backing_injective _ _ _ _ _ _ _ af uf
  · exact uf

theorem image_page_backing_injective (program : Executable) (input : Input)
    (launch : Launch) (choice : Choice) :
    ∀ (P Q bp : Nat), ((Loader.image program input launch choice none).space.pages[P]?).bind (·.backing) = some bp →
      ((Loader.image program input launch choice none).space.pages[Q]?).bind (·.backing) = some bp → P = Q := by
  have allocated : ∀ (P bp : Nat), ((stackImage program input launch choice).space.pages[P]?).bind (·.backing) = some bp →
      bp < (stackImage program input launch choice).backing.nextPage := by
    unfold stackImage
    apply mapFresh_backing_allocated
    intro P bp h
    change (none : Option Nat) = some bp at h
    cases h
  have unique : ∀ (P Q bp : Nat), ((stackImage program input launch choice).space.pages[P]?).bind (·.backing) = some bp →
      ((stackImage program input launch choice).space.pages[Q]?).bind (·.backing) = some bp → P = Q := by
    unfold stackImage
    apply mapFresh_backing_injective
    · intro P bp h
      change (none : Option Nat) = some bp at h
      cases h
    · intro P Q bp h
      change (none : Option Nat) = some bp at h
      cases h
  have fold : ∀ (segments : List LoadSegment) (img : Loader.Image),
      (∀ (P bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp → bp < img.backing.nextPage) →
      (∀ (P Q bp : Nat), (img.space.pages[P]?).bind (·.backing) = some bp →
        (img.space.pages[Q]?).bind (·.backing) = some bp → P = Q) →
      ∀ (P Q bp : Nat), ((segments.foldl (mapSegment program) img).space.pages[P]?).bind (·.backing) = some bp →
        ((segments.foldl (mapSegment program) img).space.pages[Q]?).bind (·.backing) = some bp → P = Q := by
    intro segments
    induction segments with
    | nil => intro img _ hu; exact hu
    | cons seg rest ih =>
      intro img ha hu
      exact ih (mapSegment program img seg) (mapSegment_backing_allocated program img seg ha)
        (mapSegment_backing_injective program img seg ha hu)
  rw [image_eq_stack]
  change ∀ (P Q bp : Nat), ((program.loads.foldl (fun img segment => mapSegment program img
    (segment.shift (bias program choice))) (stackImage program input launch choice)).space.pages[P]?).bind (·.backing) = some bp →
    ((program.loads.foldl (fun img segment => mapSegment program img
    (segment.shift (bias program choice))) (stackImage program input launch choice)).space.pages[Q]?).bind (·.backing) = some bp → P = Q
  have result := fold (program.loads.map (fun segment => segment.shift (bias program choice)))
    (stackImage program input launch choice) allocated unique
  simpa only [List.foldl_map] using result

theorem image_inherited_backing (program : Executable) (input : Input)
    (launch : Launch) (choice : Choice) :
    launch.inherited.backing.nextPage ≤ (Loader.image program input launch choice none).backing.nextPage ∧
    ∀ (P bp : Nat), bp < launch.inherited.backing.nextPage →
      ((Loader.image program input launch choice none).space.pages[P]?).bind (·.backing) ≠ some bp := by
  have stackNext : launch.inherited.backing.nextPage ≤
      (stackImage program input launch choice).backing.nextPage := by
    unfold stackImage
    rw [mapFresh_nextPage]
    exact Nat.le_add_right _ _
  have stackLow (P bp : Nat) (low : bp < launch.inherited.backing.nextPage) :
      ((stackImage program input launch choice).space.pages[P]?).bind (·.backing) ≠ some bp := by
    unfold stackImage
    intro found
    have absent := mapFresh_low_backing _ _ _ _ _ _ _ P bp low found
    change (none : Option Nat) = some bp at absent
    cases absent
  have foldNext (segments : List LoadSegment) (img : Loader.Image) :
      img.backing.nextPage ≤ (segments.foldl (mapSegment program) img).backing.nextPage := by
    induction segments generalizing img with
    | nil => exact Nat.le_refl _
    | cons segment rest ih =>
      exact Nat.le_trans (mapSegment_nextPage_le program img segment) (ih _)
  rw [image_eq_stack]
  constructor
  · change launch.inherited.backing.nextPage ≤
      (program.loads.foldl (fun img segment => mapSegment program img
        (segment.shift (bias program choice))) (stackImage program input launch choice)).backing.nextPage
    have step := foldNext (program.loads.map (fun segment => segment.shift (bias program choice)))
      (stackImage program input launch choice)
    exact Nat.le_trans stackNext (by simpa only [List.foldl_map] using step)
  · intro P bp low found
    change ((program.loads.foldl (fun img segment => mapSegment program img
      (segment.shift (bias program choice))) (stackImage program input launch choice)).space.pages[P]?).bind
      (·.backing) = some bp at found
    have old := foldl_low_backing program
      (program.loads.map (fun segment => segment.shift (bias program choice)))
      (stackImage program input launch choice) P bp (Nat.lt_of_lt_of_le low stackNext)
      (by simpa only [List.foldl_map] using found)
    exact stackLow P bp low old

end

end LinuxUserProofs.VM
