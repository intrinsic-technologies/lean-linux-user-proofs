import LinuxUserProofs.VM.LoadStack
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.VM.Launch
import X86Proofs.Program.ReadWrite.Bytes

namespace LinuxUserProofs.VM

set_option backward.isDefEq.lazyWhnfCore false

open LinuxUser LinuxUser.Loader LinuxUserProofs X86Proofs

theorem read_mapSegment_below (program : Executable) (img : Loader.Image)
    (segment : LoadSegment) (bp off : Nat) (hoff : off < BackingStore.pageSize)
    (hbp : bp < img.backing.nextPage) :
    (mapSegment program img segment).backing.read bp off = img.backing.read bp off := by
  have hfile : (mapFile program img segment).backing.read bp off = img.backing.read bp off := by
    rw [mapFile_eq]
    split
    · exact read_mapFresh_below _ _ _ _ _ _ _ _ _ hoff hbp
    · rfl
  have hbound : img.backing.nextPage ≤ (mapFile program img segment).backing.nextPage := by
    rw [mapFile_eq]
    split
    · rw [mapFresh_nextPage]
      exact Nat.le_add_right _ _
    · exact Nat.le_refl _
  unfold mapSegment mapBss
  split
  · rw [read_mapFresh_below _ _ _ _ _ _ _ _ _ hoff (Nat.lt_of_lt_of_le hbp hbound)]
    exact hfile
  · exact hfile

theorem read_foldl_below (program : Executable) (segments : List LoadSegment)
    (img : Loader.Image) (bp off : Nat) (hoff : off < BackingStore.pageSize)
    (hbp : bp < img.backing.nextPage) :
    (segments.foldl (mapSegment program) img).backing.read bp off = img.backing.read bp off := by
  induction segments generalizing img with
  | nil => rfl
  | cons segment later ih =>
    rw [List.foldl_cons, ih _ (Nat.lt_of_lt_of_le hbp (mapSegment_nextPage_le program img segment)),
      read_mapSegment_below program img segment bp off hoff hbp]

theorem image_stack_read (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (bp off : Nat) (hoff : off < BackingStore.pageSize)
    (hbp : bp < (stackImage program input launch choice).backing.nextPage) :
    (Loader.image program input launch choice none).backing.read bp off =
      (stackImage program input launch choice).backing.read bp off := by
  rw [image_eq_stack]
  have h := read_foldl_below program
    (program.loads.map fun segment => segment.shift (bias program choice))
    (stackImage program input launch choice) bp off hoff hbp
  rw [List.foldl_map] at h
  exact h

theorem word_getD (value i : Nat) (hi : i < 8) :
    (word value).getD i 0 = storedByte (BitVec.ofNat 64 value) i := by
  simp only [word, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply UInt8.toNat_inj.mp <;>
    simp only [storedByte, BitVec.toNat_ofNat, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow,
      Nat.reduceMul, Nat.reducePow] <;> omega

theorem stackImage_page (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (P : Nat)
    (hlo : (layout program input launch choice).bottom / pageSize ≤ P)
    (hhi : P < (layout program input launch choice).bottom / pageSize +
      (stackRegion program input launch choice).pageCount) :
    (stackImage program input launch choice).space.pages[P]? =
      some { backing := some (launch.inherited.backing.nextPage +
        (P - (layout program input launch choice).bottom / pageSize)) } := by
  rw [stackImage, mapFresh_space]
  unfold AddressSpace.mapPages
  have hc : ((layout program input launch choice).top -
      (layout program input launch choice).bottom) / pageSize ≠ 0 := by
    change _ < _ + ((layout program input launch choice).top -
      (layout program input launch choice).bottom) / pageSize at hhi
    omega
  rw [mapRegion_pages _ _ _ _ hc]
  apply ite_eq_left
  exact ⟨hlo, hhi⟩

theorem image_stack_location (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (a : Nat)
    (hlo : (layout program input launch choice).bottom ≤ a)
    (hhi : a < (layout program input launch choice).top) :
    Memory.location (Loader.image program input launch choice none).space a =
      some (launch.inherited.backing.nextPage +
        (a / BackingStore.pageSize - (layout program input launch choice).bottom / pageSize),
        a % BackingStore.pageSize) := by
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hp := pageHeld_image_stack program input launch choice hpossible hfail
    (a / BackingStore.pageSize)
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
  have hp0 := stackImage_page program input launch choice (a / BackingStore.pageSize) hp.2.1 hp.2.2.1
  have hpf : (Loader.image program input launch choice none).space.pages[a / BackingStore.pageSize]? = _ :=
    (image_stack_page_eq program input launch choice hpossible hfail _ hp.2.1
      (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)).trans hp0
  have hm := mapping?_of_owns hp.1 hp.2.1 hp.2.2.1 hpf
  have hm' : (Loader.image program input launch choice none).space.mappingAt? a = _ := hm
  exact Memory.location_of_mapping _ _ _ _ hm' rfl

theorem image_stack_byte (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (a : Nat)
    (hlo : (layout program input launch choice).bottom ≤ a)
    (hhi : a < (layout program input launch choice).top) :
    Memory.byte (Loader.image program input launch choice none).space
      (Loader.image program input launch choice none).backing a =
      (stackImage program input launch choice).backing.read
        (launch.inherited.backing.nextPage +
          (a / BackingStore.pageSize - (layout program input launch choice).bottom / pageSize))
        (a % BackingStore.pageSize) := by
  have hloc := image_stack_location program input launch choice hpossible hfail a hlo hhi
  unfold Memory.byte
  rw [hloc]
  apply image_stack_read program input launch choice _ _ (Nat.mod_lt _ (by decide))
  apply stack_backing_lt program input launch choice hpossible hfail a _ hlo hhi
  rw [location_eq_backingPage] at hloc
  obtain ⟨bp, hp, he⟩ := Option.map_eq_some_iff.mp hloc
  have he' := congrArg Prod.fst he
  change bp = launch.inherited.backing.nextPage +
    (a / BackingStore.pageSize - (layout program input launch choice).bottom / pageSize) at he'
  rw [← he']
  exact hp

theorem readRegion_coordinate (first bottom a : Nat) (hmod : bottom % 4096 = 0)
    (hle : bottom ≤ a) :
    (first + (a / 4096 - bottom / 4096)) * 4096 + a % 4096 = first * 4096 + a - bottom := by
  rw [Nat.add_mul]
  omega

theorem readRegion_index (first bottom rsp a : Nat) (hbottom : bottom ≤ rsp) (hle : rsp ≤ a) :
    first * 4096 + a - bottom - (first * 4096 + (rsp - bottom)) = a - rsp := by
  omega

theorem readRegion_bounds (first bottom rsp a len : Nat) (hbottom : bottom ≤ rsp)
    (hle : rsp ≤ a) (hi : a - rsp < len) :
    first * 4096 + (rsp - bottom) ≤ first * 4096 + a - bottom ∧
      first * 4096 + a - bottom < first * 4096 + (rsp - bottom) + len := by
  omega

theorem stackImage_table_read (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program) (a : Nat)
    (hbottom : (layout program input launch choice).bottom ≤
      (layout program input launch choice).stackPointer)
    (hlo : (layout program input launch choice).stackPointer ≤ a)
    (hindex : a - (layout program input launch choice).stackPointer <
      ((layout program input launch choice).table.flatMap word).length) :
    (stackImage program input launch choice).backing.read
        (launch.inherited.backing.nextPage +
          (a / BackingStore.pageSize - (layout program input launch choice).bottom / pageSize))
        (a % BackingStore.pageSize) =
      ((layout program input launch choice).table.flatMap word).getD
        (a - (layout program input launch choice).stackPointer) 0 := by
  have hb := layout_bottom_mod program input launch choice hpossible
  have hba : (layout program input launch choice).bottom ≤ a := Nat.le_trans hbottom hlo
  have hcoord := readRegion_coordinate launch.inherited.backing.nextPage
    (layout program input launch choice).bottom a hb hba
  have hwithin := readRegion_bounds launch.inherited.backing.nextPage
    (layout program input launch choice).bottom (layout program input launch choice).stackPointer
    a _ hbottom hlo hindex
  have hwithin' : launch.inherited.backing.nextPage * BackingStore.pageSize +
      ((layout program input launch choice).stackPointer - (layout program input launch choice).bottom) ≤
      (launch.inherited.backing.nextPage +
        (a / BackingStore.pageSize - (layout program input launch choice).bottom / pageSize)) *
          BackingStore.pageSize + a % BackingStore.pageSize ∧
      (launch.inherited.backing.nextPage +
        (a / BackingStore.pageSize - (layout program input launch choice).bottom / pageSize)) *
          BackingStore.pageSize + a % BackingStore.pageSize <
      launch.inherited.backing.nextPage * BackingStore.pageSize +
        ((layout program input launch choice).stackPointer - (layout program input launch choice).bottom) +
        ((layout program input launch choice).table.flatMap word).length := by
    simpa only [Loader.pageSize, BackingStore.pageSize, hcoord] using hwithin
  unfold stackImage mapFresh
  dsimp only [BackingStore.allocate]
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [read_writeRegion _ _ _ _ _ _ (Nat.mod_lt _ (by decide)), ite_eq_left hwithin']
  apply congrArg (fun index => ((layout program input launch choice).table.flatMap word).getD index 0)
  exact (congrArg (fun index => index -
    (launch.inherited.backing.nextPage * 4096 +
      ((layout program input launch choice).stackPointer - (layout program input launch choice).bottom)))
        hcoord).trans (readRegion_index launch.inherited.backing.nextPage
          (layout program input launch choice).bottom (layout program input launch choice).stackPointer
          a hbottom hlo)

theorem placeDown_length (top : Nat) (strings : List (List UInt8)) :
    (placeDown top strings).1.length = strings.length := by
  induction strings with
  | nil => rfl
  | cons string later ih =>
    change ((placeDown top later).1.length + 1) = later.length + 1
    rw [ih]

theorem word_length (value : Nat) : (word value).length = 8 := by
  simp only [word, List.length_map, List.length_range]

theorem flatMap_word_length (words : List Nat) : (words.flatMap word).length = words.length * 8 := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    simp only [List.flatMap_cons, List.length_append, word_length, ih, List.length_cons]
    omega

theorem layout_table_end_le (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) :
    (layout program input launch choice).stackPointer +
      ((layout program input launch choice).table.flatMap word).length ≤ choice.stackTop := by
  have hlow := layout_stackPointer_lower program input launch choice hpossible hfail
  have htop := hpossible.stackBelow
  have hrange := hpossible.stackRange
  have hlen : (layout program input launch choice).table.length =
      (layout program input launch choice).arguments.length + input.envp.length + 47 := by
    simp only [layout, List.length_append, List.length_cons, List.length_nil, placeDown_length,
      auxv, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    omega
  have heq : (layout program input launch choice).stackPointer =
      ((layout program input launch choice).random -
        8 * (layout program input launch choice).table.length) / 16 * 16 := by
    rw [hlen]
    simp only [layout, auxv, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil]
    omega
  have hrandom : (layout program input launch choice).random ≤ choice.stackTop := by
    have he := placeDown_low_le (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp
    have ha := placeDown_low_le
      (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2
      (if input.argv.isEmpty then [[]] else input.argv)
    simp only [layout]
    omega
  rw [flatMap_word_length]
  simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
    BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
  omega

theorem table_byte_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (i : Nat) (hi : i < ((layout program input launch choice).table.flatMap word).length) :
    memByte s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 i) =
      ((layout program input launch choice).table.flatMap word).getD i 0 := by
  have hs := load_ok_eq_build hload static
  have hfail := (load_ok hload static).1
  have hend := layout_table_end_le program input launch choice hpossible hfail
  have hsp : (Machine.ThreadContext.capture s).get .rsp =
      BitVec.ofNat 64 (layout program input launch choice).stackPointer := by
    rw [hs, build_capture]
    rfl
  have htop := hpossible.stackBelow
  have hbelow : choice.stackTop < Memory.userLimit := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      Memory.userLimit, BackingStore.pageSize] at htop ⊢
    omega
  have haddr : ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 i).toNat =
      (layout program input launch choice).stackPointer + i := by
    rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold Memory.userLimit at hbelow
    rw [Nat.mod_eq_of_lt (a := (layout program input launch choice).stackPointer) (by omega),
      Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcur : s.external.currentSpace? = some (Loader.image program input launch choice none).space := by
    obtain ⟨task, htask, _, hspace, _⟩ := build_task program input launch choice tid none
    rw [hs]
    simp only [KernelData.currentSpace?, KernelData.currentTask?, build_current, Option.bind_some,
      htask, hspace, build_space]
  rw [memByte_kernel _ _ (by rw [haddr]; omega), haddr]
  simp only [Memory.space, hcur, Option.getD_some]
  have hbacking := build_backing Machine.Profile.platform program input launch choice tid
  rw [← hs] at hbacking
  rw [hbacking]
  rw [image_stack_byte program input launch choice hpossible hfail
      ((layout program input launch choice).stackPointer + i)
      (Nat.le_trans (layout_bottom_le program input launch choice).2.1 (Nat.le_add_right _ _))
      (by change (layout program input launch choice).stackPointer + i < choice.stackTop; omega)]
  rw [stackImage_table_read program input launch choice hpossible
      ((layout program input launch choice).stackPointer + i)
      (layout_bottom_le program input launch choice).2.1 (Nat.le_add_right _ _) (by simpa using hi)]
  rw [Nat.add_sub_cancel_left]

theorem flatMap_word_getD (words : List Nat) (j i : Nat) (hj : j < words.length) (hi : i < 8) :
    (words.flatMap word).getD (8 * j + i) 0 = (word (words.getD j 0)).getD i 0 := by
  induction words generalizing j with
  | nil => contradiction
  | cons value later ih =>
    cases j with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show i < (word value).length by rw [word_length]; exact hi)]
    | succ j =>
      simp only [List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show (word value).length ≤ 8 * (j + 1) + i by rw [word_length]; omega)]
      have hindex : 8 * (j + 1) + i - (word value).length = 8 * j + i := by rw [word_length]; omega
      rw [hindex]
      exact ih j (by simp only [List.length_cons] at hj; omega)

theorem table_word_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (j : Nat) (hj : j < (layout program input launch choice).table.length) :
    memLoad s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * j)) 64 =
      BitVec.ofNat 64 ((layout program input launch choice).table.getD j 0) := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  have hi' : i < 8 := hi
  have haddr : ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * j)) +
      BitVec.ofNat 64 i = (Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * j + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [haddr, table_byte_of_load program input launch choice tid s hpossible hload static _
      (by rw [flatMap_word_length]; omega), flatMap_word_getD _ j i hj hi', word_getD _ i hi']

theorem table_readable_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (i length : Nat)
    (hi : i + length ≤ ((layout program input launch choice).table.flatMap word).length) :
    Readable s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 i) length := by
  have hs := load_ok_eq_build hload static
  have hfail := (load_ok hload static).1
  have hend := layout_table_end_le program input launch choice hpossible hfail
  have hsp : (Machine.ThreadContext.capture s).get .rsp =
      BitVec.ofNat 64 (layout program input launch choice).stackPointer := by
    rw [hs, build_capture]
    rfl
  have hbelow : choice.stackTop < Memory.userLimit := by
    have htop := hpossible.stackBelow
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      Memory.userLimit, BackingStore.pageSize] at htop ⊢
    omega
  have haddr : ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 i).toNat =
      (layout program input launch choice).stackPointer + i := by
    rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold Memory.userLimit at hbelow
    rw [Nat.mod_eq_of_lt (a := (layout program input launch choice).stackPointer) (by omega),
      Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcur : s.external.currentSpace? = some (Loader.image program input launch choice none).space := by
    obtain ⟨task, htask, _, hspace, _⟩ := build_task program input launch choice tid none
    rw [hs]
    simp only [KernelData.currentSpace?, KernelData.currentTask?, build_current, Option.bind_some,
      htask, hspace, build_space]
  refine ⟨by rw [haddr]; omega, ?_⟩
  intro k hk
  rw [haddr]
  have hnlo : (layout program input launch choice).bottom ≤
      (layout program input launch choice).stackPointer + i + k :=
    Nat.le_trans (layout_bottom_le program input launch choice).2.1 (by omega)
  have hnhi : (layout program input launch choice).stackPointer + i + k <
      (layout program input launch choice).top := by change _ < choice.stackTop; omega
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hp := pageHeld_image_stack program input launch choice hpossible hfail
    (((layout program input launch choice).stackPointer + i + k) / BackingStore.pageSize)
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
    (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
  obtain ⟨hown, hplo, hphi, data, bp, hget, hback, _⟩ := hp
  have hm := mapping?_of_owns hown hplo hphi hget
  refine ⟨(stackRegion program input launch choice).mapping
    (((layout program input launch choice).stackPointer + i + k) / BackingStore.pageSize -
      (layout program input launch choice).bottom / pageSize) data, ?_, ?_⟩
  · simpa only [Memory.space, hcur, Option.getD_some, AddressSpace.mappingAt?] using hm
  · simp only [Machine.Platform.access, AddressSpace.Region.mapping, stackRegion,
      AddressSpace.Mapping.pagePermissions, hback, AddressSpace.BackingKind.advance,
      AddressSpace.Permissions.allows, Bool.true_or]

theorem table_words_loadedWith {α : Type} [Elf.ByteSource α] {file : α} {input : Input}
    {launch : Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid)
    (hstatic : ∀ program, LinuxUserPrelude.readExecutable file = .ok program →
      program.interpreterHeader = none) :
    ∃ program choice, LinuxUserPrelude.readExecutable file = .ok program ∧
      choice.Possible program ∧
      ∀ j < (layout program input launch choice).table.length,
        Readable s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * j)) 8 ∧
        memLoad s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * j)) 64 =
          BitVec.ofNat 64 ((layout program input launch choice).table.getD j 0) := by
  obtain ⟨program, choice, hread, hpossible, hload⟩ := h
  have static := hstatic program hread
  refine ⟨program, choice, hread, hpossible, fun j hj => ⟨?_, ?_⟩⟩
  · apply table_readable_of_load program input launch choice tid s hpossible hload static
    rw [flatMap_word_length]
    omega
  · exact table_word_of_load program input launch choice tid s hpossible hload static j hj

theorem layout_arguments_length (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) : (layout program input launch choice).arguments.length = max 1 input.argv.length := by
  change (if input.argv.isEmpty then [[]] else input.argv).length = _
  cases input.argv <;> simp

theorem placeDown_address_bounds (top : Nat) (strings : List (List UInt8)) :
    ∀ a ∈ (placeDown top strings).1, (placeDown top strings).2 ≤ a ∧ a ≤ top := by
  induction strings with
  | nil => simp [placeDown]
  | cons string later ih =>
    intro a ha
    change a ∈ ((placeDown top later).2 - (string.length + 1)) :: (placeDown top later).1 at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨Nat.le_refl _, Nat.le_trans (Nat.sub_le _ _) (placeDown_low_le top later)⟩
    · obtain ⟨hlo, hhi⟩ := ih a ha
      exact ⟨Nat.le_trans (Nat.sub_le _ _) hlo, hhi⟩

theorem layout_stackPointer_le_low (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) : (layout program input launch choice).stackPointer ≤
      (layout program input launch choice).low := by
  simp only [layout]
  omega

theorem layout_envp_bounds (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (i : Nat) (hi : i < input.envp.length) :
    (layout program input launch choice).stackPointer ≤
      (layout program input launch choice).envp.getD i 0 ∧
      (layout program input launch choice).envp.getD i 0 ≤ choice.stackTop := by
  have hlen : (layout program input launch choice).envp.length = input.envp.length := by
    exact placeDown_length _ input.envp
  have hi' : i < (layout program input launch choice).envp.length := by omega
  have hs := List.getElem?_eq_getElem (l := (layout program input launch choice).envp) hi'
  have hget : (layout program input launch choice).envp.getD i 0 ∈
      (layout program input launch choice).envp := by
    simpa only [List.getD_eq_getElem?_getD, hs, Option.getD_some] using List.mem_of_getElem? hs
  have hb := placeDown_address_bounds (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp
    _ hget
  have ha := placeDown_low_le
    (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2
    (layout program input launch choice).arguments
  have hsp := layout_stackPointer_le_low program input launch choice
  refine ⟨Nat.le_trans hsp (Nat.le_trans ha hb.1), ?_⟩
  exact Nat.le_trans hb.2 (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))

theorem table_env_index (args env aux : List Nat) (argc i : Nat)
    (hargc : args.length = argc) (hi : i ≤ env.length) :
    ([argc] ++ args ++ [0] ++ env ++ [0] ++ aux).getD (argc + 2 + i) 0 =
      if i < env.length then env.getD i 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_cons, List.length_nil, hargc]
  have htotal : argc + 2 + i < 1 + argc + 1 + env.length + 1 := by omega
  have hprefix : ¬ argc + 2 + i < 1 + argc + 1 := by omega
  have hindex : argc + 2 + i - (1 + argc + 1) = i := by omega
  simp only [htotal, hprefix, hindex, ↓reduceIte]
  by_cases hlt : i < env.length
  · simp only [hlt, ↓reduceIte]
    rw [ite_eq_left (by omega)]
  · have heq : i = env.length := by omega
    subst i
    simp only [Nat.zero_add]
    have hzero : argc + 2 + env.length - (1 + argc + 1 + env.length) = 0 := by omega
    simp only [hzero, List.getElem?_cons_zero]
    split <;> first | rfl | omega

theorem environment_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (i : Nat) (hi : i ≤ input.envp.length) :
    Readable s.external ((Machine.ThreadContext.capture s).get .rsp +
      BitVec.ofNat 64 (8 * (max 1 input.argv.length + 2 + i))) 8 ∧
    (memLoad s.external ((Machine.ThreadContext.capture s).get .rsp +
      BitVec.ofNat 64 (8 * (max 1 input.argv.length + 2 + i))) 64 = 0 ↔ i = input.envp.length) := by
  have hargc := layout_arguments_length program input launch choice
  have hargv : (layout program input launch choice).argv.length =
      (layout program input launch choice).arguments.length := placeDown_length _ _
  have henv : (layout program input launch choice).envp.length = input.envp.length := placeDown_length _ _
  have hj : (layout program input launch choice).arguments.length + 2 + i <
      (layout program input launch choice).table.length := by
    change _ < ([(layout program input launch choice).arguments.length] ++
      (layout program input launch choice).argv ++ [0] ++
      (layout program input launch choice).envp ++ [0] ++ _ : List Nat).length
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hr := table_readable_of_load program input launch choice tid s hpossible hload static
    (8 * ((layout program input launch choice).arguments.length + 2 + i)) 8
    (by rw [flatMap_word_length]; omega)
  have hv := table_word_of_load program input launch choice tid s hpossible hload static _ hj
  have heq := table_env_index (layout program input launch choice).argv
    (layout program input launch choice).envp
    (((auxv program launch (bias program choice) (layout program input launch choice).random
      (layout program input launch choice).execfn (layout program input launch choice).platform
      (if program.interpreterHeader.isSome then choice.interpreterBias.getD 0 else 0)).flatMap
        fun (type, value) => [type, value]) ++ [AT_NULL, 0])
    (layout program input launch choice).arguments.length i hargv (by omega)
  change (layout program input launch choice).table.getD _ 0 = _ at heq
  rw [heq, henv, hargc] at hv
  rw [hargc] at hr
  refine ⟨hr, ?_⟩
  rw [hv]
  by_cases hlt : i < input.envp.length
  · rw [ite_eq_left hlt]
    have hb := layout_envp_bounds program input launch choice i hlt
    have hlow := layout_stackPointer_lower program input launch choice hpossible (load_ok hload static).1
    have htop := hpossible.stackBelow
    have hrange := hpossible.stackRange
    have hbound : (layout program input launch choice).envp.getD i 0 < 2 ^ 64 := by
      simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
        BackingStore.pageSize] at htop
      omega
    have hpos : 0 < (layout program input launch choice).envp.getD i 0 := by
      simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
        BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
      omega
    constructor
    · intro hz
      have hnat := congrArg BitVec.toNat hz
      change ((layout program input launch choice).envp.getD i 0) % 2 ^ 64 = 0 at hnat
      rw [Nat.mod_eq_of_lt hbound] at hnat
      omega
    · intro he
      omega
  · rw [ite_eq_right hlt]
    have he : i = input.envp.length := by omega
    simp [he]

theorem environment_loadedWith {α : Type} [Elf.ByteSource α] {file : α} {input : Input}
    {launch : Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid)
    (hstatic : ∀ program, LinuxUserPrelude.readExecutable file = .ok program →
      program.interpreterHeader = none)
    (i : Nat) (hi : i ≤ input.envp.length) :
    Readable s.external ((Machine.ThreadContext.capture s).get .rsp +
      BitVec.ofNat 64 (8 * (max 1 input.argv.length + 2 + i))) 8 ∧
    (memLoad s.external ((Machine.ThreadContext.capture s).get .rsp +
      BitVec.ofNat 64 (8 * (max 1 input.argv.length + 2 + i))) 64 = 0 ↔ i = input.envp.length) := by
  obtain ⟨program, choice, hread, hpossible, hload⟩ := h
  have static := hstatic program hread
  exact environment_of_load program input launch choice tid s hpossible hload static i hi

theorem storedByte_ofNat32 (value i : Nat) (hi : i < 4) :
    storedByte (BitVec.ofNat 64 value) i = storedByte (BitVec.ofNat 32 value) i := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> apply UInt8.toNat_inj.mp <;>
    simp only [storedByte, BitVec.toNat_ofNat, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow,
      Nat.reduceMul, Nat.reducePow] <;> omega

theorem argc32_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none) :
    Readable s.external ((Machine.ThreadContext.capture s).get .rsp) 4 ∧
      memLoad s.external ((Machine.ThreadContext.capture s).get .rsp) 32 =
        BitVec.ofNat 32 (max 1 input.argv.length) := by
  have hlen : 0 < (layout program input launch choice).table.length := by
    change 0 < ([(layout program input launch choice).arguments.length] ++ _ : List Nat).length
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hzero : (Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 0 =
      (Machine.ThreadContext.capture s).get .rsp := by
    apply BitVec.eq_of_toNat_eq
    change (((Machine.ThreadContext.capture s).get .rsp).toNat + 0) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt ((Machine.ThreadContext.capture s).get .rsp).isLt
  have hr := table_readable_of_load program input launch choice tid s hpossible hload static 0 4
    (by rw [flatMap_word_length]; omega)
  rw [hzero] at hr
  refine ⟨hr, ?_⟩
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  have hi' : i < 4 := hi
  rw [table_byte_of_load program input launch choice tid s hpossible hload static i
    (by rw [flatMap_word_length]; omega)]
  have hb := flatMap_word_getD (layout program input launch choice).table 0 i hlen (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at hb
  rw [hb, word_getD _ _ (by omega), storedByte_ofNat32 _ _ hi']
  have hfirst : (layout program input launch choice).table.getD 0 0 =
      (layout program input launch choice).arguments.length := rfl
  rw [hfirst, layout_arguments_length]

theorem argument_count_bound (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hfail : Loader.failure program input launch choice none = none) :
    max 1 input.argv.length < 2 ^ 31 := by
  have early := launchFailure_of_failure hfail
  unfold Layout.launchFailure at early
  have hargs := List.findSome?_eq_none_iff.mp early
    (failsIf ((layout program input launch choice).limit ≤
        (layout program input launch choice).pointers ∨
      (layout program input launch choice).limit - (layout program input launch choice).pointers <
        (layout program input launch choice).top - 8 - (layout program input launch choice).low)
      (.refused Syscalls.Errno.E2BIG.val "the strings exceed the argument limit (bprm_stack_limits)"))
    (by simp)
  simp only [id_eq] at hargs
  have hargs' : (layout program input launch choice).pointers < (layout program input launch choice).limit := by
    unfold failsIf at hargs
    split at hargs
    · contradiction
    · rename_i hc
      simp only [Bool.not_eq_true, decide_eq_false_iff_not, not_or] at hc
      omega
  have hlimit : (layout program input launch choice).limit ≤ 6291456 := by
    change argumentLimit launch.stackLimit ≤ _
    simp only [argumentLimit, stackLimitDefault, argMax]
    omega
  change argumentPointerBytes input.argv.length input.envp.length < _ at hargs'
  simp only [argumentPointerBytes] at hargs'
  omega

theorem argc32_loadedWith {α : Type} [Elf.ByteSource α] {file : α} {input : Input}
    {launch : Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid)
    (hstatic : ∀ program, LinuxUserPrelude.readExecutable file = .ok program →
      program.interpreterHeader = none) :
    max 1 input.argv.length < 2 ^ 31 ∧
      Readable s.external ((Machine.ThreadContext.capture s).get .rsp) 4 ∧
      memLoad s.external ((Machine.ThreadContext.capture s).get .rsp) 32 =
        BitVec.ofNat 32 (max 1 input.argv.length) := by
  obtain ⟨program, choice, hread, hpossible, hload⟩ := h
  have static := hstatic program hread
  exact ⟨argument_count_bound program input launch choice (load_ok hload static).1,
    argc32_of_load program input launch choice tid s hpossible hload static⟩

theorem table_argv0_index (argc : Nat) (args env aux : List Nat) (hpos : 0 < args.length) :
    ([argc] ++ args ++ [0] ++ env ++ [0] ++ aux).getD 1 0 = args.getD 0 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_cons, List.length_nil]
  simp only [show 1 < 0 + 1 + args.length + (0 + 1) + env.length + (0 + 1) by omega,
    show 1 < 0 + 1 + args.length + (0 + 1) + env.length by omega,
    show 1 < 0 + 1 + args.length + (0 + 1) by omega,
    show 1 < 0 + 1 + args.length by omega, ↓reduceIte]
  rfl

theorem argv0_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none) :
    Readable s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 8) 8 ∧
      memLoad s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 8) 64 =
        BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) ∧
      BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) ≠ 0 := by
  have hargc := layout_arguments_length program input launch choice
  have hargv : (layout program input launch choice).argv.length =
      (layout program input launch choice).arguments.length := placeDown_length _ _
  have hargvpos : 0 < (layout program input launch choice).argv.length := by omega
  have hj : 1 < (layout program input launch choice).table.length := by
    change 1 < ([(layout program input launch choice).arguments.length] ++
      (layout program input launch choice).argv ++ [0] ++
      (layout program input launch choice).envp ++ [0] ++ _ : List Nat).length
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hv := table_word_of_load program input launch choice tid s hpossible hload static 1 hj
  have hr := table_readable_of_load program input launch choice tid s hpossible hload static 8 8
    (by rw [flatMap_word_length]; omega)
  have hget := table_argv0_index (layout program input launch choice).arguments.length
    (layout program input launch choice).argv (layout program input launch choice).envp
    (((auxv program launch (bias program choice) (layout program input launch choice).random
      (layout program input launch choice).execfn (layout program input launch choice).platform
      (if program.interpreterHeader.isSome then choice.interpreterBias.getD 0 else 0)).flatMap
        fun (type, value) => [type, value]) ++ [AT_NULL, 0]) hargvpos
  change (layout program input launch choice).table.getD 1 0 = _ at hget
  rw [hget] at hv
  refine ⟨hr, hv, ?_⟩
  have hs := List.getElem?_eq_getElem (l := (layout program input launch choice).argv) hargvpos
  have hmem : (layout program input launch choice).argv.getD 0 0 ∈
      (layout program input launch choice).argv := by
    simpa only [List.getD_eq_getElem?_getD, hs, Option.getD_some] using List.mem_of_getElem? hs
  have hb := placeDown_address_bounds
    (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2
    (layout program input launch choice).arguments _ hmem
  have hb' : (layout program input launch choice).low ≤
      (layout program input launch choice).argv.getD 0 0 ∧
      (layout program input launch choice).argv.getD 0 0 ≤
      (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 := hb
  have hsp := layout_stackPointer_le_low program input launch choice
  have he := placeDown_low_le (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp
  have hlow := layout_stackPointer_lower program input launch choice hpossible (load_ok hload static).1
  have htop := hpossible.stackBelow
  have hrange := hpossible.stackRange
  have hbound : (layout program input launch choice).argv.getD 0 0 < 2 ^ 64 := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize] at htop
    omega
  have hpos : 0 < (layout program input launch choice).argv.getD 0 0 := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
    omega
  intro hz
  have hnat := congrArg BitVec.toNat hz
  change ((layout program input launch choice).argv.getD 0 0) % 2 ^ 64 = 0 at hnat
  rw [Nat.mod_eq_of_lt hbound] at hnat
  omega

theorem table_apart_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (j : Nat) (hj : j < (layout program input launch choice).table.length)
    (b : BitVec 64) (m : Nat)
    (hb : (layout program input launch choice).bottom ≤ b.toNat)
    (hbefore : b.toNat + m ≤ (layout program input launch choice).stackPointer) :
    Apart s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * j)) 8 b m := by
  have hs := load_ok_eq_build hload static
  have hfail := (load_ok hload static).1
  have hend := layout_table_end_le program input launch choice hpossible hfail
  rw [flatMap_word_length] at hend
  have hsp : (Machine.ThreadContext.capture s).get .rsp =
      BitVec.ofNat 64 (layout program input launch choice).stackPointer := by
    rw [hs, build_capture]
    rfl
  have hbelow : choice.stackTop < 2 ^ 64 := by
    have htop := hpossible.stackBelow
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize] at htop
    omega
  have hcur : s.external.currentSpace? = some (Loader.image program input launch choice none).space := by
    obtain ⟨task, htask, _, hspace, _⟩ := build_task program input launch choice tid none
    rw [hs]
    simp only [KernelData.currentSpace?, KernelData.currentTask?, build_current, Option.bind_some,
      htask, hspace, build_space]
  have hspace : Memory.space s.external = (Loader.image program input launch choice none).space := by
    simp only [Memory.space, hcur, Option.getD_some]
  intro i hi k hk cell hread hwrite
  have hreadAddr : (((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * j)) +
      BitVec.ofNat 64 i).toNat = (layout program input launch choice).stackPointer + 8 * j + i := by
    rw [hsp, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hwriteAddr : (b + BitVec.ofNat 64 k).toNat = b.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hspace, hreadAddr, image_stack_location program input launch choice hpossible hfail _
    (by have hbot := (layout_bottom_le program input launch choice).2.1; omega)
    (by change _ < choice.stackTop; omega), Option.some.injEq] at hread
  rw [hspace, hwriteAddr, image_stack_location program input launch choice hpossible hfail _
    (by omega) (by change _ < choice.stackTop; omega), Option.some.injEq] at hwrite
  have hpair := hread.trans hwrite.symm
  have hpage := congrArg Prod.fst hpair
  have hoff := congrArg Prod.snd hpair
  have hpage' := Nat.add_left_cancel hpage
  have hfread : (layout program input launch choice).bottom / pageSize ≤
      ((layout program input launch choice).stackPointer + 8 * j + i) / BackingStore.pageSize := by
    have hbot := (layout_bottom_le program input launch choice).2.1
    simp only [Loader.pageSize, BackingStore.pageSize]
    omega
  have hfwrite : (layout program input launch choice).bottom / pageSize ≤
      (b.toNat + k) / BackingStore.pageSize := by
    simp only [Loader.pageSize, BackingStore.pageSize]
    omega
  change ((_ / _) - _) = ((_ / _) - _) at hpage'
  change _ % BackingStore.pageSize = _ % BackingStore.pageSize at hoff
  have hpq : ((layout program input launch choice).stackPointer + 8 * j + i) / BackingStore.pageSize =
      (b.toNat + k) / BackingStore.pageSize := by omega
  have heq : (layout program input launch choice).stackPointer + 8 * j + i = b.toNat + k := by
    have ha := Nat.div_add_mod ((layout program input launch choice).stackPointer + 8 * j + i)
      BackingStore.pageSize
    have hb' := Nat.div_add_mod (b.toNat + k) BackingStore.pageSize
    rw [hpq, hoff] at ha
    exact ha.symm.trans hb'
  omega

theorem read_writeRegions_outside (first page off : Nat) (hoff : off < BackingStore.pageSize)
    (runs : List (Nat × List UInt8)) (store : BackingStore)
    (hapart : ∀ run ∈ runs, page * BackingStore.pageSize + off <
        first * BackingStore.pageSize + run.1 ∨
      first * BackingStore.pageSize + run.1 + run.2.length ≤ page * BackingStore.pageSize + off) :
    (runs.foldl (fun backing run => writeRegion backing first run.1 run.2) store).read page off =
      store.read page off := by
  induction runs generalizing store with
  | nil => rfl
  | cons run later ih =>
    rw [List.foldl_cons, ih _ (fun r hr => hapart r (List.mem_cons_of_mem _ hr)),
      read_writeRegion _ _ _ _ _ _ hoff, ite_eq_right]
    rcases hapart run List.mem_cons_self with h | h <;> omega

theorem layout_metadata_below_strings (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) :
    (layout program input launch choice).stackPointer +
        ((layout program input launch choice).table.flatMap word).length ≤
      (layout program input launch choice).random ∧
    (layout program input launch choice).random + choice.random.length ≤
      (layout program input launch choice).platform ∧
    (layout program input launch choice).platform + (platformName.length + 1) ≤
      (layout program input launch choice).low := by
  have hlow := layout_stackPointer_lower program input launch choice hpossible hfail
  have htop := hpossible.stackBelow
  have hrange := hpossible.stackRange
  have hlen : (layout program input launch choice).table.length =
      (layout program input launch choice).arguments.length + input.envp.length + 47 := by
    simp only [layout, List.length_append, List.length_cons, List.length_nil, placeDown_length,
      auxv, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    omega
  have heq : (layout program input launch choice).stackPointer =
      ((layout program input launch choice).random -
        8 * (layout program input launch choice).table.length) / 16 * 16 := by
    rw [hlen]
    simp only [layout, auxv, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil]
    omega
  have hr : (layout program input launch choice).random =
      (layout program input launch choice).platform - choice.random.length := rfl
  have hp : (layout program input launch choice).platform =
      ((layout program input launch choice).low - choice.stackAlign) / 16 * 16 -
        (platformName.length + 1) := rfl
  rw [flatMap_word_length]
  simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
    BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
  omega

theorem stackImage_firstArgument_read (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none)
    (first : List UInt8) (rest : List (List UInt8))
    (hargs : (layout program input launch choice).arguments = first :: rest)
    (i : Nat) (hi : i ≤ first.length) :
    (stackImage program input launch choice).backing.read
      (launch.inherited.backing.nextPage +
        (((layout program input launch choice).low + i) / BackingStore.pageSize -
          (layout program input launch choice).bottom / pageSize))
      (((layout program input launch choice).low + i) % BackingStore.pageSize) =
        (first ++ [0]).getD i 0 := by
  have hmeta := layout_metadata_below_strings program input launch choice hpossible hfail
  have hbottom := (layout_bottom_le program input launch choice).2.1
  have hsp := layout_stackPointer_le_low program input launch choice
  have hlow := layout_stackPointer_lower program input launch choice hpossible hfail
  have htop := hpossible.stackBelow
  have hrange := hpossible.stackRange
  have hpos : 0 < (layout program input launch choice).low := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
    omega
  have hlowEq : (layout program input launch choice).low =
      (placeDown (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 rest).2 -
        (first.length + 1) := by
    change (placeDown _ (layout program input launch choice).arguments).2 = _
    rw [hargs]
    rfl
  have hend : (layout program input launch choice).low + first.length + 1 =
      (placeDown (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 rest).2 := by omega
  have hzip : (layout program input launch choice).arguments.zip (layout program input launch choice).argv =
      (first, (layout program input launch choice).low) ::
        rest.zip (placeDown (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 rest).1 := by
    change (layout program input launch choice).arguments.zip
      (placeDown _ (layout program input launch choice).arguments).1 = _
    rw [hargs, hlowEq]
    rfl
  have hb := layout_bottom_mod program input launch choice hpossible
  have hcoord := readRegion_coordinate launch.inherited.backing.nextPage
    (layout program input launch choice).bottom ((layout program input launch choice).low + i) hb
    (by omega)
  have hcoordRaw := hcoord
  rw [Nat.add_sub_assoc (show (layout program input launch choice).bottom ≤
    (layout program input launch choice).low + i by omega)] at hcoord
  have hcoord' : (launch.inherited.backing.nextPage +
      (((layout program input launch choice).low + i) / BackingStore.pageSize -
        (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
      ((layout program input launch choice).low + i) % BackingStore.pageSize =
      launch.inherited.backing.nextPage * BackingStore.pageSize +
        ((layout program input launch choice).low + i - (layout program input launch choice).bottom) := hcoord
  have hmetaApart : ∀ run ∈
      [((layout program input launch choice).platform - (layout program input launch choice).bottom,
          platformName ++ [0]),
        ((layout program input launch choice).random - (layout program input launch choice).bottom,
          choice.random),
        ((layout program input launch choice).stackPointer - (layout program input launch choice).bottom,
          (layout program input launch choice).table.flatMap word)],
      (launch.inherited.backing.nextPage +
        (((layout program input launch choice).low + i) / BackingStore.pageSize -
          (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
        ((layout program input launch choice).low + i) % BackingStore.pageSize <
          launch.inherited.backing.nextPage * BackingStore.pageSize + run.1 ∨
      launch.inherited.backing.nextPage * BackingStore.pageSize + run.1 + run.2.length ≤
        (launch.inherited.backing.nextPage +
          (((layout program input launch choice).low + i) / BackingStore.pageSize -
            (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
          ((layout program input launch choice).low + i) % BackingStore.pageSize := by
    intro run hrun
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrun
    rcases hrun with rfl | rfl | rfl <;> right <;>
      simp only [List.length_append, List.length_cons, List.length_nil]
    all_goals
      rw [hcoord', Nat.add_assoc]
      apply Nat.add_le_add_left
      omega
  unfold stackImage mapFresh
  dsimp only [BackingStore.allocate]
  rw [List.foldl_append, read_writeRegions_outside _ _ _ (Nat.mod_lt _ (by decide)) _ _ hmetaApart]
  simp only [List.map_append, List.foldl_append]
  rw [hzip]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [read_writeRegions_outside _ _ _ (Nat.mod_lt _ (by decide)) _ _ ?_]
  · rw [read_writeRegion _ _ _ _ _ _ (Nat.mod_lt _ (by decide))]
    have hinside : (launch.inherited.backing.nextPage * BackingStore.pageSize +
        ((layout program input launch choice).low - (layout program input launch choice).bottom) ≤
        (launch.inherited.backing.nextPage +
          (((layout program input launch choice).low + i) / BackingStore.pageSize -
            (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
          ((layout program input launch choice).low + i) % BackingStore.pageSize) ∧
        (launch.inherited.backing.nextPage +
          (((layout program input launch choice).low + i) / BackingStore.pageSize -
            (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
          ((layout program input launch choice).low + i) % BackingStore.pageSize <
        launch.inherited.backing.nextPage * BackingStore.pageSize +
          ((layout program input launch choice).low - (layout program input launch choice).bottom) +
          (first ++ [0]).length := by
      have hbounds := readRegion_bounds launch.inherited.backing.nextPage
        (layout program input launch choice).bottom (layout program input launch choice).low
        ((layout program input launch choice).low + i) (first ++ [0]).length
        (Nat.le_trans hbottom hsp) (Nat.le_add_right _ _)
        (by simpa only [Nat.add_sub_cancel_left, List.length_append, List.length_cons, List.length_nil]
          using Nat.lt_succ_of_le hi)
      rw [Nat.add_sub_assoc (show (layout program input launch choice).bottom ≤
        (layout program input launch choice).low + i by omega)] at hbounds
      rw [hcoord']
      exact hbounds
    rw [ite_eq_left hinside]
    have hidx : (launch.inherited.backing.nextPage +
          (((layout program input launch choice).low + i) / BackingStore.pageSize -
            (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
          ((layout program input launch choice).low + i) % BackingStore.pageSize -
          (launch.inherited.backing.nextPage * BackingStore.pageSize +
            ((layout program input launch choice).low - (layout program input launch choice).bottom)) = i :=
      (congrArg (fun index => index - (launch.inherited.backing.nextPage * 4096 +
        ((layout program input launch choice).low - (layout program input launch choice).bottom)))
        hcoordRaw).trans ((readRegion_index launch.inherited.backing.nextPage
          (layout program input launch choice).bottom (layout program input launch choice).low
          ((layout program input launch choice).low + i) (Nat.le_trans hbottom hsp) (Nat.le_add_right _ _)).trans
            (Nat.add_sub_cancel_left _ _))
    exact congrArg (fun index : Nat => (first ++ [0]).getD index (0 : UInt8)) hidx
  · intro run hrun
    obtain ⟨⟨string, address⟩, hmem, rfl⟩ := List.mem_map.mp hrun
    have haddress := placeDown_address_bounds
      (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 rest address
      (List.of_mem_zip hmem).2
    left
    rw [hcoord']
    apply Nat.add_lt_add_left
    omega

theorem firstArgument_byte_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (first : List UInt8) (rest : List (List UInt8))
    (hargs : (layout program input launch choice).arguments = first :: rest)
    (i : Nat) (hi : i ≤ first.length) :
    Readable s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
        BitVec.ofNat 64 i) 1 ∧
    memLoad s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
        BitVec.ofNat 64 i) 8 = ((first ++ [0]).getD i 0).toBitVec := by
  have hs := load_ok_eq_build hload static
  have hfail := (load_ok hload static).1
  have hlowEq : (layout program input launch choice).low =
      (placeDown (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 rest).2 -
        (first.length + 1) := by
    change (placeDown _ (layout program input launch choice).arguments).2 = _
    rw [hargs]
    rfl
  have hp : (layout program input launch choice).argv.getD 0 0 =
      (layout program input launch choice).low := by
    change (placeDown _ (layout program input launch choice).arguments).1.getD 0 0 = _
    rw [hargs, hlowEq]
    rfl
  have hsp := layout_stackPointer_le_low program input launch choice
  have hlow := layout_stackPointer_lower program input launch choice hpossible hfail
  have htop := hpossible.stackBelow
  have hrange := hpossible.stackRange
  have hpos : 0 < (layout program input launch choice).low := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
    omega
  have hend : (layout program input launch choice).low + first.length + 1 =
      (placeDown (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 rest).2 := by omega
  have he := placeDown_low_le (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp
  have ha := placeDown_low_le
    (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 rest
  have hupper : (layout program input launch choice).low + i + 1 ≤ choice.stackTop := by omega
  have hbelow : choice.stackTop < Memory.userLimit := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize, Memory.userLimit] at htop ⊢
    omega
  have haddr : (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
      BitVec.ofNat 64 i).toNat = (layout program input launch choice).low + i := by
    rw [hp, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    unfold Memory.userLimit at hbelow
    omega
  have hcur : s.external.currentSpace? = some (Loader.image program input launch choice none).space := by
    obtain ⟨task, htask, _, hspace, _⟩ := build_task program input launch choice tid none
    rw [hs]
    simp only [KernelData.currentSpace?, KernelData.currentTask?, build_current, Option.bind_some,
      htask, hspace, build_space]
  have hbottom := (layout_bottom_le program input launch choice).2.1
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  change choice.stackTop % pageSize = 0 at ht
  have hread : Readable s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
      BitVec.ofNat 64 i) 1 := by
    refine ⟨by rw [haddr]; omega, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    rw [haddr, Nat.add_zero]
    have hpage := pageHeld_image_stack program input launch choice hpossible hfail
      (((layout program input launch choice).low + i) / BackingStore.pageSize)
      (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
      (by change _ < choice.stackTop / pageSize; simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
    obtain ⟨hown, hplo, hphi, data, bp, hget, hback, _⟩ := hpage
    refine ⟨(stackRegion program input launch choice).mapping
      (((layout program input launch choice).low + i) / BackingStore.pageSize -
        (layout program input launch choice).bottom / pageSize) data, ?_, ?_⟩
    · simpa only [Memory.space, hcur, Option.getD_some, AddressSpace.mappingAt?] using
        mapping?_of_owns hown hplo hphi hget
    · simp only [Machine.Platform.access, AddressSpace.Region.mapping, stackRegion,
        AddressSpace.Mapping.pagePermissions, hback, AddressSpace.BackingKind.advance,
        AddressSpace.Permissions.allows, Bool.true_or]
  refine ⟨hread, ?_⟩
  have hbyte : memByte s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
      BitVec.ofNat 64 i) = (first ++ [0]).getD i 0 := by
    rw [memByte_kernel _ _ (by rw [haddr]; omega), haddr]
    simp only [Memory.space, hcur, Option.getD_some]
    have hbacking := build_backing Machine.Profile.platform program input launch choice tid
    rw [← hs] at hbacking
    rw [hbacking, image_stack_byte program input launch choice hpossible hfail _
      (Nat.le_trans hbottom (by omega)) (by change _ < choice.stackTop; omega),
      stackImage_firstArgument_read program input launch choice hpossible hfail first rest hargs i hi]
  simpa [memLoad] using congrArg UInt8.toBitVec hbyte

theorem argv0_bytes_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (i : Nat) (hi : i ≤ (input.argv.headD []).length) :
    Readable s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
        BitVec.ofNat 64 i) 1 ∧
    memLoad s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
        BitVec.ofNat 64 i) 8 =
      (if i < (input.argv.headD []).length then ((input.argv.headD []).getD i 0).toBitVec else 0) ∧
    (memLoad s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
        BitVec.ofNat 64 i) 8 = 0 ↔ i = (input.argv.headD []).length) := by
  have hargs : (layout program input launch choice).arguments = input.argv.headD [] :: input.argv.tail := by
    cases hargv : input.argv <;> simp [layout, hargv]
  obtain ⟨hr, hv⟩ := firstArgument_byte_of_load program input launch choice tid s hpossible hload static
    (input.argv.headD []) input.argv.tail hargs i hi
  have hget : ((input.argv.headD [] ++ [0]).getD i 0).toBitVec =
      (if i < (input.argv.headD []).length then ((input.argv.headD []).getD i 0).toBitVec else 0) := by
    by_cases hlt : i < (input.argv.headD []).length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, hlt, ↓reduceIte]
    · have heq : i = (input.argv.headD []).length := by omega
      subst i
      simp
  rw [hget] at hv
  refine ⟨hr, hv, ?_⟩
  rw [hv]
  by_cases hlt : i < (input.argv.headD []).length
  · rw [ite_eq_left hlt]
    have hfail := (load_ok hload static).1
    have early := launchFailure_of_failure hfail
    unfold Layout.launchFailure at early
    have hstrings := List.findSome?_eq_none_iff.mp early
      (failsIf ((input.execfn :: input.envp ++ (layout program input launch choice).arguments).any
          (·.contains 0))
        (.unsupported "a string holds a zero byte")) (by simp)
    simp only [id_eq] at hstrings
    have hstrings' : (input.execfn :: input.envp ++ (layout program input launch choice).arguments).any
        (·.contains 0) = false := by
      unfold failsIf at hstrings
      split at hstrings
      · contradiction
      · rename_i hc
        simpa only [Bool.not_eq_true] using hc
    have hcontains : (input.argv.headD []).contains 0 = false := by
      rw [List.any_eq_false] at hstrings'
      have hmem0 : input.argv.headD [] ∈ input.execfn :: input.envp ++
          (layout program input launch choice).arguments := by
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        rw [hargs]
        exact List.mem_cons_self
      simpa only [Bool.not_eq_true] using hstrings' _ hmem0
    have hnozero : (0 : UInt8) ∉ input.argv.headD [] := by
      intro hz
      have ht := List.contains_iff_mem.mpr hz
      rw [hcontains] at ht
      contradiction
    have hs := List.getElem?_eq_getElem (l := input.argv.headD []) hlt
    have hmem : (input.argv.headD []).getD i 0 ∈ input.argv.headD [] := by
      simpa only [List.getD_eq_getElem?_getD, hs, Option.getD_some] using List.mem_of_getElem? hs
    constructor
    · intro hz
      have heq : (input.argv.headD []).getD i 0 = 0 := UInt8.eq_of_toBitVec_eq hz
      rw [heq] at hmem
      exact False.elim (hnozero hmem)
    · intro heq
      omega
  · rw [ite_eq_right hlt]
    have heq : i = (input.argv.headD []).length := by omega
    simp [heq]

theorem argv0_apart_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (i : Nat) (hi : i ≤ (input.argv.headD []).length) (b : BitVec 64) (m : Nat)
    (hb : (layout program input launch choice).bottom ≤ b.toNat)
    (hbefore : b.toNat + m ≤ (layout program input launch choice).stackPointer) :
    Apart s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
      BitVec.ofNat 64 i) 1 b m := by
  have hs := load_ok_eq_build hload static
  have hfail := (load_ok hload static).1
  have hargs : (layout program input launch choice).arguments = input.argv.headD [] :: input.argv.tail := by
    cases hargv : input.argv <;> simp [layout, hargv]
  have hlowEq : (layout program input launch choice).low =
      (placeDown (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 input.argv.tail).2 -
        ((input.argv.headD []).length + 1) := by
    change (placeDown _ (layout program input launch choice).arguments).2 = _
    rw [hargs]
    rfl
  have hp : (layout program input launch choice).argv.getD 0 0 =
      (layout program input launch choice).low := by
    change (placeDown _ (layout program input launch choice).arguments).1.getD 0 0 = _
    rw [hargs, hlowEq]
    rfl
  have hsp := layout_stackPointer_le_low program input launch choice
  have hlow := layout_stackPointer_lower program input launch choice hpossible hfail
  have htop := hpossible.stackBelow
  have hrange := hpossible.stackRange
  have hpos : 0 < (layout program input launch choice).low := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
    omega
  have hend : (layout program input launch choice).low + (input.argv.headD []).length + 1 =
      (placeDown (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 input.argv.tail).2 := by omega
  have he := placeDown_low_le (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp
  have ha := placeDown_low_le
    (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 input.argv.tail
  have hupper : (layout program input launch choice).low + i + 1 ≤ choice.stackTop := by omega
  have hbelow : choice.stackTop < 2 ^ 64 := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize] at htop
    omega
  have hcur : s.external.currentSpace? = some (Loader.image program input launch choice none).space := by
    obtain ⟨task, htask, _, hspace, _⟩ := build_task program input launch choice tid none
    rw [hs]
    simp only [KernelData.currentSpace?, KernelData.currentTask?, build_current, Option.bind_some,
      htask, hspace, build_space]
  have hspace : Memory.space s.external = (Loader.image program input launch choice none).space := by
    simp only [Memory.space, hcur, Option.getD_some]
  intro r hr k hk cell hread hwrite
  have hr0 : r = 0 := by omega
  subst r
  have hreadAddr : ((BitVec.ofNat 64 ((layout program input launch choice).argv.getD 0 0) +
      BitVec.ofNat 64 i) + BitVec.ofNat 64 0).toNat = (layout program input launch choice).low + i := by
    rw [hp, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hwriteAddr : (b + BitVec.ofNat 64 k).toNat = b.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hspace, hreadAddr, image_stack_location program input launch choice hpossible hfail _
    (by have hbot := (layout_bottom_le program input launch choice).2.1; omega)
    (by change _ < choice.stackTop; omega), Option.some.injEq] at hread
  rw [hspace, hwriteAddr, image_stack_location program input launch choice hpossible hfail _
    (by omega) (by change _ < choice.stackTop; omega), Option.some.injEq] at hwrite
  have hpair := hread.trans hwrite.symm
  have hpage := congrArg Prod.fst hpair
  have hoff := congrArg Prod.snd hpair
  have hpage' := Nat.add_left_cancel hpage
  have hfread : (layout program input launch choice).bottom / pageSize ≤
      ((layout program input launch choice).low + i) / BackingStore.pageSize := by
    have hbot := (layout_bottom_le program input launch choice).2.1
    simp only [Loader.pageSize, BackingStore.pageSize]
    omega
  have hfwrite : (layout program input launch choice).bottom / pageSize ≤
      (b.toNat + k) / BackingStore.pageSize := by
    simp only [Loader.pageSize, BackingStore.pageSize]
    omega
  change ((_ / _) - _) = ((_ / _) - _) at hpage'
  change _ % BackingStore.pageSize = _ % BackingStore.pageSize at hoff
  have hpq : ((layout program input launch choice).low + i) / BackingStore.pageSize =
      (b.toNat + k) / BackingStore.pageSize := by omega
  have heq : (layout program input launch choice).low + i = b.toNat + k := by
    have ha := Nat.div_add_mod ((layout program input launch choice).low + i) BackingStore.pageSize
    have hb' := Nat.div_add_mod (b.toNat + k) BackingStore.pageSize
    rw [hpq, hoff] at ha
    exact ha.symm.trans hb'
  omega

private theorem table_argv_index (argc : Nat) (args env aux : List Nat) (index : Nat)
    (bound : index ≤ args.length) :
    ([argc] ++ args ++ [0] ++ env ++ [0] ++ aux).getD (index+1) 0 = args.getD index 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_cons, List.length_nil]
  simp only [show index+1 < 0+1+args.length+(0+1)+env.length+(0+1) by omega,
    show index+1 < 0+1+args.length+(0+1)+env.length by omega,
    show index+1 < 0+1+args.length+(0+1) by omega, ↓reduceIte]
  by_cases inside : index < args.length
  · simp [show index+1 < 0+1+args.length by omega, show ¬index+1<1 by omega, inside]
  · have equal : index = args.length := by omega
    simp [equal, Nat.add_comm 1 args.length]

theorem argv_slot_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (possible : choice.Possible program)
    (loaded : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (index : Nat) (bound : index ≤ max 1 input.argv.length) :
    Readable s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * (index+1))) 8 ∧
      memLoad s.external ((Machine.ThreadContext.capture s).get .rsp + BitVec.ofNat 64 (8 * (index+1))) 64 =
        BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) ∧
      (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) = 0 ↔
        index = max 1 input.argv.length) := by
  have hargc := layout_arguments_length program input launch choice
  have hargv := placeDown_length (placeDown (choice.stackTop-8-(input.execfn.length+1)) input.envp).2
    (layout program input launch choice).arguments
  change (layout program input launch choice).argv.length = (layout program input launch choice).arguments.length at hargv
  have hj : index+1 < (layout program input launch choice).table.length := by
    change index+1 < ([_] ++ (layout program input launch choice).argv ++ [0] ++
      (layout program input launch choice).envp ++ [0] ++ _ : List Nat).length
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hv := table_word_of_load program input launch choice tid s possible loaded static (index+1) hj
  have hr := table_readable_of_load program input launch choice tid s possible loaded static (8*(index+1)) 8
    (by rw [flatMap_word_length]; omega)
  have hget := table_argv_index (layout program input launch choice).arguments.length
    (layout program input launch choice).argv (layout program input launch choice).envp
    (((auxv program launch (bias program choice) (layout program input launch choice).random
      (layout program input launch choice).execfn (layout program input launch choice).platform
      (if program.interpreterHeader.isSome then choice.interpreterBias.getD 0 else 0)).flatMap
        fun (type,value) => [type,value]) ++ [AT_NULL,0]) index (by omega)
  change (layout program input launch choice).table.getD (index+1) 0 = _ at hget
  rw [hget] at hv
  refine ⟨hr,hv,?_⟩
  by_cases hindex : index < (layout program input launch choice).argv.length
  · have nz : BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) ≠ 0 := by
      have hs := List.getElem?_eq_getElem (l := (layout program input launch choice).argv) hindex
      have hmem : (layout program input launch choice).argv.getD index 0 ∈
          (layout program input launch choice).argv := by
        simpa only [List.getD_eq_getElem?_getD, hs, Option.getD_some] using List.mem_of_getElem? hs
      have hb := placeDown_address_bounds
        (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2
        (layout program input launch choice).arguments _ hmem
      have hb' : (layout program input launch choice).low ≤
          (layout program input launch choice).argv.getD index 0 ∧
          (layout program input launch choice).argv.getD index 0 ≤
          (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 := hb
      have hsp := layout_stackPointer_le_low program input launch choice
      have he := placeDown_low_le (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp
      have hlow := layout_stackPointer_lower program input launch choice possible (load_ok loaded static).1
      have htop := possible.stackBelow
      have hrange := possible.stackRange
      have hbound : (layout program input launch choice).argv.getD index 0 < 2 ^ 64 := by
        simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
          BackingStore.pageSize] at htop
        omega
      have hpos : 0 < (layout program input launch choice).argv.getD index 0 := by
        simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
          BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
        omega
      intro hz
      have hnat := congrArg BitVec.toNat hz
      change ((layout program input launch choice).argv.getD index 0) % 2 ^ 64 = 0 at hnat
      rw [Nat.mod_eq_of_lt hbound] at hnat
      omega
    constructor
    · intro hz; exact False.elim (nz hz)
    · intro eq; omega
  · have equal : index = (layout program input launch choice).argv.length := by omega
    simp [List.getD_eq_getElem?_getD,equal,hargv,hargc]

private theorem placed_string_bounds (top : Nat) (strings : List (List UInt8))
    (positive : 0 < (placeDown top strings).2) (index : Nat) (inside : index < strings.length) :
    (placeDown top strings).2 ≤ (placeDown top strings).1.getD index 0 ∧
      (placeDown top strings).1.getD index 0 + (strings.getD index []).length+1 ≤ top := by
  induction strings generalizing index with
  | nil => simp at inside
  | cons bytes later ih =>
    have eq : (placeDown top (bytes::later)).2 = (placeDown top later).2-(bytes.length+1) := rfl
    have endEq : (placeDown top (bytes::later)).2+bytes.length+1=(placeDown top later).2 := by
      rw [eq] at positive ⊢; omega
    cases index with
    | zero =>
      change (placeDown top (bytes::later)).2 ≤ (placeDown top (bytes::later)).2 ∧
        (placeDown top (bytes::later)).2+bytes.length+1 ≤ top
      exact ⟨Nat.le_refl _,by rw [endEq]; exact placeDown_low_le top later⟩
    | succ index =>
      obtain ⟨lo,hi⟩ := ih (by rw [eq] at positive; omega) index (by simpa using inside)
      change (placeDown top (bytes::later)).2 ≤ (placeDown top later).1.getD index 0 ∧ _
      exact ⟨by rw [eq]; omega,hi⟩

private theorem placed_strings_read (top bottom first : Nat) (strings : List (List UInt8))
    (low : bottom ≤ (placeDown top strings).2) (positive : 0 < (placeDown top strings).2)
    (index i page off : Nat) (inside : index < strings.length)
    (byteBound : i ≤ (strings.getD index []).length) (offset : off < BackingStore.pageSize)
    (point : page*BackingStore.pageSize+off = first*BackingStore.pageSize +
      ((placeDown top strings).1.getD index 0+i-bottom)) (store : BackingStore) :
    (((strings.zip (placeDown top strings).1).map (fun (bytes,address) => (address-bottom,bytes++[0]))).foldl
      (fun backing run => writeRegion backing first run.1 run.2) store).read page off =
      ((strings.getD index [] ++ [0]).getD i 0) := by
  induction strings generalizing index store with
  | nil => simp at inside
  | cons bytes later ih =>
    have lowEq : (placeDown top (bytes::later)).2 = (placeDown top later).2-(bytes.length+1) := rfl
    have endEq : (placeDown top (bytes::later)).2 + bytes.length+1 = (placeDown top later).2 := by
      rw [lowEq] at positive ⊢; omega
    have zipped : (bytes::later).zip (placeDown top (bytes::later)).1 =
        (bytes,(placeDown top (bytes::later)).2)::later.zip (placeDown top later).1 := rfl
    rw [zipped,List.map_cons,List.foldl_cons]
    dsimp only
    cases index with
    | zero =>
      change i ≤ bytes.length at byteBound
      change page*BackingStore.pageSize+off = first*BackingStore.pageSize+
        ((placeDown top (bytes::later)).2+i-bottom) at point
      rw [read_writeRegions_outside _ _ _ offset _ _ (by
        intro run member
        obtain ⟨⟨str,address⟩,pairMember,rfl⟩ := List.mem_map.mp member
        have bounds := placeDown_address_bounds top later address (List.of_mem_zip pairMember).2
        left; rw [point]; omega)]
      rw [read_writeRegion _ _ _ _ _ _ offset, ite_eq_left (by
        simp only [List.length_append,List.length_cons,List.length_nil]
        rw [point]; constructor <;> omega)]
      change (bytes++[0]).getD _ 0 = (bytes++[0]).getD i 0
      congr 1
      rw [point]; omega
    | succ index =>
      apply ih (by rw [lowEq] at low; omega) (by rw [lowEq] at positive; omega) index
        (by simpa using inside) (by simpa using byteBound) point

private theorem stackImage_argument_read (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none)
    (index : Nat) (bound : index < (layout program input launch choice).arguments.length)
    (i : Nat) (hi : i ≤ ((layout program input launch choice).arguments.getD index []).length) :
    (stackImage program input launch choice).backing.read
      (launch.inherited.backing.nextPage +
        (((layout program input launch choice).argv.getD index 0+i)/BackingStore.pageSize-
          (layout program input launch choice).bottom/pageSize))
      (((layout program input launch choice).argv.getD index 0+i)%BackingStore.pageSize) =
      (((layout program input launch choice).arguments.getD index [] ++ [0]).getD i 0) := by
  have hmeta := layout_metadata_below_strings program input launch choice hpossible hfail
  have hbottom := (layout_bottom_le program input launch choice).2.1
  have hsp := layout_stackPointer_le_low program input launch choice
  have hlow := layout_stackPointer_lower program input launch choice hpossible hfail
  have htop := hpossible.stackBelow
  have hrange := hpossible.stackRange
  have hpos : 0 < (layout program input launch choice).low := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
    omega
  have argBounds := placed_string_bounds
    (placeDown (choice.stackTop-8-(input.execfn.length+1)) input.envp).2
    (layout program input launch choice).arguments hpos index bound
  change (layout program input launch choice).low ≤ (layout program input launch choice).argv.getD index 0 ∧
    (layout program input launch choice).argv.getD index 0 + ((layout program input launch choice).arguments.getD index []).length+1 ≤
      (placeDown (choice.stackTop-8-(input.execfn.length+1)) input.envp).2 at argBounds
  have hb := layout_bottom_mod program input launch choice hpossible
  have hcoord := readRegion_coordinate launch.inherited.backing.nextPage
    (layout program input launch choice).bottom ((layout program input launch choice).argv.getD index 0 + i) hb
    (by omega)
  have hcoordRaw := hcoord
  rw [Nat.add_sub_assoc (show (layout program input launch choice).bottom ≤
    (layout program input launch choice).argv.getD index 0 + i by omega)] at hcoord
  have hcoord' : (launch.inherited.backing.nextPage +
      (((layout program input launch choice).argv.getD index 0 + i) / BackingStore.pageSize -
        (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
      ((layout program input launch choice).argv.getD index 0 + i) % BackingStore.pageSize =
      launch.inherited.backing.nextPage * BackingStore.pageSize +
        ((layout program input launch choice).argv.getD index 0 + i - (layout program input launch choice).bottom) := hcoord
  have hmetaApart : ∀ run ∈
      [((layout program input launch choice).platform - (layout program input launch choice).bottom,
          platformName ++ [0]),
        ((layout program input launch choice).random - (layout program input launch choice).bottom,
          choice.random),
        ((layout program input launch choice).stackPointer - (layout program input launch choice).bottom,
          (layout program input launch choice).table.flatMap word)],
      (launch.inherited.backing.nextPage +
        (((layout program input launch choice).argv.getD index 0 + i) / BackingStore.pageSize -
          (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
        ((layout program input launch choice).argv.getD index 0 + i) % BackingStore.pageSize <
          launch.inherited.backing.nextPage * BackingStore.pageSize + run.1 ∨
      launch.inherited.backing.nextPage * BackingStore.pageSize + run.1 + run.2.length ≤
        (launch.inherited.backing.nextPage +
          (((layout program input launch choice).argv.getD index 0 + i) / BackingStore.pageSize -
            (layout program input launch choice).bottom / pageSize)) * BackingStore.pageSize +
          ((layout program input launch choice).argv.getD index 0 + i) % BackingStore.pageSize := by
    intro run hrun
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrun
    rcases hrun with rfl | rfl | rfl <;> right <;>
      simp only [List.length_append, List.length_cons, List.length_nil]
    all_goals
      rw [hcoord', Nat.add_assoc]
      apply Nat.add_le_add_left
      omega
  unfold stackImage mapFresh
  dsimp only [BackingStore.allocate]
  rw [List.foldl_append, read_writeRegions_outside _ _ _ (Nat.mod_lt _ (by decide)) _ _ hmetaApart]
  simp only [List.map_append, List.foldl_append]
  apply placed_strings_read
    (placeDown (choice.stackTop-8-(input.execfn.length+1)) input.envp).2
    (layout program input launch choice).bottom launch.inherited.backing.nextPage
    (layout program input launch choice).arguments
    (Nat.le_trans hbottom hsp) hpos index i _ _ bound hi
    (Nat.mod_lt _ (by decide)) hcoord'

theorem argument_byte_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (possible : choice.Possible program)
    (loaded : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (index : Nat) (bound : index < (layout program input launch choice).arguments.length)
    (i : Nat) (byteBound : i ≤ ((layout program input launch choice).arguments.getD index []).length) :
    Readable s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) + BitVec.ofNat 64 i) 1 ∧
      memLoad s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) + BitVec.ofNat 64 i) 8 =
        ((((layout program input launch choice).arguments.getD index []) ++ [0]).getD i 0).toBitVec := by
  have hs := load_ok_eq_build loaded static
  have hfail := (load_ok loaded static).1
  have hsp := layout_stackPointer_le_low program input launch choice
  have hlow := layout_stackPointer_lower program input launch choice possible hfail
  have htop := possible.stackBelow
  have hrange := possible.stackRange
  have hpos : 0 < (layout program input launch choice).low := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize, stackRandomPages, Loader.pageSize] at htop hrange
    omega
  have he := placeDown_low_le (choice.stackTop-8-(input.execfn.length+1)) input.envp
  have argBounds := placed_string_bounds
    (placeDown (choice.stackTop-8-(input.execfn.length+1)) input.envp).2
    (layout program input launch choice).arguments hpos index bound
  change (layout program input launch choice).low ≤ (layout program input launch choice).argv.getD index 0 ∧
    (layout program input launch choice).argv.getD index 0 + ((layout program input launch choice).arguments.getD index []).length+1 ≤
      (placeDown (choice.stackTop-8-(input.execfn.length+1)) input.envp).2 at argBounds
  have hupper : (layout program input launch choice).argv.getD index 0 + i + 1 ≤ choice.stackTop := by omega
  have hbelow : choice.stackTop < Memory.userLimit := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      BackingStore.pageSize, Memory.userLimit] at htop ⊢
    omega
  have haddr : (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) +
      BitVec.ofNat 64 i).toNat = (layout program input launch choice).argv.getD index 0 + i := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    unfold Memory.userLimit at hbelow
    omega
  have hcur : s.external.currentSpace? = some (Loader.image program input launch choice none).space := by
    obtain ⟨task, htask, _, hspace, _⟩ := build_task program input launch choice tid none
    rw [hs]
    simp only [KernelData.currentSpace?, KernelData.currentTask?, build_current, Option.bind_some,
      htask, hspace, build_space]
  have hbottom := (layout_bottom_le program input launch choice).2.1
  have hb := layout_bottom_mod program input launch choice possible
  have ht := layout_top_mod program input launch choice possible
  change choice.stackTop % pageSize = 0 at ht
  have hread : Readable s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) +
      BitVec.ofNat 64 i) 1 := by
    refine ⟨by rw [haddr]; omega, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    rw [haddr, Nat.add_zero]
    have hpage := pageHeld_image_stack program input launch choice possible hfail
      (((layout program input launch choice).argv.getD index 0 + i) / BackingStore.pageSize)
      (by simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
      (by change _ < choice.stackTop / pageSize; simp only [Loader.pageSize, BackingStore.pageSize] at *; omega)
    obtain ⟨hown, hplo, hphi, data, bp, hget, hback, _⟩ := hpage
    refine ⟨(stackRegion program input launch choice).mapping
      (((layout program input launch choice).argv.getD index 0 + i) / BackingStore.pageSize -
        (layout program input launch choice).bottom / pageSize) data, ?_, ?_⟩
    · simpa only [Memory.space, hcur, Option.getD_some, AddressSpace.mappingAt?] using
        mapping?_of_owns hown hplo hphi hget
    · simp only [Machine.Platform.access, AddressSpace.Region.mapping, stackRegion,
        AddressSpace.Mapping.pagePermissions, hback, AddressSpace.BackingKind.advance,
        AddressSpace.Permissions.allows, Bool.true_or]
  refine ⟨hread, ?_⟩
  have hbyte : memByte s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) +
      BitVec.ofNat 64 i) = (((layout program input launch choice).arguments.getD index []) ++ [0]).getD i 0 := by
    rw [memByte_kernel _ _ (by rw [haddr]; omega), haddr]
    simp only [Memory.space, hcur, Option.getD_some]
    have hbacking := build_backing Machine.Profile.platform program input launch choice tid
    rw [← hs] at hbacking
    rw [hbacking, image_stack_byte program input launch choice possible hfail _
      (Nat.le_trans hbottom (by omega)) (by change _ < choice.stackTop; omega),
      stackImage_argument_read program input launch choice possible hfail index bound i byteBound]
  simpa [memLoad] using congrArg UInt8.toBitVec hbyte

theorem argv_bytes_of_load (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (tid : Tid) (s : KernelState)
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none)
    (index : Nat) (bound : index < (layout program input launch choice).arguments.length)
    (i : Nat) (hi : i ≤ ((layout program input launch choice).arguments.getD index []).length) :
    Readable s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) +
        BitVec.ofNat 64 i) 1 ∧
    memLoad s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) +
        BitVec.ofNat 64 i) 8 =
      (if i < ((layout program input launch choice).arguments.getD index []).length then (((layout program input launch choice).arguments.getD index []).getD i 0).toBitVec else 0) ∧
    (memLoad s.external (BitVec.ofNat 64 ((layout program input launch choice).argv.getD index 0) +
        BitVec.ofNat 64 i) 8 = 0 ↔ i = ((layout program input launch choice).arguments.getD index []).length) := by
  obtain ⟨hr,hv⟩ := argument_byte_of_load program input launch choice tid s hpossible hload static index bound i hi
  have hget : (((layout program input launch choice).arguments.getD index [] ++ [0]).getD i 0).toBitVec =
      (if i < ((layout program input launch choice).arguments.getD index []).length then (((layout program input launch choice).arguments.getD index []).getD i 0).toBitVec else 0) := by
    have get (bytes : List UInt8) (hi : i ≤ bytes.length) :
        ((bytes++[0]).getD i 0).toBitVec =
          (if i < bytes.length then (bytes.getD i 0).toBitVec else 0) := by
        by_cases hlt : i < bytes.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, hlt, ↓reduceIte]
        · have heq : i = bytes.length := by omega
          subst i
          simp
    exact get _ hi
  rw [hget] at hv
  refine ⟨hr, hv, ?_⟩
  rw [hv]
  by_cases hlt : i < ((layout program input launch choice).arguments.getD index []).length
  · rw [ite_eq_left hlt]
    have hfail := (load_ok hload static).1
    have early := launchFailure_of_failure hfail
    unfold Layout.launchFailure at early
    have hstrings := List.findSome?_eq_none_iff.mp early
      (failsIf ((input.execfn :: input.envp ++ (layout program input launch choice).arguments).any
          (·.contains 0))
        (.unsupported "a string holds a zero byte")) (by simp)
    simp only [id_eq] at hstrings
    have hstrings' : (input.execfn :: input.envp ++ (layout program input launch choice).arguments).any
        (·.contains 0) = false := by
      unfold failsIf at hstrings
      split at hstrings
      · contradiction
      · rename_i hc
        simpa only [Bool.not_eq_true] using hc
    have hcontains : ((layout program input launch choice).arguments.getD index []).contains 0 = false := by
      rw [List.any_eq_false] at hstrings'
      have hsArg := List.getElem?_eq_getElem (l := (layout program input launch choice).arguments) bound
      have hmem0 : (layout program input launch choice).arguments.getD index [] ∈
          input.execfn :: input.envp ++ (layout program input launch choice).arguments := by
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        simpa only [List.getD_eq_getElem?_getD,hsArg,Option.getD_some] using List.mem_of_getElem? hsArg
      simpa only [Bool.not_eq_true] using hstrings' _ hmem0
    have hnozero : (0 : UInt8) ∉ (layout program input launch choice).arguments.getD index [] := by
      intro hz
      have ht := List.contains_iff_mem.mpr hz
      rw [hcontains] at ht
      contradiction
    have hs := List.getElem?_eq_getElem (l := (layout program input launch choice).arguments.getD index []) hlt
    simp only [List.getD_eq_getElem?_getD] at hs
    have hmem : ((layout program input launch choice).arguments.getD index []).getD i 0 ∈ (layout program input launch choice).arguments.getD index [] := by
      simpa only [List.getD_eq_getElem?_getD, hs, Option.getD_some] using List.mem_of_getElem? hs
    constructor
    · intro hz
      have heq : ((layout program input launch choice).arguments.getD index []).getD i 0 = 0 := UInt8.eq_of_toBitVec_eq hz
      rw [heq] at hmem
      exact False.elim (hnozero hmem)
    · intro heq
      omega
  · rw [ite_eq_right hlt]
    have heq : i = ((layout program input launch choice).arguments.getD index []).length := by omega
    simp [heq]

end LinuxUserProofs.VM
