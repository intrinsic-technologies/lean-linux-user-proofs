import LinuxUserProofs.VM.LoadImage
import X86Proofs.Program.Code
import Prelude.ImageSections
import X86Proofs.Program.ImageSections

namespace Prelude.Bytes.Chunked

def window (c : Chunked) (q n : Nat) : Nat :=
  ((c.chunk (q / 8192) >>> (8 * (q % 8192))) |||
    (c.chunk (q / 8192 + 1) <<< (8 * (8192 - q % 8192)))) % 2 ^ (8 * n)

theorem window_byte (c : Chunked) {q n i e : Nat} (hbound : c.chunk (q / 8192) < 2 ^ e)
    (he : e ≤ 8 * 8192) (hn : n ≤ 8192) (hi : i < n) :
    (c.window q n >>> (8 * i)) % 2 ^ 8 =
      (c.chunk ((q + i) / 8192) >>> (8 * ((q + i) % 8192))) % 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [window, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or,
    Nat.testBit_shiftLeft]
  by_cases ht : t < 8
  · have hlt : 8 * i + t < 8 * n := by omega
    simp only [ht, hlt, decide_true, Bool.true_and]
    by_cases hs : q % 8192 + i < 8192
    · have hq : (q + i) / 8192 = q / 8192 := by omega
      have hr : (q + i) % 8192 = q % 8192 + i := by omega
      have hge : ¬ (8 * i + t ≥ 8 * (8192 - q % 8192)) := by omega
      rw [hq, hr, decide_eq_false hge, Bool.false_and, Bool.or_false,
        show 8 * (q % 8192) + (8 * i + t) = 8 * (q % 8192 + i) + t by omega]
    · have hq : (q + i) / 8192 = q / 8192 + 1 := by omega
      have hr : (q + i) % 8192 = q % 8192 + i - 8192 := by omega
      have hge : 8 * i + t ≥ 8 * (8192 - q % 8192) := by omega
      have hlow : (c.chunk (q / 8192)).testBit (8 * (q % 8192) + (8 * i + t)) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide)
          (by omega)))
      rw [hq, hr, hlow, decide_eq_true hge, Bool.true_and, Bool.false_or,
        show 8 * i + t - 8 * (8192 - q % 8192) = 8 * (q % 8192 + i - 8192) + t by omega]
  · simp [ht]

theorem byte_mod {x n r : Nat} (hr : r < n) :
    ((x % 2 ^ (8 * n)) >>> (8 * r)) % 2 ^ 8 = (x >>> (8 * r)) % 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases ht : t < 8
  · have hlt : 8 * r + t < 8 * n := by omega
    simp [ht, hlt]
  · simp [ht]

def SameFrom (sec file : Chunked) (off : Nat) : Bool :=
  sec.base == 0 && sec.chunkSize == 8192 && file.chunkSize == 8192 &&
    (List.range ((sec.size + 8191) / 8192)).all fun k =>
      let n := min 8192 (sec.size - 8192 * k)
      decide (file.chunk ((file.base + off + 8192 * k) / 8192) < 2 ^ (8 * 8192)) &&
        sec.chunk k % 2 ^ (8 * n) == file.window (file.base + off + 8192 * k) n

theorem getD_of_sameFrom {sec file : Chunked} {off : Nat} (h : SameFrom sec file off = true)
    {i : Nat} (hi : i < sec.size) :
    sec.getD i = UInt8.ofNat (file.readLE (off + i) 1) := by
  simp only [SameFrom, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hbase, hsec⟩, hfile⟩, hchunks⟩ := h
  have hk : i / 8192 < (sec.size + 8191) / 8192 := by omega
  obtain ⟨hbound, hwin⟩ := hchunks (i / 8192) hk
  have hn : i % 8192 < min 8192 (sec.size - 8192 * (i / 8192)) := by omega
  have hleft : sec.getD i =
      UInt8.ofNat ((sec.chunk (i / 8192) >>> (8 * (i % 8192))) % 2 ^ 8) := by
    rw [UInt8.ofNat_mod_size, X86Proofs.chunked_getD_eq_chunk hi, hbase, hsec, Nat.zero_add]
  have hright : file.readLE (off + i) 1 =
      (file.chunk ((file.base + off + 8192 * (i / 8192) + i % 8192) / 8192) >>>
        (8 * ((file.base + off + 8192 * (i / 8192) + i % 8192) % 8192))) % 2 ^ 8 := by
    have hpos : file.base + (off + i) = file.base + off + 8192 * (i / 8192) + i % 8192 := by
      omega
    simp only [Chunked.readLE, hfile, hpos]
    split
    · rfl
    · omega
  rw [hleft, hright, ← byte_mod hn, hwin,
    window_byte file hbound (Nat.le_refl _) (Nat.min_le_left _ _) hn]

end Prelude.Bytes.Chunked

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Loader Prelude Prelude.Bytes X86.UserProcess

def SectionIn (program : Executable) (file : Chunked) (seg : LoadSegment) (s : ImageSection) :
    Bool :=
  decide (s.address.toNat + s.bytes.size ≤ Memory.userLimit) &&
    decide (pageStart seg.vaddr ≤ s.address.toNat) &&
    decide (s.address.toNat + s.bytes.size ≤ seg.fileRegionEnd) && seg.permissions.execute &&
    decide (s.address.toNat + s.bytes.size - pageStart seg.vaddr ≤ filePresent program seg) &&
    decide (fileStart seg + (s.address.toNat + s.bytes.size - pageStart seg.vaddr) ≤ program.size) &&
    s.bytes.SameFrom file (fileStart seg + (s.address.toNat - pageStart seg.vaddr))

def SectionLoads (program : Executable) (file : Chunked) (s : ImageSection) :
    List LoadSegment → Bool
  | [] => false
  | seg :: later =>
    (SectionIn program file seg s && later.all (SegmentApart seg)) ||
      SectionLoads program file s later

def SectionsLoaded (file : Chunked) (sections : ImageSections) (entry : BitVec 64) : Bool :=
  match LinuxUserPrelude.readExecutable file with
  | .ok program =>
    program.type != ET_DYN && program.interpreterHeader.isNone &&
      BitVec.ofNat 64 program.entry == entry &&
      sections.all fun s => SectionLoads program file s (program.loads.map (·.shift 0))
  | .error _ => false

theorem byte_of_readExecutable {α : Type} [Elf.ByteSource α] {file : α} {program : Executable}
    (h : LinuxUserPrelude.readExecutable file = .ok program) (o : Nat) (inside : o < program.size) :
    program.byte o = UInt8.ofNat (Elf.ByteSource.readLE file o 1) := by
  unfold LinuxUserPrelude.readExecutable at h
  cases hs : Elf.segments file with
  | error e => simp [hs, bind, Except.bind] at h
  | ok view =>
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    change o < Elf.ByteSource.size file at inside
    simp [Elf.byte?, Elf.read?, Elf.inFile, show o + 1 ≤ Elf.ByteSource.size file by omega]

theorem mappedByte_of_readExecutable {α : Type} [Elf.ByteSource α] {file : α}
    {program : Executable} (h : LinuxUserPrelude.readExecutable file = .ok program) :
    program.mappedByte = program.byte := by
  unfold LinuxUserPrelude.readExecutable at h
  cases hs : Elf.segments file with
  | error e => simp [hs, bind, Except.bind] at h
  | ok view =>
    simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl

theorem loadsHold_of_sectionLoads {program : Executable} {file : Chunked} {s : ImageSection}
    (hread : LinuxUserPrelude.readExecutable file = .ok program) :
    ∀ (segments : List LoadSegment), SectionLoads program file s segments = true →
      ∀ i < s.bytes.size,
        LoadsHold program (s.address.toNat + i) (s.bytes.getD i) segments = true := by
  intro segments
  induction segments with
  | nil => intro h; exact absurd h (by simp [SectionLoads])
  | cons seg later ih =>
    intro h i hi
    simp only [SectionLoads, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [LoadsHold, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with ⟨hin, hapart⟩ | hlater
    · refine .inl ⟨?_, hapart⟩
      simp only [SectionIn, Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨⟨⟨⟨⟨⟨-, hstart⟩, hend⟩, hexec⟩, hpresent⟩, hfile⟩, hsame⟩ := hin
      simp only [SegmentHolds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨by omega, by omega⟩, hexec⟩, by omega⟩, ?_⟩
      rw [mappedByte_of_readExecutable hread, byte_of_readExecutable hread _ (by omega), Chunked.getD_of_sameFrom hsame hi,
        show fileStart seg + (s.address.toNat + i - pageStart seg.vaddr) =
          fileStart seg + (s.address.toNat - pageStart seg.vaddr) + i by omega]
      rfl
    · exact .inr (ih hlater i hi)

theorem limit_of_sectionLoads {program : Executable} {file : Chunked} {s : ImageSection} :
    ∀ (segments : List LoadSegment), SectionLoads program file s segments = true →
      s.address.toNat + s.bytes.size ≤ Memory.userLimit
  | [], h => absurd h (by simp [SectionLoads])
  | seg :: later, h => by
    simp only [SectionLoads, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hin, -⟩ | hl
    · simp only [SectionIn, Bool.and_eq_true, decide_eq_true_eq] at hin
      exact hin.1.1.1.1.1.1
    · exact limit_of_sectionLoads later hl

theorem loaded_of_sections {file : Chunked} {sections : ImageSections} {entry : BitVec 64}
    (h : SectionsLoaded file sections entry = true) :
    CodeLoaded file sections.toCodeMap = true ∧ EntryOf file entry = true := by
  unfold SectionsLoaded at h
  unfold CodeLoaded EntryOf
  cases hread : LinuxUserPrelude.readExecutable file with
  | error e => rw [hread] at h; exact absurd h (by simp)
  | ok program =>
    rw [hread] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨⟨⟨htype, hstatic⟩, hentry⟩, hsections⟩ := h
    refine ⟨⟨⟨htype, hstatic⟩, fun x hx => ?_⟩, ⟨htype, hstatic⟩, hentry⟩
    simp only [ImageSections.mem_toCodeMap, ImageSection.toCodeMap] at hx
    obtain ⟨s, hs, hx⟩ := hx
    have hloads := hsections s hs
    obtain ⟨⟨i, hi⟩, rfl⟩ := (X86Proofs.mem_codeRange_iff _ _ _).mp hx
    have hlen : s.bytes.toList.length = s.bytes.size := X86Proofs.chunked_toList_length _
    have hi' : i < s.bytes.size := hlen ▸ hi
    have hbyte : s.bytes.toList[i] = s.bytes.getD i := X86Proofs.chunked_getElem_toList hi
    have hlimit : s.address.toNat + s.bytes.size ≤ Memory.userLimit :=
      limit_of_sectionLoads _ hloads
    have haddr : (s.address + BitVec.ofNat 64 i).toNat = s.address.toNat + i := by
      have : s.address.toNat + i < 2 ^ 64 := by
        unfold Memory.userLimit at hlimit; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt this]
    simp only [CodeByteLoaded, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [haddr]; omega, ?_⟩
    rw [haddr, hbyte]
    exact loadsHold_of_sectionLoads hread _ hloads i hi'

def SegmentLoadable (program : Executable) (segment : LoadSegment) : Bool :=
  decide ((segment.filesz ≠ 0 → segment.vaddr % pageSize = segment.offset % pageSize) ∧
    (segment.filesz ≠ 0 → segment.offset + segment.filesz ≤ program.size) ∧
    segment.vaddr < taskSize ∧ segment.filesz ≤ segment.memsz ∧
    segment.vaddr + segment.memsz ≤ taskSize)

def ExecutableLoadable (program : Executable) : Bool :=
  decide (program.type = ET_EXEC ∨ program.type = ET_DYN) &&
    decide (program.machine = EM_X86_64) &&
    validProgramHeaderCount program.phnum && !program.loads.isEmpty &&
    program.loads.all (SegmentLoadable program) &&
    (decide (program.type = ET_DYN) || program.interpreterHeader.isSome ||
      decide (program.entry % 2 ^ 64 < taskSize))

def FileLoadable {α : Type} [Elf.ByteSource α] (file : α) : Bool :=
  match LinuxUserPrelude.readExecutable file with
  | .ok program => ExecutableLoadable program
  | .error _ => false

theorem executableLoadable_of_failure {program : Executable} {input : Input} {launch : Launch}
    {choice : Choice} {interpreter : Option Interpreter}
    (h : Loader.failure program input launch choice interpreter = none) :
    ExecutableLoadable program = true := by
  have ⟨early, late⟩ : (layout program input launch choice).launchFailure program input launch = none ∧
      (layout program input launch choice).imageFailure program launch choice interpreter = none := by
    unfold Loader.failure Layout.failure at h
    cases h1 : (layout program input launch choice).launchFailure program input launch <;> simp_all
  have header : program.headerFailure = none :=
    List.findSome?_eq_none_iff.mp early _ (by
      simp only [List.mem_cons]
      repeat (first | exact Or.inl rfl | apply Or.inr))
  unfold Executable.headerFailure at header
  simp only [List.findSome?_eq_none_iff, List.mem_cons, List.not_mem_nil, or_false, id,
    forall_eq_or_imp, forall_eq, failsIf, ite_eq_right_iff, reduceCtorEq, imp_false,
    Bool.not_eq_eq_eq_not, Bool.not_true] at header
  obtain ⟨htype, hmachine, hphnum⟩ := header
  unfold Layout.imageFailure at late
  have hloads := List.findSome?_eq_none_iff.mp late
    (failsIf program.loads.isEmpty (.unsupported "a program without loadable segments")) (by simp)
  have hsegs := List.findSome?_eq_none_iff.mp late
    (program.loads.findSome? (segmentFailure program launch (bias program choice))) (by simp)
  have hentry := List.findSome?_eq_none_iff.mp late
    (failsIf (taskSize ≤ entryPoint program choice interpreter)
      (.killed "the entry point is not below TASK_SIZE (load_elf_binary)")) (by simp)
  have hinterp := List.findSome?_eq_none_iff.mp late
    (if program.interpreterHeader.isSome != interpreter.isSome then
      some (.unsupported "missing opened ELF interpreter")
    else failsIf (interpreter.isSome && !(choice.Possible program))
      (.unsupported "invalid interpreter bias choice")) (by simp)
  simp only [id, failsIf, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_true] at hloads hentry
  simp only [ExecutableLoadable, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun segment hmem => ?_⟩, ?_⟩
  · by_cases hexec : program.type = ET_EXEC
    · exact .inl hexec
    · exact .inr (by simp_all)
  · simpa using hmachine
  · simpa using hphnum
  · simpa using hloads
  · have hseg := List.findSome?_eq_none_iff.mp (by simpa using hsegs) segment hmem
    unfold segmentFailure at hseg
    simp only [List.findSome?_eq_none_iff, List.mem_cons, List.not_mem_nil, or_false, id,
      forall_eq_or_imp, forall_eq, failsIf, ite_eq_right_iff, reduceCtorEq, imp_false] at hseg
    obtain ⟨h1, h2, -, -, h5⟩ := hseg
    simp only [decide_eq_true_eq] at h1 h2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at h5
    simp only [SegmentLoadable, decide_eq_true_eq]
    refine ⟨fun hf => Classical.byContradiction fun hc => h1 ⟨hf, hc⟩,
      fun hf => Nat.le_of_not_lt fun hc => h2 ⟨hf, hc⟩, h5⟩
  · by_cases hdyn : program.type = ET_DYN
    · exact .inl (.inl hdyn)
    · cases hi : interpreter with
      | some _ =>
        left; right
        simp only [hi, Option.isSome_some] at hinterp
        cases hh : program.interpreterHeader <;> simp_all
      | none =>
        right
        have hb : bias program choice = 0 := by simp [bias, Executable.isPie, hdyn]
        rw [hi] at hentry
        simp only [entryPoint, Option.elim, hb, add64, Nat.add_zero] at hentry
        refine Nat.lt_of_not_le fun hle => ?_
        simp [wordModulus, hle] at hentry

theorem not_loadedWith_of_fileLoadable {α : Type} [Elf.ByteSource α] {file : α}
    (h : FileLoadable file = false) {p : Machine.Platform} {input : Input} {launch : Launch}
    {s : KernelState} {t : Tid} : ¬LinuxUserPrelude.LoadedWith p file input launch s t := by
  rintro ⟨program, choice, hread, -, hload⟩
  obtain ⟨_, hfail⟩ := failure_of_load hload
  have hok := executableLoadable_of_failure hfail
  simp [FileLoadable, hread, hok] at h

end LinuxUserProofs.VM
