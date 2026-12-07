import LinuxUserProofs.VM.WriteFileReply
import LinuxUserPrelude.Observable.Copy

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude

private theorem page_mem {ps : FilePageMap} {i p : Nat} (h : ps[i]? = some p) :
    p ∈ ps.toList.map (·.2) :=
  List.mem_map.mpr ⟨(i, p), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩

theorem FileWriteInvariant.of_exclusive {s : KernelState} {file size pages}
    (valid : s.external.valid = true)
    (found : s.external.fileSystem.contents.get? file = some (.known size pages))
    (exclusive : FilePagesExclusive s file) (canonical : FileContentsCanonical s file)
    (mapped : ∀ sid space, s.external.space? sid = some space → ∀ a p, backingPage space a = some p →
      ApartFromFile s.external.backing pages p) (unmapped : NoFileMappings s.external file) :
    FileWriteInvariant s.external file size pages := by
  obtain ⟨nodup, apart⟩ := exclusive size pages found
  have allPages : s.external.fileSystem.pages.all s.external.backing.allocated = true := by
    unfold KernelData.valid at valid
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).2).1
  have allocated {f n : Nat} {ps : FilePageMap} {i p : Nat} (contents : s.external.fileSystem.contents.get? f = some (.known n ps))
      (cell : ps[i]? = some p) : p < s.external.backing.nextPage := by
    apply of_decide_eq_true
    apply List.all_eq_true.mp allPages
    apply List.mem_flatMap.mpr
    exact ⟨(f, .known n ps), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr contents, page_mem cell⟩
  refine ⟨found, ⟨fun hit => allocated found hit, ?_⟩, ?_, ?_, mapped, unmapped⟩
  · intro i j p hit hit'
    obtain ⟨a, ha, ea⟩ := List.getElem_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit)
    obtain ⟨b, hb, eb⟩ := List.getElem_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit')
    have atA : (pages.toList.map (·.2))[a]'(by simpa using ha) = p := by rw [List.getElem_map, ea]
    have atB : (pages.toList.map (·.2))[b]'(by simpa using hb) = p := by rw [List.getElem_map, eb]
    have same : a = b := nodup.getElem_inj.mp (atA.trans atB.symm)
    subst b
    exact congrArg Prod.fst (ea.symm.trans eb)
  · intro q le
    have tail := canonical size pages found q le
    cases hit : pages.get? (q / BackingStore.pageSize) with
    | none => exact fileByte_of_hole _ hit
    | some p =>
      rw [fileByte_of_page _ hit]
      simpa only [hit] using tail
  · intro f ne n ps contents i p hit
    exact ⟨allocated contents hit, fun j other => apart f (.known n ps) ne contents p
      (page_mem other) (page_mem hit)⟩

theorem writeMaximum_of_ordered (opened : OpenFile) (bounds : Option MaxBytesBounds)
    (ordered : ∀ b, bounds = some b → b.low ≤ b.high) :
    writeMaximum opened (bounds.map fun b => .exact b.low) ≤ writeMaximum opened bounds := by
  unfold writeMaximum
  split
  · cases bounds with
    | none => exact Nat.le_refl _
    | some b =>
      change min maxFileOffset b.low ≤ min maxFileOffset b.high
      have := ordered b rfl
      omega
  · exact Nat.le_refl _

private theorem range_bytes_get (f : Nat → UInt8) (n i : Nat) :
    ((List.range n).map f)[i]? = if i < n then some (f i) else none := by
  split
  · rename_i lt
    simp [List.getElem?_map, List.getElem?_range lt]
  · exact List.getElem?_eq_none (by simp; omega)

private theorem write_range (before after : Nat → UInt8) (size pos : Nat) (bytes : List UInt8)
    (canonical : ∀ q, size ≤ q → before q = 0)
    (written : ∀ q, after q = fileWriteByteAt before pos bytes q) :
    let old := (List.range size).map before
    (List.range (max size (pos + bytes.length))).map after =
      old.take pos ++ List.replicate (pos - size) 0 ++ bytes ++ old.drop (pos + bytes.length) := by
  dsimp only
  apply List.ext_getElem?
  intro i
  have prefixLen : min pos size + (pos - size) = pos := by omega
  simp only [List.getElem?_append, List.length_append, List.length_map, List.length_range,
    List.length_take, List.length_replicate, prefixLen, List.getElem?_replicate, List.getElem?_take,
    List.getElem?_drop, range_bytes_get, written, fileWriteByteAt]
  by_cases prefix_ : i < pos
  · by_cases old : i < size
    · simp [prefix_, old, show i < min pos size by omega, show i < pos + bytes.length by omega,
        show i < max size (pos + bytes.length) by omega]
    · simp [prefix_, canonical i (by omega), show ¬i < min pos size by omega,
        show i - min pos size < pos - size by omega, show i < pos + bytes.length by omega,
        show i < max size (pos + bytes.length) by omega]
  · by_cases body : i < pos + bytes.length
    · have inside : i - pos < bytes.length := by omega
      simp [prefix_, body, show i < max size (pos + bytes.length) by omega,
        List.getElem?_eq_getElem inside]
    · have end_ : pos + bytes.length + (i - (pos + bytes.length)) = i := by omega
      simp [prefix_, body, end_, List.getElem?_eq_none (show bytes.length ≤ i - pos by omega),
        show (i < max size (pos + bytes.length)) ↔ i < size by omega]

theorem RegularWriteReady.updateOutput {before : KernelState} {table : FileTable} {args : RawArguments}
    {c : Write.FileTarget.Context before.external table} {r : WriteRegularContext before.external c.toTransfer}
    (h : RegularWriteReady before.external args c r) (plan : IOPlan) (tableId : FileTableId)
    (outputTarget : plan.output = .file c.file) (opened : plan.outputOpenFile = c.entry.openFileId)
    (position : plan.outputReference = r.effectivePosition) (creds : plan.credentials = c.credentials)
    {n : Nat} (pos : 0 < n) (fit : n ≤ r.bound) :
    let bytes := (c.space.readPrefix before.external.backing .read c.buffer c.request).bytes.take n
    let next := (FileWriteResult.written n).kernel c r
    view tableId {before with external := next} = updateOutput plan bytes (view tableId before) := by
  let bytes := (c.space.readPrefix before.external.backing .read c.buffer c.request).bytes.take n
  obtain ⟨len, b', pages', next, _, ext, data⟩ := h.written pos fit
  change bytes.length = n at len
  have ne : bytes.isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro eq
    rw [eq] at len
    exact (Nat.ne_of_gt pos) len.symm
  have whole := write_range _ _ _ r.effectivePosition bytes h.frame.canonical data
  rw [len] at whole
  change view tableId {before with external := (FileWriteResult.written n).kernel c r} =
    LinuxUserPrelude.updateOutput plan bytes (view tableId before)
  rw [next]
  simp only [LinuxUserPrelude.updateOutput, outputTarget, ne, Bool.false_eq_true, ↓reduceIte, position, creds, opened]
  conv => lhs; unfold view
  congr 1
  · funext f
    change ((before.external.fileSystem.contents.insert c.file _).get? f).map FileContents.size? =
      (if f = c.file then _ else _)
    by_cases eq : f = c.file
    · subst f
      have found : before.external.fileSystem.contents[c.file]? = _ := h.frame.contents
      simp [view, found, len, FileContents.size?]
    · simp [eq, Ne.symm eq, Std.TreeMap.getElem?_insert, view]
  · funext f
    change ((before.external.fileSystem.contents.insert c.file _).get? f).map _ =
      (if f = c.file then _ else _)
    by_cases eq : f = c.file
    · subst f
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self, Option.map_some,
        FileContents.size?, Option.bind_some, file_read_whole, ite_true]
      change some (some _) = ((before.external.fileSystem.contents.get? c.file).map _).map _
      rw [h.frame.contents]
      change some (some _) = some (((FileContents.known r.size r.pages).read
        before.external.backing 0 r.size).map _)
      rw [file_read_whole]
      let old := (List.range r.size).map (FileContents.byte r.pages before.external.backing)
      change some (some ((List.range (max r.size (r.effectivePosition + n))).map (FileContents.byte pages' b'))) =
        some (some (old.take r.effectivePosition ++ List.replicate (r.effectivePosition - old.length) 0 ++
          bytes ++ old.drop (r.effectivePosition + bytes.length)))
      simp only [Option.some.injEq, old, List.length_map, List.length_range, len]
      exact whole
    · rw [ite_eq_right eq]
      have keep : (before.external.fileSystem.contents.insert c.file
          (.known (max r.size (r.effectivePosition + n)) pages'))[f]? =
          before.external.fileSystem.contents[f]? := by simp [Std.TreeMap.getElem?_insert, Ne.symm eq]
      rw [Std.TreeMap.get?_eq_getElem?, keep]
      change (before.external.fileSystem.contents[f]?).map
        (fun contents => contents.size?.bind fun size => contents.read b' 0 size) =
        (before.external.fileSystem.contents[f]?).map _
      cases found : before.external.fileSystem.contents[f]? with
      | none => rfl
      | some contents =>
        cases contents with
        | unknown _ => rfl
        | known size ps =>
          simp only [Option.map_some, FileContents.size?, Option.bind_some, file_read_whole]
          exact congrArg (some ∘ some) (List.map_congr_left fun q _ => h.frame.other_bytes ext eq found q)
  · funext f
    change (before.external.fileSystem.metadata.modify c.file _).get? f =
      (if f = c.file then _ else _)
    by_cases eq : f = c.file <;>
      simp [Std.TreeMap.getElem?_modify, eq, Ne.symm, view]
  · funext id
    change (before.external.openFiles.openFiles.insert c.entry.openFileId _).get? id =
      (if id = c.entry.openFileId then _ else _)
    by_cases eq : id = c.entry.openFileId
    · subst id
      have found : before.external.openFiles.openFiles[c.entry.openFileId]? = _ := c.openFilePresent
      simp [view, found, len]
    · simp [Std.TreeMap.getElem?_insert, eq, Ne.symm eq, view]

end LinuxUserProofs.VM
