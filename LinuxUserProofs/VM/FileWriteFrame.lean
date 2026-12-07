import LinuxUserProofs.VM.FileWritePages
import LinuxUserProofs.VM.SyscallCommon

namespace LinuxUserProofs.VM

open LinuxUser

def ApartFromFile (b : BackingStore) (pages : FilePageMap) (p : Nat) : Prop :=
  p < b.nextPage ∧ ∀ i : Nat, pages[i]? ≠ some p

theorem FilePagesExtended.apart {b pages b' pages'} (h : FilePagesExtended b pages b' pages')
    {p : Nat} (free : ApartFromFile b pages p) : ApartFromFile b' pages' p :=
  ⟨Nat.lt_of_lt_of_le free.1 h.grows, fun i found =>
    (h.fresh found).elim (free.2 i) (Nat.not_le_of_gt free.1)⟩

structure FileWriteInvariant (k : KernelData) (file : FileId) (size : Nat) (pages : FilePageMap) :
    Prop where
  contents : k.fileSystem.contents.get? file = some (.known size pages)
  layout : FilePageLayout k.backing pages
  canonical : ∀ q, size ≤ q → FileContents.byte pages k.backing q = 0
  other : ∀ f, f ≠ file → ∀ n (ps : FilePageMap), k.fileSystem.contents.get? f =
    some (.known n ps) → ∀ {i p : Nat}, ps[i]? = some p → ApartFromFile k.backing pages p
  mapped : ∀ sid space, k.space? sid = some space → ∀ a p, backingPage space a = some p →
    ApartFromFile k.backing pages p
  unmapped : NoFileMappings k file

theorem FileWriteInvariant.congr {k k' : KernelData} {file size pages}
    (h : FileWriteInvariant k file size pages) (backing : k'.backing = k.backing)
    (contents : k'.fileSystem.contents = k.fileSystem.contents) (spaces : k'.spaces = k.spaces) :
    FileWriteInvariant k' file size pages := by
  refine ⟨contents ▸ h.contents, backing ▸ h.layout, backing ▸ h.canonical, ?_, ?_, ?_⟩
  · simpa only [contents, backing] using h.other
  · simpa only [KernelData.space?, spaces, backing] using h.mapped
  · simpa only [NoFileMappings, spaces] using h.unmapped

theorem fileWriteByteAt_outside (old : Nat → UInt8) (pos : Nat) (bytes : List UInt8)
    (q : Nat) (outside : q < pos ∨ pos + bytes.length ≤ q) :
    fileWriteByteAt old pos bytes q = old q := by
  unfold fileWriteByteAt
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

theorem FilePagesExtended.unchanged_page {b pages b' pages'} (ext : FilePagesExtended b pages b' pages')
    {pos : Nat} {bytes : List UInt8} (written : ∀ q, FileContents.byte pages' b' q =
      fileWriteByteAt (FileContents.byte pages b) pos bytes q)
    (p off : Nat) (lt : off < BackingStore.pageSize)
    (away : ∀ i : Nat, pages'[i]? = some p → pages[i]? = some p ∧
      (i * BackingStore.pageSize + off < pos ∨ pos + bytes.length ≤ i * BackingStore.pageSize + off)) :
    b'.read p off = b.read p off := by
  by_cases owned : ∃ i : Nat, pages'[i]? = some p
  · obtain ⟨i, found⟩ := owned
    obtain ⟨old, outside⟩ := away i found
    have eq := (written _).trans (fileWriteByteAt_outside _ _ _ _ outside)
    have div : (i * BackingStore.pageSize + off) / BackingStore.pageSize = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt lt, Nat.add_zero]
    have mod : (i * BackingStore.pageSize + off) % BackingStore.pageSize = off := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt lt]
    rw [fileByte_of_page b' (div ▸ found), fileByte_of_page b (div ▸ old), mod] at eq
    exact eq
  · exact ext.outside p (fun i h => owned ⟨i, h⟩) off lt

theorem FileWriteInvariant.write {k : KernelData} {file size pages}
    (h : FileWriteInvariant k file size pages) (pos : Nat) {bytes : List UInt8}
    (nonempty : bytes ≠ []) :
    ∃ b' pages', k.writeFile file pos bytes =
        { k with backing := b', fileSystem :=
            k.fileSystem.setContents file (.known (max size (pos + bytes.length)) pages') } ∧
      FileWriteInvariant (k.writeFile file pos bytes) file (max size (pos + bytes.length)) pages' ∧
      FilePagesExtended k.backing pages b' pages' ∧ ∀ q, FileContents.byte pages' b' q =
        fileWriteByteAt (FileContents.byte pages k.backing) pos bytes q := by
  obtain ⟨b', pages', step, ext, written⟩ := writeFile_pages h.contents h.layout h.unmapped pos nonempty
  refine ⟨b', pages', step, ?_, ext, written⟩
  rw [step]
  constructor
  · simp [FileSystem.setContents]
  · exact ext.layout
  · intro q past
    rw [written, fileWriteByteAt_outside _ _ _ _ (.inr (by omega)), h.canonical q (by omega)]
  · intro f ne n ps found i p page
    have old : k.fileSystem.contents.get? f = some (.known n ps) := by
      simpa [FileSystem.setContents, Std.TreeMap.getElem?_insert, Ne.symm ne] using found
    exact ext.apart (h.other f ne n ps old page)
  · intro sid space found a p cell
    exact ext.apart (h.mapped sid space found a p cell)
  · exact h.unmapped

theorem FileWriteInvariant.mapped_bytes {k : KernelData} {file size pages}
    (h : FileWriteInvariant k file size pages) {b' pages'} (ext : FilePagesExtended k.backing pages b' pages')
    {sid space} (found : k.space? sid = some space) (a : Nat) :
    Memory.byte space b' a = Memory.byte space k.backing a := by
  unfold Memory.byte
  rw [location_eq_backingPage]
  cases cell : backingPage space a with
  | none => rfl
  | some p =>
    exact ext.outside p (ext.apart (h.mapped sid space found a p cell)).2 _
      (Nat.mod_lt _ (by decide))

theorem FileWriteInvariant.other_bytes {k : KernelData} {file size pages}
    (h : FileWriteInvariant k file size pages) {b' pages'} (ext : FilePagesExtended k.backing pages b' pages')
    {f n ps} (ne : f ≠ file) (found : k.fileSystem.contents.get? f = some (.known n ps)) (q : Nat) :
    FileContents.byte ps b' q = FileContents.byte ps k.backing q := by
  cases cell : ps[q / BackingStore.pageSize]? with
  | none => rw [fileByte_of_hole _ cell, fileByte_of_hole _ cell]
  | some p =>
    rw [fileByte_of_page _ cell, fileByte_of_page _ cell]
    exact ext.outside p (ext.apart (h.other f ne n ps found cell)).2 _
      (Nat.mod_lt _ (by decide))

end LinuxUserProofs.VM
