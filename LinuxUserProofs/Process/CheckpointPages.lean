import LinuxUserProofs.Process.MmapPair

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUserProofs.VM

private def fileLinks (size : Nat) (left right : Std.TreeMap Nat BackingStore.PageId) (p q : Nat) : Prop :=
  ∃ i < BackingStore.pageCount size, left[i]? = some p ∧ right[i]? = some q

def PageRenaming.filePages {left right : Std.TreeMap Nat BackingStore.PageId} (size : Nat)
    (jl : ∀ {i k p : Nat}, left[i]? = some p → left[k]? = some p → i = k)
    (sl : ∀ {i k q : Nat}, right[i]? = some q → right[k]? = some q → i = k) : PageRenaming where
  maps := fileLinks size left right
  uniqueRight := by
    rintro p q r ⟨i,_,ip,iq⟩ ⟨n,_,np,nr⟩
    obtain rfl := jl ip np
    exact Option.some.inj (iq.symm.trans nr)
  uniqueLeft := by
    rintro p q r ⟨i,_,ip,ir⟩ ⟨n,_,nq,nr⟩
    obtain rfl := sl ir nr
    exact Option.some.inj (ip.symm.trans nq)

structure FilePagesMatch (rho : PageRenaming) (size : Nat) (left right : Std.TreeMap Nat BackingStore.PageId)
    (j s : BackingStore) : Prop where
  populated : ∀ i < BackingStore.pageCount size, ∃ p q, left[i]? = some p ∧ right[i]? = some q ∧
    rho.maps p q ∧ ∀ off : Fin BackingStore.pageSize, j.read p off = s.read q off

theorem FilePagesMatch.dense {rho size left right j s} (h : FilePagesMatch rho size left right j s) :
    (∀ i < BackingStore.pageCount size, (left.get? i).isSome = true) ∧
    (∀ i < BackingStore.pageCount size, (right.get? i).isSome = true) := by
  constructor <;> intro i range
  · obtain ⟨p,_,found,_⟩ := h.populated i range
    exact Option.isSome_iff_exists.mpr ⟨p,found⟩
  · obtain ⟨_,q,_,found,_⟩ := h.populated i range
    exact Option.isSome_iff_exists.mpr ⟨q,found⟩

private theorem fileBytes {size bytes} {left right : Std.TreeMap Nat BackingStore.PageId} {j s : BackingStore}
    (jr : FileContents.read (.known size left) j 0 size = some bytes)
    (sr : FileContents.read (.known size right) s 0 size = some bytes)
    (jc : ∀ pos, size ≤ pos → FileContents.byte left j pos = 0)
    (sc : ∀ pos, size ≤ pos → FileContents.byte right s pos = 0) (pos : Nat) :
    FileContents.byte left j pos = FileContents.byte right s pos := by
  by_cases inside : pos < size
  · have arr : (List.range size).map (FileContents.byte left j) =
        (List.range size).map (FileContents.byte right s) := by
      simpa [FileContents.read] using jr.trans sr.symm
    have atByte := congrArg (fun xs : List UInt8 => xs[pos]?) arr
    simpa [List.getElem?_range,inside] using atByte
  · exact (jc pos (by omega)).trans (sc pos (by omega)).symm

theorem matching_file_pages {j s size bytes} {left right : Std.TreeMap Nat BackingStore.PageId}
    (joint : ∀ {i k p : Nat}, left[i]? = some p → left[k]? = some p → i = k)
    (solo : ∀ {i k q : Nat}, right[i]? = some q → right[k]? = some q → i = k)
    (jc : ∀ pos, size ≤ pos → FileContents.byte left j pos = 0)
    (sc : ∀ pos, size ≤ pos → FileContents.byte right s pos = 0)
    (jd : ∀ i < BackingStore.pageCount size, (left.get? i).isSome = true)
    (sd : ∀ i < BackingStore.pageCount size, (right.get? i).isSome = true)
    (jr : FileContents.read (.known size left) j 0 size = some bytes)
    (sr : FileContents.read (.known size right) s 0 size = some bytes) :
    FilePagesMatch (PageRenaming.filePages size joint solo) size left right j s := by
  constructor
  intro i range
  obtain ⟨p,jp⟩ := Option.isSome_iff_exists.mp (jd i range)
  obtain ⟨q,sq⟩ := Option.isSome_iff_exists.mp (sd i range)
  refine ⟨p,q,jp,sq,⟨i,range,jp,sq⟩,?_⟩
  intro off
  let pos := i * BackingStore.pageSize + off.val
  have div : pos / BackingStore.pageSize = i :=
    LinuxUserProofs.Memory.pageOf_eq_of_lt _ _ off.isLt
  have mod : pos % BackingStore.pageSize = off.val :=
    LinuxUserProofs.Memory.val_offsetOf_of_lt _ _ off.isLt
  simpa only [FileContents.byte,div,mod,jp,sq] using fileBytes jr sr jc sc pos

theorem ChildSpace.seedFilePages {j s left right size a b jb sb count}
    {file : PageRenaming} (image : ChildSpace (PageRenaming.allocation jb sb count) a b j s)
    (pages : FilePagesMatch file size left right j s)
    (oldJ : ∀ {i p : Nat}, left[i]? = some p → p < jb) (oldS : ∀ {i q : Nat}, right[i]? = some q → q < sb) :
    let ren := file.extend jb sb count
    ChildSpace ren a b j s ∧ FilePagesMatch ren size left right j s := by
  refine ⟨{ image with backed := ?_ },⟨?_⟩⟩
  · intro v p q pi qi lp lq bp bq
    obtain ⟨pair,reads⟩ := image.backed v p q pi qi lp lq bp bq
    exact ⟨.inr pair,reads⟩
  · intro i range
    obtain ⟨p,q,jp,sq,old,reads⟩ := pages.populated i range
    exact ⟨p,q,jp,sq,.inl ⟨oldJ jp,oldS sq,old⟩,reads⟩

theorem FilePagesMatch.allocate {rho size left right j s} (h : FilePagesMatch rho size left right j s)
    (jl : ∀ {i p : Nat}, left[i]? = some p → p < j.nextPage)
    (sl : ∀ {i q : Nat}, right[i]? = some q → q < s.nextPage) (count : Nat) :
    FilePagesMatch (rho.extend j.nextPage s.nextPage count) size left right
      ((j.allocate count).2.clearPages j.nextPage count) ((s.allocate count).2.clearPages s.nextPage count) := by
  constructor
  intro i range
  obtain ⟨p,q,jp,sq,old,reads⟩ := h.populated i range
  have lowJ := jl jp
  have lowS := sl sq
  refine ⟨p,q,jp,sq,.inl ⟨lowJ,lowS,old⟩,fun off => ?_⟩
  rw [VM.read_clearPages_outside _ _ _ _ _ off.isLt (by omega),
    VM.read_clearPages_outside _ _ _ _ _ off.isLt (by omega)]
  exact reads off

end LinuxUserProofs.EngineProjection
