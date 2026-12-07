import LinuxUserProofs.VM.LoadImage
import LinuxUser.Syscalls.Files.Effects

namespace LinuxUserProofs.VM

open LinuxUser

abbrev FilePageMap := Std.TreeMap Nat BackingStore.PageId compare

theorem fileByte_of_page {pages : FilePageMap} {q p : Nat} (b : BackingStore)
    (found : pages[q / BackingStore.pageSize]? = some p) :
    FileContents.byte pages b q = b.read p (q % BackingStore.pageSize) := by
  simp only [FileContents.byte, Std.TreeMap.get?_eq_getElem?, found]

theorem fileByte_of_hole {pages : FilePageMap} {q : Nat} (b : BackingStore)
    (hole : pages[q / BackingStore.pageSize]? = none) : FileContents.byte pages b q = 0 := by
  simp only [FileContents.byte, Std.TreeMap.get?_eq_getElem?, hole]

structure FilePageLayout (b : BackingStore) (pages : FilePageMap) : Prop where
  allocated : ∀ {i p : Nat}, pages[i]? = some p → p < b.nextPage
  unique : ∀ {i j p : Nat}, pages[i]? = some p → pages[j]? = some p → i = j

structure FilePagesExtended (b : BackingStore) (pages : FilePageMap)
    (b' : BackingStore) (pages' : FilePageMap) : Prop where
  layout : FilePageLayout b' pages'
  grows : b.nextPage ≤ b'.nextPage
  keeps : ∀ {i p : Nat}, pages[i]? = some p → pages'[i]? = some p
  fresh : ∀ {i p : Nat}, pages'[i]? = some p → pages[i]? = some p ∨ b.nextPage ≤ p
  outside : ∀ p, (∀ (i : Nat), pages'[i]? ≠ some p) → ∀ off, off < BackingStore.pageSize →
    b'.read p off = b.read p off

private theorem FilePagesExtended.refl {b pages} (h : FilePageLayout b pages) :
    FilePagesExtended b pages b pages :=
  ⟨h, Nat.le_refl _, id, Or.inl, fun _ _ _ _ => rfl⟩

private theorem FilePagesExtended.trans {b₀ pages₀ b₁ pages₁ b₂ pages₂}
    (a : FilePagesExtended b₀ pages₀ b₁ pages₁) (b : FilePagesExtended b₁ pages₁ b₂ pages₂) :
    FilePagesExtended b₀ pages₀ b₂ pages₂ where
  layout := b.layout
  grows := Nat.le_trans a.grows b.grows
  keeps h := b.keeps (a.keeps h)
  fresh h := (b.fresh h).elim a.fresh (fun le => .inr (Nat.le_trans a.grows le))
  outside p away off lt := (b.outside p away off lt).trans
    (a.outside p (fun i h => away i (b.keeps h)) off lt)

private def storeFileByte (b : BackingStore) (pages : FilePageMap) (pos : Nat) (v : UInt8) :
    BackingStore × FilePageMap :=
  let index := pos / BackingStore.pageSize
  let off := pos % BackingStore.pageSize
  match pages.get? index with
  | some p => (b.write p off v, pages)
  | none =>
    let (p, next) := b.allocate 1
    ((next.clearPages p 1).write p off v, pages.insert index p)

private theorem storeFileByte_spec (b : BackingStore) (pages : FilePageMap) (pos : Nat) (v : UInt8)
    (layout : FilePageLayout b pages) :
    let (b', pages') := storeFileByte b pages pos v
    FilePagesExtended b pages b' pages' ∧ ∀ q, FileContents.byte pages' b' q =
      if pos = q then v else FileContents.byte pages b q := by
  let i := pos / BackingStore.pageSize
  have off (n : Nat) : n % BackingStore.pageSize < BackingStore.pageSize := Nat.mod_lt _ (by decide)
  have addr {x y : Nat} (h : x / BackingStore.pageSize = y / BackingStore.pageSize) :
      x % BackingStore.pageSize = y % BackingStore.pageSize ↔ x = y := by
    change x / 4096 = y / 4096 at h
    change x % 4096 = y % 4096 ↔ x = y
    omega
  unfold storeFileByte
  simp only [Std.TreeMap.get?_eq_getElem?]
  cases hit : pages[pos / BackingStore.pageSize]? with
  | some p =>
    dsimp only
    constructor
    · refine ⟨⟨layout.allocated, layout.unique⟩, Nat.le_refl _, id, Or.inl, ?_⟩
      intro r away o lt
      have ne : p ≠ r := fun eq => away _ (eq ▸ hit)
      simp [Memory.read_write _ _ _ _ _ _ (off pos) lt, ne]
    · intro q
      simp only [FileContents.byte, Std.TreeMap.get?_eq_getElem?]
      by_cases eq : pos = q
      · subst q
        simp [hit, Memory.read_write _ _ _ _ _ _ (off pos) (off pos)]
      · rw [ite_eq_right eq]
        cases other : pages[q / BackingStore.pageSize]? with
        | none => rfl
        | some r =>
          have ne : (p, pos % BackingStore.pageSize) ≠ (r, q % BackingStore.pageSize) := by
            intro pair
            have hp := congrArg Prod.fst pair
            change p = r at hp
            subst r
            exact eq ((addr (layout.unique hit other)).mp (congrArg Prod.snd pair))
          exact (Memory.read_write _ _ _ _ _ _ (off pos) (off q)).trans (ite_eq_right ne)
  | none =>
    let next : BackingStore := { b with nextPage := b.nextPage + 1 }
    let clear := next.clearPages b.nextPage 1
    change FilePagesExtended b pages (clear.write b.nextPage _ v) (pages.insert i b.nextPage) ∧ _
    have lookup (j : Nat) : (pages.insert i b.nextPage)[j]? =
        (if i = j then some b.nextPage else pages[j]?) := by simp [Std.TreeMap.getElem?_insert]
    have old {j p : Nat} (h : pages[j]? = some p) : i ≠ j := by
      rintro rfl
      rw [hit] at h
      contradiction
    have zero (o : Nat) (lt : o < BackingStore.pageSize) : clear.read b.nextPage o = 0 :=
      read_clearPages_inside next _ 1 _ _ lt (by omega)
    have outside {p : Nat} (ne : b.nextPage ≠ p) (o : Nat) (lt : o < BackingStore.pageSize) :
        clear.read p o = b.read p o := read_clearPages_outside next b.nextPage 1 p o lt
          (fun ⟨lo, hi⟩ => ne (Nat.le_antisymm lo (Nat.le_of_lt_succ hi)))
    constructor
    · constructor
      · constructor
        · intro j p h
          rw [lookup] at h
          change p < b.nextPage + 1
          split at h
          · cases h; omega
          · exact Nat.lt_succ_of_lt (layout.allocated h)
        · intro j k p hj hk
          rw [lookup] at hj hk
          split at hj <;> split at hk
          · grind
          · cases hj; have := layout.allocated hk; omega
          · cases hk; have := layout.allocated hj; omega
          · exact layout.unique hj hk
      · exact Nat.le_succ _
      · intro j p h
        simpa [lookup, old h] using h
      · intro j p h
        rw [lookup] at h
        split at h
        · cases h; exact .inr (Nat.le_refl _)
        · exact .inl h
      · intro p away o lt
        have ne : b.nextPage ≠ p := by
          intro eq
          exact away i (by simp [eq])
        rw [Memory.read_write _ _ _ _ _ _ (off pos) lt]
        simpa [ne] using outside ne o lt
    · intro q
      change FileContents.byte (pages.insert i b.nextPage) (clear.write b.nextPage _ v) q = _
      simp only [FileContents.byte, Std.TreeMap.get?_eq_getElem?, lookup]
      by_cases same : i = q / BackingStore.pageSize
      · rw [ite_eq_left same, ← same, show pages[i]? = none from hit]
        simp only [Memory.read_write _ _ _ _ _ _ (off pos) (off q), Prod.mk.injEq,
          true_and, addr same, zero _ (off q)]
      · rw [ite_eq_right same, ite_eq_right (show pos ≠ q from fun eq => same (eq ▸ rfl))]
        cases other : pages[q / BackingStore.pageSize]? with
        | none => rfl
        | some p =>
          have ne : b.nextPage ≠ p := Nat.ne_of_gt (layout.allocated other)
          simp [Memory.read_write _ _ _ _ _ _ (off pos) (off q), ne, outside ne _ (off q)]

def fileWriteByteAt (old : Nat → UInt8) (pos : Nat) (bytes : List UInt8) (q : Nat) : UInt8 :=
  if q < pos then old q else bytes[q - pos]?.getD (old q)

private theorem storeFileBytes_spec (pos : Nat) :
    ∀ (bytes : List UInt8) (start : Nat) (b : BackingStore) (pages : FilePageMap),
    FilePageLayout b pages →
    let (b', pages') := (bytes.zipIdx start).foldl
      (fun state bv => storeFileByte state.1 state.2 (pos + bv.2) bv.1) (b, pages)
    FilePagesExtended b pages b' pages' ∧ ∀ q, FileContents.byte pages' b' q =
      fileWriteByteAt (FileContents.byte pages b) (pos + start) bytes q := by
  intro bytes
  induction bytes with
  | nil =>
    intro start b pages h
    exact ⟨.refl h, fun q => by simp [fileWriteByteAt]⟩
  | cons v tail ih =>
    intro start b pages h
    simp only [List.zipIdx_cons, List.foldl_cons]
    generalize hs : storeFileByte b pages (pos + start) v = pair
    obtain ⟨b₁, pages₁⟩ := pair
    have one := storeFileByte_spec b pages (pos + start) v h
    rw [hs] at one
    obtain ⟨first, byte⟩ := one
    obtain ⟨rest, bytes⟩ := ih (start + 1) b₁ pages₁ first.layout
    refine ⟨first.trans rest, fun q => ?_⟩
    rw [bytes]
    simp only [fileWriteByteAt, byte]
    by_cases before : q < pos + start
    · simp [before, show q < pos + (start + 1) by omega, show pos + start ≠ q by omega]
    by_cases same : pos + start = q
    · subst q; simp [show pos + start < pos + (start + 1) by omega]
    have idx : q - (pos + start) = (q - (pos + (start + 1))) + 1 := by omega
    simp [before, same, show ¬q < pos + (start + 1) by omega, idx]

def NoFileMappings (k : KernelData) (file : FileId) : Prop :=
  ∀ entry ∈ k.spaces.toList, ∀ pair ∈ entry.2.mappings.toList,
    ∀ page, pair.2.kind.filePage? = some page → page.file ≠ file

private theorem foldl_unchanged {α β : Type} (xs : List α) (f : β → α → β) (b : β)
    (step : ∀ x ∈ xs, f b x = b) : xs.foldl f b = b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, step x (by simp)]
    exact ih fun y hy => step y (by simp [hy])

theorem syncFile_of_unmapped (k : KernelData) (file : FileId) (unmapped : NoFileMappings k file) :
    k.syncFile file = k := by
  unfold KernelData.syncFile
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  suffices empty : List.foldl _ [] k.spaces.toList = ([] : List Nat) by rw [empty]; rfl
  apply foldl_unchanged
  intro entry member
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply foldl_unchanged
  intro pair present
  cases found : pair.2.kind.filePage? with
  | none => rfl
  | some page => simp [unmapped entry member pair present page found]

theorem writeFile_pages {k : KernelData} {file : FileId} {size : Nat} {pages : FilePageMap}
    (found : k.fileSystem.contents.get? file = some (.known size pages))
    (layout : FilePageLayout k.backing pages) (unmapped : NoFileMappings k file)
    (pos : Nat) {bytes : List UInt8} (nonempty : bytes ≠ []) :
    ∃ b' pages', k.writeFile file pos bytes =
        { k with backing := b', fileSystem :=
            k.fileSystem.setContents file (.known (max size (pos + bytes.length)) pages') } ∧
      FilePagesExtended k.backing pages b' pages' ∧ ∀ q, FileContents.byte pages' b' q =
        fileWriteByteAt (FileContents.byte pages k.backing) pos bytes q := by
  have spec := storeFileBytes_spec pos bytes 0 k.backing pages layout
  unfold KernelData.writeFile
  simp only [List.isEmpty_iff, nonempty, ↓reduceIte, found]
  generalize result : List.foldl _ _ bytes.zipIdx = state
  obtain ⟨b', pages'⟩ := state
  refine ⟨b', pages', syncFile_of_unmapped _ file unmapped, ?_⟩
  change bytes.zipIdx.foldl (fun state bv => storeFileByte state.1 state.2 (pos + bv.2) bv.1)
    (k.backing, pages) = (b', pages') at result
  rw [result] at spec
  simpa only [Nat.add_zero] using spec

end LinuxUserProofs.VM
