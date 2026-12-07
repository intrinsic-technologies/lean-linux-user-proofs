import LinuxUser.Memory.AddressSpace

open _root_.LinuxUser

namespace LinuxUserProofs.Memory

local macro "page_omega" : tactic =>
  `(tactic| ((try simp only [BackingStore.pagesSpanned, BackingStore.pageSize] at *) <;> omega))

def accessiblePrefixScan (space : AddressSpace) (backing : BackingStore)
    (access : AddressSpace.Access) (address length : Nat) : Nat :=
  let last := space.mappings.toList.foldl (fun last (page, mapping) =>
    let start := page * BackingStore.pageSize
    let stop := start + BackingStore.pageSize
    if start ≤ last && last < stop && mapping.kernelAllows access &&
        mapping.backing.any backing.allocated then min (address + length) stop else last) address
  last - address


variable {α : Type}

private def scanStep (ok : α → Bool) (stop : Nat) (last : Nat) (entry : Nat × α) : Nat :=
  if entry.1 * BackingStore.pageSize ≤ last &&
      last < entry.1 * BackingStore.pageSize + BackingStore.pageSize && ok entry.2 then
    min stop (entry.1 * BackingStore.pageSize + BackingStore.pageSize)
  else last

private def pageByPage (lookup : Nat → Option α) (ok : α → Bool) (stop : Nat) (last : Nat) :
    Nat → Nat
  | 0 => last
  | pages + 1 =>
    if stop ≤ last then last else
    match lookup (last / BackingStore.pageSize) with
    | some mapping =>
      if ok mapping then
        pageByPage lookup ok stop
          (min stop ((last / BackingStore.pageSize + 1) * BackingStore.pageSize)) pages
      else last
    | none => last

private def pagesLeft (stop last : Nat) : Nat :=
  if stop ≤ last then 0 else (stop - 1) / BackingStore.pageSize - last / BackingStore.pageSize + 1

private theorem foldl_scanStep_eq_self (ok : α → Bool) (stop last : Nat)
    (entries : List (Nat × α))
    (fixed : ∀ entry ∈ entries, scanStep ok stop last entry = last) :
    entries.foldl (scanStep ok stop) last = last := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.foldl_cons, fixed entry (List.mem_cons_self ..)]
    exact ih fun other inRest => fixed other (List.mem_cons_of_mem _ inRest)

private theorem scanStep_of_le (ok : α → Bool) (stop last : Nat) (entry : Nat × α)
    (below : last ≤ stop) (ended : stop ≤ last) : scanStep ok stop last entry = last := by
  unfold scanStep
  split
  · rename_i hit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    page_omega
  · rfl

private theorem scanStep_of_ne (ok : α → Bool) (stop last : Nat) (entry : Nat × α)
    (other : entry.1 ≠ last / BackingStore.pageSize) : scanStep ok stop last entry = last := by
  unfold scanStep
  split
  · rename_i hit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    page_omega
  · rfl

private theorem foldl_scanStep_eq_pageByPage (entries : List (Nat × α))
    (lookup : Nat → Option α) (ok : α → Bool) (stop : Nat)
    (ordered : entries.Pairwise fun a b => a.1 < b.1)
    (member : ∀ page mapping, (page, mapping) ∈ entries ↔ lookup page = some mapping) :
    ∀ count last, last ≤ stop → pagesLeft stop last ≤ count →
      entries.foldl (scanStep ok stop) last = pageByPage lookup ok stop last count := by
  intro count
  induction count with
  | zero =>
    intro last below enough
    have ended : stop ≤ last := by
      unfold pagesLeft at enough
      split at enough
      · assumption
      · omega
    exact foldl_scanStep_eq_self ok stop last entries fun entry _ =>
      scanStep_of_le ok stop last entry below ended
  | succ count ih =>
    intro last below enough
    unfold pageByPage
    split
    · rename_i ended
      exact foldl_scanStep_eq_self ok stop last entries fun entry _ =>
        scanStep_of_le ok stop last entry below ended
    · rename_i _
      cases found : lookup (last / BackingStore.pageSize) with
      | none =>
        apply foldl_scanStep_eq_self
        intro entry inside
        apply scanStep_of_ne
        intro same
        have := (member entry.1 entry.2).mp inside
        rw [same, found] at this
        cases this
      | some mapping =>
        dsimp only
        have inside := (member (last / BackingStore.pageSize) mapping).mpr found
        split
        · rename_i allowed
          obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
          have parts := List.pairwise_append.mp ordered
          obtain ⟨_, _, earlier⟩ := parts
          have earlier' : ∀ entry ∈ before, entry.1 < last / BackingStore.pageSize :=
            fun entry inBefore =>
              earlier entry inBefore (last / BackingStore.pageSize, mapping) (List.mem_cons_self ..)
          obtain ⟨next, nextDef⟩ : ∃ next,
              next = min stop ((last / BackingStore.pageSize + 1) * BackingStore.pageSize) :=
            ⟨_, rfl⟩
          have boundary : last / BackingStore.pageSize * BackingStore.pageSize +
              BackingStore.pageSize = (last / BackingStore.pageSize + 1) * BackingStore.pageSize :=
            by page_omega
          have skip (start : Nat) (reached : last ≤ start) :
              before.foldl (scanStep ok stop) start = start := by
            apply foldl_scanStep_eq_self
            intro entry inBefore
            have := earlier' entry inBefore
            unfold scanStep
            split
            · rename_i hit
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
              page_omega
            · rfl
          have first : scanStep ok stop last (last / BackingStore.pageSize, mapping) = next := by
            unfold scanStep
            dsimp only
            have hit : (decide (last / BackingStore.pageSize * BackingStore.pageSize ≤ last) &&
                decide (last < last / BackingStore.pageSize * BackingStore.pageSize +
                  BackingStore.pageSize) && ok mapping) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by page_omega, by page_omega⟩, allowed⟩
            simp only [hit, ↓reduceIte]
            rw [nextDef, boundary]
          have again : scanStep ok stop next (last / BackingStore.pageSize, mapping) = next := by
            unfold scanStep
            dsimp only
            split
            · rw [nextDef, boundary]
            · rfl
          have reached : last ≤ next := by
            rw [nextDef]
            page_omega
          rw [List.foldl_append, List.foldl_cons, skip last (Nat.le_refl _), first]
          have whole := ih next (by rw [nextDef]; exact Nat.min_le_left ..) (by
            unfold pagesLeft at enough ⊢
            rw [nextDef]
            split at enough
            · omega
            · split <;> page_omega)
          rw [List.foldl_append, List.foldl_cons, skip next reached, again] at whole
          rw [← nextDef]
          exact whole
        · rename_i refused
          apply foldl_scanStep_eq_self
          intro entry inList
          by_cases same : entry.1 = last / BackingStore.pageSize
          · have := (member entry.1 entry.2).mp inList
            rw [same, found] at this
            have value : entry.2 = mapping := (Option.some.inj this).symm
            unfold scanStep
            rw [value]
            simp [refused]
          · exact scanStep_of_ne ok stop last entry same

theorem getElem?_mappings (space : AddressSpace) (page : Nat) :
    space.mappings[page]? = space.mapping? page := by
  unfold AddressSpace.mappings AddressSpace.mapping?
  rw [Std.TreeMap.getElem?_filterMap']
  show _ = (space.pages.get? page).bind _
  rw [Std.TreeMap.get?_eq_getElem?]
  cases space.pages[page]? with
  | none => rfl
  | some data =>
    cases space.region? page with
    | none => rfl
    | some found => rfl

theorem accessiblePrefix_go_end (space : AddressSpace) (backing : BackingStore)
    (access : AddressSpace.Access) (address length count : Nat) :
    AddressSpace.accessiblePrefix.go space backing access address length (address + length)
      count = address + length := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold AddressSpace.accessiblePrefix.go
    cases space.mapping? ((address + length) / BackingStore.pageSize) with
    | none => rfl
    | some mapping =>
      dsimp only
      split
      · rw [Nat.min_eq_left (by page_omega)]
        exact ih
      · rfl

private theorem accessiblePrefix_go_eq_pageByPage (space : AddressSpace)
    (backing : BackingStore) (access : AddressSpace.Access) (address length count : Nat) :
    ∀ last, last ≤ address + length →
      AddressSpace.accessiblePrefix.go space backing access address length last count =
        pageByPage space.mapping?
          (fun mapping => mapping.kernelAllows access && mapping.backing.any backing.allocated)
          (address + length) last count := by
  induction count with
  | zero => intro _ _; rfl
  | succ count ih =>
    intro last below
    by_cases ended : address + length ≤ last
    · obtain rfl : last = address + length := Nat.le_antisymm below ended
      rw [accessiblePrefix_go_end]
      unfold pageByPage
      simp
    · unfold AddressSpace.accessiblePrefix.go pageByPage
      simp only [ended, ↓reduceIte]
      cases space.mapping? (last / BackingStore.pageSize) with
      | none => rfl
      | some mapping =>
        dsimp only
        split
        · exact ih _ (Nat.min_le_left ..)
        · rfl

theorem accessiblePrefix_eq_accessiblePrefixScan (space : AddressSpace) (backing : BackingStore)
    (access : AddressSpace.Access) (address length : Nat) :
    space.accessiblePrefix backing access address length =
      accessiblePrefixScan space backing access address length := by
  have scan := foldl_scanStep_eq_pageByPage space.mappings.toList space.mapping?
    (fun mapping => mapping.kernelAllows access && mapping.backing.any backing.allocated)
    (address + length)
    ((Std.TreeMap.ordered_keys_toList (t := space.mappings)).imp fun less =>
      Nat.compare_eq_lt.mp less)
    (fun page mapping => by
      rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, getElem?_mappings])
  have same : (fun last (entry : Nat × AddressSpace.Mapping) =>
      let start := entry.1 * BackingStore.pageSize
      let stop := start + BackingStore.pageSize
      if start ≤ last && last < stop && entry.2.kernelAllows access &&
          entry.2.backing.any backing.allocated then min (address + length) stop else last) =
      scanStep (fun mapping => mapping.kernelAllows access && mapping.backing.any backing.allocated)
        (address + length) := by
    funext last entry
    simp only [scanStep, Bool.and_assoc]
  unfold AddressSpace.accessiblePrefix accessiblePrefixScan
  dsimp only
  rw [same]
  split
  · rename_i empty
    subst empty
    rw [scan 0 address (Nat.le_refl _) (by unfold pagesLeft; simp)]
    simp [pageByPage]
  · rename_i nonempty
    rw [accessiblePrefix_go_eq_pageByPage _ _ _ _ _ _ _ (Nat.le_add_right ..),
      ← scan _ address (Nat.le_add_right ..) (by
        unfold pagesLeft
        split <;> page_omega)]

end LinuxUserProofs.Memory
