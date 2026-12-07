import LinuxUser.Syscalls.Files.Descriptor

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

def FdOccupancy (a b : FileTable) (limit : Nat) : Prop :=
  ∀ n < limit, a.descriptors[n]?.isSome = b.descriptors[n]?.isSome

theorem fdOccupancy_copy_close {a b : FileTable} (limit : Nat)
    (installed : ∀ n < limit, a.descriptors[n]?.map DescriptorEntry.closeOnExec =
      b.descriptors[n]?.map DescriptorEntry.closeOnExec) :
    FdOccupancy a.copy.closeOnExec b.copy.closeOnExec limit := by
  intro n under
  have bits := installed n under
  simp only [FileTable.closeOnExec, FileTable.copy,
    Std.TreeMap.getElem?_filter']
  cases ja : a.descriptors[n]? <;> cases sb : b.descriptors[n]? <;>
    simp only [ja, sb, Option.map_none, Option.map_some] at bits
  · rfl
  · contradiction
  · contradiction
  · rename_i x y
    have cloexec := Option.some.inj bits
    cases jflag : x.closeOnExec <;> cases sflag : y.closeOnExec <;> simp_all [Option.filter]

theorem FdOccupancy.insert {a b limit} (h : FdOccupancy a b limit) (n : Nat)
    (x y : DescriptorEntry) : FdOccupancy (a.insert n x) (b.insert n y) limit := by
  intro fd under
  by_cases eq : n = fd
  · subst fd; simp [FileTable.insert]
  · have away : compare n fd ≠ .eq := fun same => eq (Nat.compare_eq_eq.mp same)
    cases ord : compare n fd with
    | eq => exact False.elim (away ord)
    | lt | gt => simpa [FileTable.insert, ord] using h fd under

theorem FdOccupancy.erase {a b limit} (h : FdOccupancy a b limit) (n : Nat) :
    FdOccupancy (a.erase n) (b.erase n) limit := by
  intro fd under
  by_cases eq : n = fd
  · subst fd; simp [FileTable.erase]
  · have away : compare n fd ≠ .eq := fun same => eq (Nat.compare_eq_eq.mp same)
    cases ord : compare n fd with
    | eq => exact False.elim (away ord)
    | lt | gt => simpa [FileTable.erase, ord, show (Ordering.lt != Ordering.eq) = true from rfl,
        show (Ordering.gt != Ordering.eq) = true from rfl] using h fd under

private theorem all_equal {α} (xs : List α) {p q : α → Bool} (eq : ∀ k ∈ xs, p k = q k) :
    xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, eq x List.mem_cons_self, ih (fun k h => eq k (List.mem_cons_of_mem x h))]

private theorem lowest_iff {a b limit} (same : FdOccupancy a b limit) (minimum n : Nat) :
    FileTable.LowestFree a limit minimum n ↔ FileTable.LowestFree b limit minimum n := by
  simp only [FileTable.LowestFree, FileTable.lowestFree, Std.TreeMap.get?_eq_getElem?, ← Option.not_isSome]
  by_cases bound : n < limit
  · have checked : (List.range n).all (fun k => decide (k < minimum) || a.descriptors[k]?.isSome) =
        (List.range n).all (fun k => decide (k < minimum) || b.descriptors[k]?.isSome) := by
      apply all_equal
      intro k member
      rw [same k (Nat.lt_trans (List.mem_range.mp member) bound)]
    simp only [same n bound, checked]
  · simp [bound]

private theorem full_iff {a b limit} (same : FdOccupancy a b limit) (minimum : Nat) :
    FileTable.NoFree a limit minimum ↔ FileTable.NoFree b limit minimum := by
  simp only [FileTable.NoFree, Std.TreeMap.get?_eq_getElem?]
  have checked := all_equal (List.range limit) (p := fun k => decide (k < minimum) || a.descriptors[k]?.isSome)
    (q := fun k => decide (k < minimum) || b.descriptors[k]?.isSome)
    (fun k h => by rw [same k (List.mem_range.mp h)])
  rw [checked]

private theorem no_growth {t : FileTable} {limit : Nat} (bound : limit ≤ t.minCapacity)
    (ceiling : Option Nat) (minimum : Nat) (err : FileTable.GrowthError) :
    ¬ DescriptorReservationFailureAllowed t limit ceiling minimum (.growthFailed err) := by
  rintro ⟨under, allowed⟩
  have no : t.mayNeedGrowthAt (t.lowestFreeFrom minimum) = false :=
    decide_eq_false (Nat.not_le_of_lt (Nat.lt_of_lt_of_le under bound))
  cases err <;> simp [FileTable.GrowthError.Allowed, FileTable.GrowthMayBeRefused,
    FileTable.MayNeedGrowthAt, FileTable.growthMayBeRefused, no] at allowed

def reservationResult (table : FileTable) (limit minimum : Nat) (answer : Answer) : Except Stop (List Answer) :=
  match answer with
  | .value n => if FileTable.LowestFree table limit minimum n then .ok [.value n] else .error (.input .invalid)
  | .error e => if e = Errno.EMFILE ∧ FileTable.NoFree table limit minimum then .ok [.error Errno.EMFILE]
      else .error (.input .invalid)
  | _ => .error (.input .invalid)

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

theorem reservation_run (t : FileTable) (limit minimum : Nat) (ceiling : Option Nat)
    (bound : limit ≤ t.minCapacity) (ctx : Context) :
    (DescriptorReservationChoice.toAnswers <$> DescriptorReservationChoice.read t limit ceiling minimum).run ctx =
      match ctx.answers with
      | [] => .error (.input .missing)
      | a :: rest => (reservationResult t limit minimum a).map (fun result => (result, {ctx with answers := rest})) := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  cases answers with
  | nil => rfl
  | cons head rest =>
    have read : readAnswer.run ⟨k, head :: rest, events, growths, cpu⟩ =
        .ok (head, ⟨k, rest, events, growths, cpu⟩) := rfl
    simp only [StateT.run_map, DescriptorReservationChoice.read, StateT.run_bind, read, ok_bind]
    cases head <;> simp only [reservationResult] <;> first | rfl | skip
    · rename_i n
      by_cases h : FileTable.LowestFree t limit minimum n
      · rw [dite_eq_left h, ite_eq_left h]; rfl
      · rw [dite_eq_right h, ite_eq_right h]; rfl
    · rename_i e
      have refuse := no_growth bound ceiling minimum .refused
      have oom := no_growth bound ceiling minimum .outOfMemory
      by_cases emfile : e = Errno.EMFILE
      · subst e
        simp only [ite_true, true_and, refuse, dite_false]
        by_cases full : FileTable.NoFree t limit minimum
        · have yes : DescriptorReservationFailureAllowed t limit ceiling minimum .descriptorTableFull := full
          rw [dite_eq_left yes, ite_eq_left full]; rfl
        · have no : ¬DescriptorReservationFailureAllowed t limit ceiling minimum .descriptorTableFull := full
          rw [dite_eq_right no, ite_eq_right full]; rfl
      · by_cases enomem : e = Errno.ENOMEM <;> simp [emfile, enomem, oom] <;> rfl

theorem paired_reservation {a b limit} (same : FdOccupancy a b limit)
    (left : limit ≤ a.minCapacity) (right : limit ≤ b.minCapacity)
    (minimum : Nat) (jc sc : Option Nat) (j s : Context) (packet : j.answers = s.answers) :
    ∃ r : Except Stop (List Answer × List Answer),
      (DescriptorReservationChoice.toAnswers <$> DescriptorReservationChoice.read a limit jc minimum).run j =
        r.map (fun (x, tail) => (x, {j with answers := tail})) ∧
      (DescriptorReservationChoice.toAnswers <$> DescriptorReservationChoice.read b limit sc minimum).run s =
        r.map (fun (x, tail) => (x, {s with answers := tail})) := by
  rw [reservation_run _ _ _ _ left, reservation_run _ _ _ _ right, packet]
  cases s.answers with
  | nil => exact ⟨.error (.input .missing), rfl, rfl⟩
  | cons head tail =>
    have eq : reservationResult a limit minimum head = reservationResult b limit minimum head := by
      cases head <;> simp [reservationResult, lowest_iff same, full_iff same]
    simp only
    rw [eq]
    cases reservationResult b limit minimum head with
    | ok x => exact ⟨.ok (x,tail), rfl, rfl⟩
    | error e => exact ⟨.error e, rfl, rfl⟩

theorem five_le_minCapacity (t : FileTable) : 5 ≤ t.minCapacity := by
  have base : 5 ≤ max FileTable.initialCapacity t.highWaterMark :=
    Nat.le_trans (by decide) (Nat.le_max_left _ _)
  unfold FileTable.minCapacity
  cases t.descriptors.maxKey? with
  | none => exact base
  | some n => exact Nat.le_trans base (Nat.le_max_left _ _)

end LinuxUserProofs.EngineProjection
