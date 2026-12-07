import LinuxUserProofs.Process.KillFrame

namespace LinuxUserProofs.TwoProcessFrame

def beforeSignalDelivery {α : Type} (sent liveBefore delivered liveAfter : α → Bool)
    (edges : List α) : Option (List α) := do
  let before := edges.takeWhile fun e => !sent e
  let rest := edges.drop before.length
  let send ← rest.head?
  guard (liveBefore send)
  let pending := rest.takeWhile fun e => !delivered e
  let _ ← rest[pending.length]?
  guard (pending.all liveAfter)
  return before ++ pending

private theorem takeUntil {α : Type} (test : α → Bool) (beforeSend : List α) (e : α) (tail : List α)
    (quiet : ∀ x ∈ beforeSend, test x = false) (hit : test e = true) :
    (beforeSend ++ e :: tail).takeWhile (fun x => !test x) = beforeSend := by
  induction beforeSend with
  | nil => simp [hit]
  | cons x xs ih =>
    simp [quiet x List.mem_cons_self,
      ih (fun y h => quiet y (List.mem_cons_of_mem _ h))]

theorem beforeSignalDelivery_immediate {α : Type} (sent liveBefore delivered liveAfter : α → Bool)
    (beforeSend : List α) (e : α) (tail : List α) (quiet : ∀ x ∈ beforeSend, sent x = false)
    (send : sent e = true) (alive : liveBefore e = true) (hit : delivered e = true) :
    beforeSignalDelivery sent liveBefore delivered liveAfter (beforeSend ++ e :: tail) = some beforeSend := by
  simp [beforeSignalDelivery, takeUntil sent beforeSend e tail quiet send, alive, hit, guard]

theorem beforeSignalDelivery_pending {α : Type} (sent liveBefore delivered liveAfter : α → Bool)
    (beforeSend : List α) (send : α) (between : List α) (delivery : α) (tail : List α)
    (quiet : ∀ x ∈ beforeSend, sent x = false) (first : sent send = true) (alive : liveBefore send = true)
    (pending : ∀ x ∈ send :: between, delivered x = false)
    (survives : ∀ x ∈ send :: between, liveAfter x = true) (hit : delivered delivery = true) :
    beforeSignalDelivery sent liveBefore delivered liveAfter (beforeSend ++ send :: (between ++ delivery :: tail)) =
      some (beforeSend ++ send :: between) := by
  have wait := takeUntil delivered (send :: between) delivery tail pending hit
  have held : (send :: between).all liveAfter = true := List.all_eq_true.mpr survives
  simp only [beforeSignalDelivery, takeUntil sent beforeSend send _ quiet first, List.drop_left,
    List.head?_cons, alive, guard, pure, bind, Option.bind]
  simp only [List.cons_append] at wait
  simp [wait, held]

theorem beforeSignalDelivery_retired {α : Type} (sent liveBefore delivered liveAfter : α → Bool)
    (beforeSend : List α) (e : α) (tail : List α) (quiet : ∀ x ∈ beforeSend, sent x = false)
    (send : sent e = true) (retired : liveBefore e = false) :
    beforeSignalDelivery sent liveBefore delivered liveAfter (beforeSend ++ e :: tail) = none := by
  simp [beforeSignalDelivery, takeUntil sent beforeSend e tail quiet send, retired, guard]

end LinuxUserProofs.TwoProcessFrame
