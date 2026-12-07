import LinuxUserProofs.VM.Machine

namespace X86Proofs

inductive TraceEnd where
  | exhausted
  | rejected
  | stuck
  | stopped
  deriving DecidableEq

def RunEnd.toTraceEnd : RunEnd → TraceEnd
  | .exhausted => .exhausted
  | .rejected => .rejected
  | .stuck => .stuck

structure Trace (State Event : Type) where
  state : State
  events : List Event
  ending : TraceEnd

namespace DecisionSemantics

variable {Decision Event α : Type} (L : DecisionSemantics Decision Event)
  (stop : List Event → Bool)

def trace : L.State → List Decision → Trace L.State Event
  | state, [] => ⟨state, [], .exhausted⟩
  | state, decision :: rest =>
    match L.step state decision with
    | .next next events =>
      if stop events then ⟨next, events, .stopped⟩
      else
        let later := trace next rest
        { later with events := events ++ later.events }
    | .reject => ⟨state, [], .rejected⟩
    | .stuck => ⟨state, [], .stuck⟩

def records (obs : L.State → Decision → List α) : L.State → List Decision → List α
  | _, [] => []
  | state, decision :: rest =>
    match L.step state decision with
    | .next next events => obs state decision ++ (if stop events then [] else records obs next rest)
    | .reject => []
    | .stuck => []

variable {L} {stop} {state next : L.State} {decision : Decision} {rest : List Decision}
  {events : List Event}

@[simp] theorem trace_nil : L.trace stop state [] = ⟨state, [], .exhausted⟩ := rfl

theorem trace_cons_stop (h : L.step state decision = .next next events) (hs : stop events = true) :
    L.trace stop state (decision :: rest) = ⟨next, events, .stopped⟩ := by
  simp only [trace, h, hs, ↓reduceIte]

theorem trace_cons_next (h : L.step state decision = .next next events)
    (hs : stop events = false) :
    L.trace stop state (decision :: rest) =
      { L.trace stop next rest with events := events ++ (L.trace stop next rest).events } := by
  simp only [trace, h, hs, Bool.false_eq_true, ↓reduceIte]

theorem trace_cons_reject (h : L.step state decision = .reject) :
    L.trace stop state (decision :: rest) = ⟨state, [], .rejected⟩ := by
  simp only [trace, h]

theorem trace_cons_stuck (h : L.step state decision = .stuck) :
    L.trace stop state (decision :: rest) = ⟨state, [], .stuck⟩ := by
  simp only [trace, h]

@[simp] theorem records_nil (obs : L.State → Decision → List α) :
    L.records stop obs state [] = [] := rfl

theorem records_cons_next (obs : L.State → Decision → List α)
    (h : L.step state decision = .next next events) :
    L.records stop obs state (decision :: rest) =
      obs state decision ++ (if stop events then [] else L.records stop obs next rest) := by
  simp only [records, h]

theorem records_cons_reject (obs : L.State → Decision → List α)
    (h : L.step state decision = .reject) : L.records stop obs state (decision :: rest) = [] := by
  simp only [records, h]

theorem records_cons_stuck (obs : L.State → Decision → List α)
    (h : L.step state decision = .stuck) : L.records stop obs state (decision :: rest) = [] := by
  simp only [records, h]

theorem trace_of_ne_stopped (state : L.State) (decisions : List Decision)
    (h : (L.trace stop state decisions).ending ≠ .stopped) :
    L.trace stop state decisions =
      ⟨(L.run state decisions).state, (L.run state decisions).events,
        (L.run state decisions).ending.toTraceEnd⟩ := by
  induction decisions generalizing state with
  | nil => rfl
  | cons d rest ih =>
    cases hstep : L.step state d with
    | next y ev =>
      cases hs : stop ev with
      | true => rw [trace_cons_stop hstep hs] at h; exact absurd rfl h
      | false =>
        rw [trace_cons_next hstep hs] at h ⊢
        rw [DecisionSemantics.run_cons_next hstep, ih y h]
    | reject => rw [trace_cons_reject hstep, DecisionSemantics.run_cons_reject hstep]; rfl
    | stuck => rw [trace_cons_stuck hstep, DecisionSemantics.run_cons_stuck hstep]; rfl

theorem trace_of_stopped (state : L.State) (decisions : List Decision)
    (h : (L.trace stop state decisions).ending = .stopped) :
    ∃ n, n < decisions.length ∧
      L.run state (decisions.take (n + 1)) =
        ⟨(L.trace stop state decisions).state, (L.trace stop state decisions).events,
          .exhausted⟩ := by
  induction decisions generalizing state with
  | nil => exact nomatch h
  | cons d rest ih =>
    cases hstep : L.step state d with
    | next y ev =>
      cases hs : stop ev with
      | true =>
        refine ⟨0, by simp, ?_⟩
        rw [trace_cons_stop hstep hs, List.take_succ_cons, List.take_zero,
          DecisionSemantics.run_cons_next hstep]
        simp
      | false =>
        rw [trace_cons_next hstep hs] at h ⊢
        obtain ⟨n, hn, hrun⟩ := ih y h
        refine ⟨n + 1, by simpa using hn, ?_⟩
        rw [List.take_succ_cons, DecisionSemantics.run_cons_next hstep, hrun]
    | reject => rw [trace_cons_reject hstep] at h; exact nomatch h
    | stuck => rw [trace_cons_stuck hstep] at h; exact nomatch h

end DecisionSemantics

namespace Lockstep

variable {Decision Event α : Type} {lo hi : DecisionSemantics Decision Event}
  {R : hi.State → lo.State → Prop}

theorem trace (sim : Lockstep lo hi R) (stop : List Event → Bool) {x : hi.State} {a : lo.State}
    (h : R x a) (decisions : List Decision) (hstuck : (hi.trace stop x decisions).ending ≠ .stuck) :
    (lo.trace stop a decisions).ending = (hi.trace stop x decisions).ending ∧
      (lo.trace stop a decisions).events = (hi.trace stop x decisions).events ∧
      R (hi.trace stop x decisions).state (lo.trace stop a decisions).state := by
  induction decisions generalizing x a with
  | nil => exact ⟨rfl, rfl, h⟩
  | cons d rest ih =>
    cases hstep : hi.step x d with
    | next y ev =>
      obtain ⟨b, hb, hyb⟩ := sim.next h hstep
      cases hs : stop ev with
      | true =>
        rw [DecisionSemantics.trace_cons_stop hstep hs,
          DecisionSemantics.trace_cons_stop hb hs]
        exact ⟨rfl, rfl, hyb⟩
      | false =>
        rw [DecisionSemantics.trace_cons_next hstep hs] at hstuck ⊢
        rw [DecisionSemantics.trace_cons_next hb hs]
        obtain ⟨hend, hevents, hrel⟩ := ih hyb hstuck
        exact ⟨hend, by simp only [hevents], hrel⟩
    | reject =>
      rw [DecisionSemantics.trace_cons_reject hstep,
        DecisionSemantics.trace_cons_reject (sim.reject h hstep)]
      exact ⟨rfl, rfl, h⟩
    | stuck =>
      rw [DecisionSemantics.trace_cons_stuck hstep] at hstuck
      exact absurd rfl hstuck

theorem records (sim : Lockstep lo hi R) (stop : List Event → Bool)
    {obsLo : lo.State → Decision → List α} {obsHi : hi.State → Decision → List α}
    (hobs : ∀ x a d, R x a → obsLo a d = obsHi x d) {x : hi.State} {a : lo.State} (h : R x a)
    (decisions : List Decision) (hstuck : (hi.trace stop x decisions).ending ≠ .stuck) :
    lo.records stop obsLo a decisions = hi.records stop obsHi x decisions := by
  induction decisions generalizing x a with
  | nil => rfl
  | cons d rest ih =>
    cases hstep : hi.step x d with
    | next y ev =>
      obtain ⟨b, hb, hyb⟩ := sim.next h hstep
      rw [DecisionSemantics.records_cons_next _ hstep, DecisionSemantics.records_cons_next _ hb,
        hobs x a d h]
      cases hs : stop ev with
      | true => rfl
      | false =>
        rw [DecisionSemantics.trace_cons_next hstep hs] at hstuck
        simp only [Bool.false_eq_true, ↓reduceIte, ih hyb hstuck]
    | reject =>
      rw [DecisionSemantics.records_cons_reject _ hstep,
        DecisionSemantics.records_cons_reject _ (sim.reject h hstep)]
    | stuck =>
      rw [DecisionSemantics.trace_cons_stuck hstep] at hstuck
      exact absurd rfl hstuck

end Lockstep

def prefixOf {Decision : Type} (decisions : Nat → Decision) (count : Nat) : List Decision :=
  (List.range count).map decisions

def countOf {Decision : Type} (productive : Decision → Bool) (decisions : List Decision) : Nat :=
  (decisions.filter productive).length

def FairFor {Decision : Type} (productive : Decision → Bool) (decisions : Nat → Decision) : Prop :=
  ∀ work, ∃ count, work ≤ countOf productive (prefixOf decisions count)

theorem countOf_cons {Decision : Type} (productive : Decision → Bool) (d : Decision)
    (rest : List Decision) :
    countOf productive (d :: rest) = (if productive d then 1 else 0) + countOf productive rest := by
  unfold countOf
  cases h : productive d <;> simp [h, Nat.add_comm]

end X86Proofs

namespace LinuxUserProofs.VM

open X86Proofs LinuxUser

def NoOutsidePipeActions : Decision → Prop
  | .externalPipeEnd _ => False
  | _ => True

def NonNetwork : Decision → Prop
  | .network _ _ => False
  | d => NoOutsidePipeActions d

def programDecision : Decision → Prop
  | .trigger _ _ => False
  | d => NonNetwork d

theorem programDecision.nonNetwork {d : Decision} (h : programDecision d) : NonNetwork d := by
  cases d <;> trivial

def productive : Decision → Bool
  | .schedule _ => false
  | .run _ => true
  | .reply _ => true
  | .resume _ _ => true
  | .trigger _ _ | .network _ _ | .externalPipeEnd _ | .reapExternal _ => true

abbrev productiveCount (decisions : List Decision) : Nat := countOf productive decisions

abbrev Fair (decisions : Nat → Decision) : Prop := FairFor productive decisions

def exitStops (events : List Event) : Bool :=
  events.any fun
    | .exit _ _ => true
    | _ => false

end LinuxUserProofs.VM
