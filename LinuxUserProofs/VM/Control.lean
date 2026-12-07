import LinuxUserProofs.VM.Trace
import LinuxUserProofs.VM.Engine

namespace X86Proofs

variable {Decision Event α : Type}

def costOf (productive : Decision → Bool) (d : Decision) : Nat := if productive d then 1 else 0

theorem countOf_cons_cost (productive : Decision → Bool) (d : Decision) (rest : List Decision) :
    countOf productive (d :: rest) = costOf productive d + countOf productive rest :=
  countOf_cons productive d rest

namespace DecisionSemantics

variable (L : DecisionSemantics Decision Event) (stop : List Event → Bool)
  (productive : Decision → Bool) (obs : L.State → Decision → List α)

def StepOk (Holds : L.State → List Event → List α → Nat → Prop)
    (Done : L.State → List Event → List α → Prop) (x : L.State) (evs : List Event)
    (acc : List α) (b : Nat) (d : Decision) : Prop :=
  match L.step x d with
  | .reject => True
  | .stuck => False
  | .next y events =>
    if stop events then Done y (evs ++ events) (acc ++ obs x d)
    else ∃ b', Holds y (evs ++ events) (acc ++ obs x d) b' ∧ b' + costOf productive d ≤ b

def AdvancesFrom (Allowed : Decision → Prop) (x : L.State) : Prop :=
  ∃ decisions : List Decision, (∀ d ∈ decisions, Allowed d) ∧
    ((L.trace stop x decisions).ending = .stopped ∨
      ((L.trace stop x decisions).ending = .exhausted ∧ 0 < countOf productive decisions))

theorem advancesFrom_step {Allowed : Decision → Prop} {x y : L.State} {d : Decision} {events : List Event}
    (allowed : Allowed d) (stepped : L.step x d = .next y events)
    (advances : productive d = true ∨ stop events = true) :
    L.AdvancesFrom stop productive Allowed x := by
  refine ⟨[d], ?_, ?_⟩
  · intro decision member
    rwa [List.mem_singleton.mp member]
  · cases terminal : stop events with
    | true =>
      left
      rw [DecisionSemantics.trace_cons_stop stepped terminal]
    | false =>
      right
      have work := advances.resolve_right (by rw [terminal]; decide)
      rw [DecisionSemantics.trace_cons_next stepped terminal]
      simp [countOf, work]

end DecisionSemantics

structure Control (L : DecisionSemantics Decision Event) (stop : List Event → Bool)
    (Allowed : Decision → Prop) (productive : Decision → Bool)
    (obs : L.State → Decision → List α) where
  Holds : L.State → List Event → List α → Nat → Prop
  Done : L.State → List Event → List α → Prop
  step : ∀ x evs acc b d, Holds x evs acc b → Allowed d →
    L.StepOk stop productive obs Holds Done x evs acc b d
  advance : ∀ x evs acc b, Holds x evs acc b → L.AdvancesFrom stop productive Allowed x

namespace Control

variable {L : DecisionSemantics Decision Event} {stop : List Event → Bool}
  {Allowed : Decision → Prop} {productive : Decision → Bool}
  {obs : L.State → Decision → List α}
  (C : Control L stop Allowed productive obs)

theorem trace_ok {x : L.State} {evs : List Event} {acc : List α} {b : Nat}
    (h : C.Holds x evs acc b) (decisions : List Decision) (hall : ∀ d ∈ decisions, Allowed d) :
    (L.trace stop x decisions).ending ≠ .stuck ∧
      ((L.trace stop x decisions).ending = .stopped →
        C.Done (L.trace stop x decisions).state (evs ++ (L.trace stop x decisions).events)
          (acc ++ L.records stop obs x decisions)) ∧
      ((L.trace stop x decisions).ending ≠ .stopped →
        ∃ b', C.Holds (L.trace stop x decisions).state (evs ++ (L.trace stop x decisions).events)
          (acc ++ L.records stop obs x decisions) b' ∧
          ((L.trace stop x decisions).ending = .exhausted →
            b' + countOf productive decisions ≤ b)) := by
  induction decisions generalizing x evs acc b with
  | nil =>
    refine ⟨by simp, by simp, fun _ => ⟨b, by simpa using h, fun _ => by simp [countOf]⟩⟩
  | cons d rest ih =>
    have hok := C.step x evs acc b d h (hall d List.mem_cons_self)
    unfold DecisionSemantics.StepOk at hok
    cases hstep : L.step x d with
    | next y ev =>
      rw [hstep] at hok
      cases hs : stop ev with
      | true =>
        simp only [hs, ↓reduceIte] at hok
        rw [DecisionSemantics.trace_cons_stop hstep hs, DecisionSemantics.records_cons_next _ hstep]
        simp only [hs, ↓reduceIte, List.append_nil]
        exact ⟨by simp, fun _ => hok, fun hne => absurd rfl hne⟩
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok
        obtain ⟨b', hy, hb'⟩ := hok
        obtain ⟨hstuck, hdone, hholds⟩ := ih hy (fun d' hd' => hall d' (List.mem_cons_of_mem _ hd'))
        rw [DecisionSemantics.trace_cons_next hstep hs, DecisionSemantics.records_cons_next _ hstep]
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hstuck, fun hend => ?_, fun hend => ?_⟩
        · simpa only [List.append_assoc] using hdone hend
        · obtain ⟨b'', hz, hcount⟩ := hholds hend
          refine ⟨b'', by simpa only [List.append_assoc] using hz, fun hex => ?_⟩
          have := hcount hex
          rw [countOf_cons_cost]
          omega
    | reject =>
      rw [DecisionSemantics.trace_cons_reject hstep, DecisionSemantics.records_cons_reject _ hstep]
      exact ⟨by simp, by simp, fun _ => ⟨b, by simpa using h, by simp⟩⟩
    | stuck =>
      rw [hstep] at hok
      exact hok.elim

theorem canAdvance {x : L.State} {evs : List Event} {acc : List α} {b : Nat}
    (h : C.Holds x evs acc b) (decisions : List Decision) (hall : ∀ d ∈ decisions, Allowed d)
    (hend : (L.trace stop x decisions).ending = .exhausted) :
    L.AdvancesFrom stop productive Allowed (L.trace stop x decisions).state := by
  obtain ⟨-, -, hholds⟩ := C.trace_ok h decisions hall
  obtain ⟨b', hy, -⟩ := hholds (by rw [hend]; decide)
  exact C.advance _ _ _ _ hy

theorem stops {x : L.State} {evs : List Event} {acc : List α} {b : Nat}
    (h : C.Holds x evs acc b) (decisions : Nat → Decision) (hall : ∀ n, Allowed (decisions n))
    (hfair : FairFor productive decisions)
    (hnever : ∀ n, (L.trace stop x (prefixOf decisions n)).ending ≠ .rejected) :
    ∃ n, (L.trace stop x (prefixOf decisions n)).ending = .stopped ∧
      C.Done (L.trace stop x (prefixOf decisions n)).state
        (evs ++ (L.trace stop x (prefixOf decisions n)).events)
        (acc ++ L.records stop obs x (prefixOf decisions n)) := by
  obtain ⟨count, hcount⟩ := hfair (b + 1)
  have hall' : ∀ d ∈ prefixOf decisions count, Allowed d := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
    exact hall i
  obtain ⟨hstuck, hdone, hholds⟩ := C.trace_ok h (prefixOf decisions count) hall'
  refine ⟨count, ?_, ?_⟩
  · cases hend : (L.trace stop x (prefixOf decisions count)).ending with
    | stopped => rfl
    | exhausted =>
      obtain ⟨b', -, hb⟩ := hholds (by rw [hend]; decide)
      have := hb hend
      omega
    | rejected => exact absurd hend (hnever count)
    | stuck => exact absurd hend hstuck
  · apply hdone
    cases hend : (L.trace stop x (prefixOf decisions count)).ending with
    | stopped => rfl
    | exhausted =>
      obtain ⟨b', -, hb⟩ := hholds (by rw [hend]; decide)
      have := hb hend
      omega
    | rejected => exact absurd hend (hnever count)
    | stuck => exact absurd hend hstuck

end Control

end X86Proofs

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Machine

variable {img : Image KernelData} {K : Knows} {α : Type}

structure ProcessControl (L : Lifting img K) (Allowed : Decision → Prop)
    (obs : KernelState → Decision → List α) where
  Holds : State img → List Event → List α → Nat → Prop
  Done : State img → List Event → List α → Prop
  step : ∀ x evs acc b d, Agrees L x → Holds x evs acc b → Allowed d →
    (linuxUserVM img K).StepOk exitStops productive (fun x d => obs x.machine d) Holds Done x evs
      acc b d
  advance : ∀ x evs acc b, Agrees L x → Holds x evs acc b →
    (linuxUserVM img K).AdvancesFrom exitStops productive Allowed x

variable {L : Lifting img K} {Allowed : Decision → Prop} {obs : KernelState → Decision → List α}

def ProcessControl.toControl (C : ProcessControl L Allowed obs) (hrun : RunRule L) :
    Control (linuxUserVM img K) exitStops Allowed productive (fun x d => obs x.machine d) where
  Holds x evs acc b := Agrees L x ∧ C.Holds x evs acc b
  Done y evs acc := Agrees L y ∧ C.Done y evs acc
  step x evs acc b d h hd := by
    have hok := C.step x evs acc b d h.1 h.2 hd
    unfold DecisionSemantics.StepOk at hok ⊢
    cases hstep : (linuxUserVM img K).step x d with
    | next y ev =>
      rw [hstep] at hok
      have hy : Agrees L y := Agrees.of_step hrun h.1 hstep
      dsimp only
      split
      · rename_i hs
        simp only [hs, ↓reduceIte] at hok
        exact ⟨hy, hok⟩
      · rename_i hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok
        obtain ⟨b', hb', hcost⟩ := hok
        exact ⟨b', ⟨hy, hb'⟩, hcost⟩
    | reject => trivial
    | stuck => rw [hstep] at hok; exact hok
  advance x evs acc b h := C.advance x evs acc b h.1 h.2

theorem ProcessControl.engine (C : ProcessControl L Allowed obs) (hrun : RunRule L)
    {x : State img} {b : Nat} (h : Agrees L x) (hx : C.Holds x [] [] b) :
    (∀ decisions : List Decision, (∀ d ∈ decisions, Allowed d) →
      (machine.trace exitStops x.machine decisions).ending ≠ .stuck) ∧
    (∀ decisions : List Decision, (∀ d ∈ decisions, Allowed d) →
      (machine.trace exitStops x.machine decisions).ending = .exhausted →
      machine.AdvancesFrom exitStops productive Allowed (machine.trace exitStops x.machine decisions).state) ∧
    (∀ decisions : Nat → Decision, (∀ n, Allowed (decisions n)) → Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ n y, (machine.trace exitStops x.machine (prefixOf decisions n)).ending = .stopped ∧
        y.machine = (machine.trace exitStops x.machine (prefixOf decisions n)).state ∧
        Agrees L y ∧
        C.Done y (machine.trace exitStops x.machine (prefixOf decisions n)).events
          (machine.records exitStops obs x.machine (prefixOf decisions n))) := by
  let D := C.toControl hrun
  have hD : D.Holds x [] [] b := ⟨h, hx⟩
  have sim := level_lockstep img K
  have hsame : ∀ decisions : List Decision, (∀ d ∈ decisions, Allowed d) →
      (machine.trace exitStops x.machine decisions).ending =
        ((linuxUserVM img K).trace exitStops x decisions).ending ∧
      (machine.trace exitStops x.machine decisions).events =
        ((linuxUserVM img K).trace exitStops x decisions).events ∧
      ((linuxUserVM img K).trace exitStops x decisions).state.machine =
        (machine.trace exitStops x.machine decisions).state ∧
      machine.records exitStops obs x.machine decisions =
        (linuxUserVM img K).records exitStops (fun x d => obs x.machine d) x decisions := by
    intro decisions hall
    have hstuck := (D.trace_ok hD decisions hall).1
    obtain ⟨hend, hevents, hstate⟩ := sim.trace exitStops rfl decisions hstuck
    exact ⟨hend, hevents, hstate,
      sim.records exitStops (fun x a d (hxa : x.machine = a) => by rw [hxa]) rfl decisions hstuck⟩
  refine ⟨fun decisions hall => ?_, fun decisions hall hend => ?_,
    fun decisions hall hfair hnever => ?_⟩
  · rw [(hsame decisions hall).1]
    exact (D.trace_ok hD decisions hall).1
  · obtain ⟨hend', -, hstate, -⟩ := hsame decisions hall
    rw [hend'] at hend
    obtain ⟨continuation, allowed, advances⟩ := D.canAdvance hD decisions hall hend
    have accepted :
        ((linuxUserVM img K).trace exitStops ((linuxUserVM img K).trace exitStops x decisions).state
          continuation).ending ≠ .stuck := by
      rcases advances with stopped | ⟨exhausted, _⟩
      · rw [stopped]; decide
      · rw [exhausted]; decide
    obtain ⟨ends, _, _⟩ := sim.trace exitStops hstate continuation accepted
    refine ⟨continuation, allowed, ?_⟩
    rwa [ends]
  · have hall' : ∀ n, ∀ d ∈ prefixOf decisions n, Allowed d := by
      intro n d hd
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
      exact hall i
    obtain ⟨n, hstop, hdone⟩ := D.stops hD decisions hall hfair (fun n => by
      rw [← (hsame (prefixOf decisions n) (hall' n)).1]
      exact hnever n)
    obtain ⟨hend, hevents, hstate, hrecords⟩ := hsame (prefixOf decisions n) (hall' n)
    refine ⟨n, _, by rw [hend]; exact hstop, hstate, hdone.1, ?_⟩
    rw [hevents, hrecords]
    simpa using hdone.2

def CanAdvanceFrom (s : KernelState) : Prop :=
  ∀ decisions : List Decision, (machine.trace exitStops s decisions).ending = .exhausted →
    machine.AdvancesFrom exitStops productive (fun _ => True) (machine.trace exitStops s decisions).state

def CanAdvanceFromAllowed (s : KernelState) (Allowed : Decision → Prop) : Prop :=
  ∀ decisions : List Decision, (∀ d ∈ decisions, Allowed d) →
    (machine.trace exitStops s decisions).ending = .exhausted →
    machine.AdvancesFrom exitStops productive Allowed (machine.trace exitStops s decisions).state

def ProcessControl.RejectsNetwork {Allowed} (C : ProcessControl L Allowed obs) : Prop :=
  ∀ x evs acc b, Agrees L x → C.Holds x evs acc b → ∀ socket event,
    (linuxUserVM img K).step x (.network socket event) = .reject

def ProcessControl.withNetwork (C : ProcessControl L NonNetwork obs) (quiet : C.RejectsNetwork) :
    ProcessControl L NoOutsidePipeActions obs where
  Holds := C.Holds
  Done := C.Done
  step x evs acc b d ha hx passive := by
    cases d with
    | network socket event =>
      simp [DecisionSemantics.StepOk, quiet x evs acc b ha hx socket event]
    | externalPipeEnd _ => exact passive.elim
    | _ => exact C.step _ _ _ _ _ ha hx trivial
  advance x evs acc b ha hx := by
    obtain ⟨ds, all, progress⟩ := C.advance x evs acc b ha hx
    refine ⟨ds, ?_, progress⟩
    intro d hd
    have allowed := all d hd
    cases d <;> trivial

theorem ProcessControl.statement_allowed {Allowed} (C : ProcessControl L Allowed obs)
    (hrun : RunRule L) {x : State img} {b : Nat} (h : Agrees L x)
    (hx : C.Holds x [] [] b) :
    CanAdvanceFromAllowed x.machine Allowed ∧
    ∀ decisions : Nat → Decision, (∀ i, Allowed (decisions i)) → Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ n y, (machine.trace exitStops x.machine (prefixOf decisions n)).ending = .stopped ∧
        y.machine = (machine.trace exitStops x.machine (prefixOf decisions n)).state ∧
        Agrees L y ∧
        C.Done y (machine.trace exitStops x.machine (prefixOf decisions n)).events
          (machine.records exitStops obs x.machine (prefixOf decisions n)) := by
  obtain ⟨-, advance, stops⟩ := C.engine hrun h hx
  exact ⟨advance, stops⟩

theorem ProcessControl.statement (C : ProcessControl L (fun _ => True) obs) (hrun : RunRule L)
    {x : State img} {b : Nat} (h : Agrees L x) (hx : C.Holds x [] [] b) :
    CanAdvanceFrom x.machine ∧
    ∀ decisions : Nat → Decision, Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ n y, (machine.trace exitStops x.machine (prefixOf decisions n)).ending = .stopped ∧
        y.machine = (machine.trace exitStops x.machine (prefixOf decisions n)).state ∧
        Agrees L y ∧
        C.Done y (machine.trace exitStops x.machine (prefixOf decisions n)).events
          (machine.records exitStops obs x.machine (prefixOf decisions n)) := by
  obtain ⟨-, hadvance, hstops⟩ := C.engine hrun h hx
  refine ⟨fun decisions hend => ?_, fun decisions hfair hnever =>
    hstops decisions (fun _ => trivial) hfair hnever⟩
  exact hadvance decisions (fun _ _ => trivial) hend

theorem StepOk.of_vm {Holds : State img → List Event → List α → Nat → Prop}
    {Done : State img → List Event → List α → Prop} {x : State img} {evs : List Event}
    {acc : List α} {b : Nat} {d : Decision}
    (h : (linuxUserVM img K).StepOk exitStops productive (fun x d => obs x.machine d) Holds Done x
      evs acc b d) :
    machine.StepOk exitStops productive obs
      (fun s evs acc b => ∃ y, y.machine = s ∧ Holds y evs acc b)
      (fun s evs acc => ∃ y, y.machine = s ∧ Done y evs acc) x.machine evs acc b d := by
  unfold DecisionSemantics.StepOk at h ⊢
  cases hstep : (linuxUserVM img K).step x d with
  | next y ev =>
    rw [hstep] at h
    have hengine : machine.step x.machine d = .next y.machine ev :=
      machine_step_next.mpr (step_next hstep).1
    rw [hengine]
    cases hs : exitStops ev with
    | true =>
      simp only [hs, ↓reduceIte] at h ⊢
      exact ⟨y, rfl, h⟩
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨b', hb', hcost⟩ := h
      exact ⟨b', ⟨y, rfl, hb'⟩, hcost⟩
  | reject =>
    have hengine : machine.step x.machine d = .reject :=
      machine_step_reject.mpr (step_reject.mp hstep)
    rw [hengine]
    trivial
  | stuck => rw [hstep] at h; exact h.elim

theorem advance_of_vm {x y : State img} {d : Decision} {events : List Event}
    (h : (linuxUserVM img K).step x d = .next y events) :
    machine.step x.machine d = .next y.machine events :=
  machine_step_next.mpr (step_next h).1

end LinuxUserProofs.VM
