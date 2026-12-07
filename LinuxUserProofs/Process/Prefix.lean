import LinuxUser.Engine

namespace LinuxUserProofs.EngineProjection

open LinuxUser

structure Transition where
  before : KernelState
  decision : Decision
  after : KernelState
  events : List Event

inductive Prefix (p : Machine.Platform) : KernelState → List Transition → KernelState → Prop where
  | nil (s) : Prefix p s [] s
  | cons {s u z d events rest} (live : s.external.tasks.isEmpty = false)
      (step : Engine.step p s d = .next u events) (tail : Prefix p u rest z) :
      Prefix p s (⟨s, d, u, events⟩ :: rest) z

theorem Prefix.trace {p s steps u} (run : Prefix p s steps u) :
    Engine.trace p s (steps.map Transition.decision) = .next u (steps.flatMap Transition.events) := by
  induction run with
  | nil => rfl
  | cons live step _ ih => simp [Engine.trace, live, step, ih]

theorem Prefix.append {p s xs u ys z} (one : Prefix p s xs u) (two : Prefix p u ys z) :
    Prefix p s (xs ++ ys) z := by
  induction one with
  | nil => exact two
  | cons live step tail ih => exact .cons live step (ih two)

theorem Prefix.of_trace {p : Machine.Platform} {s u : KernelState} {ds : List Decision}
    {events : List Event} (accepted : Engine.trace p s ds = .next u events) :
    ∃ xs unused, Prefix p s xs u ∧ xs.map Transition.decision ++ unused = ds ∧
      xs.flatMap Transition.events = events ∧ (unused ≠ [] → u.external.tasks.isEmpty = true) := by
  induction ds generalizing s events with
  | nil =>
    cases accepted
    exact ⟨[], [], .nil _, rfl, rfl, fun hn => (hn rfl).elim⟩
  | cons d ds ih =>
    cases dead : s.external.tasks.isEmpty with
    | true =>
      simp only [Engine.trace, dead, ite_true] at accepted
      cases accepted
      exact ⟨[], d :: ds, .nil _, rfl, rfl, fun _ => dead⟩
    | false =>
      simp only [Engine.trace, dead, Bool.false_eq_true, ite_false] at accepted
      cases hs : Engine.step p s d with
      | reject | gap | brokenInvariant => rw [hs] at accepted; cases accepted
      | next mid es =>
        simp only [hs] at accepted
        cases ht : Engine.trace p mid ds with
        | reject | gap | brokenInvariant => rw [ht] at accepted; cases accepted
        | next last more =>
          rw [ht] at accepted
          cases accepted
          obtain ⟨xs, unused, tail, hd, he, final⟩ := ih ht
          exact ⟨_ :: xs, unused, .cons dead hs tail, by simp [hd], by simp [he], final⟩

theorem Prefix.takeWhile {p s xs u} (run : Prefix p s xs u) (keep : Transition → Bool) :
    ∃ stop, Prefix p s (xs.takeWhile keep) stop := by
  induction run with
  | nil => exact ⟨_, .nil _⟩
  | @cons s mid z d ev rest live step tail ih =>
    cases cut : keep ⟨s, d, mid, ev⟩ with
    | false => exact ⟨s, by simpa [List.takeWhile_cons, cut] using Prefix.nil (p := p) s⟩
    | true =>
      obtain ⟨stop, kept⟩ := ih
      exact ⟨stop, by simpa [List.takeWhile_cons, cut] using Prefix.cons live step kept⟩

theorem Prefix.project {Obs : Type} {p : Machine.Platform}
    {related : KernelState → KernelState → Prop}
    {observeJoint observeSolo : Transition → List Obs}
    {within : Transition → Prop} {start stop : KernelState} {steps : List Transition}
    (run : Prefix p start steps stop) (inside : ∀ x ∈ steps, within x)
    (localStep : ∀ {s u d events solo}, related s solo →
      within ⟨s, d, u, events⟩ → s.external.tasks.isEmpty = false →
      Engine.step p s d = .next u events →
      ∃ xs solo', Prefix p solo xs solo' ∧ related u solo' ∧
        xs.flatMap observeSolo = observeJoint ⟨s, d, u, events⟩)
    {soloStart} (initial : related start soloStart) :
    ∃ xs soloStop, Prefix p soloStart xs soloStop ∧ related stop soloStop ∧
      xs.flatMap observeSolo = steps.flatMap observeJoint := by
  induction run generalizing soloStart with
  | nil => exact ⟨[], soloStart, .nil _, initial, rfl⟩
  | cons live step tail ih =>
    obtain ⟨first, mid, firstRun, relation, obs⟩ :=
      localStep initial (inside _ List.mem_cons_self) live step
    obtain ⟨rest, last, restRun, final, obsRest⟩ :=
      ih (fun x hx => inside x (List.mem_cons_of_mem _ hx)) relation
    exact ⟨first ++ rest, last, firstRun.append restRun, final, by
      simp only [List.flatMap_append, List.flatMap_cons, obs, obsRest]⟩

theorem Prefix.trace_gap {p start steps stop} (run : Prefix p start steps stop)
    {lastDecision : Decision} {g : Gap} (live : stop.external.tasks.isEmpty = false)
    (failure : Engine.step p stop lastDecision = .gap g) :
    Engine.trace p start (steps.map Transition.decision ++ [lastDecision]) = .gap g := by
  induction run with
  | nil => simp [Engine.trace, live, failure]
  | cons active step tail ih => simp [Engine.trace, active, step, ih live failure]

theorem no_gap_of_reflection {p jointStart jointStop soloStart soloStop jointSteps soloSteps}
    {related : KernelState → KernelState → Prop} (paired : related jointStop soloStop)
    (_joint : Prefix p jointStart jointSteps jointStop)
    (solo : Prefix p soloStart soloSteps soloStop)
    (safe : ∀ decisions reason, Engine.trace p soloStart decisions ≠ .gap reason)
    {decision reason} (reflect : related jointStop soloStop →
      Engine.step p jointStop decision = .gap reason →
      ∃ d g, soloStop.external.tasks.isEmpty = false ∧ Engine.step p soloStop d = .gap g) :
    Engine.step p jointStop decision ≠ .gap reason := by
  intro failed
  obtain ⟨d, g, live, step⟩ := reflect paired failed
  exact safe _ _ (solo.trace_gap live step)

end LinuxUserProofs.EngineProjection
