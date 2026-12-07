import LinuxUserProofs.Process.Prefix
import LinuxUserProofs.VM.Trace

namespace LinuxUserProofs.EngineProjection

open LinuxUser X86Proofs
open LinuxUserProofs.VM (machine machine_step_next machine_step_stuck exitStops)

theorem Prefix.maximal (p : Machine.Platform) (s : KernelState) (ds : List Decision) :
    ∃ xs u rest, Prefix p s xs u ∧ xs.map Transition.decision ++ rest = ds ∧
      (rest = [] ∨ u.external.tasks.isEmpty = true ∨ ∃ d more, rest = d :: more ∧
        ∀ after events, Engine.step p u d ≠ .next after events) := by
  induction ds generalizing s with
  | nil => exact ⟨[], s, [], .nil _, rfl, Or.inl rfl⟩
  | cons d ds ih =>
    cases live : s.external.tasks.isEmpty with
    | true => exact ⟨[], s, d :: ds, .nil _, rfl, Or.inr (Or.inl live)⟩
    | false =>
      cases step : Engine.step p s d with
      | next u es =>
        obtain ⟨xs, z, rest, tail, splitDs, stopped⟩ := ih u
        exact ⟨_ :: xs, z, rest, .cons live step tail, by simp [splitDs], stopped⟩
      | reject | gap | brokenInvariant =>
        exact ⟨[], s, d :: ds, .nil _, rfl, Or.inr (Or.inr
          ⟨d, ds, rfl, by intro _ _ bad; rw [step] at bad; cases bad⟩)⟩

theorem Prefix.before_exit {s u xs} (run : Prefix Machine.Profile.platform s xs u)
    (noExit : ∀ t ∈ xs, exitStops t.events = false) (ds : List Decision) :
    machine.trace exitStops s (xs.map Transition.decision ++ ds) =
      {machine.trace exitStops u ds with
        events := xs.flatMap Transition.events ++ (machine.trace exitStops u ds).events} := by
  induction run with
  | nil => simp
  | cons _ step _ ih =>
    simp only [List.map_cons, List.cons_append, List.flatMap_cons]
    rw [DecisionSemantics.trace_cons_next (machine_step_next.mpr step) (noExit _ List.mem_cons_self),
      ih (fun t h => noExit t (List.mem_cons_of_mem _ h))]
    simp [List.append_assoc]

theorem Prefix.no_failure_before_exit {s u xs} (run : Prefix Machine.Profile.platform s xs u)
    (noExit : ∀ t ∈ xs, exitStops t.events = false)
    (safe : ∀ ds, (machine.trace exitStops s ds).ending ≠ .stuck) (d : Decision) :
    (∀ g, Engine.step Machine.Profile.platform u d ≠ .gap g) ∧
      (∀ why, Engine.step Machine.Profile.platform u d ≠ .brokenInvariant why) := by
  have no : machine.step u d ≠ .stuck := by
    intro stuck
    apply safe (xs.map Transition.decision ++ [d])
    rw [run.before_exit noExit, DecisionSemantics.trace_cons_stuck stuck]
  exact ⟨fun g bad => no (machine_step_stuck.mpr (Or.inl ⟨g, bad⟩)),
    fun why bad => no (machine_step_stuck.mpr (Or.inr ⟨why, bad⟩))⟩

end LinuxUserProofs.EngineProjection
