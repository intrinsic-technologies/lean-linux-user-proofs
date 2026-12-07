import LinuxUser.Engine
import LinuxUser.Machine.Profile
import X86Proofs.Program.Execution

namespace LinuxUserProofs.Bridge

open X86 X86.Machine X86.UserProcess LinuxUser

inductive Trace (tid : Tid) (Allow : KernelState → Decision → KernelState → Prop) :
    KernelState → List Decision → Nat → KernelState → Prop where
  | nil : Trace tid Allow k [] 0 k
  | run {k : KernelState} {i : StepInputs} {u : KernelState} {events : List Event}
      {ds : List Decision} {n : Nat} {v : KernelState} (selected : k.external.current = some tid)
      (step : Engine.step Machine.Profile.platform k (.run i) = .next u events)
      (tail : Trace tid Allow u ds n v) : Trace tid Allow k (.run i :: ds) (n+1) v
  | other {k : KernelState} {d : Decision} {u : KernelState} {events : List Event}
      {ds : List Decision} {n : Nat} {v : KernelState} (other : ∀ i, d = .run i → k.external.current ≠ some tid)
      (step : Engine.step Machine.Profile.platform k d = .next u events)
      (allowed : Allow k d u) (tail : Trace tid Allow u ds n v) :
      Trace tid Allow k (d :: ds) n v

def Ordinary (tid : Tid) (k : KernelState) (i : StepInputs) (u : KernelState) : Prop :=
  ∃ t : KernelData.UserExecution k.external tid, k.external.userExecution? tid = some t ∧
    Attempt.run Machine.Profile.platform k t i = .completed u

theorem Ordinary.step {tid k i u} (h : Ordinary tid k i u) :
    Engine.step Machine.Profile.platform k (.run i) = .next u [] := by
  obtain ⟨t, ht, ha⟩ := h
  simp [Engine.step, t.selected, ht, ha]

inductive Path [Bindings] (b : ReturnBoundary) : Nat → RamState → RamState → Prop where
  | last (step : Runner.step b r = some (.returned f)) : Path b 1 r f
  | next (step : Runner.step b r = some (.next u)) (tail : Path b n u f) : Path b (n+1) r f

theorem Path.run [Bindings] {b n r f} (h : Path b n r f) :
    Runner.run b n r = some (.returned f) := by
  induction h with
  | last step => simp [X86Proofs.run_succ, step]
  | next step _ ih => simpa [X86Proofs.run_succ, step] using ih

private theorem path_of_return [Bindings] {b fuel} {r f : RamState}
    (h : Runner.run b fuel r = some (.returned f)) : ∃ n ≤ fuel, Path b n r f := by
  induction fuel generalizing r with
  | zero => cases h
  | succ fuel ih =>
    cases hs : Runner.step b r with
    | none => simp [X86Proofs.run_succ, hs] at h
    | some result =>
      cases result with
      | next t =>
        obtain ⟨n, le, tail⟩ := ih (r := t) (by simpa [X86Proofs.run_succ, hs] using h)
        exact ⟨n+1, Nat.succ_le_succ le, .next hs tail⟩
      | returned t =>
        simp [X86Proofs.run_succ, hs] at h
        subst t
        exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), .last hs⟩
      | ended _ _ | failed _ | reachedOSEntry _ _ => simp [X86Proofs.run_succ, hs] at h

theorem path_of_unique [Bindings] {fuel} {r f : RamState} (h : Prelude.UniqueExecution r fuel f) :
    ∃ b, Prelude.nearReturn64Boundary r = .ok b ∧ Path b fuel r f := by
  obtain ⟨b, boundary, run, minimal⟩ := h
  obtain ⟨n, le, path⟩ := path_of_return run
  have eq := Nat.le_antisymm le (minimal n f path.run).1
  exact ⟨b, boundary, eq ▸ path⟩

structure Certificate [Bindings] (tid : Tid) (b : ReturnBoundary)
    (Allow : KernelState → Decision → KernelState → Prop)
    (Forms : RamState → Prop) (Live Done : RamState → KernelState → Prop) : Prop where
  covered : ∀ {r k}, Live r k → k.external.current = some tid → Forms r
  frame : ∀ {r k d u events}, Live r k → (∀ i, d = .run i → k.external.current ≠ some tid) →
    Engine.step Machine.Profile.platform k d = .next u events → Allow k d u → Live r u
  advance : ∀ {r k t}, Live r k → k.external.current = some tid → Forms r →
    Runner.step b r = some (.next t) → ∀ i, ∃ u, Ordinary tid k i u ∧ Live t u
  finish : ∀ {r k t}, Live r k → k.external.current = some tid → Forms r →
    Runner.step b r = some (.returned t) → ∀ i, ∃ u, Ordinary tid k i u ∧ Done t u

theorem Certificate.can_run [Bindings] {tid b Allow Forms Live Done}
    (c : Certificate tid b Allow Forms Live Done) {n r f k} (path : Path b n r f)
    (live : Live r k) (selected : k.external.current = some tid) (i : StepInputs) :
    ∃ u, Ordinary tid k i u := by
  have form := c.covered live selected
  cases path with
  | last hs => obtain ⟨u, step, _⟩ := c.finish live selected form hs i; exact ⟨u, step⟩
  | next hs _ => obtain ⟨u, step, _⟩ := c.advance live selected form hs i; exact ⟨u, step⟩

theorem Certificate.prefix [Bindings] {tid b Allow Forms Live Done}
    (c : Certificate tid b Allow Forms Live Done) {fuel r f k ds n v}
    (path : Path b fuel r f) (live : Live r k) (trace : Trace tid Allow k ds n v) :
    (n < fuel ∧ ∃ t, Runner.run b n r = some (.outOfFuel t) ∧ Live t v) ∨
    ∃ before after u, ds = before ++ after ∧ Trace tid Allow k before fuel u ∧ Done f u := by
  induction trace generalizing r fuel with
  | nil =>
    exact .inl ⟨by cases path <;> omega, r, rfl, live⟩
  | @other k d u events ds n v other step allowed tail ih =>
    rcases ih path (c.frame live other step allowed) with h | ⟨pre, post, w, eq, tr, done⟩
    · exact .inl h
    · exact .inr ⟨d :: pre, post, w, by rw [eq]; rfl, .other other step allowed tr, done⟩
  | @run k i u events ds n v selected step tail ih =>
    have form := c.covered live selected
    cases path with
    | last hs =>
      obtain ⟨w, ordinary, done⟩ := c.finish live selected form hs i
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      exact .inr ⟨[.run i], ds, u, rfl, .run selected ordinary.step .nil, done⟩
    | next hs rest =>
      obtain ⟨w, ordinary, rel⟩ := c.advance live selected form hs i
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      rcases ih rest rel with ⟨lt, a, hr, ha⟩ | ⟨pre, post, w, eq, tr, done⟩
      · exact .inl ⟨Nat.succ_lt_succ lt, a, by simpa [X86Proofs.run_succ, hs] using hr, ha⟩
      · exact .inr ⟨.run i :: pre, post, w, by rw [eq]; rfl, .run selected ordinary.step tr, done⟩

theorem Certificate.serviced [Bindings] {tid b Allow Forms Live Done}
    (c : Certificate tid b Allow Forms Live Done) {fuel r f k ds n v}
    (path : Path b fuel r f) (live : Live r k) (trace : Trace tid Allow k ds n v)
    (enough : fuel ≤ n) :
    ∃ before after u, ds = before ++ after ∧ Trace tid Allow k before fuel u ∧ Done f u := by
  rcases c.prefix path live trace with ⟨short, _⟩ | returned
  · exact (Nat.not_lt_of_ge enough short).elim
  · exact returned

theorem return_of_contract [Bindings] {tid Allow Forms Live Done} {r : RamState}
    {post : RamState → Prop} {k ds n v}
    (contract : ∃ fuel f, Prelude.UniqueExecution r fuel f ∧ post f)
    (cert : ∀ b, Prelude.nearReturn64Boundary r = .ok b → Certificate tid b Allow Forms Live Done)
    (live : Live r k) (trace : Trace tid Allow k ds n v) :
    ∃ fuel f b, Prelude.UniqueExecution r fuel f ∧ post f ∧ Prelude.nearReturn64Boundary r = .ok b ∧
      ((n < fuel ∧ ∃ t, Runner.run b n r = some (.outOfFuel t) ∧ Live t v) ∨
       ∃ before after u, ds = before ++ after ∧ Trace tid Allow k before fuel u ∧ Done f u) := by
  obtain ⟨fuel, f, unique, postF⟩ := contract
  obtain ⟨b, boundary, path⟩ := path_of_unique unique
  exact ⟨fuel, f, b, unique, postF, boundary, (cert b boundary).prefix path live trace⟩

end LinuxUserProofs.Bridge
