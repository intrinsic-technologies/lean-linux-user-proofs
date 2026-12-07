import LinuxUserProofs.Generated.Basic
import LinuxUserProofs.Process.AttemptPair

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine LinuxUserProofs.Generated

structure ChildExternal (tid : Tid) (left right : PipeId) (facts : KernelData → KernelData → Prop) (j s : KernelData) : Prop where
  extra : facts j s
  jointSelected : j.current = some tid
  soloSelected : s.current = some tid
  phase : (j.task? tid).map Task.phase = (s.task? tid).map Task.phase
  faultAddress : (j.task? tid).map (·.signalFault.cr2) = (s.task? tid).map (·.signalFault.cr2)
  sink : ((j.pipe? left).map fun p => p.buffers.flatMap (·.bytes)).getD [] =
    ((s.pipe? right).map fun p => p.buffers.flatMap (·.bytes)).getD []
  pages : ∃ a b rho, j.currentSpace? = some a ∧ s.currentSpace? = some b ∧
    ChildSpace rho a b j.backing s.backing

def profileSource (p : Machine.Platform) (tsc : BitVec 64) (present : Bool) :
    X86.Runtime.PartialSpecM X86.Exception KernelState Unit :=
  letI : X86.Machine.Bindings := attemptBindings p tsc
  let translation := Attempt.translation present
  let events := Attempt.delivery
  let accelerators : X86.Machine.Accelerators translation events := {}
  letI := translation
  letI := events
  letI := accelerators.codeSegment64
  letI := accelerators.dependent.fetch
  letI := accelerators.dependent.debugTraps
  letI := accelerators.dependent.asynchronousEvent
  letI := X86.Machine.Bindings.cpuidBinding (σ := KernelData)
  letI := X86.Machine.Bindings.numerical (σ := KernelData)
  letI := X86.Machine.Bindings.remainderReduction (σ := KernelData)
  letI := X86.Machine.Bindings.fxsave (σ := KernelData)
  letI := X86.Machine.Bindings.compareMemory (σ := KernelData)
  letI := X86.Machine.Bindings.stackReturn (σ := KernelData)
  letI := X86.Machine.Bindings.memoryType
  letI := X86.Machine.Bindings.cacheControlBinding (σ := KernelData)
  letI := X86.Machine.Bindings.invalidateAllTranslations (σ := KernelData)
  letI := X86.Machine.Bindings.msrReadAllowedFallback (σ := KernelData)
  letI := X86.Machine.Bindings.msrWriteAllowedFallback (σ := KernelData)
  letI := X86.Machine.Bindings.msrReadFallback (σ := KernelData)
  letI := X86.Machine.Bindings.msrWriteBehaviorFallback (σ := KernelData)
  letI := X86.Machine.Bindings.msrCommitFallback (σ := KernelData)
  letI := X86.Machine.Bindings.portRead (σ := KernelData)
  letI := X86.Machine.Bindings.portWrite (σ := KernelData)
  letI := X86.Machine.Bindings.invalidateTranslations (σ := KernelData)
  letI := X86.Machine.Bindings.cacheInvalidate (σ := KernelData)
  letI := X86.Machine.Bindings.cacheFlush (σ := KernelData)
  letI := X86.Machine.Bindings.cacheWriteback (σ := KernelData)
  letI := X86.Machine.Bindings.prefetch (σ := KernelData)
  letI := X86.Machine.Bindings.stringStride (σ := KernelData)
  letI := X86.Machine.Bindings.timestamp (σ := KernelData)
  letI := X86.Machine.Bindings.daz16 (σ := KernelData)
  letI := X86.Machine.Bindings.ftz16 (σ := KernelData)
  X86.Helpers.Step

private def stepResult : Except (X86.Runtime.Error X86.Exception) Unit × KernelState → X86.Machine.StepResult KernelData :=
  fun (result, after) =>
    match result with
    | .error (.executionEnded ok) => .ended ok after
    | .error reason => .failed reason after
    | .ok () => .next after

theorem model_step_eq (p : Machine.Platform) (tsc : BitVec 64) (present : Bool) (s : KernelState) :
    letI : X86.Machine.Bindings := attemptBindings p tsc
    X86.Machine.step s (Attempt.translation present) Attempt.delivery =
      ((profileSource p tsc present).run s).map stepResult := by
  rfl

abbrev ProfileStepPair (tid : Tid) (left right : PipeId) (p : Machine.Platform) (tsc : BitVec 64)
    (present : Bool) (reads writes : Flags) (facts : KernelData → KernelData → Prop) : Prop :=
  PRel (ChildExternal tid left right facts) reads writes (profileSource p tsc present)

theorem rel_attempt_bits {E : KernelData → KernelData → Prop} {F} {j s : KernelState}
    (rel : Rel E F (attemptState j []) (attemptState s [])) (bits : List Bool) :
    Rel E F (attemptState j bits) (attemptState s bits) :=
  ⟨congrArg (fun c : X86.State Unit => {c with oracle := .ofList bits}) rel.view,rel.ext,rel.nip,rel.cr2,rel.ce,rel.user⟩

private theorem generated_of_out {E : KernelData → KernelData → Prop} {F G : Flags} {a b}
    (pair : POut E G F a b) : GeneratedPair (Rel E G) (a.map stepResult) (b.map stepResult) := by
  cases a with
  | none => cases b with
    | none => exact .diverges
    | some _ => contradiction
  | some a =>
    cases b with
    | none => contradiction
    | some b =>
      obtain ⟨r,j⟩ := a
      obtain ⟨t,s⟩ := b
      obtain ⟨eq,related⟩ := pair
      change r = t at eq
      subst t
      cases r with
      | ok u => cases u; exact .next related
      | error err => cases err <;> first | exact .ended _ | exact .failed _

theorem generated_of_profile {tid left right p tsc present reads writes} {j s : KernelState}
    (pair : ProfileStepPair tid left right p tsc present reads writes facts)
    (entry : Rel (ChildExternal tid left right facts) reads (attemptState j []) (attemptState s []))
    (bits : List Bool) :
    letI : X86.Machine.Bindings := attemptBindings p tsc
    GeneratedPair (Rel (ChildExternal tid left right facts) (reads.union writes))
      (X86.Machine.step (attemptState j bits) (Attempt.translation present) Attempt.delivery)
      (X86.Machine.step (attemptState s bits) (Attempt.translation present) Attempt.delivery) := by
  simp only [model_step_eq p tsc present]
  exact generated_of_out (pair reads _ _ (Flags.le_refl reads) (rel_attempt_bits entry bits))

theorem classify_projected {tid left right F} {j s : KernelState}
    (rel : Rel (ChildExternal tid left right facts) F j s) : ClassificationView tid j s := by
  exact ClassificationView.of_context (rel.ext.jointSelected.trans rel.ext.soloSelected.symm) rel.ext.phase
    (congrArg (fun c : X86.State Unit => c.CPL) rel.view)
    (by
      unfold in64BitMode
      rw [X86Proofs.in64BitMode_run_of_cs_lma_eq (s := s) (t := j)
        (congrArg (fun c : X86.State Unit => c.CS) rel.view)
        (congrArg (fun c : X86.State Unit => c.IA32_EFER.LMA) rel.view)])
    (congrArg (@ThreadContext.capture Unit) rel.view)

structure ProfileEntry (tid : Tid) (left right : PipeId) (reads : Flags)
    (facts : KernelData → KernelData → Prop) (j s : KernelState) : Prop extends
    Rel (ChildExternal tid left right facts) reads (attemptState j []) (attemptState s []) where
  active : (j.external.task? tid).map Task.phase = some .user

def RepairedTrap (k : KernelData) (tid : Tid) (trap : Trap) : Prop :=
  (Attempt.repairWrite? k tid trap).isSome ∨
    (Attempt.repairWrite? k tid trap = none ∧ ∃ fails, (Attempt.growStack? k tid trap fails).isSome)

def TrapRetryUser (p : Machine.Platform) (tid : Tid) (tsc : BitVec 64) (present : Bool) : Prop :=
  ∀ (before after : KernelState) (bits : List Bool) (trap : Trap),
    before.external.current = some tid → (before.external.task? tid).map Task.phase = some .user →
    before.CPL = 3 → before.Current_Event = .No_Event → Machine.refusal (Attempt.fetch before.external) before.RIP = none →
    letI : X86.Machine.Bindings := attemptBindings p tsc
    X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
      some (.next after) → Attempt.classify tid after = .trap trap after → RepairedTrap after.external tid trap →
      after.CPL = 3 ∧ after.Current_Event = .No_Event

structure ProfileRepairs (tid : Tid) (left right : PipeId) (reads writes : Flags) (facts : KernelData → KernelData → Prop) : Prop where
  file : ∀ {j s trap}, Rel (ChildExternal tid left right facts) (reads.union writes) j s →
    Attempt.classify tid j = .trap trap j →
    (RepairedTrap j.external tid trap → reads.user = true → j.CPL = 3 ∧ j.Current_Event = .No_Event) →
    Option.Rel (fun a b => ProfileEntry tid left right reads facts {j with external := a} {s with external := b})
      (Attempt.repairWrite? j.external tid trap) (Attempt.repairWrite? s.external tid trap)
  growth : ∀ {j s trap}, Rel (ChildExternal tid left right facts) (reads.union writes) j s →
    Attempt.classify tid j = .trap trap j →
    (RepairedTrap j.external tid trap → reads.user = true → j.CPL = 3 ∧ j.Current_Event = .No_Event) →
    Attempt.repairWrite? j.external tid trap = none → ∀ fails,
    Option.Rel (fun a b => ProfileEntry tid left right reads facts {j with external := a} {s with external := b})
      (Attempt.growStack? j.external tid trap fails) (Attempt.growStack? s.external tid trap fails)

private theorem with_position {α : Type} {a b : Option α} {R : α → α → Prop} {q : Prop}
    (position : q) (r : Option.Rel R a b) : Option.Rel (fun x y => q ∧ R x y) a b := by
  cases r with
  | none => exact .none
  | some h => exact .some ⟨position,h⟩

theorem attemptLocality_of_profile {tid left right p tsc present reads writes}
    (pair : ProfileStepPair tid left right p tsc present reads writes facts)
    (repairs : ProfileRepairs tid left right reads writes facts)
    (retry : TrapRetryUser p tid tsc present) :
    AttemptLocality p tid tsc present (ProfileEntry tid left right reads facts)
      (Rel (ChildExternal tid left right facts) (reads.union writes)) where
  refusal := by
    intro j s entry
    obtain ⟨a,b,rho,ja,sb,pages⟩ := entry.ext.pages
    exact pages.refusal ja sb (congrArg (fun c : X86.State Unit => c.RIP) entry.view)
  generated := fun entry _ bits => generated_of_profile pair entry.toRel bits
  classify := classify_projected
  file := by
    rintro j s trap ⟨before,solo,bits,entry,admitted,step⟩ rel fault
    apply with_position (congrArg (fun c : X86.State Unit => c.oracle.position) rel.view)
    exact repairs.file rel fault fun repaired flag =>
      retry before j bits trap entry.ext.jointSelected entry.active (entry.user flag).1 (entry.user flag).2
        admitted step fault repaired
  growth := by
    rintro j s trap ⟨before,solo,bits,entry,admitted,step⟩ rel fault noFile fails
    apply with_position (congrArg (fun c : X86.State Unit => c.oracle.position) rel.view)
    exact repairs.growth rel fault (fun repaired flag =>
      retry before j bits trap entry.ext.jointSelected entry.active (entry.user flag).1 (entry.user flag).2
        admitted step fault repaired)
      noFile fails

end LinuxUserProofs.EngineProjection
