import LinuxUserProofs.Process.ChildSpace
import LinuxUserProofs.Step.Growth

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine

inductive AttemptPair (R : KernelState → KernelState → Prop) : Attempt.Result → Attempt.Result → Prop where
  | reject : AttemptPair R .reject .reject
  | completed {j s} (related : R j s) : AttemptPair R (.completed j) (.completed s)
  | syscall {j s} (related : R j s) : AttemptPair R (.syscall j) (.syscall s)
  | trap (t : Trap) {j s} (related : R j s) : AttemptPair R (.trap t j) (.trap t s)
  | gap (g : Gap) : AttemptPair R (.gap g) (.gap g)

structure ClassificationView (tid : Tid) (j s : KernelState) : Prop where
  current : j.external.current = s.external.current
  phase : (j.external.task? tid).map Task.phase = (s.external.task? tid).map Task.phase
  cpl : j.CPL = s.CPL
  mode : in64BitMode j = in64BitMode s
  debug : debugPending j = debugPending s
  rip : j.RIP = s.RIP

theorem ClassificationView.of_context {tid : Tid} {j s : KernelState}
    (current : j.external.current = s.external.current)
    (phase : (j.external.task? tid).map Task.phase = (s.external.task? tid).map Task.phase)
    (cpl : j.CPL = s.CPL) (mode : in64BitMode j = in64BitMode s)
    (ctx : ThreadContext.capture j = ThreadContext.capture s) : ClassificationView tid j s := by
  refine ⟨current, phase, cpl, mode, ?_, congrArg ThreadContext.RIP ctx⟩
  exact congrArg (fun c : ThreadContext => c.Debug_Single_Step_Trap_Detected || c.Debug_Breakpoint_Trap_Detected ||
    c.Debug_Bus_Lock_Trap_Detected || c.Debug_Task_Switch_Trap_Detected) ctx

theorem ClassificationView.classify {tid j s} (view : ClassificationView tid j s)
    {R : KernelState → KernelState → Prop} (related : R j s) :
    AttemptPair R (Attempt.classify tid j) (Attempt.classify tid s) := by
  unfold Attempt.classify
  rw [view.current]
  split
  · exact .gap _
  have phase := view.phase
  cases jl : j.external.task? tid <;> cases sl : s.external.task? tid <;>
    simp only [jl, sl, Option.map_none, Option.map_some] at phase
  · exact .gap _
  · contradiction
  · contradiction
  · rename_i jt st
    simp only [Option.some.inj phase, view.cpl, view.mode, view.debug, view.rip]
    cases st.phase <;> repeat' first | exact .gap _ | exact .completed related | exact .syscall related | exact .trap _ related | split

theorem ChildSpace.refusal {rho a b} {j s : KernelState} (space : ChildSpace rho a b j.external.backing s.external.backing)
    (left : j.external.currentSpace? = some a) (right : s.external.currentSpace? = some b)
    (rip : j.RIP = s.RIP) :
    refusal (Attempt.fetch j.external) j.RIP = refusal (Attempt.fetch s.external) s.RIP := by
  have selected : ChildSpace rho (Memory.space j.external) (Memory.space s.external) j.external.backing s.external.backing := by
    simpa only [Memory.space, left, right, Option.getD_some] using space
  rw [selected.executionMemory.fetch, rip]

inductive GeneratedPair (R : KernelState → KernelState → Prop) :
    Option (X86.Machine.StepResult KernelData) → Option (X86.Machine.StepResult KernelData) → Prop where
  | diverges : GeneratedPair R none none
  | ended {j s} (success : Bool) : GeneratedPair R (some (.ended success j)) (some (.ended success s))
  | failed {j s} (reason : X86.Runtime.Error X86.Exception) :
      GeneratedPair R (some (.failed reason j)) (some (.failed reason s))
  | next {j s} (related : R j s) : GeneratedPair R (some (.next j)) (some (.next s))

def AttemptPass (p : Machine.Platform) (tsc : BitVec 64) (present : Bool)
    (entry : KernelState → KernelState → Prop) (after : KernelState) : Prop :=
  ∃ before solo bits, entry before solo ∧
    Machine.refusal (Attempt.fetch before.external) before.RIP = none ∧
    letI : X86.Machine.Bindings := attemptBindings p tsc
    X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
      some (.next after)

structure AttemptLocality (p : Machine.Platform) (tid : Tid) (tsc : BitVec 64) (present : Bool)
    (entry stopped : KernelState → KernelState → Prop) : Prop where
  refusal : ∀ {j s}, entry j s →
    Machine.refusal (Attempt.fetch j.external) j.RIP = Machine.refusal (Attempt.fetch s.external) s.RIP
  generated : ∀ {j s}, entry j s → Machine.refusal (Attempt.fetch s.external) s.RIP = none → ∀ bits : List Bool,
    letI : X86.Machine.Bindings := attemptBindings p tsc
    GeneratedPair stopped
      (X86.Machine.step (attemptState j bits) (Attempt.translation present) Attempt.delivery)
      (X86.Machine.step (attemptState s bits) (Attempt.translation present) Attempt.delivery)
  classify : ∀ {j s}, stopped j s → ClassificationView tid j s
  file : ∀ {j s trap}, AttemptPass p tsc present entry j → stopped j s → Attempt.classify tid j = .trap trap j →
    Option.Rel (fun a b => j.oracle.position = s.oracle.position ∧ entry {j with external := a} {s with external := b})
      (Attempt.repairWrite? j.external tid trap) (Attempt.repairWrite? s.external tid trap)
  growth : ∀ {j s trap}, AttemptPass p tsc present entry j → stopped j s → Attempt.classify tid j = .trap trap j →
    Attempt.repairWrite? j.external tid trap = none → ∀ fails,
    Option.Rel (fun a b => j.oracle.position = s.oracle.position ∧ entry {j with external := a} {s with external := b})
      (Attempt.growStack? j.external tid trap fails) (Attempt.growStack? s.external tid trap fails)

theorem AttemptLocality.runRestarting {p tid tsc present entry stopped}
    (loc : AttemptLocality p tid tsc present entry stopped) (fuel : Nat)
    (failing : Option Nat) (bits : List Bool) {j s : KernelState} (r : entry j s) :
    AttemptPair stopped
      (Attempt.runRestarting p tid tsc present failing (fun _ _ => {}) fuel bits j)
      (Attempt.runRestarting p tid tsc present failing (fun _ _ => {}) fuel bits s) := by
  induction fuel generalizing failing bits j s with
  | zero => exact .gap _
  | succ fuel ih =>
    simp only [Attempt.runRestarting, loc.refusal r]
    split
    · exact .gap _
    letI : X86.Machine.Bindings := attemptBindings p tsc
    rename_i admitted
    have allowed : Machine.refusal (Attempt.fetch s.external) s.RIP = none := by
      cases verdict : Machine.refusal (Attempt.fetch s.external) s.RIP with
      | none => rfl
      | some reason => exact False.elim (admitted reason verdict)
    have generated := loc.generated r allowed bits
    generalize gj : X86.Machine.step (attemptState j bits) (Attempt.translation present) Attempt.delivery = u at generated ⊢
    generalize gs : X86.Machine.step (attemptState s bits) (Attempt.translation present) Attempt.delivery = v at generated ⊢
    cases generated with
    | diverges | ended => exact .gap _
    | failed reason => cases reason <;> exact .gap _
    | @next a b post =>
      simp only
      have cls := (loc.classify post).classify post
      generalize ja : Attempt.classify tid a = u at cls ⊢
      generalize sb : Attempt.classify tid b = v at cls ⊢
      cases cls with
      | reject => exact .reject
      | completed r => exact .completed r
      | syscall r => exact .syscall r
      | gap e => exact .gap e
      | @trap trap x y xy =>
        obtain rfl := (classify_trap ja).1
        obtain rfl := (classify_trap sb).1
        simp only
        have pass : AttemptPass p tsc present entry x := ⟨j,s,bits,r,(loc.refusal r).trans allowed,gj⟩
        have file := loc.file pass post ja
        generalize jf : Attempt.repairWrite? x.external tid trap = m at file ⊢
        generalize sf : Attempt.repairWrite? y.external tid trap = n at file ⊢
        cases file with
        | some both => simp only [both.1]; exact ih failing _ both.2
        | none =>
          simp only
          have growth := loc.growth pass post ja jf (failing == some 0)
          generalize jg : Attempt.growStack? x.external tid trap (failing == some 0) = m at growth ⊢
          generalize sg : Attempt.growStack? y.external tid trap (failing == some 0) = n at growth ⊢
          cases growth with
          | none => exact .trap _ xy
          | some both => simp only [both.1]; exact ih (failing.map (· - 1)) _ both.2

theorem AttemptLocality.run {p tid} {inputs : StepInputs} {entry stopped}
    (loc : AttemptLocality p tid inputs.tsc inputs.pageFaultPresent entry stopped)
    {j s : KernelState} (jt : KernelData.UserExecution j.external tid) (st : KernelData.UserExecution s.external tid)
    {rho} (space : ChildSpace rho jt.space st.space j.external.backing s.external.backing)
    (cpl : j.CPL = s.CPL) (r : entry j s) :
    AttemptPair stopped (Attempt.run p j jt inputs) (Attempt.run p s st inputs) := by
  simp only [Attempt.run, cpl, space.page_count]
  split
  · exact .reject
  · exact loc.runRestarting _ _ _ r

end LinuxUserProofs.EngineProjection
