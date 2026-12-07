import X86Proofs.Step.Wrapper
import LinuxUser
import LinuxUserProofs.Platform.Profile

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86Proofs
open LinuxUser LinuxUser.Machine

abbrev attemptState (state : KernelState) (bits : List Bool) : KernelState :=
  { state with oracle := .ofList bits }

theorem readyToStepCore_attemptState {s : KernelState} (h : ReadyToStepCore s)
    (bits : List Bool) : ReadyToStepCore (attemptState s bits) :=
  ⟨h.cs, h.lma, h.cr4, h.debug, h.aet, h.event, h.active, h.sti, h.movss, h.singleStep,
    h.taskSwitch, h.breakpoint, h.busLock, h.tf, h.rf⟩

theorem machineStep_of_fetchAndExecute (p : Machine.Platform) (tsc : BitVec 64)
    (pageFaultPresent : Bool) (s t : KernelState) (h : ReadyToStepCore s)
    (hfetch :
      letI : Bindings := attemptBindings p tsc
      letI : Translate_Linear_To_Physical.Semantics KernelData :=
        ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
      Fetch_And_Execute.run (beforeFetch s) = some (.ok (), t))
    (hmode : In64BitMode t) :
    letI : Bindings := attemptBindings p tsc
    X86.Machine.step s ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
        ⟨Platform.deliver⟩ =
      some (.next (finishStep t)) :=
  letI : Bindings := attemptBindings p tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  step_of_fetchAndExecute s t h hfetch hmode

theorem classify_completed (tid : Tid) (u : KernelState) (task : Task)
    (hcurrent : u.external.current = some tid) (hfound : u.external.task? tid = some task)
    (huser : task.phase = .user) (hcpl : u.CPL = 3) (hmode : In64BitMode u)
    (hdebug : debugPending u = false) :
    Attempt.classify tid u = .completed u := by
  have hmode' : in64BitMode u = true := by
    unfold In64BitMode at hmode
    unfold in64BitMode
    rw [hmode]
  simp [Attempt.classify, hcurrent, hfound, huser, hcpl, hmode', hdebug]

theorem runRestarting_of_step (p : Machine.Platform) (tid : Tid) (tsc : BitVec 64)
    (pageFaultPresent : Bool) (failingStackGrowth : Option Nat) (fuel : Nat) (bits : List Bool)
    (s u : KernelState)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hstep :
      letI : Bindings := attemptBindings p tsc
      X86.Machine.step (attemptState s bits)
          ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩ ⟨Platform.deliver⟩ =
        some (.next u))
    (hclassify : Attempt.classify tid u = .completed u) :
    Attempt.runRestarting p tid tsc pageFaultPresent failingStackGrowth (fun _ _ => {}) (fuel + 1)
      bits s = .completed u := by
  unfold Attempt.runRestarting
  simp only [hrefusal]
  rw [hstep]
  simp only [hclassify]

theorem runRestarting_completed (p : Machine.Platform) (tid : Tid) (tsc : BitVec 64)
    (pageFaultPresent : Bool) (failingStackGrowth : Option Nat) (fuel : Nat) (bits : List Bool)
    (s t : KernelState)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (h : ReadyToStepCore (attemptState s bits))
    (hfetch :
      letI : Bindings := attemptBindings p tsc
      letI : Translate_Linear_To_Physical.Semantics KernelData :=
        ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
      Fetch_And_Execute.run (beforeFetch (attemptState s bits)) = some (.ok (), t))
    (hmode : In64BitMode t)
    (hclassify : Attempt.classify tid (finishStep t) = .completed (finishStep t)) :
    Attempt.runRestarting p tid tsc pageFaultPresent failingStackGrowth (fun _ _ => {}) (fuel + 1)
      bits s = .completed (finishStep t) :=
  runRestarting_of_step p tid tsc pageFaultPresent failingStackGrowth fuel bits s (finishStep t)
    hrefusal
    (machineStep_of_fetchAndExecute p tsc pageFaultPresent (attemptState s bits) t h hfetch hmode)
    hclassify

theorem run_of_step (p : Machine.Platform) (s u : KernelState) {tid : Tid}
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hstep :
      letI : Bindings := attemptBindings p inputs.tsc
      X86.Machine.step (attemptState s inputs.bits)
          ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩ ⟨Platform.deliver⟩ =
        some (.next u))
    (hclassify : Attempt.classify tid u = .completed u) :
    Attempt.run p s task inputs = .completed u := by
  unfold Attempt.run
  simp only [hcpl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact runRestarting_of_step p tid inputs.tsc inputs.pageFaultPresent inputs.failingStackGrowth _
    inputs.bits s u hrefusal hstep hclassify

theorem engineStep_of_step (p : Machine.Platform) (s u : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hcurrent : s.external.current = some tid)
    (hexecution : s.external.userExecution? tid = some task)
    (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hstep :
      letI : Bindings := attemptBindings p inputs.tsc
      X86.Machine.step (attemptState s inputs.bits)
          ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩ ⟨Platform.deliver⟩ =
        some (.next u))
    (hclassify : Attempt.classify tid u = .completed u) :
    Engine.step p s (.run inputs) = .next u [] := by
  simp [Engine.step, hcurrent, hexecution,
    run_of_step p s u task inputs hcpl hrefusal hstep hclassify]

theorem run_completed (p : Machine.Platform) (s t : KernelState) {tid : Tid}
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (h : ReadyToStepCore (attemptState s inputs.bits))
    (hfetch :
      letI : Bindings := attemptBindings p inputs.tsc
      letI : Translate_Linear_To_Physical.Semantics KernelData :=
        ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
      letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
      Fetch_And_Execute.run (beforeFetch (attemptState s inputs.bits)) = some (.ok (), t))
    (hmode : In64BitMode t)
    (hclassify : Attempt.classify tid (finishStep t) = .completed (finishStep t)) :
    Attempt.run p s task inputs = .completed (finishStep t) := by
  unfold Attempt.run
  simp only [hcpl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact runRestarting_completed p tid inputs.tsc inputs.pageFaultPresent
    inputs.failingStackGrowth _ inputs.bits s t hrefusal h hfetch hmode hclassify

theorem engineStep_completed (p : Machine.Platform) (s t : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hcurrent : s.external.current = some tid)
    (hexecution : s.external.userExecution? tid = some task)
    (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (h : ReadyToStepCore (attemptState s inputs.bits))
    (hfetch :
      letI : Bindings := attemptBindings p inputs.tsc
      letI : Translate_Linear_To_Physical.Semantics KernelData :=
        ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
      letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
      Fetch_And_Execute.run (beforeFetch (attemptState s inputs.bits)) = some (.ok (), t))
    (hmode : In64BitMode t)
    (hclassify : Attempt.classify tid (finishStep t) = .completed (finishStep t)) :
    Engine.step p s (.run inputs) = .next (finishStep t) [] := by
  simp [Engine.step, hcurrent, hexecution,
    run_completed p s t task inputs hcpl hrefusal h hfetch hmode hclassify]

theorem engineStep_externalFailure (p : Machine.Platform) (s u : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs) (reason : String)
    (current : s.external.current = some tid) (user : s.external.userExecution? tid = some task)
    (cpl : s.CPL = 3) (fetch : refusal (Attempt.fetch s.external) s.RIP = none)
    (failed : letI : Bindings := attemptBindings p inputs.tsc
      X86.Machine.step (attemptState s inputs.bits) (Attempt.translation inputs.pageFaultPresent)
        Attempt.delivery = some (.failed (.externalFailure reason) u)) :
    Engine.step p s (.run inputs) = .gap (.step reason) := by
  have attempt : Attempt.run p s task inputs = .gap (.step reason) := by
    rw [Attempt.run, ite_eq_right (by rw [cpl]; decide), Attempt.runRestarting, fetch]
    erw [failed]
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, user, attempt]

end LinuxUserProofs
