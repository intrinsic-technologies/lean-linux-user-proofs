import X86Proofs.Step.Wrapper
import X86Proofs.Core.X87Trans

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type}

def clearRF (s : X86.State σ) : X86.State σ :=
  { s with RFLAGS := X86.Runtime.setSlice s.RFLAGS 16 1 0 }

theorem clearRF_rf (s : X86.State σ) : Prelude.RFLAGS.ResumeFlagClear (clearRF s).RFLAGS :=
  ⟨extractLsb'_setSlice_one s.RFLAGS 16 0 (by decide)⟩

theorem clearRF_tf (s : X86.State σ) :
    (clearRF s).RFLAGS.extractLsb' 8 1 = s.RFLAGS.extractLsb' 8 1 :=
  extractLsb'_setSlice_one_ne s.RFLAGS 16 8 0 (by decide) (by decide)

theorem setRF_run (s : X86.State σ) :
    (X86.RFLAGS.setRF 0).run s = (.ok (), clearRF s) := rfl

theorem clearRF_idempotent (s : X86.State σ) : clearRF (clearRF s) = clearRF s := by
  have h := setRF_zero_run (clearRF s) (clearRF_rf s)
  rw [setRF_run] at h
  exact (Prod.mk.inj h).2

theorem checkDebugTraps_run_clearRF [X86.Get_CPUID_Value.Binding σ]
    [X86.Helpers.Unimplemented_Feature.Binding σ]
    (s : X86.State σ) (branch : Bool) (h : ReadyToStepCore (clearRF s)) :
    (Check_Debug_Traps branch).run s = (.ok (), s) :=
  checkDebugTraps_run_of_clearResumeFlag s branch h

theorem step_run_clearRF [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    (s : X86.State σ) (h : ReadyToStepCore (clearRF s)) :
    Step.run s = Step.run (clearRF s) :=
  step_run_clearResumeFlag s h

theorem step_clearRF [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ]
    (s : X86.State σ) (h : ReadyToStepCore (clearRF s)) :
    X86.Machine.step s translation events =
      X86.Machine.step (clearRF s) translation events :=
  step_clearResumeFlag s h

end LinuxUserProofs
