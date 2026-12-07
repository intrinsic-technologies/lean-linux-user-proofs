import X86Proofs.Instructions.Endbr64.Triple
import LinuxUserProofs.Step.Effect

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

theorem endBranchModel (tsc : BitVec 64) (pageFaultPresent : Bool) :
    @EndBranchModel KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩ ⟨Platform.deliver⟩
      (memoryModel tsc pageFaultPresent) :=
  @EndBranchModel.mk KernelData _ (Profile.bindings tsc)
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩ ⟨Platform.deliver⟩
    (memoryModel tsc pageFaultPresent)
    (fun {s} (h : Translation.UserModeReady s) => by rw [h.cr4]; decide)
    (fun {s} (h : Translation.UserModeReady s) => by rw [h.cpl]; decide)

theorem endbr64_engineStep_exact (s : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    (hcode : CodeIn (codeRange s.RIP [0xF3, 0x0F, 0x1E, 0xFA]) s) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      ReadyToStepAt inputs.tsc inputs.pageFaultPresent u ∧
      (nopEffect s.RIP 4).Holds s u ∧
      u.external = s.external := by
  letI : Bindings := Profile.bindings inputs.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel inputs.tsc inputs.pageFaultPresent
  letI := endBranchModel inputs.tsc inputs.pageFaultPresent
  exact engineStep_of_stepExact s tid task inputs hexecution h
    (endbr64_effect_step s.RIP) (endbr64_effect_exact s.RIP) hcode rfl
    (refusal_of_codeAt_legacy1 s [0xF3] 0x1E [0xFA] (by simpa using scanPrefix_f3) (by decide)
      (by decide) (by simp) (fun i hi => (hcode _ (mem_codeRange s.RIP _ i hi)).2)
      (hcode.below (by simp) (by simp)))

end LinuxUserProofs
