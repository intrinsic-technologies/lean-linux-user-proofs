import X86Proofs.Step.StackModel
import LinuxUserProofs.Step.DataModel

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86Proofs
open LinuxUser
open LinuxUserProofs.Platform

theorem valid_code_rpl {σ : Type} (state : X86.State σ) (valid : Profile.validState state = true) :
    Segment_Selector.RPL state.CS.selector = 3 := by
  simp only [Profile.validState, LinuxUser.Machine.Profile.validSegments,
    LinuxUser.Machine.ThreadContext.capture, Bool.and_eq_true, beq_iff_eq] at valid
  exact valid.1.1.1.2

theorem stackModel (tsc : BitVec 64) (pageFaultPresent : Bool) :
    @StackModel KernelData _ (Profile.bindings tsc)
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      ⟨LinuxUser.Machine.Platform.deliver⟩ (memoryModel tsc pageFaultPresent)
      (dataModel tsc pageFaultPresent) :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  { modelReady_stack := fun h => (valid_stack_metadata _ h.valid).2.1
    dataReady_cet := fun h => ⟨by
      change (Translation.UserModeReady _) at h
      rw [h.cr4]
      decide⟩
    translateStack := fun h linear count hnum hpos hsize shadow implicitAccess hcpl bound hmem =>
      translate_identity (pageFaultPresent := pageFaultPresent) _ h linear .Memory_Write count
        hnum hpos hsize shadow implicitAccess
        (by rw [hcpl, valid_code_rpl _ h.valid, h.cpl]; decide) bound hmem }

end LinuxUserProofs
