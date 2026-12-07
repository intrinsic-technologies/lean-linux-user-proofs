import LinuxUserProofs.Step.Effect
import LinuxUserProofs.Step.StackModel
import LinuxUserProofs.Step.StringModel
import LinuxUserProofs.Instructions.Endbr64

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

def ForAllInputs
    (pre : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop) (s : KernelState) : Prop :=
  ∀ (tsc : BitVec 64) (pageFaultPresent : Bool),
    @pre (Profile.bindings tsc) ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      ⟨Platform.deliver⟩ (memoryModel tsc pageFaultPresent) (dataModel tsc pageFaultPresent)
      (stackModel tsc pageFaultPresent) s

theorem memoryLimit_memoryModel (tsc : BitVec 64) (pageFaultPresent : Bool) :
    @memoryLimit KernelData _ (@MemoryModel.toMemoryLayout KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩ ⟨Platform.deliver⟩
      (memoryModel tsc pageFaultPresent)) = Memory.userLimit :=
  rfl

theorem StepEffectAt.of_models
    {pre : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop} {code : CodeMap} {e : KernelState → Effect}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] [StringModel KernelData]
      [EndBranchModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit → StepEffect pre code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs pre) code e :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  haveI := stringModel tsc pageFaultPresent
  haveI := endBranchModel tsc pageFaultPresent
  StepEffect.mono_pre (h rfl) fun _ hs => hs tsc pageFaultPresent

theorem StepExactAt.of_models
    {pre : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop} {code : CodeMap} {e : KernelState → Effect}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] [StringModel KernelData]
      [EndBranchModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit → StepExact pre code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs pre) code e :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  haveI := stringModel tsc pageFaultPresent
  haveI := endBranchModel tsc pageFaultPresent
  StepExact.mono_pre (h rfl) fun _ hs => hs tsc pageFaultPresent

theorem StepEffectRepAt.of_stringModel
    {pre : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop} {code : CodeMap}
    {e : KernelState → Effect} {rep : KernelState → Bool}
    (h : ∀ [inst : Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] [StringModel KernelData],
      Prelude.UnitStringStride inst → StepEffectRep pre code e rep)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectRepAt tsc pageFaultPresent (ForAllInputs pre) code e rep :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  haveI := stringModel tsc pageFaultPresent
  StepEffectRep.mono_pre (h (unitStringStride tsc)) fun _ hs => hs tsc pageFaultPresent

theorem StepExactRepAt.of_stringModel
    {pre : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop} {code : CodeMap}
    {e : KernelState → Effect}
    (h : ∀ [inst : Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] [StringModel KernelData],
      Prelude.UnitStringStride inst → StepExactRep pre code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactRepAt tsc pageFaultPresent (ForAllInputs pre) code e :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  haveI := stringModel tsc pageFaultPresent
  StepExactRep.mono_pre (h (unitStringStride tsc)) fun _ hs => hs tsc pageFaultPresent

end LinuxUserProofs
