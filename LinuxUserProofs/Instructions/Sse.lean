import X86Proofs.Program.ReadWrite.Aligned
import X86Proofs.Lift.Float
import X86Proofs.Instructions.Pxor.Generated.XX.Triple
import X86Proofs.Instructions.MovapsStore.Triple
import X86Proofs.Core.ReadOnly
import LinuxUserProofs.Step.Models

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

theorem profile_cpuidResult0 {σ : Type} (tsc : BitVec 64) (s : X86.State σ) :
    cpuidResult (Profile.bindings tsc).processor s 0#32 0#32 =
      .ok (0x14, 0x756e6547, 0x6c65746e, 0x49656e69) := by
  unfold cpuidResult
  rw [show (Profile.bindings tsc).processor = _root_.LinuxUser.Machine.Profile.processor from rfl,
    Profile.processor_cpuid]
  with_unfolding_all rfl

theorem profile_cpuidResult1 {σ : Type} (tsc : BitVec 64) (s : X86.State σ) :
    cpuidResult (Profile.bindings tsc).processor s 1#32 0#32 = .ok (0, 0x800, 0, 0x07899171) := by
  unfold cpuidResult
  rw [show (Profile.bindings tsc).processor = _root_.LinuxUser.Machine.Profile.processor from rfl,
    Profile.processor_cpuid]
  cases s.CR4.getLsbD 18 <;> with_unfolding_all rfl

theorem profile_sseFeatures {σ : Type} (tsc : BitVec 64) (s : X86.State σ) :
    Prelude.ReportsCPUFeature (Profile.bindings tsc).processor s CPUID_SSE_Encoding true ∧
      Prelude.ReportsCPUFeature (Profile.bindings tsc).processor s CPUID_SSE2_Encoding true :=
  ⟨reportsCPUFeature_leaf1 25 (profile_cpuidResult0 tsc s) (by decide) (profile_cpuidResult1 tsc s),
    reportsCPUFeature_leaf1 26 (profile_cpuidResult0 tsc s) (by decide)
      (profile_cpuidResult1 tsc s)⟩

theorem profile_sse (tsc : BitVec 64) (s : KernelState) :
    Prelude.ReportsCPUFeature (Profile.bindings tsc).processor s CPUID_SSE_Encoding true :=
  (profile_sseFeatures tsc s).1

theorem profile_sse2 (tsc : BitVec 64) (s : KernelState) :
    Prelude.ReportsCPUFeature (Profile.bindings tsc).processor s CPUID_SSE2_Encoding true :=
  (profile_sseFeatures tsc s).2

theorem supportedSSE_of_environment (tsc : BitVec 64) {s : KernelState}
    (h : Translation.UserModeReady s) :
    Prelude.SupportedSSE (Profile.bindings tsc).processor s :=
  ⟨profile_sse tsc s, ⟨by rw [h.cr0]; rfl, by rw [h.cr0]; rfl⟩,
    ⟨by rw [h.cr4]; rfl, by rw [h.cr4]; rfl⟩⟩

theorem ReadyToStepAt.sse {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyToStepAt tsc pageFaultPresent s) :
    Prelude.SupportedSSE (Profile.bindings tsc).processor s := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  exact supportedSSE_of_environment tsc (ReadyToStep.model h)

theorem StepEffectAt.of_sse {p : BitVec 64} {code : CodeMap} {e : KernelState → Effect}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepEffect (SsePre p) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (fun s => s.RIP = p) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  intro s hready hcode hrip
  exact h s hready hcode ⟨hrip, ReadyToStepAt.sse hready⟩

theorem StepExactAt.of_sse {p : BitVec 64} {code : CodeMap} {e : KernelState → Effect}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepExact (SsePre p) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (fun s => s.RIP = p) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  intro s hready hcode hrip
  exact h s hready hcode ⟨hrip, ReadyToStepAt.sse hready⟩

theorem StepEffectAt.of_sse2 {p : BitVec 64} {code : CodeMap} {e : KernelState → Effect}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepEffect (Sse2Pre p) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (fun s => s.RIP = p) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  intro s hready hcode hrip
  exact h s hready hcode ⟨⟨hrip, ReadyToStepAt.sse hready⟩, profile_sse2 tsc s⟩

theorem StepExactAt.of_sse2 {p : BitVec 64} {code : CodeMap} {e : KernelState → Effect}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepExact (Sse2Pre p) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (fun s => s.RIP = p) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  intro s hready hcode hrip
  exact h s hready hcode ⟨⟨hrip, ReadyToStepAt.sse hready⟩, profile_sse2 tsc s⟩

section FloatingPoint

variable {p : BitVec 64} {addr : KernelState → BitVec 64} {len : Nat}
  {tsc : BitVec 64} {pf : Bool} {s : KernelState}

local macro "fp_models " ts:term:max fault:term:max : tactic =>
  `(tactic| (
    letI : Bindings := Profile.bindings $ts
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := $fault)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel $ts $fault
    letI := dataModel $ts $fault
    haveI := stackModel $ts $fault))

theorem fpSsePre (h : ReadyToStepAt tsc pf s) (hrip : s.RIP = p) :
    ForAllInputs (SsePre p) s := by
  intro ts _
  letI : Bindings := Profile.bindings ts
  exact ⟨hrip, h.sse⟩

theorem fpSseLoadPre (h : ReadyToStepAt tsc pf s) (hg : ForAllInputs (DataLoadPre p addr len) s) :
    ForAllInputs (DataSseLoadPre p addr len) s := by
  intro ts fault
  fp_models ts fault
  obtain ⟨hrip, hr⟩ := hg ts fault
  exact ⟨hrip, h.sse, hr⟩

theorem fpSseAlignedLoadPre (h : ReadyToStepAt tsc pf s) (hg : ForAllInputs (DataAlignedLoadPre p addr 16 16) s) :
    ForAllInputs (DataSseAlignedLoadPre p addr) s := by
  intro ts fault
  fp_models ts fault
  obtain ⟨⟨hrip, hr⟩, ha⟩ := hg ts fault
  exact ⟨hrip, h.sse, hr, ha⟩

theorem fpSse2Pre (h : ReadyToStepAt tsc pf s) (hrip : s.RIP = p) :
    ForAllInputs (Sse2Pre p) s := by
  intro ts _
  letI : Bindings := Profile.bindings ts
  exact ⟨⟨hrip, h.sse⟩, profile_sse2 ts s⟩

theorem fpSse2LoadPre (h : ReadyToStepAt tsc pf s) (hg : ForAllInputs (DataLoadPre p addr len) s) :
    ForAllInputs (DataSse2LoadPre p addr len) s := by
  intro ts fault
  fp_models ts fault
  obtain ⟨hrip, hr⟩ := hg ts fault
  exact ⟨⟨hrip, h.sse, hr⟩, profile_sse2 ts s⟩

theorem fpSse2AlignedLoadPre (h : ReadyToStepAt tsc pf s) (hg : ForAllInputs (DataAlignedLoadPre p addr 16 16) s) :
    ForAllInputs (DataSse2AlignedLoadPre p addr) s := by
  intro ts fault
  fp_models ts fault
  obtain ⟨⟨hrip, hr⟩, ha⟩ := hg ts fault
  exact ⟨hrip, h.sse, profile_sse2 ts s, hr, ha⟩

private abbrev FpOperandPre := ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
  [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData] [DataModel KernelData]
  [StackModel KernelData], KernelState → Prop

theorem StepEffectAt.of_fp {pre : FpOperandPre} {guard ok : KernelState → Prop} {code : CodeMap}
    {e : KernelState → Effect}
    (hguard : ∀ {tsc pf s}, ReadyToStepAt tsc pf s → guard s → ForAllInputs pre s)
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData] [DataModel KernelData]
      [StackModel KernelData], StepEffect (FpPre pre ok) code e)
    (hok : ∀ s, ok s) (tsc : BitVec 64) (pf : Bool) :
    StepEffectAt tsc pf (Lift.FpMasked guard) code e := by
  fp_models tsc pf
  intro s hr hc hg
  exact h s hr hc ⟨hguard hr hg.1 tsc pf, hg.2, hok s⟩

theorem StepExactAt.of_fp {pre : FpOperandPre} {guard ok : KernelState → Prop} {code : CodeMap}
    {e : KernelState → Effect}
    (hguard : ∀ {tsc pf s}, ReadyToStepAt tsc pf s → guard s → ForAllInputs pre s)
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData] [DataModel KernelData]
      [StackModel KernelData], StepExact (FpPre pre ok) code e)
    (hok : ∀ s, ok s) (tsc : BitVec 64) (pf : Bool) :
    StepExactAt tsc pf (Lift.FpMasked guard) code e := by
  fp_models tsc pf
  intro s hr hc hg
  exact h s hr hc ⟨hguard hr hg.1 tsc pf, hg.2, hok s⟩

end FloatingPoint

section Memory

variable {p : BitVec 64} {addr : KernelState → BitVec 64} {len : Nat} {code : CodeMap}
  {e : KernelState → Effect}

theorem StepEffectAt.of_sseLoad
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepEffect (DataSseLoadPre p addr len) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs (DataLoadPre p addr len)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨hrip, hread⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, hread⟩

theorem StepExactAt.of_sseLoad
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepExact (DataSseLoadPre p addr len) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs (DataLoadPre p addr len)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨hrip, hread⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, hread⟩

theorem StepEffectAt.of_sse2Load
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepEffect (DataSse2LoadPre p addr len) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs (DataLoadPre p addr len)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨hrip, hread⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨⟨hrip, ReadyToStepAt.sse hready, hread⟩, profile_sse2 tsc s⟩

theorem StepExactAt.of_sse2Load
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepExact (DataSse2LoadPre p addr len) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs (DataLoadPre p addr len)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨hrip, hread⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨⟨hrip, ReadyToStepAt.sse hready, hread⟩, profile_sse2 tsc s⟩

theorem StepEffectAt.of_sseAlignedLoad
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepEffect (DataSseAlignedLoadPre p addr) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs (DataAlignedLoadPre p addr 16 16)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨⟨hrip, hread⟩, haligned⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, hread, haligned⟩

theorem StepExactAt.of_sseAlignedLoad
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepExact (DataSseAlignedLoadPre p addr) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs (DataAlignedLoadPre p addr 16 16)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨⟨hrip, hread⟩, haligned⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, hread, haligned⟩

theorem StepEffectAt.of_sse2AlignedLoad
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepEffect (DataSse2AlignedLoadPre p addr) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs (DataAlignedLoadPre p addr 16 16)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨⟨hrip, hread⟩, haligned⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, profile_sse2 tsc s, hread, haligned⟩

theorem StepExactAt.of_sse2AlignedLoad
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepExact (DataSse2AlignedLoadPre p addr) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs (DataAlignedLoadPre p addr 16 16)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨⟨hrip, hread⟩, haligned⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, profile_sse2 tsc s, hread, haligned⟩

theorem StepEffectAt.of_sseStore
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepEffect (DataSseStorePre p addr len) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs (DataStorePre p addr len)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨hrip, hwrite⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, hwrite⟩

theorem StepExactAt.of_sseStore
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepExact (DataSseStorePre p addr len) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs (DataStorePre p addr len)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨hrip, hwrite⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, hwrite⟩

theorem StepEffectAt.of_sse2Store
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepEffect (DataSse2StorePre p addr len) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs (DataStorePre p addr len)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨hrip, hwrite⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨⟨hrip, ReadyToStepAt.sse hready, hwrite⟩, profile_sse2 tsc s⟩

theorem StepExactAt.of_sse2Store
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepExact (DataSse2StorePre p addr len) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs (DataStorePre p addr len)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨hrip, hwrite⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨⟨hrip, ReadyToStepAt.sse hready, hwrite⟩, profile_sse2 tsc s⟩

theorem StepEffectAt.of_sseAlignedStore
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepEffect (DataSseAlignedStorePre p addr) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs (DataAlignedStorePre p addr 16 16)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨⟨hrip, hwrite⟩, haligned⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, hwrite, haligned⟩

theorem StepExactAt.of_sseAlignedStore
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepExact (DataSseAlignedStorePre p addr) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs (DataAlignedStorePre p addr 16 16)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨⟨hrip, hwrite⟩, haligned⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨hrip, ReadyToStepAt.sse hready, hwrite, haligned⟩

theorem StepEffectAt.of_sse2AlignedStore
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepEffect (DataSse2AlignedStorePre p addr) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepEffectAt tsc pageFaultPresent (ForAllInputs (DataAlignedStorePre p addr 16 16)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨⟨hrip, hwrite⟩, haligned⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨⟨hrip, ReadyToStepAt.sse hready, hwrite, haligned⟩,
    profile_sse2 tsc s⟩

theorem StepExactAt.of_sse2AlignedStore
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit →
        StepExact (DataSse2AlignedStorePre p addr) code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) :
    StepExactAt tsc pageFaultPresent (ForAllInputs (DataAlignedStorePre p addr 16 16)) code e := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  haveI := stackModel tsc pageFaultPresent
  intro s hready hcode hs
  obtain ⟨⟨hrip, hwrite⟩, haligned⟩ := hs tsc pageFaultPresent
  exact h rfl s hready hcode ⟨⟨hrip, ReadyToStepAt.sse hready, hwrite, haligned⟩,
    profile_sse2 tsc s⟩

end Memory

theorem pxor_xmm0_xmm0_engineStep_exact (s : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    (hcode : CodeIn (codeRange s.RIP [0x66, 0x0F, 0xEF, 0xC0]) s) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      ReadyToStepAt inputs.tsc inputs.pageFaultPresent u ∧
      (pxorXmmXmmEffect s.RIP 4 0 0 s).Holds s u ∧ u.external = s.external := by
  letI := memoryModel inputs.tsc inputs.pageFaultPresent
  exact engineStep_of_stepExact s tid task inputs hexecution h
    (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step s.RIP 0xC0 rfl) _ _)
    (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact s.RIP 0xC0 rfl) _ _) hcode rfl
    (refusal_of_codeAt s _ (by decide) (fun i hi => (hcode _ (mem_codeRange s.RIP _ i hi)).2)
      (hcode.below (by simp) (by simp)))

theorem movaps_m128_xmm_engineStep_exact (s : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (hcode : CodeIn (codeRange s.RIP (0x0F :: 0x29 :: am.modrm reg :: am.tail)) s)
    (hfree : refusalFree (0x0F :: 0x29 :: am.modrm reg :: am.tail) = true)
    (hwriteLow : (am.addrAt s (3 + am.tail.length)).toNat + 16 ≤ Memory.userLimit)
    (hwrite : Accessible .Memory_Write s.external (am.addrAt s (3 + am.tail.length)) 16)
    (halign : (am.addrAt s (3 + am.tail.length)).toNat % 16 = 0) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      ReadyToStepAt inputs.tsc inputs.pageFaultPresent u ∧
      (movapsM128XmmEffect s.RIP (3 + am.tail.length) (gprNumber 0 0 reg) am s).Holds s u ∧
      u.external = memStore s.external (am.addrAt s (3 + am.tail.length))
        ((Operand.xmm (gprNumber 0 0 reg) : Operand 128).read s) := by
  letI := memoryModel inputs.tsc inputs.pageFaultPresent
  have := am.tail_length_le
  obtain ⟨u, hstep, hready, hholds, hexternal⟩ :=
    engineStep_of_stepExact s tid task inputs hexecution h
      (StepEffectAt.of_sseAlignedStore
        (fun _ => movaps_m128_xmm_effect_step_data s.RIP reg am hv hx hb) _ _)
      (StepExactAt.of_sseAlignedStore
        (fun _ => movaps_m128_xmm_effect_exact_data s.RIP reg am hv hx hb) _ _) hcode
      (fun tsc pf => by
        letI : Bindings := Profile.bindings tsc
        letI : Translate_Linear_To_Physical.Semantics KernelData :=
          ⟨Platform.translate (pageFaultPresent := pf)⟩
        letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
        letI := memoryModel tsc pf
        letI := dataModel tsc pf
        exact ⟨⟨rfl, ⟨hwriteLow, hwrite, trivial⟩⟩, halign⟩)
      (refusal_of_codeAt s _ hfree (fun i hi => (hcode _ (mem_codeRange s.RIP _ i hi)).2)
        (hcode.below (by simp) (by simp; omega)))
  refine ⟨u, hstep, hready, hholds, hexternal.trans ?_⟩
  simp only [movapsM128XmmEffect, storeEffect, applyWrites, List.foldl, Write.apply, Operand.write]
  rfl

end LinuxUserProofs
