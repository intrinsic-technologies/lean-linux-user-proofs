import X86Proofs.Lift.Reg
import X86Proofs.CFG.IR
import LinuxUserProofs.Step.Engine
import LinuxUserProofs.Lift.Engine

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.Helpers X86Proofs X86Proofs.Lift
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

@[simp] theorem capture_install {σ : Type} (c : ThreadContext) (s : X86.State σ) :
    ThreadContext.capture (c.install s) = c :=
  rfl

@[simp] theorem install_capture {σ : Type} (s : X86.State σ) :
    (ThreadContext.capture s).install s = s :=
  rfl

@[simp] theorem capture_with {σ : Type} (s : X86.State σ) (cpl : Int) (next : BitVec 64)
    (k : σ) :
    ThreadContext.capture { s with CPL := cpl, Next_IP := next, external := k } =
      ThreadContext.capture s :=
  rfl

@[simp] theorem capture_external {σ : Type} (s : X86.State σ) (k : σ) :
    ThreadContext.capture { s with external := k } = ThreadContext.capture s :=
  rfl

@[simp] theorem install_rip {σ : Type} (c : ThreadContext) (s : X86.State σ) :
    (c.install s).RIP = c.RIP :=
  rfl

theorem Reg.read_install (r : Reg) (s t : KernelState) :
    r.read ((ThreadContext.capture s).install t) = r.read s := by
  cases r <;> rfl

def Reg.ofContext (r : Reg) (c : ThreadContext) : Value :=
  r.read (c.install (default : KernelState))

@[simp] theorem Reg.ofContext_capture (r : Reg) (s : KernelState) :
    Reg.ofContext r (ThreadContext.capture s) = r.read s :=
  Reg.read_install r s default

theorem Reg.read_install_ofContext (r : Reg) (c : ThreadContext) (s : KernelState) :
    r.read (c.install s) = Reg.ofContext r c :=
  (Reg.read_install r (c.install default) s).trans rfl

def argsOf (c : ThreadContext) : CFG.Values Value Reg.count :=
  Vector.ofFn fun i => Reg.ofContext (Reg.ofIndex i) c

@[simp] theorem argsOf_get (c : ThreadContext) (i : Nat) (hi : i < Reg.count) :
    (argsOf c)[i]'hi = Reg.ofContext (Reg.ofIndex i) c := by
  simp only [argsOf, Vector.getElem_ofFn]

structure ThreadReady (c : ThreadContext) : Prop where
  cs : FlatCode64 c.CS
  sti : c.Event_Blocked.STI_BLOCKING = false
  movss : c.Event_Blocked.MOVSS_BLOCKING = false
  singleStep : c.Debug_Single_Step_Trap_Detected = false
  taskSwitch : c.Debug_Task_Switch_Trap_Detected = false
  breakpoint : c.Debug_Breakpoint_Trap_Detected = false
  busLock : c.Debug_Bus_Lock_Trap_Detected = false
  tf : Prelude.RFLAGS.TrapFlagClear c.RFLAGS
  rf : Prelude.RFLAGS.ResumeFlagClear c.RFLAGS
  ac : c.RFLAGS.AC = 0
  repeatClear : c.Repeat_String_Operation = false
  valid : Profile.validSegments c = true
  fsgs : UserSegmentsReady c.CS c.FS c.GS

structure ThreadReadyIn (code : UserProcess.CodeMap) (c : ThreadContext) : Prop where
  ready : ThreadReady { c with Repeat_String_Operation := false }
  rep : c.Repeat_String_Operation = true → RepStringIn code c.RIP

theorem ThreadReadyIn.threadReady {code : UserProcess.CodeMap} {c : ThreadContext}
    (h : ThreadReadyIn code c) (hflag : c.Repeat_String_Operation = false) : ThreadReady c := by
  have e : ({ c with Repeat_String_Operation := false } : ThreadContext) = c := by
    obtain ⟨⟩ := c
    simp only at hflag
    subst hflag
    rfl
  exact e ▸ h.ready

theorem ThreadReady.readyIn {c : ThreadContext} (h : ThreadReady c) (code : UserProcess.CodeMap) :
    ThreadReadyIn code c where
  ready := ⟨h.cs, h.sti, h.movss, h.singleStep, h.taskSwitch, h.breakpoint, h.busLock, h.tf, h.rf,
    h.ac, rfl, h.valid, h.fsgs⟩
  rep hrep := absurd (hrep.symm.trans h.repeatClear) (by decide)

theorem segReady_nullData : SegReady (Loader.nullData true) where
  base := rfl
  mode64 := rfl
  system := rfl
  code := rfl

theorem fsgsReady_startThread (p : Platform) (entry stackPointer : Nat) :
    FsGsReady (Loader.startThread p entry stackPointer).FS
      (Loader.startThread p entry stackPointer).GS :=
  ⟨segReady_nullData, segReady_nullData⟩

structure ProcessorReady (s : KernelState) : Prop where
  efer : Prelude.EFER.LongModeActive s.IA32_EFER
  cr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4
  debug : Prelude.DR7.BreakpointsDisabled s.DR7
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  event : s.Current_Event = .No_Event
  active : s.Thread_Status = .THREAD_ACTIVE
  msr : s.«MSRLIST::In_Process» = false
  features : @DecoderFeatures (Profile.bindings 0) KernelData s
  cr0Value : s.CR0 = 0x80050033
  cr4Value : s.CR4 = 0x10620
  supported : Platform.supported { s with CPL := 3 } = true

structure SyscallSetup (s : KernelState) : Prop where
  lstar : s.IA32_LSTAR = syscallEntry
  sce : s.IA32_EFER.SCE = 1

theorem decoderFeatures_of_inputs {tsc tsc' : BitVec 64} {s : KernelState}
    (h : @DecoderFeatures (Profile.bindings tsc) KernelData s) :
    @DecoderFeatures (Profile.bindings tsc') KernelData s :=
  @DecoderFeatures.mk (Profile.bindings tsc') KernelData s
    (@DecoderFeatures.lzcnt (Profile.bindings tsc) KernelData s h)
    (@DecoderFeatures.mmx (Profile.bindings tsc) KernelData s h)
    (@DecoderFeatures.sse (Profile.bindings tsc) KernelData s h)
    (@DecoderFeatures.sse2 (Profile.bindings tsc) KernelData s h)
    (@DecoderFeatures.cetSS (Profile.bindings tsc) KernelData s h)
    (@DecoderFeatures.cmpxchg16b (Profile.bindings tsc) KernelData s h)

theorem with_cpl_self {σ : Type} (s : X86.State σ) (n : Int) (h : s.CPL = n) :
    ({ s with CPL := n } : X86.State σ) = s := by
  subst h
  rfl

theorem ReadyToStepAt.thread {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyToStepAt tsc pageFaultPresent s) (hfsgs : UserSegmentsReady s.CS s.FS s.GS) :
    ThreadReady (ThreadContext.capture s) :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  ⟨h.cpu.cs, h.ready.sti, h.ready.movss, h.ready.singleStep, h.ready.taskSwitch,
    h.ready.breakpoint, h.ready.busLock, h.ready.tf, h.ready.rf, h.model.ac, h.ready.repeatClear,
    h.model.valid, hfsgs⟩

theorem ReadyToStepAt.cpl {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyToStepAt tsc pageFaultPresent s) : s.CPL = 3 :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  (ReadyToStep.model (s := s) h).cpl

theorem ReadyToStepAt.processor {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyToStepAt tsc pageFaultPresent s) : ProcessorReady s :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  ⟨h.cpu.efer, h.cpu.cr4, h.cpu.debug, h.cpu.aet, h.ready.event, h.ready.active, h.ready.msr,
    decoderFeatures_of_inputs h.features, h.model.cr0, h.model.cr4,
    by rw [with_cpl_self s 3 h.model.cpl]; exact h.model.supported⟩

theorem ReadyMidRepAt.thread {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyMidRepAt tsc pageFaultPresent s) (hfsgs : UserSegmentsReady s.CS s.FS s.GS) :
    ThreadReady { ThreadContext.capture s with Repeat_String_Operation := false } :=
  ReadyToStepAt.thread (s := clearRep s) h hfsgs

theorem ReadyMidRepAt.cpl {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyMidRepAt tsc pageFaultPresent s) : s.CPL = 3 :=
  ReadyToStepAt.cpl (s := clearRep s) h

theorem ReadyMidRepAt.processor {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyMidRepAt tsc pageFaultPresent s) : ProcessorReady s :=
  have hp : ProcessorReady (clearRep s) := ReadyToStepAt.processor (s := clearRep s) h
  ⟨hp.efer, hp.cr4, hp.debug, hp.aet, hp.event, hp.active, hp.msr,
    @DecoderFeatures.of_sameControls (Profile.bindings 0) KernelData (clearRep s) s
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hp.features,
    hp.cr0Value, hp.cr4Value, hp.supported⟩

theorem ready_install {tsc : BitVec 64} {pageFaultPresent : Bool} {c : ThreadContext}
    {s : KernelState} (hc : ThreadReady c) (hs : ProcessorReady s) (next : BitVec 64)
    (k : KernelData) :
    ReadyToStepAt tsc pageFaultPresent
      { c.install s with CPL := 3, Next_IP := next, external := k } := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  have hfeatures : @DecoderFeatures (Profile.bindings tsc) KernelData s :=
    decoderFeatures_of_inputs hs.features
  exact ⟨⟨hc.cs, hs.efer, hs.cr4, hs.debug, hs.aet⟩,
    ⟨hs.event, hs.active, hc.sti, hc.movss, hc.singleStep, hc.taskSwitch, hc.breakpoint,
      hc.busLock, hc.tf, hc.rf, hc.repeatClear, hs.msr⟩,
    DecoderFeatures.of_sameControls (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hfeatures,
    ⟨hc.valid, hs.efer.lma, hs.efer.lme, hc.ac, hs.cr0Value, hs.cr4Value, rfl, hs.debug.value,
      hs.supported⟩⟩

theorem ready_install' {tsc : BitVec 64} {pageFaultPresent : Bool} {c : ThreadContext}
    {s : KernelState} (hc : ThreadReady c) (hs : ProcessorReady s) (hcpl : s.CPL = 3) :
    ReadyToStepAt tsc pageFaultPresent (c.install s) := by
  have h := ready_install (tsc := tsc) (pageFaultPresent := pageFaultPresent) hc hs s.Next_IP
    s.external
  have e : ({ c.install s with CPL := 3, Next_IP := s.Next_IP, external := s.external } :
      KernelState) = c.install s := by
    rw [← hcpl]
    rfl
  rwa [e] at h

theorem readyMidRepAt_install' {tsc : BitVec 64} {pageFaultPresent : Bool} {c : ThreadContext}
    {s : KernelState} (hc : ThreadReady { c with Repeat_String_Operation := false })
    (hs : ProcessorReady s) (hcpl : s.CPL = 3) :
    ReadyMidRepAt tsc pageFaultPresent (c.install s) := by
  have h := ready_install' (tsc := tsc) (pageFaultPresent := pageFaultPresent)
    (c := { c with Repeat_String_Operation := false }) (s := s) hc hs hcpl
  exact h

theorem ProcessorReady.install {s : KernelState} (h : ProcessorReady s) (c : ThreadContext)
    (cpl : Int) (next : BitVec 64) (k : KernelData) :
    ProcessorReady { c.install s with CPL := cpl, Next_IP := next, external := k } :=
  ⟨h.efer, h.cr4, h.debug, h.aet, h.event, h.active, h.msr,
    @DecoderFeatures.of_sameControls (Profile.bindings 0) KernelData s _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h.features,
    h.cr0Value, h.cr4Value, h.supported⟩

theorem ProcessorReady.external {s : KernelState} (h : ProcessorReady s) (k : KernelData) :
    ProcessorReady { s with external := k } :=
  ⟨h.efer, h.cr4, h.debug, h.aet, h.event, h.active, h.msr,
    @DecoderFeatures.of_sameControls (Profile.bindings 0) KernelData s _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h.features,
    h.cr0Value, h.cr4Value, h.supported⟩

theorem SyscallSetup.install {s : KernelState} (h : SyscallSetup s) (c : ThreadContext)
    (cpl : Int) (next : BitVec 64) (k : KernelData) :
    SyscallSetup { c.install s with CPL := cpl, Next_IP := next, external := k } :=
  ⟨h.lstar, h.sce⟩

theorem SyscallSetup.external {s : KernelState} (h : SyscallSetup s) (k : KernelData) :
    SyscallSetup { s with external := k } :=
  ⟨h.lstar, h.sce⟩

theorem SyscallSetup.of_fixedPart_clearRep {s u : KernelState} (h : SyscallSetup s)
    (hfixed : fixedPart (clearRep u) = fixedPart (clearRep s)) : SyscallSetup u :=
  ⟨(congrArg (·.IA32_LSTAR) hfixed).trans h.lstar,
    (congrArg (·.IA32_EFER.SCE) hfixed).trans h.sce⟩

theorem SyscallSetup.of_fixedPart {s u : KernelState} (h : SyscallSetup s)
    (hfixed : fixedPart u = fixedPart s) : SyscallSetup u :=
  ⟨(congrArg (·.IA32_LSTAR) hfixed).trans h.lstar,
    (congrArg (·.IA32_EFER.SCE) hfixed).trans h.sce⟩

end LinuxUserProofs.VM
