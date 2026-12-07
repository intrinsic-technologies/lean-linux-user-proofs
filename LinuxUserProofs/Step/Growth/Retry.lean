import LinuxUserProofs.Step.Growth
import LinuxUserProofs.Step.Growth.CallFault
import LinuxUserProofs.Lift.Exec

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUserProofs.Platform

set_option backward.isDefEq.lazyWhnfCore false

def accessState (s : KernelState) (length : Nat) : KernelState :=
  withNextIP (afterFetches (beforeFetch s) (length + 1)) (BitVec.add s.RIP (BitVec.ofNat 64 length))

def accessFaultState (s : KernelState) (length skip : Nat) : KernelState :=
  { accessState s length with oracle := oracleSkip (accessState s length).oracle skip }

def pushFaultState (s : KernelState) (length : Nat) : KernelState :=
  accessFaultState s length 336

theorem pushFaultState_eq (s : KernelState) (length : Nat) :
    pushFaultState s length = beforeStackTranslation (accessState s length) := rfl

theorem callFaultState_eq (s : KernelState) : callFaultState s = pushFaultState s 5 := rfl

theorem accessFaultState_preserved (s : KernelState) (length skip : Nat) :
    (accessFaultState s length skip).GPR = s.GPR ∧ (accessFaultState s length skip).RIP = s.RIP ∧
    (accessFaultState s length skip).RFLAGS = s.RFLAGS ∧
    (accessFaultState s length skip).external = s.external ∧
    (accessFaultState s length skip).oracle.position =
      s.oracle.position + 464 * (length + 1) + skip :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pushFaultState_preserved (s : KernelState) (length : Nat) :
    (pushFaultState s length).GPR = s.GPR ∧ (pushFaultState s length).RIP = s.RIP ∧
    (pushFaultState s length).RFLAGS = s.RFLAGS ∧
    (pushFaultState s length).external = s.external ∧
    (pushFaultState s length).oracle.position =
      s.oracle.position + 464 * (length + 1) + 336 :=
  accessFaultState_preserved s length 336

theorem dataReady_withNextIP {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] {t : X86.State σ} (h : DataModel.DataReady t)
    (ip : BitVec 64) : DataModel.DataReady (withNextIP t ip) :=
  DataModel.dataReady_of_fixedPart h rfl rfl

theorem accessFault_position (s : KernelState) (bits : List Bool) (length skip : Nat) (tid : Tid)
    (task : Task) (address : Bits 64) (errorCode : Bits 32) :
    (afterPageFault (accessFaultState (attemptState s bits) length skip) tid task address
      errorCode).oracle.position = 464 * (length + 1) + skip := by
  change 0 + 464 * (length + 1) + skip = _
  omega

theorem pushFault_position (s : KernelState) (bits : List Bool) (length : Nat) (tid : Tid)
    (task : Task) (address : Bits 64) (errorCode : Bits 32) :
    (afterPageFault (pushFaultState (attemptState s bits) length) tid task address
      errorCode).oracle.position = 464 * (length + 1) + 336 :=
  accessFault_position s bits length 336 tid task address errorCode

def accessRetryState (s : KernelState) (length : Nat) (address : Bits 64) (tid : Tid)
    (task : Task) (kernel : KernelData) (bits : List Bool) : KernelState :=
  attemptState { afterPageFault (accessState s length) tid task address 6 with
    external := kernel } bits

theorem accessRetryState_eq (s : KernelState) (first : List Bool) (length skip : Nat)
    (address : Bits 64) (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool) :
    attemptState { afterPageFault (accessFaultState (attemptState s first) length skip) tid task
        address 6 with external := kernel } bits =
      accessRetryState s length address tid task kernel bits := rfl

theorem callRetryState_eq (s : KernelState) (tid : Tid) (task : Task) (kernel : KernelData)
    (bits : List Bool) :
    callRetryState s tid task kernel bits =
      accessRetryState s 5 (pushAddr s) tid task kernel bits :=
  rfl

theorem accessRetryState_rflags (s : KernelState) (length : Nat) (address : Bits 64) (tid : Tid)
    (task : Task) (kernel : KernelData) (bits : List Bool)
    (hrf : Prelude.RFLAGS.ResumeFlagClear s.RFLAGS) :
    (clearRF (accessRetryState s length address tid task kernel bits)).RFLAGS = s.RFLAGS := by
  change Runtime.setSlice (s.RFLAGS ||| 65536) 16 1 0 = s.RFLAGS
  rw [clearRF_or_resumeFlag]
  exact congrArg (·.RFLAGS) (Prod.mk.inj (setRF_zero_run s hrf)).2

theorem accessRetryState_ready (tsc : BitVec 64) (pf : Bool) (s : KernelState) (length : Nat)
    (address : Bits 64) (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool)
    (h : ReadyToStepAt tsc pf s) :
    ReadyToStepAt tsc pf (clearRF (accessRetryState s length address tid task kernel bits)) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  have hr : ReadyToStep s := h
  have hflags := accessRetryState_rflags s length address tid task kernel bits hr.ready.rf
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hr.cpu.cs, hr.cpu.efer, hr.cpu.cr4, hr.cpu.debug, hr.cpu.aet⟩
  · exact ⟨hr.ready.event, hr.ready.active, hr.ready.sti, rfl,
      hr.ready.singleStep, hr.ready.taskSwitch, hr.ready.breakpoint, hr.ready.busLock,
      hflags.symm ▸ hr.ready.tf, hflags.symm ▸ hr.ready.rf, rfl, rfl⟩
  · exact DecoderFeatures.of_sameControls (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hr.features
  · refine ⟨hr.model.valid, hr.model.lma, hr.model.lme, ?_, hr.model.cr0,
      hr.model.cr4, hr.model.cpl, hr.model.control, ?_⟩
    · change (clearRF (accessRetryState s length address tid task kernel bits)).RFLAGS.AC = 0
      rw [hflags]
      exact hr.model.ac
    · exact hr.model.supported

theorem accessRetryState_registers (s : KernelState) (length : Nat) (address : Bits 64)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool)
    (hrf : Prelude.RFLAGS.ResumeFlagClear s.RFLAGS) :
    (clearRF (accessRetryState s length address tid task kernel bits)).GPR = s.GPR ∧
    (clearRF (accessRetryState s length address tid task kernel bits)).RIP = s.RIP ∧
    (clearRF (accessRetryState s length address tid task kernel bits)).RFLAGS = s.RFLAGS ∧
    (clearRF (accessRetryState s length address tid task kernel bits)).FS = s.FS ∧
    (clearRF (accessRetryState s length address tid task kernel bits)).GS = s.GS ∧
    (clearRF (accessRetryState s length address tid task kernel bits)).external = kernel ∧
    (clearRF (accessRetryState s length address tid task kernel bits)).CR2 = address :=
  ⟨rfl, rfl, accessRetryState_rflags s length address tid task kernel bits hrf, rfl, rfl, rfl, rfl⟩

theorem regRead_accessRetry (r : X86Proofs.Lift.Reg) (s : KernelState) (length : Nat)
    (address : Bits 64) (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool)
    (hrf : Prelude.RFLAGS.ResumeFlagClear s.RFLAGS) :
    r.read (clearRF (accessRetryState s length address tid task kernel bits)) = r.read s := by
  have hflags := accessRetryState_rflags s length address tid task kernel bits hrf
  cases r <;> simp only [X86Proofs.Lift.Reg.read, Operand.read, hflags] <;> rfl

theorem entriesOf_accessRetry (L : List X86Proofs.Lift.Reg) (s : KernelState) (length : Nat)
    (address : Bits 64) (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool)
    (hrf : Prelude.RFLAGS.ResumeFlagClear s.RFLAGS) :
    X86Proofs.Lift.entriesOf L (clearRF (accessRetryState s length address tid task kernel bits)) =
      X86Proofs.Lift.entriesOf L s := by
  simp only [X86Proofs.Lift.entriesOf,
    regRead_accessRetry _ s length address tid task kernel bits hrf]

theorem accessRetryState_fixedPart (tsc : BitVec 64) (pf : Bool) (s : KernelState) (length : Nat)
    (address : Bits 64) (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool)
    (h : ReadyToStepAt tsc pf s) :
    fixedPart (clearRF (accessRetryState s length address tid task kernel bits)) =
      fixedPart { s with CR2 := address } := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  have hr : ReadyToStep s := h
  have hflags := accessRetryState_rflags s length address tid task kernel bits hr.ready.rf
  have hmovss : s.Event_Blocked.MOVSS_BLOCKING = false := hr.ready.movss
  have hrep : s.Repeat_String_Operation = false := hr.ready.repeatClear
  have hmsr : s.«MSRLIST::In_Process» = false := hr.ready.msr
  have hblocked : { s.Event_Blocked with MOVSS_BLOCKING := false } = s.Event_Blocked := by
    cases hb : s.Event_Blocked
    rw [hb] at hmovss
    subst hmovss
    rfl
  calc fixedPart (clearRF (accessRetryState s length address tid task kernel bits))
      = fixedPart { s with
          CR2 := address
          RFLAGS := (clearRF (accessRetryState s length address tid task kernel bits)).RFLAGS
          Event_Blocked := { s.Event_Blocked with MOVSS_BLOCKING := false }
          Repeat_String_Operation := false
          «MSRLIST::In_Process» := false } := rfl
    _ = fixedPart { s with
          CR2 := address
          RFLAGS := s.RFLAGS
          Event_Blocked := s.Event_Blocked
          Repeat_String_Operation := s.Repeat_String_Operation
          «MSRLIST::In_Process» := s.«MSRLIST::In_Process» } := by
        rw [hflags, hblocked, hrep, hmsr]
    _ = fixedPart { s with CR2 := address } := rfl

theorem accessRetry_stepEffect {tsc : BitVec 64} {pf : Bool} {pre : KernelState → Prop}
    {code : CodeMap} {e : KernelState → Effect}
    (heffect : StepEffectAt tsc pf pre code e) (hexact : StepExactAt tsc pf pre code e)
    (s : KernelState) (length : Nat) (address : Bits 64) (tid : Tid) (task : Task)
    (kernel : KernelData) (bits : List Bool) (h : ReadyToStepAt tsc pf s)
    (hcode : CodeIn code (clearRF (accessRetryState s length address tid task kernel bits)))
    (hpre : pre (clearRF (accessRetryState s length address tid task kernel bits))) :
    ∃ u, StepAt tsc pf (accessRetryState s length address tid task kernel bits) u ∧
      ReadyToStepAt tsc pf u ∧
      (e (clearRF (accessRetryState s length address tid task kernel bits))).Holds
        (clearRF (accessRetryState s length address tid task kernel bits)) u ∧
      u.external =
        (applyWrites (clearRF (accessRetryState s length address tid task kernel bits))
          (e (clearRF (accessRetryState s length address tid task kernel bits))).writes).external := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  have hr : ReadyToStep (clearRF (accessRetryState s length address tid task kernel bits)) :=
    accessRetryState_ready tsc pf s length address tid task kernel bits h
  obtain ⟨u, hstep, hready, hholds⟩ := heffect _ hr hcode hpre
  refine ⟨u, ?_, hready, hholds, hexact _ hr hcode hpre u hstep⟩
  change X86.Machine.step _ _ _ = _
  rw [step_clearRF _ hr.readyToStepCore]
  exact hstep

open LinuxUser.Machine in
theorem runRestarting_accessRetry (tid : Tid) (tsc : BitVec 64) (pf : Bool)
    (failing : Option Nat) (fuel : Nat) (bits : List Bool) (s u : KernelState)
    (length skip : Nat) (address : Bits 64) (task : Task) (kernel : KernelData)
    (hcurrent : s.external.current = some tid)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hfault : StepAt tsc pf (attemptState s bits)
      (afterPageFault (accessFaultState (attemptState s bits) length skip) tid task address 6))
    (hrepair : Attempt.repairWrite?
      (afterPageFault (accessFaultState (attemptState s bits) length skip) tid task address
        6).external tid
      (pageFaultTrap { accessFaultState (attemptState s bits) length skip with CR2 := address } 6) =
        none)
    (hgrow : Attempt.growStack?
      (afterPageFault (accessFaultState (attemptState s bits) length skip) tid task address
        6).external tid
      (pageFaultTrap { accessFaultState (attemptState s bits) length skip with CR2 := address } 6)
      (failing == some 0) = some kernel)
    (hrefusal' : refusal (Attempt.fetch kernel) s.RIP = none)
    (hretry : StepAt tsc pf
      (accessRetryState s length address tid task kernel (bits.drop (464 * (length + 1) + skip))) u)
    (hclassify : Attempt.classify tid u = .completed u) :
    Attempt.runRestarting Machine.Profile.platform tid tsc pf failing (fun _ _ => {}) (fuel + 2)
      bits s = .completed u := by
  rw [runRestarting_grows Machine.Profile.platform tid tsc pf failing (fuel + 1) bits s _ _ _ kernel
    hrefusal hfault (afterPageFault_classify _ tid task address 6 hcurrent) hrepair hgrow,
    accessFault_position]
  exact runRestarting_of_step Machine.Profile.platform tid tsc pf _ fuel _ _ u hrefusal' hretry
    hclassify

open LinuxUser.Machine in
theorem engineStep_accessRetry (s u : KernelState) (tid : Tid)
    (ref : KernelData.UserExecution s.external tid) (inputs : StepInputs) (length skip : Nat)
    (address : Bits 64) (task : Task) (kernel : KernelData)
    (hcurrent : s.external.current = some tid)
    (hexecution : s.external.userExecution? tid = some ref) (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hfault : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (afterPageFault (accessFaultState (attemptState s inputs.bits) length skip) tid task
        address 6))
    (hrepair : Attempt.repairWrite?
      (afterPageFault (accessFaultState (attemptState s inputs.bits) length skip) tid task
        address 6).external tid
      (pageFaultTrap { accessFaultState (attemptState s inputs.bits) length skip with
        CR2 := address } 6) = none)
    (hgrow : Attempt.growStack?
      (afterPageFault (accessFaultState (attemptState s inputs.bits) length skip) tid task
        address 6).external tid
      (pageFaultTrap { accessFaultState (attemptState s inputs.bits) length skip with
        CR2 := address } 6) (inputs.failingStackGrowth == some 0) = some kernel)
    (hrefusal' : refusal (Attempt.fetch kernel) s.RIP = none)
    (hretry : StepAt inputs.tsc inputs.pageFaultPresent
      (accessRetryState s length address tid task kernel
        (inputs.bits.drop (464 * (length + 1) + skip))) u)
    (hclassify : Attempt.classify tid u = .completed u) :
    Engine.step Machine.Profile.platform s (.run inputs) = .next u [] := by
  have hrun : Attempt.run Machine.Profile.platform s ref inputs = .completed u := by
    unfold Attempt.run
    simp only [hcpl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact runRestarting_accessRetry tid inputs.tsc inputs.pageFaultPresent
      inputs.failingStackGrowth (ref.space.pages.size + 15) inputs.bits s u length skip address
      task kernel hcurrent hrefusal hfault hrepair hgrow hrefusal' hretry hclassify
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hexecution, hrun]

open X86Proofs.Lift LinuxUser.Machine LinuxUserProofs.VM in
theorem accessRetry_instrRel {img : X86Proofs.VM.Image KernelData} {K : Knows}
    (L : Lifting img K) {th : X86Proofs.VM.Thread KernelData} {s : KernelState}
    (hr : InstrRel L th s) (hready : ReadyToStepAt 0 true s) (length : Nat) (address : Bits 64)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool)
    (huser : UserCurrent kernel) (hcode : CodeIn img.code { s with external := kernel }) :
    InstrRel L (th.withStore kernel)
      (clearRF (accessRetryState s length address tid task kernel bits)) := by
  letI : Bindings := Profile.bindings 0
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  have hflags := accessRetryState_rflags s length address tid task kernel bits hready.ready.rf
  refine ⟨huser,
    (accessRetryState_ready 0 true s length address tid task kernel bits hready).readyMidRepAt,
    ?_, hr.fsgs, ⟨hr.setup.lstar, hr.setup.sce⟩, hcode, rfl, ?_⟩
  · intro hf
    exact Bool.noConfusion hf
  · have hb := L.store kernel hr.boundary
    apply L.context hb
    obtain ⟨hpc, hat⟩ := L.resumes hb
    refine ⟨hpc, hat.of_read_eq ?_⟩
    intro r
    cases r <;> try rfl
    all_goals simp only [Reg.read, ThreadContext.install, ThreadContext.capture, hflags]
    all_goals rfl

end LinuxUserProofs
