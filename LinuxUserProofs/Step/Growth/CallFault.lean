import LinuxUserProofs.Step.Growth.PushFault
import LinuxUserProofs.Step.Growth.Delivery
import X86Proofs.Instructions.Call.Step
import LinuxUserProofs.VM.Run

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUserProofs.Platform

set_option backward.isDefEq.lazyWhnfCore false

def callFaultState (s : KernelState) : KernelState :=
  beforeStackTranslation (withNextIP (afterFetches (beforeFetch s) 6) (BitVec.add s.RIP 5#64))

theorem call_rel32_unmapped (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (disp : BitVec 32) (space : AddressSpace)
    (h : ReadyToStepAt tsc pf s)
    (hcurrent : s.external.current = some tid)
    (htask : s.external.task? tid = some task) (huser : task.phase = .user)
    (hcode : CodeAt s.external s.RIP (0xE8 :: immBytes 32 disp))
    (hlow : s.RIP.toNat + 5 ≤ Memory.userLimit)
    (htarget : (BitVec.add (BitVec.add s.RIP 5#64) (disp.signExtend 64)).toNat < Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (pushAddr s).toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space)
    (hunmapped : space.mappingAt? (pushAddr s).toNat = none) :
    StepAt tsc pf s (afterPageFault (callFaultState s) tid task (pushAddr s) 6) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hr : ReadyToStep s := h
  have hb : BytesAt s s.RIP ([] ++ 0xE8 :: immBytes 32 disp) := CodeAt.bytesAt hcode
  have hl : s.RIP.toNat + ([] ++ 0xE8 :: immBytes 32 disp).length ≤ memoryLimit KernelData := by
    change s.RIP.toNat + 5 ≤ Memory.userLimit
    exact hlow
  have hfae := fetchAndExecute_scan_legacy0 s hr [] 0xE8 (immBytes 32 disp) (by simp)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by decide) hb hl
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (0xE8 :: immBytes 32 disp) := hb
  have f1 : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) =
      (.ok 0xE8, afterFetches (beforeFetch s) 2) := by
    have hf := X86Proofs.memFetch_run_of_bytesAt (beforeFetch s) 1 hr.fetchReady hc hl 0 (by simp) (by simp)
    rwa [show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0) = (beforeFetch s).RIP
      from BitVec.add_zero _] at hf
  have f2 : (Mem_Fetch (BitVec.add s.RIP 1#64) 32).run (afterFetches (beforeFetch s) 2) =
      (.ok disp, afterFetches (beforeFetch s) 6) :=
    memFetch_run_of_bytesAt_imm (beforeFetch s) 2 hr.fetchReady hc hl 32 (by decide) disp 1
      (immBytes_getElem?_append [0xE8] disp) (by simp) (by decide)
  have hm (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 hr.cpu.cs hr.cpu.efer.lma
  have hf : DecoderFeatures (afterFetches (beforeFetch s) 2) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hr.features
  have hp := pushStack_unmapped tsc pf
    (withNextIP (afterFetches (beforeFetch s) 6) (BitVec.add (BitVec.add s.RIP 1#64) 4#64))
    (DataModel.dataReady_of_fixedPart (hr.dataReadyAt 6) rfl rfl)
    (stackPtr s) (BitVec.add (BitVec.add s.RIP 1#64) 4#64) space hbound hpage hspace hunmapped
  have hdecode := decodeLegacy0_run_of_opcodeE8 _ _ _ (scanContext s.DS (PrefixSegments.ofState s) []) rfl f1 (hm 2)
  rw [decodeLegacy0OpcodeE8_run_of_call _ _ _ (hm 2) hf] at hdecode
  rw [call_rel32_form_fault _ _ _ _ disp rfl rfl f2 (hm 6) (hr.dataReadyAt 6)
    (by rw [add_ofNat_add]; exact htarget) _ _ hp] at hdecode
  rw [show BitVec.add s.RIP (BitVec.ofNat 64 ([] : List UInt8).length) = s.RIP
    from BitVec.add_zero _] at hfae
  have hfetch := hfae.trans (completeDecoded_run_error _ _ hdecode)
  have hcore := hr.readyToStepCore
  have hcore' : ReadyToStepCore (callFaultState s) :=
    ⟨hcore.cs, hcore.lma, hcore.cr4, hcore.debug, hcore.aet, hcore.event,
      hcore.active, hcore.sti, hcore.movss, hcore.singleStep, hcore.taskSwitch,
      hcore.breakpoint, hcore.busLock, hcore.tf, hcore.rf⟩
  have hhandle := handle_pf_linuxUser tsc (callFaultState s) tid task (pushAddr s) 6 hcore'
    rfl hr.model.cr0 hr.model.cpl hcurrent htask huser
  apply step_of_fetchAndExecute_fault s (callFaultState s) _ hcore (writePageFault (pushAddr s))
  · rw [add_ofNat_add] at hfetch
    exact hfetch
  · exact hhandle

theorem callFaultState_preserved (s : KernelState) :
    (callFaultState s).GPR = s.GPR ∧ (callFaultState s).RIP = s.RIP ∧
    (callFaultState s).RFLAGS = s.RFLAGS ∧ (callFaultState s).external = s.external ∧
    (callFaultState s).oracle.position = s.oracle.position + 3120 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change s.oracle.position + 464 * 6 + 336 = s.oracle.position + 3120
  omega

def callRetryState (s : KernelState) (tid : Tid) (task : Task) (kernel : KernelData)
    (bits : List Bool) : KernelState :=
  attemptState { afterPageFault (callFaultState s) tid task (pushAddr s) 6 with
    external := kernel } bits

theorem callRetryState_ready (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool)
    (h : ReadyToStepAt tsc pf s) :
    ReadyToStepAt tsc pf (clearRF (callRetryState s tid task kernel bits)) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  have hr : ReadyToStep s := h
  have hflags : (clearRF (callRetryState s tid task kernel bits)).RFLAGS = s.RFLAGS := by
    change Runtime.setSlice (s.RFLAGS ||| 65536) 16 1 0 = s.RFLAGS
    rw [clearRF_or_resumeFlag]
    exact congrArg (·.RFLAGS) (Prod.mk.inj (setRF_zero_run s hr.ready.rf)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hr.cpu.cs, hr.cpu.efer, hr.cpu.cr4, hr.cpu.debug, hr.cpu.aet⟩
  · exact ⟨hr.ready.event, hr.ready.active, hr.ready.sti, rfl,
      hr.ready.singleStep, hr.ready.taskSwitch, hr.ready.breakpoint, hr.ready.busLock,
      hflags.symm ▸ hr.ready.tf, hflags.symm ▸ hr.ready.rf, rfl, rfl⟩
  · exact DecoderFeatures.of_sameControls (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hr.features
  · refine ⟨hr.model.valid, hr.model.lma, hr.model.lme, ?_, hr.model.cr0,
      hr.model.cr4, hr.model.cpl, hr.model.control, ?_⟩
    · change (clearRF (callRetryState s tid task kernel bits)).RFLAGS.AC = 0
      rw [hflags]
      exact hr.model.ac
    · exact hr.model.supported

theorem callRetry_step (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool) (disp : BitVec 32)
    (h : ReadyToStepAt tsc pf s)
    (hcode : CodeAt kernel s.RIP (0xE8 :: immBytes 32 disp))
    (hlow : s.RIP.toNat + 5 ≤ Memory.userLimit)
    (htarget : (BitVec.add (BitVec.add s.RIP 5#64) (disp.signExtend 64)).toNat < Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hwrite : Accessible .Memory_Write kernel (pushAddr s) 8) :
    StepAt tsc pf (callRetryState s tid task kernel bits)
      (afterStep (clearRF (callRetryState s tid task kernel bits)) 5 fun t =>
        callState (callFrom false t (BitVec.add s.RIP 5#64)) (BitVec.add s.RIP 5#64)
          (BitVec.add (BitVec.add s.RIP 5#64) (disp.signExtend 64))) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hr : ReadyToStep (clearRF (callRetryState s tid task kernel bits)) :=
    callRetryState_ready tsc pf s tid task kernel bits h
  change X86.Machine.step _ _ _ = _
  rw [step_clearRF _ hr.readyToStepCore]
  exact call_rel32_step _ hr disp (CodeAt.bytesAt hcode) hlow htarget ⟨hbound, hwrite, trivial⟩

open X86Proofs.Lift LinuxUser.Machine LinuxUserProofs.VM in
theorem callRetry_instrRel {img : X86Proofs.VM.Image KernelData} {K : Knows}
    (L : Lifting img K) {th : X86Proofs.VM.Thread KernelData} {s : KernelState}
    (hr : InstrRel L th s) (hready : ReadyToStepAt 0 true s)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool)
    (huser : UserCurrent kernel) (hcode : CodeIn img.code { s with external := kernel }) :
    InstrRel L (th.withStore kernel) (clearRF (callRetryState s tid task kernel bits)) := by
  letI : Bindings := Profile.bindings 0
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  have hflags : (clearRF (callRetryState s tid task kernel bits)).RFLAGS = s.RFLAGS := by
    change Runtime.setSlice (s.RFLAGS ||| 65536) 16 1 0 = s.RFLAGS
    rw [clearRF_or_resumeFlag]
    exact congrArg (·.RFLAGS) (Prod.mk.inj (setRF_zero_run s hready.ready.rf)).2
  refine ⟨huser, (callRetryState_ready 0 true s tid task kernel bits hready).readyMidRepAt,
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
