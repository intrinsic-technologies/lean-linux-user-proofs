import X86.Instructions.SYSCALL
import X86Proofs.Step.Escape
import X86Proofs.Step.Decode.Legacy1Opcode05
import LinuxUserProofs.Step.Engine
import LinuxUserProofs.Step.Refusal
import LinuxUserProofs.Platform.BaselineFetch
import LinuxUserProofs.Step.Tasks
import X86Proofs.Program.ReadWrite.Stack
import X86Proofs.Instructions.Endbr64.Form
import X86Proofs.Step.X87

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform LinuxUserProofs.SpecMRun

namespace Syscall

variable {σ : Type}

theorem run_modify {ε τ : Type} (state : τ) (update : τ → τ) :
    (modify update : SpecM ε τ Unit).run state = (.ok (), update state) := by rfl

private theorem run_getThe {ε τ : Type} (state : τ) :
    (getThe τ : SpecM ε τ τ).run state = (.ok state, state) := rfl

def syscallCodeSegment (state : X86.State σ) : Segment :=
  { selector := Segment_Selector.setRPL (BitVec.extractLsb' 32 16 state.IA32_STAR) 0
    descriptor := ⟨0x00af9b000000ffff, 0x0010000000000000⟩
    descriptor_high := ⟨0, 0xffffffff00000000⟩
    descriptor_valid := some true
    is_stack := some false
    is_code := some true
    is_64bit_mode_data_segment := some false }

def syscallStackSegment (state : X86.State σ) : Segment :=
  { state.SS with
    selector := BitVec.add (BitVec.extractLsb' 32 16 state.IA32_STAR) 8
    descriptor := InitializedBits.ofValue 0x00cf93000000ffff
    descriptor_high := match state.SS.descriptor_high with
      | ⟨payload, unwritten⟩ => ⟨setSlice payload 0 32 0, setSlice unwritten 0 32 0⟩
    descriptor_valid := some true
    is_stack := some true
    is_code := some false
    is_64bit_mode_data_segment := some false }

def syscallResult (state : X86.State σ) : X86.State σ :=
  { state with
    CPL := 0
    CS := syscallCodeSegment state
    SS := syscallStackSegment state
    RIP := state.IA32_LSTAR
    Branch_Taken := true
    GPR := Vector.set (Vector.set state.GPR 1 state.Next_IP (by omega)) 11 state.RFLAGS (by omega)
    RFLAGS := state.RFLAGS &&& ~~~state.IA32_FMASK ||| 2 }

theorem selector_ring0 (selector : Bits 16) :
    Segment_Selector.RPL (Segment_Selector.setRPL selector 0) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  change (BitVec.extractLsb' 0 2 (setSlice selector 0 2 0)).getLsbD index = _
  rw [BitVec.getLsbD_extractLsb']
  simp only [Nat.zero_add]
  rw [getLsbD_setSlice _ 0 2 0 index (by omega)]
  simp [show index < 2 from bound]

theorem supportedIntegerCR4 : Prelude.SupportedIntegerCR4 (0x10620 : CR4_Type) :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide⟩, ⟨by decide⟩, ⟨by decide⟩,
    ⟨by decide⟩⟩

theorem shadow_off (state : X86.State σ) (lower : 0 ≤ state.CPL) (upper : state.CPL ≤ 3)
    (cr4 : state.CR4 = 0x10620) :
    (CET.Is_Shadow_Stack_Enabled state.CPL).run state = (.ok false, state) :=
  isShadowStackEnabled_run state ⟨lower, upper⟩ (cr4 ▸ supportedIntegerCR4)

theorem end_branch_off (state : X86.State σ) (lower : 0 ≤ state.CPL) (upper : state.CPL ≤ 3)
    (cr4 : state.CR4 = 0x10620) :
    (Is_End_Branch_Enabled state.CPL).run state = (.ok false, state) :=
  isEndBranchEnabled_run_of_cet state ⟨lower, upper⟩ (by rw [cr4]; decide)

theorem current_mode (state : X86.State σ) (cr0 : state.CR0 = 0x80050033)
    (lma : state.IA32_EFER.LMA = 1) : Current_Mode.run state = (.ok .IA32e_Mode, state) :=
  currentMode_run state ⟨by rw [cr0]; decide, by rw [cr0]; decide⟩ lma

theorem branch_far (state : X86.State σ) (segment : Segment) (address : Bits 64)
    (cr0 : state.CR0 = 0x80050033) (lma : state.IA32_EFER.LMA = 1)
    (selector : Segment_Selector.RPL segment.selector = 0) :
    (Branch_Far segment address).run state =
      (.ok (), {state with CS := segment, RIP := address, Branch_Taken := true, CPL := 0}) := by
  unfold Branch_Far
  simp only [run_bind, run_modify]
  rw [current_mode {state with CS := segment, RIP := address, Branch_Taken := true} cr0 lma]
  simp only [run_bind, Fetch.run_get, selector, unsigned_eq, CPL.assign, run_modify]
  rfl

def finishStack : SpecM Exception (X86.State σ) Unit := do
  SS.setselector (← Std.Bits.Add_int (n := 16) (Runtime.sliceInclusive (← get).IA32_STAR 47 32) 8)

  SS.setdescriptor (Runtime.InitializedBits.ofValue (← Std.Bits.Zero 64))
  SS.assign (← Set_Segment_Base (← Std.Bits.Zero 64) (← get).SS)
  let value ← Std.Bits.All_Ones 20
  SS.setdescriptor (← Segment_Descriptor.setLimit.partial (← get).SS.descriptor value)

  SS.setdescriptor (← Segment_Descriptor.setA.partial (← get).SS.descriptor (1 : Runtime.Bit))
  SS.setdescriptor (← Segment_Descriptor.setR.partial (← get).SS.descriptor (1 : Runtime.Bit))
  SS.setdescriptor (← Segment_Descriptor.setConforming.partial (← get).SS.descriptor (0 :
    Runtime.Bit))
  SS.setdescriptor (← Segment_Descriptor.setCode.partial (← get).SS.descriptor (0 : Runtime.Bit))

  SS.setdescriptor (← Segment_Descriptor.setS.partial (← get).SS.descriptor (1 : Runtime.Bit))
  SS.setdescriptor (← Segment_Descriptor.setDPL.partial (← get).SS.descriptor (0 : Bits 2))
  SS.setdescriptor (← Segment_Descriptor.setP.partial (← get).SS.descriptor (1 : Runtime.Bit))
  SS.setdescriptor (← Segment_Descriptor.setD.partial (← get).SS.descriptor (1 : Runtime.Bit))
  SS.setdescriptor (← Segment_Descriptor.setG.partial (← get).SS.descriptor (1 : Runtime.Bit))

  SS.setdescriptor_valid (some true)
  SS.setis_stack (some true)
  SS.setis_code (some false)
  SS.setis_64bit_mode_data_segment (some false)

theorem finishStack_run (state : X86.State σ) :
    finishStack.run state = (.ok (), {state with SS := syscallStackSegment state}) := by
  unfold finishStack
  simp [Std.Bits.Add_int, Std.Bits.From_Integer, Runtime.From_Integer,
    Std.Bits.Zero, Std.Bits.All_Ones, Runtime.zeroBits, Runtime.All_Ones,
    sliceInclusive, BitSlice.get, Runtime.assert, Set_Segment_Base,
    Segment_Descriptor.setBase.partial, Descriptor_High.setBase_High.partial,
    Segment_Descriptor.setLimit.partial, Segment_Descriptor.setA.partial,
    Segment_Descriptor.setR.partial, Segment_Descriptor.setConforming.partial,
    Segment_Descriptor.setCode.partial, Segment_Descriptor.setS.partial,
    Segment_Descriptor.setDPL.partial, Segment_Descriptor.setP.partial,
    Segment_Descriptor.setD.partial, Segment_Descriptor.setG.partial,
    InitializedBits.writeSlice, assignSlice,
    SS.setselector, SS.setdescriptor, SS.assign, SS.setdescriptor_valid, SS.setis_stack,
    SS.setis_code, SS.setis_64bit_mode_data_segment, run_bind, Fetch.run_get, Fetch.run_lift, run_modify, Fetch.except_pure,
    Fetch.except_bind_ok, Except.mapError]
  cases high : state.SS.descriptor_high
  simp only [syscallStackSegment, high]
  rfl

theorem codeSegment_run (state : X86.State σ) (next : Segment → SpecM Exception (X86.State σ)
  Unit) :
    (do
      let mut new_cs_selector : Segment_Selector := Runtime.sliceInclusive (← get).IA32_STAR 47 32
      new_cs_selector := Segment_Selector.setRPL new_cs_selector (0 : Bits 2)

      let mut new_cs : Segment ← Set_Segment_Base (← Std.Bits.Zero 64)
        ({ selector := new_cs_selector } : Segment)
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setLimit.partial
        new_cs.descriptor (← Std.Bits.All_Ones 20)) }

      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setA.partial new_cs.descriptor
        (1 : Runtime.Bit)) }
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setR.partial new_cs.descriptor
        (1 : Runtime.Bit)) }
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setConforming.partial
        new_cs.descriptor (0 : Runtime.Bit)) }
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setCode.partial
        new_cs.descriptor (1 : Runtime.Bit)) }

      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setS.partial new_cs.descriptor
        (1 : Runtime.Bit)) }
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setDPL.partial new_cs.descriptor
        (0 : Bits 2)) }
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setP.partial new_cs.descriptor
        (1 : Runtime.Bit)) }
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setL.partial new_cs.descriptor
        (1 : Runtime.Bit)) }
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setD.partial new_cs.descriptor
        (0 : Runtime.Bit)) }
      new_cs := { new_cs with descriptor := (← Segment_Descriptor.setG.partial new_cs.descriptor
        (1 : Runtime.Bit)) }

      new_cs := { new_cs with descriptor_valid := some true }
      new_cs := { new_cs with is_code := some true }
      new_cs := { new_cs with is_stack := some false }
      new_cs := { new_cs with is_64bit_mode_data_segment := some false }
      next new_cs :
      SpecM Exception (X86.State σ) Unit).run state = (next (syscallCodeSegment state)).run
        state := by
  simp [sliceInclusive, BitSlice.get, Runtime.assert,
    Std.Bits.Zero, Std.Bits.All_Ones, Runtime.zeroBits, Runtime.All_Ones, Set_Segment_Base,
    Segment_Descriptor.setBase.partial, Descriptor_High.setBase_High.partial,
    Segment_Descriptor.setLimit.partial, Segment_Descriptor.setA.partial,
    Segment_Descriptor.setR.partial, Segment_Descriptor.setConforming.partial,
    Segment_Descriptor.setCode.partial, Segment_Descriptor.setS.partial,
    Segment_Descriptor.setDPL.partial, Segment_Descriptor.setP.partial,
    Segment_Descriptor.setL.partial, Segment_Descriptor.setD.partial,
    Segment_Descriptor.setG.partial, InitializedBits.writeSlice, assignSlice,
    run_bind, Fetch.run_get, Fetch.run_lift, Except.mapError, Fetch.except_pure,
    Fetch.except_bind_ok]
  rfl

def finishEntry [Get_CPUID_Value.Binding σ] (segment : Segment) : SpecM Exception (X86.State σ)
  Unit := do
  if (← CET.Is_Shadow_Stack_Enabled (← get).CPL) then
    IA32_PL3_SSP.assign (← Set_Canonical_Wrt_Paging_Mode (← get).SSP)
  RCX_write (← get).Next_IP
  GPR.set 11 (← get).RFLAGS
  RFLAGS.assign ((← get).RFLAGS &&& ~~~(← get).IA32_FMASK ||| 2)
  Branch_Far segment (← get).IA32_LSTAR
  if (← CET.Is_Shadow_Stack_Enabled (← get).CPL) then
    SSP.assign (← Std.Bits.Zero 64)
  if (← Is_End_Branch_Enabled (← get).CPL) then
    IA32_S_CET.setTRACKER 1
    IA32_S_CET.setSUPPRESS 0
  finishStack

theorem syscall_operation [Get_CPUID_Value.Binding σ] [FRED.Event_Delivery.Binding σ]
    (state : X86.State σ) (cr0 : state.CR0 = 0x80050033) (cr4 : state.CR4 = 0x10620)
    (cpl : state.CPL = 3) (lma : state.IA32_EFER.LMA = 1)
    (canonical : (Is_Canonical_Wrt_Paging_Mode state.IA32_LSTAR 0 true).run state = (.ok true,
      state)) :
    Instructions.Operations.SYSCALL.run state = (.ok (), syscallResult state) := by
  have fred : (CR4.FRED : SpecM Exception (X86.State σ) Bit).run state = (.ok 0, state) := by
    simp [CR4.FRED, Fetch.run_get, Fetch.run_map, Except.map, BitSlice.get, cr4]
  let registers : X86.State σ := {state with
    GPR := Vector.set (Vector.set state.GPR 1 state.Next_IP (by omega)) 11 state.RFLAGS (by omega)
    RFLAGS := state.RFLAGS &&& ~~~state.IA32_FMASK ||| 2}
  let branched : X86.State σ := {registers with
    CS := syscallCodeSegment state, RIP := state.IA32_LSTAR, Branch_Taken := true, CPL := 0}
  have branch : (Branch_Far (syscallCodeSegment state) state.IA32_LSTAR).run registers = (.ok (),
    branched) :=
    branch_far registers (syscallCodeSegment state) state.IA32_LSTAR cr0 lma (selector_ring0 _)
  have shadowAfter : (CET.Is_Shadow_Stack_Enabled branched.CPL).run branched = (.ok false,
    branched) :=
    shadow_off branched (show (0 : Int) ≤ 0 by decide) (show (0 : Int) ≤ 3 by decide) cr4
  have endAfter : (Is_End_Branch_Enabled branched.CPL).run branched = (.ok false, branched) :=
    end_branch_off branched (show (0 : Int) ≤ 0 by decide) (show (0 : Int) ≤ 3 by decide) cr4
  unfold Instructions.Operations.SYSCALL
  simp only [← finishStack.eq_def]
  rw [run_bind, fred]
  simp only [show ((0 : Bit) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, Fetch.run_get]
  dsimp only
  rw [run_bind, canonical]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  erw [codeSegment_run state finishEntry]
  unfold finishEntry
  have shadow := shadow_off state (by omega) (by omega) cr4
  simp [run_bind, Fetch.run_get, shadow, run_modify, run_getThe,
    RCX_write, GPR.set, Runtime.Array.set, RFLAGS.assign]
  erw [branch]
  simp only [shadowAfter, endAfter, Bool.false_eq_true, ↓reduceIte, run_bind, Fetch.run_get]
  change finishStack.run branched = (.ok (), syscallResult state)
  rw [finishStack_run]
  rfl

theorem fred_off (state : X86.State σ) (cr4 : state.CR4 = 0x10620) :
    (CR4.FRED : SpecM Exception (X86.State σ) Bit).run state = (.ok 0, state) := by
  simp [CR4.FRED, Fetch.run_get, Fetch.run_map, Except.map, BitSlice.get, cr4]

theorem data_size64 (state : X86.State σ)
    (code : (Is_64Bit_Code_Segment state.CS).run state = (.ok true, state)) :
    Data_Size_Of_Current_Mode.run state = (.ok 64, state) := by
  unfold Data_Size_Of_Current_Mode
  simp only [run_bind, Fetch.run_get, code]
  rfl

theorem syscall_instruction [Get_CPUID_Value.Binding σ] [FRED.Event_Delivery.Binding σ]
    (state : X86.State σ) (ip : Bits 64) (context : Instruction_Context)
    (lock : context.lock_prefix_present = false)
    (dataSize : Data_Size_Of_Current_Mode.run state = (.ok 64, state))
    (mode : In_64Bit_Mode.run state = (.ok true, state))
    (cr4 : state.CR4 = 0x10620) (sce : state.IA32_EFER.SCE = 1)
    (operation : Instructions.Operations.SYSCALL.run {state with Next_IP := ip} =
      (.ok (), syscallResult {state with Next_IP := ip})) :
    (Instructions.SYSCALL ip context).run state = (.ok (), syscallResult {state with Next_IP := ip})
      := by
  have fred := fred_off state cr4
  simp [Instructions.SYSCALL, run_bind, dataSize, mode, lock, fred, Fetch.run_get, sce,
    HAnd.hAnd, AndOp.and, strictAnd, run_modify, operation]

def afterSyscall (s : KernelState) : KernelState :=
  finishStep (finishDecoded false
    (syscallResult { afterFetches (beforeFetch s) 3 with Next_IP := BitVec.add s.RIP 2#64 }))

theorem syscall_step (tsc : BitVec 64) (pageFaultPresent : Bool) (s : KernelState)
    (h : ReadyToStepAt tsc pageFaultPresent s) (hlstar : s.IA32_LSTAR = syscallEntry)
    (hsce : s.IA32_EFER.SCE = 1) (hcode : CodeAt s.external s.RIP [0x0F, 0x05])
    (hlow : s.RIP.toNat + 2 ≤ Memory.userLimit) :
    StepAt tsc pageFaultPresent s (afterSyscall s) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  have hready : ReadyToStep s := h
  have hbytes : BytesAt s s.RIP ([] ++ 0x0F :: 0x05 :: []) := CodeAt.bytesAt hcode
  have hlow' : s.RIP.toNat + ([] ++ 0x0F :: 0x05 :: [] : List UInt8).length ≤
      memoryLimit KernelData := hlow
  have hfae := fetchAndExecute_scan_legacy1 s hready [] 0x05 [] (by simp)
    ⟨by decide, by decide⟩ (by decide) hbytes hlow'
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP ([] ++ 0x0F :: 0x05 :: []) := hbytes
  have f3 : (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 1)) 8).run
      (afterFetches (beforeFetch s) 2) = (.ok 0x05, afterFetches (beforeFetch s) 3) :=
    X86Proofs.memFetch_run_of_bytesAt (beforeFetch s) 2 hready.fetchReady hc hlow' 1 (by simp)
      (by decide)
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 hready.cpu.cs hready.cpu.efer.lma
  have hfeatures : DecoderFeatures (afterFetches (beforeFetch s) 3) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hready.features
  let t3 := afterFetches (beforeFetch s) 3
  let ip : BitVec 64 := BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 1)) 1#64
  have hip : ip = BitVec.add s.RIP 2#64 := BitVec.add_assoc s.RIP _ _
  have hcanonical : (Is_Canonical_Wrt_Paging_Mode
      ({ t3 with Next_IP := ip } : KernelState).IA32_LSTAR 0 true).run { t3 with Next_IP := ip } =
      (.ok true, { t3 with Next_IP := ip }) := by
    have := isCanonicalWrtPagingMode_run_zero ({ t3 with Next_IP := ip } : KernelState)
      s.IA32_LSTAR (by change s.CR0.extractLsb' 31 1 = 1; rw [hready.model.cr0]; rfl)
      (by change s.CR4.extractLsb' 5 1 = 1; rw [hready.model.cr4]; rfl)
      (by change s.CR4.extractLsb' 12 1 = 0; rw [hready.model.cr4]; rfl) hready.model.lme
      (BaselineFetch.lam_false tsc _) (by rw [hlstar]; rfl) true
    exact this
  have hinstr := syscall_instruction t3 ip (scanContext s.DS (PrefixSegments.ofState s) []) rfl
    (data_size64 t3 (hready.cpu.cs.is64Bit t3 hready.cpu.efer.lma)) (hmode 3) hready.model.cr4
    hsce (syscall_operation { t3 with Next_IP := ip } hready.model.cr0 hready.model.cr4
      hready.model.cpl hready.cpu.efer.lma hcanonical)
  have hdecode : (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 1))
      (scanContext s.DS (PrefixSegments.ofState s) [])).run (afterFetches (beforeFetch s) 2) =
      some (.ok (), syscallResult { t3 with Next_IP := ip }) := by
    rw [decodeLegacy1_run_of_opcode05 _ _ _ _ rfl (hmode 3) f3,
      decodeLegacy1Opcode05_run_of_syscall _ _ _ (hmode 3) hfeatures, hinstr]
  have hrun := completeDecoded_run_ok false _ hdecode
  unfold afterSyscall
  rw [← hip]
  exact step_of_fetchAndExecute_branch s _ hready.readyToStepCore (hfae.trans hrun) rfl

def pending (s : KernelState) (t : Tid) (task : Task) (bits : List Bool) : KernelState :=
  { afterSyscall (attemptState s bits) with
    external := s.external.setTask t
      { task with phase := .syscall ⟨ThreadContext.capture (afterSyscall (attemptState s bits))⟩ } }

theorem afterSyscall_gpr (s : KernelState) :
    (afterSyscall s).GPR = Vector.set (Vector.set s.GPR 1 (BitVec.add s.RIP 2#64) (by omega)) 11
      s.RFLAGS (by omega) :=
  rfl

theorem afterSyscall_rax (s : KernelState) :
    (ThreadContext.capture (afterSyscall s)).get .rax = (ThreadContext.capture s).get .rax := by
  change (afterSyscall s).GPR[_] = s.GPR[_]
  rw [afterSyscall_gpr, Vector.getElem_set_ne _ _ (by decide),
    Vector.getElem_set_ne _ _ (by decide)]

@[simp] theorem afterSyscall_external (s : KernelState) : (afterSyscall s).external = s.external :=
  rfl

theorem engineStep_syscall (s : KernelState) (t : Tid) (task : Task) (inputs : StepInputs)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (huser : task.phase = .user) (hspace : (s.external.space? task.space).isSome = true)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s) (hlstar : s.IA32_LSTAR = syscallEntry)
    (hsce : s.IA32_EFER.SCE = 1) (hcode : CodeAt s.external s.RIP [0x0F, 0x05])
    (hlow : s.RIP.toNat + 2 ≤ Memory.userLimit) :
    Engine.step Machine.Profile.platform s (.run inputs) = .next (pending s t task inputs.bits) [] := by
  obtain ⟨ref, href, hreftask⟩ := userExecution?_of hcurrent htask huser hspace
  have hcpl : s.CPL = 3 :=
    letI : Bindings := Profile.bindings inputs.tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel inputs.tsc inputs.pageFaultPresent
    (ReadyToStep.model (s := s) h).cpl
  have hstep := syscall_step inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
    (ReadyToStepAt.attemptState h inputs.bits) hlstar hsce hcode hlow
  have hrefusal := refusal_of_codeAt s [0x0F, 0x05] (by decide) hcode hlow
  have hdebug : debugPending (afterSyscall (attemptState s inputs.bits)) = false := by
    letI : Bindings := Profile.bindings inputs.tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel inputs.tsc inputs.pageFaultPresent
    have hready : ReadyToStep s := h
    have hsame : debugPending (afterSyscall (attemptState s inputs.bits)) = debugPending s := rfl
    rw [hsame]
    simp only [debugPending, hready.ready.singleStep, hready.ready.breakpoint,
      hready.ready.busLock, hready.ready.taskSwitch, Bool.or_self]
  have hclassify : Attempt.classify t (afterSyscall (attemptState s inputs.bits)) =
      .syscall (afterSyscall (attemptState s inputs.bits)) := by
    have hcpl0 : (afterSyscall (attemptState s inputs.bits)).CPL = 0 := rfl
    have hrip : (afterSyscall (attemptState s inputs.bits)).RIP = syscallEntry :=
      (rfl : (afterSyscall (attemptState s inputs.bits)).RIP = s.IA32_LSTAR).trans hlstar
    simp [Attempt.classify, hcurrent, htask, huser, hcpl0, hrip, hdebug]
  simp only [Engine.step, hcurrent, href]
  unfold Attempt.run
  simp only [hcpl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold Attempt.runRestarting
  simp only [hrefusal]
  erw [hstep]
  simp only [hclassify]
  have hafter : (afterSyscall (attemptState s inputs.bits)).external.userExecution? t =
      some ref := href
  erw [hafter]
  unfold Engine.enterSyscall
  subst hreftask
  rfl

def entryOf (s : KernelState) : SyscallEntry :=
  ⟨ThreadContext.capture (afterSyscall s)⟩

theorem entryOf_returnPoint (s : KernelState) :
    (entryOf s).returnPoint = ⟨BitVec.add s.RIP 2#64, s.RFLAGS⟩ := by
  change (⟨(afterSyscall s).GPR[1], (afterSyscall s).GPR[11]⟩ : SyscallReturnPoint) = _
  rw [afterSyscall_gpr, Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_self,
    Vector.getElem_set_self]

theorem rf_clear (x : BitVec 64) :
    X86.RFLAGS_Type.RF (BitVec.and x (~~~(0x10000 : BitVec 64))) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl : i = 0 := by omega
  simp [X86.RFLAGS_Type.RF]

theorem tf_and_not_rf (x : BitVec 64) :
    X86.RFLAGS_Type.TF (BitVec.and x (~~~(0x10000 : BitVec 64))) = X86.RFLAGS_Type.TF x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl : i = 0 := by omega
  simp [X86.RFLAGS_Type.TF]

theorem ac_and_not_rf (x : BitVec 64) :
    X86.RFLAGS_Type.AC (BitVec.and x (~~~(0x10000 : BitVec 64))) = X86.RFLAGS_Type.AC x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl : i = 0 := by omega
  simp [X86.RFLAGS_Type.AC]

end Syscall

namespace ArchPrctl

open scoped X86.Runtime.Syntax
open LinuxUser.Syscalls

theorem toNat_setSlice_of_lt {n : Nat} (x : BitVec n) (lo w : Nat) (v : BitVec w) (hw : w ≠ 0)
    (hx : x.toNat < 2 ^ lo) (hn : lo + w ≤ n) :
    (setSlice x lo w v).toNat = x.toNat + v.toNat * 2 ^ lo := by
  have hv := v.isLt
  have hlow : 2 ^ lo ≤ 2 ^ (lo + w) := Nat.pow_le_pow_right (by decide) (by omega)
  have hhigh : x.toNat >>> (lo + w) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
  have hsum : v.toNat * 2 ^ lo + x.toNat < 2 ^ n := by
    have h2 : 2 ^ w * 2 ^ lo = 2 ^ (lo + w) := by rw [← Nat.pow_add, Nat.add_comm]
    have h3 : 2 ^ (lo + w) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    have h4 : (v.toNat + 1) * 2 ^ lo ≤ 2 ^ (lo + w) := by
      rw [← h2]; exact Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, Nat.one_mul] at h4
    omega
  rw [toNat_setSlice x lo w v hw, hhigh, Nat.zero_shiftLeft, Nat.zero_or, Nat.mod_eq_of_lt hx,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsum]
  omega

theorem setBase_null (b : BitVec 64) :
    setSlice (setSlice (setSlice 0#64 16 16 (b.extractLsb' 0 16)) 32 8
      (b.extractLsb' 16 8)) 56 8 (b.extractLsb' 24 8) =
      BitVec.ofNat 64 (b.toNat % 2^16 * 2^16 + b.toNat / 2^16 % 2^8 * 2^32 +
        b.toNat / 2^24 % 2^8 * 2^56) := by
  have h1 := (b.extractLsb' 0 16).isLt
  have h2 := (b.extractLsb' 16 8).isLt
  have hb := b.isLt
  apply BitVec.eq_of_toNat_eq
  have e1 : (setSlice 0#64 16 16 (b.extractLsb' 0 16)).toNat =
      (b.extractLsb' 0 16).toNat * 2 ^ 16 :=
    (toNat_setSlice_of_lt _ _ _ _ (by decide) (by simp) (by decide)).trans (by simp)
  have e2 : (setSlice (setSlice 0#64 16 16 (b.extractLsb' 0 16)) 32 8
      (b.extractLsb' 16 8)).toNat =
      (b.extractLsb' 0 16).toNat * 2 ^ 16 + (b.extractLsb' 16 8).toNat * 2 ^ 32 := by
    rw [toNat_setSlice_of_lt _ _ _ _ (by decide) (by rw [e1]; omega) (by decide), e1]
  rw [toNat_setSlice_of_lt _ _ _ _ (by decide) (by rw [e2]; omega) (by decide), e2,
    BitVec.toNat_ofNat]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem setBaseHigh_null (b : BitVec 64) :
    setSlice 0#64 0 32 (b.extractLsb' 32 32) = BitVec.ofNat 64 (b.toNat / 2^32) := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  rw [toNat_setSlice_of_lt _ _ _ _ (by decide) (by simp) (by decide)]
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.zero_mod]
  omega

def loadedNullWithBase (segment : Segment) (base : BitVec 64) : Segment :=
  { nullSegmentWithBase base with
    is_stack := segment.is_stack
    is_code := segment.is_code
    is_64bit_mode_data_segment := segment.is_64bit_mode_data_segment }

theorem loadNullWithBase_eq (segment : Segment) (base : BitVec 64) :
    Syscalls.ArchPrctl.loadNullWithBase segment base = .ok (loadedNullWithBase segment base) := by
  have hbind : ∀ (a : Segment) (f : Segment → Except (Error Empty) Segment),
      ((Except.ok a : Except (Error Empty) Segment) >>= f) = f a := fun _ _ => rfl
  have hpure : ∀ a : Segment, (pure a : Except (Error Empty) Segment) = .ok a := fun _ => rfl
  simp [Syscalls.ArchPrctl.loadNullWithBase, nullSegment_eq, nullSegmentOf, hbind, Set_Segment_Base,
    Segment_Descriptor.setBase.partial, Descriptor_High.setBase_High.partial, x86_runtime,
    ofValue_eq_mk, hpure, setBase_null, setBaseHigh_null]
  rfl

theorem isSystemSegment_loadedNullWithBase (segment : Segment) (base : BitVec 64) :
    Is_System_Segment (loadedNullWithBase segment base) = .ok false := by
  have hread : ∀ v : Bool, (readInitialized (some v) : Except (Error Empty) Bool) = pure v :=
    fun _ => rfl
  have hand : ∀ b : Bool, (b &&& false) = false := by decide
  simp [Is_System_Segment, loadedNullWithBase, nullSegmentWithBase, Segment_Descriptor.S.partial,
    x86_runtime,
    hread, hand]
  rfl

theorem getSegmentBase_loadedNullWithBase (segment : Segment) (base : BitVec 64) :
    Get_Segment_Base (loadedNullWithBase segment base) = .ok base :=
  getSegmentBase_nullSegmentWithBase base

end ArchPrctl

end LinuxUserProofs
