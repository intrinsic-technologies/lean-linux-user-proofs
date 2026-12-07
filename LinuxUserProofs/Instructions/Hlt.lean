import X86.Instructions.HLT
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.PrefixScan
import X86Proofs.Step.Wrapper
import X86Proofs.Step.Exception
import LinuxUserProofs.Step.Engine
import LinuxUserProofs.Step.Tasks
import LinuxUserProofs.Platform.TrapDelivery
import LinuxUserProofs.Instructions.Syscall
import X86Proofs.Step.Decode.Legacy0OpcodeF4

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform LinuxUserProofs.SpecMRun

namespace Hlt

variable {σ : Type}

def gpInfo : Exception_Info := { vector := GP_Exception, linear_address := 0, error_code := 0 }

theorem hlt_fault [VM_Exit.Binding σ] [VM_Exec_Controls1.Binding σ] (state : X86.State σ)
    (ip : Bits 64) (context : Instruction_Context) (noLock : context.lock_prefix_present = false)
    (noVmx : state.VMX_Operation_Mode = .Outside_VMX_Operation) (cpl3 : state.CPL = 3) :
    (Instructions.HLT ip context).run state =
      (.error (.raised (↑gpInfo : Exception)), state) := by
  unfold Instructions.HLT
  simp only [run_bind, Fetch.run_get, noLock, noVmx, cpl3, Bool.false_eq_true, ite_false,
    show (VMX_Operation_Type.Outside_VMX_Operation == .VMX_Non_Root) = false from rfl,
    show ((3 : Int) != 0) = true from rfl, ite_true]
  rfl

theorem handle_gp [Get_CPUID_Value.Binding σ] [Handle_Vectored_Event.Semantics σ]
    (fault delivered : X86.State σ) (errorCode : Bits 32)
    (concurrent : fault.Concurrent_Exception.valid = false)
    (deliver : (Handle_Vectored_Event.interpreted .Hardware_Exception GP_Exception errorCode
      fault.RIP).run fault = (.ok (), delivered)) :
    (Handle_Exception GP_Exception 0 errorCode).run fault =
      some (.ok (), { delivered with
        Concurrent_Exception := { delivered.Concurrent_Exception with valid := false } }) :=
  handleException_run_hardware fault delivered GP_Exception 0 errorCode rfl rfl rfl rfl concurrent
    deliver

def gpTrap (state : KernelState) (errorCode : Bits 32) : Trap :=
  { vector := 13, errorCode := some (errorCode.setWidth 64)
    cr2 := (state.external.currentTask?.map (·.signalFault.cr2)).getD 0 }

theorem deliver_gp (state : KernelState) (tid : Tid) (task : Task) (errorCode : Bits 32)
    (cpl3 : state.CPL = 3) (current : state.external.current = some tid)
    (found : state.external.task? tid = some task) (phase : task.phase = .user)
    (mode : Current_Mode.run state = (.ok .IA32e_Mode, state)) :
    (Machine.Platform.deliver .Hardware_Exception GP_Exception errorCode state.RIP).run state =
      (.ok (),
        { state with
          RFLAGS := state.RFLAGS ||| 65536
          Branch_Taken := true
          external :=
            state.external.setTask tid
              { task with phase := .trapped (gpTrap state errorCode) } }) :=
  by
  have flags :
      (Flags_To_Save_On_Exception .Hardware_Exception GP_Exception).run state =
        (.ok (state.RFLAGS ||| 65536), state) := by
    rfl
  have code :
      (Should_Push_Error_Code .Hardware_Exception GP_Exception).run state = (.ok true, state) :=
    shouldPushErrorCode_run_hardware state GP_Exception rfl mode
  have address : gpTrap state errorCode = TrapDelivery.record state task GP_Exception errorCode true := by
    simp only [gpTrap, KernelData.currentTask?, current, Option.bind_some, found, Option.map_some, Option.getD_some]
    rfl
  rw [address]
  exact TrapDelivery.hardware state tid task GP_Exception errorCode _ true rfl cpl3 current found phase flags code

def afterHlt (s : KernelState) (tid : Tid) (task : Task) : KernelState :=
  let t := afterFetches (beforeFetch s) 2
  finishFault
    { t with
      RFLAGS := t.RFLAGS ||| 65536
      Branch_Taken := true
      external := t.external.setTask tid { task with phase := .trapped (gpTrap t 0) }
      Concurrent_Exception := { t.Concurrent_Exception with valid := false } }

theorem hlt_step (tsc : BitVec 64) (pageFaultPresent : Bool) (s : KernelState) (tid : Tid)
    (task : Task) (h : ReadyToStepAt tsc pageFaultPresent s)
    (hcurrent : s.external.current = some tid)
    (htask : s.external.task? tid = some task) (huser : task.phase = .user)
    (hcode : CodeAt s.external s.RIP [0xF4]) (hlow : s.RIP.toNat + 1 ≤ Memory.userLimit) :
    StepAt tsc pageFaultPresent s (afterHlt s tid task) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  have hready : ReadyToStep s := h
  have hbytes : BytesAt s s.RIP ([] ++ 0xF4 :: []) := CodeAt.bytesAt hcode
  have hlow' : s.RIP.toNat + ([] ++ 0xF4 :: [] : List UInt8).length ≤ memoryLimit KernelData :=
    hlow
  have hfae := fetchAndExecute_scan_legacy0 s hready [] 0xF4 [] (by simp)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by decide) hbytes hlow'
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP ([] ++ 0xF4 :: []) := hbytes
  have f2 : (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 0)) 8).run
      (afterFetches (beforeFetch s) 1) = (.ok 0xF4, afterFetches (beforeFetch s) 2) :=
    X86Proofs.memFetch_run_of_bytesAt (beforeFetch s) 1 hready.fetchReady hc hlow' 0 (by simp)
      (by decide)
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 hready.cpu.cs hready.cpu.efer.lma
  have hfeatures : DecoderFeatures (afterFetches (beforeFetch s) 2) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hready.features
  let t := afterFetches (beforeFetch s) 2
  have hvmx : t.VMX_Operation_Mode = .Outside_VMX_Operation := by
    have hsupported := hready.model.supported
    simp only [Platform.supported, Bool.and_eq_true, beq_iff_eq] at hsupported
    exact hsupported.1.2
  have hdecode : (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 0))
      (scanContext s.DS (PrefixSegments.ofState s) [])).run (afterFetches (beforeFetch s) 1) =
      some (.error (.raised (.Exception_Info gpInfo)), t) := by
    rw [decodeLegacy0_run_of_opcodeF4 _ _ _ _ rfl f2 (hmode 2),
      decodeLegacy0OpcodeF4_run_of_hlt _ _ _ (hmode 2) hfeatures,
      hlt_fault t _ _ rfl hvmx hready.model.cpl]
  have hfetch := hfae.trans (completeDecoded_run_error _ _ hdecode)
  have hdeliver :
      (Handle_Vectored_Event.interpreted .Hardware_Exception GP_Exception 0 t.RIP).run t =
      (.ok (), { t with
        RFLAGS := t.RFLAGS ||| 65536
        Branch_Taken := true
        external := t.external.setTask tid { task with phase := .trapped (gpTrap t 0) } }) :=
    deliver_gp t tid task 0 hready.model.cpl hcurrent htask huser
      (Syscall.current_mode t hready.model.cr0 hready.cpu.efer.lma)
  have hhandle := handle_gp t _ 0 rfl hdeliver
  exact step_of_fetchAndExecute_fault s t _ hready.readyToStepCore gpInfo hfetch hhandle

theorem engineStep_hlt (s : KernelState) (t : Tid) (task : Task) (inputs : StepInputs)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (huser : task.phase = .user) (hspace : (s.external.space? task.space).isSome = true)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    (hcode : CodeAt s.external s.RIP [0xF4])
    (hlow : s.RIP.toNat + 1 ≤ Memory.userLimit) {proc : Process}
    (hproc : s.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none) :
    let after := afterHlt (attemptState s inputs.bits) t task
    Engine.step Machine.Profile.platform s (.run inputs) =
      match Syscalls.runOutcome (after.external.clearUnkillable task.process) []
          (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
      | .ok result => .next { after with external := result.kernel } (.trap t (gpTrap s 0) :: result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop := by
  dsimp only
  obtain ⟨ref, href, -⟩ := userExecution?_of hcurrent htask huser hspace
  have hcpl : s.CPL = 3 :=
    letI : Bindings := Profile.bindings inputs.tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel inputs.tsc inputs.pageFaultPresent
    (ReadyToStep.model (s := s) h).cpl
  have hstep := hlt_step inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits) t task
    (ReadyToStepAt.attemptState h inputs.bits) hcurrent htask huser hcode hlow
  have hrefusal := refusal_of_codeAt s [0xF4] (by decide) hcode hlow
  have htrapped : (afterHlt (attemptState s inputs.bits) t task).external.task? t =
      some { task with phase := .trapped (gpTrap s 0) } := by
    change (s.external.setTask t { task with phase := .trapped (gpTrap s 0) }).task? t = _
    rw [task?_setTask]
    simp
  have hcur : (afterHlt (attemptState s inputs.bits) t task).external.current = some t := hcurrent
  have hclassify : Attempt.classify t (afterHlt (attemptState s inputs.bits) t task) =
      .trap (gpTrap s 0) (afterHlt (attemptState s inputs.bits) t task) := by
    simp [Attempt.classify, hcur, htrapped]
  have hrepair : Attempt.repairWrite? (afterHlt (attemptState s inputs.bits) t task).external t
      (gpTrap s 0) = none := rfl
  have hgrow : Attempt.growStack? (afterHlt (attemptState s inputs.bits) t task).external t
      (gpTrap s 0) (inputs.failingStackGrowth == some 0) = none := by
    simp [Attempt.growStack?, Trap.is, gpTrap, PF_Exception, guard, failure]
  obtain ⟨caller, hcaller, hcallertask⟩ := taskAt?_of_task? htrapped
  have hprocess : (afterHlt (attemptState s inputs.bits) t task).external.process?
      caller.task.process = some proc := by
    rw [hcallertask]
    exact hproc
  have hhandler : Engine.forcedHandler proc caller.task Signal.SIGSEGV = none := by
    rw [hcallertask]
    exact hfatal
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, href]
  unfold Attempt.run
  simp only [hcpl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold Attempt.runRestarting
  simp only [hrefusal]
  erw [hstep]
  simp only [hclassify, hrepair, hgrow]
  erw [hcaller]
  unfold Engine.trapped
  simp only [Id.run, hprocess]
  have hgap : Signal.pastEndGap (afterHlt (attemptState s inputs.bits) t task).external caller.task
      (gpTrap s 0) = false := by
    simp [Signal.pastEndGap, Signal.pastEndFault, Trap.is, gpTrap, PF_Exception]
  have hpast : Signal.pastEndFault (afterHlt (attemptState s inputs.bits) t task).external
      caller.task (gpTrap s 0) = false := by
    simp [Signal.pastEndFault, Trap.is, gpTrap, PF_Exception]
  have hsignal : Signal.trapSignal (gpTrap s 0) (afterHlt (attemptState s inputs.bits) t task) =
      some Signal.SIGSEGV := by
    rfl
  simp only [hgap, hpast, hsignal, hhandler, Bool.false_eq_true, ↓reduceIte]
  rw [hcallertask]
  rfl

end Hlt

end LinuxUserProofs
