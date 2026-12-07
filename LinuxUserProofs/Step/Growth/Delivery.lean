import LinuxUserProofs.Step.Growth.Restart
import LinuxUserProofs.Instructions.Hlt
import X86Proofs.Step.Exception

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform LinuxUserProofs.SpecMRun

variable {σ : Type}

def pageFaultTrap (s : KernelState) (errorCode : Bits 32) : Trap :=
  { vector := 14, errorCode := some (errorCode.setWidth 64), cr2 := s.CR2 }

theorem deliver_pf (state : KernelState) (tid : Tid) (task : Task) (errorCode : Bits 32)
    (cpl3 : state.CPL = 3) (current : state.external.current = some tid)
    (found : state.external.task? tid = some task) (phase : task.phase = .user)
    (mode : Current_Mode.run state = (.ok .IA32e_Mode, state)) :
    (Machine.Platform.deliver .Hardware_Exception PF_Exception errorCode state.RIP).run state =
      (.ok (),
        { state with
          RFLAGS := state.RFLAGS ||| 65536
          Branch_Taken := true
          external :=
            state.external.setTask tid
              { task with phase := .trapped (pageFaultTrap state errorCode) } }) :=
  by
  have flags :
      (Flags_To_Save_On_Exception .Hardware_Exception PF_Exception).run state =
        (.ok (state.RFLAGS ||| 65536), state) := by
    rfl
  have code :
      (Should_Push_Error_Code .Hardware_Exception PF_Exception).run state = (.ok true, state) :=
    shouldPushErrorCode_run_hardware state PF_Exception rfl mode
  exact TrapDelivery.hardware state tid task PF_Exception errorCode _ true rfl cpl3 current found phase flags code

theorem handle_pf [Get_CPUID_Value.Binding σ] [Handle_Vectored_Event.Semantics σ]
    (fault delivered : X86.State σ) (address : Bits 64) (errorCode : Bits 32)
    (concurrent : fault.Concurrent_Exception.valid = false)
    (lam : CPUID_LAM.run fault = (.ok false, fault))
    (mode : In64BitMode fault)
    (deliver : (Handle_Vectored_Event.interpreted .Hardware_Exception PF_Exception errorCode
      fault.RIP).run { fault with CR2 := address } = (.ok (), delivered)) :
    (Handle_Exception PF_Exception address errorCode).run fault =
      some (.ok (), { delivered with
        Concurrent_Exception := { delivered.Concurrent_Exception with valid := false } }) :=
  handleException_run_pf fault delivered address errorCode concurrent lam mode deliver

def deliveredPageFault (s : KernelState) (tid : Tid) (task : Task)
    (address : Bits 64) (errorCode : Bits 32) : KernelState :=
  { s with
    CR2 := address
    RFLAGS := s.RFLAGS ||| 65536
    Branch_Taken := true
    external := s.external.setTask tid
      { task with phase := .trapped (pageFaultTrap { s with CR2 := address } errorCode) }
    Concurrent_Exception := { s.Concurrent_Exception with valid := false } }

def afterPageFault (s : KernelState) (tid : Tid) (task : Task)
    (address : Bits 64) (errorCode : Bits 32) : KernelState :=
  finishFault (deliveredPageFault s tid task address errorCode)

section PageFault

variable (tsc : BitVec 64) (s : KernelState) (tid : Tid) (task : Task)
    (address : Bits 64) (errorCode : Bits 32)

theorem handle_pf_linuxUser (h : ReadyToStepCore s)
    (concurrent : s.Concurrent_Exception.valid = false) (cr0 : s.CR0 = 0x80050033)
    (cpl : s.CPL = 3) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .user) :
    letI : Bindings := Profile.bindings tsc
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    (Handle_Exception PF_Exception address errorCode).run s =
      some (.ok (), deliveredPageFault s tid task address errorCode) := by
  letI : Bindings := Profile.bindings tsc
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  have hd := deliver_pf { s with CR2 := address } tid task errorCode cpl current found phase
    (Syscall.current_mode { s with CR2 := address } cr0 h.lma)
  exact handle_pf s _ address errorCode concurrent (BaselineFetch.lam_false tsc s)
    (in64BitMode_of_flatCode64 h.cs h.lma) hd

end PageFault

theorem clearRF_or_resumeFlag (r : BitVec 64) :
    Runtime.setSlice (r ||| 65536) 16 1 0 = Runtime.setSlice r 16 1 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_setSlice _ _ _ _ _ hi, getLsbD_setSlice _ _ _ _ _ hi]
  split
  · rfl
  · rename_i hout
    have hne : i ≠ 16 := by omega
    change (r ||| BitVec.twoPow 64 16).getLsbD i = r.getLsbD i
    simp [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, Ne.symm hne]

theorem readyToStepCore_clearRF {s : X86.State σ} (h : ReadyToStepCore s) :
    ReadyToStepCore (clearRF s) := by
  refine ⟨h.cs, h.lma, h.cr4, h.debug, h.aet, h.event, h.active, h.sti,
    h.movss, h.singleStep, h.taskSwitch, h.breakpoint, h.busLock, ?_, clearRF_rf s⟩
  refine ⟨?_⟩
  change (clearRF s).RFLAGS.extractLsb' 8 1 = 0
  rw [clearRF_tf s]
  exact h.tf.tf

theorem afterPageFault_ready (s : KernelState) (tid : Tid) (task : Task)
    (address : Bits 64) (errorCode : Bits 32) (h : ReadyToStepCore (clearRF s)) :
    ReadyToStepCore (clearRF (afterPageFault s tid task address errorCode)) := by
  have flags : (clearRF (afterPageFault s tid task address errorCode)).RFLAGS =
      (clearRF s).RFLAGS := clearRF_or_resumeFlag s.RFLAGS
  exact ⟨h.cs, h.lma, h.cr4, h.debug, h.aet, h.event, h.active, h.sti,
    rfl, h.singleStep, h.taskSwitch, h.breakpoint, h.busLock,
    flags.symm ▸ h.tf, flags.symm ▸ h.rf⟩

theorem readyToStepCore_external {s : KernelState} (h : ReadyToStepCore s) (k : KernelData) :
    ReadyToStepCore { s with external := k } :=
  ⟨h.cs, h.lma, h.cr4, h.debug, h.aet, h.event, h.active, h.sti, h.movss,
    h.singleStep, h.taskSwitch, h.breakpoint, h.busLock, h.tf, h.rf⟩

theorem afterPageFault_registers (s : KernelState) (tid : Tid) (task : Task)
    (address : Bits 64) (errorCode : Bits 32) :
    (afterPageFault s tid task address errorCode).GPR = s.GPR ∧
    (afterPageFault s tid task address errorCode).RIP = s.RIP ∧
    (afterPageFault s tid task address errorCode).CR2 = address ∧
    (afterPageFault s tid task address errorCode).external.backing = s.external.backing :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem afterPageFault_classify (s : KernelState) (tid : Tid) (task : Task)
    (address : Bits 64) (errorCode : Bits 32) (current : s.external.current = some tid) :
    Attempt.classify tid (afterPageFault s tid task address errorCode) =
      .trap (pageFaultTrap { s with CR2 := address } errorCode)
        (afterPageFault s tid task address errorCode) := by
  have hc : (afterPageFault s tid task address errorCode).external.current = some tid := current
  have ht : (afterPageFault s tid task address errorCode).external.task? tid =
      some { task with phase := .trapped (pageFaultTrap { s with CR2 := address } errorCode) } := by
    change (s.external.setTask tid _).task? tid = _
    simp only [task?_setTask, ↓reduceIte]
  simp [Attempt.classify, hc, ht]

end LinuxUserProofs
