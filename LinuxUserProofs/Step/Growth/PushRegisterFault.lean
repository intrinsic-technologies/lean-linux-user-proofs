import LinuxUserProofs.Step.Growth.Retry
import X86Proofs.Instructions.Push.Step

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUserProofs.Platform

set_option backward.isDefEq.lazyWhnfCore false

theorem push_r64_unmapped (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (op : UInt8) (space : AddressSpace)
    (hop : PushOpcode op) (h : ReadyToStepAt tsc pf s)
    (hcurrent : s.external.current = some tid)
    (htask : s.external.task? tid = some task) (huser : task.phase = .user)
    (hcode : CodeAt s.external s.RIP [op])
    (hlow : s.RIP.toNat + 1 ≤ Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (pushAddr s).toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space)
    (hunmapped : space.mappingAt? (pushAddr s).toNat = none) :
    StepAt tsc pf s (afterPageFault (pushFaultState s 1) tid task (pushAddr s) 6) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hr : ReadyToStep s := h
  let t := afterFetches (beforeFetch s) 2
  let next := withNextIP t (BitVec.add s.RIP 1#64)
  have hm : In64BitMode t := in64BitMode_of_flatCode64 hr.cpu.cs hr.cpu.efer.lma
  have pushed (value : BitVec 64) := push_operation_fault next value _ _
    (pushStack_unmapped tsc pf next (DataModel.dataReady_of_fixedPart (hr.dataReadyAt 2) rfl rfl)
      (stackPtr s) value space hbound hpage hspace hunmapped)
  have hd := decodeLegacy0_run_of_push s hr op hop (CodeAt.bytesAt hcode) hlow
  rw [push_r_form_fault t _ (legacyContext s.DS) op.toBitVec rfl rfl rfl hm _ _ (pushed _)] at hd
  have hf := fetchAndExecute_scan_legacy0 s hr [] op [] (by simp)
    hop.legacyOpcode (by decide) (CodeAt.bytesAt hcode) hlow
  rw [show BitVec.add s.RIP (BitVec.ofNat 64 ([] : List UInt8).length) = s.RIP
    from BitVec.add_zero _, scanContext_nil] at hf
  have hc := hr.readyToStepCore
  have ready : ReadyToStepCore (pushFaultState s 1) :=
    ⟨hc.cs, hc.lma, hc.cr4, hc.debug, hc.aet, hc.event, hc.active, hc.sti, hc.movss,
      hc.singleStep, hc.taskSwitch, hc.breakpoint, hc.busLock, hc.tf, hc.rf⟩
  apply step_of_fetchAndExecute_fault s (pushFaultState s 1) _ hc (writePageFault (pushAddr s))
  · exact hf.trans (completeDecoded_run_error _ _ hd)
  · exact handle_pf_linuxUser tsc (pushFaultState s 1) tid task _ 6 ready rfl hr.model.cr0
      hr.model.cpl hcurrent htask huser

theorem push_r64_rex_unmapped (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (rex op : UInt8) (space : AddressSpace)
    (hrex : RexPrefix rex.toBitVec) (hop : PushOpcode op) (h : ReadyToStepAt tsc pf s)
    (hcurrent : s.external.current = some tid)
    (htask : s.external.task? tid = some task) (huser : task.phase = .user)
    (hcode : CodeAt s.external s.RIP [rex, op])
    (hlow : s.RIP.toNat + 2 ≤ Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (pushAddr s).toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space)
    (hunmapped : space.mappingAt? (pushAddr s).toNat = none) :
    StepAt tsc pf s (afterPageFault (pushFaultState s 2) tid task (pushAddr s) 6) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hr : ReadyToStep s := h
  let t := afterFetches (beforeFetch s) 3
  let next := withNextIP t (BitVec.add s.RIP 2#64)
  have hm : In64BitMode t := in64BitMode_of_flatCode64 hr.cpu.cs hr.cpu.efer.lma
  have pushed (value : BitVec 64) := push_operation_fault next value _ _
    (pushStack_unmapped tsc pf next (DataModel.dataReady_of_fixedPart (hr.dataReadyAt 3) rfl rfl)
      (stackPtr s) value space hbound hpage hspace hunmapped)
  have hd := decodeLegacy0_run_of_rex_push s hr rex op hop (CodeAt.bytesAt hcode) hlow
  rw [push_r_form_fault t _ (rexContext s.DS rex.toBitVec) op.toBitVec rfl rfl rfl hm _ _
    (pushed _)] at hd
  have hf := fetchAndExecute_scan_legacy0 s hr [rex] op []
    (by simpa only [List.mem_singleton, forall_eq] using hrex.scanPrefix)
    hop.legacyOpcode (by change 1 < 15; decide) (CodeAt.bytesAt hcode) hlow
  rw [scanContext_rex _ _ hrex] at hf
  have hc := hr.readyToStepCore
  have ready : ReadyToStepCore (pushFaultState s 2) :=
    ⟨hc.cs, hc.lma, hc.cr4, hc.debug, hc.aet, hc.event, hc.active, hc.sti, hc.movss,
      hc.singleStep, hc.taskSwitch, hc.breakpoint, hc.busLock, hc.tf, hc.rf⟩
  apply step_of_fetchAndExecute_fault s (pushFaultState s 2) _ hc (writePageFault (pushAddr s))
  · exact hf.trans (completeDecoded_run_error _ _ hd)
  · exact handle_pf_linuxUser tsc (pushFaultState s 2) tid task _ 6 ready rfl hr.model.cr0
      hr.model.cpl hcurrent htask huser

theorem push_r64_retry_step (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool) (op : UInt8)
    (hop : PushOpcode op) (h : ReadyToStepAt tsc pf s)
    (hcode : CodeAt kernel s.RIP [op])
    (hlow : s.RIP.toNat + 1 ≤ Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hwrite : Accessible .Memory_Write kernel (pushAddr s) 8) :
    StepAt tsc pf (accessRetryState s 1 (pushAddr s) tid task kernel bits)
      (afterStep (clearRF (accessRetryState s 1 (pushAddr s) tid task kernel bits)) 1 fun t =>
        pushState { t with Next_IP := BitVec.add s.RIP 1#64 }
          ((Operand.reg (gprNumber 0 0 (opcodeReg op)) : Operand 64).read s)) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hr : ReadyToStep (clearRF (accessRetryState s 1 (pushAddr s) tid task kernel bits)) :=
    accessRetryState_ready tsc pf s 1 (pushAddr s) tid task kernel bits h
  change X86.Machine.step _ _ _ = _
  rw [step_clearRF _ hr.readyToStepCore]
  exact push_r64_step _ hr op hop (CodeAt.bytesAt hcode) hlow ⟨hbound, hwrite, trivial⟩

theorem push_r64_rex_retry_step (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool) (rex op : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hop : PushOpcode op) (h : ReadyToStepAt tsc pf s)
    (hcode : CodeAt kernel s.RIP [rex, op])
    (hlow : s.RIP.toNat + 2 ≤ Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hwrite : Accessible .Memory_Write kernel (pushAddr s) 8) :
    StepAt tsc pf (accessRetryState s 2 (pushAddr s) tid task kernel bits)
      (afterStep (clearRF (accessRetryState s 2 (pushAddr s) tid task kernel bits)) 2 fun t =>
        pushState { t with Next_IP := BitVec.add s.RIP 2#64 }
          ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) : Operand 64).read
            s)) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hr : ReadyToStep (clearRF (accessRetryState s 2 (pushAddr s) tid task kernel bits)) :=
    accessRetryState_ready tsc pf s 2 (pushAddr s) tid task kernel bits h
  change X86.Machine.step _ _ _ = _
  rw [step_clearRF _ hr.readyToStepCore]
  exact push_r64_rex_step _ hr rex op hrex hop (CodeAt.bytesAt hcode) hlow
    ⟨hbound, hwrite, trivial⟩

end LinuxUserProofs
