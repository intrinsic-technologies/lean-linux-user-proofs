import LinuxUserProofs.Step.Growth.Retry
import X86Proofs.Instructions.Push.Generated.Imm8.Step

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUserProofs.Platform

set_option backward.isDefEq.lazyWhnfCore false

theorem push_imm8_unmapped (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (pre : List UInt8) (imm : BitVec 8) (space : AddressSpace)
    (h : ReadyToStepAt tsc pf s)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hmode64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hcurrent : s.external.current = some tid)
    (htask : s.external.task? tid = some task) (huser : task.phase = .user)
    (hcode : CodeAt s.external s.RIP (pre ++ 0x6A :: immBytes 8 imm))
    (hlow : s.RIP.toNat + (pre.length + 2) ≤ Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (pushAddr s).toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space)
    (hunmapped : space.mappingAt? (pushAddr s).toNat = none) :
    StepAt tsc pf s
      (afterPageFault (pushFaultState s (pre.length + 2)) tid task (pushAddr s) 6) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hr : ReadyToStep s := h
  have hlen' : (pre ++ 0x6A :: immBytes 8 imm).length = pre.length + 2 := by simp
  have hlow' : s.RIP.toNat + (pre ++ 0x6A :: immBytes 8 imm).length ≤ memoryLimit KernelData := by
    rw [hlen']
    exact hlow
  have hb : BytesAt s s.RIP (pre ++ 0x6A :: immBytes 8 imm) := CodeAt.bytesAt hcode
  have hd := decodeLegacy0_run_of_6A_push s hr _ hrex2 _ pre.length (by omega) (by simp) hb hlow'
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (pre ++ 0x6A :: immBytes 8 imm) := hb
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) (pre.length + 2) hr.fetchReady hc
    hlow' 8 (by decide) imm (pre.length + 1)
    (fun j hj => by
      rw [List.getElem?_append_right (by omega),
        show pre.length + 1 + j - pre.length = j + 1 by omega, List.getElem?_cons_succ]
      exact immBytes_getElem? imm hj)
    (by rw [hlen']; omega) (by omega)
  let next := withNextIP (afterFetches (beforeFetch s) (pre.length + 2 + 1))
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))
  have pushed := push_operation_fault next (imm.signExtend 64) _ _
    (pushStack_unmapped tsc pf next (dataReady_withNextIP (hr.dataReadyAt (pre.length + 2 + 1)) _)
      (stackPtr s) _ space hbound hpage hspace hunmapped)
  have hip : BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) + 1 =
      BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)) := by
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
    exact add_ofNat_add s.RIP (pre.length + 1) 1
  rw [push_imm8_form_fault _ _ (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1))) _ imm
    hmode64 hosz hlock himm _ _ (by rw [hip]; exact pushed)] at hd
  have hf := fetchAndExecute_scan_legacy0 s hr pre 0x6A (immBytes 8 imm) hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hb hlow'
  have hcore := hr.readyToStepCore
  have ready : ReadyToStepCore (pushFaultState s (pre.length + 2)) :=
    ⟨hcore.cs, hcore.lma, hcore.cr4, hcore.debug, hcore.aet, hcore.event, hcore.active,
      hcore.sti, hcore.movss, hcore.singleStep, hcore.taskSwitch, hcore.breakpoint,
      hcore.busLock, hcore.tf, hcore.rf⟩
  apply step_of_fetchAndExecute_fault s (pushFaultState s (pre.length + 2)) _ hcore
    (writePageFault (pushAddr s))
  · exact hf.trans (completeDecoded_run_error _ _ hd)
  · exact handle_pf_linuxUser tsc (pushFaultState s (pre.length + 2)) tid task _ 6 ready rfl
      hr.model.cr0 hr.model.cpl hcurrent htask huser

theorem push_imm8_retry_step (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool) (pre : List UInt8)
    (imm : BitVec 8) (h : ReadyToStepAt tsc pf s)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hmode64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hcode : CodeAt kernel s.RIP (pre ++ 0x6A :: immBytes 8 imm))
    (hlow : s.RIP.toNat + (pre.length + 2) ≤ Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hwrite : Accessible .Memory_Write kernel (pushAddr s) 8) :
    StepAt tsc pf (accessRetryState s (pre.length + 2) (pushAddr s) tid task kernel bits)
      (afterStep
        (clearRF (accessRetryState s (pre.length + 2) (pushAddr s) tid task kernel bits))
        (pre.length + 2) fun t =>
          pushState { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)) }
            (imm.signExtend 64)) := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hr : ReadyToStep
      (clearRF (accessRetryState s (pre.length + 2) (pushAddr s) tid task kernel bits)) :=
    accessRetryState_ready tsc pf s (pre.length + 2) (pushAddr s) tid task kernel bits h
  change X86.Machine.step _ _ _ = _
  rw [step_clearRF _ hr.readyToStepCore]
  exact push_imm8_step _ hr pre hpre hlen hrex2 hlock hmode64 hosz imm (CodeAt.bytesAt hcode) hlow
    ⟨hbound, hwrite, trivial⟩

end LinuxUserProofs
