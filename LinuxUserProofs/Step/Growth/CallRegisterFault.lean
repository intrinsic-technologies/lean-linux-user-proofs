import LinuxUserProofs.Step.Growth.Retry

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUserProofs.Platform

set_option backward.isDefEq.lazyWhnfCore false

theorem call_r64_unmapped (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (pre : List UInt8) (modrm : UInt8) (space : AddressSpace)
    (h : ReadyToStepAt tsc pf s)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hmode64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2)
    (hcurrent : s.external.current = some tid)
    (htask : s.external.task? tid = some task) (huser : task.phase = .user)
    (hcode : CodeAt s.external s.RIP (pre ++ [0xFF, modrm]))
    (hlow : s.RIP.toNat + (pre.length + 2) ≤ Memory.userLimit)
    (htarget : ((Operand.reg (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_b4
      (scanContext s.DS (PrefixSegments.ofState s) pre).rex_b3 (modrmRm modrm)) : Operand 64).read
        s).toNat < Memory.userLimit)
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
  have hlen' : (pre ++ [0xFF, modrm]).length = pre.length + 2 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xFF, modrm]).length ≤ memoryLimit KernelData := by
    rw [hlen']
    exact hlow
  have hb : BytesAt s s.RIP (pre ++ [0xFF, modrm]) := CodeAt.bytesAt hcode
  let t := afterFetches (beforeFetch s) (pre.length + 2 + 1)
  let next := withNextIP t (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))
  have hm : In64BitMode t := in64BitMode_of_flatCode64 hr.cpu.cs hr.cpu.efer.lma
  have pushed := pushStack_unmapped tsc pf next (dataReady_withNextIP (hr.dataReadyAt _) _)
    (stackPtr s) (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2))) space hbound hpage hspace
    hunmapped
  have hd := decodeLegacy0_run_of_FF_call_register s hr _ pre.length modrm hmod hreg hb hlow'
    (by simp) (by simp) (by omega) _ hrex2
  rw [call_r_form_fault t _ _ (modrmRm modrm) hmode64 hlock hm (hr.dataReadyAt _) htarget _ _
    pushed] at hd
  have hf := fetchAndExecute_scan_legacy0 s hr pre 0xFF [modrm] hpre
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

theorem call_r64_retry_step (tsc : BitVec 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (kernel : KernelData) (bits : List Bool) (pre : List UInt8)
    (modrm : UInt8) (h : ReadyToStepAt tsc pf s)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hmode64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2)
    (hcode : CodeAt kernel s.RIP (pre ++ [0xFF, modrm]))
    (hlow : s.RIP.toNat + (pre.length + 2) ≤ Memory.userLimit)
    (htarget : ((Operand.reg (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_b4
      (scanContext s.DS (PrefixSegments.ofState s) pre).rex_b3 (modrmRm modrm)) : Operand 64).read
        s).toNat < Memory.userLimit)
    (hbound : (pushAddr s).toNat + 8 ≤ Memory.userLimit)
    (hwrite : Accessible .Memory_Write kernel (pushAddr s) 8) :
    StepAt tsc pf (accessRetryState s (pre.length + 2) (pushAddr s) tid task kernel bits)
      (afterStep
        (clearRF (accessRetryState s (pre.length + 2) (pushAddr s) tid task kernel bits))
        (pre.length + 2) fun t =>
          callState (callFrom false t (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2))))
            (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))
            ((Operand.reg (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_b4
              (scanContext s.DS (PrefixSegments.ofState s) pre).rex_b3 (modrmRm modrm)) :
                Operand 64).read s)) := by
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
  exact call_r64_step _ hr pre hpre hlen hrex2 hlock hmode64 modrm hmod hreg
    (CodeAt.bytesAt hcode) hlow htarget ⟨hbound, hwrite, trivial⟩

end LinuxUserProofs
