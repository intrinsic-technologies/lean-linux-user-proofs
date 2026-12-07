import LinuxUserProofs.Step.Growth.PushFault
import LinuxUserProofs.Step.Growth.Retry
import X86Proofs.Instructions.MovStore.Step
import X86Proofs.Step.Wrapper

namespace LinuxUserProofs
open X86 X86.Runtime X86.Helpers X86Proofs LinuxUser
open LinuxUserProofs.Platform

theorem logicalMemWrite_unmapped (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (h : Translation.UserModeReady s) (seg : Segment) (off lin : Bits 64)
    (hseg : SegAccess seg off lin) (v : Bits 64) (space : AddressSpace)
    (hbound : lin.toNat + 8 ≤ 2 ^ 47)
    (hpage : 8 ≤ BackingStore.pageSize - lin.toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space) (hunmapped : space.mappingAt? lin.toNat = none) :
    letI := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
    (Logical_Mem_Write seg off v .Normal_Alignment false false .Memory_Type_Unknown false).run s =
      (.error (.raised (.Exception_Info (writePageFault lin))), {s with oracle := oracleSkip s.oracle 464}) := by
  letI := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  apply logicalMemWrite_translation_error s h seg off lin hseg 64 (by decide) v
    .Normal_Alignment (AlignmentOk.normal _ _) hbound
  apply translate_write_unmapped _ (accessLinear s seg off lin 64) pf space
  · exact h.supported
  · exact h.cpl
  · rfl
  · rfl
  · exact (by decide : (0 : Int) < 8)
  · exact hpage
  · exact hbound
  · exact hspace
  · exact hunmapped

theorem logicalMemWrite_denied (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (h : Translation.UserModeReady s) (seg : Segment) (off lin : Bits 64)
    (hseg : SegAccess seg off lin) (v : Bits 64) (space : AddressSpace) (mapping : AddressSpace.Mapping)
    (hbound : lin.toNat + 8 ≤ 2 ^ 47)
    (hpage : 8 ≤ BackingStore.pageSize - lin.toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space) (mapped : space.mappingAt? lin.toNat = some mapping)
    (denied : mapping.pagePermissions.write = false) :
    let present := mapping.present && mapping.pagePermissions.allows .read && pf
    letI := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
    (Logical_Mem_Write seg off v .Normal_Alignment false false .Memory_Type_Unknown false).run s =
      (.error (.raised (.Exception_Info (writePageFaultAt lin present))), {s with oracle := oracleSkip s.oracle 464}) := by
  intro present
  letI := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  apply logicalMemWrite_translation_error s h seg off lin hseg 64 (by decide) v
    .Normal_Alignment (AlignmentOk.normal _ _) hbound
  apply translate_write_denied _ (accessLinear s seg off lin 64) pf space mapping
  · exact h.supported
  · exact h.cpl
  · rfl
  · rfl
  · exact (by decide : (0 : Int) < 8)
  · exact hpage
  · exact hbound
  · exact hspace
  · exact mapped
  · exact denied

open X86.Machine X86.UserProcess

set_option backward.isDefEq.lazyWhnfCore false in
private theorem mov_rbp_disp8_fetch_error (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (h : ReadyToStepAt tsc pf s) (code : CodeAt s.external s.RIP [0x48, 0x89, 0x45, 0xf8])
    (low : s.RIP.toNat + 4 ≤ Memory.userLimit) (e : Error Exception) (u : KernelState)
    (write : letI := Profile.bindings tsc
      letI := Attempt.translation pf
      ∀ seg, SegAccess seg (AddrMode.reg64 5 s - (8 : BitVec 64)) (AddrMode.reg64 5 s - (8 : BitVec 64)) → ∀ v : Bits 64,
        (Logical_Mem_Write seg (AddrMode.reg64 5 s - (8 : BitVec 64)) v .Normal_Alignment false false
          .Memory_Type_Unknown false).run (accessState s 4) = (.error e, u)) :
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    Fetch_And_Execute.run (beforeFetch s) = some (.error e, u) := by
  letI := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  have hr : ReadyToStep s := h
  let am : AddrMode := .base 5 (.d8 0xf8)
  let t := afterFetches (beforeFetch s) 5
  let ctx := rexContext s.DS 0x48
  have bytes : BytesAt s s.RIP [0x48,0x89,0x45,0xf8] := CodeAt.bytesAt code
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP [0x48,0x89,0x45,0xf8] := bytes
  have hea := effectiveAddress_run_data (beforeFetch s) 4 hr.fetchReady am (by decide +kernel)
    ctx (AddrContext.rex _ _ am rfl rfl) hc low 3
    (fun j hj => by
      change j < 1 at hj
      obtain rfl : j = 0 := by omega
      rfl)
    (by decide +kernel) (by decide +kernel)
  have ea : am.addr (beforeFetch s) (BitVec.add s.RIP 4#64) = AddrMode.reg64 5 s - (8 : BitVec 64) := by
    change AddrMode.reg64 5 s + 0xfffffffffffffff8 = _
    bv_omega
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s) (BitVec.add s.RIP 4#64)
  rw [ea] at hrip
  have seg := DataModel.modelReady_segments hr.model am.isStack
  have form := mov_m64_r64_form_error _ t _ ctx am.mod 0 am.rm rfl rfl rfl _ _ _ _ _ hea hrip
    (in64BitMode_of_flatCode64 hr.cpu.cs hr.cpu.efer.lma) _ _ (write _ (SegAccess.nullData _ seg.1 seg.2 _) ((Operand.reg 0 : Operand 64).read t))
  have decoded := decodeLegacy0_run_of_pfx_89_memory s hr 0x48 0x45 ctx rfl
    (by decide +kernel) [0xf8] bytes low
  erw [form] at decoded
  have fetched := fetchAndExecute_rex s hr 0x48 0x89 [0x45, 0xf8] (by decide +kernel)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) bytes low
  exact fetched.trans (completeDecoded_run_error _ _ decoded)

set_option backward.isDefEq.lazyWhnfCore false in

theorem mov_rbp_disp8_unmapped (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (space : AddressSpace) (h : ReadyToStepAt tsc pf s)
    (hcurrent : s.external.current = some tid) (htask : s.external.task? tid = some task)
    (huser : task.phase = .user) (hcode : CodeAt s.external s.RIP [0x48, 0x89, 0x45, 0xf8])
    (hlow : s.RIP.toNat + 4 ≤ Memory.userLimit)
    (hbound : (AddrMode.reg64 5 s - (8 : BitVec 64)).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (AddrMode.reg64 5 s - (8 : BitVec 64)).toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space)
    (hunmapped : space.mappingAt? (AddrMode.reg64 5 s - (8 : BitVec 64)).toNat = none) :
    StepAt tsc pf s (afterPageFault (accessFaultState s 4 464) tid task (AddrMode.reg64 5 s - (8 : BitVec 64)) 6) := by
  letI := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  have hr : ReadyToStep s := h
  have ready := hr.readyToStepCore
  have atFault : ReadyToStepCore (accessFaultState s 4 464) :=
    ⟨ready.cs, ready.lma, ready.cr4, ready.debug, ready.aet, ready.event, ready.active,
      ready.sti, ready.movss, ready.singleStep, ready.taskSwitch, ready.breakpoint, ready.busLock,
      ready.tf, ready.rf⟩
  apply step_of_fetchAndExecute_fault s (accessFaultState s 4 464) _ ready (writePageFault _)
  · apply mov_rbp_disp8_fetch_error tsc pf s h hcode hlow
    intro seg hseg v
    exact logicalMemWrite_unmapped tsc pf (accessState s 4)
      (dataReady_withNextIP (hr.dataReadyAt 5) (BitVec.add s.RIP 4#64)) _ _ _ hseg v space
      hbound hpage hspace hunmapped
  · exact handle_pf_linuxUser tsc _ tid task _ 6 atFault rfl hr.model.cr0 hr.model.cpl hcurrent htask huser

set_option backward.isDefEq.lazyWhnfCore false in
theorem mov_rbp_disp8_denied (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (tid : Tid) (task : Task) (space : AddressSpace) (mapping : AddressSpace.Mapping) (h : ReadyToStepAt tsc pf s)
    (hcurrent : s.external.current = some tid) (htask : s.external.task? tid = some task)
    (huser : task.phase = .user) (hcode : CodeAt s.external s.RIP [0x48, 0x89, 0x45, 0xf8])
    (hlow : s.RIP.toNat + 4 ≤ Memory.userLimit)
    (hbound : (AddrMode.reg64 5 s - (8 : BitVec 64)).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (AddrMode.reg64 5 s - (8 : BitVec 64)).toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space)
    (mapped : space.mappingAt? (AddrMode.reg64 5 s - (8 : BitVec 64)).toNat = some mapping)
    (denied : mapping.pagePermissions.write = false) :
    let present := mapping.present && mapping.pagePermissions.allows .read && pf
    StepAt tsc pf s (afterPageFault (accessFaultState s 4 464) tid task (AddrMode.reg64 5 s - (8 : BitVec 64)) (if present then 7 else 6)) := by
  intro present
  letI := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  have hr : ReadyToStep s := h
  have ready := hr.readyToStepCore
  have atFault : ReadyToStepCore (accessFaultState s 4 464) :=
    ⟨ready.cs, ready.lma, ready.cr4, ready.debug, ready.aet, ready.event, ready.active,
      ready.sti, ready.movss, ready.singleStep, ready.taskSwitch, ready.breakpoint, ready.busLock,
      ready.tf, ready.rf⟩
  apply step_of_fetchAndExecute_fault s (accessFaultState s 4 464) _ ready (writePageFaultAt _ present)
  · apply mov_rbp_disp8_fetch_error tsc pf s h hcode hlow
    intro seg hseg v
    exact logicalMemWrite_denied tsc pf (accessState s 4)
      (dataReady_withNextIP (hr.dataReadyAt 5) (BitVec.add s.RIP 4#64)) _ _ _ hseg v space mapping
      hbound hpage hspace mapped denied
  · exact handle_pf_linuxUser tsc _ tid task _ (if present then 7 else 6) atFault rfl hr.model.cr0 hr.model.cpl hcurrent htask huser

private theorem canonical_last_page (a : BitVec 64) (high : 0xfffffffffffff000#64 ≤ a) :
    Is_Canonical_Wrt_Position a 48 = .ok true ∧
    Is_Canonical_Wrt_Position (a + BitVec.ofNat 64 8 - 1#64) 48 = .ok true := by
  have upper (x : BitVec 64) (h : 0xfffffffffffff000 ≤ x.toNat) :
      Is_Canonical_Wrt_Position x 48 = .ok true := by
    have bound := x.isLt
    have bit : BitVec.extractLsb' 47 1 x = 1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.toNat >>> 47) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow]
      omega
    have bits : BitVec.extractLsb' 48 16 x = BitVec.allOnes 16 := by
      apply BitVec.eq_of_toNat_eq
      change (x.toNat >>> 48) % 2^16 = 65535
      rw [Nat.shiftRight_eq_div_pow]
      omega
    change (if BitVec.extractLsb' 47 1 x == 0#1 then Except.ok _ else Except.ok _) = Except.ok true
    simp [bit, bits]
  change 0xfffffffffffff000 ≤ a.toNat at high
  refine ⟨upper a high, ?_⟩
  by_cases low : (a + BitVec.ofNat 64 8 - 1#64).toNat < 2^32
  · exact isCanonicalWrtPosition48_run_of_low32 _ low
  · apply upper
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at low ⊢
    omega

theorem mov_rbp_disp8_high (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (h : ReadyToStepAt tsc pf s) (code : CodeAt s.external s.RIP [0x48, 0x89, 0x45, 0xf8])
    (low : s.RIP.toNat + 4 ≤ Memory.userLimit) (high : (0xfffffffffffff000 : BitVec 64) ≤ AddrMode.reg64 5 s - 8) :
    letI := Profile.bindings tsc
    ∃ u, X86.Machine.step s (Attempt.translation pf) Attempt.delivery =
      some (.failed (.externalFailure "linux-user: address outside the lower canonical range") u) := by
  letI := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  have hr : ReadyToStep s := h
  let t := accessState s 4
  let u : KernelState := {t with oracle := oracleSkip t.oracle 464}
  have ht := dataReady_withNextIP (hr.dataReadyAt 5) (BitVec.add s.RIP 4#64)
  have hu : Translation.UserModeReady u := Translation.userModeReady_oracle t _ ht
  refine ⟨u, step_of_fetchAndExecute_externalFailure s u hr.readyToStepCore _ ?_⟩
  apply mov_rbp_disp8_fetch_error tsc pf s h code low
  intro seg hseg v
  apply logicalMemWrite_translation_error_of_canonical t ht seg _ _ hseg 64 (by decide) v _
    (AlignmentOk.normal _ _)
  · apply isCanonicalWrtPagingMode_run_of_position u _ 8 (by rw [hu.cr0]; decide)
      (by rw [hu.cr4]; decide) (by rw [hu.cr4]; decide) hu.lme (BaselineFetch.lam_false tsc u)
      (by decide) (canonical_last_page _ high).1 (canonical_last_page _ high).2 false
  · apply Translation.translate_write_high u hu.supported _ pf hu.cpl rfl rfl rfl
    change 2 ^ 47 ≤ (AddrMode.reg64 5 s - 8).toNat
    change 0xfffffffffffff000 ≤ (AddrMode.reg64 5 s - 8).toNat at high
    omega
theorem mov_rbp_disp8_externalFailure (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (h : ReadyToStepAt tsc pf s) (code : CodeAt s.external s.RIP [0x48, 0x89, 0x45, 0xf8])
    (low : s.RIP.toNat + 4 ≤ Memory.userLimit) (base : AddrMode.reg64 5 s = 4) :
    letI := Profile.bindings tsc
    ∃ u, X86.Machine.step s (Attempt.translation pf) Attempt.delivery =
      some (.failed (.externalFailure "linux-user: address outside the lower canonical range") u) := by
  apply mov_rbp_disp8_high tsc pf s h code low
  rw [base]
  decide

end LinuxUserProofs
