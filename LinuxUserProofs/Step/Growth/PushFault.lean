import LinuxUserProofs.Step.Growth.StackAccess
import LinuxUserProofs.Step.StackModel

namespace LinuxUserProofs

open X86 X86.Runtime X86.Helpers X86Proofs LinuxUser LinuxUserProofs.SpecMRun
open LinuxUserProofs.Platform.Fetch

def writePageFaultAt (address : Bits 64) (present : Bool) : Exception_Info :=
  { vector := PF_Exception, linear_address := address, error_code := if present then 7 else 6 }

def writePageFault (address : Bits 64) : Exception_Info := writePageFaultAt address false

theorem pageFault_write_unmapped {α : Type} (s : KernelState) (linear : Address_Translation)
    (huser : linear.translation_cpl = 3)
    (himplicit : linear.is_implicit_supervisor_mode_access = false)
    (hshadow : linear.is_shadow_stack_access = false) :
    (Machine.Platform.pageFault (α := α) linear .Memory_Write true).run s =
      (.error (.raised (.Exception_Info (writePageFault linear.linear_address))), s) := by
  unfold Machine.Platform.pageFault
  rw [run_bind, calculatePageFaultErrorCode_run_user_write s linear huser himplicit hshadow]
  rfl

theorem translate_write_unmapped (s : KernelState) (linear : Address_Translation)
    (pf : Bool) (space : AddressSpace)
    (hsupported : Machine.Platform.supported s = true)
    (huser : linear.translation_cpl = 3)
    (himplicit : linear.is_implicit_supervisor_mode_access = false)
    (hshadow : linear.is_shadow_stack_access = false)
    (hpositive : 0 < linear.num_bytes)
    (hpage : linear.num_bytes.toNat ≤
      BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize)
    (hbound : linear.linear_address.toNat + linear.num_bytes.toNat ≤ 2 ^ 47)
    (hspace : s.external.currentSpace? = some space)
    (hunmapped : space.mappingAt? linear.linear_address.toNat = none) :
    (Machine.Platform.translate linear .Memory_Write pf).run s =
      (.error (.raised (.Exception_Info (writePageFault linear.linear_address))), s) := by
  have hlength : ¬ linear.num_bytes.toNat >
      BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize +
        BackingStore.pageSize := by omega
  have hfragment := (fragment_unmapped s linear .Memory_Write pf space hspace hbound hunmapped).trans
    (pageFault_write_unmapped s linear huser himplicit hshadow)
  simp only [Machine.Platform.translate, run_bind, run_get, hsupported, Bool.not_true,
    Bool.false_eq_true, himplicit, Bool.false_and, huser, bne_self_eq_false,
    hshadow, Int.not_le.mpr hpositive, hlength, decide_false,
    Bool.or_self, hpage, ↓reduceIte, hfragment]

theorem translate_write_denied (s : KernelState) (linear : Address_Translation)
    (pf : Bool) (space : AddressSpace) (mapping : AddressSpace.Mapping)
    (hsupported : Machine.Platform.supported s = true)
    (huser : linear.translation_cpl = 3)
    (himplicit : linear.is_implicit_supervisor_mode_access = false)
    (hshadow : linear.is_shadow_stack_access = false)
    (hpositive : 0 < linear.num_bytes)
    (hpage : linear.num_bytes.toNat ≤
      BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize)
    (hbound : linear.linear_address.toNat + linear.num_bytes.toNat ≤ 2 ^ 47)
    (hspace : s.external.currentSpace? = some space)
    (mapped : space.mappingAt? linear.linear_address.toNat = some mapping)
    (denied : mapping.pagePermissions.write = false) :
    let present := mapping.present && mapping.pagePermissions.allows .read && pf
    (Machine.Platform.translate linear .Memory_Write pf).run s =
      (.error (.raised (.Exception_Info (writePageFaultAt linear.linear_address present))), s) := by
  intro present
  have hlength : ¬ linear.num_bytes.toNat >
      BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize +
        BackingStore.pageSize := by omega
  have reported : (Machine.Platform.pageFault (α := Translation) linear .Memory_Write (!present)).run s =
      (.error (.raised (.Exception_Info (writePageFaultAt linear.linear_address present))),s) := by
    unfold Machine.Platform.pageFault
    rw [run_bind,calculatePageFaultErrorCode_run_user_write_at s linear present huser himplicit hshadow]
    cases present <;> rfl
  have hfragment := (fragment_write_denied s linear pf hspace hbound mapped denied).trans reported
  simp only [Machine.Platform.translate, run_bind, run_get, hsupported, Bool.not_true,
    Bool.false_eq_true, himplicit, Bool.false_and, huser, bne_self_eq_false,
    hshadow, Int.not_le.mpr hpositive, hlength, decide_false,
    Bool.or_self, hpage, ↓reduceIte, hfragment]

theorem pushStack_unmapped (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (h : LinuxUserProofs.Platform.Translation.UserModeReady s)
    (rsp value : Bits 64) (space : AddressSpace)
    (hbound : (rsp - 8).toNat + 8 ≤ 2 ^ 47)
    (hpage : 8 ≤ BackingStore.pageSize - (rsp - 8).toNat % BackingStore.pageSize)
    (hspace : s.external.currentSpace? = some space)
    (hunmapped : space.mappingAt? (rsp - 8).toNat = none) :
    letI := LinuxUserProofs.Platform.Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
    (Push_Stack s.SS rsp s.CS 64 64 value).run s =
      (.error (.raised (.Exception_Info (writePageFault (rsp - 8)))),
        beforeStackTranslation s) := by
  letI := LinuxUserProofs.Platform.Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := LinuxUserProofs.memoryModel tsc pf
  letI := LinuxUserProofs.dataModel tsc pf
  apply pushStack_translation_fault s h (LinuxUserProofs.valid_stack_metadata s h.valid).2.1
    rsp value hbound
  apply translate_write_unmapped (beforeStackTranslation s) (pushLinear s rsp) pf space
  · exact h.supported
  · change Unsigned (Segment_Selector.RPL s.CS.selector) = 3
    rw [LinuxUserProofs.valid_code_rpl s h.valid]
    rfl
  · rfl
  · rfl
  · change (0 : Int) < 8
    omega
  · exact hpage
  · exact hbound
  · exact hspace
  · exact hunmapped

end LinuxUserProofs
