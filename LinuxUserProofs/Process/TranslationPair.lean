import LinuxUserProofs.Process.ChildSpace
import X86Proofs.Step.Paging

namespace LinuxUserProofs.EngineProjection

open LinuxUser X86 X86.Runtime X86.Helpers

inductive FragmentAction where
  | outside
  | fault (notPresent : Bool)
  | mapped (permissions : AddressSpace.Permissions)

def fragmentAction (linear : Address_Translation) (mode : Memory_Access_Type) (presentBit : Bool)
    (pte : Option (AddressSpace.Permissions × Bool)) : FragmentAction :=
  if linear.linear_address.toNat + linear.num_bytes.toNat > 2^47 then .outside else
  match pte with
  | none => .fault true
  | some (permissions, backed) =>
    if permissions.allows (Machine.Platform.access mode) then .mapped permissions else
      .fault (!(backed && permissions.allows .read && (Machine.Platform.access mode != .write || presentBit)))

def FragmentAction.runOn (action : FragmentAction) (linear : Address_Translation) (mode : Memory_Access_Type)
    (s : KernelState) : Except (Error X86.Exception) X86.Helpers.Translation × KernelState :=
  match action with
  | .outside => (.error (.externalFailure "linux-user: address outside the lower canonical range"), s)
  | .fault missing => (Machine.Platform.pageFault linear mode missing).run s
  | .mapped p => (.ok {
      size_in_bytes := linear.num_bytes, linear_address := linear.linear_address,
      guest_physical_address := linear.linear_address, physical_address := linear.linear_address,
      is_write_allowed := p.write, is_user_mode_address := true, is_execute_disabled := !p.execute,
      is_shadow_stack_address := false, is_guest_physical_address_valid := false,
      page_pat_pcd_pwt := 0, memory_type := .Memory_Type_Write_Back }, s)

theorem fragment_local (s : KernelState) (sp : AddressSpace) (chosen : s.external.currentSpace? = some sp)
    (linear : Address_Translation) (mode : Memory_Access_Type) (bit : Bool) :
    (Machine.Platform.fragment linear mode bit).run s =
      (fragmentAction linear mode bit ((sp.mappingAt? linear.linear_address.toNat).map translationView)).runOn linear mode s := by
  by_cases outside : linear.linear_address.toNat + linear.num_bytes.toNat > 2^47
  · simp [Machine.Platform.fragment, fragmentAction, FragmentAction.runOn, SpecMRun.run_bind,
      Platform.Fetch.run_get, outside]
    rfl
  cases mapped : sp.mappingAt? linear.linear_address.toNat with
  | none =>
    simp [Machine.Platform.fragment, fragmentAction, FragmentAction.runOn, SpecMRun.run_bind,
      Platform.Fetch.run_get, chosen, outside, mapped]
  | some m =>
    cases allowed : m.pagePermissions.allows (Machine.Platform.access mode) <;>
      simp [Machine.Platform.fragment, fragmentAction, FragmentAction.runOn, translationView, SpecMRun.run_bind,
        Platform.Fetch.run_get, chosen, outside, mapped, allowed]

theorem paired_fragment {rho a b} {j s : KernelState} (space : ChildSpace rho a b j.external.backing s.external.backing)
    (left : j.external.currentSpace? = some a) (right : s.external.currentSpace? = some b)
    (linear : Address_Translation) (mode : Memory_Access_Type) (bit : Bool) :
    ∃ action : FragmentAction,
      (Machine.Platform.fragment linear mode bit).run j = action.runOn linear mode j ∧
      (Machine.Platform.fragment linear mode bit).run s = action.runOn linear mode s := by
  refine ⟨_, fragment_local j a left linear mode bit, ?_⟩
  rw [space.translation]
  exact fragment_local s b right linear mode bit

private theorem page_fault_pair {α : Type} (j s : KernelState) (linear : Address_Translation)
    (mode : Memory_Access_Type) (absent : Bool)
    (jp : j.CR4.PAE = 1) (sp : s.CR4.PAE = 1) (jn : j.IA32_EFER.NXE = 1) (sn : s.IA32_EFER.NXE = 1) :
    ∃ r : Except (Error X86.Exception) α,
      (Machine.Platform.pageFault linear mode absent).run j = (r, j) ∧
      (Machine.Platform.pageFault linear mode absent).run s = (r, s) := by
  obtain ⟨code,joint,solo⟩ := X86Proofs.calculatePageFaultErrorCode_pair j s linear mode absent jp sp jn sn
  simp only [Machine.Platform.pageFault,SpecMRun.run_bind,joint,solo]
  exact ⟨_,rfl,rfl⟩

theorem paired_fragment_result {rho a b} {j s : KernelState} (space : ChildSpace rho a b j.external.backing s.external.backing)
    (left : j.external.currentSpace? = some a) (right : s.external.currentSpace? = some b)
    (jp : j.CR4.PAE = 1) (sp : s.CR4.PAE = 1) (jn : j.IA32_EFER.NXE = 1) (sn : s.IA32_EFER.NXE = 1)
    (linear : Address_Translation) (mode : Memory_Access_Type) (bit : Bool) :
    ∃ r, (Machine.Platform.fragment linear mode bit).run j = (r, j) ∧
      (Machine.Platform.fragment linear mode bit).run s = (r, s) := by
  obtain ⟨action, ja, sa⟩ := paired_fragment space left right linear mode bit
  cases action with
  | outside | mapped => exact ⟨_, ja, sa⟩
  | fault missing =>
    obtain ⟨r, x, y⟩ := page_fault_pair (α := X86.Helpers.Translation) j s linear mode missing jp sp jn sn
    exact ⟨r, ja.trans x, sa.trans y⟩

theorem paired_translate {rho a b} {j s : KernelState} (space : ChildSpace rho a b j.external.backing s.external.backing)
    (left : j.external.currentSpace? = some a) (right : s.external.currentSpace? = some b)
    (jsup : Machine.Platform.supported j = true) (ssup : Machine.Platform.supported s = true)
    (linear : Address_Translation) (mode : Memory_Access_Type) (bit : Bool) :
    ∃ r, (Machine.Platform.translate linear mode bit).run j = (r, j) ∧
      (Machine.Platform.translate linear mode bit).run s = (r, s) := by
  have flags {k : KernelState} (ok : Machine.Platform.supported k = true) :
      k.CR4.PAE = 1 ∧ k.IA32_EFER.NXE = 1 := by
    simp only [Machine.Platform.supported, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨pae, _⟩, nxe⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
    exact ⟨pae.2, nxe⟩
  have fragment := paired_fragment_result space left right (flags jsup).1 (flags ssup).1 (flags jsup).2 (flags ssup).2
  let available := BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize
  let first := {linear with num_bytes := Int.ofNat available}
  let second : Address_Translation := {linear with
    linear_address := BitVec.ofNat 64 (linear.linear_address.toNat + available)
    num_bytes := linear.num_bytes - Int.ofNat available}
  obtain ⟨one, jone, sone⟩ := fragment linear mode bit
  obtain ⟨l, jl, sl⟩ := fragment first mode bit
  obtain ⟨r, jr, sr⟩ := fragment second mode bit
  dsimp only [first, second, available] at jl sl jr sr
  simp only [Machine.Platform.translate, SpecMRun.run_bind, Platform.Fetch.run_get, jsup, ssup,
    Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · exact ⟨_, rfl, rfl⟩
  split
  · exact ⟨_, rfl, rfl⟩
  split
  · exact ⟨_, rfl, rfl⟩
  split
  · simp only [SpecMRun.run_bind, jone, sone]
    cases one <;> exact ⟨_, rfl, rfl⟩
  · simp only [SpecMRun.run_bind, jl, sl]
    cases l <;> first | exact ⟨_, rfl, rfl⟩ | skip
    simp only [jr, sr]
    cases r <;> exact ⟨_, rfl, rfl⟩

end LinuxUserProofs.EngineProjection
