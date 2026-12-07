import X86.Machine.Bindings.PhysicalAccess
import X86.Helpers.Logical_Mem_Read
import X86.Helpers.Logical_Mem_Write
import X86.Helpers.Check_Debug_Traps
import X86.Helpers.Get_Instruction_Breakpoint_Match
import LinuxUserProofs.SpecMRun
import LinuxUserProofs.Platform.Fetch
import LinuxUserProofs.Platform.BaselineFetch
import LinuxUserProofs.Memory.Location

open LinuxUser

namespace LinuxUserProofs.Platform.Translation

variable {pageFaultPresent : Bool}

open X86 X86.Runtime X86.Helpers

open LinuxUser.Machine.Platform (translate access supported)

open Fetch

def translation (linear : Address_Translation) (mapping : AddressSpace.Mapping) :
      Address_Translation :=
  { linear with
    is_split_access := false
    translation1 := {
      size_in_bytes := linear.num_bytes
      linear_address := linear.linear_address
      guest_physical_address := linear.linear_address
      physical_address := linear.linear_address
      is_write_allowed := mapping.pagePermissions.write
      is_user_mode_address := true
      is_execute_disabled := !mapping.pagePermissions.execute
      is_shadow_stack_address := false
      is_guest_physical_address_valid := false
      page_pat_pcd_pwt := 0
      memory_type := .Memory_Type_Write_Back } }

theorem translate_single (state : X86.State KernelData)
    (linear : Address_Translation) (mode : Memory_Access_Type) (mapping : AddressSpace.Mapping)
    (supportedState : supported state = true)
    (user : linear.translation_cpl = 3)
    (implicitAccess : linear.is_implicit_supervisor_mode_access = false)
    (shadow : linear.is_shadow_stack_access = false)
    (positive : 0 < linear.num_bytes)
    (available : linear.num_bytes.toNat ≤
      BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize)
    (bound : linear.linear_address.toNat + linear.num_bytes.toNat ≤ Memory.userLimit)
    (mapped : (Memory.space state.external).mappingAt? linear.linear_address.toNat = some mapping)
    (permitted : mapping.pagePermissions.allows (access mode) = true) :
    (translate linear mode (pageFaultPresent := pageFaultPresent)).run state = (.ok (translation
      linear mapping), state) := by
  have length : ¬linear.num_bytes.toNat > BackingStore.pageSize -
      linear.linear_address.toNat % BackingStore.pageSize + BackingStore.pageSize := by omega
  have small : ¬linear.linear_address.toNat + linear.num_bytes.toNat > 2 ^ 47 := by
    unfold Memory.userLimit at bound
    omega
  have present := Memory.space_present state.external _ mapping mapped
  simp [translate, Machine.Platform.fragment, LinuxUserProofs.SpecMRun.run_bind, run_get,
    run_pure, supportedState, user, implicitAccess, shadow, Int.not_le.mpr positive, length,
    available, small, present, mapped, permitted, translation]

theorem translate_byte (state : X86.State KernelData)
    (linear : Address_Translation) (mode : Memory_Access_Type) (mapping : AddressSpace.Mapping)
    (supportedState : supported state = true)
    (size : linear.num_bytes = 1) (user : linear.translation_cpl = 3)
    (implicitAccess : linear.is_implicit_supervisor_mode_access = false)
    (shadow : linear.is_shadow_stack_access = false)
    (bound : linear.linear_address.toNat < Memory.userLimit)
    (mapped : (Memory.space state.external).mappingAt? linear.linear_address.toNat = some mapping)
    (permitted : mapping.pagePermissions.allows (access mode) = true) :
    (translate linear mode (pageFaultPresent := pageFaultPresent)).run state = (.ok (translation
      linear mapping), state) := by
  have available : linear.num_bytes.toNat ≤
      BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize := by
    rw [size]
    have within := Nat.mod_lt linear.linear_address.toNat
      (show 0 < BackingStore.pageSize by unfold BackingStore.pageSize; omega)
    change 1 ≤ BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize
    omega
  exact translate_single (pageFaultPresent := pageFaultPresent) state linear mode mapping
      supportedState user implicitAccess shadow
    (by rw [size]; omega) available (by rw [size]; exact bound) mapped permitted

theorem smrr_unblocked (tsc : BitVec 64) {σ : Type} (state : X86.State σ) (address : Bits 64) :
    letI := Profile.bindings tsc
    X86.Machine.Bindings.MemoryType.smrrBlocked state address = .ok false := by
  letI := Profile.bindings tsc
  have inactive : X86.Machine.MemoryType.Config.mtrrCap.extractLsb' 11 1 = 0 := by
    change (0 : Bits 64).extractLsb' 11 1 = 0
    rfl
  unfold X86.Machine.Bindings.MemoryType.smrrBlocked
  simp [Emulate_Memory.SMRR_Matches, strictOr, HOr.hOr, OrOp.or, inactive]
  rfl

theorem physical_fetch (tsc : BitVec 64) (state : X86.State KernelData)
    (ip : Bits 64) (physical : Address_Translation) (value : UInt8)
    (readable : X86.Machine.PhysicalMemory.read state.external ip = some value)
    (address : physical.translation1.physical_address = ip) :
    letI := Profile.bindings tsc
    (Physical_Mem_Fetch physical).run state = (.ok value.toBitVec, state) := by
  letI := Profile.bindings tsc
  have unblocked := smrr_unblocked tsc state ip
  have read := readable
  unfold Physical_Mem_Fetch __Physical_Mem_Fetch
  change (liftNoSourceException (exception := Exception)
    (do return (← X86.Machine.Bindings.PhysicalAccess.readPhysicalByte
      physical.translation1.physical_address).toBitVec)).run state = _
  simp [run_lift_no_exception, X86.Machine.Bindings.PhysicalAccess.readPhysicalByte,
    LinuxUserProofs.SpecMRun.run_bind, run_get, address, unblocked,
    read, run_lift, run_pure, Except.mapError]

private theorem null_code : BaselineFetch.nullCode = {
    selector := 0
    descriptor := InitializedBits.ofValue 0
    descriptor_high := InitializedBits.ofValue 0
    descriptor_valid := some false
    is_stack := some false
    is_code := some true
    is_64bit_mode_data_segment := some false } := by rfl

structure UserModeReady (state : X86.State KernelData) : Prop where
  valid : Profile.validState state = true
  lma : state.IA32_EFER.LMA = 1
  lme : state.IA32_EFER.LME = 1
  ac : state.RFLAGS.AC = 0
  cr0 : state.CR0 = 0x80050033
  cr4 : state.CR4 = 0x10620
  cpl : state.CPL = 3
  control : state.DR7 = 0x400
  supported : supported state = true

theorem userModeReady_oracle (state : X86.State KernelData) (oracle : Oracle)
    (facts : UserModeReady state) : UserModeReady {state with oracle} :=
  ⟨facts.valid, facts.lma, facts.lme, facts.ac, facts.cr0, facts.cr4, facts.cpl, facts.control,
    facts.supported⟩

theorem fetch_parts (tsc : BitVec 64) (state : X86.State KernelData)
    (ip : Bits 64) (mapping : AddressSpace.Mapping) (facts : UserModeReady state)
    (bound : ip.toNat < Memory.userLimit)
    (mapped : (Memory.space state.external).mappingAt? ip.toNat = some mapping)
    (execute : mapping.pagePermissions.execute = true) :
    letI := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨translate (pageFaultPresent :=
      pageFaultPresent)⟩
    let after := {state with oracle := {state.oracle with position := state.oracle.position + 464}}
    let logical := ((Create_Logical_Address BaselineFetch.nullCode ip 8).run
      state).1.toOption.getD default
    let linear := {logical with linear_address := ip, is_implicit_supervisor_mode_access := false}
    (Create_Logical_Address BaselineFetch.nullCode ip 8).run state = (.ok logical, after) ∧
    (Translate_Logical_To_Linear logical .Normal_Alignment after.CS true).run after =
      (.ok linear, after) ∧
    (Translate_Linear_To_Physical.interpreted linear .Memory_Execute).run after =
      (.ok (translation linear mapping), after) ∧
    (Physical_Mem_Fetch (translation linear mapping)).run after =
      (.ok (Memory.byte (Memory.space state.external) state.external.backing ip.toNat).toBitVec,
      after) := by
  letI := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨translate (pageFaultPresent :=
      pageFaultPresent)⟩
  let segment := BaselineFetch.nullCode
  let after := ((Create_Logical_Address segment ip 8).run state).2
  let logical := ((Create_Logical_Address segment ip 8).run state).1.toOption.getD default
  let linear := {logical with linear_address := ip, is_implicit_supervisor_mode_access := false}
  have afterEq : after = {state with oracle := {state.oracle with position :=
      state.oracle.position + 464}} :=
    creation_state state segment ip
  have facts' := BaselineFetch.logical_addresses_segment_of_features state ip segment true
    (by simp [segment, null_code, Is_System_Segment,
      Segment_Descriptor.S.partial, InitializedBits.readSlice, InitializedBits.ofValue,
      readInitialized, strictAnd, HAnd.hAnd, AndOp.and, except_pure, except_bind_ok])
    (by rfl)
    (by rw [show segment = BaselineFetch.nullCode from rfl, null_code]; rfl)
    (by rfl) (by rw [show segment = BaselineFetch.nullCode from rfl, null_code]; rfl) bound
      facts.lme
    facts.ac facts.cr0 facts.cr4 facts.cpl
    (by
      change (Is_64Bit_Code_Segment after.CS).run after = _
      exact Profile.valid_code_mode after (by rw [afterEq]; exact facts.valid)
        (by rw [afterEq]; exact facts.lma))
    (BaselineFetch.lam_false tsc) (BaselineFetch.lass_false tsc)
  have translated := translate_byte (pageFaultPresent := pageFaultPresent) after linear
      .Memory_Execute mapping
    (by rw [afterEq]; exact facts.supported) facts'.2.2.1 facts'.2.2.2.1 rfl facts'.2.2.2.2 bound
    (by rw [afterEq]; exact mapped)
      (by simpa [access, AddressSpace.Permissions.allows] using execute)
  have read := physical_fetch tsc after ip (translation linear mapping)
    (Memory.byte (Memory.space state.external) state.external.backing ip.toNat)
    (by
      rw [Memory.physicalRead_of_lt _ _ (by unfold Memory.userLimit at bound; exact bound), afterEq,
        Memory.readByte_eq])
    rfl
  have created : (Create_Logical_Address segment ip 8).run state = (.ok logical, after) := facts'.1
  have linearized :
      (Translate_Logical_To_Linear logical .Normal_Alignment after.CS true).run after =
        (.ok linear, after) := facts'.2.1
  rw [afterEq] at created linearized translated read
  exact ⟨created, linearized, translated, read⟩

theorem translate_write_high (m : KernelState) (hmode : Machine.Platform.supported m = true)
    (linear : X86.Helpers.Address_Translation) (pf : Bool)
    (user : linear.translation_cpl = 3) (supervisor : linear.is_implicit_supervisor_mode_access = false)
    (shadow : linear.is_shadow_stack_access = false) (width : linear.num_bytes = 8)
    (high : 2 ^ 47 ≤ linear.linear_address.toNat) :
    (Machine.Platform.translate linear .Memory_Write pf).run m =
      (.error (.externalFailure "linux-user: address outside the lower canonical range"), m) := by
  let available := BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize
  have positive : 0 < available := Nat.sub_pos_of_lt (Nat.mod_lt _ (by decide))
  have length : ¬ (8 > available + BackingStore.pageSize) := by
    change ¬ (8 > available + 4096)
    omega
  have whole : 2 ^ 47 < linear.linear_address.toNat + 8 := by omega
  have first : 2 ^ 47 < linear.linear_address.toNat + available := by omega
  by_cases fits : 8 ≤ available <;>
    dsimp only [available] at length fits first <;>
    simp [Machine.Platform.translate, SpecMRun.run_bind, Platform.Fetch.run_get, hmode, supervisor,
      shadow, user, width, length, fits, Machine.Platform.fragment,
      whole, first] <;> rfl

theorem translate_write_neg_four (m : KernelState) (hmode : Machine.Platform.supported m = true)
    (linear : X86.Helpers.Address_Translation) (pf : Bool)
    (user : linear.translation_cpl = 3) (supervisor : linear.is_implicit_supervisor_mode_access = false)
    (shadow : linear.is_shadow_stack_access = false) (width : linear.num_bytes = 8)
    (addr : linear.linear_address.toNat = (-4 : BitVec 64).toNat) :
    (Machine.Platform.translate linear .Memory_Write pf).run m =
      (.error (.externalFailure "linux-user: address outside the lower canonical range"), m) :=
  translate_write_high m hmode linear pf user supervisor shadow width (by rw [addr]; decide)

end LinuxUserProofs.Platform.Translation
