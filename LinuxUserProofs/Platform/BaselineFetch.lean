import LinuxUserProofs.Platform.Profile

open _root_.LinuxUser

open LinuxUserProofs.Platform.Profile

namespace LinuxUserProofs.Platform.BaselineFetch

open X86 X86.Runtime X86.Helpers

open LinuxUserProofs.Platform.Fetch

private theorem cpuid0 {σ : Type} (state : X86.State σ) :
    (@Get_CPUID_Value σ (X86.Machine.Bindings.Cpuid.ofQuery _root_.LinuxUser.Machine.Profile.cpuid)
            0 0).run
        state =
      (.ok (0x14, 0x756e6547, 0x6c65746e, 0x49656e69), state) :=
  by
  unfold Get_CPUID_Value X86.Machine.Bindings.Cpuid.ofQuery
  with_unfolding_all rfl

private theorem cpuid7_0 {σ : Type} (state : X86.State σ) :
    (@Get_CPUID_Value σ (X86.Machine.Bindings.Cpuid.ofQuery _root_.LinuxUser.Machine.Profile.cpuid)
            7 0).run
        state =
      (.ok (2, 0, 0, 0), state) :=
  by
  unfold Get_CPUID_Value X86.Machine.Bindings.Cpuid.ofQuery
  with_unfolding_all rfl

private theorem cpuid7_1 {σ : Type} (state : X86.State σ) :
    (@Get_CPUID_Value σ (X86.Machine.Bindings.Cpuid.ofQuery _root_.LinuxUser.Machine.Profile.cpuid)
            7 1).run
        state =
      (.ok (0, 0, 0, 0), state) :=
  by
  unfold Get_CPUID_Value X86.Machine.Bindings.Cpuid.ofQuery
  with_unfolding_all rfl

private theorem feature7_false {σ : Type} (state : X86.State σ) (bit : Bits 5) :
    letI := X86.Machine.Bindings.Cpuid.ofQuery (σ := σ) _root_.LinuxUser.Machine.Profile.cpuid
    (liftNoSourceException (exception := Exception) (Read_CPUID_Feature ⟨7, 1, 0, bit⟩)).run state =
      (.ok false, state) :=
  by
  unfold Read_CPUID_Feature CPUID_Leaf_Available
  simp [LinuxUserProofs.SpecMRun.run_bind, Except.mapError, run_lift_no_exception,
    Decode_CPUID_Feature]
  have h0 := cpuid0 state
  change
    (@Get_CPUID_Value σ (X86.Machine.Bindings.Cpuid.ofQuery _root_.LinuxUser.Machine.Profile.cpuid)
            (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)).run
        state =
      _ at h0
  rw [h0]
  have h70 := cpuid7_0 state
  change
    (@Get_CPUID_Value σ (X86.Machine.Bindings.Cpuid.ofQuery _root_.LinuxUser.Machine.Profile.cpuid)
            (BitVec.ofNat 32 7) (BitVec.ofNat 32 0)).run
        state =
      _ at h70
  have h71 := cpuid7_1 state
  change
    (@Get_CPUID_Value σ (X86.Machine.Bindings.Cpuid.ofQuery _root_.LinuxUser.Machine.Profile.cpuid)
            (BitVec.ofNat 32 7) (BitVec.ofNat 32 1)).run
        state =
      _ at h71
  simp [run_map, Except.map, h70, h71]

theorem lam_false (tsc : BitVec 64) {σ : Type} (state : X86.State σ) :
    letI := Profile.bindings tsc
    CPUID_LAM.run state = (.ok false, state) :=
  by
  unfold X86.Machine.Bindings.cpuidBinding X86.Machine.Processor.cpuidBinding
  change
    (@CPUID_LAM σ
            (X86.Machine.Bindings.Cpuid.ofQuery
              (_root_.LinuxUser.Machine.Profile.processor.cpuid))).run
        state =
      _
  rw [LinuxUserProofs.Platform.Profile.processor_cpuid]
  exact feature7_false state 26

theorem lass_false (tsc : BitVec 64) {σ : Type} (state : X86.State σ) :
    letI := Profile.bindings tsc
    CPUID_LASS.run state = (.ok false, state) :=
  by
  unfold X86.Machine.Bindings.cpuidBinding X86.Machine.Processor.cpuidBinding
  change
    (@CPUID_LASS σ
            (X86.Machine.Bindings.Cpuid.ofQuery
              (_root_.LinuxUser.Machine.Profile.processor.cpuid))).run
        state =
      _
  rw [LinuxUserProofs.Platform.Profile.processor_cpuid]
  exact feature7_false state 6

def nullCode : Segment :=
  (Null_Segment LinuxUserProofs.Platform.Profile.codeSegment).toOption.get (by rfl)

theorem linear_path_segment_of_features {usesBase : Bool} {σ : Type} [Get_CPUID_Value.Binding σ]
    [Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment] (state : X86.State σ)
    (logical : Address_Translation) (ip : Bits 64) (dataSegment : Segment) (codeFlag : Bool)
    (system : Is_System_Segment dataSegment = .ok false)
    (long : dataSegment.is_64bit_mode_data_segment = some usesBase)
    (base : Get_Segment_Base dataSegment = .ok 0) (isCode : dataSegment.is_code = some codeFlag)
    (null : Is_Null_Segment_Selector dataSegment.selector = .ok true)
    (userAddress : ip.toNat < LinuxUserProofs.Memory.userLimit)
    (mode : (Is_64Bit_Code_Segment state.CS).run state = (.ok true, state))
    (ac : state.RFLAGS.AC = 0) (pg : state.CR0.PG = 1) (pae : state.CR4.PAE = 1)
    (lme : state.IA32_EFER.LME = 1) (la57 : state.CR4.LA57 = 0)
    (segment : logical.segment = dataSegment) (address : logical.offset = ip)
    (size : logical.num_bytes = 1) (lam : CPUID_LAM.run state = (.ok false, state))
    (lass : CPUID_LASS.run state = (.ok false, state)) :
    (Translate_Logical_To_Linear logical .Normal_Alignment state.CS true).run state =
      (.ok { logical with linear_address := ip, is_implicit_supervisor_mode_access := false },
        state) :=
  by
  apply logical_linear_initialized state logical state.CS ip codeFlag
  · rw [segment, address]
    exact compute_linear_zero_base state dataSegment state.CS _ mode system long base
  · rw [segment]; exact system
  · exact alignment_disabled state ac
  · rw [segment]; exact isCode
  · exact mode
  · rw [segment]; exact null
  · rw [size]
    exact paging_canonical8 state _ pg pae lme la57 lam (canonical_user _ userAddress) true
  · exact lass_disabled state _ lass

theorem logical_addresses_segment_of_features {usesBase : Bool} {σ : Type}
    [Get_CPUID_Value.Binding σ] [Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment]
    (state : X86.State σ) (ip : Bits 64) (dataSegment : Segment) (codeFlag : Bool)
    (system : Is_System_Segment dataSegment = .ok false)
    (long : dataSegment.is_64bit_mode_data_segment = some usesBase)
    (base : Get_Segment_Base dataSegment = .ok 0) (isCode : dataSegment.is_code = some codeFlag)
    (null : Is_Null_Segment_Selector dataSegment.selector = .ok true)
    (userAddress : ip.toNat < LinuxUserProofs.Memory.userLimit)
    (lme : state.IA32_EFER.LME = 1) (ac : state.RFLAGS.AC = 0) (cr0 : state.CR0 = 0x80050033)
    (cr4 : state.CR4 = 0x10620) (cpl : state.CPL = 3)
    (mode :
      let after := ((Create_Logical_Address dataSegment ip 8).run state).2
      (Is_64Bit_Code_Segment after.CS).run after = (.ok true, after))
    (lam : ∀ queryState : X86.State σ, CPUID_LAM.run queryState = (.ok false, queryState))
    (lass : ∀ queryState : X86.State σ, CPUID_LASS.run queryState = (.ok false, queryState)) :
    let after := ((Create_Logical_Address dataSegment ip 8).run state).2
    let logical := ((Create_Logical_Address dataSegment ip 8).run state).1.toOption.getD default
    let linear := { logical with linear_address := ip, is_implicit_supervisor_mode_access := false }
    (Create_Logical_Address dataSegment ip 8).run state = (.ok logical, after) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment after.CS true).run after =
          (.ok linear, after) ∧
        linear.num_bytes = 1 ∧ linear.translation_cpl = 3 ∧ linear.is_shadow_stack_access = false :=
  by
  let after := ((Create_Logical_Address dataSegment ip 8).run state).2
  have afterEq :
    after =
      { state with oracle := { state.oracle with position := state.oracle.position + 464 } } :=
    creation_state state dataSegment ip
  have fields := creation_fields state dataSegment ip
  cases created : ((Create_Logical_Address dataSegment ip 8).run state).1 with
  | error error => simp only [created] at fields
  | ok logical =>
    simp only [created] at fields
    rcases fields with ⟨segment, address, size, user, implicitAccess, shadow⟩
    let linear := { logical with linear_address := ip, is_implicit_supervisor_mode_access := false }
    have afterAc : after.RFLAGS.AC = 0 := by rw [afterEq]; exact ac
    have afterCr0 : after.CR0 = 0x80050033 := by rw [afterEq]; exact cr0
    have afterCr4 : after.CR4 = 0x10620 := by rw [afterEq]; exact cr4
    have pg : after.CR0.PG = 1 := by rw [afterCr0]; rfl
    have pae : after.CR4.PAE = 1 := by rw [afterCr4]; rfl
    have la57 : after.CR4.LA57 = 0 := by rw [afterCr4]; rfl
    have translated :
      (Translate_Logical_To_Linear logical .Normal_Alignment after.CS true).run after =
        (.ok linear, after) :=
      linear_path_segment_of_features after logical ip dataSegment codeFlag system long base isCode
        null userAddress mode afterAc pg pae (by rw [afterEq]; exact lme) la57 segment address size
        (lam after) (lass after)
    dsimp only
    simp only [Except.toOption, Option.getD]
    exact ⟨Prod.ext created rfl, translated, size, user.trans cpl, shadow⟩

end LinuxUserProofs.Platform.BaselineFetch
