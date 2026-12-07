import X86.Helpers.Mem_Fetch
import X86Proofs.Core.Oracle
import X86Proofs.Core.Runtime
import LinuxUserProofs.SpecMRun

namespace LinuxUserProofs.Platform.Fetch

open X86 X86.Runtime X86.Helpers

theorem run_get {ε σ : Type} (s : σ) : (get : SpecM ε σ σ).run s = (.ok s, s) :=
  rfl

theorem run_pure {ε σ α : Type} (s : σ) (a : α) : (pure a : SpecM ε σ α).run s = (.ok a, s) :=
  rfl

theorem run_lift {ε σ α : Type} (s : σ) (a : Except (Error Empty) α) :
    (liftM a : SpecM ε σ α).run s = (a.mapError Error.widen, s) :=
  rfl

theorem except_pure {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a :=
  rfl

theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a :=
  rfl

theorem run_map {ε σ α β : Type} (f : α → β) (m : SpecM ε σ α) (s : σ) :
    (f <$> m).run s = ((m.run s).1.map f, (m.run s).2) :=
  by
  rcases h : m.run s with ⟨r, s'⟩
  change m s = _ at h
  cases r <;>
    simp [ExceptT.run, Functor.map, ExceptT.map, ExceptT.mk, bind, StateT.bind, pure, StateT.pure,
      Except.map, h]

theorem compute_linear_zero_base {σ : Type} {usesBase : Bool} (state : X86.State σ)
    (segment code : Segment) (ip : Bits 64)
    (mode : (Is_64Bit_Code_Segment code).run state = (.ok true, state))
    (system : Is_System_Segment segment = .ok false)
    (long : segment.is_64bit_mode_data_segment = some usesBase)
    (base : Get_Segment_Base segment = .ok 0) :
    (Compute_Linear_Address segment ip code).run state = (.ok ip, state) :=
  by
  unfold Compute_Linear_Address
  cases usesBase <;>
    simp [run_map, Except.map, LinuxUserProofs.SpecMRun.run_bind, mode, run_lift,
      system, Except.mapError, readInitialized, long, strictOr, HOr.hOr, OrOp.or, base]
  rfl

theorem run_unspecified {ε σ : Type} (state : X86.State σ) (size : Int) (nonnegative : 0 ≤ size) :
    (UNSPECIFIED (exception := ε) (size := size)).run state =
      (.ok (state.oracle.take size.toNat).1,
        { state with oracle := (state.oracle.take size.toNat).2 }) :=
  by simp only [X86Proofs.unspecified_run, nonnegative, ite_true]

theorem creation_state {σ : Type} (state : X86.State σ) (segment : Segment) (ip : Bits 64) :
    ((Create_Logical_Address segment ip 8).run state).2 =
      { state with oracle := { state.oracle with position := state.oracle.position + 464 } } :=
  by
  unfold Create_Logical_Address Create_Translation
  simp [Std.Integer.Positive_Divide, Std.Integer.Positive_Remainder, Runtime.Positive_Divide,
    Runtime.Positive_Remainder, Runtime.assert, LinuxUserProofs.SpecMRun.run_bind,
    run_get, run_map, Except.map, run_unspecified]
  simp [X86Proofs.oracleTake_snd, X86Proofs.oracleSkip, Nat.add_assoc]

theorem creation_fields {σ : Type} (state : X86.State σ) (segment : Segment) (ip : Bits 64) :
    match ((Create_Logical_Address segment ip 8).run state).1 with
    | .ok logical =>
      logical.segment = segment ∧
        logical.offset = ip ∧
          logical.num_bytes = 1 ∧
            logical.translation_cpl = state.CPL ∧
              logical.is_implicit_supervisor_mode_access = false ∧
                logical.is_shadow_stack_access = false
    | .error _ => False :=
  by
  unfold Create_Logical_Address Create_Translation
  simp [Std.Integer.Positive_Divide, Std.Integer.Positive_Remainder, Runtime.Positive_Divide,
    Runtime.Positive_Remainder, Runtime.assert, LinuxUserProofs.SpecMRun.run_bind,
    run_get, run_map, Except.map, run_unspecified]

theorem logical_linear_initialized {σ : Type} [Get_CPUID_Value.Binding σ]
    [Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment]
    (state : X86.State σ) (logical : Address_Translation) (code : Segment) (ip : Bits 64) (codeFlag
      : Bool)
    (compute : (Compute_Linear_Address logical.segment logical.offset code).run state = (.ok ip,
      state))
    (system : Is_System_Segment logical.segment = .ok false)
    (alignment : Is_Alignment_Checking_Enabled.run state = (.ok false, state))
    (isCode : logical.segment.is_code = some codeFlag)
    (mode : (Is_64Bit_Code_Segment code).run state = (.ok true, state))
    (null : Is_Null_Segment_Selector logical.segment.selector = .ok true) {fetch : Bool}
    (canonical : (Is_Canonical_Wrt_Paging_Mode ip (logical.num_bytes * 8) fetch).run state = (.ok
      true, state))
    (lass : (Check_LASS_Violation {logical with linear_address := ip,
                                                is_implicit_supervisor_mode_access := false}).run
                                                  state = (.ok (), state)) :
    (Translate_Logical_To_Linear logical .Normal_Alignment code fetch).run state =
      (.ok {logical with linear_address := ip, is_implicit_supervisor_mode_access := false}, state)
        := by
  unfold Translate_Logical_To_Linear
  cases codeFlag <;> simp [LinuxUserProofs.SpecMRun.run_bind, run_lift, run_map,
    Except.map,
    Except.mapError, compute, system, alignment, isCode, mode, null,
    canonical, lass, readInitialized, strictAnd, HAnd.hAnd, AndOp.and,
    strictOr, HOr.hOr, OrOp.or]

theorem canonical48 (address : Bits 64) (sign : address.extractLsb' 47 1 = 0)
    (high : address.extractLsb' 48 16 = 0) : Is_Canonical_Wrt_Position address 48 = .ok true :=
  by
  simp [Is_Canonical_Wrt_Position, X86Proofs.requireSliceLow_bitVec_eq_pure,
    X86Proofs.requireSliceInclusive_bitVec_eq_pure, sign, high, Std.Bits.Is_Zero]
  rfl

theorem paging_canonical8 {σ : Type} [Get_CPUID_Value.Binding σ] (state : X86.State σ)
    (address : Bits 64) (pg : state.CR0.PG = 1) (pae : state.CR4.PAE = 1)
    (lme : state.IA32_EFER.LME = 1) (la57 : state.CR4.LA57 = 0)
    (lam : CPUID_LAM.run state = (.ok false, state))
    (canonical : Is_Canonical_Wrt_Position address 48 = .ok true) (ignoreLAM : Bool := false) :
    (Is_Canonical_Wrt_Paging_Mode address 8 ignoreLAM).run state = (.ok true, state) :=
  by
  have pgRead : (CR0.PG : SpecM Exception (X86.State σ) _).run state = (.ok state.CR0.PG, state) :=
    by rfl
  have paeRead :
    (CR4.PAE : SpecM Exception (X86.State σ) _).run state = (.ok state.CR4.PAE, state) := by rfl
  have la57Read :
    (CR4.LA57 : SpecM Exception (X86.State σ) _).run state = (.ok state.CR4.LA57, state) := by rfl
  unfold Is_Canonical_Wrt_Paging_Mode
  simp [LinuxUserProofs.SpecMRun.run_bind, run_get, run_lift, run_map, Except.map,
    Except.mapError, pgRead, paeRead, la57Read, pg, pae, lme, la57, lam, canonical, strictAnd,
    HAnd.hAnd, AndOp.and, Runtime.assert, Std.Bits.Add_int, Std.Bits.Subtract_int,
    Std.Bits.From_Integer, Runtime.From_Integer, Std.Integer.Positive_Divide,
    Runtime.Positive_Divide, except_pure, except_bind_ok, BitVec.add_sub_cancel]

theorem lass_disabled {σ : Type} [Get_CPUID_Value.Binding σ] (state : X86.State σ)
    (linear : Address_Translation) (lass : CPUID_LASS.run state = (.ok false, state)) :
    (Check_LASS_Violation linear).run state = (.ok (), state) :=
  by
  have lassRead :
    (CR4.LASS : SpecM Exception (X86.State σ) _).run state = (.ok state.CR4.LASS, state) := by rfl
  unfold Check_LASS_Violation
  simp [LinuxUserProofs.SpecMRun.run_bind, run_get, run_map, Except.map, lassRead,
    lass, strictOr, HOr.hOr, OrOp.or]

theorem run_lift_no_exception {ε σ α : Type} (m : SpecM Empty σ α) (s : σ) :
    (liftNoSourceException (exception := ε) m).run s =
      ((m.run s).1.mapError Error.widen, (m.run s).2) :=
  by
  rcases h : m.run s with ⟨r, s'⟩
  change m s = _ at h
  cases r <;>
    simp [liftNoSourceException, ExceptT.adapt, ExceptT.run, ExceptT.mk, Functor.map, StateT.map, h,
      Except.mapError]

theorem canonical_user (address : Bits 64) (bound : address.toNat < 2 ^ 47) :
    Is_Canonical_Wrt_Position address 48 = .ok true :=
  by
  have low : address.toNat < 2 ^ 47 := bound
  have high : address.toNat < 2 ^ 48 :=
    by
    change address.toNat < 281474976710656
    change address.toNat < 140737488355328 at low
    omega
  apply canonical48
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt low]
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt high]

theorem alignment_disabled {σ : Type} (state : X86.State σ) (ac : state.RFLAGS.AC = 0) :
    Is_Alignment_Checking_Enabled.run state = (.ok false, state) :=
  by
  have amRead : (CR0.AM : SpecM Exception (X86.State σ) _).run state = (.ok state.CR0.AM, state) :=
    by rfl
  have acRead :
    (RFLAGS.AC : SpecM Exception (X86.State σ) _).run state = (.ok state.RFLAGS.AC, state) := by rfl
  unfold Is_Alignment_Checking_Enabled
  simp [LinuxUserProofs.SpecMRun.run_bind, run_get, run_map, Except.map, amRead,
    acRead, ac, strictAnd, HAnd.hAnd, AndOp.and]

end LinuxUserProofs.Platform.Fetch
