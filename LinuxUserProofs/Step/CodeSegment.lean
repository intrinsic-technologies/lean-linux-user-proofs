import X86Proofs.Core.Mode
import LinuxUser
import LinuxUser.Machine.Profile

namespace LinuxUserProofs

open X86 X86.Runtime X86.Helpers X86Proofs
open LinuxUser

private theorem run_bind {ε σ α β : Type} (m : Runtime.SpecM ε σ α) (f : α → Runtime.SpecM ε σ β) (s : σ) :
    (m >>= f).run s =
      match m.run s with
      | (.ok a, s') => (f a).run s'
      | (.error e, s') => (.error e, s') :=
  by
  show (ExceptT.bindCont f =<< m) s = _
  simp only [ExceptT.run]
  show
    (do
          let r ← m;
          ExceptT.bindCont f r : StateM σ _)
        s =
      _
  rcases h : m s with ⟨r, s'⟩
  cases r <;> simp [bind, StateT.bind, h, ExceptT.bindCont, pure, StateT.pure]

private theorem run_get {ε σ : Type} (s : σ) : (get : SpecM ε σ σ).run s = (.ok s, s) :=
  rfl

private theorem run_lift {ε σ α : Type} (s : σ) (a : Except (Error Empty) α) :
    (liftM a : SpecM ε σ α).run s = (a.mapError Error.widen, s) :=
  rfl

private theorem run_map {ε σ α β : Type} (f : α → β) (m : SpecM ε σ α) (s : σ) :
    (f <$> m).run s = ((m.run s).1.map f, (m.run s).2) :=
  by
  rcases h : m.run s with ⟨r, s'⟩
  change m s = _ at h
  cases r <;>
    simp [ExceptT.run, Functor.map, ExceptT.map, ExceptT.mk, bind, StateT.bind, pure, StateT.pure,
      Except.map, h]

private theorem initialized64 (bits : InitializedBits 64)
    (initialized : (bits.read : Except (Error Empty) (Bits 64)).isOk = true) :
    ∃ value, bits = InitializedBits.ofValue value :=
  by
  rcases bits with ⟨value, mask⟩
  by_cases zero : mask = 0
  · subst mask
    exact ⟨value, rfl⟩
  · simp [InitializedBits.read, Runtime.assert] at initialized
    split at initialized
    · rename_i same
      exact (zero same).elim
    · change false = true at initialized
      cases initialized

private theorem descriptor_s (value : Bits 64) :
    Segment_Descriptor.S.partial (InitializedBits.ofValue value) =
      (.ok (Segment_Descriptor.S value) : Except (Error Empty) Bit) :=
  by
  simp [Segment_Descriptor.S.partial, readSlice_ofValue, Segment_Descriptor.S]
  rfl

private theorem descriptor_code (value : Bits 64) :
    Segment_Descriptor.Code.partial (InitializedBits.ofValue value) =
      (.ok (Segment_Descriptor.Code value) : Except (Error Empty) Bit) :=
  by
  simp [Segment_Descriptor.Code.partial, readSlice_ofValue, Segment_Descriptor.Code]
  rfl

private theorem descriptor_l_run {σ : Type} (state : X86.State σ) (value : Bits 64) :
    (Segment_Descriptor.L.partial (InitializedBits.ofValue value) :
            SpecM Exception (X86.State σ) Bit).run
        state =
      (.ok (Segment_Descriptor.L value), state) :=
  by
  simp [Segment_Descriptor.L.partial, readSlice_ofValue, Segment_Descriptor.L, ExceptT.run]
  rfl

private theorem descriptor_d_run {σ : Type} (state : X86.State σ) (value : Bits 64) :
    (Segment_Descriptor.D.partial (InitializedBits.ofValue value) :
            SpecM Exception (X86.State σ) Bit).run
        state =
      (.ok (Segment_Descriptor.D value), state) :=
  by
  simp [Segment_Descriptor.D.partial, readSlice_ofValue, Segment_Descriptor.D, ExceptT.run]
  rfl

private theorem descriptor_mode {σ : Type} (state : X86.State σ) (segment : Segment)
    (value : Bits 64) (lma : state.IA32_EFER.LMA = 1)
    (descriptor : segment.descriptor = InitializedBits.ofValue value)
    (system : Segment_Descriptor.S value = 1) (code : Segment_Descriptor.Code value = 1)
    (long : Segment_Descriptor.L value = 1) (default32 : Segment_Descriptor.D value = 0) :
    (Is_64Bit_Code_Segment segment).run state = (.ok true, state) :=
  by
  have isCode : Is_Code_Segment segment = .ok true :=
    by
    unfold Is_Code_Segment
    rw [descriptor]
    simp [descriptor_s, descriptor_code, system, code, strictAnd, HAnd.hAnd, AndOp.and]
    rfl
  unfold Is_64Bit_Code_Segment
  rw [accelerated_eq_self]
  unfold Is_64Bit_Code_Segment.source
  rw [descriptor]
  simp [run_bind, run_get, run_lift,
    run_map, isCode, lma, descriptor_l_run, descriptor_d_run, long, default32,
    Except.mapError, Except.map, strictAnd, HAnd.hAnd, AndOp.and]

private theorem read_value64 (value : Bits 64) :
    ((InitializedBits.ofValue value).read : Except (Error Empty) (Bits 64)) = .ok value :=
  by
  simp [read_ofValue]
  rfl

private theorem valid_code_mode {σ : Type} (state : X86.State σ) (context : LinuxUser.Machine.ThreadContext)
    (valid : LinuxUser.Machine.Profile.validSegments context = true)
    (lma : state.IA32_EFER.LMA = 1) :
    (Is_64Bit_Code_Segment context.CS).run state = (.ok true, state) :=
  by
  simp only [LinuxUser.Machine.Profile.validSegments,
    Bool.and_eq_true] at valid
  have code := valid.1.2
  let segment := context.CS
  have initialized : (segment.descriptor.read : Except (Error Empty) (Bits 64)).isOk = true := by
    cases read : (segment.descriptor.read : Except (Error Empty) (Bits 64)) with
    | ok value => rfl
    | error
      error =>
      change
        ((segment.descriptor.read : Except (Error Empty) (Bits 64)).toOption.any _) = true at code
      rw [read] at code
      cases code
  obtain ⟨value, descriptor⟩ := initialized64 segment.descriptor initialized
  change ((segment.descriptor.read : Except (Error Empty) (Bits 64)).toOption.any _) = true at code
  rw [descriptor, read_value64] at code
  simp only [Except.toOption, Option.any_some, Bool.and_eq_true, beq_iff_eq] at code
  exact
    descriptor_mode state segment value lma descriptor code.1.1.1.1.1 code.1.1.1.1.2 code.1.2 code.2

private theorem valid_code_metadata (context : LinuxUser.Machine.ThreadContext)
    (valid : LinuxUser.Machine.Profile.validSegments context = true) :
    let segment := context.CS
    segment.is_code = some true ∧
      segment.is_stack = some false ∧ segment.is_64bit_mode_data_segment = some false :=
  by
  simp only [LinuxUser.Machine.Profile.validSegments,
    Bool.and_eq_true, and_assoc] at valid
  have segment := valid.1
  simp only [LinuxUser.Machine.Profile.validSegment, Bool.and_eq_true, beq_iff_eq] at segment
  exact ⟨segment.1.1.2, segment.1.2, segment.2⟩

private theorem valid_code_linear {σ : Type} (state : X86.State σ) (offset : Bits 64)
    (context : LinuxUser.Machine.ThreadContext)
    (valid : LinuxUser.Machine.Profile.validSegments context = true) (lma : state.IA32_EFER.LMA = 1) :
    (Compute_Linear_Address context.CS offset context.CS).run state = (.ok offset, state) :=
  by
  let segment := context.CS
  have mode := valid_code_mode state context valid lma
  have long := (valid_code_metadata context valid).2.2
  have metadata : LinuxUser.Machine.Profile.validSegment segment true false false = true :=
    by
    simp only [LinuxUser.Machine.Profile.validSegments,
      Bool.and_eq_true, and_assoc] at valid
    exact valid.1
  simp only [LinuxUser.Machine.Profile.validSegment, Bool.and_eq_true,
    beq_iff_eq] at metadata
  obtain ⟨value, descriptor⟩ := initialized64 segment.descriptor metadata.1.1.1.1.1
  simp only [LinuxUser.Machine.Profile.validSegments,
    Bool.and_eq_true] at valid
  have code := valid.1.2
  change ((segment.descriptor.read : Except (Error Empty) (Bits 64)).toOption.any _) = true at code
  rw [descriptor, read_value64] at code
  simp only [Except.toOption, Option.any_some, Bool.and_eq_true, beq_iff_eq] at code
  have system : Is_System_Segment segment = .ok false :=
    by
    unfold Is_System_Segment
    rw [descriptor]
    simp only [descriptor_s, code.1.1.1.1.1]
    cases present : segment.descriptor_valid with
    | none =>
      have initialized : segment.descriptor_valid.isSome = true := metadata.1.1.1.2
      rw [present] at initialized
      cases initialized
    | some value =>
      simp [Runtime.readInitialized, strictAnd, HAnd.hAnd, AndOp.and]
      rfl
  unfold Compute_Linear_Address
  change Is_System_Segment context.CS = .ok false at system
  simp [run_bind, mode, run_lift, system,
    Except.mapError, Runtime.readInitialized, long, strictOr, HOr.hOr, OrOp.or]

theorem flatCode64_of_validSegments (context : LinuxUser.Machine.ThreadContext)
    (valid : LinuxUser.Machine.Profile.validSegments context = true) : FlatCode64 context.CS :=
  ⟨fun state lma => valid_code_mode state context valid lma,
    fun state offset lma => valid_code_linear state offset context valid lma⟩

end LinuxUserProofs
