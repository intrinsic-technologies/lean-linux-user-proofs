import LinuxUser.Machine.Profile
import LinuxUserProofs.Memory
import X86.Helpers.Check_Debug_Traps
import X86.Helpers.Get_Instruction_Breakpoint_Match
import LinuxUserProofs.SpecMRun
import LinuxUserProofs.Platform.Fetch

open _root_.LinuxUser

namespace LinuxUserProofs

abbrev attemptBindings (p : _root_.LinuxUser.Machine.Platform) (tsc : BitVec 64) :
    X86.Machine.Bindings :=
  { p.bindings with timestamp := fun {_} => ⟨pure tsc⟩ }

end LinuxUserProofs

namespace LinuxUserProofs.Platform.Profile

attribute [scoped instance] X86.Machine.Bindings.cpuidBinding X86.Machine.Bindings.numerical
  X86.Machine.Bindings.remainderReduction X86.Machine.Bindings.fxsave
  X86.Machine.Bindings.compareMemory X86.Machine.Bindings.stackReturn
  X86.Machine.Bindings.memoryType X86.Machine.Bindings.cacheControlBinding
  X86.Machine.Bindings.invalidateAllTranslations X86.Machine.Bindings.msrReadAllowedFallback
  X86.Machine.Bindings.msrWriteAllowedFallback X86.Machine.Bindings.msrReadFallback
  X86.Machine.Bindings.msrWriteBehaviorFallback X86.Machine.Bindings.msrCommitFallback
  X86.Machine.Bindings.invalidateTranslations X86.Machine.Bindings.cacheInvalidate
  X86.Machine.Bindings.cacheFlush X86.Machine.Bindings.cacheWriteback X86.Machine.Bindings.prefetch
  X86.Machine.Bindings.stringStride X86.Machine.Bindings.timestamp X86.Machine.Bindings.daz16
  X86.Machine.Bindings.ftz16 X86.Machine.Bindings.portRead X86.Machine.Bindings.portWrite

open X86 X86.Runtime X86.Helpers

open LinuxUserProofs.Platform.Fetch

@[reducible]
def bindings (tsc : BitVec 64) : X86.Machine.Bindings :=
  attemptBindings _root_.LinuxUser.Machine.Profile.platform tsc

variable (tsc : BitVec 64)

def validState {σ : Type} (state : X86.State σ) : Bool :=
  _root_.LinuxUser.Machine.Profile.validSegments
    (_root_.LinuxUser.Machine.ThreadContext.capture state)

def codeSegment : Segment :=
  { _root_.LinuxUser.Machine.Profile.processorSeed.CS with is_64bit_mode_data_segment := false }

theorem processor_cpuid :
    _root_.LinuxUser.Machine.Profile.processor.cpuid = _root_.LinuxUser.Machine.Profile.cpuid :=
  by
  unfold _root_.LinuxUser.Machine.Profile.processor X86.Machine.Processor.initialize
    X86.Machine.Processor.readGeometry
  with_unfolding_all rfl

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
  simp [Segment_Descriptor.S.partial, X86Proofs.readSlice_ofValue, Segment_Descriptor.S]
  rfl

private theorem descriptor_code (value : Bits 64) :
    Segment_Descriptor.Code.partial (InitializedBits.ofValue value) =
      (.ok (Segment_Descriptor.Code value) : Except (Error Empty) Bit) :=
  by
  simp [Segment_Descriptor.Code.partial, X86Proofs.readSlice_ofValue, Segment_Descriptor.Code]
  rfl

private theorem descriptor_l_run {σ : Type} (state : X86.State σ) (value : Bits 64) :
    (Segment_Descriptor.L.partial (InitializedBits.ofValue value) :
            SpecM Exception (X86.State σ) Bit).run
        state =
      (.ok (Segment_Descriptor.L value), state) :=
  by
  simp [Segment_Descriptor.L.partial, X86Proofs.readSlice_ofValue, Segment_Descriptor.L,
    ExceptT.run]
  rfl

private theorem descriptor_d_run {σ : Type} (state : X86.State σ) (value : Bits 64) :
    (Segment_Descriptor.D.partial (InitializedBits.ofValue value) :
            SpecM Exception (X86.State σ) Bit).run
        state =
      (.ok (Segment_Descriptor.D value), state) :=
  by
  simp [Segment_Descriptor.D.partial, X86Proofs.readSlice_ofValue, Segment_Descriptor.D,
    ExceptT.run]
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
  rw [X86Proofs.accelerated_eq_self]
  unfold Is_64Bit_Code_Segment.source
  rw [descriptor]
  simp [LinuxUserProofs.SpecMRun.run_bind, Fetch.run_get, Fetch.run_lift,
    Fetch.run_map, isCode, lma, descriptor_l_run, descriptor_d_run, long, default32,
    Except.mapError, Except.map, strictAnd, HAnd.hAnd, AndOp.and]

private theorem read_value64 (value : Bits 64) :
    ((InitializedBits.ofValue value).read : Except (Error Empty) (Bits 64)) = .ok value :=
  by
  simp [X86Proofs.read_ofValue]
  rfl

theorem valid_code_mode {σ : Type} (state : X86.State σ) (valid : validState state = true)
    (lma : state.IA32_EFER.LMA = 1) :
    (Is_64Bit_Code_Segment (state.CS)).run state = (.ok true, state) :=
  by
  simp only [validState, _root_.LinuxUser.Machine.Profile.validSegments,
    _root_.LinuxUser.Machine.ThreadContext.capture, Bool.and_eq_true] at valid
  have code := valid.1.2
  let segment := state.CS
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

theorem valid_code_metadata {σ : Type} (state : X86.State σ) (valid : validState state = true) :
    let segment := state.CS
    segment.is_code = some true ∧
      segment.is_stack = some false ∧ segment.is_64bit_mode_data_segment = some false :=
  by
  simp only [validState, _root_.LinuxUser.Machine.Profile.validSegments,
    _root_.LinuxUser.Machine.ThreadContext.capture, Bool.and_eq_true, and_assoc] at valid
  have segment := valid.1
  simp only [_root_.LinuxUser.Machine.Profile.validSegment, Bool.and_eq_true, beq_iff_eq] at segment
  exact ⟨segment.1.1.2, segment.1.2, segment.2⟩

theorem valid_data_metadata {σ : Type} (state : X86.State σ) (valid : validState state = true)
    (segment : Segment) (member : segment ∈ [state.DS, state.ES]) :
    segment.is_code = some false ∧
      segment.is_stack = some false ∧ segment.is_64bit_mode_data_segment = some false :=
  by
  simp only [validState, _root_.LinuxUser.Machine.Profile.validSegments,
    _root_.LinuxUser.Machine.ThreadContext.capture, Bool.and_eq_true, and_assoc] at valid
  have metadata := List.all_eq_true.mp valid.2.2.1 segment member
  simp only [_root_.LinuxUser.Machine.Profile.validSegment, Bool.and_eq_true,
    beq_iff_eq] at metadata
  exact ⟨metadata.1.1.2, metadata.1.2, metadata.2⟩

theorem valid_null_code {σ : Type} (state : X86.State σ) (valid : validState state = true) :
    Null_Segment (state.CS) = Null_Segment codeSegment :=
  by
  obtain ⟨code, stack, long⟩ := valid_code_metadata state valid
  unfold Null_Segment
  rw [code, stack, long]
  rfl

end LinuxUserProofs.Platform.Profile
