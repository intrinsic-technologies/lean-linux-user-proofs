import X86Proofs.Step.StringModel
import X86Proofs.Program.ReadWrite.RepString
import LinuxUserProofs.Step.DataModel
import LinuxUserProofs.Step.Effect

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

theorem valid_es_flags {σ : Type} (state : X86.State σ) (valid : Profile.validState state = true) :
    state.ES.is_code.isSome ∧ state.ES.is_64bit_mode_data_segment.isSome := by
  have hes := Profile.valid_data_metadata _ valid _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [hes.1, hes.2.2, Option.isSome_some, and_self]

theorem userModeReady_withRepeat {s : KernelState} (h : Translation.UserModeReady s) (b : Bool) :
    Translation.UserModeReady { s with Repeat_String_Operation := b } :=
  ⟨h.valid, h.lma, h.lme, h.ac, h.cr0, h.cr4, h.cpl, h.control, h.supported⟩

theorem stringModel (tsc : BitVec 64) (pageFaultPresent : Bool) :
    @StringModel KernelData _ (Profile.bindings tsc)
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      ⟨LinuxUser.Machine.Platform.deliver⟩ (memoryModel tsc pageFaultPresent) :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  { modelReady_es := fun h => valid_es_flags _ h.valid
    modelReady_repeat := fun b h => userModeReady_withRepeat h b }

theorem unitStringStride (tsc : BitVec 64) :
    Prelude.UnitStringStride (Profile.bindings tsc) := by
  intro σ s size count hpos
  change (pure (min 1 count) : Except _ Int) = .ok 1
  rw [show min 1 count = 1 by omega]
  rfl

abbrev ReadyMidRepAt (tsc : BitVec 64) (pageFaultPresent : Bool) (s : KernelState) : Prop :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  ReadyMidRep s

theorem ReadyToStepAt.readyMidRepAt {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyToStepAt tsc pageFaultPresent s) : ReadyMidRepAt tsc pageFaultPresent s :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  ReadyToStep.midRep (s := s) h

theorem ReadyMidRepAt.ready {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyMidRepAt tsc pageFaultPresent s) (hrep : s.Repeat_String_Operation = false) :
    ReadyToStepAt tsc pageFaultPresent s :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  ReadyMidRep.ready (s := s) h hrep

theorem ReadyMidRepAt.attemptState {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyMidRepAt tsc pageFaultPresent s) (bits : List Bool) :
    ReadyMidRepAt tsc pageFaultPresent (attemptState s bits) :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  ReadyToStep.of_fixedPart (s := clearRep s) h rfl rfl

abbrev StepEffectRepAt (tsc : BitVec 64) (pageFaultPresent : Bool) (pre : KernelState → Prop)
    (code : CodeMap) (e : KernelState → Effect) (rep : KernelState → Bool) : Prop :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  StepEffectRep pre code e rep

abbrev StepExactRepAt (tsc : BitVec 64) (pageFaultPresent : Bool) (pre : KernelState → Prop)
    (code : CodeMap) (e : KernelState → Effect) : Prop :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  StepExactRep pre code e

theorem classify_of_readyMidRepAt {tsc : BitVec 64} {pageFaultPresent : Bool} {s u : KernelState}
    {tid : Tid} (task : KernelData.UserExecution s.external tid)
    (hready : ReadyMidRepAt tsc pageFaultPresent u) (hsame : SameTasks s.external u.external) :
    Attempt.classify tid u = .completed u := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  have hready : ReadyToStep (clearRep u) := hready
  have hfound : u.external.task? tid = some task.task := by
    unfold KernelData.task?
    rw [hsame.tasks]
    exact (Option.some_get task.present).symm
  have huser : task.task.phase = .user := by
    have := task.user
    change task.task.phase.isUser = true at this
    revert this
    cases task.task.phase <;> simp [Task.Phase.isUser]
  have hdebug : debugPending (clearRep u) = false := by
    simp only [debugPending, hready.ready.singleStep, hready.ready.breakpoint,
      hready.ready.busLock, hready.ready.taskSwitch, Bool.or_self]
  exact classify_completed tid u task.task (hsame.current.trans task.selected) hfound huser
    hready.model.cpl (in64BitMode_of_flatCode64 hready.cpu.cs hready.cpu.efer.lma) hdebug

theorem engineStep_of_stepEffectRep (s : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyMidRepAt inputs.tsc inputs.pageFaultPresent s)
    {pre : KernelState → Prop} {code : CodeMap} {e : KernelState → Effect}
    {rep : KernelState → Bool}
    (heffect : StepEffectRepAt inputs.tsc inputs.pageFaultPresent pre code e rep)
    (hexact : StepExactRepAt inputs.tsc inputs.pageFaultPresent pre code e)
    (hcode : CodeIn code s) (hpre : pre (attemptState s inputs.bits))
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      ReadyMidRepAt inputs.tsc inputs.pageFaultPresent u ∧
      u.Repeat_String_Operation = rep (attemptState s inputs.bits) ∧
      (e (attemptState s inputs.bits)).Holds (clearRep s) (clearRep u) ∧
      u.external = (applyWrites s (e (attemptState s inputs.bits)).writes).external := by
  letI : Bindings := Profile.bindings inputs.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel inputs.tsc inputs.pageFaultPresent
  have hs : ReadyMidRep (attemptState s inputs.bits) := h.attemptState inputs.bits
  obtain ⟨u, hstep, hready, hflag, hholds⟩ := heffect (attemptState s inputs.bits) hs hcode hpre
  have hexternal := hexact (attemptState s inputs.bits) hs hcode hpre u hstep
  have hsame : SameTasks s.external u.external := by
    obtain ⟨backing, hbacking⟩ := hholds.agrees.grow
    have hb : u.external = { (attemptState s inputs.bits).external with backing := backing } :=
      hbacking
    exact SameTasks.of_backing hb
  have hcpl : s.CPL = 3 := (ReadyToStep.model (s := clearRep s) h).cpl
  refine ⟨u, engineStep_of_step Machine.Profile.platform s u tid task inputs task.selected
    hexecution hcpl hrefusal hstep (classify_of_readyMidRepAt task hready hsame), hready, hflag,
    ⟨hholds.rip, hholds.writes, hholds.flags, hholds.agrees.agree, hholds.agrees.memory,
      hholds.agrees.rest, hholds.agrees.grow⟩,
    hexternal.trans (applyWrites_external_congr
      (show (attemptState s inputs.bits).external = s.external from rfl) _)⟩

end LinuxUserProofs
