import X86Proofs.Program.Effect
import LinuxUserProofs.Step.Engine

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

abbrev StepEffectAt (tsc : BitVec 64) (pageFaultPresent : Bool) (pre : KernelState → Prop)
    (code : CodeMap) (e : KernelState → Effect) : Prop :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  StepEffect pre code e

theorem StepEffectAt.of_model {pre : KernelState → Prop} {code : CodeMap}
    {e : KernelState → Effect}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepEffect pre code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) : StepEffectAt tsc pageFaultPresent pre code e :=
  @h (Profile.bindings tsc) ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
    ⟨Platform.deliver⟩ (memoryModel tsc pageFaultPresent)

theorem engineStep_of_stepEffect (s : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    {pre : KernelState → Prop} {code : CodeMap} {e : KernelState → Effect}
    (heffect : StepEffectAt inputs.tsc inputs.pageFaultPresent pre code e)
    (hcode : CodeIn code s) (hpre : pre (attemptState s inputs.bits))
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      ReadyToStepAt inputs.tsc inputs.pageFaultPresent u ∧
      (e (attemptState s inputs.bits)).Holds s u := by
  letI : Bindings := Profile.bindings inputs.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel inputs.tsc inputs.pageFaultPresent
  have hs : ReadyToStep (attemptState s inputs.bits) := h.attemptState inputs.bits
  obtain ⟨u, hstep, hready, hholds⟩ := heffect (attemptState s inputs.bits) hs hcode hpre
  have hsame : SameTasks s.external u.external := by
    obtain ⟨backing, hbacking⟩ := hholds.agrees.grow
    exact SameTasks.of_backing hbacking
  exact ⟨u, engineStep_of_ready s u tid task inputs hexecution h hrefusal hstep hready hsame,
    hready, hholds.rip, hholds.writes, hholds.flags,
    hholds.agrees.agree, hholds.agrees.memory, hholds.agrees.rest, hholds.agrees.grow⟩

theorem engineStep_of_stepEffect_legacy0 (s : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    {pre : KernelState → Prop} {e : KernelState → Effect}
    (prefixes : List UInt8) (op : UInt8) (rest : List UInt8)
    (hprefixes : ∀ p ∈ prefixes, ScanPrefix p) (hop : LegacyOpcode op.toBitVec)
    (hlen : prefixes.length < 15) (hshort : (prefixes ++ op :: rest).length < 2 ^ 32)
    (heffect : StepEffectAt inputs.tsc inputs.pageFaultPresent pre
      (codeRange s.RIP (prefixes ++ op :: rest)) e)
    (hcode : CodeIn (codeRange s.RIP (prefixes ++ op :: rest)) s)
    (hpre : pre (attemptState s inputs.bits)) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      ReadyToStepAt inputs.tsc inputs.pageFaultPresent u ∧
      (e (attemptState s inputs.bits)).Holds s u :=
  engineStep_of_stepEffect s tid task inputs hexecution h heffect hcode hpre
    (refusal_of_codeAt_legacy0 s prefixes op rest hprefixes hop hlen
      (fun i hi => (hcode _ (mem_codeRange s.RIP _ i hi)).2)
      (hcode.below (by simp; omega) hshort))

abbrev StepExactAt (tsc : BitVec 64) (pageFaultPresent : Bool) (pre : KernelState → Prop)
    (code : CodeMap) (e : KernelState → Effect) : Prop :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  StepExact pre code e

theorem StepExactAt.of_model {pre : KernelState → Prop} {code : CodeMap}
    {e : KernelState → Effect}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData],
      StepExact pre code e)
    (tsc : BitVec 64) (pageFaultPresent : Bool) : StepExactAt tsc pageFaultPresent pre code e :=
  @h (Profile.bindings tsc) ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
    ⟨Platform.deliver⟩ (memoryModel tsc pageFaultPresent)

theorem engineStep_of_stepExact (s : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    {pre : KernelState → Prop} {code : CodeMap} {e : KernelState → Effect}
    (heffect : StepEffectAt inputs.tsc inputs.pageFaultPresent pre code e)
    (hexact : StepExactAt inputs.tsc inputs.pageFaultPresent pre code e)
    (hcode : CodeIn code s) (hpre : pre (attemptState s inputs.bits))
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      ReadyToStepAt inputs.tsc inputs.pageFaultPresent u ∧
      (e (attemptState s inputs.bits)).Holds s u ∧
      u.external = (applyWrites s (e (attemptState s inputs.bits)).writes).external := by
  letI : Bindings := Profile.bindings inputs.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel inputs.tsc inputs.pageFaultPresent
  have hs : ReadyToStep (attemptState s inputs.bits) := h.attemptState inputs.bits
  obtain ⟨u, hstep, hready, hholds⟩ := heffect (attemptState s inputs.bits) hs hcode hpre
  have hexternal := hexact (attemptState s inputs.bits) hs hcode hpre u hstep
  have hsame : SameTasks s.external u.external := by
    obtain ⟨backing, hbacking⟩ := hholds.agrees.grow
    exact SameTasks.of_backing hbacking
  exact ⟨u, engineStep_of_ready s u tid task inputs hexecution h hrefusal hstep hready hsame,
    hready, ⟨hholds.rip, hholds.writes, hholds.flags,
      hholds.agrees.agree, hholds.agrees.memory, hholds.agrees.rest, hholds.agrees.grow⟩,
    hexternal.trans (applyWrites_external_congr
      (show (attemptState s inputs.bits).external = s.external from rfl) _)⟩

theorem engineStep_of_stepExact_legacy0 (s : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    {pre : KernelState → Prop} {e : KernelState → Effect}
    (prefixes : List UInt8) (op : UInt8) (rest : List UInt8)
    (hprefixes : ∀ p ∈ prefixes, ScanPrefix p) (hop : LegacyOpcode op.toBitVec)
    (hlen : prefixes.length < 15) (hshort : (prefixes ++ op :: rest).length < 2 ^ 32)
    (heffect : StepEffectAt inputs.tsc inputs.pageFaultPresent pre
      (codeRange s.RIP (prefixes ++ op :: rest)) e)
    (hexact : StepExactAt inputs.tsc inputs.pageFaultPresent pre
      (codeRange s.RIP (prefixes ++ op :: rest)) e)
    (hcode : CodeIn (codeRange s.RIP (prefixes ++ op :: rest)) s)
    (hpre : pre (attemptState s inputs.bits)) :
    ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      ReadyToStepAt inputs.tsc inputs.pageFaultPresent u ∧
      (e (attemptState s inputs.bits)).Holds s u ∧
      u.external = (applyWrites s (e (attemptState s inputs.bits)).writes).external :=
  engineStep_of_stepExact s tid task inputs hexecution h heffect hexact hcode hpre
    (refusal_of_codeAt_legacy0 s prefixes op rest hprefixes hop hlen
      (fun i hi => (hcode _ (mem_codeRange s.RIP _ i hi)).2)
      (hcode.below (by simp; omega) hshort))

end LinuxUserProofs
