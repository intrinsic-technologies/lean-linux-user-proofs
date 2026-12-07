import X86Proofs.Lift.InstrOn
import LinuxUserProofs.Lift.Exec
import LinuxUserProofs.Step.DataModel
import LinuxUserProofs.Step.StackModel
import LinuxUserProofs.Step.StringModel
import LinuxUserProofs.Step.Models
import LinuxUserProofs.Step.Refusal
import LinuxUserProofs.Instructions.Endbr64
import X86Proofs.Lift.Rep

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

def UserCurrent (k : KernelData) : Prop :=
  ∃ tid task, k.current = some tid ∧ k.task? tid = some task ∧ task.phase = .user ∧
    (k.space? task.space).isSome = true

theorem UserCurrent.userExecution {k : KernelData} (h : UserCurrent k) :
    ∃ tid ex, k.userExecution? tid = some ex := by
  obtain ⟨tid, task, hcur, htask, huser, hspace⟩ := h
  refine ⟨tid, ?_⟩
  have hp : (k.task? tid).isSome = true := by rw [htask]; rfl
  have hget : (k.task? tid).get hp = task := by simp [htask]
  unfold KernelData.userExecution? KernelData.taskAt?
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [dite_eq_left_of_eq_true (eq_true hcur)]
  split
  · split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by simpa [KernelData.TaskAt.task, hget] using hspace) hn
  · rename_i hn
    exact absurd (by simp [KernelData.TaskAt.task, hget, huser, Task.Phase.isUser]) hn

theorem UserCurrent.of_grows {k k' : KernelData} (h : UserCurrent k)
    (hgrow : MemoryLayout.Grows k k') : UserCurrent k' := by
  obtain ⟨backing, rfl⟩ := hgrow
  exact h

def repStringOpcode (op : Opcode) : Bool :=
  op.map == 0 && op.repz &&
    [0x6C, 0x6D, 0x6E, 0x6F, 0xA4, 0xA5, 0xA6, 0xA7, 0xAA, 0xAB, 0xAC, 0xAD, 0xAE, 0xAF].contains
      op.byte

def RepStringAt (k : KernelData) (rip : BitVec 64) : Prop :=
  ∃ op, opcodeAt (Attempt.fetch k) rip.toNat = some op ∧ repStringOpcode op = true

def repStringOf (bytes : List UInt8) : Bool :=
  match opcodeAt (fun i => bytes[i]?) 0 with
  | some op => repStringOpcode op
  | none => false

def notRepString (bytes : List UInt8) : Bool :=
  match opcodeAt (fun i => bytes[i]?) 0 with
  | some op => !repStringOpcode op
  | none => false

theorem codeAt_of_codeIn {s : KernelState} {ib : List UInt8} (h : CodeIn (codeRange s.RIP ib) s)
    (hne : 0 < ib.length) (hshort : ib.length < 2 ^ 32) :
    CodeAt s.external s.RIP ib ∧ s.RIP.toNat + ib.length ≤ Memory.userLimit :=
  ⟨fun i hi => (h _ (mem_codeRange s.RIP _ i hi)).2, h.below hne hshort⟩

theorem opcodeAt_of_codeAt (s : KernelState) {bytes : List UInt8}
    (hcode : CodeAt s.external s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ Memory.userLimit) {op : Opcode}
    (h : opcodeAt (fun i => bytes[i]?) 0 = some op) :
    ∃ m, opcodeAt (Attempt.fetch s.external) s.RIP.toNat = some { op with modrm := m } :=
  let ⟨m, hm, _⟩ := opcodeAt_extend (f := Attempt.fetch s.external) (c := s.RIP.toNat)
    (fun i b hi => by
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      exact attemptFetch_of_codeBytes s hcode hlow i hlt) h
  ⟨m, hm⟩

theorem RepStringAt.of_codeAt (s : KernelState) {bytes : List UInt8}
    (h : repStringOf bytes = true) (hcode : CodeAt s.external s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ Memory.userLimit) : RepStringAt s.external s.RIP := by
  unfold repStringOf at h
  split at h
  · rename_i op hop
    obtain ⟨m, hm⟩ := opcodeAt_of_codeAt s hcode hlow hop
    exact ⟨_, hm, h⟩
  · cases h

theorem not_repStringAt (s : KernelState) {bytes : List UInt8} (h : notRepString bytes = true)
    (hcode : CodeAt s.external s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ Memory.userLimit) : ¬ RepStringAt s.external s.RIP := by
  unfold notRepString at h
  split at h
  · rename_i op hop
    obtain ⟨m, hm⟩ := opcodeAt_of_codeAt s hcode hlow hop
    rintro ⟨op', hop', hrep⟩
    rw [hm, Option.some.injEq] at hop'
    subst hop'
    have hsame : repStringOpcode { op with modrm := m } = repStringOpcode op := rfl
    rw [hsame] at hrep
    rw [hrep] at h
    cases h
  · cases h

theorem ReadyMidRepAt.of_inputs {tsc tsc' : BitVec 64} {pageFaultPresent pageFaultPresent' : Bool}
    {s : KernelState} (h : ReadyMidRepAt tsc pageFaultPresent s) :
    ReadyMidRepAt tsc' pageFaultPresent' s :=
  ReadyToStepAt.of_inputs (s := clearRep s) h

theorem ReadyToStepAt.repeatClear {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyToStepAt tsc pageFaultPresent s) : s.Repeat_String_Operation = false :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  (ReadyToStep.ready (s := s) h).repeatClear

def RepStringIn (code : CodeMap) (rip : BitVec 64) : Prop :=
  ∃ ib : List UInt8, repStringOf ib = true ∧ ib.length < 2 ^ 32 ∧ ∀ x ∈ codeRange rip ib, x ∈ code

theorem repStringOf_ne_nil {ib : List UInt8} (h : repStringOf ib = true) : 0 < ib.length := by
  cases ib with
  | nil => exact absurd h (by decide)
  | cons _ _ => simp

theorem RepStringIn.repStringAt {code : CodeMap} {s : KernelState} (h : RepStringIn code s.RIP)
    (hcode : CodeIn code s) : RepStringAt s.external s.RIP := by
  obtain ⟨ib, hstring, hshort, hin⟩ := h
  obtain ⟨hat, hlow⟩ := codeAt_of_codeIn (hcode.mono hin) (repStringOf_ne_nil hstring) hshort
  exact RepStringAt.of_codeAt s hstring hat hlow

theorem RepStringIn.not_of_codeIn {code : CodeMap} {s : KernelState} {ib : List UInt8}
    (h : RepStringIn code s.RIP) (hcode : CodeIn code s) (hplain : notRepString ib = true)
    (hin : ∀ x ∈ codeRange s.RIP ib, x ∈ code) (hne : 0 < ib.length) (hshort : ib.length < 2 ^ 32) :
    False := by
  obtain ⟨hat, hlow⟩ := codeAt_of_codeIn (hcode.mono hin) hne hshort
  exact not_repStringAt s hplain hat hlow (h.repStringAt hcode)

structure FsGsReady (fs gs : Segment) : Prop where
  fs : SegReady fs
  gs : SegReady gs

theorem FsGsReady.segReady {σ : Type} {s : X86.State σ} (h : FsGsReady s.FS s.GS) (r : SegReg) :
    SegReady (r.read s) := by
  cases r
  · exact h.fs
  · exact h.gs

theorem FsGsReady.of_fixedPart {σ : Type} {s u : X86.State σ} (h : FsGsReady s.FS s.GS)
    (hfixed : fixedPart u = fixedPart s) : FsGsReady u.FS u.GS :=
  have hfs : u.FS = s.FS := congrArg (·.FS) hfixed
  have hgs : u.GS = s.GS := congrArg (·.GS) hfixed
  ⟨hfs ▸ h.fs, hgs ▸ h.gs⟩

theorem FsGsReady.of_fixedPart_clearRep {σ : Type} {s u : X86.State σ} (h : FsGsReady s.FS s.GS)
    (hfixed : fixedPart (clearRep u) = fixedPart (clearRep s)) : FsGsReady u.FS u.GS :=
  FsGsReady.of_fixedPart (s := clearRep s) (u := clearRep u) h hfixed

structure UserSegmentsReady (cs fs gs : Segment) : Prop extends FsGsReady fs gs where
  selector : cs.selector = 0x33

theorem UserSegmentsReady.of_fixedPart_clearRep {σ : Type} {s u : X86.State σ}
    (h : UserSegmentsReady s.CS s.FS s.GS)
    (hfixed : fixedPart (clearRep u) = fixedPart (clearRep s)) : UserSegmentsReady u.CS u.FS u.GS :=
  ⟨h.toFsGsReady.of_fixedPart_clearRep hfixed,
   (congrArg (fun t => t.CS.selector) hfixed).trans h.selector⟩

structure EngineReady (code : CodeMap) (s : KernelState) : Prop where
  user : UserCurrent s.external
  ready : ∀ tsc pageFaultPresent, ReadyMidRepAt tsc pageFaultPresent s
  rep : s.Repeat_String_Operation = true → RepStringIn code s.RIP
  fsgs : UserSegmentsReady s.CS s.FS s.GS

theorem EngineReady.segReady {code : CodeMap} {s : KernelState} (h : EngineReady code s)
    (r : SegReg) : SegReady (r.read s) :=
  h.fsgs.toFsGsReady.segReady r

theorem EngineReady.of_ready {code : CodeMap} {s : KernelState} (huser : UserCurrent s.external)
    (hfsgs : UserSegmentsReady s.CS s.FS s.GS)
    (h : ∀ tsc pageFaultPresent, ReadyToStepAt tsc pageFaultPresent s) : EngineReady code s where
  user := huser
  fsgs := hfsgs
  ready tsc pageFaultPresent := (h tsc pageFaultPresent).readyMidRepAt
  rep hrep := by
    have hclear : s.Repeat_String_Operation = false := (h 0 false).repeatClear
    rw [hrep] at hclear
    cases hclear

theorem EngineReady.toReady {code : CodeMap} {s : KernelState} (h : EngineReady code s)
    (hrep : s.Repeat_String_Operation = false) (tsc : BitVec 64) (pageFaultPresent : Bool) :
    ReadyToStepAt tsc pageFaultPresent s :=
  (h.ready tsc pageFaultPresent).ready hrep

theorem EngineReady.repeatClear {code : CodeMap} {s : KernelState} {ib : List UInt8}
    (h : EngineReady code s) (hcode : CodeIn code s) (hplain : notRepString ib = true)
    (hin : ∀ x ∈ codeRange s.RIP ib, x ∈ code) (hne : 0 < ib.length)
    (hshort : ib.length < 2 ^ 32) : s.Repeat_String_Operation = false := by
  cases hflag : s.Repeat_String_Operation
  · rfl
  · exact ((h.rep hflag).not_of_codeIn hcode hplain hin hne hshort).elim

def engineMachine : InstrMachine KernelData where
  Ready := EngineReady
  Step _ s Q := ∀ inputs : StepInputs, ∃ u,
    Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      SameTasks s.external u.external ∧ fixedPart (clearRep u) = fixedPart (clearRep s) ∧ Q u
  mono h hQ inputs :=
    let ⟨u, hstep, hsame, hfixed, hq⟩ := h inputs
    ⟨u, hstep, hsame, hfixed, hQ u hq⟩

theorem entriesOf_attemptState (L : List Reg) (s : KernelState) (bits : List Bool) :
    entriesOf L (attemptState s bits) = entriesOf L s := by
  simp only [entriesOf, regRead_attemptState]

theorem refusalFree_ne_nil {ib : List UInt8} (h : refusalFree ib = true) : 0 < ib.length := by
  cases ib with
  | nil => exact absurd h (by decide)
  | cons _ _ => simp

theorem engine_runsEffect {code blockCode : CodeMap} {p : BitVec 64} {ib : List UInt8}
    {L : List Reg} {pre q : KernelState → Prop} {e : KernelState → Effect}
    (hpre : ∀ (s : KernelState) (bits : List Bool), s.RIP = p → EngineReady code s →
      pre (stateOf p (entriesOf L s) s.external) → q (attemptState s bits))
    (he : ∀ (s : KernelState) (bits : List Bool), e (attemptState s bits) = e s)
    (heffect : ∀ tsc pageFaultPresent,
      StepEffectAt tsc pageFaultPresent q (codeRange p ib) e)
    (hexact : ∀ tsc pageFaultPresent, StepExactAt tsc pageFaultPresent q (codeRange p ib) e)
    (hfree : refusalFree ib = true) (hplain : notRepString ib = true)
    (hshort : ib.length < 2 ^ 32) :
    engineMachine.RunsEffect code blockCode p ib L pre e := by
  intro s hrip hready hcode hib hblock _ hpre' hok inputs
  subst hrip
  obtain ⟨tid, task, hexec⟩ := hready.user.userExecution
  have hcode' : CodeIn (codeRange s.RIP ib) s := hcode.mono fun x hx => hblock x (hib x hx)
  obtain ⟨hat, hlow⟩ := codeAt_of_codeIn hcode' (refusalFree_ne_nil hfree) hshort
  have hflag : s.Repeat_String_Operation = false :=
    hready.repeatClear hcode hplain (fun x hx => hblock x (hib x hx)) (refusalFree_ne_nil hfree)
      hshort
  obtain ⟨u, hstep, hready', hholds, hext⟩ := engineStep_of_stepExact s tid task inputs hexec
    (hready.toReady hflag _ _) (heffect _ _) (hexact _ _) hcode'
    (hpre s inputs.bits rfl hready hpre') (refusal_of_codeAt s ib hfree hat hlow)
  rw [he] at hholds hext
  have hflag' : u.Repeat_String_Operation = false := hready'.repeatClear
  have hholds' : (e s).Holds (clearRep s) (clearRep u) := by
    rwa [clearRep_eq hflag, clearRep_eq hflag']
  obtain ⟨backing, hbacking⟩ := hholds.agrees.grow
  refine ⟨u, hstep, SameTasks.of_backing hbacking, hholds'.agrees.rest,
    EngineReady.of_ready (hready.user.of_grows hholds.agrees.grow)
      (hready.fsgs.of_fixedPart_clearRep hholds'.agrees.rest) fun _ _ => hready'.of_inputs,
    hholds.codeIn_of_cells hok hcode, hholds', hext⟩

theorem engine_runsEffect_of_facts {code blockCode : CodeMap} {p : BitVec 64} {ib : List UInt8}
    {pre : KernelState → Prop} {e : KernelState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} (facts : InstrFacts p pre e R F cs)
    (heffect : ∀ tsc pageFaultPresent,
      StepEffectAt tsc pageFaultPresent pre (codeRange p ib) e)
    (hexact : ∀ tsc pageFaultPresent, StepExactAt tsc pageFaultPresent pre (codeRange p ib) e)
    (hfree : refusalFree ib = true) (hplain : notRepString ib = true)
    (hshort : ib.length < 2 ^ 32) :
    engineMachine.RunsEffect code blockCode p ib (Reg.operands R F) pre e :=
  engine_runsEffect
    (fun s bits hrip _ h => facts.pre (attemptState s bits) hrip (by
      rw [entriesOf_attemptState]
      exact h))
    (fun s bits => by
      rw [facts.reads (attemptState s bits), facts.reads s, entriesOf_attemptState])
    heffect hexact hfree hplain hshort

structure EngineSpec (p : BitVec 64) (ib : List UInt8) (pre : KernelState → Prop)
    (e : KernelState → Effect) (R : List Reg) (F : List StatusFlag) (cs : List Component) :
    Prop where
  facts : InstrFacts p pre e R F cs
  run : ∀ code blockCode : CodeMap,
    engineMachine.RunsEffect code blockCode p ib (Reg.operands R F) pre e

theorem ForAllInputs.of_stateOf
    {pre : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop} {p : BitVec 64} {L : List Reg}
    (h : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], ∀ s : KernelState, s.RIP = p →
        pre (stateOf p (entriesOf L s) s.external) → pre s) :
    ∀ s : KernelState, s.RIP = p →
      ForAllInputs pre (stateOf p (entriesOf L s) s.external) → ForAllInputs pre s :=
  fun s hrip hs tsc pageFaultPresent =>
    @h (Profile.bindings tsc) ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      ⟨Platform.deliver⟩ (memoryModel tsc pageFaultPresent) (dataModel tsc pageFaultPresent)
      (stackModel tsc pageFaultPresent) s
      hrip (hs tsc pageFaultPresent)

theorem engine_runsEffect_models {code blockCode : CodeMap} {p : BitVec 64} {ib : List UInt8}
    {L : List Reg} {pre : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop} {e : KernelState → Effect}
    (heffect : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] [StringModel KernelData]
      [EndBranchModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit → StepEffect pre (codeRange p ib) e)
    (hexact : ∀ [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [mm : MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] [StringModel KernelData]
      [EndBranchModel KernelData],
      @memoryLimit KernelData _ mm.toMemoryLayout = Memory.userLimit → StepExact pre (codeRange p ib) e)
    (hpre : ∀ (s : KernelState) (bits : List Bool), s.RIP = p → EngineReady code s →
      ForAllInputs pre (stateOf p (entriesOf L s) s.external) →
        ForAllInputs pre (attemptState s bits))
    (he : ∀ (s : KernelState) (bits : List Bool), e (attemptState s bits) = e s)
    (hfree : refusalFree ib = true) (hplain : notRepString ib = true)
    (hshort : ib.length < 2 ^ 32) :
    engineMachine.RunsEffect code blockCode p ib L (ForAllInputs pre) e :=
  engine_runsEffect hpre he (StepEffectAt.of_models heffect) (StepExactAt.of_models hexact) hfree
    hplain hshort

theorem StepEffectAt.goesTo {tsc : BitVec 64} {pageFaultPresent : Bool}
    {pre : KernelState → Prop} {code : CodeMap} {e : KernelState → Effect}
    (h : StepEffectAt tsc pageFaultPresent pre code e) (t : BitVec 64) :
    StepEffectAt tsc pageFaultPresent (GoesTo pre e t) code e :=
  fun s hready hcode hpre => h s hready hcode hpre.1

theorem StepExactAt.goesTo {tsc : BitVec 64} {pageFaultPresent : Bool}
    {pre : KernelState → Prop} {code : CodeMap} {e : KernelState → Effect}
    (h : StepExactAt tsc pageFaultPresent pre code e) (t : BitVec 64) :
    StepExactAt tsc pageFaultPresent (GoesTo pre e t) code e :=
  fun s hready hcode hpre => h s hready hcode hpre.1

theorem engine_runsRep {code blockCode : CodeMap} {p : BitVec 64} {ib : List UInt8}
    {L : List Reg} {pre q : KernelState → Prop} {e : KernelState → Effect}
    {rep : KernelState → Bool}
    (hpre : ∀ (s : KernelState) (bits : List Bool), s.RIP = p → EngineReady code s →
      pre (stateOf p (entriesOf L s) s.external) → q (attemptState s bits))
    (he : ∀ (s : KernelState) (bits : List Bool), e (attemptState s bits) = e s)
    (hrep : ∀ (s : KernelState) (bits : List Bool), rep (attemptState s bits) = rep s)
    (hloop : ∀ s : KernelState, rep s = true → (e s).rip = p)
    (heffect : ∀ tsc pageFaultPresent,
      StepEffectRepAt tsc pageFaultPresent q (codeRange p ib) e rep)
    (hexact : ∀ tsc pageFaultPresent, StepExactRepAt tsc pageFaultPresent q (codeRange p ib) e)
    (hfree : refusalFree ib = true) (hstring : repStringOf ib = true)
    (hshort : ib.length < 2 ^ 32) :
    engineMachine.RunsEffect code blockCode p ib L pre e := by
  intro s hrip hready hcode hib hblock _ hpre' hok inputs
  subst hrip
  obtain ⟨tid, task, hexec⟩ := hready.user.userExecution
  have hsub : ∀ x ∈ codeRange s.RIP ib, x ∈ code := fun x hx => hblock x (hib x hx)
  have hcode' : CodeIn (codeRange s.RIP ib) s := hcode.mono hsub
  obtain ⟨hat, hlow⟩ := codeAt_of_codeIn hcode' (refusalFree_ne_nil hfree) hshort
  obtain ⟨u, hstep, hready', hflag, hholds, hext⟩ :=
    engineStep_of_stepEffectRep s tid task inputs hexec (hready.ready _ _) (heffect _ _)
      (hexact _ _) hcode' (hpre s inputs.bits rfl hready hpre')
      (refusal_of_codeAt s ib hfree hat hlow)
  rw [he] at hholds hext
  rw [hrep] at hflag
  obtain ⟨backing, hbacking⟩ := hholds.agrees.grow
  have hb : u.external = { s.external with backing := backing } := hbacking
  have hcodeU : CodeIn code u := hholds.codeIn_of_cells hok hcode
  refine ⟨u, hstep, SameTasks.of_backing hb, hholds.agrees.rest,
    ⟨hready.user.of_grows hholds.agrees.grow, fun _ _ => hready'.of_inputs, fun hu => ?_,
      hready.fsgs.of_fixedPart_clearRep hholds.agrees.rest⟩,
    hcodeU, hholds, hext⟩
  have hripU : u.RIP = s.RIP := hholds.rip.trans (hloop s (hflag ▸ hu))
  exact ⟨ib, hstring, hshort, hripU ▸ hsub⟩

theorem engine_runsRep_of_facts {code blockCode : CodeMap} {p : BitVec 64} {ib : List UInt8}
    {pre : KernelState → Prop} {e : KernelState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {rep : KernelState → Bool} (facts : InstrFacts p pre e R F cs)
    (heffect : ∀ tsc pageFaultPresent,
      StepEffectRepAt tsc pageFaultPresent pre (codeRange p ib) e rep)
    (hexact : ∀ tsc pageFaultPresent,
      StepExactRepAt tsc pageFaultPresent pre (codeRange p ib) e)
    (hrep : ∀ (s : KernelState) (bits : List Bool), rep (attemptState s bits) = rep s)
    (hloop : ∀ s : KernelState, rep s = true → (e s).rip = p)
    (hfree : refusalFree ib = true) (hstring : repStringOf ib = true)
    (hshort : ib.length < 2 ^ 32) :
    engineMachine.RunsEffect code blockCode p ib (Reg.operands R F) pre e :=
  engine_runsRep
    (fun s bits hrip _ h => facts.pre (attemptState s bits) hrip (by
      rw [entriesOf_attemptState]
      exact h))
    (fun s bits => by
      rw [facts.reads (attemptState s bits), facts.reads s, entriesOf_attemptState])
    hrep hloop heffect hexact hfree hstring hshort

end LinuxUserProofs
