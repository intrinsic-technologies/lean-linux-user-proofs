import X86Proofs.VM.Thread
import LinuxUserProofs.Lift.Exec
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.VM.Machine
import LinuxUserProofs.VM.Context

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

abbrev Knows := Thread KernelData → RegMap

abbrev Thread.pc {σ : Type} (img : Image σ) (t : Thread σ) : Option (BitVec 64) :=
  Thread.nextAddr img t

theorem Thread.pc_entry {σ : Type} (img : Image σ) (t : Thread σ) (h : t.index = 0) :
    Thread.pc img t = img.blockAddr t.fn t.label := by
  simp [Thread.pc, Thread.nextAddr, Image.blockAddr, Placement.blockAddr, h]

def Thread.resumes (img : Image KernelData) (K : Knows) (t : Thread KernelData)
    (c : ThreadContext) : Prop :=
  Thread.pc img t = some c.RIP ∧ At (K t) t.cursor.scope (c.install (default : KernelState))

def Resume.handler (img : Image KernelData) (mem : KernelData) (c : ThreadContext)
    (r : Resume KernelData) : Option (Thread KernelData) :=
  Thread.enterAt img c.RIP (argsOf c) mem [.restorer, .signal r]

open Classical in
noncomputable def Resume.settle (img : Image KernelData) (K : Knows) (mem : KernelData)
    (c : ThreadContext) (r : Resume KernelData) : Option (Thread KernelData) :=
  match r with
  | .block f site cont s =>
    if img.blockAddr f cont = some c.RIP then Thread.enter img f cont (argsOf c) mem s
    else if img.blockAddr f site = some c.RIP then Thread.enter img f site (argsOf c) mem s
    else Resume.handler img mem c r
  | .thread t =>
    if Thread.resumes img K t c then some (t.withStore mem) else Resume.handler img mem c r
  | .sigreturn r => Resume.settle img K mem c r

inductive Position (img : Image KernelData) where
  | user (t : Thread KernelData)
  | kernel (r : Resume KernelData)

structure State (img : Image KernelData) where
  machine : KernelState
  positions : Tid → Option (Position img)

variable {img : Image KernelData}

def Position.resume : Position img → Resume KernelData
  | .user t => .thread t
  | .kernel r => r

def Position.refresh (mem : KernelData) : Position img → Position img
  | .user t => .user (t.withStore mem)
  | .kernel r => .kernel r

@[simp] theorem Position.resume_user (t : Thread KernelData) :
    (Position.user t : Position img).resume = .thread t := rfl

@[simp] theorem Position.resume_kernel (r : Resume KernelData) :
    (Position.kernel r : Position img).resume = r := rfl

@[simp] theorem Position.refresh_user (mem : KernelData) (t : Thread KernelData) :
    (Position.user t : Position img).refresh mem = .user (t.withStore mem) := rfl

@[simp] theorem Position.refresh_kernel (mem : KernelData) (r : Resume KernelData) :
    (Position.kernel r : Position img).refresh mem = .kernel r := rfl

def setPosition (positions : Tid → Option (Position img)) (t : Tid) (pos : Option (Position img)) :
    Tid → Option (Position img) :=
  fun t' => if t' = t then pos else positions t'

@[simp] theorem setPosition_same (positions : Tid → Option (Position img)) (t : Tid)
    (pos : Option (Position img)) : setPosition positions t pos t = pos := by
  simp [setPosition]

theorem setPosition_other (positions : Tid → Option (Position img)) {t t' : Tid}
    (pos : Option (Position img)) (h : t' ≠ t) : setPosition positions t pos t' = positions t' := by
  simp [setPosition, h]

def refreshAll (mem : KernelData) (positions : Tid → Option (Position img)) :
    Tid → Option (Position img) :=
  fun t => (positions t).map (Position.refresh mem)

def CodeInSpace (img : Image KernelData) (k : KernelData) (sid : AddressSpaceId) : Prop :=
  ∃ space, k.space? sid = some space ∧ ∀ x ∈ img.code, x.1.toNat < Memory.userLimit ∧
    ∃ mapping, space.mappingAt? x.1.toNat = some mapping ∧
      mapping.pagePermissions.execute = true ∧ Memory.byte space k.backing x.1.toNat = x.2

def Lifted (positions : Tid → Option (Position img)) : Prop :=
  ∃ t pos, positions t = some pos

def SpaceOk (img : Image KernelData) (k : KernelData) (positions : Tid → Option (Position img)) :
    Prop :=
  ∃ sid, CodeInSpace img k sid ∧
    ∀ t pos, positions t = some pos → ∃ task, k.task? t = some task ∧ task.space = sid

def MachineOk (img : Image KernelData) (m : KernelState) (positions : Tid → Option (Position img)) :
    Prop :=
  Lifted positions → SpaceOk img m.external positions ∧ ProcessorReady m ∧ SyscallSetup m

def userContext? (m : KernelState) (t : Tid) : Task.Phase → Option ThreadContext
  | .user => if m.external.current = some t then some (ThreadContext.capture m) else none
  | .parked c => some c
  | _ => none

def HandlerAt (k : KernelData) (t : Tid) (a : BitVec 64) : Prop :=
  ∃ task process signal, k.task? t = some task ∧ k.process? task.process = some process ∧
    (process.action signal).handler ≠ Signal.SIG_DFL ∧
    (process.action signal).handler ≠ Signal.SIG_IGN ∧ (process.action signal).handler = a

theorem HandlerAt.congr {k₀ k : KernelData} {t : Tid} {a : BitVec 64}
    (htask : (k.task? t).map Task.process = (k₀.task? t).map Task.process)
    (hprocesses : k.processes = k₀.processes) : HandlerAt k t a ↔ HandlerAt k₀ t a := by
  have key : ∀ {k₁ k₂ : KernelData},
      (k₁.task? t).map Task.process = (k₂.task? t).map Task.process →
      k₁.processes = k₂.processes → HandlerAt k₁ t a → HandlerAt k₂ t a := by
    intro k₁ k₂ ht hp ⟨task, process, signal, htask₁, hproc, h1, h2, h3⟩
    rw [htask₁, Option.map_some] at ht
    obtain ⟨task₂, htask₂, heq⟩ := Option.map_eq_some_iff.mp ht.symm
    refine ⟨task₂, process, signal, htask₂, ?_, h1, h2, h3⟩
    unfold KernelData.process? at hproc ⊢
    rw [heq, ← hp]
    exact hproc
  exact ⟨key htask hprocesses, key htask.symm hprocesses.symm⟩

def Resume.atBlock (img : Image KernelData) : Resume KernelData → BitVec 64 → Prop
  | .block f site cont _, a => img.blockAddr f cont = some a ∨ img.blockAddr f site = some a
  | .thread _, _ => False
  | .sigreturn r, a => Resume.atBlock img r a

def _root_.X86Proofs.VM.Resume.sigreturned {σ : Type} : Resume σ → Bool
  | .sigreturn _ => true
  | _ => false

def SignalEntry (c : ThreadContext) : Prop :=
  c.get .rax = 0 ∧ c.get .rsi = c.get .rsp + BitVec.ofNat 64 Signal.Frame.infoOffset ∧
    c.get .rdx = c.get .rsp + BitVec.ofNat 64 Signal.Frame.ucontextOffset

theorem SignalEntry.handlerContext (context : ThreadContext) (action : Signal.Action)
    (info : Signal.Info) (frame : Nat) :
    SignalEntry (Signal.Frame.handlerContext context action info frame) := by
  simp +decide [SignalEntry, Signal.Frame.handlerContext, ThreadContext.get, ThreadContext.set,
    BitVec.ofNat_add]

def HandlerEvidence (k₀ k : KernelData) (t : Tid) (r : Resume KernelData) (c : ThreadContext) :
    Prop :=
  HandlerAt k₀ t c.RIP ∨ HandlerAt k t c.RIP ∨ (r.sigreturned = true ∧ SignalEntry c)

theorem HandlerEvidence.not_of {k₀ k : KernelData} {t : Tid} {r : Resume KernelData}
    {c : ThreadContext} (h₀ : ¬HandlerAt k₀ t c.RIP) (h : ¬HandlerAt k t c.RIP)
    (hr : r.sigreturned = false) : ¬HandlerEvidence k₀ k t r c := by
  rintro (h' | h' | ⟨h', -⟩)
  · exact h₀ h'
  · exact h h'
  · rw [hr] at h'
    exact Bool.false_ne_true h'

open Classical in
noncomputable def settleTask (img : Image KernelData) (K : Knows) (k₀ : KernelData)
    (m : KernelState) (t : Tid) : Option (Position img) → Option (Option (Position img))
  | none => some none
  | some pos =>
    match m.external.task? t with
    | none => some none
    | some task =>
      match userContext? m t task.phase with
      | none =>
        match pos with
        | .kernel r => some (some (.kernel r))
        | .user th =>
          if task.exitWork.isSome then some (some (.kernel (.thread th))) else none
      | some c =>
        if ThreadReadyIn img.code c ∧ (task.phase = .user → m.CPL = 3) ∧
            ¬(Resume.atBlock img pos.resume c.RIP ∧
              HandlerEvidence k₀ m.external t pos.resume c) then
          (Resume.settle img K m.external c pos.resume).map fun t' => some (.user t')
        else none

open Classical in
noncomputable def settle (img : Image KernelData) (K : Knows) (k₀ : KernelData) (m : KernelState)
    (positions : Tid → Option (Position img)) : Option (Tid → Option (Position img)) :=
  if h : ∀ t, (settleTask img K k₀ m t (positions t)).isSome then
    let settled := fun t => (settleTask img K k₀ m t (positions t)).get (h t)
    if MachineOk img m settled then some settled else none
  else none

def runPositions (positions : Tid → Option (Position img)) (t : Tid)
    (stuck : Option (Tid → Option (Position img))) :
    Thread.Outcome KernelData → Option (Tid → Option (Position img))
  | .next t' => some (setPosition positions t (some (.user t')))
  | .kernel _ _ r => some (setPosition positions t (some (.kernel r)))
  | .done _ => none
  | .stuck => stuck

def growthStore? (s : KernelState) (inputs : StepInputs) : Option KernelData :=
  if inputs.failingStackGrowth = some 0 then none else
  match s.external.current with
  | none => none
  | some t =>
    match s.external.userExecution? t with
    | none => none
    | some task =>
      match Attempt.run Machine.Profile.platform s task
          { inputs with failingStackGrowth := some 0 } with
      | .trap trap stopped => Attempt.growStack? stopped.external t trap false
      | _ => none

def lastRepair? (tid : Tid) (tsc : BitVec 64) (pageFaultPresent : Bool) :
    Nat → List Bool → Option Nat → KernelState → Option KernelData
  | 0, _, _, _ => none
  | fuel + 1, bits, failingGrowth, s =>
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    do
      guard (refusal (Attempt.fetch s.external) s.RIP).isNone
      let some (.next after) := X86.Machine.step { s with oracle := .ofList bits }
          (Attempt.translation pageFaultPresent) Attempt.delivery | none
      let .trap trap stopped := Attempt.classify tid after | none
      let (k, remaining) ← match Attempt.repairWrite? stopped.external tid trap with
        | some k => some (k, failingGrowth)
        | none => do
          let grown ← Attempt.growStack? stopped.external tid trap (failingGrowth == some 0)
          pure (grown, failingGrowth.map (· - 1))
      let later := lastRepair? tid tsc pageFaultPresent fuel (bits.drop stopped.oracle.position)
        remaining { stopped with external := k }
      return later.getD k

def retryStore? (s : KernelState) (inputs : StepInputs) : Option KernelData := do
  let t ← s.external.current
  let task ← s.external.userExecution? t
  let k ← lastRepair? t inputs.tsc inputs.pageFaultPresent
    (task.space.pages.size + Attempt.maxStackGrowths + 1) inputs.bits inputs.failingStackGrowth s
  let _ ← k.userExecution? t
  return k

open Classical in
noncomputable def grownStep (img : Image KernelData) (positions : Tid → Option (Position img))
    (th : Thread KernelData) (s : KernelState) (inputs : StepInputs) : Thread.Outcome KernelData :=
  match growthStore? s inputs with
  | none => .stuck
  | some k =>
    if SpaceOk img k positions then
      if (th.withStore k).step img = .stuck then
        match retryStore? s inputs with
        | some repaired => if SpaceOk img repaired positions then (th.withStore repaired).step img else .stuck
        | none => .stuck
      else (th.withStore k).step img
    else .stuck

noncomputable def stuckPositions (img : Image KernelData)
    (positions : Tid → Option (Position img)) (t : Tid) (th : Thread KernelData) (s : KernelState)
    (inputs : StepInputs) (m : KernelState) : Option (Tid → Option (Position img)) :=
  match grownStep img positions th s inputs with
  | .next t' => some (setPosition positions t (some (.user t')))
  | _ => if (m.external.task? t).all (·.exitWork.isSome) then some positions else none

def born (x : State img) (m : KernelState) : Tid → Option (Position img) := fun t =>
  match x.positions t with
  | some pos => some pos
  | none =>
    if (x.machine.external.task? t).isNone && (m.external.task? t).isSome then
      x.machine.external.current.bind x.positions
    else none

noncomputable def ownPositions (img : Image KernelData) (x : State img) (d : Decision)
    (m : KernelState) : Option (Tid → Option (Position img)) :=
  match d with
  | .run inputs =>
    match x.machine.external.current with
    | none => none
    | some t =>
      match x.positions t with
      | some (.user th) =>
        runPositions x.positions t (stuckPositions img x.positions t th x.machine inputs m)
          ((th.withStore x.machine.external).step img)
      | _ => none
  | .reply _ => some (born x m)
  | .schedule _ => some x.positions
  | .resume _ _ => some x.positions
  | .trigger _ _ | .network _ _ | .externalPipeEnd _ | .reapExternal _ => some x.positions

noncomputable def nextPositions (img : Image KernelData) (K : Knows) (x : State img) (d : Decision)
    (m : KernelState) : Option (Tid → Option (Position img)) :=
  (ownPositions img x d m).bind (settle img K x.machine.external m)

noncomputable def step (img : Image KernelData) (K : Knows) (x : State img) (d : Decision) :
    StepResult (State img) Event :=
  match Engine.step Machine.Profile.platform x.machine d with
  | .reject => .reject
  | .gap _ => .stuck
  | .brokenInvariant _ => .stuck
  | .next m events =>
    match nextPositions img K x d m with
    | some positions => .next ⟨m, positions⟩ events
    | none => .stuck

noncomputable def linuxUserVM (img : Image KernelData) (K : Knows) :
    DecisionSemantics Decision Event where
  State := State img
  step := step img K

variable {K : Knows}

theorem step_next {x y : State img} {d : Decision} {events : List Event}
    (h : step img K x d = .next y events) :
    Engine.step Machine.Profile.platform x.machine d = .next y.machine events ∧
      nextPositions img K x d y.machine = some y.positions := by
  unfold step at h
  split at h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rename_i m events' hengine
    split at h
    · rename_i positions hpositions
      cases h
      exact ⟨hengine, hpositions⟩
    · exact nomatch h

theorem step_reject {x : State img} {d : Decision} :
    step img K x d = .reject ↔ Engine.step Machine.Profile.platform x.machine d = .reject := by
  unfold step
  constructor
  · intro h
    split at h
    · assumption
    · exact nomatch h
    · exact nomatch h
    · split at h <;> exact nomatch h
  · intro h
    rw [h]

theorem nextPositions_some {x : State img} {d : Decision} {m : KernelState}
    {positions : Tid → Option (Position img)} (h : nextPositions img K x d m = some positions) :
    ∃ own, ownPositions img x d m = some own ∧
      settle img K x.machine.external m own = some positions := by
  unfold nextPositions at h
  cases hown : ownPositions img x d m with
  | none => rw [hown] at h; exact nomatch h
  | some own => rw [hown] at h; exact ⟨own, rfl, h⟩

theorem level_lockstep (img : Image KernelData) (K : Knows) :
    Lockstep machine (linuxUserVM img K) (fun x a => x.machine = a) where
  next := by
    rintro x y a d events rfl h
    exact ⟨y.machine, machine_step_next.mpr (step_next h).1, rfl⟩
  reject := by
    rintro x a d rfl h
    exact machine_step_reject.mpr (step_reject.mp h)

theorem run_machine (img : Image KernelData) (K : Knows) (x : State img)
    (decisions : List Decision) (hstuck : ((linuxUserVM img K).run x decisions).ending ≠ .stuck) :
    (machine.run x.machine decisions).ending = ((linuxUserVM img K).run x decisions).ending ∧
      (machine.run x.machine decisions).events = ((linuxUserVM img K).run x decisions).events ∧
      ((linuxUserVM img K).run x decisions).state.machine =
        (machine.run x.machine decisions).state :=
  (level_lockstep img K).run rfl decisions hstuck

section

theorem nextPositions_none_of_thread_stuck {x : State img} {tid : Tid}
    {th : Thread KernelData} (hc : x.machine.external.current = some tid)
    (hp : x.positions tid = some (.user th))
    (hs : (th.withStore x.machine.external).step img = .stuck)
    (inputs : StepInputs)
    (hgrown : ∀ th', grownStep img x.positions th x.machine inputs ≠ .next th')
    (m : KernelState) (hkept : (m.external.task? tid).any (·.exitWork.isNone) = true) :
    nextPositions img K x (.run inputs) m = none := by
  have hstuck : stuckPositions img x.positions tid th x.machine inputs m = none := by
    unfold stuckPositions
    split
    · rename_i th' hg
      exact absurd hg (hgrown th')
    · cases htask : m.external.task? tid with
      | none => rw [htask] at hkept; cases hkept
      | some task =>
        rw [htask] at hkept
        cases hwork : task.exitWork with
        | none => simp [hwork]
        | some work => simp [hwork] at hkept
  simp [nextPositions, ownPositions, hc, hp, hs, runPositions, hstuck]

theorem step_stuck_of_thread_stuck {x : State img} {tid : Tid}
    {th : Thread KernelData} {inputs : StepInputs}
    (hc : x.machine.external.current = some tid)
    (hp : x.positions tid = some (.user th))
    (hs : (th.withStore x.machine.external).step img = .stuck)
    (hgrown : ∀ th', grownStep img x.positions th x.machine inputs ≠ .next th')
    (hkept : ∀ m events, Engine.step Machine.Profile.platform x.machine (.run inputs) =
      .next m events → (m.external.task? tid).any (·.exitWork.isNone) = true)
    (he : Engine.step Machine.Profile.platform x.machine (.run inputs) ≠ .reject) :
    step img K x (.run inputs) = .stuck := by
  unfold step
  cases hengine : Engine.step Machine.Profile.platform x.machine (.run inputs) with
  | reject => exact (he hengine).elim
  | gap reason => rfl
  | brokenInvariant what => rfl
  | next m events =>
    simp only [nextPositions_none_of_thread_stuck (K := K) hc hp hs inputs hgrown m
      (hkept m events hengine)]

end

end LinuxUserProofs.VM
