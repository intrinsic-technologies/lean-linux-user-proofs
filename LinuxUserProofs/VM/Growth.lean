import LinuxUserProofs.VM.Run
import LinuxUserProofs.Step.Growth.PushRun
import LinuxUserProofs.Step.Models
import X86Proofs.Instructions.Call.Triple

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}

theorem growthStore?_failed (s : KernelState) {inputs : StepInputs}
    (h : inputs.failingStackGrowth = some 0) : growthStore? s inputs = none := by
  simp [growthStore?, h]

theorem grownStep_of_none {positions : Tid → Option (Position img)} (th : Thread KernelData)
    {s : KernelState} {inputs : StepInputs} (h : growthStore? s inputs = none) :
    grownStep img positions th s inputs = .stuck := by
  simp [grownStep, h]

theorem grownStep_of_some {positions : Tid → Option (Position img)} (th : Thread KernelData)
    {s : KernelState} {inputs : StepInputs} {k : KernelData} (h : growthStore? s inputs = some k)
    (hspace : SpaceOk img k positions) (hstep : (th.withStore k).step img ≠ .stuck) :
    grownStep img positions th s inputs = (th.withStore k).step img := by
  simp [grownStep, h, hspace, hstep]

theorem grownStep_of_retry {positions : Tid → Option (Position img)} (th : Thread KernelData)
    {s : KernelState} {inputs : StepInputs} {grown repaired : KernelData}
    (hg : growthStore? s inputs = some grown) (sg : SpaceOk img grown positions)
    (stuck : (th.withStore grown).step img = .stuck)
    (hr : retryStore? s inputs = some repaired) (sr : SpaceOk img repaired positions) :
    grownStep img positions th s inputs = (th.withStore repaired).step img := by
  simp [grownStep, hg, sg, stuck, hr, sr]

theorem not_forAllInputs_dataPushPre {p : BitVec 64} {s : KernelState}
    (hunmapped : (Memory.space s.external).mappingAt? (pushAddr s).toNat = none) :
    ¬ForAllInputs (DataPushPre p) s := by
  intro h
  letI : Bindings := Profile.bindings 0
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := true)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel 0 true
  letI := dataModel 0 true
  have hpush : DataPushPre p s := h 0 true
  have hacc : Accessible .Memory_Write s.external (pushAddr s) 8 := hpush.write.mem
  obtain ⟨mapping, hmapping, -⟩ := hacc 0 (by decide)
  rw [Nat.add_zero, hunmapped] at hmapping
  exact nomatch hmapping

theorem run_exited {x : State img} {t : Tid} {th : Thread KernelData}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {inputs : StepInputs}
    (hgrown : ∀ th', grownStep img x.positions th x.machine inputs ≠ .next th')
    {m : KernelState} {events : List Event}
    (hengine : Engine.step Machine.Profile.platform x.machine (.run inputs) = .next m events)
    (hexit : (m.external.task? t).all (·.exitWork.isSome) = true) :
    step img K x (.run inputs) =
      match settle img K x.machine.external m x.positions with
      | some positions => .next ⟨m, positions⟩ events
      | none => .stuck := by
  have hown : ownPositions img x (.run inputs) m = some x.positions := by
    simp only [ownPositions, hcurrent, hpos, hstuck, runPositions, stuckPositions]
    cases hgs : grownStep img x.positions th x.machine inputs with
    | next th' => exact absurd hgs (hgrown th')
    | done o => simp [hexit]
    | kernel args mem r => simp [hexit]
    | stuck => simp [hexit]
  simp only [step, hengine, nextPositions, hown, Option.bind_some]
  rfl

theorem run_killed {x : State img} {t : Tid} {th : Thread KernelData}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {inputs : StepInputs}
    (hgrown : ∀ th', grownStep img x.positions th x.machine inputs ≠ .next th')
    {m : KernelState} {events : List Event}
    (hengine : Engine.step Machine.Profile.platform x.machine (.run inputs) = .next m events)
    (hgone : ∀ t', x.positions t' ≠ none → m.external.task? t' = none) :
    step img K x (.run inputs) = .next ⟨m, fun _ => none⟩ events ∧
      Agrees L ⟨m, fun _ => none⟩ := by
  have hexit : (m.external.task? t).all (·.exitWork.isSome) = true := by
    rw [hgone t (by rw [hpos]; exact Option.some_ne_none _)]
    rfl
  have hsettle : ∀ t', settleTask img K x.machine.external m t' (x.positions t') = some none := by
    intro t'
    cases hp : x.positions t' with
    | none => rfl
    | some pos => exact settleTask_gone (hgone t' (by rw [hp]; exact Option.some_ne_none _)) _
  refine ⟨?_, agrees_none m⟩
  rw [run_exited hcurrent hpos hstuck hgrown hengine hexit,
    settle_eq (f := fun _ => none) hsettle (fun ⟨_, _, hp⟩ => nomatch hp)]

theorem Agrees.run_grown {x : State img} (h : Agrees L x) {t : Tid} {th th' : Thread KernelData}
    {task : Task} (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.user th)) (htask : x.machine.external.task? t = some task)
    (huser : task.phase = .user) (hstuck : (th.withStore x.machine.external).step img = .stuck)
    {inputs : StepInputs} (hgrown : grownStep img x.positions th x.machine inputs = .next th')
    {u : KernelState}
    (hengine : Engine.step Machine.Profile.platform x.machine (.run inputs) = .next u [])
    (hrel : InstrRel L th' u) (hcurrent' : u.external.current = some t) {task' : Task}
    (htask' : u.external.task? t = some task') (huser' : task'.phase = .user)
    (hspace' : task'.space = task.space)
    (hothers : ∀ t', t' ≠ t → u.external.task? t' = x.machine.external.task? t') :
    step img K x (.run inputs) =
        .next ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ [] ∧
      u.external = th'.cursor.store ∧ At (K th') th'.cursor.scope u ∧
      Agrees L ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ := by
  obtain ⟨k, -, -, hkstep⟩ := grownStep_next hgrown
  obtain ⟨-, -, -, -, hsig, -⟩ := (h.tasks t _ hpos).user htask huser
  have hsigk : SignalsOk L (th.withStore k).stack := hsig
  have hres := L.resumes hrel.boundary
  have hsettle : ∀ t', settleTask img K x.machine.external u t'
      (setPosition x.positions t (some (.user th')) t') =
      some (setPosition (refreshAll u.external x.positions) t (some (.user th')) t') := by
    intro t'
    by_cases ht : t' = t
    · subst ht
      simp only [setPosition_same]
      rw [settleTask_current hcurrent' htask' huser'
        ⟨ReadyMidRepAt.thread (tsc := 0) (pageFaultPresent := true) hrel.ready hrel.fsgs,
          hrel.rep⟩ (ReadyMidRepAt.cpl (tsc := 0) (pageFaultPresent := true) hrel.ready) hres,
        Thread.withStore_eq_self hrel.store]
    · rw [setPosition_other _ _ ht, setPosition_other _ _ ht]
      exact settleTask_others h ht hcurrent hcurrent' (hothers t' ht)
  have hok : MachineOk img u (setPosition (refreshAll u.external x.positions) t
      (some (.user th'))) := by
    refine MachineOk.of_agrees h (setPosition_refreshAll_dom ⟨_, hpos⟩)
      (fun t' task₀ _ _ htask₀ => ?_) (fun sid _ hlifted => ?_)
      (fun _ => ReadyMidRepAt.processor (tsc := 0) (pageFaultPresent := true) hrel.ready)
      (fun _ => hrel.setup)
    · by_cases ht : t' = t
      · subst ht
        rw [htask] at htask₀
        cases htask₀
        exact ⟨task', htask', hspace'⟩
      · exact ⟨task₀, (hothers t' ht).trans htask₀, rfl⟩
    · obtain ⟨task₀, htask₀, hsid⟩ := hlifted t _ hpos
      rw [htask] at htask₀
      cases htask₀
      have hpresent : (u.external.space? task'.space).isSome = true := by
        obtain ⟨t₁, task₁, hcur₁, htask₁, -, hspace₁⟩ := hrel.user
        obtain rfl : t = t₁ := Option.some.inj (hcurrent'.symm.trans hcur₁)
        obtain rfl : task' = task₁ := Option.some.inj (htask'.symm.trans htask₁)
        exact hspace₁
      rw [← hsid, ← hspace']
      exact space_of_codeIn hcurrent' htask' hpresent hrel.code
  have hown : ownPositions img x (.run inputs) u =
      some (setPosition x.positions t (some (.user th'))) := by
    simp only [ownPositions, hcurrent, hpos, hstuck, runPositions, stuckPositions, hgrown]
  have hvm : step img K x (.run inputs) =
      .next ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ [] := by
    simp only [step, hengine, nextPositions, hown, Option.bind_some, settle_eq hsettle hok]
  refine ⟨hvm, hrel.store.symm, lift_at_of_install hres.2, ?_⟩
  exact Agrees.settle (base := setPosition x.positions t (some (.user th')))
    (resumeOk_setPosition h.tasks (.of_boundary hrel.boundary (hsigk.step hkstep)))
    (settle_eq hsettle hok)

theorem Agrees.accessFacts {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.user th)) (htask : x.machine.external.task? t = some task)
    (huser : task.phase = .user) {ib : List UInt8}
    (hcode : ∀ y ∈ codeRange x.machine.RIP ib, y ∈ img.code) (hne : 0 < ib.length)
    (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true) :
    InstrRel L (th.withStore x.machine.external) x.machine ∧ ReadyToStepAt 0 true x.machine ∧
      CodeAt x.machine.external x.machine.RIP ib ∧
      x.machine.RIP.toNat + ib.length ≤ Memory.userLimit ∧
      ∃ space, x.machine.external.space? task.space = some space := by
  have hrel := h.instrRel hcurrent hpos htask huser
  obtain ⟨hcodeAt, hlow⟩ := codeAt_of_codeIn (s := x.machine) (ib := ib) (hrel.code.mono hcode)
    hne hshort
  have hspace : (x.machine.external.space? task.space).isSome = true := by
    obtain ⟨t₁, task₁, hcur₁, htask₁, -, hspace₁⟩ := hrel.user
    obtain rfl : t = t₁ := Option.some.inj (hcurrent.symm.trans hcur₁)
    obtain rfl : task = task₁ := Option.some.inj (htask.symm.trans htask₁)
    exact hspace₁
  exact ⟨hrel, hrel.readyOf hcodeAt hlow hplain, hcodeAt, hlow,
    Option.isSome_iff_exists.mp hspace⟩

theorem growthStore?_push (s : KernelState) (length : Nat) (t : Tid) (task : Task)
    (inputs : StepInputs) {space : AddressSpace} (hcurrent : s.external.current = some t)
    (htask : s.external.task? t = some task) (huser : task.phase = .user) (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hfault : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (pushFault s length t task inputs.bits))
    (hspace : s.external.space? task.space = some space)
    (hunmapped : space.mappingAt? (pushAddr s).toNat = none)
    (hfails : inputs.failingStackGrowth ≠ some 0)
    {start count : Nat} {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (hgrows : StackGrowth.outcome s.external task.space ((s.external.limits? task).getD {})
      (pushAddr s).toNat = .grows start count permissions kind) :
    growthStore? s inputs = some (pushGrown s t task start count permissions kind) := by
  obtain ⟨ref, href, -⟩ := userExecution?_of hcurrent htask huser (by rw [hspace]; rfl)
  have hstops := run_push_stops s length t task ref { inputs with failingStackGrowth := some 0 }
    hcurrent hcpl hrefusal hfault hspace hunmapped (growStack?_failed _ _ _)
  unfold growthStore?
  simp only [hfails, ↓reduceIte, hcurrent, href, hstops]
  exact growStack?_push s length t task inputs.bits hgrows

theorem growthStore?_push_none (s : KernelState) (length : Nat) (t : Tid) (task : Task)
    (inputs : StepInputs) {space : AddressSpace} (hcurrent : s.external.current = some t)
    (htask : s.external.task? t = some task) (huser : task.phase = .user) (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hfault : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (pushFault s length t task inputs.bits))
    (hspace : s.external.space? task.space = some space)
    (hunmapped : space.mappingAt? (pushAddr s).toNat = none)
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome s.external task.space ((s.external.limits? task).getD {})
        (pushAddr s).toNat ≠ .grows start count permissions kind) :
    growthStore? s inputs = none := by
  rcases hfails with hfails | hrefused
  · exact growthStore?_failed s hfails
  · obtain ⟨ref, href, -⟩ := userExecution?_of hcurrent htask huser (by rw [hspace]; rfl)
    have hstops := run_push_stops s length t task ref { inputs with failingStackGrowth := some 0 }
      hcurrent hcpl hrefusal hfault hspace hunmapped (growStack?_failed _ _ _)
    unfold growthStore?
    split
    · rfl
    · simp only [hcurrent, href, hstops]
      exact growStack?_push_refused s length t task inputs.bits hrefused false

def storeAccessFaultState (s : KernelState) (length skip : Nat) (trace : List (String × String)) : KernelState :=
  {accessFaultState s length skip with traceEventsRev := trace ++ s.traceEventsRev}

theorem storeFault_no_growth_traced {s : KernelState} {inputs : StepInputs} {t : Tid} {task : Task}
    {space : AddressSpace} {proc : LinuxUser.Process} {length skip : Nat} {addr : BitVec 64} {trace : List (String × String)}
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (user : task.phase = .user) (cpl : s.CPL = 3) (mapped : s.external.space? task.space = some space)
    (unmapped : space.mappingAt? addr.toNat = none) (group : s.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (accepted : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (afterPageFault (storeAccessFaultState (attemptState s inputs.bits) length skip trace) t task addr 6))
    (nogrow : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome s.external task.space ((s.external.limits? task).getD {}) addr.toNat ≠
        .grows start count permissions kind) :
    let fault := storeAccessFaultState (attemptState s inputs.bits) length skip trace
    let stopped := afterPageFault fault t task addr 6
    let trap := pageFaultTrap {fault with CR2 := addr} 6
    growthStore? s inputs = none ∧ Engine.step Machine.Profile.platform s (.run inputs) =
      match Syscalls.runOutcome (stopped.external.clearUnkillable task.process) []
          (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
      | .ok result => .next {stopped with external := result.kernel} (.trap t trap :: result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop := by
  intro fault stopped trap
  have trapped : stopped.external.task? t = some {task with phase := .trapped trap} := by
    change (s.external.setTask t _).task? t = _
    rw [task?_setTask, ite_eq_left rfl]
  have refused (hf : ∀ start count permissions kind,
      StackGrowth.outcome s.external task.space ((s.external.limits? task).getD {}) addr.toNat ≠
        .grows start count permissions kind) (failed : Bool) :
      Attempt.growStack? stopped.external t trap failed = none := by
    cases hg : Attempt.growStack? stopped.external t trap failed with
    | none => rfl
    | some k =>
      obtain ⟨_, _, member, start, count, perm, kind, hm, outcome, _⟩ := growStack?_eq_some hg
      rw [trapped] at hm
      cases hm
      exact absurd outcome (hf start count perm kind)
  have grow : Attempt.growStack? stopped.external t trap (inputs.failingStackGrowth == some 0) =
      none := by
    rcases nogrow with failed | no
    · rw [failed]; exact growStack?_failed _ _ _
    · exact refused no _
  refine ⟨?_, engine_unmapped_stack_no_growth (fault := fault) current found user cpl mapped unmapped
    group fatal rfl grow accepted step⟩
  rcases nogrow with failed | no
  · exact growthStore?_failed s failed
  · obtain ⟨ref, href, _⟩ := userExecution?_of current found user (by rw [mapped]; rfl)
    have stops : Attempt.run Machine.Profile.platform s ref {inputs with failingStackGrowth := some 0} =
        .trap trap stopped := by
      exact run_unmapped_stops s t task ref _ fault addr current cpl accepted step mapped unmapped
        (growStack?_failed _ _ _)
    unfold growthStore?
    split
    · rfl
    · simp only [current, href, stops]
      exact refused no false

theorem storeFault_no_growth {s : KernelState} {inputs : StepInputs} {t : Tid} {task : Task}
    {space : AddressSpace} {proc : LinuxUser.Process} {length skip : Nat} {addr : BitVec 64}
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (user : task.phase = .user) (cpl : s.CPL = 3) (mapped : s.external.space? task.space = some space)
    (unmapped : space.mappingAt? addr.toNat = none) (group : s.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (accepted : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (afterPageFault (accessFaultState (attemptState s inputs.bits) length skip) t task addr 6))
    (nogrow : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome s.external task.space ((s.external.limits? task).getD {}) addr.toNat ≠
        .grows start count permissions kind) :
    let fault := accessFaultState (attemptState s inputs.bits) length skip
    let stopped := afterPageFault fault t task addr 6
    let trap := pageFaultTrap {fault with CR2 := addr} 6
    growthStore? s inputs = none ∧ Engine.step Machine.Profile.platform s (.run inputs) =
      match Syscalls.runOutcome (stopped.external.clearUnkillable task.process) []
          (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
      | .ok result => .next {stopped with external := result.kernel} (.trap t trap :: result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop :=
  storeFault_no_growth_traced (s := s) (inputs := inputs) (length := length) (skip := skip) (trace := [])
    current found user cpl mapped unmapped group fatal accepted step nogrow

theorem Agrees.push_killed_facts {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {proc : LinuxUser.Process}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    {ib : List UInt8}
    {length : Nat} (hcode : ∀ y ∈ codeRange x.machine.RIP ib, y ∈ img.code)
    (hne : 0 < ib.length) (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true)
    (hrefuse : ∀ k : KernelData, CodeAt k x.machine.RIP ib →
      refusal (Attempt.fetch k) x.machine.RIP = none)
    (hfault : ∀ tsc pf bits, ReadyToStepAt tsc pf x.machine →
      StepAt tsc pf (attemptState x.machine bits) (pushFault x.machine length t task bits))
    (hunmapped : x.machine.external.mappingAt? task.space (pushAddr x.machine).toNat = none)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    {inputs : StepInputs}
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (pushAddr x.machine).toNat ≠ .grows start count permissions kind) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) =
      (match Syscalls.runOutcome
          ((pushFault x.machine length t task inputs.bits).external.clearUnkillable task.process) []
          (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
      | .ok result => .next { pushFault x.machine length t task inputs.bits with
          external := result.kernel } (.trap t (pushTrap x.machine) :: result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop) ∧
    ∀ th', grownStep img x.positions th x.machine inputs ≠ .next th' := by
  obtain ⟨-, hready, hcodeAt, -, space, hspace⟩ :=
    h.accessFacts hcurrent hpos htask huser hcode hne hshort hplain
  have hready' : ReadyToStepAt inputs.tsc inputs.pageFaultPresent x.machine := hready.of_inputs
  have hcpl : x.machine.CPL = 3 := ReadyToStepAt.cpl hready
  have hunmapped' : space.mappingAt? (pushAddr x.machine).toNat = none := by
    simpa [KernelData.mappingAt?, hspace] using hunmapped
  have hrefusal := hrefuse x.machine.external hcodeAt
  have hstep := hfault _ _ inputs.bits hready'
  have hgrow : Attempt.growStack? (pushFault x.machine length t task inputs.bits).external t
      (pushTrap x.machine) (inputs.failingStackGrowth == some 0) = none := by
    rcases hfails with hf | hrefused
    · rw [hf]
      exact growStack?_failed _ _ _
    · exact growStack?_push_refused x.machine length t task inputs.bits hrefused _
  have hnone := growthStore?_push_none x.machine length t task inputs hcurrent htask huser hcpl
    hrefusal hstep hspace hunmapped' hfails
  exact ⟨engine_unmapped_stack_no_growth (fault := pushFaultState
    (attemptState x.machine inputs.bits) length) hcurrent htask huser hcpl hspace hunmapped' hproc
    hfatal rfl hgrow hrefusal hstep, fun th' => by rw [grownStep_of_none th hnone]; exact nofun⟩

theorem Agrees.run_push_killed {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {proc : LinuxUser.Process}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {ib : List UInt8}
    {length : Nat} (hcode : ∀ y ∈ codeRange x.machine.RIP ib, y ∈ img.code)
    (hne : 0 < ib.length) (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true)
    (hrefuse : ∀ k : KernelData, CodeAt k x.machine.RIP ib →
      refusal (Attempt.fetch k) x.machine.RIP = none)
    (hfault : ∀ tsc pf bits, ReadyToStepAt tsc pf x.machine →
      StepAt tsc pf (attemptState x.machine bits) (pushFault x.machine length t task bits))
    (hunmapped : x.machine.external.mappingAt? task.space (pushAddr x.machine).toNat = none)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    {inputs : StepInputs}
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (pushAddr x.machine).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushFault x.machine length t task inputs.bits).external.clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hexit : (result.kernel.task? t).all (·.exitWork.isSome) = true) :
    let m : KernelState := { pushFault x.machine length t task inputs.bits with
      external := result.kernel }
    step img K x (.run inputs) =
      match VM.settle img K x.machine.external m x.positions with
      | some positions => .next ⟨m, positions⟩ (.trap t (pushTrap x.machine) :: result.events)
      | none => .stuck := by
  obtain ⟨hengine, hgrown⟩ := h.push_killed_facts hcurrent hpos htask huser hcode hne hshort
    hplain hrefuse hfault hunmapped hproc hfatal hfails
  rw [hfate] at hengine
  exact run_exited hcurrent hpos hstuck hgrown hengine hexit

theorem Agrees.run_push_killed_retired {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {proc : LinuxUser.Process}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {ib : List UInt8}
    {length : Nat} (hcode : ∀ y ∈ codeRange x.machine.RIP ib, y ∈ img.code)
    (hne : 0 < ib.length) (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true)
    (hrefuse : ∀ k : KernelData, CodeAt k x.machine.RIP ib →
      refusal (Attempt.fetch k) x.machine.RIP = none)
    (hfault : ∀ tsc pf bits, ReadyToStepAt tsc pf x.machine →
      StepAt tsc pf (attemptState x.machine bits) (pushFault x.machine length t task bits))
    (hunmapped : x.machine.external.mappingAt? task.space (pushAddr x.machine).toNat = none)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    {inputs : StepInputs}
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (pushAddr x.machine).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushFault x.machine length t task inputs.bits).external.clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    let m : KernelState := { pushFault x.machine length t task inputs.bits with
      external := result.kernel }
    step img K x (.run inputs) =
        .next ⟨m, fun _ => none⟩ (.trap t (pushTrap x.machine) :: result.events) ∧
      Agrees L ⟨m, fun _ => none⟩ := by
  obtain ⟨hengine, hgrown⟩ := h.push_killed_facts hcurrent hpos htask huser hcode hne hshort
    hplain hrefuse hfault hunmapped hproc hfatal hfails
  rw [hfate] at hengine
  exact run_killed hcurrent hpos hstuck hgrown hengine fun t' hlifted => by
    obtain ⟨pos, hpos'⟩ := Option.ne_none_iff_exists'.mp hlifted
    exact hgone t' pos hpos'

theorem Agrees.run_push_grows_current (hrun : RunRule L) {x : State img} (h : Agrees L x)
    {t : Tid}
    {th th' : Thread KernelData} {task : Task}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {ib : List UInt8}
    {length : Nat} (hcode : ∀ y ∈ codeRange x.machine.RIP ib, y ∈ img.code)
    (hne : 0 < ib.length) (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true)
    (hrefuse : ∀ k : KernelData, CodeAt k x.machine.RIP ib →
      refusal (Attempt.fetch k) x.machine.RIP = none)
    (hfault : ∀ tsc pf bits, ReadyToStepAt tsc pf x.machine →
      StepAt tsc pf (attemptState x.machine bits) (pushFault x.machine length t task bits))
    {pre : KernelState → Prop} {e : KernelState → Effect}
    (heffect : ∀ tsc pf, StepEffectAt tsc pf pre (codeRange x.machine.RIP ib) e)
    (hunmapped : x.machine.external.mappingAt? task.space (pushAddr x.machine).toNat = none)
    {inputs : StepInputs} (hfails : inputs.failingStackGrowth ≠ some 0)
    {start count : Nat} {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (pushAddr x.machine).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img (pushGrown x.machine t task start count permissions kind) x.positions)
    (hpre : ∀ bits, pre (clearRF (accessRetryState x.machine length (pushAddr x.machine) t task
      (pushGrown x.machine t task start count permissions kind) bits)))
    (hthread : (th.withStore (pushGrown x.machine t task start count permissions kind)).step img =
      .next th') :
    ∃ u, step img K x (.run inputs) =
        .next ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ [] ∧
      u.external = th'.cursor.store ∧ At (K th') th'.cursor.scope u ∧
      Agrees L ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ ∧
      u.external.current = some t ∧ u.external.task? t = some { task with phase := .user } := by
  obtain ⟨hrel, hready, hcodeAt, -, space, hspace⟩ :=
    h.accessFacts hcurrent hpos htask huser hcode hne hshort hplain
  have hready' : ReadyToStepAt inputs.tsc inputs.pageFaultPresent x.machine := hready.of_inputs
  have hcpl : x.machine.CPL = 3 := ReadyToStepAt.cpl hready
  have hunmapped' : space.mappingAt? (pushAddr x.machine).toNat = none := by
    simpa [KernelData.mappingAt?, hspace] using hunmapped
  have hrefusal := hrefuse x.machine.external hcodeAt
  have hstep := hfault _ _ inputs.bits hready'
  have hkcur := (pushGrown_current x.machine t task start count permissions kind).trans hcurrent
  have hktask : (pushGrown x.machine t task start count permissions kind).task? t =
      some { task with phase := .user } := by
    rw [pushGrown_task?]
    simp
  obtain ⟨sid, hcodeK, hlifted⟩ := hspaceOk
  obtain ⟨task'', htask'', hsid⟩ := hlifted t _ hpos
  rw [hktask] at htask''
  cases htask''
  have hgrownSpace : ((pushGrown x.machine t task start count permissions kind).space?
      task.space).isSome = true := by
    obtain ⟨space', hs, -⟩ := hcodeK
    rw [← hsid] at hs
    rw [show task.space = ({ task with phase := .user } : Task).space from rfl, hs]
    rfl
  have hcodeIn : CodeIn img.code { x.machine with
      external := pushGrown x.machine t task start count permissions kind } :=
    codeIn_of_space (m := { x.machine with
      external := pushGrown x.machine t task start count permissions kind }) hkcur hktask hsid
      hcodeK
  have hrefusalK := hrefuse _ (codeAt_of_codeIn (s := { x.machine with
    external := pushGrown x.machine t task start count permissions kind }) (ib := ib)
    (hcodeIn.mono hcode) hne hshort).1
  have hstore := growthStore?_push x.machine length t task inputs hcurrent htask huser hcpl
    hrefusal hstep hspace hunmapped' hfails hgrows
  have hgrown : grownStep img x.positions th x.machine inputs = .next th' := by
    rw [grownStep_of_some th hstore ⟨sid, hcodeK, hlifted⟩ (by rw [hthread]; exact nofun), hthread]
  have hreadyR := accessRetryState_ready inputs.tsc inputs.pageFaultPresent x.machine length
    (pushAddr x.machine) t task (pushGrown x.machine t task start count permissions kind)
    (pushRetryBits length inputs.bits) hready'
  obtain ⟨refK, hrefK, -⟩ := userExecution?_of
    (k := (clearRF (accessRetryState x.machine length (pushAddr x.machine) t task
      (pushGrown x.machine t task start count permissions kind)
      (pushRetryBits length inputs.bits))).external) hkcur hktask rfl hgrownSpace
  obtain ⟨u, hstepu, hreadyu, hholds⟩ :=
    letI : Bindings := Profile.bindings inputs.tsc
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
    letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel inputs.tsc inputs.pageFaultPresent
    heffect inputs.tsc inputs.pageFaultPresent _ hreadyR (hcodeIn.mono hcode)
      (hpre (pushRetryBits length inputs.bits))
  have hsameR : SameTasks (pushGrown x.machine t task start count permissions kind)
      u.external := by
    obtain ⟨backing, hbacking⟩ := hholds.agrees.grow
    exact ⟨by rw [hbacking]; rfl, by rw [hbacking]; rfl, by rw [hbacking]; rfl,
      by rw [hbacking]; rfl⟩
  have hclass : Attempt.classify t u = .completed u := classify_of_ready refK hreadyu hsameR
  have hretry : StepAt inputs.tsc inputs.pageFaultPresent
      (accessRetryState x.machine length (pushAddr x.machine) t task
        (pushGrown x.machine t task start count permissions kind)
        (pushRetryBits length inputs.bits)) u := by
    letI : Bindings := Profile.bindings inputs.tsc
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
    letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel inputs.tsc inputs.pageFaultPresent
    have hr : ReadyToStep (clearRF (accessRetryState x.machine length (pushAddr x.machine) t task
      (pushGrown x.machine t task start count permissions kind)
      (pushRetryBits length inputs.bits))) := hreadyR
    exact (step_clearRF _ hr.readyToStepCore).trans hstepu
  obtain ⟨ref, href, -⟩ := userExecution?_of hcurrent htask huser (by rw [hspace]; rfl)
  have hgrow : Attempt.growStack? (pushFault x.machine length t task inputs.bits).external t
      (pushTrap x.machine) (inputs.failingStackGrowth == some 0) =
        some (pushGrown x.machine t task start count permissions kind) := by
    have hf : (inputs.failingStackGrowth == some 0) = false := by
      cases hfs : inputs.failingStackGrowth == some 0
      · rfl
      · exact absurd (beq_iff_eq.mp hfs) hfails
    rw [hf]
    exact growStack?_push x.machine length t task inputs.bits hgrows
  have hengine := engineStep_accessRetry x.machine u t ref inputs length 336 (pushAddr x.machine)
    task (pushGrown x.machine t task start count permissions kind) hcurrent href hcpl hrefusal hstep
    (repairWrite?_afterPageFault hspace hunmapped' rfl) hgrow hrefusalK hretry hclass
  have hengineR := engineStep_of_ready _ u t refK
    { inputs with bits := pushRetryBits length inputs.bits } hrefK hreadyR hrefusalK hstepu hreadyu
    hsameR
  have hrelR := accessRetry_instrRel L hrel hready length (pushAddr x.machine) t task
    (pushGrown x.machine t task start count permissions kind) (pushRetryBits length inputs.bits)
    ⟨t, _, hkcur, hktask, rfl, hgrownSpace⟩ hcodeIn
  obtain ⟨u', hengine', hrel', hsame⟩ := hrun _ th' _ hrelR hthread
    { inputs with bits := pushRetryBits length inputs.bits }
  rw [hengineR] at hengine'
  obtain rfl : u = u' := by injection hengine'
  have hcur' : u.external.current = some t := hsame.current.trans hkcur
  have htasks : ∀ t', u.external.task? t' =
      (pushGrown x.machine t task start count permissions kind).task? t' := fun t' => by
    unfold KernelData.task?
    rw [hsame.tasks]
    rfl
  obtain ⟨hvm, hstore', hat', hagree⟩ := h.run_grown hcurrent hpos htask huser hstuck hgrown
    hengine hrel' hcur' ((htasks t).trans hktask) rfl rfl fun t' ht => by
      rw [htasks, pushGrown_task?]
      simp [Ne.symm ht]
  exact ⟨u, hvm, hstore', hat', hagree, hcur', (htasks t).trans hktask⟩

theorem Agrees.run_push_grows (hrun : RunRule L) {x : State img} (h : Agrees L x) {t : Tid}
    {th th' : Thread KernelData} {task : Task}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {ib : List UInt8}
    {length : Nat} (hcode : ∀ y ∈ codeRange x.machine.RIP ib, y ∈ img.code)
    (hne : 0 < ib.length) (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true)
    (hrefuse : ∀ k : KernelData, CodeAt k x.machine.RIP ib →
      refusal (Attempt.fetch k) x.machine.RIP = none)
    (hfault : ∀ tsc pf bits, ReadyToStepAt tsc pf x.machine →
      StepAt tsc pf (attemptState x.machine bits) (pushFault x.machine length t task bits))
    {pre : KernelState → Prop} {e : KernelState → Effect}
    (heffect : ∀ tsc pf, StepEffectAt tsc pf pre (codeRange x.machine.RIP ib) e)
    (hunmapped : x.machine.external.mappingAt? task.space (pushAddr x.machine).toNat = none)
    {inputs : StepInputs} (hfails : inputs.failingStackGrowth ≠ some 0)
    {start count : Nat} {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (pushAddr x.machine).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img (pushGrown x.machine t task start count permissions kind) x.positions)
    (hpre : ∀ bits, pre (clearRF (accessRetryState x.machine length (pushAddr x.machine) t task
      (pushGrown x.machine t task start count permissions kind) bits)))
    (hthread : (th.withStore (pushGrown x.machine t task start count permissions kind)).step img =
      .next th') :
    ∃ u, step img K x (.run inputs) =
        .next ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ [] ∧
      u.external = th'.cursor.store ∧ At (K th') th'.cursor.scope u ∧
      Agrees L ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ := by
  obtain ⟨u, hvm, hstore, hat, hagree, -⟩ := h.run_push_grows_current hrun hcurrent hpos htask
    huser hstuck hcode hne hshort hplain hrefuse hfault heffect hunmapped hfails hgrows hspaceOk
    hpre hthread
  exact ⟨u, hvm, hstore, hat, hagree⟩

theorem refusal_call_rel32 (rip : BitVec 64) (disp : BitVec 32) (k : KernelData)
    (hcode : CodeAt k rip (0xE8 :: immBytes 32 disp)) (hlow : rip.toNat + 5 ≤ Memory.userLimit) :
    refusal (Attempt.fetch k) rip = none :=
  refusal_of_codeAt_legacy0 ({ (default : KernelState) with RIP := rip, external := k }) [] 0xE8
    (immBytes 32 disp) (by simp) (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by decide)
    hcode hlow

theorem Agrees.run_call_rel32_killed {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {proc : LinuxUser.Process}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {disp : BitVec 32}
    (hcall : ∀ y ∈ codeRange x.machine.RIP (0xE8 :: immBytes 32 disp), y ∈ img.code)
    (htarget : (BitVec.add (BitVec.add x.machine.RIP 5#64) (disp.signExtend 64)).toNat <
      Memory.userLimit)
    (hbound : (pushAddr x.machine).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (pushAddr x.machine).toNat % BackingStore.pageSize)
    (hunmapped : x.machine.external.mappingAt? task.space (pushAddr x.machine).toNat = none)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    {inputs : StepInputs}
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (pushAddr x.machine).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushFault x.machine 5 t task inputs.bits).external.clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hexit : (result.kernel.task? t).all (·.exitWork.isSome) = true) :
    let m : KernelState := { pushFault x.machine 5 t task inputs.bits with external := result.kernel }
    step img K x (.run inputs) =
      match VM.settle img K x.machine.external m x.positions with
      | some positions => .next ⟨m, positions⟩ (.trap t (pushTrap x.machine) :: result.events)
      | none => .stuck := by
  obtain ⟨-, -, hcodeAt, hlow, space, hspace⟩ :=
    h.accessFacts hcurrent hpos htask huser hcall (Nat.zero_lt_succ _)
      (by change 5 < 2 ^ 32; decide) rfl
  have hunmapped' : space.mappingAt? (pushAddr x.machine).toNat = none := by
    simpa [KernelData.mappingAt?, hspace] using hunmapped
  exact h.run_push_killed (length := 5) hcurrent hpos htask huser hstuck hcall (Nat.zero_lt_succ _)
    (by change 5 < 2 ^ 32; decide) rfl (fun k hk => refusal_call_rel32 _ disp k hk hlow)
    (fun tsc pf bits hr => call_rel32_unmapped tsc pf (attemptState x.machine bits) t task disp
      space (ReadyToStepAt.attemptState hr bits) hcurrent htask huser hcodeAt hlow htarget hbound
      hpage (by simp [KernelData.currentSpace?, KernelData.currentTask?, hcurrent, htask, hspace])
      hunmapped')
    hunmapped hproc hfatal hfails hfate hexit

theorem Agrees.run_call_rel32_killed_retired {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {proc : LinuxUser.Process}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {disp : BitVec 32}
    (hcall : ∀ y ∈ codeRange x.machine.RIP (0xE8 :: immBytes 32 disp), y ∈ img.code)
    (htarget : (BitVec.add (BitVec.add x.machine.RIP 5#64) (disp.signExtend 64)).toNat <
      Memory.userLimit)
    (hbound : (pushAddr x.machine).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (pushAddr x.machine).toNat % BackingStore.pageSize)
    (hunmapped : x.machine.external.mappingAt? task.space (pushAddr x.machine).toNat = none)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    {inputs : StepInputs}
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (pushAddr x.machine).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushFault x.machine 5 t task inputs.bits).external.clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    let m : KernelState := { pushFault x.machine 5 t task inputs.bits with external := result.kernel }
    step img K x (.run inputs) =
        .next ⟨m, fun _ => none⟩ (.trap t (pushTrap x.machine) :: result.events) ∧
      Agrees L ⟨m, fun _ => none⟩ := by
  obtain ⟨-, -, hcodeAt, hlow, space, hspace⟩ :=
    h.accessFacts hcurrent hpos htask huser hcall (Nat.zero_lt_succ _)
      (by change 5 < 2 ^ 32; decide) rfl
  have hunmapped' : space.mappingAt? (pushAddr x.machine).toNat = none := by
    simpa [KernelData.mappingAt?, hspace] using hunmapped
  exact h.run_push_killed_retired (length := 5) hcurrent hpos htask huser hstuck hcall (Nat.zero_lt_succ _)
    (by change 5 < 2 ^ 32; decide) rfl (fun k hk => refusal_call_rel32 _ disp k hk hlow)
    (fun tsc pf bits hr => call_rel32_unmapped tsc pf (attemptState x.machine bits) t task disp
      space (ReadyToStepAt.attemptState hr bits) hcurrent htask huser hcodeAt hlow htarget hbound
      hpage (by simp [KernelData.currentSpace?, KernelData.currentTask?, hcurrent, htask, hspace])
      hunmapped')
    hunmapped hproc hfatal hfails hfate hgone

theorem Agrees.run_call_rel32_grows (hrun : RunRule L) {x : State img} (h : Agrees L x) {t : Tid}
    {th th' : Thread KernelData} {task : Task}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstuck : (th.withStore x.machine.external).step img = .stuck) {disp : BitVec 32}
    (hcall : ∀ y ∈ codeRange x.machine.RIP (0xE8 :: immBytes 32 disp), y ∈ img.code)
    (htarget : (BitVec.add (BitVec.add x.machine.RIP 5#64) (disp.signExtend 64)).toNat <
      Memory.userLimit)
    (hbound : (pushAddr x.machine).toNat + 8 ≤ Memory.userLimit)
    (hpage : 8 ≤ BackingStore.pageSize - (pushAddr x.machine).toNat % BackingStore.pageSize)
    (hunmapped : x.machine.external.mappingAt? task.space (pushAddr x.machine).toNat = none)
    {inputs : StepInputs} (hfails : inputs.failingStackGrowth ≠ some 0)
    {start count : Nat} {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (pushAddr x.machine).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img (pushGrown x.machine t task start count permissions kind) x.positions)
    (hwrite : Accessible .Memory_Write (pushGrown x.machine t task start count permissions kind)
      (pushAddr x.machine) 8)
    (hthread : (th.withStore (pushGrown x.machine t task start count permissions kind)).step img =
      .next th') :
    ∃ u, step img K x (.run inputs) =
        .next ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ [] ∧
      u.external = th'.cursor.store ∧ At (K th') th'.cursor.scope u ∧
      Agrees L ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ := by
  obtain ⟨-, -, hcodeAt, hlow, space, hspace⟩ :=
    h.accessFacts hcurrent hpos htask huser hcall (Nat.zero_lt_succ _)
      (by change 5 < 2 ^ 32; decide) rfl
  have hunmapped' : space.mappingAt? (pushAddr x.machine).toNat = none := by
    simpa [KernelData.mappingAt?, hspace] using hunmapped
  have hpre : ∀ bits, ForAllInputs (DataPushPre x.machine.RIP) (clearRF (accessRetryState
      x.machine 5 (pushAddr x.machine) t task
      (pushGrown x.machine t task start count permissions kind) bits)) := by
    intro bits tsc pf
    letI : Bindings := Profile.bindings tsc
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := pf)⟩
    letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    exact ⟨rfl, ⟨hbound, hwrite, trivial⟩⟩
  exact h.run_push_grows hrun (length := 5) hcurrent hpos htask huser hstuck hcall
    (Nat.zero_lt_succ _) (by change 5 < 2 ^ 32; decide) rfl
    (fun k hk => refusal_call_rel32 _ disp k hk hlow)
    (fun tsc pf bits hr => call_rel32_unmapped tsc pf (attemptState x.machine bits) t task disp
      space (ReadyToStepAt.attemptState hr bits) hcurrent htask huser hcodeAt hlow htarget hbound
      hpage (by simp [KernelData.currentSpace?, KernelData.currentTask?, hcurrent, htask, hspace])
      hunmapped')
    (StepEffectAt.of_models fun hl =>
      call_rel32_effect_step_data x.machine.RIP disp (by rw [hl]; exact htarget))
    hunmapped hfails hgrows hspaceOk hpre hthread

end LinuxUserProofs.VM
