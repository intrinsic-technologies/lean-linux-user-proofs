import LinuxUserProofs.VM.Agrees
import LinuxUserProofs.Instructions.Syscall
import LinuxUserProofs.Instructions.Hlt

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform LinuxUserProofs.Syscall

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {k₀ : KernelData}

theorem Thread.withStore_eq_self {σ : Type} {t : Thread σ} {m : σ} (h : t.cursor.store = m) :
    t.withStore m = t := by
  obtain ⟨fn, label, index, ⟨scope, body, store⟩, stack⟩ := t
  dsimp only at h
  subst h
  rfl

theorem Resume.settle_thread {mem : KernelData} {c : ThreadContext} {t : Thread KernelData}
    (h : Thread.resumes img K t c) :
    Resume.settle img K mem c (.thread t) = some (t.withStore mem) := by
  simp [Resume.settle, h]

theorem Resume.settle_cont {mem : KernelData} {c : ThreadContext} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} (h : img.blockAddr f cont = some c.RIP) :
    Resume.settle img K mem c (.block f site cont s) =
      Thread.enter img f cont (argsOf c) mem s := by
  simp [Resume.settle, h]

theorem Resume.not_atBlock_thread {t : Thread KernelData} {a : BitVec 64} :
    ¬Resume.atBlock img (.thread t) a :=
  nofun

theorem settleTask_user {m : KernelState} {t : Tid} {task : Task} {c : ThreadContext}
    {pos : Position img} (htask : m.external.task? t = some task)
    (hc : userContext? m t task.phase = some c) (hready : ThreadReadyIn img.code c)
    (hcpl : task.phase = .user → m.CPL = 3)
    (hamb : ¬(Resume.atBlock img pos.resume c.RIP ∧
      HandlerEvidence k₀ m.external t pos.resume c)) :
    settleTask img K k₀ m t (some pos) =
      (Resume.settle img K m.external c pos.resume).map fun t' => some (.user t') := by
  simp only [settleTask, htask, hc]
  rw [ite_eq_left ⟨hready, hcpl, hamb⟩]

theorem settleTask_ambiguous {m : KernelState} {t : Tid} {task : Task} {c : ThreadContext}
    {pos : Position img} (htask : m.external.task? t = some task)
    (hc : userContext? m t task.phase = some c) (hat : Resume.atBlock img pos.resume c.RIP)
    (hhandler : HandlerEvidence k₀ m.external t pos.resume c) :
    settleTask img K k₀ m t (some pos) = none := by
  simp only [settleTask, htask, hc]
  rw [ite_eq_right fun h => absurd ⟨hat, hhandler⟩ h.2.2]

theorem step_stuck_of_ambiguous {x : State img} {d : Decision} {m : KernelState}
    {events : List Event} {base : Tid → Option (Position img)} {t : Tid} {r : Resume KernelData}
    {task : Task} {c : ThreadContext}
    (hengine : Engine.step Machine.Profile.platform x.machine d = .next m events)
    (hown : ownPositions img x d m = some base) (hpos : base t = some (.kernel r))
    (htask : m.external.task? t = some task) (hc : userContext? m t task.phase = some c)
    (hat : Resume.atBlock img r c.RIP)
    (hhandler : HandlerEvidence x.machine.external m.external t r c) :
    step img K x d = .stuck := by
  have hnot : ¬∀ t', (settleTask img K x.machine.external m t' (base t')).isSome := fun hall => by
    have h := hall t
    rw [hpos, settleTask_ambiguous (pos := .kernel r) htask hc hat hhandler] at h
    exact absurd h (by simp)
  have hnone : settle img K x.machine.external m base = none := by
    unfold settle
    split
    · rename_i hall
      exact absurd hall hnot
    · rfl
  simp only [step, hengine, nextPositions, hown, Option.bind_some, hnone]

theorem settleTask_kernel {m : KernelState} {t : Tid} {task : Task} {r : Resume KernelData}
    (htask : m.external.task? t = some task) (hc : userContext? m t task.phase = none) :
    settleTask img K k₀ m t (some (.kernel r)) = some (some (.kernel r)) := by
  simp only [settleTask, htask, hc]

theorem settleTask_exiting {m : KernelState} {t : Tid} {task : Task} {work : Task.ExitWork}
    (htask : m.external.task? t = some task) (phase : task.phase = .exiting work)
    (pos : Option (Position img)) :
    settleTask img K k₀ m t pos = some (pos.map fun p => .kernel p.resume) := by
  cases pos with
  | none => rfl
  | some pos => cases pos <;> simp [settleTask, htask, phase, userContext?, Task.exitWork]

theorem settleTask_gone {m : KernelState} {t : Tid} (htask : m.external.task? t = none)
    (pos : Option (Position img)) : settleTask img K k₀ m t pos = some none := by
  cases pos with
  | none => rfl
  | some pos => simp only [settleTask, htask]

theorem settleTask_current {m : KernelState} {t : Tid} {task : Task} {th : Thread KernelData}
    (hcurrent : m.external.current = some t) (htask : m.external.task? t = some task)
    (huser : task.phase = .user) (hready : ThreadReadyIn img.code (ThreadContext.capture m))
    (hcpl : m.CPL = 3) (hres : Thread.resumes img K th (ThreadContext.capture m)) :
    settleTask img K k₀ m t (some (.user th)) = some (some (.user (th.withStore m.external))) := by
  rw [settleTask_user htask (by rw [huser]; exact userContext?_user hcurrent) hready
    (fun _ => hcpl) fun h => Resume.not_atBlock_thread h.1]
  simp [Resume.settle_thread hres]

theorem settleTask_quiet {m₀ m : KernelState} {t : Tid} {pos : Position img}
    (h : TaskAgrees L m₀ t pos) (htask : m.external.task? t = m₀.external.task? t)
    (hne : m₀.external.current ≠ some t) (hne' : m.external.current ≠ some t) :
    settleTask img K k₀ m t (some pos) = some (some (pos.refresh m.external)) := by
  cases pos with
  | user th =>
    obtain ⟨task, c, htask₀, hc, hready, hb, -, -, -⟩ := h
    have hc' : userContext? m t task.phase = some c := by
      rw [userContext?_of_not_current _ hne hne']; exact hc
    have hcpl : task.phase = .user → m.CPL = 3 := by
      intro huser
      rw [huser] at hc
      simp [userContext?, hne] at hc
    rw [settleTask_user (htask.trans htask₀) hc' hready hcpl fun h => Resume.not_atBlock_thread h.1]
    simp [Resume.settle_thread (L.resumes hb)]
  | kernel r =>
    obtain ⟨task, htask₀, hc, -⟩ := h
    exact settleTask_kernel (htask.trans htask₀)
      (by rw [userContext?_of_not_current _ hne hne']; exact hc)

theorem settleTask_others {x : State img} (h : Agrees L x) {m : KernelState} {t t' : Tid}
    (ht : t' ≠ t) (hcurrent : x.machine.external.current = some t)
    (hcurrent' : m.external.current = some t)
    (htask : m.external.task? t' = x.machine.external.task? t') :
    settleTask img K k₀ m t' (x.positions t') = some ((refreshAll m.external x.positions) t') := by
  cases hp : x.positions t' with
  | none => simp only [refreshAll, hp, Option.map_none]; rfl
  | some pos =>
    simp only [refreshAll, hp, Option.map_some]
    refine settleTask_quiet (h.tasks t' pos hp) htask ?_ ?_
    · rw [hcurrent]; exact fun e => ht (Option.some.inj e).symm
    · rw [hcurrent']; exact fun e => ht (Option.some.inj e).symm

theorem MachineOk.of_agrees {x : State img} (h : Agrees L x) {m : KernelState}
    {positions : Tid → Option (Position img)}
    (hdom : ∀ t pos, positions t = some pos → ∃ pos₀, x.positions t = some pos₀)
    (hspaces : ∀ t task pos₀, x.positions t = some pos₀ → x.machine.external.task? t = some task →
      ∃ task', m.external.task? t = some task' ∧ task'.space = task.space)
    (hcode : ∀ sid, CodeInSpace img x.machine.external sid →
      (∀ t pos, x.positions t = some pos →
        ∃ task, x.machine.external.task? t = some task ∧ task.space = sid) →
      CodeInSpace img m.external sid)
    (hproc : ProcessorReady x.machine → ProcessorReady m)
    (hsetup : SyscallSetup x.machine → SyscallSetup m) : MachineOk img m positions := by
  rintro ⟨t, pos, hpos⟩
  obtain ⟨pos₀, hpos₀⟩ := hdom t pos hpos
  obtain ⟨⟨sid, hcodeSpace, hlifted⟩, hp, hs⟩ := h.machine ⟨t, pos₀, hpos₀⟩
  refine ⟨⟨sid, hcode sid hcodeSpace hlifted, fun t' pos' hpos' => ?_⟩, hproc hp, hsetup hs⟩
  obtain ⟨pos₁, hpos₁⟩ := hdom t' pos' hpos'
  obtain ⟨task, htask, hsid⟩ := hlifted t' pos₁ hpos₁
  obtain ⟨task', htask', hspace⟩ := hspaces t' task pos₁ hpos₁ htask
  exact ⟨task', htask', hspace.trans hsid⟩

theorem setPosition_refreshAll_dom {positions : Tid → Option (Position img)} {mem : KernelData}
    {t : Tid} {p : Position img} (hp : ∃ p₀, positions t = some p₀) :
    ∀ t' pos, setPosition (refreshAll mem positions) t (some p) t' = some pos →
      ∃ pos₀, positions t' = some pos₀ := by
  intro t' pos hpos
  by_cases ht : t' = t
  · subst ht; exact hp
  · rw [setPosition_other _ _ ht] at hpos
    simp only [refreshAll, Option.map_eq_some_iff] at hpos
    obtain ⟨pos₀, hpos₀, -⟩ := hpos
    exact ⟨pos₀, hpos₀⟩

theorem Agrees.run_ordinary (hrun : RunRule L) {x : State img} (h : Agrees L x) {t : Tid}
    {th th' : Thread KernelData} {task : Task} (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.user th)) (htask : x.machine.external.task? t = some task)
    (huser : task.phase = .user)
    (hstep : (th.withStore x.machine.external).step img = .next th') (inputs : StepInputs) :
    ∃ u, step img K x (.run inputs) =
        .next ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ [] ∧
      Engine.step Machine.Profile.platform x.machine (.run inputs) = .next u [] ∧
      u.external = th'.cursor.store ∧ At (K th') th'.cursor.scope u ∧
      Agrees L ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ := by
  have hrel := h.instrRel hcurrent hpos htask huser
  obtain ⟨u, hengine, hrel', hsame⟩ := hrun _ _ _ hrel hstep inputs
  have hcurrent' : u.external.current = some t := hsame.current.trans hcurrent
  have htasks : ∀ t', u.external.task? t' = x.machine.external.task? t' := fun t' => by
    unfold KernelData.task?; rw [hsame.tasks]
  have hres := L.resumes hrel'.boundary
  have hsettle : ∀ t', settleTask img K x.machine.external u t'
      (setPosition x.positions t (some (.user th')) t') =
      some (setPosition (refreshAll u.external x.positions) t (some (.user th')) t') := by
    intro t'
    by_cases ht : t' = t
    · subst ht
      simp only [setPosition_same]
      rw [settleTask_current hcurrent' ((htasks t').trans htask) huser
        ⟨ReadyMidRepAt.thread (tsc := 0) (pageFaultPresent := true) hrel'.ready hrel'.fsgs,
          hrel'.rep⟩ (ReadyMidRepAt.cpl (tsc := 0) (pageFaultPresent := true) hrel'.ready) hres,
        Thread.withStore_eq_self hrel'.store]
    · rw [setPosition_other _ _ ht, setPosition_other _ _ ht]
      exact settleTask_others h ht hcurrent hcurrent' (htasks t')
  have hok : MachineOk img u (setPosition (refreshAll u.external x.positions) t
      (some (.user th'))) := by
    refine MachineOk.of_agrees h (setPosition_refreshAll_dom ⟨_, hpos⟩)
      (fun t' task' _ _ htask' => ⟨task', (htasks t').trans htask', rfl⟩) (fun sid _ hlifted => ?_)
      (fun _ => ReadyMidRepAt.processor (tsc := 0) (pageFaultPresent := true) hrel'.ready)
      (fun _ => hrel'.setup)
    obtain ⟨task₀, htask₀, hsid⟩ := hlifted t _ hpos
    rw [htask] at htask₀
    cases htask₀
    obtain ⟨t₁, task₁, hcur₁, htask₁, -, hspace₁⟩ := hrel'.user
    obtain rfl : t = t₁ := Option.some.inj (hcurrent'.symm.trans hcur₁)
    obtain rfl : task = task₁ := Option.some.inj (((htasks t).trans htask).symm.trans htask₁)
    exact hsid ▸ space_of_codeIn hcurrent' ((htasks t).trans htask) hspace₁ hrel'.code
  have hvm : step img K x (.run inputs) =
      .next ⟨u, setPosition (refreshAll u.external x.positions) t (some (.user th'))⟩ [] := by
    simp only [step, hengine, nextPositions, ownPositions, hcurrent, hpos, hstep, runPositions,
      Option.bind_some, settle_eq hsettle hok]
  exact ⟨u, hvm, hengine, hrel'.store.symm, lift_at_of_install hres.2, h.run hrun hvm⟩

theorem KernelInstr.bytes_length (i : KernelInstr) :
    0 < i.bytes.length ∧ i.bytes.length < 2 ^ 32 := by
  cases i <;> decide

theorem KernelInstr.notRepString (i : KernelInstr) : notRepString i.bytes = true := by
  cases i <;> decide

theorem InstrRel.readyOf {t : Thread KernelData} {s : KernelState} (h : InstrRel L t s)
    {bytes : List UInt8} (hcode : CodeAt s.external s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ Memory.userLimit) (hplain : notRepString bytes = true) :
    ReadyToStepAt 0 true s := by
  cases hflag : s.Repeat_String_Operation
  · exact h.ready.ready hflag
  · exact absurd ((h.rep hflag).repStringAt h.code) (not_repStringAt s hplain hcode hlow)

theorem Agrees.kernel_code {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} {args : CFG.Values Value Reg.count} {mem : KernelData} {r : Resume KernelData}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem r) :
    ∃ i, KernelAt img.code x.machine.RIP i ∧ CodeAt x.machine.external x.machine.RIP i.bytes ∧
      x.machine.RIP.toNat + i.bytes.length ≤ Memory.userLimit := by
  have hrel := h.instrRel hcurrent hpos htask huser
  obtain ⟨i, hi⟩ := L.kernel hrel.boundary hstep
  obtain ⟨hcode, hlow⟩ := codeAt_of_codeIn (hrel.code.mono hi) i.bytes_length.1 i.bytes_length.2
  exact ⟨i, hi, hcode, hlow⟩

theorem processorReady_afterSyscall {s : KernelState} (h : ProcessorReady s) (bits : List Bool) :
    ProcessorReady (afterSyscall (attemptState s bits)) :=
  ⟨h.efer, h.cr4, h.debug, h.aet, h.event, h.active, h.msr,
    @DecoderFeatures.of_sameControls (Profile.bindings 0) KernelData s _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h.features,
    h.cr0Value, h.cr4Value, h.supported⟩

theorem syscallSetup_afterSyscall {s : KernelState} (h : SyscallSetup s) (bits : List Bool) :
    SyscallSetup (afterSyscall (attemptState s bits)) :=
  ⟨h.lstar, h.sce⟩

theorem threadReady_complete {s : KernelState} (h : ThreadReady (ThreadContext.capture s))
    (value : BitVec 64) : ThreadReady ((entryOf s).complete value) := by
  have hflags : ((entryOf s).complete value).RFLAGS =
      BitVec.and s.RFLAGS (~~~(0x10000 : BitVec 64)) := by
    change (entryOf s).returnPoint.rflags &&& _ = _
    rw [entryOf_returnPoint]
    rfl
  have hvalid : Machine.Profile.validSegments ((entryOf s).complete value) = true := by
    have segments := h.valid
    simp only [Machine.Profile.validSegments, Bool.and_eq_true, and_assoc] at segments ⊢
    obtain ⟨-, -, data, bases, -⟩ := segments
    have hcs : ((entryOf s).complete value).CS = Machine.userCodeSegment := rfl
    have hss : ((entryOf s).complete value).SS = Machine.userStackSegment := rfl
    rw [hcs, hss]
    exact ⟨by decide, by decide, data, bases, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  refine ⟨flatCode64_of_validSegments _ hvalid, h.sti, h.movss, h.singleStep, h.taskSwitch,
    h.breakpoint, h.busLock, ⟨?_⟩, ⟨?_⟩, ?_, rfl, hvalid, ⟨h.fsgs.toFsGsReady, rfl⟩⟩
  · rw [hflags, tf_and_not_rf]; exact h.tf.tf
  · rw [hflags]; exact rf_clear _
  · rw [hflags, ac_and_not_rf]; exact h.ac

theorem entryOf_complete_rip (s : KernelState) (value : BitVec 64) :
    ((entryOf s).complete value).RIP = BitVec.add s.RIP 2#64 := by
  change (entryOf s).returnPoint.rip = _
  rw [entryOf_returnPoint]

theorem Agrees.run_syscall {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} {args : CFG.Values Value Reg.count} {mem : KernelData} {r : Resume KernelData}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem r)
    (hsys : KernelAt img.code x.machine.RIP .syscall) (inputs : StepInputs) :
    let m := pending x.machine t task inputs.bits
    step img K x (.run inputs) =
        .next ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel r))⟩ [] ∧
      Agrees L ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel r))⟩ := by
  intro m
  have hrel := h.instrRel hcurrent hpos htask huser
  obtain ⟨hcode, hlow⟩ := codeAt_of_codeIn (hrel.code.mono hsys) (by decide) (by decide)
  obtain ⟨-, -, -, hb, hsig, -⟩ := (h.tasks t _ hpos).user htask huser
  have hspace : (x.machine.external.space? task.space).isSome = true := by
    obtain ⟨t₁, task₁, hcur₁, htask₁, -, hspace₁⟩ := hrel.user
    obtain rfl : t = t₁ := Option.some.inj (hcurrent.symm.trans hcur₁)
    obtain rfl : task = task₁ := Option.some.inj (htask.symm.trans htask₁)
    exact hspace₁
  have hengine := engineStep_syscall x.machine t task inputs hcurrent htask huser hspace
    (ReadyToStepAt.of_inputs (hrel.readyOf hcode hlow (by decide))) hrel.setup.lstar
    hrel.setup.sce hcode hlow
  have hlook : ∀ t', m.external.task? t' = if t = t' then
      some { task with phase := .syscall (entryOf (attemptState x.machine inputs.bits)) }
      else x.machine.external.task? t' :=
    fun t' => task?_setTask _ _ _ _
  have hcur' : m.external.current = some t := hcurrent
  have hsettle : ∀ t', settleTask img K x.machine.external m t'
      (setPosition x.positions t (some (.kernel r)) t') =
      some (setPosition (refreshAll m.external x.positions) t (some (.kernel r)) t') := by
    intro t'
    by_cases ht : t' = t
    · subst ht
      simp only [setPosition_same]
      exact settleTask_kernel
        (task := { task with phase := .syscall (entryOf (attemptState x.machine inputs.bits)) })
        (by rw [hlook]; simp) rfl
    · rw [setPosition_other _ _ ht, setPosition_other _ _ ht]
      exact settleTask_others h ht hcurrent hcur' (by rw [hlook]; simp [Ne.symm ht])
  have hok : MachineOk img m (setPosition (refreshAll m.external x.positions) t
      (some (.kernel r))) := by
    refine MachineOk.of_agrees h (setPosition_refreshAll_dom ⟨_, hpos⟩)
      (fun t' task' _ _ htask' => ?_)
      (fun sid hc _ => hc.of_eq rfl rfl)
      (fun hp => (processorReady_afterSyscall hp inputs.bits).external _)
      (fun hs => (syscallSetup_afterSyscall hs inputs.bits).external _)
    rw [hlook t']
    by_cases ht : t = t'
    · subst ht
      rw [htask] at htask'
      cases htask'
      exact ⟨{ task with phase := .syscall (entryOf (attemptState x.machine inputs.bits)) },
        by simp, rfl⟩
    · simp only [ht, ↓reduceIte]
      exact ⟨task', htask', rfl⟩
  have hvm : step img K x (.run inputs) =
      .next ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel r))⟩ [] := by
    simp only [step, hengine, nextPositions, ownPositions, hcurrent, hpos, hstep, runPositions,
      Option.bind_some]
    rw [settle_eq hsettle hok]
  refine ⟨hvm, ?_⟩
  have hres := ResumeOk.of_kernel (L.store x.machine.external hb) hsig hstep
  exact Agrees.settle (base := setPosition x.positions t (some (.kernel r)))
    (resumeOk_setPosition h.tasks hres) (settle_eq hsettle hok)

theorem Agrees.syscall_entered {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.user th)) (htask : x.machine.external.task? t = some task)
    (huser : task.phase = .user) (hsys : KernelAt img.code x.machine.RIP .syscall)
    (inputs : StepInputs) :
    let e := entryOf (attemptState x.machine inputs.bits)
    (pending x.machine t task inputs.bits).external.task? t =
        some { task with phase := .syscall e } ∧
      ∀ value, (e.complete value).RIP = BitVec.add x.machine.RIP 2#64 ∧
        ThreadReady (e.complete value) := by
  intro e
  obtain ⟨-, -, hthread, -, -, -⟩ := (h.tasks t _ hpos).user htask huser
  have hcodeIn := (h.instrRel hcurrent hpos htask huser).code
  have hflag : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    cases hf : (ThreadContext.capture x.machine).Repeat_String_Operation
    · rfl
    · exact ((hthread.rep hf).not_of_codeIn (s := x.machine) hcodeIn (ib := [0x0F, 0x05])
        (by decide) hsys (by decide) (by decide)).elim
  have hthread' : ThreadReady (ThreadContext.capture (attemptState x.machine inputs.bits)) :=
    hthread.threadReady hflag
  refine ⟨?_, fun value => ⟨?_, threadReady_complete hthread' value⟩⟩
  · change (x.machine.external.setTask t _).task? t = _
    rw [task?_setTask]
    simp only [↓reduceIte]
    rfl
  · rw [entryOf_complete_rip]

theorem agrees_none (m : KernelState) : Agrees L ⟨m, fun _ => none⟩ :=
  ⟨(fun ⟨_, _, hp⟩ => nomatch hp), (fun _ _ hp => nomatch hp)⟩

theorem Agrees.run_trap {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} {proc : LinuxUser.Process} {args : CFG.Values Value Reg.count} {mem : KernelData}
    {r : Resume KernelData} (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.user th)) (htask : x.machine.external.task? t = some task)
    (huser : task.phase = .user)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem r)
    (hhlt : KernelAt img.code x.machine.RIP .hlt)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (inputs : StepInputs) :
    let after := Hlt.afterHlt (attemptState x.machine inputs.bits) t task
    step img K x (.run inputs) =
      match Syscalls.runOutcome (after.external.clearUnkillable task.process) []
          (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
      | .error (.input _) => .reject
      | .error _ => .stuck
      | .ok result =>
        let m := { after with external := result.kernel }
        match VM.settle img K x.machine.external m (setPosition x.positions t (some (.kernel r))) with
        | some positions => .next ⟨m, positions⟩ (.trap t (Hlt.gpTrap x.machine 0) :: result.events)
        | none => .stuck := by
  dsimp only
  have hrel := h.instrRel hcurrent hpos htask huser
  obtain ⟨hcode, hlow⟩ := codeAt_of_codeIn (hrel.code.mono hhlt) (by decide) (by decide)
  have hspace : (x.machine.external.space? task.space).isSome = true := by
    obtain ⟨t₁, task₁, hcur₁, htask₁, -, hspace₁⟩ := hrel.user
    obtain rfl : t = t₁ := Option.some.inj (hcurrent.symm.trans hcur₁)
    obtain rfl : task = task₁ := Option.some.inj (htask.symm.trans htask₁)
    exact hspace₁
  have hengine := Hlt.engineStep_hlt x.machine t task inputs hcurrent htask huser hspace
    (ReadyToStepAt.of_inputs (hrel.readyOf hcode hlow (by decide))) hcode hlow hproc hfatal
  unfold step
  rw [hengine]
  cases fatal : Syscalls.runOutcome
      ((Hlt.afterHlt (attemptState x.machine inputs.bits) t task).external.clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
  | error stop => cases stop <;> rfl
  | ok result =>
    simp only [nextPositions, ownPositions, hcurrent, hpos, hstep, runPositions, Option.bind_some]
    rfl

theorem Agrees.run_trap_retired {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} {proc : LinuxUser.Process} {args : CFG.Values Value Reg.count} {mem : KernelData}
    {r : Resume KernelData} (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.user th)) (htask : x.machine.external.task? t = some task)
    (huser : task.phase = .user)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem r)
    (hhlt : KernelAt img.code x.machine.RIP .hlt)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (inputs : StepInputs) (result : Syscalls.Result)
    (hfate : Syscalls.runOutcome
      ((Hlt.afterHlt (attemptState x.machine inputs.bits) t task).external.clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    let m := { Hlt.afterHlt (attemptState x.machine inputs.bits) t task with external := result.kernel }
    step img K x (.run inputs) = .next ⟨m, fun _ => none⟩
        (.trap t (Hlt.gpTrap x.machine 0) :: result.events) ∧ Agrees L ⟨m, fun _ => none⟩ := by
  intro m
  have hsettle : ∀ t', settleTask img K x.machine.external m t'
      (setPosition x.positions t (some (.kernel r)) t') = some none := by
    intro t'
    by_cases same : t' = t
    · subst t'
      rw [setPosition_same]
      exact settleTask_gone (hgone t _ hpos) _
    · rw [setPosition_other _ _ same]
      cases hp : x.positions t' with
      | none => rfl
      | some pos => exact settleTask_gone (hgone t' pos hp) _
  refine ⟨?_, agrees_none m⟩
  rw [h.run_trap hcurrent hpos htask huser hstep hhlt hproc hfatal inputs, hfate]
  change (match VM.settle img K x.machine.external m (setPosition x.positions t (some (.kernel r))) with
    | some positions => X86Proofs.StepResult.next (⟨m, positions⟩ : State img) (Event.trap t (Hlt.gpTrap x.machine 0) :: result.events)
    | none => .stuck) = _
  rw [settle_eq (f := fun _ => none) hsettle (fun ⟨_, _, hp⟩ => nomatch hp)]

end LinuxUserProofs.VM
