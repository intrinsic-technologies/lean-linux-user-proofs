import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.Close
import LinuxUserProofs.VM.WriteEvery
import LinuxUserProofs.VM.Poll
import LinuxUserProofs.VM.Readv
import LinuxUserProofs.VM.Writev
import Std.Data.TreeMap.Lemmas

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files X86Proofs

attribute [local simp] OpenTarget.testFile OpenTarget.testTty OpenTarget.testEventfd
  OpenTarget.testTimerfd OpenTarget.testPipe OpenTarget.testEpoll OpenTarget.testDriverFile
  OpenTarget.testKvmObject

def expiredKernel (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) : KernelData :=
  ({ k with time, openFiles.openFiles := k.openFiles.openFiles.modify file fun opened =>
    { opened with target := .timerfd { state with timer := .expired deadline } } }).notifyReady
      file (Poll.POLLIN.setWidth 32)

private theorem expiredKernel_openFile_lookup (k : KernelData) (timer : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) (id : OpenFileId) :
    (expiredKernel k timer state deadline time).openFiles.openFiles.get? id =
      (k.openFiles.openFiles.get? id).map fun opened =>
        if timer = id then { opened with target := .timerfd { state with timer := .expired deadline } }
        else match opened.target with
          | .epoll ep => { opened with target := .epoll (ep.notify (· == timer) (Poll.POLLIN.setWidth 32)) }
          | _ => opened := by
  simp only [expiredKernel, KernelData.notifyReady, OpenFileTable.mapEpolls,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_modify]
  by_cases same : timer = id
  · subst id
    simp [Option.map_map, Function.comp_def]
  · have cmp : compare timer id ≠ .eq := by simpa using same
    simp only [cmp, same, ↓reduceIte]
    cases found : k.openFiles.openFiles[id]? with
    | none => rfl
    | some opened => cases ht : opened.target <;> simp [ht]

inductive TimersExpired : KernelData → KernelData → Prop where
  | refl (k : KernelData) : TimersExpired k k
  | expire {k k' : KernelData} {file : OpenFileId} {opened : OpenFile} {state : Timerfd.State}
      {deadline : Deadline} (time : TimeState)
      (hf : k.openFiles.openFiles.get? file = some opened) (ht : opened.target = .timerfd state)
      (hs : state.timer = .armed deadline)
      (rest : TimersExpired (expiredKernel k file state deadline time) k') : TimersExpired k k'

theorem TimersExpired.mapKernel {a b : KernelData} (h : TimersExpired a b)
    (f : KernelData → KernelData) (files : ∀ k, (f k).openFiles = k.openFiles)
    (commutes : ∀ k file s dl tm, ∃ tm',
      f (expiredKernel k file s dl tm) = expiredKernel (f k) file s dl tm') :
    TimersExpired (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | expire tm hf ht hs _ ih =>
    obtain ⟨tm', eq⟩ := commutes _ _ _ _ tm
    rw [eq] at ih
    exact .expire tm' (by rw [files]; exact hf) ht hs ih

theorem TimersExpired.appendExpiry {a b : KernelData} (h : TimersExpired a b)
    {file : OpenFileId} {opened : OpenFile} {s : Timerfd.State} {dl : Deadline} (tm : TimeState)
    (found : b.openFiles.openFiles.get? file = some opened) (target : opened.target = .timerfd s)
    (armed : s.timer = .armed dl) : TimersExpired a (expiredKernel b file s dl tm) := by
  induction h with
  | refl => exact .expire tm found target armed (.refl _)
  | expire tm' hf ht hs _ ih => exact .expire tm' hf ht hs (ih found)

theorem expiredKernel_openFile_isSome (k : KernelData) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) (id : OpenFileId) :
    ((expiredKernel k file state deadline time).openFiles.openFiles.get? id).isSome =
      (k.openFiles.openFiles.get? id).isSome := by
  rw [expiredKernel_openFile_lookup, Option.isSome_map]

theorem trigger_run (k : KernelData) (file : OpenFileId) (opened : OpenFile)
    (state : Timerfd.State) (deadline : Deadline) (seconds nanoseconds : Nat)
    (observed : TimeState) (cpu : CpuInfo)
    (hf : k.openFiles.openFiles.get? file = some opened)
    (ht : opened.target = .timerfd state) (hs : state.timer = .armed deadline)
    (hb : seconds < 2 ^ 64)
    (ho : k.time.observe deadline.clock ⟨BitVec.ofNat 64 seconds, nanoseconds⟩ = some observed)
    (hd : deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 seconds) nanoseconds).toNanoseconds) :
    Syscalls.run k [.value seconds, .value nanoseconds] (Syscalls.trigger file) cpu =
      .ok {
        outcome := .returns 0, kernel := expiredKernel k file state deadline observed,
        events := [] } := by
  have hexp : Syscalls.Timerfd.expire file state = (do
    let .armed deadline := state.timer | throw (.input .invalid)
    discard (Time.readAtOrAfter deadline)
    modify fun context => { context with kernel.openFiles.openFiles :=
      context.kernel.openFiles.openFiles.modify file fun opened =>
        { opened with target := .timerfd { state with timer := .expired deadline } } }
    modifyKernel (·.notifyReady file (Poll.POLLIN.setWidth 32))
    return 0) := rfl
  rw [Std.TreeMap.get?_eq_getElem?] at hf
  simp [Syscalls.run, runOutcome, Syscalls.trigger, hf, ht, hexp, hs,
    Time.readAtOrAfter, Time.readTime, readAnswer, setTime, modifyKernel, setKernel,
    StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, Except.bind, Except.pure, StateT.pure, StateT.set, MonadStateOf.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Nat.not_le.mpr hb,
    ho, Int.not_lt.mpr hd, expiredKernel, Functor.map, StateT.map, discard, Functor.mapConst]

def isArmed (opened : OpenFile) : Bool :=
  match opened.target with
  | .timerfd state => match state.timer with
    | .armed _ => true
    | _ => false
  | _ => false

def armedTimers (k : KernelData) := k.openFiles.openFiles.filter fun _ f => isArmed f

def armedCount (k : KernelData) : Nat := (armedTimers k).size

theorem armedTimers_expired (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    (armedTimers (expiredKernel k file state deadline time)).Equiv ((armedTimers k).erase file) := by
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro id
  simp only [armedTimers, expiredKernel, KernelData.notifyReady, OpenFileTable.mapEpolls,
    Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_modify,
    Std.TreeMap.getElem?_erase]
  by_cases heq : file = id
  · subst id
    have hcmp : compare file file = .eq := by simp
    simp only [hcmp, ↓reduceIte]
    cases hf : k.openFiles.openFiles[file]? with
    | none => rfl
    | some f => simp [Option.filter, isArmed]
  · have hcmp : compare file id ≠ .eq := by simpa using heq
    simp only [hcmp, ↓reduceIte]
    cases hf : k.openFiles.openFiles[id]? with
    | none => rfl
    | some f => cases ht : f.target <;> simp [Option.filter, isArmed, ht]

theorem expiredKernel_kept (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    let u := expiredKernel k file state deadline time
    u.tasks = k.tasks ∧ u.current = k.current ∧ u.processes = k.processes ∧
      u.spaces = k.spaces ∧ u.backing = k.backing ∧ u.ttys = k.ttys ∧
      u.fileSystem = k.fileSystem ∧ u.fileTables = k.fileTables ∧ u.time = time := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem armedCount_expired (k : KernelData) (file : OpenFileId) (opened : OpenFile)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState)
    (hf : k.openFiles.openFiles.get? file = some opened)
    (ht : opened.target = .timerfd state) (hs : state.timer = .armed deadline) :
    armedCount (expiredKernel k file state deadline time) + 1 = armedCount k := by
  have hget : (armedTimers k)[file]? = some opened := by
    rw [Std.TreeMap.get?_eq_getElem?] at hf
    simp [armedTimers, hf, isArmed, ht, hs]
  have hc : (armedTimers k).contains file = true := by
    simp only [Std.TreeMap.contains_eq_isSome_getElem?, hget, Option.isSome_some]
  have hn : 0 < (armedTimers k).size := by
    have hn := Std.TreeMap.isEmpty_eq_false_of_contains hc
    rw [Std.TreeMap.isEmpty_eq_size_eq_zero] at hn
    have hn' : (armedTimers k).size ≠ 0 := by
      intro hz
      simp only [hz, beq_self_eq_true, Bool.true_eq_false] at hn
    omega
  have he := (armedTimers_expired k file state deadline time).size_eq
  simp only [Std.TreeMap.size_erase, hc, ↓reduceIte] at he
  unfold armedCount
  omega

def triggerResult (k : KernelData) (file : OpenFileId) (answers : List Answer) :
    Except Stop Result := do
  let some opened := k.openFiles.openFiles.get? file | throw (.input .invalid)
  let .timerfd state := opened.target | throw (.input .invalid)
  let .armed deadline := state.timer | throw (.input .invalid)
  let first :: rest := answers | throw (.input .missing)
  let .value seconds := first | throw (.input .invalid)
  let second :: rest := rest | throw (.input .missing)
  let .value nanoseconds := second | throw (.input .invalid)
  if seconds ≥ 2 ^ 64 then throw (.input .invalid)
  let time : TimeSpec := ⟨BitVec.ofNat 64 seconds, nanoseconds⟩
  let some observed := k.time.observe deadline.clock time | throw (.input .invalid)
  if time.toNanoseconds < deadline.nanoseconds then throw (.input .invalid)
  if !rest.isEmpty then throw (.input .extra)
  return { outcome := .returns 0, kernel := expiredKernel k file state deadline observed,
           events := [] }

theorem trigger_every (k : KernelData) (file : OpenFileId) (answers : List Answer)
    (cpu : CpuInfo) :
    Syscalls.run k answers (Syscalls.trigger file) cpu = triggerResult k file answers := by
  cases hf : k.openFiles.openFiles[file]? with
  | none =>
    simp only [run, runOutcome, bind, Except.bind, StateT.run, Functor.map, StateT.map, trigger, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Std.TreeMap.get?_eq_getElem?, hf, throw,
      throwThe, MonadExceptOf.throw, Function.comp_apply, StateT.lift, triggerResult]
  | some opened =>
    cases ht : opened.target <;>
      simp only [run, runOutcome, bind, Except.bind, StateT.run, Functor.map, StateT.map, trigger, StateT.bind, get,
        getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Std.TreeMap.get?_eq_getElem?, hf, ht,
        OpenTarget.testTimerfd,
        throw, throwThe, MonadExceptOf.throw, Function.comp_apply, StateT.lift, triggerResult,
        Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff, ne_eq, ite_not, Nat.reducePow,
        ge_iff_le, BitVec.ofNat_eq_ofNat]
    rename_i state
    have hexp : Syscalls.Timerfd.expire file state = (do
      let .armed deadline := state.timer | throw (.input .invalid)
      discard (Time.readAtOrAfter deadline)
      modify fun context => { context with kernel.openFiles.openFiles :=
        context.kernel.openFiles.openFiles.modify file fun opened =>
          { opened with target := .timerfd { state with timer := .expired deadline } } }
      modifyKernel (·.notifyReady file (Poll.POLLIN.setWidth 32))
      return 0) := rfl
    rw [hexp]
    cases hs : state.timer <;>
      simp only [throw, throwThe, MonadExceptOf.throw, Function.comp_apply, StateT.lift, bind, Except.bind,
        StateT.bind, discard, Functor.mapConst, Time.readAtOrAfter, Time.readTime, readAnswer, get, getThe,
        MonadStateOf.get, set, pure, Nat.reducePow, ge_iff_le, setTime, modifyKernel, setKernel, modify,
        modifyGet, MonadStateOf.modifyGet, StateT.map, StateT.get, Except.pure, Function.const_apply,
        StateT.modifyGet, StateT.pure, BitVec.ofNat_eq_ofNat, expiredKernel]
    rename_i deadline
    cases answers with
    | nil => rfl
    | cons first rest =>
      cases first <;> try rfl
      rename_i seconds
      cases rest with
      | nil => rfl
      | cons second rest =>
        cases second <;> try rfl
        rename_i nanoseconds
        by_cases hseconds : seconds ≥ 2 ^ 64 <;>
          simp only [StateT.bind, bind, Except.bind, StateT.set, pure, Except.pure, StateT.pure, StateT.get, hseconds,
            ↓reduceIte, StateT.lift]
        cases ho : k.time.observe deadline.clock ⟨BitVec.ofNat 64 seconds, nanoseconds⟩ <;>
          simp only [StateT.lift, bind, Except.bind, StateT.bind, StateT.get, pure, Except.pure, StateT.modifyGet, StateT.pure]
        by_cases hd : (TimeSpec.mk (BitVec.ofNat 64 seconds) nanoseconds).toNanoseconds <
            deadline.nanoseconds <;>
          simp only [hd, ↓reduceIte, StateT.bind, bind, Except.bind, StateT.lift, StateT.pure, pure, Except.pure]

theorem trigger_classify (k : KernelData) (file : OpenFileId) (answers : List Answer)
    (cpu : CpuInfo) :
    (∃ reason, Syscalls.run k answers (Syscalls.trigger file) cpu = .error (.input reason)) ∨
    ∃ opened state deadline time,
      k.openFiles.openFiles.get? file = some opened ∧
      opened.target = .timerfd state ∧ state.timer = .armed deadline ∧
      Syscalls.run k answers (Syscalls.trigger file) cpu =
        .ok { outcome := .returns 0, kernel := expiredKernel k file state deadline time,
              events := [] } := by
  rw [trigger_every]
  unfold triggerResult
  split
  next opened hf =>
    split
    next state ht =>
      split
      next deadline hs =>
        cases answers with
        | nil => exact .inl ⟨_, rfl⟩
        | cons first rest =>
          cases first <;> try exact .inl ⟨_, rfl⟩
          rename_i seconds
          cases rest with
          | nil => exact .inl ⟨_, rfl⟩
          | cons second rest =>
            cases second <;> try exact .inl ⟨_, rfl⟩
            rename_i nanoseconds
            simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
              pure, Except.pure]
            split
            · exact .inl ⟨_, rfl⟩
            · split
              · split
                · exact .inl ⟨_, rfl⟩
                · split
                  · exact .inl ⟨_, rfl⟩
                  · exact .inr ⟨opened, state, deadline, _, hf, ht, hs, rfl⟩
              · exact .inl ⟨_, rfl⟩
      all_goals exact .inl ⟨_, rfl⟩
    all_goals exact .inl ⟨_, rfl⟩
  all_goals exact .inl ⟨_, rfl⟩

theorem engine_trigger_every (p : Machine.Platform) (s : KernelState)
    (file : OpenFileId) (answers : List Answer) :
    Engine.step p s (.trigger file answers) = .reject ∨
    ∃ opened state deadline time,
      s.external.openFiles.openFiles.get? file = some opened ∧
      opened.target = .timerfd state ∧ state.timer = .armed deadline ∧
      Engine.step p s (.trigger file answers) =
        .next { s with external := expiredKernel s.external file state deadline time } [] ∧
      armedCount (expiredKernel s.external file state deadline time) + 1 =
        armedCount s.external := by
  by_cases notifying : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · exact .inl (by simp only [Engine.step, notifying, ↓reduceIte])
  rcases trigger_classify s.external file answers (Engine.cpuInfo p) with
    ⟨reason, hr⟩ | ⟨opened, state, deadline, time, hf, ht, hs, hr⟩
  · exact .inl (by simp only [Engine.step, notifying, Bool.false_eq_true, ↓reduceIte, hr]; rfl)
  · exact .inr ⟨opened, state, deadline, time, hf, ht, hs,
      by simp only [Engine.step, notifying, Bool.false_eq_true, ↓reduceIte, hr, Rseq.guardTransition,
        areasKept_of_memory (before := s.external)
          (after := expiredKernel s.external file state deadline time) rfl rfl],
      armedCount_expired _ _ _ _ _ _ hf ht hs⟩

section VM

variable {img : X86Proofs.VM.Image KernelData} {K : Knows} {L : Lifting img K}

def expiredState (x : State img) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) : State img :=
  ⟨{ x.machine with external := expiredKernel x.machine.external file state deadline time },
    refreshAll (expiredKernel x.machine.external file state deadline time) x.positions⟩

theorem Agrees.expired {x : State img} (ha : Agrees L x) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    Agrees L (expiredState x file state deadline time) := by
  let mem := expiredKernel x.machine.external file state deadline time
  refine ⟨?_, ?_⟩
  · intro hlift
    have oldLift : Lifted x.positions := by
      obtain ⟨t, pos, hp⟩ := hlift
      change (x.positions t).map _ = some pos at hp
      obtain ⟨old, ho, -⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨t, old, ho⟩
    obtain ⟨⟨sid, hcode, htasks⟩, hproc, hsetup⟩ := ha.machine oldLift
    refine ⟨⟨sid, hcode, ?_⟩, hproc.external mem, hsetup.external mem⟩
    intro t pos hp
    change (x.positions t).map _ = some pos at hp
    obtain ⟨old, ho, -⟩ := Option.map_eq_some_iff.mp hp
    exact htasks t old ho
  · intro t pos hp
    change (x.positions t).map _ = some pos at hp
    obtain ⟨old, ho, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hold := ha.tasks t old ho
    cases old with
    | user v =>
      obtain ⟨task, c, htask, hc, hready, hb, hsig, -, hcpl⟩ := hold
      exact ⟨task, c, htask, hc, hready, L.store mem hb, hsig, rfl, hcpl⟩
    | kernel r => exact hold

theorem TaskAgrees.settle_expired {x : State img} {t : Tid} {pos : Position img}
    (h : TaskAgrees L x.machine t pos) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    settleTask img K x.machine.external (expiredState x file state deadline time).machine t
        (some pos) =
      some (some (pos.refresh (expiredKernel x.machine.external file state deadline time))) := by
  cases pos with
  | user th =>
    obtain ⟨task, c, htask, hc, hready, hb, -, -, hcpl⟩ := h
    rw [settleTask_user (m := (expiredState x file state deadline time).machine) htask hc hready
      hcpl fun h => Resume.not_atBlock_thread h.1]
    simp only [Resume.settle_thread (L.resumes hb), Option.map_some, Position.resume_user,
      Position.refresh_user]
    rfl
  | kernel r =>
    obtain ⟨task, htask, hc, -⟩ := h
    exact settleTask_kernel (m := (expiredState x file state deadline time).machine) htask hc

theorem Agrees.trigger_every {x : State img} (h : Agrees L x) (file : OpenFileId)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.trigger file answers) = .reject ∨
    ∃ opened state deadline time,
      x.machine.external.openFiles.openFiles.get? file = some opened ∧
      opened.target = .timerfd state ∧ state.timer = .armed deadline ∧
      (linuxUserVM img K).step x (.trigger file answers) =
        .next (expiredState x file state deadline time) [] ∧
      armedCount (expiredState x file state deadline time).machine.external + 1 =
        armedCount x.machine.external := by
  rcases engine_trigger_every Machine.Profile.platform x.machine file answers with
    hr | ⟨opened, state, deadline, time, hf, ht, hs, hy, hm⟩
  · exact .inl (step_reject.mpr hr)
  · refine .inr ⟨opened, state, deadline, time, hf, ht, hs, ?_, hm⟩
    have hsettle : _root_.LinuxUserProofs.VM.settle img K x.machine.external
        (expiredState x file state deadline time).machine x.positions =
          some (expiredState x file state deadline time).positions := by
      refine settle_eq (fun t => ?_) (h.expired file state deadline time).machine
      cases hp : x.positions t with
      | none => simp only [expiredState, refreshAll, hp, Option.map_none]; rfl
      | some pos =>
        simp only [expiredState, refreshAll, hp, Option.map_some]
        exact (h.tasks t pos hp).settle_expired file state deadline time
    have hy' : Engine.step Machine.Profile.platform x.machine (.trigger file answers) =
        .next (expiredState x file state deadline time).machine [] := hy
    change step img K x _ = _
    simp only [step, hy', nextPositions, ownPositions, Option.bind_some, hsettle]
    rfl

@[simp] theorem expiredKernel_current (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    (expiredKernel k file state deadline time).current = k.current :=
  rfl

@[simp] theorem expiredKernel_task? (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) (t : Tid) :
    (expiredKernel k file state deadline time).task? t = k.task? t :=
  rfl

theorem NoExternalZombie.expiredKernel {k : KernelData} (hz : NoExternalZombie k)
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    NoExternalZombie (expiredKernel k file state deadline time) :=
  hz.of_processes rfl

theorem currentQuiet_expiredKernel {k : KernelData} (h : CurrentQuiet k) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    CurrentQuiet (expiredKernel k file state deadline time) :=
  h

theorem handlerAt_expiredKernel {k : KernelData} {t : Tid} {a : BitVec 64} (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    HandlerAt (expiredKernel k file state deadline time) t a ↔ HandlerAt k t a :=
  Iff.rfl

theorem onlyTask_expiredKernel {s : KernelState} {t : Tid} (h : OnlyTask s t) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    OnlyTask { s with external := expiredKernel s.external file state deadline time } t :=
  h

theorem Running.expired {x : State img} {t : Tid} {th : X86Proofs.VM.Thread KernelData}
    (h : Running x t th) (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline)
    (time : TimeState) :
    Running (expiredState x file state deadline time) t
      (th.withStore (expiredKernel x.machine.external file state deadline time)) where
  current := h.current
  position := by
    simp only [expiredState, refreshAll, h.position, Option.map_some, Position.refresh_user]
  user := h.user

end VM

theorem memStore_expiredKernel (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) (p : BitVec 64) {n : Nat} (v : BitVec n) :
    memStore (expiredKernel k file state deadline time) p v =
      expiredKernel (memStore k p v) file state deadline time := by
  unfold memStore
  generalize List.range (n / 8) = indices
  induction indices generalizing k with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    have write : X86.Machine.PhysicalMemory.write (expiredKernel k file state deadline time)
        (p + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8 * i))) =
        expiredKernel (X86.Machine.PhysicalMemory.write k (p + BitVec.ofNat 64 i)
          (UInt8.ofNat (v.toNat >>> (8 * i)))) file state deadline time := by
      change Machine.Platform.writeByte (expiredKernel k file state deadline time) _ _ =
        expiredKernel (Machine.Platform.writeByte k _ _) file state deadline time
      unfold Machine.Platform.writeByte
      have current : (expiredKernel k file state deadline time).currentSpace? = k.currentSpace? := rfl
      rw [current]
      cases k.currentSpace? <;> rfl
    rw [write, ih]

theorem memLoad_expiredKernel (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) (p : BitVec 64) (n : Nat) :
    memLoad (expiredKernel k file state deadline time) p n = memLoad k p n := by
  rfl

theorem expiredKernel_static (k : KernelData) (id : OpenFileId) (opened : OpenFile)
    (found : k.openFiles.openFiles.get? id = some opened)
    (target : (∃ inode, opened.target = .file inode) ∨ (∃ tty, opened.target = .tty tty) ∨ opened.target = .external) (file : OpenFileId) (timer : OpenFile)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState)
    (timerFound : k.openFiles.openFiles.get? file = some timer)
    (timerTarget : timer.target = .timerfd state) :
    (expiredKernel k file state deadline time).openFiles.openFiles.get? id = some opened := by
  have distinct : file ≠ id := by
    intro equal
    subst file
    have eq : timer = opened := Option.some.inj (timerFound.symm.trans found)
    rw [eq] at timerTarget
    rcases target with ⟨inode, kind⟩ | ⟨tty, kind⟩ | kind <;>
      rw [kind] at timerTarget <;> cases timerTarget
  simp only [expiredKernel_openFile_lookup, found, Option.map_some, distinct, ↓reduceIte]
  rcases target with ⟨inode, kind⟩ | ⟨tty, kind⟩ | kind <;> simp only [kind]

theorem expiredKernel_tty (k : KernelData) (id : OpenFileId) (opened : OpenFile)
    (tty : TtyId) (found : k.openFiles.openFiles.get? id = some opened)
    (target : opened.target = .tty tty) (file : OpenFileId) (timer : OpenFile)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState)
    (timerFound : k.openFiles.openFiles.get? file = some timer)
    (timerTarget : timer.target = .timerfd state) :
    (expiredKernel k file state deadline time).openFiles.openFiles.get? id = some opened := by
  exact expiredKernel_static k id opened found (.inr (.inl ⟨tty, target⟩))
    file timer state deadline time timerFound timerTarget

theorem noKvm_expiredKernel {k : KernelData} (h : NoKvm k) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    NoKvm (expiredKernel k file state deadline time) := by
  refine ⟨?_, h.vms⟩
  intro id opened hg o
  rw [expiredKernel_openFile_lookup] at hg
  obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp hg
  split
  · simp
  · cases ht : old.target <;> simp only
    all_goals first | exact h.files id old found o | simp

private theorem notify_other_scan {ep : Epoll.State} {timer id : OpenFileId}
    (different : timer ≠ id) (events : BitVec 32)
    (prior : (ep.scan.isSome && ep.watches id) = false) :
    let next := ep.notify (· == timer) events
    (next.scan.isSome && next.watches id) = false := by
  unfold Epoll.State.notify
  apply List.foldlRecOn (motive := fun s : Epoll.State => (s.scan.isSome && s.watches id) = false)
  · exact prior
  · intro next kept interest _
    split
    · rename_i wakes
      simp only [Bool.and_eq_true, beq_iff_eq] at wakes
      have key : interest.key.file ≠ id := fun eq => different (wakes.1.symm.trans eq)
      cases scan : next.scan with
      | none =>
        simp only [Epoll.State.queue, scan, Epoll.State.enqueue]
        split <;> simp [scan]
      | some active =>
        simp only [Epoll.State.queue, scan]
        split
        · exact kept
        · simpa [Epoll.State.watches, scan, key] using kept
    · exact kept

private theorem notWatched_expiredKernel {k : KernelData} {timer id : OpenFileId}
    (different : timer ≠ id) (prior : k.openFileWatchedByScanningEpoll id = false)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    (expiredKernel k timer state deadline time).openFileWatchedByScanningEpoll id = false := by
  rw [KernelData.openFileWatchedByScanningEpoll, List.any_eq_false] at prior ⊢
  intro ⟨key, opened⟩ member
  have found : (expiredKernel k timer state deadline time).openFiles.openFiles.get? key =
      some opened := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  rw [expiredKernel_openFile_lookup] at found
  obtain ⟨old, oldFound, rfl⟩ := Option.map_eq_some_iff.mp found
  have before := prior (key, old) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr oldFound)
  by_cases same : timer = key
  · simp [same]
  · simp only [same, ↓reduceIte]
    cases ht : old.target with
    | epoll ep =>
      simp only [ht] at before ⊢
      exact Bool.eq_false_iff.mp (notify_other_scan different _ (Bool.eq_false_iff.mpr before))
    | _ => simp [ht]

private theorem quietCloseFile_expiredKernel {k : KernelData} {id : OpenFileId}
    (gap : QuietCloseFile k id) (timer : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) : QuietCloseFile (expiredKernel k timer state deadline time) id := by
  constructor
  · intro opened found pipe target flags
    rw [expiredKernel_openFile_lookup] at found
    obtain ⟨old, oldFound, rfl⟩ := Option.map_eq_some_iff.mp found
    split at target
    · cases target
    · rename_i different
      cases ht : old.target with
      | pipe p =>
        have flags' : old.hasFlag OpenFlags.O_PATH = false := by simpa [different, ht] using flags
        exact (gap.pipe old oldFound p ht flags').imp_right fun h =>
          notWatched_expiredKernel different h state deadline time
      | _ => simp [ht] at target
  · intro opened found sid target
    rw [expiredKernel_openFile_lookup] at found
    obtain ⟨old, oldFound, rfl⟩ := Option.map_eq_some_iff.mp found
    split at target
    · cases target
    · rename_i different
      cases ht : old.target with
      | socket s => exact gap.socket old oldFound s ht
      | _ => simp [ht] at target

theorem closeReady_expiredKernel {k : KernelData} {args : RawArguments} (h : CloseReady k args)
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    CloseReady (expiredKernel k file state deadline time) args := by
  obtain ⟨⟨task, table, current, htable, files⟩, hkvm⟩ := h
  refine ⟨⟨task, table, current, htable, fun entry found => ?_⟩,
    noKvm_expiredKernel hkvm file state deadline time⟩
  obtain ⟨present, gap⟩ := files entry found
  exact ⟨(expiredKernel_openFile_isSome k file state deadline time _).trans present,
    quietCloseFile_expiredKernel (k := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat))
      gap file state deadline time⟩

theorem quiet_expiredKernel {k : KernelData} (h : Quiet k) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    Quiet (expiredKernel k file state deadline time) := h

theorem WriteOutcome.armedCount {k k' : KernelData} {args : RawArguments} {value : BitVec 64}
    (h : WriteOutcome k args value k') : armedCount k' = armedCount k := by
  cases h with
  | badf => rfl
  | tty _ _ h => cases h <;> rfl

theorem WritevTtyOutcome.armedCount {k k' : KernelData} {table : FileTable}
    {c : Writev.TtyTarget.Context k table} {value : BitVec 64}
    (h : WritevTtyOutcome k c value k') : armedCount k' = armedCount k := by
  cases h <;> rfl

theorem armedCount_setOpenFileOffset (k : KernelData) (id : OpenFileId)
    (file : OpenFile) (offset : Nat) (found : k.openFiles.openFiles.get? id = some file)
    (notArmed : isArmed file = false) :
    armedCount (k.setOpenFileOffset id file offset) = armedCount k := by
  have he : (armedTimers (k.setOpenFileOffset id file offset)).Equiv (armedTimers k) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro q
    simp only [armedTimers, KernelData.setOpenFileOffset, OpenFileTable.insert,
      Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_insert]
    by_cases eq : id = q
    · subst q
      rw [Std.TreeMap.get?_eq_getElem?] at found
      have cmp : compare id id = .eq := by simp
      have hn : isArmed {file with offset} = false := notArmed
      simp only [cmp, ↓reduceIte, found, Option.filter, hn, notArmed, Bool.false_eq_true]
    · have cmp : compare id q ≠ .eq := by simpa using eq
      simp only [cmp, ↓reduceIte]
  exact he.size_eq

theorem ReadvTransferOutcome.armedCount {k k' : KernelData} {table : FileTable}
    {c : Readv.Context k table} {value : BitVec 64}
    (h : ReadvTransferOutcome k c value k')
    (selected : k.currentSpace? = some c.space)
    (nofile : ∀ buffer ∈ c.iovecs.buffers, NoFilePages c.space buffer.address buffer.length) :
    armedCount k' = armedCount k := by
  have apart : ∀ buffer ∈ c.iovecs.buffers,
      CodeApart k [] c.space buffer.address buffer.length := by
    intro buffer _ sid sp _ b hb
    cases hb
  have target : isArmed c.openFile = false := by rw [isArmed, c.targetIsFile]
  cases h with
  | failed => rfl
  | transferred success copied copy =>
    obtain ⟨backing, rfl, _⟩ := writeIovecBytes_memory selected nofile apart copy
    exact armedCount_setOpenFileOffset {k with backing} _ _ _ c.openFilePresent target
  | stopped stopped copied copy =>
    obtain ⟨backing, rfl, _⟩ := writeIovecBytes_memory selected nofile apart copy
    split
    · rfl
    · exact armedCount_setOpenFileOffset {k with backing} _ _ _ c.openFilePresent target

theorem armedCount_mapEpolls (k : KernelData) (g : Epoll.State → Epoll.State) :
    armedCount { k with openFiles := k.openFiles.mapEpolls g } = armedCount k := by
  apply Std.TreeMap.Equiv.size_eq
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro id
  simp only [armedTimers, OpenFileTable.mapEpolls, Std.TreeMap.getElem?_filter',
    Std.TreeMap.getElem?_map]
  cases hf : k.openFiles.openFiles[id]? with
  | none => rfl
  | some f => cases ht : f.target <;> simp [ht, Option.filter, isArmed]

theorem armedCount_notifyPipe (k : KernelData) (pipe : PipeId) (events : BitVec 32) :
    armedCount ((k.notifyPipeReaders pipe events).notifyPipeWriters pipe events) =
      armedCount k :=
  (armedCount_mapEpolls _ _).trans (armedCount_mapEpolls _ _)

theorem armedCount_dropUnopenedPipes (k : KernelData) :
    armedCount k.dropUnopenedPipes = armedCount k := rfl

theorem CloseOutcome.armedCount {k k' : KernelData} {args : RawArguments} {value : BitVec 64}
    (hkvm : NoKvm k) (h : CloseOutcome k args value k') : armedCount k' ≤ armedCount k := by
  cases h with
  | badf => exact Nat.le_refl _
  | @closed task table entry taskFound tableFound descriptorFound =>
    have hk : NoKvm (k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)) :=
      ⟨hkvm.files, hkvm.vms⟩
    simp only [closeKernel]
    split
    · exact Nat.le_refl _
    · simp only [releasedFileResources]
      rw [releaseDriver_noKvm hk entry.openFileId]
      have he : (armedTimers
          {k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat) with
            openFiles := k.openFiles.erase entry.openFileId}).Equiv
          ((armedTimers k).erase entry.openFileId) := by
        apply Std.TreeMap.Equiv.of_forall_constGet?_eq
        intro id
        simp only [armedTimers, OpenFileTable.erase,
          OpenFileTable.mapEpolls, Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_map,
          Std.TreeMap.getElem?_erase]
        split
        · rfl
        · cases hf : k.openFiles.openFiles[id]? with
          | none => rfl
          | some f => cases ht : f.target <;> simp [ht, Option.filter, isArmed]
      have erased : LinuxUserProofs.VM.armedCount
          {k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat) with
            openFiles := k.openFiles.erase entry.openFileId} ≤ LinuxUserProofs.VM.armedCount k :=
        Nat.le_trans (Nat.le_of_eq he.size_eq) Std.TreeMap.size_erase_le
      rw [armedCount_dropUnopenedPipes]
      repeat' split
      all_goals first | exact erased | (rw [armedCount_notifyPipe]; exact erased)

def expiredOpenTarget (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline)
    (id : OpenFileId) (target : OpenTarget) : OpenTarget :=
  if id = file then .timerfd { state with timer := .expired deadline } else
    match target with
    | .epoll s => .epoll (s.notify (· == file) (Poll.POLLIN.setWidth 32))
    | t => t

theorem expiredKernel_openFile {k : KernelData} {id : OpenFileId} {opened : OpenFile}
    (present : k.openFiles.openFiles.get? id = some opened)
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    (expiredKernel k file state deadline time).openFiles.openFiles.get? id =
      some { opened with target := expiredOpenTarget file state deadline id opened.target } := by
  rw [Std.TreeMap.get?_eq_getElem?] at present
  simp only [expiredKernel, KernelData.notifyReady, OpenFileTable.mapEpolls,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_modify]
  by_cases eq : file = id
  · subst file
    simp [expiredOpenTarget, present]
  · have cmp : compare file id ≠ .eq := by simpa using eq
    simp only [cmp, ↓reduceIte, present, Option.map_some, expiredOpenTarget, Ne.symm eq]
    cases hit : opened.target <;> simp <;> rw [← hit]

theorem expiredKernel_openFile_map {k : KernelData} {file : OpenFileId} {timer : OpenFile}
    {state : Timerfd.State} (deadline : Deadline) (time : TimeState)
    (found : k.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd state)
    (id : OpenFileId) (observe : OpenFile → α)
    (timerEq : ∀ (f : OpenFile) s s', observe { f with target := .timerfd s } =
      observe { f with target := .timerfd s' })
    (epollEq : ∀ (f : OpenFile) s s', observe { f with target := .epoll s } =
      observe { f with target := .epoll s' }) :
    ((expiredKernel k file state deadline time).openFiles.openFiles.get? id).map observe =
      (k.openFiles.openFiles.get? id).map observe := by
  rw [Std.TreeMap.get?_eq_getElem?] at found
  simp only [expiredKernel, KernelData.notifyReady, OpenFileTable.mapEpolls,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_modify]
  by_cases eq : file = id
  · subst id
    have cmp : compare file file = .eq := by simp
    simp only [cmp, ↓reduceIte, found, Option.map_some, Option.some.injEq]
    cases timer with
    | mk t off flags =>
      dsimp only at target
      subst t
      exact timerEq ⟨.timerfd state, off, flags⟩ _ _
  · have cmp : compare file id ≠ .eq := by simpa using eq
    simp only [cmp, ↓reduceIte]
    cases h : k.openFiles.openFiles[id]? with
    | none => rfl
    | some f =>
      rcases f with ⟨t, off, flags⟩
      cases t <;> first | rfl | exact congrArg some (epollEq ⟨.external, off, flags⟩ _ _)

theorem accessOk_expiredKernel {k : KernelData} {access address length}
    (h : AccessOk k access address length) (file state deadline time) :
    AccessOk (expiredKernel k file state deadline time) access address length := h

theorem iovecsAccessOk_expiredKernel {k : KernelData} {access iov count}
    (h : IovecsAccessOk k access iov count) (file state deadline time) :
    IovecsAccessOk (expiredKernel k file state deadline time) access iov count := by
  induction iov generalizing count with
  | nil => trivial
  | cons b rest ih => exact ⟨accessOk_expiredKernel h.1 _ _ _ _, ih h.2⟩

theorem expiredKernel_openFile_status {k : KernelData} {file timer state} (deadline time)
    (found : k.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd state)
    {id f} (h : k.openFiles.openFiles.get? id = some f) :
    ∃ f', (expiredKernel k file state deadline time).openFiles.openFiles.get? id = some f' ∧
      f'.status = f.status := by
  have eq := expiredKernel_openFile_map deadline time found target id OpenFile.status
    (by intros; rfl) (by intros; rfl)
  rw [h, Option.map_some] at eq
  exact Option.map_eq_some_iff.mp eq

theorem openFile_access_of_status {f g : OpenFile} (eq : f.status = g.status) :
    f.readable?.isSome = g.readable?.isSome ∧ f.writable?.isSome = g.writable?.isSome := by
  cases f; cases g; cases eq; exact ⟨rfl, rfl⟩

private def driverTarget (f : OpenFile) : Option DriverFile :=
  match f.target with
  | .driver d => some d
  | _ => none

theorem allKvmReferenced_expiredKernel {k : KernelData} {file timer state} (deadline time)
    (found : k.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd state)
    (h : k.allKvmReferenced = true) :
    (expiredKernel k file state deadline time).allKvmReferenced = true := by
  let u := expiredKernel k file state deadline time
  have drivers (id) : (u.openFiles.openFiles.get? id).map driverTarget =
      (k.openFiles.openFiles.get? id).map driverTarget :=
    expiredKernel_openFile_map deadline time found target id driverTarget (by intros; rfl) (by intros; rfl)
  have held (id f g) (hf : k.openFiles.openFiles.get? id = some f)
      (hg : u.openFiles.openFiles.get? id = some g) (dg : driverTarget g = driverTarget f) :
      u.openFileHeld id = k.openFileHeld id := by
    simp only [KernelData.openFileHeld, KernelData.openFileHeldByDriver, KernelData.openFileHeldByKvm,
      KernelData.openFileHeldByVcpuMapping, KernelData.openFileHeldByKvmRun, hf, hg, Option.any_some]
    cases tf : f.target <;> cases tg : g.target <;>
      simp only [driverTarget, tf, tg, Option.some.injEq, reduceCtorEq] at dg <;>
      first | rfl | contradiction | cases dg; rfl
  change u.allKvmReferenced = true
  simp only [KernelData.allKvmReferenced, Bool.and_eq_true, List.all_eq_true] at h ⊢
  constructor
  · intro ⟨id, g⟩ mem
    have hg := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    have eq := drivers id
    change u.openFiles.openFiles.get? id = some g at hg
    rw [hg, Option.map_some] at eq
    obtain ⟨f, hf, dg⟩ := Option.map_eq_some_iff.mp eq.symm
    have prev := h.1 (id, f) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hf)
    rw [held id f g hf hg dg.symm]
    cases tf : f.target <;> cases tg : g.target <;>
      simp only [driverTarget, tf, tg, Option.some.injEq, reduceCtorEq] at dg <;>
      first | rfl | contradiction | cases dg; simpa only [tf] using prev
  · intro vm mem
    have prev := h.2 vm mem
    simp only [KernelData.kvmVmReferenced, List.any_eq_true] at prev ⊢
    obtain ⟨⟨id, f⟩, member, hit⟩ := prev
    have hf := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    change k.openFiles.openFiles.get? id = some f at hf
    have eq := drivers id
    rw [hf, Option.map_some] at eq
    obtain ⟨g, hg, dg⟩ := Option.map_eq_some_iff.mp eq
    refine ⟨(id, g), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hg, ?_⟩
    have vcpu (id) : u.kvmVcpu? id = k.kvmVcpu? id := rfl
    cases tf : f.target <;> cases tg : g.target <;>
      simp only [driverTarget, tf, tg, Option.some.injEq, reduceCtorEq] at dg <;>
      first | contradiction | simpa only [tf, OpenTarget.testKvmObject] using hit | cases dg
    rename_i d
    cases d with
    | null _ | nsm _ => simpa only [tf, OpenTarget.testKvmObject] using hit
    | kvm obj =>
      cases obj <;> simp only [vcpu, OpenTarget.testKvmObject] <;>
        simpa only [tf, OpenTarget.testKvmObject] using hit

theorem expiredKernel_openFile_ready {k : KernelData} {file timer state} (deadline time)
    (found : k.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd state)
    {id : OpenFileId} {permit P : OpenFile → Prop}
    (access : ∀ {f g}, f.status = g.status → permit g → permit f)
    (static : ∀ f, P f → (∃ inode, f.target = .file inode) ∨ (∃ tty, f.target = .tty tty) ∨
      f.target = .external)
    (ready : ∃ f, k.openFiles.openFiles.get? id = some f ∧ (permit f → P f)) :
    ∃ g, (expiredKernel k file state deadline time).openFiles.openFiles.get? id = some g ∧
      (permit g → P g) := by
  obtain ⟨f, hf, ok⟩ := ready
  by_cases allowed : permit f
  · exact ⟨f, expiredKernel_static k id f hf (static f (ok allowed)) file timer state deadline
      time found target, ok⟩
  · obtain ⟨g, hg, eq⟩ := expiredKernel_openFile_status deadline time found target hf
    exact ⟨g, hg, fun permitted => (allowed (access eq.symm permitted)).elim⟩

theorem writeTable_expiredKernel {k : KernelData} {file timer state} (deadline time)
    (found : k.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd state)
    {table : FileTable} {fd : Nat} {present : TtyId → Prop}
    (ready : ∀ entry, table.descriptors.get? fd = some entry →
      ∃ f, k.openFiles.openFiles.get? entry.openFileId = some f ∧
        (f.writable?.isSome = true → ∃ tty, f.target = .tty tty ∧ present tty ∧
          f.hasFlag OpenFlags.O_NONBLOCK = false)) :
    ∀ entry, table.descriptors.get? fd = some entry →
      ∃ f, (expiredKernel k file state deadline time).openFiles.openFiles.get? entry.openFileId =
        some f ∧ (f.writable?.isSome = true → ∃ tty, f.target = .tty tty ∧ present tty ∧
          f.hasFlag OpenFlags.O_NONBLOCK = false) := by
  intro entry he
  apply expiredKernel_openFile_ready deadline time found target _ _ (ready entry he)
  · intro f g eq hg
    exact (openFile_access_of_status eq).2.trans hg
  · rintro f ⟨tty, ht, _⟩
    exact Or.inr (Or.inl ⟨tty, ht⟩)

private theorem anyOpenFile_expiredKernel {k : KernelData} {file timer state} (dl tm)
    (found : k.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd state)
    (p : OpenFile → Bool)
    (timerEq : ∀ (f : OpenFile) s s', p {f with target := .timerfd s} = p {f with target := .timerfd s'})
    (epollEq : ∀ (f : OpenFile) s s', p {f with target := .epoll s} = p {f with target := .epoll s'}) :
    (expiredKernel k file state dl tm).openFiles.openFiles.toList.any (fun pair => p pair.2) =
      k.openFiles.openFiles.toList.any (fun pair => p pair.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨⟨id, f⟩, mem, hit⟩
  · have eq := expiredKernel_openFile_map dl tm found target id p timerEq epollEq
    have hf := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    rw [Std.TreeMap.get?_eq_getElem?, hf, Option.map_some] at eq
    obtain ⟨g, hg, same⟩ := Option.map_eq_some_iff.mp eq.symm
    exact ⟨(id, g), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hg, same.trans hit⟩
  · have eq := expiredKernel_openFile_map dl tm found target id p timerEq epollEq
    have hf := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    change k.openFiles.openFiles.get? id = some f at hf
    rw [hf, Option.map_some] at eq
    obtain ⟨g, hg, same⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨(id, g), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hg, same.trans hit⟩

private theorem pipePoll_expiredKernel {k : KernelData} {file timer state} (dl tm)
    (found : k.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd state)
    {f : OpenFile} {id} (pipe : f.target = .pipe id) (mask : BitVec 16) :
    FileOperations.pollReadiness (expiredKernel k file state dl tm) f mask =
      FileOperations.pollReadiness k f mask := by
  let u := expiredKernel k file state dl tm
  have buffer : u.pipe? id = k.pipe? id := rfl
  have readers : u.pipeHasReader id = k.pipeHasReader id := by
    unfold KernelData.pipeHasReader
    rw [buffer]
    apply congrArg (fun modeled => modeled || _)
    exact anyOpenFile_expiredKernel dl tm found target
      (fun g => match g.target.testPipe with
        | .is pipe => pipe == id && decide g.Readable
        | .isNot | .unknown => false) (by intros; rfl) (by intros; rfl)
  have writers : u.pipeHasWriter id = k.pipeHasWriter id :=
    anyOpenFile_expiredKernel dl tm found target
      (fun g => match g.target.testPipe with
        | .is pipe => pipe == id && decide g.Writable
        | .isNot | .unknown => false) (by intros; rfl) (by intros; rfl)
  change FileOperations.pollReadiness u f mask = _
  rw [pollReadiness_pipe u pipe, pollReadiness_pipe k pipe, buffer, readers, writers]

private theorem pollFile_expiredKernel {k : KernelData} {file timer state} (dl tm)
    (found : k.openFiles.openFiles.get? file = some timer) (timerTarget : timer.target = .timerfd state)
    {id f} (hf : k.openFiles.openFiles.get? id = some f) {e} (ok : PollEntryTarget k e f.target) :
    let u := expiredKernel k file state dl tm
    ∃ g, u.openFiles.openFiles.get? id = some g ∧ g.status = f.status ∧
      PollEntryTarget u e g.target ∧ FileOperations.pollReadiness u g (pollFilter e) =
        FileOperations.pollReadiness k f (pollFilter e) := by
  let u := expiredKernel k file state dl tm
  have lookup := expiredKernel_openFile hf file state dl tm
  by_cases same : id = file
  · subst id
    obtain rfl := Option.some.inj (hf.symm.trans found)
    have noIn : e.events &&& Poll.POLLIN = 0 := by
      rw [timerTarget] at ok
      rcases ok with can | ⟨_, h⟩ | h | ⟨_, h⟩ <;> first | exact h | cases h | cases can
    let g := { f with target := OpenTarget.timerfd {state with timer := .expired dl} }
    refine ⟨g, ?_, rfl, Or.inr (Or.inr (Or.inl noIn)), ?_⟩
    · simpa only [expiredOpenTarget, ↓reduceIte] using lookup
    · change FileOperations.pollReadiness u g (pollFilter e) = _
      rw [pollReadiness_timerfd u (show g.target = .timerfd _ from rfl), pollReadiness_timerfd k timerTarget,
        timerfd_masked _ e noIn, timerfd_masked _ e noIn]
  · have ne : ∀ s, f.target ≠ .epoll s := by
      intro s eq
      rw [eq] at ok
      rcases ok with can | ⟨_, h⟩ | h | ⟨_, h⟩ <;> first | cases h | cases can
    have unchanged : expiredOpenTarget file state dl id f.target = f.target := by
      cases ht : f.target <;> simp only [expiredOpenTarget, same, ↓reduceIte]
      exact (ne _ ht).elim
    rw [unchanged] at lookup
    refine ⟨f, lookup, rfl, ok, ?_⟩
    by_cases hp : ∃ i, f.target = .pipe i
    · obtain ⟨i, hi⟩ := hp
      exact pipePoll_expiredKernel dl tm found timerTarget hi _
    · exact pollReadiness_eq_of_not_pipe (k := k) (k' := u) rfl (fun _ => rfl)
        (fun i hi => hp ⟨i, hi⟩) _

theorem pollTable_expiredKernel {k : KernelData} {table entries}
    {rd : LinuxUser.Poll.Entry → FileOperations.PollReadiness}
    (targets : PollTargetsOk k table entries)
    (ready : ∀ e ∈ entries, ∀ ctx, (Syscalls.Files.Poll.readiness k table e).run ctx = .ok (rd e, ctx))
    {file opened st dl} (tm : TimeState) (found : k.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd st) :
    let u := expiredKernel k file st dl tm
    (∀ e ∈ entries, ∀ ctx, (Syscalls.Files.Poll.readiness u table e).run ctx = .ok (rd e, ctx)) ∧
      PollTargetsOk u table entries := by
  constructor
  · intro e he ctx
    apply Eq.trans _ (ready e he ctx)
    by_cases neg : e.descriptor.toInt < 0
    · rw [readiness_negative _ _ _ neg, readiness_negative _ _ _ neg]
    cases hd : table.descriptors.get? e.descriptor.toNat with
    | none => rw [readiness_closed _ _ _ neg hd, readiness_closed _ _ _ neg hd]
    | some d =>
      cases hf : k.openFiles.openFiles.get? d.openFileId with
      | none =>
        have absent : (expiredKernel k file st dl tm).openFiles.openFiles.get? d.openFileId = none := by
          rw [expiredKernel_openFile_lookup, hf, Option.map_none]
        rw [readiness_dangling _ table e d neg hd absent, readiness_dangling k table e d neg hd hf]
      | some f =>
        cases path : f.hasFlag OpenFlags.O_PATH with
        | false =>
          obtain ⟨g, hu, flags, _, same⟩ := pollFile_expiredKernel dl tm found target hf
            (targets e he (by omega) d hd f hf path)
          have path' : g.hasFlag OpenFlags.O_PATH = false := by
            simpa only [OpenFile.hasFlag, flags] using path
          rw [readiness_openFile _ _ _ _ _ neg hd hu, readiness_openFile _ _ _ _ _ neg hd hf]
          simp only [path, path', Bool.false_eq_true, ↓reduceIte, same]
        | true =>
          obtain ⟨g, hg, flags⟩ := expiredKernel_openFile_status dl tm found target hf
          have path' : g.hasFlag OpenFlags.O_PATH = true := by
            simpa only [OpenFile.hasFlag, flags] using path
          rw [readiness_openFile _ _ _ _ _ neg hd hg, readiness_openFile _ _ _ _ _ neg hd hf]
          simp only [path, path', ↓reduceIte]
  · intro e he nn d hd g hg path
    have eq := expiredKernel_openFile_map dl tm found target d.openFileId OpenFile.status
      (by intros; rfl) (by intros; rfl)
    rw [hg, Option.map_some] at eq
    obtain ⟨f, hf, flags⟩ := Option.map_eq_some_iff.mp eq.symm
    have path' : f.hasFlag OpenFlags.O_PATH = false := by
      simpa only [OpenFile.hasFlag, flags] using path
    obtain ⟨g', hg', _, ok, _⟩ := pollFile_expiredKernel dl tm found target hf
      (targets e he nn d hd f hf path')
    obtain rfl := Option.some.inj (hg.symm.trans hg')
    exact ok

theorem PollReady.expiredKernel {k args space limit bytes rd}
    (p : PollReady k args space limit bytes rd)
    {file opened st dl} (tm : TimeState) (found : k.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd st) (_armed : st.timer = .armed dl) :
    PollReady (LinuxUserProofs.VM.expiredKernel k file st dl tm) args space limit bytes rd := by
  obtain ⟨table, ht, ready, targets⟩ := p.table
  refine ⟨p.spaceFound, p.limitFound, p.timeout, p.positive, p.small, p.readable, p.writable,
    p.entries, ⟨table, ht, pollTable_expiredKernel targets ready tm found target⟩, p.noFile, allKvmReferenced_expiredKernel dl tm found target p.kvm⟩

theorem TimersExpired.memory {a b : KernelData}
    (h : TimersExpired a b) :
    b.currentSpace? = a.currentSpace? ∧ b.backing = a.backing ∧ b.current = a.current ∧
    b.tasks = a.tasks := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | expire _ _ _ _ _ ih => exact ih

end LinuxUserProofs.VM
