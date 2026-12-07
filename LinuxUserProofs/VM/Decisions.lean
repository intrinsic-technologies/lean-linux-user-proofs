import LinuxUserProofs.VM.Control
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.Quiet

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine

section Engine

variable {p : Machine.Platform} {s : KernelState}

theorem engine_schedule_absent {t : Tid} (h : s.external.task? t = none) :
    Engine.step p s (.schedule t) = .reject := by
  have hnone : s.external.taskAt? t = none := by simp [KernelData.taskAt?, h]
  change (if (s.external.current.isNone && s.external.notifyingChild.isSome) = true then
    Step.Result.reject else Engine.schedule p s t) = .reject
  have rejected : Engine.schedule p s t = .reject := by
    simp [Engine.schedule, hnone, Id.run]
    rfl
  rw [rejected, ite_self]

theorem engine_schedule_current {t : Tid} {task : Task} (hcurrent : s.external.current = some t)
    (htask : s.external.task? t = some task)
    (hphase : task.phase = .user ∨ ∃ entry, task.phase = .syscall entry) :
    Engine.step p s (.schedule t) = .next s [] := by
  obtain ⟨ref, href, hrefTask⟩ := taskAt?_of_task? htask
  simp only [Engine.step, Engine.schedule, href, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, beq_self_eq_true, hrefTask]
  rcases hphase with huser | ⟨entry, hpending⟩
  · simp [huser, Id.run]; rfl
  · simp [hpending, Id.run]; rfl

theorem engine_reply_user {t : Tid} {task : Task} (answers : List Syscalls.Answer)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (huser : task.phase = .user) : Engine.step p s (.reply answers) = .reject := by
  obtain ⟨ref, href, hrefTask⟩ := taskAt?_of_task? htask
  have hnone : s.external.pendingSyscall? t = none := by
    simp [KernelData.pendingSyscall?, href, hrefTask, huser, Task.Phase.syscallEntry?]
  simp [Engine.step, hcurrent, hnone, htask, huser]

theorem engine_run_pending {t : Tid} {task : Task} {entry : SyscallEntry} (inputs : StepInputs)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hpending : task.phase = .syscall entry) : Engine.step p s (.run inputs) = .reject := by
  obtain ⟨ref, href, hrefTask⟩ := taskAt?_of_task? htask
  have hnone : s.external.userExecution? t = none := by
    simp [KernelData.userExecution?, href, hrefTask, hpending, Task.Phase.isUser]
  simp [Engine.step, hcurrent, hnone]

theorem engine_resume_pending {t : Tid} {task : Task} {entry : SyscallEntry} (target : Tid)
    (answers : List Syscalls.Answer) (hcurrent : s.external.current = some t)
    (htask : s.external.task? t = some task) (hpending : task.phase = .syscall entry) :
    Engine.step p s (.resume target answers) = .reject := by
  simp [Engine.step, KernelData.currentTask?, hcurrent, htask, hpending]

theorem engine_resume_notBlocked (target : Tid) (answers : List Syscalls.Answer)
    (h : ∀ task, s.external.task? target = some task →
      ∀ entry wait, task.phase ≠ .blocked entry wait) :
    Engine.step p s (.resume target answers) = .reject := by
  have refused : ∀ (body : Syscalls.SysM (BitVec 64)),
      body.run ⟨s.external, answers, [], some [], Engine.cpuInfo p⟩ = .error (.input .invalid) →
      Syscalls.run s.external answers (Syscalls.growingStacks body) (Engine.cpuInfo p) =
        .error (.input .invalid) := by
    intro body hbody
    have hgrow : (Syscalls.growingStacks body).run ⟨s.external, answers, [], none, Engine.cpuInfo p⟩ =
        .error (.input .invalid) := by
      unfold Syscalls.growingStacks
      conv => lhs; whnf
      rw [hbody]
    simp only [Syscalls.run, Syscalls.runOutcome, StateT.run_map, hgrow]
    rfl
  cases htask : s.external.task? target with
  | none =>
    have hrefused := refused
      (Syscalls.withDriverReleaseOnCompletion target (Syscalls.resumeStep target)) (by
      simp only [Syscalls.withDriverReleaseOnCompletion, htask, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, pure, StateT.run, Except.bind, Except.pure, throw, throwThe,
        MonadExceptOf.throw, StateT.lift, Function.comp_def])
    simp [Engine.step, Syscalls.resume, hrefused, Step.Result.ofStop]
  | some task =>
    have hphase := h task htask
    cases hp : task.phase with
    | blocked entry wait => exact absurd hp (hphase entry wait)
    | _ =>
      have hrefused := refused
        (Syscalls.withDriverReleaseOnCompletion target (Syscalls.resumeStep target)) (by
        simp only [Syscalls.withDriverReleaseOnCompletion, Syscalls.resumeStep, htask, hp, bind,
          StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.run, Except.bind,
          Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp_def])
      simp [Engine.step, Syscalls.resume, hrefused, Step.Result.ofStop]

def NoArmedTimer (k : KernelData) : Prop :=
  ∀ id file state deadline, k.openFiles.openFiles.get? id = some file →
    file.target = .timerfd state → state.timer ≠ .armed deadline

theorem engine_trigger_unarmed (file : OpenFileId) (answers : List Syscalls.Answer)
    (h : NoArmedTimer s.external) : Engine.step p s (.trigger file answers) = .reject := by
  have hrefused : Syscalls.run s.external answers (Syscalls.trigger file) (Engine.cpuInfo p) =
      .error (.input .invalid) := by
    cases hf : s.external.openFiles.openFiles.get? file with
    | none =>
      rw [Std.TreeMap.get?_eq_getElem?] at hf
      simp [Syscalls.run, Syscalls.runOutcome, Syscalls.trigger, hf, StateT.run, bind,
        StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure,
        throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, StateT.map]
    | some opened =>
      have hf' := hf
      rw [Std.TreeMap.get?_eq_getElem?] at hf'
      cases ht : opened.target with
      | timerfd state =>
        cases hs : state.timer with
        | armed deadline => exact absurd hs (h file opened state deadline hf ht)
        | _ =>
          simp [Syscalls.run, Syscalls.runOutcome, Syscalls.trigger, OpenTarget.testTimerfd, Syscalls.Timerfd.expire, hf',
            ht, hs, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
            Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
            Functor.map, StateT.map]
      | _ =>
        simp [Syscalls.run, Syscalls.runOutcome, Syscalls.trigger, OpenTarget.testTimerfd, hf', ht, StateT.run, bind,
          StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure,
          throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, StateT.map]
  simp [Engine.step, hrefused, Step.Result.ofStop]

theorem engine_network_absent (id : SocketId) (event : Socket.NetworkEvent)
    (absent : s.external.socket? id = none) : Engine.step p s (.network id event) = .reject := by
  have refused : Syscalls.run s.external [] (Syscalls.network id event) (Engine.cpuInfo p) =
      .error (.input .invalid) := by
    simp [Syscalls.run, Syscalls.runOutcome, Syscalls.network, Syscalls.Socket.Network.deliver, absent,
      StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      Functor.map, StateT.map]
  simp [Engine.step, refused, Step.Result.ofStop]

theorem NoArmedTimer.of_openFiles {k k' : KernelData} (h : NoArmedTimer k)
    (heq : k'.openFiles = k.openFiles) : NoArmedTimer k' := by
  intro id file state deadline hf
  rw [heq] at hf
  exact h id file state deadline hf

def NoExternalZombie (k : KernelData) : Prop :=
  ∀ pid process, k.process? pid = some process →
    (process.parentThread.isNone && process.exitStatus.isSome) = false

theorem NoExternalZombie.of_processes {k k' : KernelData} (h : NoExternalZombie k)
    (heq : k'.processes = k.processes) : NoExternalZombie k' := by
  intro pid process found
  apply h pid process
  simpa only [KernelData.process?, heq] using found

theorem NoExternalZombie.of_loadedWith {α : Type} [Elf.ByteSource α] {file : α}
    {input : Loader.Input} {launch : Loader.Launch} {s : KernelState} {tid : Tid}
    (loaded : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid) :
    NoExternalZombie s.external := by
  obtain ⟨program, choice, _, _, load⟩ := loaded
  obtain ⟨interpreter, built⟩ := load_eq_build program input launch choice tid load
  rw [built]
  intro pid process found
  simp [build_process_live program input launch choice tid interpreter found]

theorem engine_reap_noExternalZombie (pid : ProcessId) (h : NoExternalZombie s.external) :
    Engine.step p s (.reapExternal pid) = .reject := by
  have rejected : s.external.reapExternal pid = none := by
    cases found : s.external.process? pid with
    | none => simp [KernelData.reapExternal, found]
    | some process =>
      simp only [KernelData.reapExternal, found, Option.bind_eq_bind, Option.bind_some]
      change (if (process.parentThread.isNone && process.exitStatus.isSome) = true then some () else none).bind _ = none
      rw [h pid process found]
      rfl
  simp [Engine.step, rejected]

end Engine

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {k₀ : KernelData}

theorem vm_reject {x : State img} {d : Decision}
    (h : Engine.step Machine.Profile.platform x.machine d = .reject) :
    (linuxUserVM img K).step x d = .reject :=
  step_reject.mpr h

theorem Agrees.refreshAll_self {x : State img} (h : Agrees L x) :
    refreshAll x.machine.external x.positions = x.positions := by
  funext t
  cases hp : x.positions t with
  | none => simp [refreshAll, hp]
  | some pos =>
    cases pos with
    | user th =>
      obtain ⟨-, -, -, -, -, -, -, hstore, -⟩ := h.tasks t _ hp
      simp [refreshAll, hp, Thread.withStore_eq_self hstore]
    | kernel r => simp [refreshAll, hp]

theorem TaskAgrees.settle_self {m : KernelState} {t : Tid} {pos : Position img}
    (h : TaskAgrees L m t pos) :
    settleTask img K k₀ m t (some pos) = some (some (pos.refresh m.external)) := by
  cases pos with
  | user th =>
    obtain ⟨task, c, htask, hc, hready, hb, -, -, hcpl⟩ := h
    rw [settleTask_user htask hc hready hcpl fun h => Resume.not_atBlock_thread h.1]
    simp [Resume.settle_thread (L.resumes hb)]
  | kernel r =>
    obtain ⟨task, htask, hc, -⟩ := h
    exact settleTask_kernel htask hc

theorem Agrees.schedule_current {x : State img} (h : Agrees L x) {t : Tid} {task : Task}
    (hcurrent : x.machine.external.current = some t) (htask : x.machine.external.task? t = some task)
    (hphase : task.phase = .user ∨ ∃ entry, task.phase = .syscall entry) :
    (linuxUserVM img K).step x (.schedule t) = .next x [] := by
  have hengine := engine_schedule_current (p := Machine.Profile.platform) hcurrent htask hphase
  have hsettle : ∀ t', settleTask img K x.machine.external x.machine t' (x.positions t') =
      some (refreshAll x.machine.external x.positions t') := by
    intro t'
    cases hp : x.positions t' with
    | none => simp only [refreshAll, hp, Option.map_none]; rfl
    | some pos =>
      simp only [refreshAll, hp, Option.map_some]
      exact (h.tasks t' pos hp).settle_self
  have hok : MachineOk img x.machine (refreshAll x.machine.external x.positions) := by
    rw [h.refreshAll_self]; exact h.machine
  change step img K x (.schedule t) = .next x []
  simp only [step, hengine, nextPositions, ownPositions, Option.bind_some, settle_eq hsettle hok,
    h.refreshAll_self]

theorem Agrees.lone_running (G : Image.Instrs engineMachine img) {x : State img}
    (h : Agrees G.lifting x) {t : Tid} {th th' : Thread KernelData} (hrun : Running x t th)
    (halone : OnlyTask x.machine t) (hs : th.step img = .next th') (d : Decision) :
    (linuxUserVM img G.knows).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img G.knows).step x d = .next x []) ∨
      (∃ inputs y, d = .run inputs ∧ (linuxUserVM img G.knows).step x d = .next y [] ∧
        Running y t th' ∧ Agrees G.lifting y ∧ OnlyTask y.machine t ∧
        SameTasks x.machine.external y.machine.external) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img G.knows).step x d = .next y events → Agrees G.lifting y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img G.knows).step x d = .next y events → Agrees G.lifting y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img G.knows).step x d = .next y events → Agrees G.lifting y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img G.knows).step x d ≠ .next y events) := by
  obtain ⟨task, htask, huser⟩ := hrun.user
  cases d with
  | schedule u =>
    by_cases hu : u = t
    · subst hu
      exact .inr (.inl ⟨rfl, h.schedule_current hrun.current htask (.inl huser)⟩)
    · refine .inl (vm_reject (engine_schedule_absent ?_))
      cases hu' : x.machine.external.task? u with
      | none => rfl
      | some task' => exact absurd (halone u task' hu') hu
  | run inputs =>
    obtain ⟨y, hvm, hrun', hy⟩ := G.run_step hs h hrun inputs
    have hstore : th.cursor.store = x.machine.external :=
      ((h.tasks t _ hrun.position).user htask huser).2.2.2.2.2
    have hrel := h.instrRel hrun.current hrun.position htask huser
    rw [Thread.withStore_eq_self hstore] at hrel
    obtain ⟨u, hengine, -, hsame⟩ := G.runRule th th' x.machine hrel hs inputs
    have hengine' := (step_next hvm).1
    rw [hengine] at hengine'
    injection hengine' with hu
    refine .inr (.inr (.inl ⟨inputs, y, rfl, hvm, hrun', hy, ?_, ?_⟩))
    · intro t' task' ht'
      apply halone t' task'
      unfold KernelData.task? at ht' ⊢
      rw [← hsame.tasks, hu]
      exact ht'
    · rw [← hu]
      exact hsame
  | reply answers =>
    exact .inl (vm_reject (engine_reply_user answers hrun.current htask huser))
  | resume u answers =>
    refine .inl (vm_reject (engine_resume_notBlocked u answers ?_))
    intro task' htask' entry wait hblocked
    obtain rfl := halone u task' htask'
    rw [htask] at htask'
    cases htask'
    rw [huser] at hblocked
    exact nomatch hblocked
  | trigger file answers =>
    exact .inr (.inr (.inr (.inl ⟨file, answers, rfl, fun _ _ hstep => h.trigger hstep⟩)))
  | reapExternal pid =>
    exact .inr (.inr (.inr (.inr (.inl ⟨pid, rfl, fun _ _ hstep => h.reapExternal hstep⟩))))
  | network id event =>
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨id, event, rfl, fun _ _ hstep => h.network hstep⟩)))))
  | externalPipeEnd id =>
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨id, rfl, fun _ _ => externalPipeEnd_ne_next⟩)))))

theorem NoExternalZombie.run {img : Image KernelData} (G : Image.Instrs engineMachine img)
    {x y : State img} {tid th u inputs events} (hz : NoExternalZombie x.machine.external)
    (ha : Agrees G.lifting x) (hr : Running x tid th) (only : OnlyTask x.machine tid)
    (next : th.step img = .next u)
    (step : (linuxUserVM img G.knows).step x (.run inputs) = .next y events) :
    NoExternalZombie y.machine.external := by
  rcases ha.lone_running G hr only next (.run inputs) with reject | ⟨eq, _⟩ |
    ⟨_, _, _, accepted, _, _, _, same⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩
  · rw [reject] at step
    cases step
  · cases eq
  · rw [accepted] at step
    cases step
    exact hz.of_processes same.processes
  · cases eq
  · cases eq
  · cases eq
  · cases eq

theorem Agrees.lone_syscall {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {args : CFG.Values Value Reg.count} {mem : KernelData} {r : Resume KernelData}
    (hrun : Running x t th) (halone : OnlyTask x.machine t) (hs : th.step img = .kernel args mem r)
    (hsys : KernelAt img.code x.machine.RIP .syscall) (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img K).step x d = .next x []) ∨
      (∃ inputs y, d = .run inputs ∧ (linuxUserVM img K).step x d = .next y [] ∧
        y.positions t = some (.kernel r) ∧ y.machine.external.current = some t ∧
        (∃ task entry, y.machine.external.task? t = some task ∧ task.phase = .syscall entry) ∧
        OnlyTask y.machine t ∧ Agrees L y) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) := by
  obtain ⟨task, htask, huser⟩ := hrun.user
  cases d with
  | schedule u =>
    by_cases hu : u = t
    · subst hu
      exact .inr (.inl ⟨rfl, h.schedule_current hrun.current htask (.inl huser)⟩)
    · refine .inl (vm_reject (engine_schedule_absent ?_))
      cases hu' : x.machine.external.task? u with
      | none => rfl
      | some task' => exact absurd (halone u task' hu') hu
  | run inputs =>
    have hstore : th.cursor.store = x.machine.external :=
      ((h.tasks t _ hrun.position).user htask huser).2.2.2.2.2
    have hs' : (th.withStore x.machine.external).step img = .kernel args mem r := by
      rw [Thread.withStore_eq_self hstore]; exact hs
    obtain ⟨hvm, hy⟩ := h.run_syscall hrun.current hrun.position htask huser hs' hsys inputs
    refine .inr (.inr (.inl ⟨inputs, _, rfl, hvm, setPosition_same _ _ _, hrun.current,
      ?_, fun t' task' ht' => ?_, hy⟩))
    · change ∃ task' entry, (x.machine.external.setTask t _).task? t = some task' ∧
        task'.phase = .syscall entry
      rw [task?_setTask]
      simp
    · change (x.machine.external.setTask t _).task? t' = _ at ht'
      rw [task?_setTask] at ht'
      split at ht'
      · rename_i heq
        exact heq.symm
      · exact halone t' task' ht'
  | reply answers =>
    exact .inl (vm_reject (engine_reply_user answers hrun.current htask huser))
  | resume u answers =>
    refine .inl (vm_reject (engine_resume_notBlocked u answers ?_))
    intro task' htask' entry wait hblocked
    obtain rfl := halone u task' htask'
    rw [htask] at htask'
    cases htask'
    rw [huser] at hblocked
    exact nomatch hblocked
  | trigger file answers =>
    exact .inr (.inr (.inr (.inl ⟨file, answers, rfl, fun _ _ hstep => h.trigger hstep⟩)))
  | reapExternal pid =>
    exact .inr (.inr (.inr (.inr (.inl ⟨pid, rfl, fun _ _ hstep => h.reapExternal hstep⟩))))
  | network id event =>
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨id, event, rfl, fun _ _ hstep => h.network hstep⟩)))))
  | externalPipeEnd id =>
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨id, rfl, fun _ _ => externalPipeEnd_ne_next⟩)))))

theorem engine_schedule_other_pending {p : Machine.Platform} {s : KernelState} {t u : Tid}
    {task : Task} {entry : SyscallEntry} (hcurrent : s.external.current = some t)
    (htask : s.external.task? t = some task) (hpending : task.phase = .syscall entry)
    (hne : u ≠ t) : Engine.step p s (.schedule u) = .reject := by
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Engine.schedule, Id.run]
  cases hu : s.external.taskAt? u with
  | none => rfl
  | some ref =>
    cases hph : ref.task.phase <;> simp [hph, htask, hpending, hne.symm, bind, pure]

theorem Agrees.pending_any {x : State img} (h : Agrees L x) {t : Tid} {task : Task}
    {entry : SyscallEntry} (hcurrent : x.machine.external.current = some t)
    (htask : x.machine.external.task? t = some task) (hpending : task.phase = .syscall entry)
    (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img K).step x d = .next x []) ∨
      (∃ answers, d = .reply answers) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) := by
  cases d with
  | schedule u =>
    by_cases hu : u = t
    · subst hu
      exact .inr (.inl ⟨rfl, h.schedule_current hcurrent htask (.inr ⟨entry, hpending⟩)⟩)
    · exact .inl (vm_reject (engine_schedule_other_pending hcurrent htask hpending hu))
  | run inputs => exact .inl (vm_reject (engine_run_pending inputs hcurrent htask hpending))
  | reply answers => exact .inr (.inr (.inl ⟨answers, rfl⟩))
  | resume u answers =>
    exact .inl (vm_reject (engine_resume_pending u answers hcurrent htask hpending))
  | trigger file answers =>
    exact .inr (.inr (.inr (.inl ⟨file, answers, rfl, fun _ _ hstep => h.trigger hstep⟩)))
  | reapExternal pid =>
    exact .inr (.inr (.inr (.inr (.inl ⟨pid, rfl, fun _ _ hstep => h.reapExternal hstep⟩))))
  | network id event =>
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨id, event, rfl, fun _ _ hstep => h.network hstep⟩)))))
  | externalPipeEnd id =>
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨id, rfl, fun _ _ => externalPipeEnd_ne_next⟩)))))

theorem Agrees.pending_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (R : BitVec 64 → KernelData → Prop)
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = [])
    (hexec : ∀ answers, (∃ err, Syscalls.execute x.machine.external
        (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers profileCpu =
          .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute x.machine.external
        (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers profileCpu =
          .ok ⟨.returns value, k', []⟩)
    (heffect : ∀ value k', R value k' → ReturnsToCaller img x.machine.external k' t value a)
    (haddr : img.blockAddr f cont = some a) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img K).step x d = .next x []) ∨
      (∃ answers, d = .reply answers ∧
        ∃ (value : BitVec 64) (k' : KernelData) (task' : Task) (e' : SyscallEntry), R value k' ∧
          k'.task? t = some task' ∧ task'.phase = .syscall e' ∧
          ReplyReturns L x answers t f cont s body task' e' value k') ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) := by
  rcases h.pending_any hcurrent htask hphase d with hr | hs | ⟨answers, rfl⟩ | htrigger | houtside
  · exact .inl hr
  · exact .inr (.inl hs)
  · rcases h.reply_every R hcurrent hpos htask hphase hfilters hexec heffect haddr hF hb answers
      with hr | hret
    · exact .inl hr
    · exact .inr (.inr (.inl ⟨answers, rfl, hret⟩))
  · exact .inr (.inr (.inr (.inl htrigger)))
  · exact .inr (.inr (.inr (.inr houtside)))

section Lead

variable {α : Type} {Allowed : Decision → Prop} {obs : KernelState → Decision → List α}

theorem StepOk.mono {Holds Holds' : State img → List Event → List α → Nat → Prop}
    {Done : State img → List Event → List α → Prop} {x : State img} {evs : List Event}
    {acc : List α} {b : Nat} {d : Decision}
    (h : (linuxUserVM img K).StepOk exitStops productive (fun x d => obs x.machine d) Holds Done x
      evs acc b d)
    (hmono : ∀ y evs acc b, Holds y evs acc b → Holds' y evs acc b) :
    (linuxUserVM img K).StepOk exitStops productive (fun x d => obs x.machine d) Holds' Done x evs
      acc b d := by
  unfold DecisionSemantics.StepOk at h ⊢
  split at h
  · trivial
  · exact h
  · rename_i y events _
    cases hs : exitStops events with
    | true => simp only [hs, ↓reduceIte] at h ⊢; exact h
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨b', hb', hcost⟩ := h
      exact ⟨b', hmono _ _ _ _ hb', hcost⟩

theorem ProcessControl.rejectsNetwork_of_absent (C : ProcessControl L Allowed obs)
    (absent : ∀ x evs acc b, Agrees L x → C.Holds x evs acc b →
      ∀ id, x.machine.external.socket? id = none) : C.RejectsNetwork :=
  fun x evs acc b ha hx id event => vm_reject (engine_network_absent id event (absent x evs acc b ha hx id))

variable (G : Image.Instrs engineMachine img)

def Leads (tid : Tid) (u : Thread KernelData)
    (Next : State img → List Event → List α → Nat → Prop) (x : State img) (evs : List Event)
    (acc : List α) (b : Nat) : Prop :=
  ∃ th k, Running x tid th ∧ OnlyTask x.machine tid ∧ NoArmedTimer x.machine.external ∧
    NoExternalZombie x.machine.external ∧ StepsN img k th u ∧ k ≤ b ∧
    ∀ y, Agrees G.lifting y → Running y tid u → OnlyTask y.machine tid → Next y evs acc (b - k)

def NetworkPrefix (C : ProcessControl G.lifting Allowed obs) (tid : Tid) (u : Thread KernelData) :
    Prop :=
  ∀ x evs acc b id event, Agrees G.lifting x → Leads G tid u C.Holds x evs acc b →
    Allowed (.network id event) →
    (linuxUserVM img G.knows).StepOk exitStops productive (fun x d => obs x.machine d)
      (fun y events records budget => C.Holds y events records budget ∨
        Leads G tid u C.Holds y events records budget)
      C.Done x evs acc b (.network id event)

def ProcessControl.lead (C : ProcessControl G.lifting Allowed obs) {tid : Tid}
    (u : Thread KernelData) (hallowed : Allowed (.run {}))
    (hrunObs : ∀ s inputs, obs s (.run inputs) = []) (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (network : NetworkPrefix G C tid u) (outside : ∀ id, ¬ Allowed (.externalPipeEnd id)) :
    ProcessControl G.lifting Allowed obs where
  Holds x evs acc b := C.Holds x evs acc b ∨ Leads G tid u C.Holds x evs acc b
  Done := C.Done
  step x evs acc b d h hx hd := by
    rcases hx with hC | hleads
    · exact StepOk.mono (C.step x evs acc b d h hC hd) fun _ _ _ _ hy => .inl hy
    · obtain ⟨th, k, hrun, halone, htimer, hzombies, hsteps, hk, hnext⟩ := hleads
      cases hsteps with
      | zero =>
        have hC : C.Holds x evs acc b := by simpa using hnext x h hrun halone
        exact StepOk.mono (C.step x evs acc b d h hC hd) fun _ _ _ _ hy => .inl hy
      | @succ k' _ th₁ _ hs hrest =>
        unfold DecisionSemantics.StepOk
        rcases h.lone_running G hrun halone hs d with hrej | ⟨rfl, hvm⟩ |
          ⟨inputs, y, rfl, hvm, hrun', hy, halone', same⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨id, event, rfl, -⟩ | ⟨id, rfl, -⟩
        · rw [hrej]; trivial
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hschedObs]
          exact ⟨b, .inr ⟨th, k' + 1, hrun, halone, htimer, hzombies, .succ hs hrest, hk, hnext⟩, by
            simp [costOf, productive]⟩
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hrunObs]
          refine ⟨b - 1, .inr ⟨th₁, k', hrun', halone', htimer.of_openFiles same.openFiles,
            hzombies.of_processes same.processes, hrest,
            by omega, fun z hz hrunz halonez => ?_⟩,
            by simp only [costOf, productive, ↓reduceIte]; omega⟩
          have := hnext z hz hrunz halonez
          rwa [show b - 1 - k' = b - (k' + 1) by omega]
        · rw [vm_reject (engine_trigger_unarmed file answers htimer)]; trivial
        · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
        · exact network x evs acc b id event h
            ⟨th, k' + 1, hrun, halone, htimer, hzombies, .succ hs hrest, hk, hnext⟩ hd
        · exact (outside id hd).elim
  advance x evs acc b h hx := by
    rcases hx with hC | ⟨th, k, hrun, halone, -, -, hsteps, hk, hnext⟩
    · exact C.advance x evs acc b h hC
    · cases hsteps with
      | zero => exact C.advance x evs acc b h (by simpa using hnext x h hrun halone)
      | @succ k' _ th₁ _ hs hrest =>
        obtain ⟨y, hvm, -, -⟩ := G.run_step hs h hrun {}
        exact DecisionSemantics.advancesFrom_step _ _ _ hallowed hvm (.inl rfl)

theorem _root_.X86Proofs.VM.Satisfies.steps {f : Sym} {S : FnSpec KernelData}
    (hf : Satisfies img f S) {c : S.Ctx}
    {args : CFG.Values Value Reg.count} {m : KernelData} (hpre : S.pre c args m)
    {s : List (Frame KernelData)} {t : Thread KernelData}
    (ht : Thread.enterFn img f args m s = some t) :
    ∃ o, S.post c o ∧ ∃ k u, StepsN img k t u ∧ u.step img = Thread.ret img s o := by
  obtain ⟨o, hpost, t₀, u, ht₀, hreach, hret⟩ := hf.under hpre s
  rw [ht] at ht₀
  obtain rfl := Option.some.inj ht₀
  obtain ⟨_, hreach', rfl⟩ := (Thread.instr_simulates img).reaches hreach rfl
  obtain ⟨u', hu', hstep⟩ := Thread.instr_block (img := img) u
  obtain ⟨k, hk⟩ := StepsN.of_reaches (hreach'.trans hu')
  exact ⟨o, hpost, k, u', hk, hstep.trans hret⟩

end Lead

end LinuxUserProofs.VM
