import LinuxUserProofs.Process.SocketProjection

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUser.Syscalls

private def KeepsPipes {α} (body : SysM α) : Prop :=
  ∀ ctx value next, body.run ctx = .ok (value, next) → next.kernel.pipes = ctx.kernel.pipes

private theorem keeps_bind {α β} {body : SysM α} {f : α → SysM β} (one : KeepsPipes body)
    (two : ∀ a, KeepsPipes (f a)) : KeepsPipes (body >>= f) := by
  intro ctx value next result
  rw [StateT.run_bind] at result
  cases got : body.run ctx with
  | error stop => rw [got] at result; contradiction
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    rw [got] at result
    exact (two a mid value next result).trans (one ctx a mid got)

private theorem keeps_pure {α} (a : α) : KeepsPipes (pure a) := by
  intro ctx _ _ equal
  cases equal
  rfl

private theorem keeps_throw {α} (s : Stop) : KeepsPipes (throw s : SysM α) := by
  intro ctx _ _ equal
  cases equal

private theorem keeps_get : KeepsPipes (get : SysM Context) := by
  intro ctx _ _ equal
  cases equal
  rfl

private theorem keeps_answer : KeepsPipes readAnswer := by
  intro ctx value next ok
  cases ctx with
  | mk k answers es pages cpu =>
    cases answers <;> cases ok <;> rfl

private theorem keeps_setTime (t : TimeState) : KeepsPipes (setTime t) := by
  intro ctx _ _ equal
  cases equal
  rfl

private theorem keeps_readTime (clock : Clock) : KeepsPipes (Time.readTime clock) := by
  unfold Time.readTime
  apply keeps_bind keeps_answer
  intro sec
  cases sec <;> try apply keeps_throw
  rename_i seconds
  apply keeps_bind keeps_answer
  intro nano
  cases nano <;> try apply keeps_throw
  rename_i nanoseconds
  dsimp only
  by_cases bounds : seconds ≥ 2^64
  · simp only [bounds, ite_true]
    apply keeps_throw
  · simp only [bounds, ite_false]
    apply keeps_bind keeps_get
    intro ctx
    split
    · apply keeps_bind (keeps_setTime _)
      intro; apply keeps_pure
    · apply keeps_throw

private theorem keeps_deadline (d : Deadline) : KeepsPipes (Time.readAtOrAfter d) := by
  unfold Time.readAtOrAfter
  apply keeps_bind (keeps_readTime _)
  intro now
  split <;> first | apply keeps_throw | apply keeps_pure

private theorem keeps_expire (file : OpenFileId) (st : Timerfd.State) : KeepsPipes (Syscalls.Timerfd.expire file st) := by
  have body : Syscalls.Timerfd.expire file st = (do
      let .armed d := st.timer | throw (.input .invalid)
      discard (Time.readAtOrAfter d)
      modify fun ctx => {ctx with kernel.openFiles.openFiles :=
        ctx.kernel.openFiles.openFiles.modify file fun f => {f with target := .timerfd {st with timer := .expired d}}}
      modifyKernel (·.notifyReady file Epoll.EPOLLIN)
      return 0) := rfl
  rw [body]
  split <;> try apply keeps_throw
  rename_i d _
  apply keeps_bind
  · change KeepsPipes (Functor.mapConst () (Time.readAtOrAfter d))
    intro ctx value next result
    change (Prod.map (fun _ => ()) id <$> ((Time.readAtOrAfter d).run ctx)) = _ at result
    cases h : (Time.readAtOrAfter d).run ctx with
    | error stop => rw [h] at result; contradiction
    | ok pair => obtain ⟨v, k⟩ := pair; rw [h] at result; cases result; exact keeps_deadline _ _ _ _ h
  · intro _
    apply keeps_bind
    · intro ctx value next equal; cases equal; rfl
    · intro _
      apply keeps_bind
      · intro ctx value next equal; cases equal; rfl
      · intro; apply keeps_pure

private theorem keeps_trigger (file : OpenFileId) : KeepsPipes (Syscalls.trigger file) := by
  unfold Syscalls.trigger
  apply keeps_bind keeps_get
  intro ctx
  split
  · split <;> first | apply keeps_expire | apply keeps_throw
  · apply keeps_throw

private theorem pipes_run {k : KernelData} {answers body cpu result}
    (kept : KeepsPipes body) (accepted : Syscalls.run k answers body cpu = .ok result) :
    result.kernel.pipes = k.pipes := by
  unfold Syscalls.run Syscalls.runOutcome at accepted
  rw [StateT.run_map] at accepted
  generalize h : StateT.run body _ = run at accepted
  cases run with
  | error stop => cases accepted
  | ok pair =>
    obtain ⟨value, next⟩ := pair
    simp only [bind, Except.bind, Functor.map, Except.map] at accepted
    split at accepted
    · cases accepted
    · cases accepted
      exact kept _ _ _ h

theorem trigger_pipes {p s u file ans log} (accepted : Engine.step p s (.trigger file ans) = .next u log) :
    u.external.pipes = s.external.pipes := by
  simp only [Engine.step] at accepted
  split at accepted
  · contradiction
  · cases run : Syscalls.run s.external ans (Syscalls.trigger file) (Engine.cpuInfo p) with
    | error stop =>
      rw [run] at accepted
      cases stop <;> contradiction
    | ok result =>
      simp only [run, Rseq.guardTransition] at accepted
      split at accepted
      · cases accepted
        exact pipes_run (keeps_trigger _) run
      · contradiction

theorem reapExternal_pipes {p s u pid log} (accepted : Engine.step p s (.reapExternal pid) = .next u log) :
    u.external.pipes = s.external.pipes := by
  simp only [Engine.step] at accepted
  split at accepted
  · contradiction
  · split at accepted
    · rename_i next got
      cases accepted
      unfold KernelData.reapExternal at got
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
      obtain ⟨_, _, _, _, rfl⟩ := got
      rfl
    · contradiction

private theorem wake_pipes (k : KernelData) (pid : ProcessId) (t : Tid) (signal : Nat) :
    (k.wakeForSignal pid t signal).1.pipes = k.pipes := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  split <;> rfl

private theorem queued_pipes {k next : KernelData} {pid a answers remaining}
    (queued : k.queueParentNotification pid a answers = some (next, remaining)) :
    next.pipes = k.pipes := by
  unfold KernelData.queueParentNotification at queued
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at queued
  obtain ⟨child, _, status, _, owner, _, task, _, parent, _, leader, _, packet⟩ := queued
  have done (info : Signal.Info) (dumped : Option Bool) (rest : List Answer) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let p := w.modifyProcess task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}
      let n := p.modifyProcess pid fun g => {g with coreDumped := dumped}
      (if (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0 then n.reapProcess pid else n, rest) =
        (next, remaining) → next.pipes = k.pipes := by
    dsimp only
    intro eq
    have first := congrArg Prod.fst eq
    dsimp only at first
    split at first <;> rw [← first] <;> exact wake_pipes ..
  split at packet <;> try simp only [Option.bind_some, Option.some.injEq] at packet
  all_goals first | exact done _ _ _ packet | contradiction | skip
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp packet
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | skip
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | contradiction

theorem notify_exit {k next : KernelData} {answers events}
    (observed : k.notifyParent answers = some (next, events)) :
    ∃ pid proc status, k.notifyingChild = some pid ∧ k.process? pid = some proc ∧
      proc.exitStatus = some status ∧ events = [.exit pid status] ∧ next.pipes = k.pipes := by
  unfold KernelData.notifyParent at observed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at observed
  obtain ⟨pid, waiting, status, committed, packet⟩ := observed
  obtain ⟨proc, found, recorded⟩ := committed
  refine ⟨pid, proc, status, waiting, found, recorded, ?_⟩
  cases answers with
  | nil => cases packet
  | cons answer rest =>
    simp only [Option.bind_eq_some_iff] at packet
    obtain ⟨allocated, _, ⟨after, tail⟩, queued, eq⟩ := packet
    cases tail with
    | nil =>
      cases Option.some.inj eq
      exact ⟨rfl, queued_pipes (next := after) queued⟩
    | cons => cases eq

theorem notify_pipes {k next : KernelData} {answers events}
    (observed : k.notifyParent answers = some (next, events)) :
    next.pipes = k.pipes := by
  obtain ⟨_, _, _, _, _, _, _, kept⟩ := notify_exit observed
  exact kept

theorem network_pipes {p s u id event log} (step : Engine.step p s (.network id event) = .next u log) :
    u.external.pipes = s.external.pipes :=
  congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.pipes) (EngineProjection.network_view step)

end LinuxUserProofs.TwoProcessFrame
