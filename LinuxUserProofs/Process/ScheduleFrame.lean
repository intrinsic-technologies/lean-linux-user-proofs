import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUser.Machine

structure UserSwitch (s u : KernelState) (fromTid toTid : Tid) (outgoing incoming : Task)
    (saved : ThreadContext) (events : List Event) : Prop where
  silent : events = []
  parked : u.external.task? fromTid = some {outgoing with phase := .parked (ThreadContext.capture s)}
  active : u.external.task? toTid = some {incoming with phase := .user}
  tables : u.external = {s.external with tasks := u.external.tasks, current := some toTid}
  installed : u = {saved.installUser s with external := u.external}

private theorem deliver_quiet {p : Machine.Platform} {s : KernelState} {tid : Tid} {task : Task}
    (active : s.external.task? tid = some task) (quiet : task.signalPending = false)
    (unnotified : task.rseqNotify = false) : Engine.deliverSignals p s tid [] none = .next s [] := by
  change Rseq.onUserReturn tid _ = _
  simp only [active, quiet, Bool.false_eq_true, ite_false]
  change Rseq.onUserReturn tid (.next s []) = _
  have refresh : Rseq.refreshIfNotified s.external tid = .ok s.external := by
    simp [Rseq.refreshIfNotified, active, unnotified]
  simp only [Rseq.onUserReturn, refresh]

theorem schedule_user_switch {p : Machine.Platform} {s u : KernelState} {fromTid toTid : Tid}
    {outgoing incoming : Task} {saved : ThreadContext} {events : List Event}
    (different : fromTid ≠ toTid) (current : s.external.current = some fromTid)
    (fromTask : s.external.task? fromTid = some outgoing) (runs : outgoing.phase = .user)
    (toTask : s.external.task? toTid = some incoming) (parked : incoming.phase = .parked saved)
    (quiet : incoming.signalPending = false) (unregistered : outgoing.rseq = none)
    (oldRefresh : outgoing.rseqNotify = false) (newRefresh : incoming.rseqNotify = false)
    (groupLives : (s.external.process? incoming.process).bind (·.groupExit) = none)
    (step : Engine.step p s (.schedule toTid) = .next u events) :
    UserSwitch s u fromTid toTid outgoing incoming saved events := by
  let old := {outgoing with phase := .parked (ThreadContext.capture s)}
  let newTask := {incoming with phase := .user}
  let k := {s.external.setTask fromTid old with current := some toTid}
  let after := k.setTask toTid newTask
  let resumed : KernelState := {saved.installUser s with external := after}
  have active : after.task? toTid = some newTask := by simp [after, task?_setTask]
  have unchanged : Rseq.scheduleRefresh outgoing = outgoing := by
    have sameFlag : outgoing.rseq.isSome = outgoing.rseqNotify := by simp [unregistered, oldRefresh]
    unfold Rseq.scheduleRefresh
    rw [sameFlag]
  have deliver : Engine.deliverSignals p resumed toTid [] none = .next resumed [] :=
    deliver_quiet (task := newTask) active quiet newRefresh
  obtain ⟨ref, atTarget, same⟩ := taskAt?_of_task? toTask
  have noWork : incoming.exitWork = none := by simp [Task.exitWork, parked]
  have scheduled : Engine.schedule p s toTid = .next u events := by
    simpa only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] using step
  unfold Engine.schedule at scheduled
  simp only [Id.run, atTarget, same, parked, groupLives,
    current, fromTask, runs] at scheduled
  by_cases debug : Machine.debugPending s = true
  · by_cases shadow : (ThreadContext.capture s).inShadow = true <;> simp [different, debug, shadow] at scheduled
  by_cases shadow : (ThreadContext.capture s).inShadow = true
  · simp [different, shadow] at scheduled
  · by_cases ring : s.CPL = 3
    · simp [different, debug, shadow, ring, unchanged, noWork] at scheduled
      change Engine.deliverSignals p resumed toTid [] none = _ at scheduled
      rw [deliver] at scheduled
      obtain ⟨states, logs⟩ := Step.Result.next.inj scheduled
      rw [← states, ← logs]
      exact ⟨rfl, by
        change (k.setTask toTid newTask).task? fromTid = _
        rw [task?_setTask, ite_eq_right (Ne.symm different)]
        change (s.external.setTask fromTid old).task? fromTid = _
        simp [task?_setTask, old], active, rfl, rfl⟩
    · simp [different, debug, shadow, ring] at scheduled

theorem schedule_frame {p : Machine.Platform} {s u : KernelState} {fromTid toTid : Tid}
    {outgoing incoming : Task} {saved : ThreadContext} {events : List Event}
    (different : fromTid ≠ toTid) (current : s.external.current = some fromTid)
    (fromTask : s.external.task? fromTid = some outgoing) (runs : outgoing.phase = .user)
    (toTask : s.external.task? toTid = some incoming) (parked : incoming.phase = .parked saved)
    (quiet : incoming.signalPending = false) (unregistered : outgoing.rseq = none)
    (oldRefresh : outgoing.rseqNotify = false) (newRefresh : incoming.rseqNotify = false)
    (groupLives : (s.external.process? incoming.process).bind (·.groupExit) = none)
    (step : Engine.step p s (.schedule toTid) = .next u events) :
    events = [] ∧
      u.external.task? fromTid = some {outgoing with phase := .parked (ThreadContext.capture s)} ∧
      u.external.task? toTid = some {incoming with phase := .user} ∧
      ThreadContext.capture u = saved ∧
      u.external = {s.external with tasks := u.external.tasks, current := some toTid} := by
  have switch := schedule_user_switch different current fromTask runs toTask parked quiet
    unregistered oldRefresh newRefresh groupLives step
  exact ⟨switch.silent, switch.parked, switch.active, congrArg ThreadContext.capture switch.installed,
    switch.tables⟩

theorem schedule_idle_parked {p : Machine.Platform} {s u : KernelState} {tid : Tid}
    {task : Task} {saved : ThreadContext} {events : List Event}
    (idle : s.external.current = none) (found : s.external.task? tid = some task)
    (parked : task.phase = .parked saved) (quiet : task.signalPending = false)
    (unnotified : task.rseqNotify = false) (groupLives : (s.external.process? task.process).bind (·.groupExit) = none)
    (step : Engine.step p s (.schedule tid) = .next u events) :
    events = [] ∧ u = {saved.installUser s with external :=
      ({s.external with current := some tid} : KernelData).setTask tid {task with phase := .user}} := by
  let active := {task with phase := .user}
  let k := ({s.external with current := some tid} : KernelData).setTask tid active
  let resumed : KernelState := {saved.installUser s with external := k}
  have installed : resumed.external.task? tid = some active := by simp [resumed, k, task?_setTask]
  have delivered : Engine.deliverSignals p resumed tid [] none = .next resumed [] :=
    deliver_quiet installed quiet unnotified
  obtain ⟨ref, atTarget, same⟩ := taskAt?_of_task? found
  have sched : Engine.schedule p s tid = .next u events := by
    change (if _ then Step.Result.reject else Engine.schedule p s tid) = .next u events at step
    split at step <;> first | contradiction | exact step
  have noWork : task.exitWork = none := by simp [Task.exitWork, parked]
  simp only [Engine.schedule, Id.run, atTarget, same, idle, parked, noWork, groupLives] at sched
  change Engine.deliverSignals p resumed tid [] none = _ at sched
  obtain ⟨state, log⟩ := Step.Result.next.inj (sched.symm.trans delivered)
  exact ⟨log, state⟩

end LinuxUserProofs.TwoProcessFrame
