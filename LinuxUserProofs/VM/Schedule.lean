import LinuxUserProofs.VM.Reply

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Machine

inductive Outgoing (s : KernelState) : KernelData → Prop where
  | none (hcurrent : s.external.current = none) : Outgoing s s.external
  | user {t₀ : Tid} {task₀ : Task} (hcurrent : s.external.current = some t₀)
      (htask : s.external.task? t₀ = some task₀) (huser : task₀.phase = .user) (hcpl : s.CPL = 3) :
      Outgoing s (s.external.setTask t₀ { task₀ with phase := .parked (ThreadContext.capture s) })
  | starting {t₀ : Tid} {task₀ : Task} {c : ThreadContext} {a : BitVec 64}
      (hcurrent : s.external.current = some t₀) (htask : s.external.task? t₀ = some task₀)
      (hphase : task₀.phase = .starting c a) : Outgoing s s.external

structure ScheduleReady (s : KernelState) (t : Tid) : Prop where
  incoming : ∀ task, s.external.task? t = some task → s.external.current ≠ some t →
    (∃ c a, task.phase = .starting c a) ∨ (∃ c, task.phase = .parked c)
  outgoing : ∀ u task, s.external.current = some u → s.external.task? u = some task → u ≠ t →
    task.phase = .user ∨ ∃ c a, task.phase = .starting c a
  exitWork : ∀ task, s.external.task? t = some task → task.exitWork = none
  groupExit : ∀ task, s.external.task? t = some task →
    (s.external.process? task.process).bind (·.groupExit) = none

  incomingNotify : ∀ task c, s.external.task? t = some task → task.phase = .parked c →
    s.external.current ≠ some t → task.rseqNotify = false
  outgoingNotify : ∀ u task, s.external.current = some u → s.external.task? u = some task →
    u ≠ t → task.phase = .user → task.rseq.isSome = task.rseqNotify

theorem scheduleRefresh_eq {task : Task} (h : task.rseq.isSome = task.rseqNotify) :
    Rseq.scheduleRefresh task = task := by simp [Rseq.scheduleRefresh, h]

theorem schedule_next {p : Machine.Platform} {s s' : KernelState} {t : Tid}
    {events : List Event} (hsignals : (s.external.task? t).all (fun task => !task.signalPending))
    (ready : ScheduleReady s t)
    (h : Engine.step p s (.schedule t) = .next s' events) :
    events = [] ∧
      ((s.external.current = some t ∧ s' = s) ∨
        ∃ target kernel, s.external.task? t = some target ∧ s.external.current ≠ some t ∧
          Outgoing s kernel ∧
          ((∃ c a, target.phase = .starting c a ∧
              s' = { s with external := { kernel with current := some t } }) ∨
            (∃ c, target.phase = .parked c ∧
              s' = { c.installUser s with
                external := KernelData.setTask { kernel with current := some t } t
                  { target with phase := .user } }))) := by
  have scheduled : Engine.schedule p s t = .next s' events := by
    change (if (s.external.current.isNone && s.external.notifyingChild.isSome) = true then
      Step.Result.reject else Engine.schedule p s t) = _ at h
    split at h
    · cases h
    · exact h
  clear h
  let conclusion : Prop :=
    events = [] ∧
      ((s.external.current = some t ∧ s' = s) ∨
        ∃ target kernel, s.external.task? t = some target ∧ s.external.current ≠ some t ∧
          Outgoing s kernel ∧
          ((∃ c a, target.phase = .starting c a ∧
              s' = { s with external := { kernel with current := some t } }) ∨
            (∃ c, target.phase = .parked c ∧
              s' = { c.installUser s with
                external := KernelData.setTask { kernel with current := some t } t
                  { target with phase := .user } })))
  change conclusion
  unfold Engine.schedule at scheduled
  simp only [Id.run] at scheduled
  split at scheduled
  · rename_i ref href
    by_cases current : s.external.current = some t
    · simp only [current, beq_self_eq_true, ↓reduceIte] at scheduled
      split at scheduled <;> cases scheduled <;> exact ⟨rfl, .inl ⟨current, rfl⟩⟩
    · have currentBool : (s.external.current == some t) = false := by
        simpa only [beq_eq_false_iff_ne] using current
      have htargetTask : s.external.task? t = some ref.task := TaskAt.lookup ref
      have exitWork := ready.exitWork ref.task htargetTask
      have groupExit := ready.groupExit ref.task htargetTask
      simp only [currentBool, Bool.false_eq_true, ↓reduceIte, groupExit] at scheduled
      rcases ready.incoming ref.task htargetTask current with ⟨c, a, incoming⟩ | ⟨c, incoming⟩
      · simp only [incoming, show ((Task.Phase.starting c a) == .exec) = false from rfl,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind] at scheduled
        have done (kernel : KernelData) (outgoing : Outgoing s kernel)
            (next : Step.Result.next {s with external := {kernel with current := some t}} [] =
              .next s' events) : conclusion := by
          cases next
          exact ⟨rfl, .inr ⟨ref.task, kernel, htargetTask, current, outgoing, .inl ⟨c, a, incoming, rfl⟩⟩⟩
        cases hcurrentTask : s.external.current with
        | none =>
          apply done s.external (.none hcurrentTask)
          simpa [hcurrentTask, exitWork, Pure.pure] using scheduled
        | some u =>
          have different : u ≠ t := fun e => current (e ▸ hcurrentTask)
          cases found : s.external.task? u with
          | none => simp [hcurrentTask, found, Pure.pure] at scheduled
          | some task =>
            rcases ready.outgoing u task hcurrentTask found different with phase | ⟨c₀, a₀, phase⟩
            · simp only [hcurrentTask, found, phase] at scheduled
              split at scheduled
              · cases scheduled
              split at scheduled
              · cases scheduled
              split at scheduled
              · cases scheduled
              rename_i cpl
              apply done _ (.user hcurrentTask found phase (by simpa using cpl))
              simpa [exitWork, Pure.pure, scheduleRefresh_eq
                (ready.outgoingNotify u task hcurrentTask found different phase)] using scheduled
            · apply done _ (.starting hcurrentTask found phase)
              simpa [hcurrentTask, found, phase, exitWork, Pure.pure] using scheduled
      · simp only [incoming, show ((Task.Phase.parked c) == .exec) = false from rfl,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind] at scheduled
        have done (kernel : KernelData) (outgoing : Outgoing s kernel)
            (next : Engine.deliverSignals p {c.installUser s with
                external := ({kernel with current := some t} : KernelData).setTask t
                  {ref.task with phase := .user}} t [] = .next s' events) : conclusion := by
          have quiet : (({kernel with current := some t} : KernelData).setTask t
              {ref.task with phase := .user}).task? t |>.all (fun task => !task.signalPending) := by
            rw [htargetTask] at hsignals
            have pending : ref.task.signalPending = false := by simpa using hsignals
            simp [task?_setTask]
            exact pending
          have notify := ready.incomingNotify ref.task c htargetTask incoming current
          rw [deliverSignals_quiet quiet (by
            change ((KernelData.setTask _ t {ref.task with phase := .user}).task? t).all _
            simp [task?_setTask, notify]) _ none] at next
          cases next
          exact ⟨rfl, .inr ⟨ref.task, kernel, htargetTask, current, outgoing, .inr ⟨c, incoming, rfl⟩⟩⟩
        cases hcurrentTask : s.external.current with
        | none =>
          apply done s.external (.none hcurrentTask)
          simpa [hcurrentTask, exitWork, Pure.pure] using scheduled
        | some u =>
          have different : u ≠ t := fun e => current (e ▸ hcurrentTask)
          cases found : s.external.task? u with
          | none => simp [hcurrentTask, found, Pure.pure] at scheduled
          | some task =>
            rcases ready.outgoing u task hcurrentTask found different with phase | ⟨c₀, a₀, phase⟩
            · simp only [hcurrentTask, found, phase] at scheduled
              split at scheduled
              · cases scheduled
              split at scheduled
              · cases scheduled
              split at scheduled
              · cases scheduled
              rename_i cpl
              apply done _ (.user hcurrentTask found phase (by simpa using cpl))
              simpa [exitWork, Pure.pure, scheduleRefresh_eq
                (ready.outgoingNotify u task hcurrentTask found different phase)] using scheduled
            · apply done _ (.starting hcurrentTask found phase)
              simpa [hcurrentTask, found, phase, exitWork, Pure.pure] using scheduled
  · cases scheduled

theorem Outgoing.task? {s : KernelState} {kernel : KernelData} (h : Outgoing s kernel) (t' : Tid) :
    (kernel.task? t' = s.external.task? t' ∧ (s.external.current = some t' →
        ∃ task₀ c a, s.external.task? t' = some task₀ ∧ task₀.phase = .starting c a)) ∨
      ∃ task₀, s.external.current = some t' ∧ s.external.task? t' = some task₀ ∧
        task₀.phase = .user ∧ s.CPL = 3 ∧
        kernel.task? t' = some { task₀ with phase := .parked (ThreadContext.capture s) } := by
  cases h with
  | none hcurrent => exact .inl ⟨rfl, fun hc => by rw [hcurrent] at hc; exact nomatch hc⟩
  | @user t₀ task₀ hcurrent htask huser hcpl =>
    by_cases ht : t₀ = t'
    · subst ht
      exact .inr ⟨task₀, hcurrent, htask, huser, hcpl, by rw [task?_setTask]; simp⟩
    · refine .inl ⟨by rw [task?_setTask]; simp [ht], fun hc => ?_⟩
      rw [hcurrent] at hc
      exact absurd (Option.some.inj hc) ht
  | @starting t₀ task₀ c a hcurrent htask hphase =>
    refine .inl ⟨rfl, fun hc => ?_⟩
    rw [hcurrent] at hc
    cases hc
    exact ⟨task₀, c, a, htask, hphase⟩

theorem Outgoing.spaces {s : KernelState} {kernel : KernelData} (h : Outgoing s kernel) :
    kernel.spaces = s.external.spaces ∧ kernel.backing = s.external.backing := by
  cases h <;> exact ⟨rfl, rfl⟩


variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {k₀ : KernelData}

theorem settleTask_kept {m₀ m : KernelState} {t : Tid} {pos : Position img} {task task' : Task}
    (h : TaskAgrees L m₀ t pos) (htask₀ : m₀.external.task? t = some task)
    (htask : m.external.task? t = some task')
    (hctx : userContext? m t task'.phase = userContext? m₀ t task.phase)
    (hcpl : ∀ th, pos = .user th → task'.phase = .user → m.CPL = 3) :
    settleTask img K k₀ m t (some pos) = some (some (pos.refresh m.external)) := by
  cases pos with
  | user th =>
    obtain ⟨task₀, c, htask₀', hc, hready, hb, -, -, -⟩ := h
    rw [htask₀] at htask₀'
    cases htask₀'
    rw [settleTask_user htask (hctx.trans hc) hready (hcpl th rfl)
      fun h => Resume.not_atBlock_thread h.1]
    simp [Resume.settle_thread (L.resumes hb)]
  | kernel r =>
    obtain ⟨task₀, htask₀', hc, -⟩ := h
    rw [htask₀] at htask₀'
    cases htask₀'
    exact settleTask_kernel htask (hctx.trans hc)

theorem TaskAgrees.user_context {m : KernelState} {t : Tid} {th : Thread KernelData} {task : Task}
    (h : TaskAgrees L m t (.user th)) (htask : m.external.task? t = some task) :
    ∃ c, userContext? m t task.phase = some c := by
  obtain ⟨task', c, htask', hc, -⟩ := h
  rw [htask] at htask'
  cases htask'
  exact ⟨c, hc⟩

theorem Agrees.schedule_quiet {x : State img} (h : Agrees L x) {u : Tid} {m : KernelState}
    {events : List Event} (hsignals : (x.machine.external.task? u).all (fun task => !task.signalPending))
    (ready : ScheduleReady x.machine u)
    (hengine : Engine.step Machine.Profile.platform x.machine (.schedule u) = .next m events) :
    events = [] ∧ step img K x (.schedule u) = .next ⟨m, refreshAll m.external x.positions⟩ [] ∧
      Agrees L ⟨m, refreshAll m.external x.positions⟩ := by
  obtain ⟨hevents, hcases⟩ := schedule_next (s' := m) hsignals ready hengine
  subst hevents
  suffices hkept : (∀ t pos, x.positions t = some pos → ∃ task task',
      x.machine.external.task? t = some task ∧ m.external.task? t = some task' ∧
      task'.space = task.space ∧
      userContext? m t task'.phase = userContext? x.machine t task.phase ∧
      ∀ th, pos = .user th → task'.phase = .user → m.CPL = 3) ∧
      (∀ sid, CodeInSpace img x.machine.external sid → CodeInSpace img m.external sid) ∧
      (ProcessorReady x.machine → ProcessorReady m) ∧ (SyscallSetup x.machine → SyscallSetup m) by
    obtain ⟨hkept, hcode, hproc, hsetup⟩ := hkept
    have hsettle : ∀ t, settleTask img K x.machine.external m t (x.positions t) =
        some (refreshAll m.external x.positions t) := by
      intro t
      cases hp : x.positions t with
      | none => simp only [refreshAll, hp, Option.map_none]; rfl
      | some pos =>
        obtain ⟨task, task', htask, htask', -, hctx, hcpl⟩ := hkept t pos hp
        simp only [refreshAll, hp, Option.map_some]
        exact settleTask_kept (h.tasks t pos hp) htask htask' hctx hcpl
    have hok : MachineOk img m (refreshAll m.external x.positions) := by
      refine MachineOk.of_agrees h (fun t pos hpos => ?_) (fun t task pos₀ hpos₀ htask => ?_)
        (fun sid hc _ => hcode sid hc) hproc hsetup
      · simp only [refreshAll, Option.map_eq_some_iff] at hpos
        obtain ⟨pos₀, hpos₀, -⟩ := hpos
        exact ⟨pos₀, hpos₀⟩
      · obtain ⟨task₁, task', htask₁, htask', hspace, -⟩ := hkept t pos₀ hpos₀
        rw [htask] at htask₁
        cases htask₁
        exact ⟨task', htask', hspace⟩
    have hstep : step img K x (.schedule u) = .next ⟨m, refreshAll m.external x.positions⟩ [] := by
      simp only [step, hengine, nextPositions, ownPositions, Option.bind_some,
        settle_eq hsettle hok]
    exact ⟨rfl, hstep, h.schedule hstep⟩
  rcases hcases with ⟨-, rfl⟩ | ⟨target, kernel, htarget, hne, hout, hincoming⟩
  ·
    refine ⟨fun t pos hpos => ?_, fun _ hc => hc, id, id⟩
    have hagree := h.tasks t pos hpos
    cases pos with
    | user th =>
      obtain ⟨task, c, htask, -, -, -, -, -, hcpl⟩ := hagree
      refine ⟨task, task, htask, htask, rfl, rfl, fun _ _ => hcpl⟩
    | kernel r =>
      obtain ⟨task, htask, -⟩ := hagree
      exact ⟨task, task, htask, htask, rfl, rfl, fun _ hth => nomatch hth⟩
  obtain ⟨hspaces, hbacking⟩ := hout.spaces
  obtain ⟨hother, hcurrent', hself, hproc, hsetup, hmspaces, hmbacking⟩ :
      (∀ t', u ≠ t' → m.external.task? t' = kernel.task? t') ∧ m.external.current = some u ∧
      ((∃ c a, target.phase = .starting c a ∧ m.external.task? u = kernel.task? u) ∨
        (∃ c, target.phase = .parked c ∧ m.external.task? u = some { target with phase := .user } ∧
          ThreadContext.capture m = c ∧ m.CPL = 3)) ∧
      (ProcessorReady x.machine → ProcessorReady m) ∧ (SyscallSetup x.machine → SyscallSetup m) ∧
      m.external.spaces = kernel.spaces ∧ m.external.backing = kernel.backing := by
    rcases hincoming with ⟨c, a, hphase, rfl⟩ | ⟨c, hphase, rfl⟩
    · exact ⟨fun _ _ => rfl, rfl, .inl ⟨c, a, hphase, rfl⟩, fun hp => hp.external _,
        fun hs => hs.external _, rfl, rfl⟩
    · refine ⟨fun t' ht => ?_, rfl, .inr ⟨c, hphase, ?_, rfl, rfl⟩, fun hp => hp.install _ _ _ _,
        fun hs => hs.install _ _ _ _, rfl, rfl⟩
      · rw [task?_setTask]; simp [ht]; rfl
      · rw [task?_setTask]; simp
  have hkt : kernel.task? u = x.machine.external.task? u := by
    rcases hout.task? u with ⟨hk, -⟩ | ⟨task₀, hc, -⟩
    · exact hk
    · exact absurd hc hne
  refine ⟨fun t' pos hpos => ?_,
    fun sid hc => hc.of_eq (hmspaces.trans hspaces) (hmbacking.trans hbacking), hproc, hsetup⟩
  have hagree := h.tasks t' pos hpos
  by_cases ht : u = t'
  ·
    subst ht
    rcases hself with ⟨c, a, hphase, hk⟩ | ⟨c, hphase, hk, hcap, hcpl⟩
    ·
      refine ⟨target, target, htarget, hk.trans (hkt.trans htarget), rfl, by rw [hphase]; rfl, ?_⟩
      intro th _ huser'
      rw [hphase] at huser'
      exact nomatch huser'
    ·
      refine ⟨target, _, htarget, hk, rfl, ?_, fun _ _ _ => hcpl⟩
      show userContext? m u .user = userContext? x.machine u target.phase
      rw [userContext?_user hcurrent', hcap, hphase]
      rfl
  · rcases hout.task? t' with ⟨hk, hstarting⟩ | ⟨task₀, hc₀, htask₀, huser, hcpl, hk⟩
    · by_cases hc : x.machine.external.current = some t'
      ·
        obtain ⟨task₀, c, a, htask₀, hphase⟩ := hstarting hc
        refine ⟨task₀, task₀, htask₀, (hother t' ht).trans (hk.trans htask₀), rfl,
          by rw [hphase]; rfl, ?_⟩
        intro th _ huser'
        rw [hphase] at huser'
        exact nomatch huser'
      ·
        obtain ⟨task, htask⟩ : ∃ task, x.machine.external.task? t' = some task := by
          cases pos with
          | user th => obtain ⟨task, -, htask, -⟩ := hagree; exact ⟨task, htask⟩
          | kernel r => obtain ⟨task, htask, -⟩ := hagree; exact ⟨task, htask⟩
        have hne' : m.external.current ≠ some t' := by
          rw [hcurrent']; exact fun e => ht (Option.some.inj e)
        refine ⟨task, task, htask, (hother t' ht).trans (hk.trans htask), rfl,
          userContext?_of_not_current _ hc hne', ?_⟩
        intro th hth huser'
        subst hth
        obtain ⟨c, hc'⟩ := hagree.user_context htask
        rw [huser'] at hc'
        simp [userContext?, hc] at hc'
    ·
      refine ⟨task₀, _, htask₀, (hother t' ht).trans hk, rfl, ?_, fun _ _ h' => nomatch h'⟩
      show userContext? m t' (.parked (ThreadContext.capture x.machine)) =
        userContext? x.machine t' task₀.phase
      rw [huser, userContext?_user hc₀]
      rfl

end LinuxUserProofs.VM
