import LinuxUserProofs.VM.CallContract

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine

def ExitSiteWithTimers : Prop :=
  ∀ {img : Image KernelData} (G : Image.Instrs engineMachine img) {α : Type}
    (obs : KernelState → Decision → List α) (tid : Tid) (Fin : KernelData → Nat → Prop),
    (∀ st, ExpiryKeeps (fun k => Fin k st)) →
    ∃ C : ProcessControl G.lifting programDecision obs, C.CountKept ∧ C.ExpiryKept ∧
      (∀ x th acc, Agrees G.lifting x → Running x tid th → OnlyTask x.machine tid →
        ExitThread img tid Fin th → C.Holds x [] acc 6) ∧
      ∀ y evs acc, C.Done y evs acc → (∀ t', y.positions t' = none) ∧
        ∃ k₀ k task proc st, Fin k₀ st ∧ PhaseChanged k₀ k tid ∧ k.task? tid = some task ∧
          (∃ entry, task.phase = .syscall entry) ∧ task.signalPending = false ∧
          TimersExpired (exitGroupKernel k tid task proc (.exited st)) y.machine.external ∧
          evs = [.exit task.process (.exited st)]

def ExitCallWithTimers : Prop :=
  ∀ {img : Image KernelData} (G : Image.Instrs engineMachine img) {α : Type}
    (obs : KernelState → Decision → List α) (tid : Tid) (Fin : KernelData → Nat → Prop),
    ExpiryLocalImage img → (∀ st, ExpiryKeeps (fun k => Fin k st)) →
    ∃ C : ProcessControl G.lifting programDecision obs, C.CountKept ∧ C.ExpiryKept ∧
      (∀ x th acc, Agrees G.lifting x → Running x tid th → OnlyTask x.machine tid →
        ExitThread img tid Fin th → ExpiryLocal img.code th.cursor.body → C.Holds x [] acc 6) ∧
      ∀ y evs acc, C.Done y evs acc → (∀ t', y.positions t' = none) ∧
        ∃ k₀ k task proc st, Fin k₀ st ∧ PhaseChanged k₀ k tid ∧ k.task? tid = some task ∧
          (∃ entry, task.phase = .syscall entry) ∧ task.signalPending = false ∧
          TimersExpired (exitGroupKernel k tid task proc (.exited st)) y.machine.external ∧
          evs = [.exit task.process (.exited st)]

variable {img : Image KernelData} {tid : Tid} {G : Image.Instrs engineMachine img}
  {file : OpenFileId} {state : Timerfd.State} {dl : Deadline} {tm : TimeState}

theorem ExitReady.expired {k : KernelData} (h : ExitReady k tid) :
    ExitReady (expiredKernel k file state dl tm) tid := by
  obtain ⟨task, proc, ha, fresh⟩ := h.alone
  exact ⟨currentQuiet_expiredKernel h.quiet _ _ _ _, h.positive, task, proc,
    ha.expired _ _ _ _, fresh⟩

private theorem syscall_withStore {x : State img} {th : Thread KernelData} {args m f F site cont s}
    (ha : Agrees G.lifting x) (hr : Running x tid th)
    (hs : th.step img = .kernel args m (.block f site cont s)) (hc : SysCall img f F site cont)
    (k : KernelData) : (th.withStore k).step img = .kernel args k (.block f site cont s) := by
  obtain ⟨task, ht, hu⟩ := hr.user
  have hat : ThreadAt G 0 th ((ThreadContext.capture x.machine).install default) :=
    ((ha.tasks tid _ hr.position).user ht hu).2.2.2.1
  obtain ⟨_, he⟩ | ⟨_, he, -⟩ := Thread.step_kernel hs <;> cases he
  obtain ⟨hone, body₀, hb, hargs⟩ := hc.block
  have hi := hat.index_eq_zero hc.func hone
  obtain ⟨e, he, _, is, _, hd, hbody, _⟩ := hat
  have hF := hc.func
  rw [Image.func_of_entry he, Option.some.injEq] at hF
  subst hF
  rw [hi, InstrsOn.drop_zero] at hd
  have hb' := ((G.fn _ _ he).block _ _ hb).block
  have hbare : Body.sysArgs th.cursor.body = some (List.range Reg.count) := by
    rw [hbody, ← hargs, ← hb']
    exact congrArg (fun p : Σ n, InstrsOn KernelData Target Target.sig n => Body.sysArgs p.2.block) hd.symm
  have hlast : ¬ th.index + 1 < (e.func.counts th.label).length := by omega
  rw [Thread.step_last (Image.func_of_entry he) hlast] at hs
  rw [Thread.step_last (t := th.withStore k) (Image.func_of_entry he) hlast]
  obtain ⟨fn, lbl, ix, ⟨scope, body, store⟩, stack⟩ := th
  change Body.sysArgs body = _ at hbare
  match body, hbare with
  | .terminate (.call ⟨.sys, a⟩ fr), _ =>
    change Thread.transfer img fn lbl stack (.call ⟨.sys, scope.select a, store⟩ (fr.eval scope)) = _ at hs
    change Thread.transfer img fn lbl stack (.call ⟨.sys, scope.select a, k⟩ (fr.eval scope)) = _
    by_cases hl : ∃ b, (fr.eval scope).target = .local b
    · obtain ⟨b, hl⟩ := hl
      rw [Thread.transfer_call_sys_of _ _ _ _ _ _ hl] at hs ⊢
      injection hs with h _ r
      rw [h, r]
    · rw [Thread.transfer_call_nonlocal _ _ _ _ _ _ fun b h => hl ⟨b,h⟩] at hs
      cases hs

private theorem startGroupExit_expired {k : KernelData} {task : Task} {proc : LinuxUser.Process}
    {st : ExitStatus} {entry : SyscallEntry} (hp : task.phase = .syscall entry)
    (hq : task.signalPending = false) :
    startGroupExit (expiredKernel k file state dl tm) tid task proc st =
      expiredKernel (startGroupExit k tid task proc st) file state dl tm := by
  have quiet (base : KernelData) :
      base.retargetSignals tid task (~~~task.blockedSignals) = base := by
    simp [KernelData.retargetSignals, hq]
  simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil,
    Syscalls.Exit.beginThread, Task.exitWork, hp, quiet, Option.isSome_none, Bool.false_eq_true,
    ite_false, Task.heldWait, Id.run, pure]
  split <;> split <;> first | rfl | contradiction

private theorem StagedFrom.expired {x : State img} {k : KernelData} {task proc status stage}
    (h : StagedFrom x k tid task proc status stage) :
    StagedFrom (expiredState x file state dl tm) (expiredKernel k file state dl tm)
      tid task proc status stage := by
  obtain ⟨e, hp⟩ := h.pending
  have commute : stagedKernel (expiredKernel k file state dl tm) tid task proc status stage =
      expiredKernel (stagedKernel k tid task proc status stage) file state dl tm := by
    cases stage with
    | enter => exact startGroupExit_expired hp h.quiet
    | stage phase => cases phase <;> simp only [stagedKernel, startGroupExit_expired hp h.quiet] <;> rfl
  refine ⟨h.found, h.pending, h.quiet, ?_, h.staged.expired _ _ _ _⟩
  change expiredKernel x.machine.external file state dl tm = _ ∨
    expiredKernel x.machine.external file state dl tm = _
  rw [commute]
  rcases h.kernel with hi | hs
  · exact .inl (by rw [hi])
  · exact .inr (by rw [hs]; rfl)

private theorem StagedFrom.sockets {x : State img} {k : KernelData} {task proc status stage}
    (h : StagedFrom x k tid task proc status stage) : x.machine.external.sockets = k.sockets := by
  obtain ⟨e, phase⟩ := h.pending
  have base := startGroupExit_sockets k tid task proc status phase h.quiet
  rcases h.kernel with eq | eq <;> rw [eq] <;> cases stage with
  | enter => exact base
  | stage phase => cases phase <;> exact base

private theorem StagedFrom.openFiles {x : State img} {k : KernelData} {task proc status stage}
    (h : StagedFrom x k tid task proc status stage) : x.machine.external.openFiles = k.openFiles := by
  obtain ⟨e, hp⟩ := h.pending
  have base := startGroupExit_openFiles k tid task proc status e hp h.quiet
  rcases h.kernel with h | h <;> rw [h] <;> cases stage with
  | enter => exact base
  | stage phase => cases phase <;> exact base

variable {α : Type} {obs : KernelState → Decision → List α} {Fin : KernelData → Nat → Prop}

theorem ProcessControl.exitCall_count : (ProcessControl.exitCall G (obs := obs) tid Fin).CountKept := by
  intro x evs acc b d y events ha h hd hstep
  have files {a b : KernelData} (he : a.openFiles = b.openFiles) : armedCount a ≤ armedCount b := by
    simp only [armedCount, armedTimers, he, Nat.le_refl]
  obtain ⟨-, ⟨th, hrun, halone, ⟨args, m, f, F, site, cont, s, hs, hsite, -, -, hready, -⟩, -⟩ |
    ⟨f, site, cont, s, regs, k₀, hp, hnum, hready, -⟩ |
    ⟨k₀, k, task, proc, st, stage, -, -, -, hstaged, -⟩⟩ := h
  · have hstore : th.cursor.store = x.machine.external := by
      obtain ⟨task, htask, huser⟩ := hrun.user
      exact ((ha.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
    have hzombies : NoExternalZombie x.machine.external := by
      obtain ⟨_, _, ready, -⟩ := hready.alone
      exact hstore ▸ ready.zombies
    rcases ha.lone_call G hrun halone hs hsite d with hrej | ⟨-, hvm⟩ |
      ⟨inputs, z, rfl, hvm, -, -, hphase, -⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · rw [hrej] at hstep; cases hstep
    · rw [hvm] at hstep; cases hstep; exact Nat.le_refl _
    · rw [hvm] at hstep; cases hstep; exact Nat.le_of_eq hphase.armedCount
    · exact hd.elim
    · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
    · exact hd.elim
    · exact hd.elim
  · obtain ⟨task, proc, ready, -⟩ := hready.alone
    obtain ⟨task', e, htask', hpending, -⟩ := hp.entry
    rw [ready.found] at htask'
    cases htask'
    have hquiet := (hready.quiet.task hp.current ready.found).signals
    rcases hp.every_of ha (hp.reply_exitGroup_every ha hready.quiet hnum ready.found ready.group
        ready.alone hready.positive ready.robust ready.namespaceReady ready.children ready.modeled) d with
      hrej | ⟨-, hvm⟩ | ⟨answers, rfl, ⟨-, z, hz, -, -, hkernel⟩ | ⟨-, z, hz, -, -, hkernel⟩⟩ |
        ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · rw [hrej] at hstep; cases hstep
    · rw [hvm] at hstep; cases hstep; exact Nat.le_refl _
    · rw [hz] at hstep
      cases hstep
      apply files
      rw [hkernel]
      exact startGroupExit_openFiles _ _ _ _ _ e hpending hquiet
    · rw [hz] at hstep
      cases hstep
      apply files
      rw [hkernel]
      exact (exitGroupKernel_facts _ _ _ _ _ e ready.found hpending hquiet ready.alone).2.2
    · exact hd.elim
    · rw [vm_reject (engine_reap_noExternalZombie pid ready.zombies)] at hstep; cases hstep
    · exact hd.elim
    · exact hd.elim
  · rcases hstaged.every ha d with hrej | ⟨-, z, hz, hfiles, -⟩ | ⟨-, stage', -, z, hz, hfiles, -⟩ |
      ⟨-, -, z, hz, -, hfiles, -⟩ | ⟨file, answers, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · rw [hrej] at hstep; cases hstep
    · rw [hz] at hstep; cases hstep; exact files hfiles
    · rw [hz] at hstep; cases hstep; exact files hfiles
    · rw [hz] at hstep; cases hstep; exact files hfiles
    · exact hd.elim
    · exact hd.elim
    · exact hd.elim

theorem ProcessControl.exitCall_stable (keep : ∀ st, ExpiryKeeps (fun k => Fin k st)) :
    (ProcessControl.exitCall G (obs := obs) tid Fin).ExpiryKept := by
  intro x evs acc b file opened state dl tm ha h hf ht hs
  obtain ⟨he, h⟩ := h
  refine ⟨he, ?_⟩
  rcases h with ⟨th, hr, ho, ⟨args, m, f, F, site, cont, s, step, hc, hl, hn, ready, fin⟩, hb⟩ |
    ⟨f, site, cont, s, regs, k₀, hp, hn, ready, phase, fin, hb⟩ |
    ⟨k₀, k, task, proc, st, stage, phase, fin, fresh, staged, hb⟩
  · obtain ⟨task, ht', hu⟩ := hr.user
    have store := ((ha.tasks tid _ hr.position).user ht' hu).2.2.2.2.2
    refine .inl ⟨_, hr.expired file state dl tm, ho, ⟨args, _, f, F, site, cont, s,
      syscall_withStore ha hr step hc _, hc, hl, hn, ?_, ?_⟩, hb⟩
    · exact (store ▸ ready : ExitReady x.machine.external tid).expired
    · exact keep _ _ _ _ _ _ _ hf ht hs (store ▸ fin)
  · have hf₀ : k₀.openFiles.openFiles.get? file = some opened := by
      obtain ⟨_, _, _, _, _, he⟩ := phase
      rw [he] at hf
      exact hf
    exact .inr (.inl ⟨f, site, cont, s, regs, _, hp.expired _ _ _ _, hn, ready.expired,
      phase.expired _ _ _ _, keep _ _ _ _ _ _ _ hf₀ ht hs fin, hb⟩)
  · rw [staged.openFiles] at hf
    have hf₀ : k₀.openFiles.openFiles.get? file = some opened := by
      obtain ⟨_, _, _, _, _, he⟩ := phase
      rw [he] at hf
      exact hf
    exact .inr (.inr ⟨_, _, task, proc, st, stage, phase.expired _ _ _ _,
      keep _ _ _ _ _ _ _ hf₀ ht hs fin, fresh, staged.expired, hb⟩)

theorem exitSiteWithTimers : ExitSiteWithTimers := by
  intro img G α obs tid Fin keep
  refine ⟨ProcessControl.exitCall G tid Fin, ProcessControl.exitCall_count,
    ProcessControl.exitCall_stable keep, ?_, ?_⟩
  · intro x th acc _ hr ho he
    exact ⟨rfl, .inl ⟨th, hr, ho, he, Nat.le_refl _⟩⟩
  · intro y evs acc done
    obtain ⟨hn, k₀, k, task, proc, st, fin, hp, found, pending, quiet, eq, ev⟩ := done
    exact ⟨hn, k₀, k, task, proc, st, fin, hp, found, pending, quiet, eq ▸ .refl _, ev⟩

theorem exitCallWithTimers : ExitCallWithTimers := by
  intro img G α obs tid Fin _ keep
  obtain ⟨C, count, stable, holds, done⟩ := exitSiteWithTimers G obs tid Fin keep
  exact ⟨C, count, stable, fun x th acc ha hr ho he _ => holds x th acc ha hr ho he, done⟩

theorem ExitThread.statement_withTimers_site {x : State img} {th : Thread KernelData}
    (exit : ExitThread img tid Fin th) (ha : Agrees G.lifting x) (hr : Running x tid th)
    (ho : OnlyTask x.machine tid) (absent : ∀ id, th.cursor.store.socket? id = none) :
    CanAdvanceFromAllowed x.machine NoOutsidePipeActions ∧ ∀ decisions : Nat → Decision, (∀ i, NoOutsidePipeActions (decisions i)) →
      Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ (n : Nat) (y : State img), ∃ k₀ k task proc st,
        let tr := machine.trace exitStops x.machine (prefixOf decisions n)
        tr.ending = .stopped ∧ y.machine = tr.state ∧ Agrees G.lifting y ∧
          (∀ t, y.positions t = none) ∧ Fin th.cursor.store st ∧
          TimersExpired th.cursor.store k₀ ∧ PhaseChanged k₀ k tid ∧ k.task? tid = some task ∧
          TimersExpired (exitGroupKernel k tid task proc (.exited st)) y.machine.external ∧
          tr.events = [.exit task.process (.exited st)] := by
  let P := fun k st => Fin th.cursor.store st ∧ TimersExpired th.cursor.store k
  have stable : ∀ st, ExpiryKeeps (fun k => P k st) := by
    rintro st k f o s dl tm hf ht hs ⟨fin, expired⟩
    exact ⟨fin, expired.appendExpiry tm hf ht hs⟩
  have start : ExitThread img tid P th := by
    obtain ⟨args, m, f, F, site, cont, stack, step, call, live, num, ready, fin⟩ := exit
    exact ⟨args, m, f, F, site, cont, stack, step, call, live, num, ready, fin, .refl _⟩
  let C := ProcessControl.exitCall G (obs := fun _ _ => ([] : List Unit)) tid P
  have network : C.RejectsNetwork := by
    apply C.rejectsNetwork_of_absent
    intro z evs acc b agree holds id
    have expired {a b : KernelData} (hist : TimersExpired a b) : b.sockets = a.sockets := by
      induction hist with
      | refl => rfl
      | expire _ _ _ _ _ ih => exact ih
    have phaseSockets {a b : KernelData} (phase : PhaseChanged a b tid) : b.sockets = a.sockets := by
      obtain ⟨_, _, _, _, _, he⟩ := phase
      rw [he]; rfl
    have eq : z.machine.external.sockets = th.cursor.store.sockets := by
      rcases holds.2 with ⟨u, run, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hist⟩, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, phase, ⟨_, hist⟩, _⟩ |
        ⟨_, _, _, _, _, _, phase, ⟨_, hist⟩, _, staged, _⟩
      · obtain ⟨task, found, user⟩ := run.user
        rw [← ((agree.tasks tid _ run.position).user found user).2.2.2.2.2]
        exact expired hist
      · exact (phaseSockets phase).trans (expired hist)
      · rw [staged.sockets]
        exact (phaseSockets phase).trans (expired hist)
    simpa only [KernelData.socket?, eq] using absent id
  have initial : C.Holds x [] [] 6 := ⟨rfl, .inl ⟨th, hr, ho, start, Nat.le_refl _⟩⟩
  obtain ⟨advance, fair⟩ := C.statement_withTimers ProcessControl.exitCall_count
    (ProcessControl.exitCall_stable stable) (fun _ _ _ => rfl) network G.runRule ha initial
  refine ⟨advance, fun decisions passive hf hok => ?_⟩
  obtain ⟨n, y, stopped, state, agree, hd⟩ := fair decisions passive hf hok
  obtain ⟨noneLeft, k₀, k, task, proc, st, ⟨fin, expired⟩, phase, found, _, _, kernel, events⟩ :=
    hd
  exact ⟨n, y, k₀, k, task, proc, st, stopped, state, agree, noneLeft, fin, expired,
    phase, found, kernel ▸ .refl _, events⟩

theorem ExitThread.statement_withTimers {x : State img} {th : Thread KernelData}
    (exit : ExitThread img tid Fin th) (_locality : ExpiryLocal img.code th.cursor.body)
    (_hloc : ExpiryLocalImage img) (ha : Agrees G.lifting x) (hr : Running x tid th)
    (ho : OnlyTask x.machine tid) (absent : ∀ id, th.cursor.store.socket? id = none) :
    CanAdvanceFromAllowed x.machine NoOutsidePipeActions ∧ ∀ decisions : Nat → Decision, (∀ i, NoOutsidePipeActions (decisions i)) →
      Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ (n : Nat) (y : State img), ∃ k₀ k task proc st,
        let tr := machine.trace exitStops x.machine (prefixOf decisions n)
        tr.ending = .stopped ∧ y.machine = tr.state ∧ Agrees G.lifting y ∧
          (∀ t, y.positions t = none) ∧ Fin th.cursor.store st ∧
          TimersExpired th.cursor.store k₀ ∧ PhaseChanged k₀ k tid ∧ k.task? tid = some task ∧
          TimersExpired (exitGroupKernel k tid task proc (.exited st)) y.machine.external ∧
          tr.events = [.exit task.process (.exited st)] :=
  ExitThread.statement_withTimers_site exit ha hr ho absent

end LinuxUserProofs.VM
