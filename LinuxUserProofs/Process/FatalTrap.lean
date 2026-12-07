import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls

def queuedTrap (k : KernelData) (tid : Tid) (task : Task) (proc : Process) (status : ExitStatus) : KernelData :=
  let committed := proc.groupExit.getD status
  let pending := k.pendingExecs.filter fun t _ => !(k.task? t).any (·.process == task.process)
  let prepared := {k with pendingExecs := pending}
  let marked := prepared.modifyProcess task.process fun p => {p with groupExit := some committed}
  {Exit.beginThread marked tid task committed false with current := none}

theorem queued_trap {k : KernelData} {tid : Tid} {task : Task} (proc : Process) (status : ExitStatus) {trap : Trap}
    (phase : task.phase = .trapped trap) (quiet : task.signalPending = false) :
    let next := queuedTrap k tid task proc status
    let work : Task.ExitWork := ⟨proc.groupExit.getD status, .cleanup, none, none, false⟩
    next.tasks = (k.modifyTask tid (fun t => Rseq.clear {t with phase := .exiting work, pendingSignals := []})).tasks ∧
      next.pipes = k.pipes ∧ next.spaces = k.spaces ∧ next.backing = k.backing ∧
      next.fileTables = k.fileTables ∧ next.openFiles = k.openFiles := by
  have noRetarget (s : KernelData) : s.retargetSignals tid task (~~~task.blockedSignals) = s := by
    simp [KernelData.retargetSignals, quiet]
  simp only [queuedTrap, Exit.beginThread,
    Task.exitWork, phase, noRetarget, Option.isSome_none, Bool.false_eq_true, ite_false, Task.heldWait, Id.run, pure]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fatal_trap_deferred {k : KernelData} {tid : Tid} {task : Task} {proc : Process} {trap : Trap}
    (phase : task.phase = .trapped trap) (quiet : task.signalPending = false)
    (group : k.process? task.process = some proc)
    (members : k.threadsInOrder task.process = [(tid,task)])
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (defer : 1 < k.tasks.size ∨ task.clearChildTid ≠ 0) (status : ExitStatus) :
    runOutcome k [] (Exit.fatal task.process status) = .ok ⟨.exits,queuedTrap k tid task proc status,[]⟩ := by
  have count : (queuedTrap k tid task proc status).tasks.size = k.tasks.size := by
    rw [(queued_trap proc status phase quiet).1]
    exact Std.TreeMap.size_modify
  suffices ran : (Exit.fatal task.process status).run ⟨k,[],[],none,{}⟩ =
      .ok (.exits, ⟨queuedTrap k tid task proc status,[],[],none,{}⟩) by
    simp only [runOutcome, ran]; rfl
  simp only [Exit.fatal, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.run, Except.bind, Except.pure]
  conv => lhs; arg 2; whnf
  generalize hb : ProcessId.requireNotGlobalInit _ _ = b
  rw [ordinary] at hb
  subst hb
  conv => lhs; arg 2; whnf
  dsimp only
  conv => lhs; arg 2; whnf
  simp only [group, members]
  simp only [modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  split
  · rename_i immediate
    obtain ⟨size,every⟩ := Bool.and_eq_true_iff.mp immediate
    rcases defer with peer | nonzero
    · change (1 == (queuedTrap k tid task proc status).tasks.size) = true at size
      rw [count] at size
      exact False.elim ((Nat.ne_of_lt peer) (beq_iff_eq.mp size))
    · have zero := List.all_eq_true.mp every (tid, task) List.mem_cons_self
      simp only [Bool.and_eq_true, beq_iff_eq] at zero
      exact False.elim (nonzero zero.1.2)
  · rfl

end LinuxUserProofs.EngineProjection
