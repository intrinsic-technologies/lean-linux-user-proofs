import LinuxUserProofs.VM.ExitRelease
import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.VM.Quiet
import LinuxUserProofs.VM.SyscallCommon

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Syscalls

local macro "pass_init_check" init:term : tactic => `(tactic| (
  conv => lhs; arg 2; whnf
  generalize hb : ProcessId.requireNotGlobalInit _ _ = b
  rw [$init:term] at hb
  subst hb
  conv => lhs; arg 2; whnf
  dsimp only))

theorem yieldChoice_read_yield (k : KernelData) (rest : List Answer) (events : List Event)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    Exit.YieldChoice.read ⟨k, .yield :: rest, events, growths, cpu⟩ =
      .ok (.yields, ⟨k, rest, events, growths, cpu⟩) :=
  rfl

theorem yieldChoice_read_runs (k : KernelData) (answer : Answer) (rest : List Answer)
    (events : List Event) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (other : answer ≠ .yield) :
    Exit.YieldChoice.read ⟨k, answer :: rest, events, growths, cpu⟩ =
      .ok (.runs, ⟨k, answer :: rest, events, growths, cpu⟩) := by
  cases answer <;> first | exact absurd rfl other | rfl

theorem yieldChoice_read_nil (k : KernelData) (events : List Event)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    Exit.YieldChoice.read ⟨k, [], events, growths, cpu⟩ =
      .ok (.runs, ⟨k, [], events, growths, cpu⟩) :=
  rfl

theorem lastHolderChoice_read_value {externalUser : Bool} {holders : List Tid} {holder : Nat}
    (k : KernelData) (rest : List Answer) (events : List Event)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (admitted : if holder = 0 then externalUser = true ∨ holders.length ≠ 1
      else externalUser = false ∧ holders.any (·.val == holder) = true) :
    Exit.LastHolderChoice.read externalUser holders ⟨k, .value holder :: rest, events, growths, cpu⟩ =
      .ok (⟨holder, admitted⟩, ⟨k, rest, events, growths, cpu⟩) := by
  unfold Exit.LastHolderChoice.read
  simp only [readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    StateT.set, MonadStateOf.set, pure, StateT.pure, Except.bind, Except.pure]
  rw [dite_eq_left_of_eq_true (eq_true admitted)]
  rfl

def startGroupExitMembers (k : KernelData) (pid : ProcessId)
    (process : LinuxUser.Process) (status : ExitStatus) (members : List (Tid × Task)) : KernelData :=
  let status := process.groupExit.getD status
  let prepared := { k with
    pendingExecs := k.pendingExecs.filter fun t _ => !(k.task? t).any
      (fun (member : Task) => member.process == pid) }
  let marked := prepared.modifyProcess pid fun p => { p with groupExit := some status }
  { members.foldl (fun k (id, member) => Exit.beginThread k id member status false) marked with current := none }

def startGroupExit (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : ExitStatus) : KernelData :=
  startGroupExitMembers k task.process process status [(tid, task)]

private theorem runGroupExitYieldMembers (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : BitVec 32) (cpu : CpuInfo) (members : List (Tid × Task))
    (current : k.current = some tid) (found : k.task? tid = some task)
    (group : k.process? task.process = some process) (groupMembers : k.threadsInOrder task.process = members)
    (shares : members.any (fun (_, member) => member.space != task.space) = false)
    (init : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) :
    (Exit.group status).run ⟨k, [.yield], [], some [], cpu⟩ =
      .ok (.exits, ⟨startGroupExitMembers k task.process process (.exited (status.setWidth 8).toNat) members,
        [], [], some [], cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp only [Exit.group, getCurrent, getCurrentTask, current, currentTask, bind, StateT.bind,
    get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure]
  conv =>
    lhs
    arg 2
    whnf
  change (members.any fun pair => pair.2.space != task.space) = false at shares
  pass_init_check init
  conv =>
    lhs
    arg 2
    whnf
  simp only [group, groupMembers]
  simp [shares, startGroupExitMembers, yieldChoice_read_yield, modifyKernel, setKernel, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

private theorem startGroupExit_fields (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : ExitStatus) (entry : SyscallEntry)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    let work : Task.ExitWork := ⟨process.groupExit.getD status, .cleanup, none, none, false⟩
    let next := startGroupExit k tid task process status
    next.tasks = (k.modifyTask tid
      (fun t => { t with phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false })).tasks ∧
      next.spaces = k.spaces ∧ next.backing = k.backing := by
  have noRetarget (kernel : KernelData) :
      kernel.retargetSignals tid task (~~~task.blockedSignals) = kernel := by
    unfold KernelData.retargetSignals
    simp [quiet]
  simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil, Exit.beginThread, Task.exitWork, phase, noRetarget, Option.isSome_none,
    Bool.false_eq_true, ite_false, Task.heldWait, Id.run, pure]
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem startGroupExit_task (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : ExitStatus) (entry : SyscallEntry)
    (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (other : Tid) :
    let work : Task.ExitWork := ⟨process.groupExit.getD status, .cleanup, none, none, false⟩
    (startGroupExit k tid task process status).task? other =
      if tid = other then some ({ task with phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false })
      else k.task? other := by
  intro work
  have fields := startGroupExit_fields k tid task process status entry phase quiet
  change (startGroupExit k tid task process status).tasks.get? other = _
  rw [fields.1]
  change (k.modifyTask tid _).task? other = _
  rw [task?_modifyTask, found]
  rfl

private theorem singleton_modify (k : KernelData) (tid : Tid) (task : Task) (f : Task → Task)
    (found : k.task? tid = some task) (alone : k.tasks.toList = [(tid, task)]) :
    (k.modifyTask tid f).tasks.toList = [(tid, f task)] := by
  have length : (k.modifyTask tid f).tasks.toList.length = 1 := by
    rw [Std.TreeMap.length_toList]
    change (k.tasks.modify tid f).size = 1
    rw [Std.TreeMap.size_modify, ← Std.TreeMap.length_toList, alone]
    rfl
  have selected : (k.modifyTask tid f).task? tid = some (f task) := by
    rw [task?_modifyTask]
    simp [found]
  have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr selected
  obtain ⟨pair, list⟩ := List.length_eq_one_iff.mp length
  rw [list, List.mem_singleton] at member
  rw [list, member]

def finishExitStage (k : KernelData) (tid : Tid) (work : Task.ExitWork)
    (stage : Task.ExitStage) : KernelData :=
  { k.modifyTask tid (fun t => { t with phase := .exiting { work with stage } }) with current := none }

theorem finishExitStage_task (k : KernelData) (tid : Tid) (work : Task.ExitWork)
    (stage : Task.ExitStage) (other : Tid) :
    (finishExitStage k tid work stage).task? other =
      if tid = other then (k.task? tid).map (fun t => { t with phase := .exiting { work with stage } })
      else k.task? other :=
  task?_modifyTask k tid other _

private theorem taskProcess_modify (k : KernelData) (i t : Tid) (f : Task → Task)
    (hf : ∀ task, (f task).process = task.process) :
    ((k.modifyTask i f).task? t).map Task.process = (k.task? t).map Task.process := by
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst i
    cases k.task? t <;> simp [hf]
  · rfl

private theorem forIn_preserves {α β γ : Type} (read : β → γ)
    (step : α → β → Id (ForInStep β))
    (kept : ∀ a b, (match step a b with | .done b' | .yield b' => read b') = read b)
    (xs : List α) (b : β) : read (forIn xs b step : Id β) = read b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    have h := kept a b
    simp only [List.forIn_cons]
    cases e : step a b with
    | done v => change read v = read b; simpa only [e] using h
    | yield v => exact (ih v).trans (by simpa only [e] using h)

private theorem taskProcess_retarget (k : KernelData) (i t : Tid) (task : Task) (mask : BitVec 64) :
    ((k.retargetSignals i task mask).task? t).map Task.process = (k.task? t).map Task.process := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply forIn_preserves (fun (b : BitVec 64 × KernelData) => (b.2.task? t).map Task.process)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]
        exact taskProcess_modify _ _ _ _ (fun _ => rfl)
      · simp only [ite_eq_right wake]; rfl

private theorem taskProcess_beginThread (k : KernelData) (i t : Tid) (task : Task) (status : ExitStatus) (entered : Bool) :
    ((Syscalls.Exit.beginThread k i task status entered).task? t).map Task.process =
      (k.task? t).map Task.process := by
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · rfl
  · let store := match task.phase with | .starting _ addr => some addr | _ => none
    let update (other : Task) := Rseq.clear
      {other with phase := .exiting ⟨status, .cleanup, store, task.heldWait, entered⟩, pendingSignals := []}
    have changed := (taskProcess_modify _ i t update (fun _ => rfl)).trans
      (taskProcess_retarget k i t task (~~~task.blockedSignals))
    let marked := (k.retargetSignals i task (~~~task.blockedSignals)).modifyTask i update
    change ((if !marked.onlyLiveThread i task.process
              then marked else marked.modifyProcess task.process
                (fun group => {group with groupExit := group.groupExit <|> some status})).task? t).map
        Task.process = _
    split <;> exact changed

theorem startGroupExit_taskProcess (k : KernelData) (i t : Tid) (task : Task)
    (proc : LinuxUser.Process) (status : ExitStatus) :
    ((startGroupExit k i task proc status).task? t).map Task.process = (k.task? t).map Task.process := by
  exact taskProcess_beginThread _ i t task _ false

theorem finishExitStage_taskProcess (k : KernelData) (t : Tid) (work : Task.ExitWork)
    (stage : Task.ExitStage) :
    ((finishExitStage k t work stage).task? t).map Task.process = (k.task? t).map Task.process :=
  taskProcess_modify k t t _ (fun _ => rfl)

private theorem runExitCleanup (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entered : work.pfExiting = true) (robust : task.robustHead = 0)
    (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, [], [], some [], cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .release, [], [], some [], cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, finishExitStage, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entered, Exit.cleanup, Exit.robustCleanup, robust,
    Exit.mmShared, alone, modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.run, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]

theorem exit_release_run (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (clear : Option Bool) (answers : List Answer) (prior : List Event)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (stage : work.stage = .release) :
    (Exit.advance work clear).run ⟨k, answers, prior, growths, cpu⟩ =
      match (finishExitStage k tid work .notify).releaseDeparted [task] with
      | .error reason => .error (.gap reason)
      | .ok next => ((setReleased next).run ⟨k, answers, prior, growths, cpu⟩).map
          (fun result => (.exits, result.2)) := by
  have lookup : k.currentTask? = some task := by simp [KernelData.currentTask?, current, found]
  simp only [Exit.advance, getCurrent, getCurrentTask, current, lookup, stage, bind, StateT.bind,
    get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, Except.bind,
    Except.pure, liftM, monadLift, MonadLift.monadLift, StateT.lift]
  generalize h : (finishExitStage k tid work .notify).releaseDeparted [task] = result
  unfold finishExitStage at h
  rw [h]
  cases result with
  | error why => rfl
  | ok next =>
    simp only [Except.mapError]
    cases (setReleased next) ⟨k, answers, prior, growths, cpu⟩ <;> rfl

private theorem runExitRelease (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .release) (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, [], [], some [], cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .notify, [], [], some [], cpu⟩) := by
  have list : (finishExitStage k tid work .notify).tasks.toList =
      [(tid, { task with phase := .exiting { work with stage := .notify } })] :=
    singleton_modify k tid task _ found alone
  have released : (finishExitStage k tid work .notify).releaseDeparted [task] =
      .ok (finishExitStage k tid work .notify) :=
    releaseDeparted_terminal (by simp [list, Task.holdsResources, Task.exitWork])
  have outputs := setReleased_sameSockets ⟨k, [], [], some [], cpu⟩
    (finishExitStage k tid work .notify) rfl
  simp only [exit_release_run k tid task work none [] [] (some []) cpu current found stage,
    released, outputs, Except.map] <;> rfl


def retireExitTask (k : KernelData) (tid : Tid) (pid : ProcessId) : KernelData :=
  let retired := k.retireSignalTarget pid tid
  let retired := if tid == pid.leaderTid then retired.rememberLeader pid else retired
  { retired with
    current := none
    tasks := retired.tasks.erase tid
    time.observations := retired.time.observations.erase (.threadCpu tid) }

theorem retireExitTask_nested (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (retireExitTask k tid pid).hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace := by
  have signal : (k.retireSignalTarget pid tid).hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace := by
    unfold KernelData.retireSignalTarget; split <;> rfl
  have leader (state : KernelData) : (state.rememberLeader pid).hostFacts.nestedPidNamespace = state.hostFacts.nestedPidNamespace := by
    unfold KernelData.rememberLeader; split <;> rfl
  unfold retireExitTask
  split <;> simp only [leader, signal]

theorem requireNotGlobalInit_cases (pid : ProcessId) (nested : Recorded Bool) :
    pid.requireNotGlobalInit nested = .error .exitInitNamespace ∨
      pid.requireNotGlobalInit nested = .ok () := by
  cases nested
  rename_i value
  unfold ProcessId.requireNotGlobalInit
  split
  · cases value with
    | none => exact .inl rfl
    | some nested => cases nested
                     · exact .inl rfl
                     · exact .inr rfl
  · exact .inr rfl

theorem requireNotGlobalInit_known_true (pid : ProcessId) :
    pid.requireNotGlobalInit (.known true) = .ok () := by
  unfold ProcessId.requireNotGlobalInit
  split <;> rfl

def ExitNamespaceReady (k : KernelData) (pid : ProcessId) : Prop :=
  pid ≠ .namespaceInit ∨ k.hostFacts.nestedPidNamespace = .known true ∧
    ∀ q, q ≠ pid → k.process? q = none

theorem ExitNamespaceReady.notGlobal {k : KernelData} {pid : ProcessId}
    (h : ExitNamespaceReady k pid) : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok () := by
  rcases h with outside | ⟨nested, _⟩
  · simp [ProcessId.requireNotGlobalInit, outside]
  · rw [nested]
    exact requireNotGlobalInit_known_true pid

private theorem processId_compare_eq (a b : ProcessId) : compare a b = .eq ↔ a = b := by
  cases a; cases b
  simp only [compare, instOrdProcessId.ord, ProcessId.mk.injEq, Ordering.then_eq_eq, and_true]
  exact compareOfLessAndEq_eq_eq Nat.le_refl Nat.not_le

private instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) where
  eq_of_compare equal := (processId_compare_eq _ _).mp equal

private theorem onlyProcess_list {k : KernelData} {pid : ProcessId} {p : LinuxUser.Process}
    (found : k.process? pid = some p) (only : ∀ q, q ≠ pid → k.process? q = none) :
    k.processes.toList = [(pid, p)] := by
  have member : (pid, p) ∈ k.processes.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  have every {q r} (h : (q, r) ∈ k.processes.toList) : (q, r) = (pid, p) := by
    have get : k.process? q = some r := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h
    by_cases same : q = pid
    · subst q; rw [found] at get; cases get; rfl
    · rw [only q same] at get; cases get
  have distinct := k.processes.distinct_keys_toList
  cases list : k.processes.toList with
  | nil => simp [list] at member
  | cons pair rest =>
    have head := every (show pair ∈ k.processes.toList by simp [list])
    change pair = _ at head
    subst pair
    cases rest with
    | nil => rfl
    | cons pair rest =>
      have second := every (show pair ∈ k.processes.toList by simp [list])
      change pair = _ at second
      subst pair
      rw [list, List.pairwise_cons] at distinct
      exact absurd (show compare pid pid = .eq by simp) (distinct.1 _ (.head _))

local elab "exit_private% " id:ident : term => do
  let base := Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0
  let name := ["LinuxUser", "Syscalls", "Exit", id.getId.toString].foldl Lean.Name.str base
  Lean.Elab.Term.elabTerm (Lean.mkIdent name) none

theorem exit_notify_run (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (work : Task.ExitWork) (clear : Option Bool)
    (answers : List Answer) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .notify) (ready : ExitNamespaceReady (retireExitTask k tid task.process) task.process)
    (noChildren : (retireExitTask k tid task.process).childrenOf tid = [])
    (noTasks : (retireExitTask k tid task.process).tasks.toList = [])
    (group : (retireExitTask k tid task.process).process? task.process = some process)
    (next : KernelData) (events : List Event)
    (publish : (retireExitTask k tid task.process).finishProcess task.process
      (process.groupExit.getD work.status)
      (if tid == task.process.leaderTid then work.status else process.groupExit.getD work.status) =
      .ok (next, events)) (growths : Option (List (AddressSpaceId × Nat)) := some []) :
    (Exit.advance work clear).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨next, answers, events, growths, cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp only [Exit.advance, getCurrent, getCurrentTask, current, currentTask,
    stage, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, StateT.run, Except.bind, Except.pure]
  let retired := retireExitTask k tid task.process
  have noGlobal := ready.notGlobal
  have check (pid : ProcessId) (safe : pid.requireNotGlobalInit retired.hostFacts.nestedPidNamespace = .ok ()) :
      (exit_private% checkInitExit) retired pid ⟨k, answers, [], growths, cpu⟩ =
        .ok ((), ⟨k, answers, [], growths, cpu⟩) := by
    change (liftRequire (pid.requireNotGlobalInit retired.hostFacts.nestedPidNamespace) : SysM Unit) _ = _
    rw [safe]
    rfl
  have reparented : ((exit_private% reparent) retired tid task).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (retired, ⟨k, answers, [], growths, cpu⟩) := by
    change retired.childrenOf tid = [] at noChildren
    change retired.tasks.toList = [] at noTasks
    change retired.process? task.process = some process at group
    by_cases init : task.process = .namespaceInit
    · obtain ⟨nested, only⟩ := ready.resolve_left (by simp [init])
      have processes := onlyProcess_list group only
      have alive : retired.aliveThread? task.process = none := by
        simp [KernelData.aliveThread?, KernelData.threadsInOrder, noTasks]
      conv => lhs; unfold StateT.run; arg 0; whnf
      by_cases reaper : tid = retired.namespaceReaper
      · simp [init, reaper, init ▸ alive, init ▸ processes, bind, StateT.bind, pure, StateT.pure,
          Except.bind, Except.pure]
        rw [check _ (init ▸ noGlobal)]
      · simp [init, reaper, noChildren, pure, StateT.pure, Except.pure]
    · conv => lhs; unfold StateT.run; arg 0; whnf
      simp [init, noChildren, pure, StateT.pure, Except.pure]
  simp only [StateT.run] at reparented
  dsimp only [retired, retireExitTask] at reparented
  rw [reparented]
  change retired.tasks.toList = [] at noTasks
  change retired.process? task.process = _ at group
  have safeCheck := check task.process noGlobal
  dsimp only [retired, retireExitTask] at noTasks group publish safeCheck
  simp only [noTasks, List.any_nil, Bool.false_eq_true, ite_false, StateT.bind, safeCheck,
    bind, Except.bind, group, publish]
  rfl

theorem exitGroup_members (k : KernelData) (args : RawArguments) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (cpu : CpuInfo) (members : List (Tid × Task))
    (current : k.current = some tid) (found : k.task? tid = some task)
    (group : k.process? task.process = some process) (groupMembers : k.threadsInOrder task.process = members)
    (shares : members.any (fun (_, member) => member.space != task.space) = false)
    (init : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) :
    let status := ExitStatus.exited ((args.arg1.setWidth 32).setWidth 8).toNat
    execute k ExitGroup.number args [.yield] cpu =
      .ok ⟨.exits, startGroupExitMembers k task.process process status members, []⟩ :=
  runOutcome_of_run _ _ _ _ _
    (withDriverReleaseOnReturn_run_exits _ _ _
      (growingStacks_run_ok _ ⟨k, [.yield], [], none, cpu⟩ _ _
        (runGroupExitYieldMembers k tid task process _ cpu members current found group groupMembers shares
          init)))

theorem exitGroup_alone (k : KernelData) (args : RawArguments) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (cpu : CpuInfo)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (group : k.process? task.process = some process) (alone : k.tasks.toList = [(tid, task)])
    (init : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) :
    let status := ExitStatus.exited ((args.arg1.setWidth 32).setWidth 8).toNat
    execute k ExitGroup.number args [.yield] cpu =
      .ok ⟨.exits, startGroupExit k tid task process status, []⟩ := by
  have members : k.threadsInOrder task.process = [(tid, task)] := by simp [KernelData.threadsInOrder, alone]
  exact exitGroup_members k args tid task process cpu _ current found group members (by simp) init

private theorem runAdvance (k next : KernelData) (cpu : CpuInfo) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (events : List Event)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work)
    (ran : (Exit.advance work).run ⟨k, [], [], some [], cpu⟩ =
      .ok (.exits, ⟨next, [], events, some [], cpu⟩)) :
    runOutcome k [] (advanceExit work) cpu = .ok ⟨.exits, next, events⟩ := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  have grown : (advanceExit work).run ⟨k, [], [], none, cpu⟩ =
      .ok (.exits, ⟨next, [], events, none, cpu⟩) := by
    unfold advanceExit
    apply growingStacks_run_ok _ _ ⟨next, [], events, some [], cpu⟩
    exact ran
  simp only [runOutcome, grown]
  rfl

theorem exit_cleanup_alone (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entered : work.pfExiting = true) (robust : task.robustHead = 0)
    (alone : k.tasks.toList = [(tid, task)]) :
    runOutcome k [] (advanceExit work) cpu = .ok ⟨.exits, finishExitStage k tid work .release, []⟩ :=
  runAdvance _ _ _ _ _ _ _ current found phase
    (runExitCleanup k tid task work cpu current found phase stage child entered robust alone)

def enterExit (k : KernelData) (tid : Tid) (work : Task.ExitWork) : KernelData :=
  { k.modifyTask tid (fun t => { t with phase := .exiting { work with pfExiting := true } }) with
    current := none }

private theorem runExitEnterWith (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (clear : Option Bool) (answers : List Answer) (cpu : CpuInfo)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (child : work.childTidStore = none) (entering : work.pfExiting = false)
    (status : ((k.process? task.process).bind (·.groupExit)).getD work.status = work.status) :
    (Exit.advance work clear).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.exits, ⟨enterExit k tid work, answers, [], some [], cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, enterExit, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entering, status, modifyKernel, setKernel, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

theorem exit_enter_alone (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entering : work.pfExiting = false)
    (status : ((k.process? task.process).bind (·.groupExit)).getD work.status = work.status) :
    runOutcome k [] (advanceExit work) cpu = .ok ⟨.exits, enterExit k tid work, []⟩ :=
  runAdvance _ _ _ _ _ _ _ current found phase
    (runExitEnterWith k tid task work none [] cpu current found phase stage child entering status)

theorem exit_release_result (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .release) {next : KernelData} {events : List Event}
    (released : (finishExitStage k tid work .notify).releaseDeparted [task] = .ok next)
    (outputs : (setReleased next).run ⟨k, [], [], some [], cpu⟩ =
      .ok ((), ⟨next, [], events, some [], cpu⟩)) :
    runOutcome k [] (advanceExit work) cpu = .ok ⟨.exits, next, events⟩ := by
  apply runAdvance _ _ _ _ _ _ _ current found phase
  simp only [exit_release_run _ _ _ _ _ _ _ _ _ current found stage, released, outputs,
    Except.map] <;> rfl

theorem exit_release_alone (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .release) (alone : k.tasks.toList = [(tid, task)]) :
    runOutcome k [] (advanceExit work) cpu = .ok ⟨.exits, finishExitStage k tid work .notify, []⟩ :=
  runAdvance _ _ _ _ _ _ _ current found phase
    (runExitRelease k tid task work cpu current found phase stage alone)

theorem fatal_group_staged (k : KernelData) (pid : ProcessId) (process : LinuxUser.Process) (status : ExitStatus)
    (members : List (Tid × Task)) (group : k.process? pid = some process)
    (groupMembers : k.threadsInOrder pid = members)
    (thread : Tid × Task) (member : thread ∈ members) (nonzero : thread.2.clearChildTid ≠ 0)
    (init : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) :
    runOutcome k [] (Exit.fatal pid status) =
      .ok ⟨.exits, startGroupExitMembers k pid process status members, []⟩ := by
  apply runOutcome_of_run (growths := none) (cpu' := {})
  simp only [Exit.fatal, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.run, Except.bind, Except.pure]
  pass_init_check init
  conv =>
    lhs
    arg 2
    whnf
  simp only [group, groupMembers]
  simp only [modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  split
  · rename_i immediate
    have every := (Bool.and_eq_true_iff.mp immediate).2
    have zero := (List.all_eq_true.mp every) thread member
    simp only [Bool.and_eq_true, beq_iff_eq] at zero
    exact False.elim (nonzero zero.1.2)
  · rfl

theorem fatal_global_init (k : KernelData) (pid : ProcessId) (status : ExitStatus)
    (global : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .error .exitInitNamespace) :
    runOutcome k [] (Exit.fatal pid status) =
      .error (.gap "exiting PID 1 without a known nested PID namespace") := by
  have stopped : (Exit.fatal pid status).run ⟨k,[],[],none,{}⟩ =
      .error (.gap "exiting PID 1 without a known nested PID namespace") := by
    unfold Exit.fatal
    run_tac Lean.Elab.Tactic.withMainContext do
      let name := Lean.Name.str (Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0) "LinuxUser"
      let name := ["Syscalls","Exit","checkInitExit"].foldl Lean.Name.str name
      Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent name):ident))
    simp [global, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, Except.pure, Except.bind] <;> rfl
  simp only [runOutcome, stopped]
  rfl

theorem fatal_group_alone_stages (k : KernelData) (tid : Tid) (task : Task) (process : LinuxUser.Process)
    (status : ExitStatus) (trap : Trap) (group : k.process? task.process = some process)
    (members : k.threadsInOrder task.process = [(tid, task)]) (phase : task.phase = .trapped trap)
    (robust : task.robustHead = 0) (clear : task.clearChildTid = 0)
    (init : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (size : (startGroupExit k tid task process status).tasks.size = 1)
    :
    (Exit.fatal task.process status).run ⟨k,[],[],none,{}⟩ =
      ((Exit.runStages tid).run ⟨startGroupExit k tid task process status,[],[],none,{}⟩).map
        (fun out => (.exits,out.2)) := by
  simp only [Exit.fatal, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.run, Except.bind, Except.pure]
  pass_init_check init
  conv =>
    lhs
    arg 2
    whnf
  simp only [group, members]
  simp only [modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  split
  · simp only [List.forIn_cons, List.forIn_nil, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    cases ran : (Exit.runStages tid).run ⟨startGroupExit k tid task process status,[],[],none,{}⟩ with
    | error why => dsimp only [StateT.run] at ran; erw [ran]; rfl
    | ok result => obtain ⟨u,ctx⟩ := result; dsimp only [StateT.run] at ran; erw [ran]; rfl
  · rename_i hf
    apply False.elim
    apply hf
    change ([(tid, task)].length == (startGroupExit k tid task process status).tasks.size &&
      [(tid, task)].all (fun (_, t) => t.robustHead == 0 && t.clearChildTid == 0 &&
      !(t.phase matches .starting ..))) = true
    simp [size, phase, robust, clear]

theorem fatal_group_alone_runs (k : KernelData) (tid : Tid) (task : Task) (process : LinuxUser.Process)
    (status : ExitStatus) (trap : Trap) (group : k.process? task.process = some process)
    (members : k.threadsInOrder task.process = [(tid, task)]) (phase : task.phase = .trapped trap)
    (robust : task.robustHead = 0) (clear : task.clearChildTid = 0)
    (init : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (size : (startGroupExit k tid task process status).tasks.size = 1)
    (next : KernelData) (events : List Event)
    (stages : (Exit.runStages tid).run ⟨startGroupExit k tid task process status, [], [], none, {}⟩ =
      .ok ((), ⟨next, [], events, none, {}⟩)) :
    runOutcome k [] (Exit.fatal task.process status) = .ok ⟨.exits, next, events⟩ := by
  have ran := fatal_group_alone_stages k tid task process status trap group members phase robust clear init size
  rw [stages] at ran
  simp only [runOutcome,ran]
  rfl

theorem runStages_notify (t : Tid) (queued k₁ k₂ k₃ : KernelData) (w₀ w₁ w₂ w₃ : Task.ExitWork)
    (clear : Option Bool) (answers : List Answer) (growths : Option (List (AddressSpaceId × Nat)))
    (cpu : CpuInfo)
    (e₀ : (queued.task? t).bind Task.exitWork = some w₀) (e₁ : (k₁.task? t).bind Task.exitWork = some w₁)
    (e₂ : (k₂.task? t).bind Task.exitWork = some w₂) (e₃ : (k₃.task? t).bind Task.exitWork = some w₃)
    (enter : (w₀.childTidStore.isSome || !w₀.pfExiting) = true)
    (entered : (w₁.childTidStore.isSome || !w₁.pfExiting) = false)
    (s₁ : (w₁.stage == .cleanup) = true) (s₂ : (w₂.stage == .release) = true)
    (s₃ : (w₃.stage == .notify) = true)
    (a₀ : (Exit.advance w₀ clear).run ⟨{queued with current := some t}, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨k₁, answers, [], growths, cpu⟩))
    (a₁ : (Exit.advance w₁ clear).run ⟨{k₁ with current := some t}, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨k₂, answers, [], growths, cpu⟩))
    (a₂ : (Exit.advance w₂ clear).run ⟨{k₂ with current := some t}, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨k₃, answers, [], growths, cpu⟩))
    :
    (Exit.runStages t [.cleanup, .release, .notify] clear).run ⟨queued, answers, [], growths, cpu⟩ =
      ((Exit.advance w₃ clear).run ⟨{k₃ with current := some t}, answers, [], growths, cpu⟩).map
        (fun result => ((),result.2)) := by
  dsimp only [StateT.run] at a₀ a₁ a₂
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq]
    at enter entered s₁ s₂ s₃
  cases last : (Exit.advance w₃ clear).run ⟨{k₃ with current := some t}, answers, [], growths, cpu⟩
  all_goals dsimp only [StateT.run] at last
  all_goals simp [Exit.runStages, e₀, e₁, e₂, e₃, enter, entered, s₁, s₂, s₃, setKernel, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, Except.bind, Except.pure, a₀, a₁, a₂, last, Except.map]

theorem runStages_four (t : Tid) (queued k₁ k₂ k₃ final : KernelData) (w₀ w₁ w₂ w₃ : Task.ExitWork)
    (events : List Event)
    (clear : Option Bool) (answers : List Answer) (growths : Option (List (AddressSpaceId × Nat)))
    (cpu : CpuInfo)
    (e₀ : (queued.task? t).bind Task.exitWork = some w₀) (e₁ : (k₁.task? t).bind Task.exitWork = some w₁)
    (e₂ : (k₂.task? t).bind Task.exitWork = some w₂) (e₃ : (k₃.task? t).bind Task.exitWork = some w₃)
    (enter : (w₀.childTidStore.isSome || !w₀.pfExiting) = true)
    (entered : (w₁.childTidStore.isSome || !w₁.pfExiting) = false)
    (s₁ : (w₁.stage == .cleanup) = true) (s₂ : (w₂.stage == .release) = true)
    (s₃ : (w₃.stage == .notify) = true)
    (a₀ : (Exit.advance w₀ clear).run ⟨{queued with current := some t}, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨k₁, answers, [], growths, cpu⟩))
    (a₁ : (Exit.advance w₁ clear).run ⟨{k₁ with current := some t}, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨k₂, answers, [], growths, cpu⟩))
    (a₂ : (Exit.advance w₂ clear).run ⟨{k₂ with current := some t}, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨k₃, answers, [], growths, cpu⟩))
    (a₃ : (Exit.advance w₃ clear).run ⟨{k₃ with current := some t}, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨final, answers, events, growths, cpu⟩)) :
    (Exit.runStages t [.cleanup, .release, .notify] clear).run ⟨queued, answers, [], growths, cpu⟩ =
      .ok ((), ⟨final, answers, events, growths, cpu⟩) := by
  rw [runStages_notify t queued k₁ k₂ k₃ w₀ w₁ w₂ w₃ clear answers growths cpu e₀ e₁ e₂ e₃ enter entered
    s₁ s₂ s₃ a₀ a₁ a₂, a₃]
  rfl

theorem engine_reply_exitGroup_yield (s : KernelState) (tid : Tid)
    (task : Task) (process : LinuxUser.Process) (entry : SyscallEntry)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (filters : task.seccompFilters = []) (group : s.external.process? task.process = some process)
    (alone : s.external.tasks.toList = [(tid, task)])
    (number : Engine.syscallNumber entry.context = ExitGroup.number)
    (init : task.process.requireNotGlobalInit s.external.hostFacts.nestedPidNamespace = .ok ()) :
    let status := ExitStatus.exited (((Engine.syscallArguments entry.context).arg1.setWidth 32).setWidth 8).toNat
    let next := startGroupExit s.external tid task process status
    Engine.step Machine.Profile.platform s (.reply [.yield]) = .next { s with external := next } [] := by
  intro status next
  obtain ⟨call, hpendingCall, caller, saved⟩ := pendingSyscall?_of current found phase
  have ran := exitGroup_alone s.external (Engine.syscallArguments entry.context)
    tid task process (Engine.cpuInfo Machine.Profile.platform) current found group alone init
  have selectedExit : (next.task? tid).any (·.exitWork.isNone) = false := by
    dsimp only [next]
    rw [startGroupExit_task _ _ _ _ _ entry found phase quiet]
    simp [Task.exitWork]
  have kept : Rseq.areasKept s.external next = true := by
    refine NoRseq.areasKept fun other found' present => ?_
    dsimp only [next] at present
    rw [startGroupExit_task _ _ _ _ _ entry found phase quiet] at present
    split at present
    · cases present; rfl
    · rename_i different
      exact absurd (eq_of_task?_alone alone present) (Ne.symm different)
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, hpendingCall]
  unfold Engine.replySyscall Engine.seccompVerdict
  simp only [caller, saved, filters, number, ran]
  simp only [Engine.completeSyscall, Rseq.guardTransition]
  rw [ite_eq_left kept]
  change (if (next.task? tid).any (·.exitWork.isNone) || next.current.isSome then _ else _) = _
  rw [selectedExit]
  rfl

theorem engine_schedule_exiting (s : KernelState) (tid : Tid) (task : Task) (work : Task.ExitWork)
    (idle : s.external.current = none) (notify : s.external.notifyingChild = none)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work) :
    Engine.step Machine.Profile.platform s (.schedule tid) =
      .next { s with external.current := some tid } [] := by
  obtain ⟨ref, htaskRef, saved⟩ := taskAt?_of_task? found
  simp [Engine.step, Engine.schedule, idle, notify, htaskRef, saved, phase, Task.exitWork]

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}

theorem engine_exit_release (s : KernelState) {tid : Tid} {task : Task} {work : Task.ExitWork}
    {next : KernelData} {events : List Event} (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .release)
    (released : (finishExitStage s.external tid work .notify).releaseDeparted [task] = .ok next)
    (outputs : (setReleased next).run ⟨s.external, [], [], some [], profileCpu⟩ =
      .ok ((), ⟨next, [], events, some [], profileCpu⟩))
    (idle : next.current = none) (exiting : (next.task? tid).any (·.exitWork.isNone) = false)
    (areas : Rseq.areasKept s.external next) :
    Engine.step Machine.Profile.platform s (.reply []) = .next {s with external := next} events :=
  engine_exit_stage s tid task work ⟨.exits, next, events⟩ [] current found phase
    (exit_release_result _ _ _ _ _ current found phase stage released outputs) rfl idle exiting areas

theorem Agrees.reply_exitGroup {x : State img} (agreement : Agrees L x) (tid : Tid)
    (task : Task) (process : LinuxUser.Process) (entry : SyscallEntry) (resume : Resume KernelData)
    (current : x.machine.external.current = some tid) (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (filters : task.seccompFilters = []) (group : x.machine.external.process? task.process = some process)
    (alone : x.machine.external.tasks.toList = [(tid, task)])
    (number : Engine.syscallNumber entry.context = ExitGroup.number)
    (position : x.positions tid = some (.kernel resume))
    (init : task.process.requireNotGlobalInit x.machine.external.hostFacts.nestedPidNamespace = .ok ()) :
    let status := ExitStatus.exited (((Engine.syscallArguments entry.context).arg1.setWidth 32).setWidth 8).toNat
    let next := startGroupExit x.machine.external tid task process status
    let y : State img := ⟨{ x.machine with external := next }, x.positions⟩
    step img K x (.reply [.yield]) = .next y [] ∧ Agrees L y := by
  intro status next y
  have engine := engine_reply_exitGroup_yield x.machine tid task process entry current found phase quiet
    filters group alone number init
  have fields := startGroupExit_fields x.machine.external tid task process status entry phase quiet
  let work : Task.ExitWork := ⟨process.groupExit.getD status, .cleanup, none, none, false⟩
  let exiting := { task with phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false }
  have lookup (other : Tid) : next.task? other = if tid = other then some exiting
      else x.machine.external.task? other :=
    startGroupExit_task x.machine.external tid task process status entry found phase quiet other
  have found' : next.task? tid = some exiting := by rw [lookup, ite_eq_left rfl]
  have lifted (other : Tid) (pos : Position img) (present : x.positions other = some pos) : other = tid := by
    have agrees := agreement.tasks other pos present
    cases pos with
    | user thread =>
      obtain ⟨task', _, found', _⟩ := agrees
      exact eq_of_task?_alone alone found'
    | kernel resume =>
      obtain ⟨task', found', _⟩ := agrees
      exact eq_of_task?_alone alone found'
  have beforeSettle : born x y.machine = x.positions := by
    funext other
    unfold born
    cases present : x.positions other with
    | some pos => rfl
    | none =>
      have different : tid ≠ other := fun same => by rw [← same, position] at present; cases present
      change (if (x.machine.external.task? other).isNone && (next.task? other).isSome then _ else _) = _
      rw [lookup, ite_eq_right different]
      cases x.machine.external.task? other <;> rfl
  have settles (other : Tid) :
      settleTask img K x.machine.external y.machine other (x.positions other) = some (x.positions other) := by
    cases present : x.positions other with
    | none => rfl
    | some pos =>
      have same := lifted other pos present
      subst other
      rw [position] at present
      cases present
      simp only [settleTask, show y.machine.external.task? tid = some exiting from found', userContext?, exiting]
  have machine : MachineOk img y.machine x.positions := by
    intro any
    obtain ⟨⟨sid, ⟨space, mapped, code⟩, shared⟩, cpu, configured⟩ := agreement.machine any
    refine ⟨⟨sid, ⟨space, ?_, ?_⟩, ?_⟩, cpu.external next, configured.external next⟩
    · change next.spaces.get? sid = some space
      rw [fields.2.1]
      exact mapped
    · rw [show y.machine.external.backing = x.machine.external.backing from fields.2.2]
      exact code
    · intro other pos present
      have same := lifted other pos present
      subst other
      obtain ⟨original, saved, same⟩ := shared tid pos present
      rw [found] at saved
      cases saved
      exact ⟨exiting, found', same⟩
  have vm : step img K x (.reply [.yield]) = .next y [] := by
    have engine' : Engine.step Machine.Profile.platform x.machine (.reply [.yield]) = .next y.machine [] := engine
    simp only [step, engine', nextPositions, ownPositions, beforeSettle, Option.bind_some, settle_eq settles machine]
    rfl
  exact ⟨vm, agreement.reply vm⟩

private theorem retireExitTask_empty (k : KernelData) (tid : Tid) (task : Task)
    (found : k.task? tid = some task) (alone : k.tasks.toList = [(tid, task)]) :
    (retireExitTask k tid task.process).tasks.toList = [] := by
  have signalTasks : (k.retireSignalTarget task.process tid).tasks = k.tasks := by
    unfold KernelData.retireSignalTarget
    split <;> rfl
  have leaderTasks (state : KernelData) : (state.rememberLeader task.process).tasks = state.tasks := by
    unfold KernelData.rememberLeader
    split <;> rfl
  have erased : (retireExitTask k tid task.process).tasks = k.tasks.erase tid := by
    unfold retireExitTask
    split <;> simp only [leaderTasks, signalTasks]
  have size : k.tasks.size = 1 := by
    rw [← Std.TreeMap.length_toList, alone]
    rfl
  have present : k.tasks.contains tid = true := by
    apply Std.TreeMap.contains_iff_mem.mpr
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  apply List.isEmpty_iff.mp
  rw [Std.TreeMap.isEmpty_toList, erased]
  simp [size, present]

def publishExitStatus (k : KernelData) (pid : ProcessId) (status reported : ExitStatus) : KernelData :=
  k.modifyProcess pid fun p => { p with groupExit := some status, leaderExitStatus := some reported }

private theorem publishedProcess (k : KernelData) (pid : ProcessId) (process : LinuxUser.Process)
    (status reported : ExitStatus) (group : k.process? pid = some process) :
    (publishExitStatus k pid status reported).process? pid =
      some { process with groupExit := some status, leaderExitStatus := some reported } := by
  change (k.processes.modify pid _).get? pid = _
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self]
  change (k.process? pid).map _ = _
  rw [group]
  rfl

def finishLoneExit (k : KernelData) (pid : ProcessId) (status reported : ExitStatus) : KernelData :=
  let published := publishExitStatus k pid status reported
  { published with processes := if ((k.process? pid).bind (·.externalParent)).isNone then
      published.processes.erase pid else published.processes }

theorem finishLoneExit_process (k : KernelData) (pid : ProcessId) (process : LinuxUser.Process)
    (status reported : ExitStatus) (found : k.process? pid = some process) :
    (finishLoneExit k pid status reported).process? pid =
      process.externalParent.map fun _ =>
        { process with groupExit := some status, leaderExitStatus := some reported } := by
  have kept := publishedProcess k pid process status reported found
  unfold finishLoneExit KernelData.process?
  rw [show k.processes.get? pid = some process from found]
  cases parent : process.externalParent <;> simp [parent, KernelData.process?] at *
  exact kept

theorem finishProcess_lone (k : KernelData) (pid : ProcessId) (process : LinuxUser.Process)
    (status reported : ExitStatus) (group : k.process? pid = some process)
    (modeledParent : process.parentThread = none) (empty : k.tasks.toList = []) :
    k.finishProcess pid status reported = .ok (finishLoneExit k pid status reported, [.exit pid status]) := by
  have published := publishedProcess k pid process status reported group
  have idle : (publishExitStatus k pid status reported).tasks.isEmpty = true := by
    change k.tasks.isEmpty = true
    rw [← Std.TreeMap.isEmpty_toList, empty]; rfl
  unfold KernelData.finishProcess
  change (do
    let (next, queue) ← (publishExitStatus k pid status reported).prepareParentNotification pid
    if queue then pure ({ next with notifyingChild := some pid }, [])
    else pure (next, [Event.exit pid status]) : Except String (KernelData × List Event)) = _
  cases parent : process.externalParent <;>
    simp [KernelData.prepareParentNotification, published, modeledParent, parent, idle,
      finishLoneExit, group, bind, Except.bind, pure, Except.pure]

theorem finishProcess_last (k : KernelData) (pid : ProcessId) (proc : LinuxUser.Process)
    (status reported : ExitStatus) (group : k.process? pid = some proc) (empty : k.tasks.isEmpty = true) :
    let next := publishExitStatus k pid status reported
    k.finishProcess pid status reported =
      if proc.parentThread.isSome then .error "missing parent thread of an exiting process"
      else .ok (if proc.externalParent.isNone then {next with processes := next.processes.erase pid} else next,
        [.exit pid status]) := by
  have published := publishedProcess k pid proc status reported group
  have absent (t : Tid) : k.task? t = none := by
    change k.tasks.get? t = none
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_of_isEmpty empty]
  unfold KernelData.finishProcess
  change (do
    let (next, queue) ← (publishExitStatus k pid status reported).prepareParentNotification pid
    if queue then pure ({next with notifyingChild := some pid}, [])
    else pure (next, [Event.exit pid status]) : Except String (KernelData × List Event)) = _
  cases hp : proc.parentThread with
  | none =>
    cases he : proc.externalParent <;>
      simp [KernelData.prepareParentNotification, published, hp, he,
        show (publishExitStatus k pid status reported).tasks.isEmpty = true from empty,
        bind, Except.bind, pure, Except.pure]
  | some owner =>
    simp [KernelData.prepareParentNotification, published, hp,
      show (publishExitStatus k pid status reported).task? owner = none from absent owner,
      bind, Except.bind, pure, Except.pure]
    rfl

theorem exit_notify_alone (k : KernelData) (tid : Tid) (task : Task) (process : LinuxUser.Process)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .notify) (alone : k.tasks.toList = [(tid, task)])
    (namespaceReady : ExitNamespaceReady (retireExitTask k tid task.process) task.process)
    (noChildren : (retireExitTask k tid task.process).childrenOf tid = [])
    (group : (retireExitTask k tid task.process).process? task.process = some process)
    (modeledParent : process.parentThread = none) :
    let status := process.groupExit.getD work.status
    let reported := if tid == task.process.leaderTid then work.status else status
    let next := finishLoneExit (retireExitTask k tid task.process) task.process status reported
    runOutcome k [] (advanceExit work) cpu = .ok ⟨.exits, next, [.exit task.process status]⟩ ∧
      next.current = none ∧ (∀ other, next.task? other = none) ∧
      next.process? task.process = process.externalParent.map fun _ =>
        { process with groupExit := some status, leaderExitStatus := some reported } := by
  intro status reported next
  have noTasks := retireExitTask_empty k tid task found alone
  have published := finishProcess_lone _ _ process status reported group modeledParent noTasks
  have ran := exit_notify_run k tid task process work none [] cpu current found phase stage namespaceReady noChildren
    noTasks group next [.exit task.process status] published
  refine ⟨runAdvance k next cpu tid task work _ current found phase ran, rfl, ?_, ?_⟩
  · intro other
    cases located : next.task? other with
    | none => rfl
    | some selected =>
      have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr located
      change (other, selected) ∈ (retireExitTask k tid task.process).tasks.toList at member
      simp [noTasks] at member
  · exact finishLoneExit_process _ _ _ _ _ group

theorem Agrees.reply_exitGroup_notify {x : State img} (tid : Tid)
    (task : Task) (process : LinuxUser.Process) (work : Task.ExitWork)
    (current : x.machine.external.current = some tid) (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .notify)
    (alone : x.machine.external.tasks.toList = [(tid, task)])
    (namespaceReady : ExitNamespaceReady (retireExitTask x.machine.external tid task.process) task.process)
    (noChildren : (retireExitTask x.machine.external tid task.process).childrenOf tid = [])
    (group : (retireExitTask x.machine.external tid task.process).process? task.process = some process)
    (modeledParent : process.parentThread = none) :
    let status := process.groupExit.getD work.status
    let reported := if tid == task.process.leaderTid then work.status else status
    let next := finishLoneExit (retireExitTask x.machine.external tid task.process) task.process status reported
    let y : State img := ⟨{ x.machine with external := next }, fun _ => none⟩
    step img K x (.reply []) = .next y [.exit task.process status] ∧ Agrees L y := by
  intro status reported next y
  obtain ⟨ran, idle, empty, _⟩ := exit_notify_alone x.machine.external tid task process work
    (Engine.cpuInfo Machine.Profile.platform) current found phase stage alone namespaceReady
    noChildren group modeledParent
  have engine := engine_exit_stage x.machine tid task work
    ⟨.exits, next, [.exit task.process status]⟩ [] current found phase ran rfl idle (by rw [empty tid]; rfl)
    (NoRseq.areasKept fun t _ present => by rw [empty t] at present; cases present)
  exact Agrees.reply_gone engine (fun t _ _ => empty t) (fun t _ => empty t)

private theorem runExitCleanupWith (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (clear : Option Bool) (answers : List Answer) (cpu : CpuInfo)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (child : work.childTidStore = none) (entered : work.pfExiting = true)
    (robust : task.robustHead = 0) (shared : clear.getD (Exit.mmShared k tid task) = false) :
    (Exit.advance work clear).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .release, answers, [], some [], cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, finishExitStage, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entered, Exit.cleanup, Exit.robustCleanup, robust, shared,
    modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.run, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]

private theorem runExitReleaseWith (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (clear : Option Bool) (answers : List Answer) (cpu : CpuInfo)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work) (stage : work.stage = .release)
    (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work clear).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .notify, answers, [], some [], cpu⟩) := by
  have list : (finishExitStage k tid work .notify).tasks.toList =
      [(tid, { task with phase := .exiting { work with stage := .notify } })] :=
    singleton_modify k tid task _ found alone
  have released : (finishExitStage k tid work .notify).releaseDeparted [task] =
      .ok (finishExitStage k tid work .notify) :=
    releaseDeparted_terminal (by simp [list, Task.holdsResources, Task.exitWork])
  have outputs := setReleased_sameSockets ⟨k, answers, [], some [], cpu⟩
    (finishExitStage k tid work .notify) rfl
  simp only [exit_release_run k tid task work clear answers [] (some []) cpu current found stage,
    released, outputs, Except.map] <;> rfl

theorem process_mem_toList {k : KernelData} {pid : ProcessId} {proc : LinuxUser.Process}
    (found : k.process? pid = some proc) : (pid, proc) ∈ k.processes.toList :=
  Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found

private theorem process?_modifyProcess (k : KernelData) (pid q : ProcessId)
    (f : LinuxUser.Process → LinuxUser.Process) :
    (k.modifyProcess pid f).process? q = if pid = q then (k.process? pid).map f else k.process? q := by
  simp only [KernelData.modifyProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify, processId_compare_eq]

local macro "exitReparent" : term => do
  let rootName := Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0
  return Lean.mkIdent (["LinuxUser","Syscalls","Exit","reparent"].foldl Lean.Name.str rootName)

theorem reparent_last (k : KernelData) (t : Tid) (task : Task) (ctx : Context)
    (empty : k.tasks.toList = [])
    (other : (task.process == .namespaceInit && t == k.namespaceReaper) = false) :
    (exitReparent k t task).run ctx =
      .ok (k.reparentChildren (k.childrenOf t) none, ctx) := by
  have absent (id : Tid) : k.task? id = none := by
    cases h : k.task? id with
    | none => rfl
    | some u =>
      have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
        (show k.tasks[id]? = some u from h)
      rw [empty] at mem
      contradiction
  have sibling : k.aliveThread? task.process = none := by
    simp [KernelData.aliveThread?,KernelData.threadsInOrder,empty]
  run_tac Lean.Elab.Tactic.withMainContext do
    let rootName := Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0
    let name := ["LinuxUser","Syscalls","Exit","reparent"].foldl Lean.Name.str rootName
    Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent name):ident))
  simp only [other,Bool.false_eq_true,↓reduceIte,sibling,absent,Option.any_none,
    Bool.false_and,empty,List.any_nil,Bool.not_false]
  cases children : k.childrenOf t with
  | nil => rfl
  | cons a rest => rfl

private theorem reparentChildren_entry (k : KernelData) (pid : ProcessId) (proc : LinuxUser.Process)
    (found : k.process? pid = some proc) (children : List ProcessId) :
    (k.reparentChildren children none).process? pid =
      some (if pid ∈ children then {proc with parentThread := none, externalParent := some .unknown} else proc) := by
  induction children generalizing k proc with
  | nil => simpa [KernelData.reparentChildren] using found
  | cons q rest ih =>
    let update := fun (p : LinuxUser.Process) => {p with parentThread := none, externalParent := some .unknown}
    change ((k.modifyProcess q update).reparentChildren rest none).process? pid = _
    by_cases eq : q = pid
    · subst q
      have entry : (k.modifyProcess pid update).process? pid = some (update proc) := by
        rw [process?_modifyProcess,ite_eq_left rfl,found]; rfl
      rw [ih _ _ entry]
      simp [update]
    · have entry : (k.modifyProcess q update).process? pid = some proc := by
        rw [process?_modifyProcess,ite_eq_right eq]; exact found
      rw [ih _ _ entry]
      simp [Ne.symm eq]

def lastExitParent (pid : ProcessId) (tid reaper : Tid) (parent : Option Tid) : Option Tid :=
  if (pid == .namespaceInit && tid == reaper) || parent != some tid then parent else none

private theorem mem_childrenOf_self {k : KernelData} {t : Tid} {pid : ProcessId}
    {p : LinuxUser.Process} (found : k.process? pid = some p) :
    pid ∈ k.childrenOf t ↔ p.parentThread = some t := by
  constructor
  · intro member
    obtain ⟨⟨id,child⟩,hm,changed⟩ := List.mem_filterMap.mp member
    dsimp only at changed
    split at changed
    · rename_i owner
      cases changed
      have childAt : k.process? pid = some child := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
      rw [found] at childAt
      cases childAt
      exact beq_iff_eq.mp owner
    · contradiction
  · intro parent
    exact List.mem_filterMap.mpr ⟨(pid,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,by simp [parent]⟩

private def mayReapChild (t : Tid) (entry : ProcessId × LinuxUser.Process) : Bool :=
  entry.1 == .namespaceInit || (entry.2.exitStatus.isSome && entry.2.parentThread == some t)

private def reapOtherProcess (k : KernelData) (entry : ProcessId × LinuxUser.Process) : KernelData :=
  if entry.1 != .namespaceInit then k.reapProcess entry.1 else k

private def reapChildStep (t : Tid) (entry : ProcessId × LinuxUser.Process) (k : KernelData) :
    SysM (ForInStep KernelData) := do
  let (pid,child) := entry
  if pid != .namespaceInit then
    let owned := child.parentThread == some t || k.parentProcess? child == some .namespaceInit
    unless child.exitStatus.isSome && owned do
      throw (.gap "PID namespace shutdown with remaining processes")
    return .yield (k.reapProcess pid)
  return .yield k

private theorem reapChildren_empty (k : KernelData) (t : Tid) (children : List (ProcessId × LinuxUser.Process))
    (ctx : Context) (empty : k.tasks.isEmpty = true) :
    (forIn children k (reapChildStep t)).run ctx =
      if children.all (mayReapChild t) then .ok (children.foldl reapOtherProcess k,ctx)
      else .error (.gap "PID namespace shutdown with remaining processes") := by
  induction children generalizing k with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨pid,child⟩ := entry
    have parent : k.parentProcess? child = none := by
      unfold KernelData.parentProcess?
      cases h : child.parentThread with
      | none => rfl
      | some owner =>
        have no : k.task? owner = none := Std.TreeMap.getElem?_of_isEmpty empty
        simp only [Option.bind_some,no,Option.map_none]
    have still : (k.reapProcess pid).tasks.isEmpty = true := by
      change (k.tasks.map _).isEmpty = true
      simpa only [Std.TreeMap.isEmpty_map] using empty
    rw [List.forIn_cons]
    by_cases own : pid = .namespaceInit
    · subst pid
      simpa only [reapChildStep,mayReapChild,reapOtherProcess,beq_self_eq_true,bne_self_eq_false,
        Bool.false_eq_true,↓reduceIte,List.all_cons,Bool.true_or,Bool.true_and,
        List.foldl_cons,StateT.run_bind,pure_bind] using ih k empty
    · have neq : (pid != .namespaceInit) = true := bne_iff_ne.mpr own
      have no : (pid == .namespaceInit) = false := beq_eq_false_iff_ne.mpr own
      cases ok : child.exitStatus.isSome && child.parentThread == some t <;>
        simp only [reapChildStep,reapOtherProcess,mayReapChild,neq,no,parent,Option.none_beq_some,
          Bool.or_false,ok,Bool.false_eq_true,↓reduceIte,List.all_cons,Bool.true_and,Bool.false_and,
          Bool.false_or,List.foldl_cons,StateT.run_bind,pure_bind,ih _ still] <;> rfl

local macro "exitCheckInit" : term => do
  let rootName := Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0
  return Lean.mkIdent (["LinuxUser","Syscalls","Exit","checkInitExit"].foldl Lean.Name.str rootName)

theorem reparent_last_namespace (k : KernelData) (t : Tid) (task : Task) (ctx : Context)
    (empty : k.tasks.toList = []) (pid : task.process = .namespaceInit) (reaper : t = k.namespaceReaper)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) :
    (exitReparent k t task).run ctx =
      if k.processes.toList.all (mayReapChild t) then
        .ok (k.processes.toList.foldl reapOtherProcess k,ctx)
      else .error (.gap "PID namespace shutdown with remaining processes") := by
  have sibling : k.aliveThread? task.process = none := by
    simp [KernelData.aliveThread?,KernelData.threadsInOrder,empty]
  have yes : (task.process == .namespaceInit && t == k.namespaceReaper) = true := by simp [pid,reaper]
  have check : (exitCheckInit k task.process).run ctx = .ok ((),ctx) := by
    run_tac Lean.Elab.Tactic.withMainContext do
      let rootName := Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0
      let name := ["LinuxUser","Syscalls","Exit","checkInitExit"].foldl Lean.Name.str rootName
      Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent name):ident))
    simp [ordinary]; rfl
  run_tac Lean.Elab.Tactic.withMainContext do
    let rootName := Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0
    let name := ["LinuxUser","Syscalls","Exit","reparent"].foldl Lean.Name.str rootName
    Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent name):ident))
  simp only [yes,ite_true,sibling,StateT.run_bind,check]
  change (((forIn k.processes.toList k (reapChildStep t)) >>= fun out => pure out).run ctx) = _
  rw [bind_pure_comp]
  simpa using reapChildren_empty k t k.processes.toList ctx (by
    simpa only [←Std.TreeMap.isEmpty_toList,empty] using (show ([] : List (Tid × Task)).isEmpty = true from rfl))

private theorem reparentChildren_tables (k : KernelData) (children : List ProcessId) :
    let dst := k.reparentChildren children none
    dst.tasks = k.tasks ∧ dst.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace := by
  unfold KernelData.reparentChildren
  induction children generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons next rest ih => exact ih _

private theorem reapChildren_tables (k : KernelData) (children : List (ProcessId × LinuxUser.Process))
    (empty : k.tasks.isEmpty = true) :
    let dst := children.foldl reapOtherProcess k
    dst.tasks.isEmpty = true ∧ dst.process? .namespaceInit = k.process? .namespaceInit ∧
      dst.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace := by
  induction children generalizing k with
  | nil => exact ⟨empty,rfl,rfl⟩
  | cons entry rest ih =>
    obtain ⟨pid,child⟩ := entry
    dsimp only [List.foldl_cons,reapOtherProcess]
    split
    · rename_i different
      have ne : pid ≠ .namespaceInit := of_decide_eq_true (by simpa using different)
      have stepEmpty : (k.reapProcess pid).tasks.isEmpty = true := by
        change (k.tasks.map _).isEmpty = true
        simpa only [Std.TreeMap.isEmpty_map] using empty
      have atInit : (k.reapProcess pid).process? .namespaceInit = k.process? .namespaceInit := by
        change (k.processes.erase pid).get? _ = _
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
        simp only [processId_compare_eq,ne,↓reduceIte]
        rfl
      obtain ⟨done,group,ns⟩ := ih _ stepEmpty
      exact ⟨done,group.trans atInit,ns⟩
    · exact ih _ empty

theorem reparent_last_ordinary (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (ctx : Context) (empty : k.tasks.toList = []) (found : k.process? task.process = some proc)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = k.namespaceReaper →
      ∀ pid child, k.process? pid = some child → pid ≠ task.process →
        child.exitStatus.isSome = true ∧ child.parentThread = some t) :
    ∃ dst q, (exitReparent k t task).run ctx = .ok (dst,ctx) ∧ dst.tasks.isEmpty = true ∧
      dst.process? task.process = some q ∧ dst.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace ∧
      q.groupExit = proc.groupExit ∧ q.parentThread = lastExitParent task.process t k.namespaceReaper proc.parentThread := by
  have noTasks : k.tasks.isEmpty = true := by rw [←Std.TreeMap.isEmpty_toList,empty]; rfl
  cases special : task.process == .namespaceInit && t == k.namespaceReaper with
  | false =>
    have frame := reparentChildren_tables k (k.childrenOf t)
    have entry := reparentChildren_entry k task.process proc found (k.childrenOf t)
    refine ⟨_,_,reparent_last k t task ctx empty special,frame.1 ▸ noTasks,entry,frame.2,?_⟩
    by_cases parent : proc.parentThread = some t
    · simp [lastExitParent,special,parent,(mem_childrenOf_self found).mpr parent]
    · simp [lastExitParent,special,parent,mt (mem_childrenOf_self found).mp parent]
  | true =>
    obtain ⟨pid,owner⟩ := Bool.and_eq_true_iff.mp special
    have eq := beq_iff_eq.mp pid
    have reaps : k.processes.toList.all (mayReapChild t) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨id,p⟩ member
      by_cases same : id = .namespaceInit
      · simp [mayReapChild,same]
      · obtain ⟨status,owns⟩ := children eq (beq_iff_eq.mp owner) id p
          (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member) (by simpa [eq] using same)
        simp [mayReapChild,status,owns]
    have ran := reparent_last_namespace k t task ctx empty eq (beq_iff_eq.mp owner) ordinary
    simp only [reaps,↓reduceIte] at ran
    obtain ⟨gone,group,ns⟩ := reapChildren_tables k k.processes.toList noTasks
    exact ⟨_,_,ran,gone,(eq ▸ group).trans found,ns,rfl,by simp [lastExitParent,special]⟩

theorem runExitNotify_namespace_gap (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work) (stage : work.stage = .notify)
    (pid : task.process = .namespaceInit)
    (empty : (retireExitTask k tid task.process).tasks.toList = [])
    (owner : tid = (retireExitTask k tid task.process).namespaceReaper)
    (nested : task.process.requireNotGlobalInit (retireExitTask k tid task.process).hostFacts.nestedPidNamespace = .ok ())
    (other : ProcessId) (child : LinuxUser.Process) (different : other ≠ task.process)
    (entry : (retireExitTask k tid task.process).process? other = some child)
    (remains : ¬(child.exitStatus.isSome = true ∧ child.parentThread = some tid)) :
    (Exit.advance work).run ⟨k,[],[],none,{}⟩ = .error (.gap "PID namespace shutdown with remaining processes") := by
  let retired := retireExitTask k tid task.process
  let ctx : Context := ⟨k,[],[],none,{}⟩
  have bad : retired.processes.toList.all (mayReapChild tid) = false := by
    cases all : retired.processes.toList.all (mayReapChild tid) with
    | false => rfl
    | true =>
      have h := List.all_eq_true.mp all (other,child) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr entry)
      have ne : other ≠ .namespaceInit := fun same => different (same.trans pid.symm)
      simp [mayReapChild, ne] at h
      exact (remains h).elim
  have failure := reparent_last_namespace retired tid task ctx empty pid owner nested
  simp only [bad,Bool.false_eq_true,↓reduceIte] at failure
  have currentTask : k.currentTask? = some task := by simp [KernelData.currentTask?,current,found]
  simp only [Exit.advance,getCurrent,getCurrentTask,current,currentTask,stage,
    StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure]
  simp only [retired,retireExitTask] at failure
  rw [failure]; rfl

theorem runExitNotify_last (k adopted : KernelData) (tid : Tid) (task : Task)
    (proc : LinuxUser.Process) (work : Task.ExitWork) (answers : List Answer)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) (clear : Option Bool)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work) (stage : work.stage = .notify)
    (reparent : (exitReparent (retireExitTask k tid task.process) tid task).run
      ⟨k,answers,[],growths,cpu⟩ = .ok (adopted,⟨k,answers,[],growths,cpu⟩))
    (empty : adopted.tasks.toList = []) (group : adopted.process? task.process = some proc)
    (ordinary : task.process.requireNotGlobalInit adopted.hostFacts.nestedPidNamespace = .ok ()) :
    let status := proc.groupExit.getD work.status
    let reported := if tid == task.process.leaderTid then work.status else status
    (Exit.advance work clear).run ⟨k,answers,[],growths,cpu⟩ =
      match adopted.finishProcess task.process status reported with
      | .error why => .error (.gap why)
      | .ok (final,events) => .ok (.exits,⟨final,answers,events,growths,cpu⟩) := by
  intro status reported
  let ctx : Context := ⟨k,answers,[],growths,cpu⟩
  have currentTask : k.currentTask? = some task := by simp [KernelData.currentTask?,current,found]
  have check : (exitCheckInit adopted task.process).run ctx = .ok ((),ctx) := by
    run_tac Lean.Elab.Tactic.withMainContext do
      let rootName := Lean.Name.num `_private.LinuxUser.Syscalls.Exit 0
      let name := ["LinuxUser","Syscalls","Exit","checkInitExit"].foldl Lean.Name.str rootName
      Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent name):ident))
    simp [ordinary]; rfl
  simp only [Exit.advance,getCurrent,getCurrentTask,current,currentTask,stage,
    StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure]
  simp only [retireExitTask] at reparent
  rw [reparent]
  simp only [bind,Except.bind,empty,List.any_nil,Bool.false_eq_true,↓reduceIte]
  simp only [StateT.bind,StateT.run] at check ⊢
  dsimp only [ctx] at check
  rw [check]
  simp only [bind,Except.bind,group]
  cases next : adopted.finishProcess task.process status reported with
  | error reason => rfl
  | ok result => obtain ⟨final,events⟩ := result; rfl

private def ParentsKept (p p' : LinuxUser.Process) : Prop :=
  p'.parentThread = p.parentThread ∧ p'.externalParent = p.externalParent ∧
    p'.groupExit = p.groupExit

private def ProcessesKept (k k' : KernelData) : Prop :=
  ∀ q, ∃ f : LinuxUser.Process → LinuxUser.Process, (∀ p, ParentsKept p (f p)) ∧
    k'.process? q = (k.process? q).map f

private theorem ProcessesKept.of_eq {k k' : KernelData} (h : k'.processes = k.processes) :
    ProcessesKept k k' := fun q =>
  ⟨id, fun _ => ⟨rfl, rfl, rfl⟩, by simp [KernelData.process?, h]⟩

private theorem ProcessesKept.trans {k k' k'' : KernelData} (h : ProcessesKept k k')
    (h' : ProcessesKept k' k'') : ProcessesKept k k'' := by
  intro q
  obtain ⟨f, hf, hq⟩ := h q
  obtain ⟨g, hg, hq'⟩ := h' q
  refine ⟨g ∘ f, fun p => ?_, by rw [hq', hq, Option.map_map]⟩
  obtain ⟨a, b, c⟩ := hf p
  obtain ⟨a', b', c'⟩ := hg (f p)
  exact ⟨a'.trans a, b'.trans b, c'.trans c⟩

private theorem ProcessesKept.modifyProcess (k : KernelData) (pid : ProcessId)
    (g : LinuxUser.Process → LinuxUser.Process) (hg : ∀ p, ParentsKept p (g p)) :
    ProcessesKept k (k.modifyProcess pid g) := by
  intro q
  rw [process?_modifyProcess]
  split
  · rename_i same
    subst same
    exact ⟨g, hg, rfl⟩
  · exact ⟨id, fun _ => ⟨rfl, rfl, rfl⟩, by simp⟩

private theorem ProcessesKept.retireExitTask (k : KernelData) (tid : Tid) (pid : ProcessId) :
    ProcessesKept k (retireExitTask k tid pid) := by
  have signal : ProcessesKept k (k.retireSignalTarget pid tid) := by
    unfold KernelData.retireSignalTarget
    split
    · exact .of_eq rfl
    · exact .modifyProcess _ _ _ fun _ => ⟨rfl, rfl, rfl⟩
  have leader (k' : KernelData) : ProcessesKept k' (k'.rememberLeader pid) := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split
    · exact .modifyProcess _ _ _ fun _ => ⟨rfl, rfl, rfl⟩
    · exact .of_eq rfl
  unfold LinuxUserProofs.VM.retireExitTask
  split
  · exact (signal.trans (leader _)).trans (.of_eq rfl)
  · exact signal.trans (.of_eq rfl)

private theorem startGroupExit_process (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : ExitStatus) (entry : SyscallEntry)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (group : k.process? task.process = some process) (q : ProcessId) :
    (startGroupExit k tid task process status).process? q =
      if task.process = q then
        some { process with groupExit := some (process.groupExit.getD status) }
      else k.process? q := by
  have noRetarget (kernel : KernelData) :
      kernel.retargetSignals tid task (~~~task.blockedSignals) = kernel := by
    unfold KernelData.retargetSignals
    simp [quiet]
  have group' : k.processes[task.process]? = some process := by
    rw [← Std.TreeMap.get?_eq_getElem?]
    exact group
  simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil,
    Exit.beginThread, Task.exitWork, phase, noRetarget, Option.isSome_none, Bool.false_eq_true,
    ite_false, Task.heldWait, Id.run, pure]
  split <;>
    simp [KernelData.process?, KernelData.modifyTask, KernelData.modifyProcess,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify, group'] <;>
    intros <;> simp_all

private theorem runStagesAlone (k : KernelData) (tid : Tid) (task : Task) (work : Task.ExitWork)
    (answers : List Answer) (cpu : CpuInfo) (found : k.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (child : work.childTidStore = none) (entering : work.pfExiting = false)
    (status : ((k.process? task.process).bind (·.groupExit)).getD work.status = work.status)
    (robust : task.robustHead = 0)
    (alone : k.tasks.toList = [(tid, task)]) (next : KernelData) (events : List Event)
    (notify : (Exit.advance { work with pfExiting := true, stage := .notify } (some false)).run
      ⟨{ finishExitStage { finishExitStage { enterExit { k with current := some tid } tid work with
          current := some tid } tid { work with pfExiting := true } .release with
          current := some tid } tid { work with pfExiting := true, stage := .release } .notify with
          current := some tid },
        answers, [], some [], cpu⟩ =
      .ok (.exits, ⟨next, answers, events, some [], cpu⟩)) :
    (Exit.runStages tid [.cleanup, .release, .notify] (some false)).run
      ⟨k, answers, [], some [], cpu⟩ = .ok ((), ⟨next, answers, events, some [], cpu⟩) := by
  let s0 : KernelData := { k with current := some tid }
  let entered : Task.ExitWork := { work with pfExiting := true }
  let task1 : Task := { task with phase := .exiting entered }
  let s1 : KernelData := { enterExit s0 tid work with current := some tid }
  let s2 : KernelData := { finishExitStage s1 tid entered .release with current := some tid }
  let task2 : Task := { task with phase := .exiting { entered with stage := .release } }
  have found1 : s1.task? tid = some task1 := by
    change (s0.modifyTask tid _).task? tid = _
    rw [task?_modifyTask]
    simp only [↓reduceIte]
    change (k.task? tid).map _ = _
    rw [found]
    rfl
  have alone1 : s1.tasks.toList = [(tid, task1)] :=
    singleton_modify s0 tid task _ found alone
  have found2 : s2.task? tid = some task2 := by
    change (finishExitStage s1 tid entered .release).task? tid = _
    rw [finishExitStage_task]
    simp only [↓reduceIte, found1]
    rfl
  have alone2 : s2.tasks.toList = [(tid, task2)] :=
    singleton_modify s1 tid task1 _ found1 alone1
  have enter := runExitEnterWith s0 tid task work (some false) answers cpu rfl found phase stage
    child entering status
  have clean := runExitCleanupWith s1 tid task1 entered (some false) answers cpu rfl found1 rfl stage
    child rfl robust rfl
  have release := runExitReleaseWith s2 tid task2 { entered with stage := .release } (some false)
    answers cpu rfl found2 rfl rfl alone2
  have found1' : (enterExit s0 tid work).task? tid = some task1 := found1
  have found2' : (finishExitStage s1 tid entered .release).task? tid = some task2 := found2
  have found3 : (finishExitStage s2 tid { entered with stage := .release } .notify).task? tid =
      some { task2 with phase := .exiting { entered with stage := .notify } } := by
    rw [finishExitStage_task]
    simp only [↓reduceIte, found2]
    rfl
  simp only [s0, s1, s2, entered, stage, child, StateT.run] at enter clean release notify
  simp only [s0, s1, s2, entered, task1, task2, stage, child] at found1' found2' found3
  simp [Exit.runStages, found, found1', found2', Task.exitWork, phase,
    child, entering, setKernel, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure, enter, clean]
  rw [release]
  simp [found3, Task.exitWork, StateT.modifyGet, bind, StateT.bind, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]
  rw [notify]
  rfl

def exitGroupKernel (k : KernelData) (tid : Tid) (task : Task) (process : LinuxUser.Process)
    (status : ExitStatus) : KernelData :=
  let work : Task.ExitWork := ⟨process.groupExit.getD status, .cleanup, none, none, false⟩
  let entered : Task.ExitWork := { work with pfExiting := true }
  let begun : KernelData := { startGroupExit k tid task process status with current := some tid }
  let running : KernelData := { enterExit begun tid work with current := some tid }
  let released : KernelData := { finishExitStage running tid entered .release with current := some tid }
  let notifying : KernelData :=
    { finishExitStage released tid { entered with stage := .release } .notify with current := some tid }
  finishLoneExit (retireExitTask notifying tid task.process) task.process
    (process.groupExit.getD status) (process.groupExit.getD status)

def exitingTask (status : ExitStatus) (task : Task) : Task :=
  { task with
    phase := .exiting ⟨status, .cleanup, none, none, false⟩, pendingSignals := [],
    rseq := none, rseqNotify := false }

private theorem beginThread_alone (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus)
    (entry : SyscallEntry) (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (alone : k.tasks.toList = [(tid, task)]) :
    Exit.beginThread k tid task status false =
      (k.modifyTask tid (exitingTask status)).modifyProcess task.process
        fun group => { group with groupExit := group.groupExit <|> some status } := by
  have noRetarget : k.retargetSignals tid task (~~~task.blockedSignals) = k := by
    unfold KernelData.retargetSignals
    simp [quiet]
  have found : k.task? tid = some task := by
    unfold KernelData.task?
    rw [Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by rw [alone]; simp)
  have list := singleton_modify k tid task (fun t => exitingTask status t) found alone
  simp only [Exit.beginThread, Task.exitWork, phase, noRetarget, Option.isSome_none,
    Bool.false_eq_true, ite_false, Task.heldWait, Id.run, pure, KernelData.onlyLiveThread,
    Rseq.clear]
  simp only [exitingTask] at list
  rw [list]
  simp
  rfl

private theorem runGroupValueAlone (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : BitVec 32) (entry : SyscallEntry) (cpu : CpuInfo)
    (rest : List Answer) (current : k.current = some tid)
    (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (group : k.process? task.process = some process)
    (alone : k.tasks.toList = [(tid, task)]) (positive : 0 < tid.val)
    (robust : task.robustHead = 0) (namespaceReady : ExitNamespaceReady k task.process)
    (noChildren : k.childrenOf tid = []) (modeledParent : process.parentThread = none) :
    (Exit.group status).run ⟨k, .value tid.val :: rest, [], some [], cpu⟩ =
      .ok (.exits, ⟨exitGroupKernel k tid task process (.exited (status.setWidth 8).toNat), rest,
        [.exit task.process (process.groupExit.getD (.exited (status.setWidth 8).toNat))], some [],
        cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  have members : k.threadsInOrder task.process = [(tid, task)] := by
    simp [KernelData.threadsInOrder, alone]
  have nonzero : (tid.val == 0) = false := by simp; omega
  have holds : task.holdsResources = true := by
    simp [Task.holdsResources, Task.exitWork, phase]
  have noGlobal := namespaceReady.notGlobal
  simp only [Exit.group, getCurrent, getCurrentTask, current, currentTask, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure]
  pass_init_check noGlobal
  conv =>
    lhs
    arg 2
    whnf
  simp only [group, members]
  simp [-BitVec.toNat_setWidth, setKernel, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, yieldChoice_read_runs, bind,
    StateT.bind, StateT.get, pure, StateT.pure, Except.bind,
    Except.pure]
  generalize hF : Exit.beginThread _ tid task _ false = F
  generalize hfinal : process.groupExit.getD (ExitStatus.exited (BitVec.setWidth 8 status).toNat) =
    final at hF
  have begun := hF
  rw [beginThread_alone _ tid task _ entry phase quiet ?alone] at begun
  case alone => exact alone
  have Ftask : F.task? tid = some (exitingTask final task) := by
    rw [← begun]
    change (KernelData.modifyTask _ tid (exitingTask final)).task? tid = _
    rw [task?_modifyTask, ite_eq_left rfl]
    exact congrArg (Option.map _) found
  have Ftasks : F.tasks.toList = [(tid, exitingTask final task)] := by
    rw [← begun]
    exact singleton_modify _ tid task (exitingTask final) found alone
  have Fprocess : ∀ q, F.process? q = if task.process = q then
      some { process with groupExit := some final } else k.process? q := by
    intro q
    rw [← begun, process?_modifyProcess]
    change (if task.process = q then
      (KernelData.process? (KernelData.modifyProcess _ task.process _) task.process).map _ else
      (KernelData.modifyProcess _ task.process _).process? q) = _
    rw [process?_modifyProcess, process?_modifyProcess]
    by_cases same : task.process = q
    · subst q
      simp only [↓reduceIte]
      change ((k.process? task.process).map _).map _ = _
      rw [group]
      rfl
    · simp only [same, ↓reduceIte]
      rfl
  let work : Task.ExitWork := ⟨final, .cleanup, none, none, false⟩
  let entered : Task.ExitWork := { work with pfExiting := true }
  let task1 : Task := exitingTask final task
  let s0 : KernelData := { F with current := some tid }
  let s1 : KernelData := { enterExit s0 tid work with current := some tid }
  let task1' : Task := { task1 with phase := .exiting entered }
  let s2 : KernelData := { finishExitStage s1 tid entered .release with current := some tid }
  let task2 : Task := { task1 with phase := .exiting { entered with stage := .release } }
  let s3 : KernelData :=
    { finishExitStage s2 tid { entered with stage := .release } .notify with current := some tid }
  let task3 : Task := { task1 with phase := .exiting { entered with stage := .notify } }
  have found1 : s1.task? tid = some task1' := by
    change (s0.modifyTask tid _).task? tid = _
    rw [task?_modifyTask, ite_eq_left rfl]
    change (F.task? tid).map _ = _
    rw [Ftask]
    rfl
  have found2 : s2.task? tid = some task2 := by
    change (finishExitStage s1 tid entered .release).task? tid = _
    rw [finishExitStage_task, ite_eq_left rfl, found1]
    rfl
  have found3 : s3.task? tid = some task3 := by
    change (finishExitStage s2 tid _ .notify).task? tid = _
    rw [finishExitStage_task, ite_eq_left rfl, found2]
    rfl
  have alone3 : s3.tasks.toList = [(tid, task3)] :=
    singleton_modify s2 tid task2 _ found2 (singleton_modify s1 tid task1' _ found1
      (singleton_modify s0 tid task1 _ Ftask Ftasks))
  let retired := retireExitTask s3 tid task.process
  have kept : ProcessesKept F retired :=
    (ProcessesKept.of_eq (k' := s3) rfl).trans (ProcessesKept.retireExitTask s3 tid task.process)
  obtain ⟨f, hf, hretired⟩ := kept task.process
  rw [Fprocess, ite_eq_left rfl, Option.map_some] at hretired
  obtain ⟨parent, external, groupExit⟩ := hf { process with groupExit := some final }
  have noChildren' : retired.childrenOf tid = [] := by
    unfold KernelData.childrenOf
    apply List.filterMap_eq_nil_iff.mpr
    intro ⟨q, p⟩ member
    have get : retired.process? q = some p := by
      unfold KernelData.process?
      rw [Std.TreeMap.get?_eq_getElem?]
      exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    obtain ⟨g, hg, hq⟩ := kept q
    rw [get, Fprocess] at hq
    have notParent : p.parentThread ≠ some tid := by
      split at hq
      · rename_i same
        subst q
        cases hq
        rw [(hg _).1]
        simp [modeledParent]
      · cases hk : k.process? q with
        | none => rw [hk] at hq; cases hq
        | some p0 =>
          rw [hk, Option.map_some, Option.some.injEq] at hq
          subst hq
          rw [(hg p0).1]
          have member0 : (q, p0) ∈ k.processes.toList :=
            Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by
              rw [← Std.TreeMap.get?_eq_getElem?]
              exact hk)
          have none := List.filterMap_eq_nil_iff.mp noChildren (q, p0) member0
          intro parent0
          simp [parent0] at none
    simp [notParent]
  have publish : retired.finishProcess task3.process
      ((f { process with groupExit := some final }).groupExit.getD final)
      (if tid == task3.process.leaderTid then final
        else (f { process with groupExit := some final }).groupExit.getD final) =
      .ok (finishLoneExit retired task.process final final, [.exit task.process final]) := by
    rw [groupExit]
    simp only [Option.getD_some, ite_self]
    exact finishProcess_lone retired task.process _ final final hretired
      (parent.trans modeledParent) (retireExitTask_empty s3 tid task3 found3 alone3)
  have ready : ExitNamespaceReady retired task3.process := by
    rcases namespaceReady with outside | ⟨nested, only⟩
    · exact .inl outside
    · refine .inr ⟨?_, fun q different => ?_⟩
      · rw [show retired.hostFacts.nestedPidNamespace = s3.hostFacts.nestedPidNamespace from
            retireExitTask_nested _ _ _]
        change F.hostFacts.nestedPidNamespace = .known true
        rw [← begun]; exact nested
      · change q ≠ task.process at different
        obtain ⟨g, _, hg⟩ := kept q
        rw [hg, Fprocess, ite_eq_right (Ne.symm different), only _ different]; rfl
  have notify := exit_notify_run s3 tid task3 (f { process with groupExit := some final })
    { entered with stage := .notify } (some false) rest cpu rfl found3 rfl rfl ready
    noChildren' (retireExitTask_empty s3 tid task3 found3 alone3) hretired _ _ publish
  have stages : Exit.runStages tid [.cleanup, .release, .notify] (some false)
      ⟨F, rest, [], some [], cpu⟩ =
      .ok ((), ⟨finishLoneExit retired task.process final final, rest,
        [.exit task.process final], some [], cpu⟩) :=
    runStagesAlone F tid task1 work rest cpu Ftask rfl rfl rfl rfl
      (by rw [show task1.process = task.process from rfl, Fprocess, ite_eq_left rfl]; rfl)
      robust Ftasks _ _ notify
  have tidNe : tid.val ≠ 0 := by omega
  try simp only [StateT.bind, StateT.get, bind, Except.bind, pure, Except.pure]
  rw [lastHolderChoice_read_value]
  · simp only [bne_self_eq_false]
    rw [stages]
    simp [Ftasks, pure]
    subst hfinal hF
    rfl
  · simp [Ftasks, exitingTask, holds, tidNe]

private theorem runGroupYieldRest (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : BitVec 32) (cpu : CpuInfo) (rest : List Answer)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (group : k.process? task.process = some process) (alone : k.tasks.toList = [(tid, task)])
    (init : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) :
    (Exit.group status).run ⟨k, .yield :: rest, [], some [], cpu⟩ =
      .ok (.exits, ⟨startGroupExit k tid task process (.exited (status.setWidth 8).toNat),
        rest, [], some [], cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  have members : k.threadsInOrder task.process = [(tid, task)] := by
    simp [KernelData.threadsInOrder, alone]
  simp only [Exit.group, getCurrent, getCurrentTask, current, currentTask, bind, StateT.bind,
    get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure]
  pass_init_check init
  conv =>
    lhs
    arg 2
    whnf
  simp only [group, members]
  simp [startGroupExit, startGroupExitMembers, yieldChoice_read_yield, modifyKernel,
    setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet]

theorem exitGroup_body (k : KernelData) (args : RawArguments) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (entry : SyscallEntry) (current : k.current = some tid)
    (taskFound : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (processFound : k.process? task.process = some process)
    (alone : k.tasks.toList = [(tid, task)]) (positive : 0 < tid.val)
    (robust : task.robustHead = 0) (namespaceReady : ExitNamespaceReady k task.process)
    (noChildren : k.childrenOf tid = []) (modeledParent : process.parentThread = none)
    (rest : List Answer)
    (cpu : CpuInfo) :
    let status := ExitStatus.exited ((args.arg1.setWidth 32).setWidth 8).toNat
    (ExitGroup.execute (args.arg1.setWidth 32)).run ⟨k, .value tid.val :: rest, [], some [], cpu⟩ =
      .ok (.exits, ⟨exitGroupKernel k tid task process status, rest,
        [.exit task.process (process.groupExit.getD status)], some [], cpu⟩) :=
  runGroupValueAlone k tid task process _ entry cpu rest current taskFound phase quiet
    processFound alone positive robust namespaceReady noChildren modeledParent

theorem exitGroup_value_alone (k : KernelData) (args : RawArguments) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (entry : SyscallEntry) (current : k.current = some tid)
    (taskFound : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (processFound : k.process? task.process = some process)
    (alone : k.tasks.toList = [(tid, task)]) (positive : 0 < tid.val)
    (robust : task.robustHead = 0) (namespaceReady : ExitNamespaceReady k task.process)
    (noChildren : k.childrenOf tid = []) (modeledParent : process.parentThread = none)
    (cpu : CpuInfo) :
    let status := ExitStatus.exited ((args.arg1.setWidth 32).setWidth 8).toNat
    execute k ExitGroup.number args [.value tid.val] cpu =
      .ok ⟨.exits, exitGroupKernel k tid task process status,
        [.exit task.process (process.groupExit.getD status)]⟩ := by
  have ran := exitGroup_body k args tid task process entry current taskFound phase quiet
    processFound alone positive robust namespaceReady noChildren modeledParent [] cpu
  have released := withDriverReleaseOnReturn_run_exits _ _ _
    (growingStacks_run_ok _ ⟨k, [.value tid.val], [], none, cpu⟩ _ _ ran)
  change runOutcome k _ (withDriverReleaseOnReturn (growingStacks (ExitGroup.execute _))) cpu = _
  simp only [runOutcome, StateT.run] at released ⊢
  rw [released]
  rfl

private theorem retireExitTask_openFiles (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (retireExitTask k tid pid).openFiles = k.openFiles := by
  have signal : (k.retireSignalTarget pid tid).openFiles = k.openFiles := by
    unfold KernelData.retireSignalTarget
    split <;> rfl
  have leader (k' : KernelData) : (k'.rememberLeader pid).openFiles = k'.openFiles := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split <;> rfl
  unfold retireExitTask
  split
  · exact (leader _).trans signal
  · exact signal

theorem exitGroupKernel_facts (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : ExitStatus) (entry : SyscallEntry)
    (taskFound : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (alone : k.tasks.toList = [(tid, task)]) :
    let next := exitGroupKernel k tid task process status
    next.current = none ∧ (∀ other, next.task? other = none) ∧ next.openFiles = k.openFiles := by
  intro next
  let final := process.groupExit.getD status
  let work : Task.ExitWork := ⟨final, .cleanup, none, none, false⟩
  let entered : Task.ExitWork := { work with pfExiting := true }
  let task1 : Task := { task with phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false }
  let s0 : KernelData := { startGroupExit k tid task process status with current := some tid }
  let s1 : KernelData := { enterExit s0 tid work with current := some tid }
  let task1' : Task := { task1 with phase := .exiting entered }
  let s2 : KernelData := { finishExitStage s1 tid entered .release with current := some tid }
  let task2 : Task := { task1 with phase := .exiting { entered with stage := .release } }
  let s3 : KernelData :=
    { finishExitStage s2 tid { entered with stage := .release } .notify with current := some tid }
  let task3 : Task := { task1 with phase := .exiting { entered with stage := .notify } }
  have fields := startGroupExit_fields k tid task process status entry phase quiet
  have found0 : s0.task? tid = some task1 := by
    change (startGroupExit k tid task process status).task? tid = _
    rw [startGroupExit_task k tid task process status entry taskFound phase quiet tid,
      ite_eq_left rfl]
  have alone0 : s0.tasks.toList = [(tid, task1)] := by
    change (startGroupExit k tid task process status).tasks.toList = _
    rw [fields.1]
    exact singleton_modify k tid task _ taskFound alone
  have found1 : s1.task? tid = some task1' := by
    change (s0.modifyTask tid _).task? tid = _
    rw [task?_modifyTask, ite_eq_left rfl, found0]
    rfl
  have alone1 : s1.tasks.toList = [(tid, task1')] := singleton_modify s0 tid task1 _ found0 alone0
  have found2 : s2.task? tid = some task2 := by
    change (finishExitStage s1 tid entered .release).task? tid = _
    rw [finishExitStage_task, ite_eq_left rfl, found1]
    rfl
  have found3 : s3.task? tid = some task3 := by
    change (finishExitStage s2 tid _ .notify).task? tid = _
    rw [finishExitStage_task, ite_eq_left rfl, found2]
    rfl
  have alone3 : s3.tasks.toList = [(tid, task3)] :=
    singleton_modify s2 tid task2 _ found2 (singleton_modify s1 tid task1' _ found1 alone1)
  have empty := retireExitTask_empty s3 tid task3 found3 alone3
  refine ⟨rfl, fun other => ?_, ?_⟩
  · cases located : next.task? other with
    | none => rfl
    | some selected =>
      have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr located
      change (other, selected) ∈ (retireExitTask s3 tid task3.process).tasks.toList at member
      simp [empty] at member
  · change (finishLoneExit (retireExitTask s3 tid task.process) task.process final
      final).openFiles = k.openFiles
    rw [show (finishLoneExit (retireExitTask s3 tid task.process) task.process final
      final).openFiles = (retireExitTask s3 tid task.process).openFiles from rfl,
      retireExitTask_openFiles]
    change (startGroupExit k tid task process status).openFiles = k.openFiles
    simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil]
    rw [beginThread_alone _ tid task _ entry phase quiet ?alone]
    · rfl
    case alone => exact alone

theorem exitGroup_answers (k : KernelData) (args : RawArguments) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (entry : SyscallEntry) (current : k.current = some tid)
    (taskFound : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (processFound : k.process? task.process = some process)
    (alone : k.tasks.toList = [(tid, task)]) (positive : 0 < tid.val)
    (robust : task.robustHead = 0) (namespaceReady : ExitNamespaceReady k task.process)
    (noChildren : k.childrenOf tid = []) (modeledParent : process.parentThread = none)
    (answers : List Answer)
    (cpu : CpuInfo) :
    answers = [.yield] ∨ answers = [.value tid.val] ∨
      ∃ err, execute k ExitGroup.number args answers cpu = .error (.input err) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, taskFound]
  have noGlobal := namespaceReady.notGlobal
  have members : k.threadsInOrder task.process = [(tid, task)] := by
    simp [KernelData.threadsInOrder, alone]
  have holds : task.holdsResources = true := by
    simp [Task.holdsResources, Task.exitWork, phase]
  have finish : ∀ err, (∀ a b c d, err ≠ .grewStack a b c d) →
      (ExitGroup.execute (args.arg1.setWidth 32)).run ⟨k, answers, [], some [], cpu⟩ =
        .error (.input err) →
      ∃ err, execute k ExitGroup.number args answers cpu = .error (.input err) := by
    intro err nongrowth rejected
    refine ⟨err, runOutcome_release_error k answers _ _ ?_⟩
    exact growingStacks_run_error _ ⟨k, answers, [], none, cpu⟩ _ rejected
      (fun a b c d h => nongrowth a b c d (by injection h))
  have extra : ∀ next events (rest : List Answer), rest ≠ [] →
      (ExitGroup.execute (args.arg1.setWidth 32)).run ⟨k, answers, [], some [], cpu⟩ =
        .ok (.exits, ⟨next, rest, events, some [], cpu⟩) →
      ∃ err, execute k ExitGroup.number args answers cpu = .error (.input err) := by
    intro next events rest nonempty ran
    refine ⟨.extra, ?_⟩
    have released := withDriverReleaseOnReturn_run_exits _ _ _
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran)
    change runOutcome k _ (withDriverReleaseOnReturn (growingStacks (ExitGroup.execute _))) cpu = _
    simp only [runOutcome, StateT.run] at released ⊢
    rw [released]
    cases rest with
    | nil => exact absurd rfl nonempty
    | cons _ _ => rfl
  cases answers with
  | nil =>
    right; right
    apply finish .missing (fun _ _ _ _ => nofun)
    simp only [ExitGroup.execute, Exit.group, getCurrent, getCurrentTask, current, currentTask, bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
      Except.bind, Except.pure]
    pass_init_check noGlobal
    conv =>
      lhs
      arg 2
      whnf
    simp only [processFound, members]
    simp [-BitVec.toNat_setWidth, setKernel, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, yieldChoice_read_nil, Exit.LastHolderChoice.read, readAnswer, bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind,
      Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift]
  | cons answer rest =>
    cases answer with
    | yield =>
      cases rest with
      | nil => exact .inl rfl
      | cons first tail =>
        right; right
        exact extra _ _ (first :: tail) (by simp)
          (runGroupYieldRest k tid task process _ cpu (first :: tail) current taskFound
            processFound alone noGlobal)
    | value last =>
      by_cases same : last = tid.val
      · subst last
        cases rest with
        | nil => exact .inr (.inl rfl)
        | cons first tail =>
          right; right
          exact extra _ _ (first :: tail) (by simp)
            (exitGroup_body k args tid task process entry current taskFound phase quiet
              processFound alone positive robust namespaceReady noChildren modeledParent
              (first :: tail) cpu)
      · right; right
        apply finish .invalid (fun _ _ _ _ => nofun)
        have other : (tid.val == last) = false := by simpa using Ne.symm same
        simp only [ExitGroup.execute, Exit.group, getCurrent, getCurrentTask, current, currentTask, bind,
          StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
          Except.bind, Except.pure]
        pass_init_check noGlobal
        conv =>
          lhs
          arg 2
          whnf
        simp only [processFound, members]
        simp [-BitVec.toNat_setWidth, setKernel, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, yieldChoice_read_runs, Exit.LastHolderChoice.read, readAnswer, set, StateT.set, MonadStateOf.set,
          bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
          Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, holds,
          other]
        generalize hF : Exit.beginThread _ tid task _ false = F
        have Ftasks : ∃ status, F.tasks.toList = [(tid, exitingTask status task)] := by
          rw [← hF, beginThread_alone _ tid task _ entry phase quiet ?alone]
          · exact ⟨_, singleton_modify _ tid task _ taskFound alone⟩
          case alone => exact alone
        obtain ⟨_, Ftasks⟩ := Ftasks
        by_cases zero : last = 0
        · simp [zero, Ftasks, exitingTask, holds, StateT.lift, bind,
            Except.bind]
        · first
            | (simp [zero, StateT.lift, StateT.bind, bind, Except.bind]; done)
            | (simp [zero, Ftasks, exitingTask, holds, other, StateT.lift, bind, Except.bind]; done)
            | (simp_all [StateT.lift, bind, Except.bind]; done)
            | (split <;> simp_all [StateT.lift, bind, Except.bind]; done)
            | skip
    | interrupt | error _ | ok | flag _ | bytes _ =>
      right; right
      apply finish .invalid (fun _ _ _ _ => nofun)
      simp only [ExitGroup.execute, Exit.group, getCurrent, getCurrentTask, current, currentTask, bind,
        StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
        Except.bind, Except.pure]
      pass_init_check noGlobal
      conv =>
        lhs
        arg 2
        whnf
      simp only [processFound, members]
      simp [-BitVec.toNat_setWidth, setKernel, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, yieldChoice_read_runs, Exit.LastHolderChoice.read, readAnswer, set, StateT.set, MonadStateOf.set, bind,
        StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind,
        Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift]

theorem Agrees.reply_exitGroup_value {x : State img} (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (entry : SyscallEntry)
    (current : x.machine.external.current = some tid)
    (found : x.machine.external.task? tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (filters : task.seccompFilters = [])
    (group : x.machine.external.process? task.process = some process)
    (alone : x.machine.external.tasks.toList = [(tid, task)]) (positive : 0 < tid.val)
    (robust : task.robustHead = 0) (namespaceReady : ExitNamespaceReady x.machine.external task.process)
    (noChildren : x.machine.external.childrenOf tid = [])
    (modeledParent : process.parentThread = none)
    (number : Engine.syscallNumber entry.context = ExitGroup.number) :
    let status :=
      ExitStatus.exited (((Engine.syscallArguments entry.context).arg1.setWidth 32).setWidth 8).toNat
    let y : State img := ⟨{ x.machine with
      external := exitGroupKernel x.machine.external tid task process status }, fun _ => none⟩
    step img K x (.reply [.value tid.val]) =
        .next y [.exit task.process (process.groupExit.getD status)] ∧ Agrees L y := by
  intro status y
  obtain ⟨idle, empty, -⟩ := exitGroupKernel_facts x.machine.external tid task process status entry
    found phase quiet alone
  have ran := exitGroup_value_alone x.machine.external (Engine.syscallArguments entry.context) tid
    task process entry current found phase quiet group alone positive robust namespaceReady
    noChildren modeledParent profileCpu
  rw [← number, syscallNumber_eq] at ran
  have engine := engine_reply_exits x.machine tid task entry [.value tid.val]
    ⟨.exits, exitGroupKernel x.machine.external tid task process status,
      [.exit task.process (process.groupExit.getD status)]⟩ current found phase filters ran rfl
    (empty tid) idle (NoRseq.areasKept fun t _ present => by
      rw [empty t] at present; cases present)
  exact Agrees.reply_gone engine (fun t _ _ => empty t) (fun t _ => empty t)

end LinuxUserProofs.VM
