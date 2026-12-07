import LinuxUserProofs.VM.PendingCall

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Syscalls

section Kernel

private theorem pidCompare_eq (a b : ProcessId) : compare a b = .eq ↔ a = b := by
  cases a; cases b
  simp only [compare, instOrdProcessId.ord, ProcessId.mk.injEq, Ordering.then_eq_eq, and_true]
  exact compareOfLessAndEq_eq_eq Nat.le_refl Nat.not_le

private instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) where
  eq_of_compare equal := (pidCompare_eq _ _).mp equal

private theorem process?_modify (k : KernelData) (pid q : ProcessId)
    (f : LinuxUser.Process → LinuxUser.Process) :
    (k.modifyProcess pid f).process? q = if pid = q then (k.process? pid).map f else k.process? q := by
  simp only [KernelData.modifyProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify, pidCompare_eq]

private theorem aloneModify (k : KernelData) (tid : Tid) (task : Task) (f : Task → Task)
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

private def ProcessKept (p p' : LinuxUser.Process) : Prop :=
  p'.parentThread = p.parentThread ∧ p'.externalParent = p.externalParent ∧
    p'.groupExit = p.groupExit ∧ p'.leaderExitStatus = p.leaderExitStatus

private def ProcessesKept (k k' : KernelData) : Prop :=
  ∀ q, ∃ f : LinuxUser.Process → LinuxUser.Process, (∀ p, ProcessKept p (f p)) ∧
    k'.process? q = (k.process? q).map f

private theorem ProcessesKept.of_eq {k k' : KernelData} (h : k'.processes = k.processes) :
    ProcessesKept k k' := fun q =>
  ⟨id, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by simp [KernelData.process?, h]⟩

private theorem ProcessesKept.trans {k k' k'' : KernelData} (h : ProcessesKept k k')
    (h' : ProcessesKept k' k'') : ProcessesKept k k'' := by
  intro q
  obtain ⟨f, hf, hq⟩ := h q
  obtain ⟨g, hg, hq'⟩ := h' q
  refine ⟨g ∘ f, fun p => ?_, by rw [hq', hq, Option.map_map]⟩
  obtain ⟨a, b, c, d⟩ := hf p
  obtain ⟨a', b', c', d'⟩ := hg (f p)
  exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩

private theorem ProcessesKept.modifyProcess (k : KernelData) (pid : ProcessId)
    (g : LinuxUser.Process → LinuxUser.Process) (hg : ∀ p, ProcessKept p (g p)) :
    ProcessesKept k (k.modifyProcess pid g) := by
  intro q
  rw [process?_modify]
  split
  · rename_i same
    subst same
    exact ⟨g, hg, rfl⟩
  · exact ⟨id, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by simp⟩

private theorem ProcessesKept.retire (k : KernelData) (tid : Tid) (pid : ProcessId) :
    ProcessesKept k (retireExitTask k tid pid) := by
  have signal : ProcessesKept k (k.retireSignalTarget pid tid) := by
    unfold KernelData.retireSignalTarget
    split
    · exact .of_eq rfl
    · exact .modifyProcess _ _ _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have leader (k' : KernelData) : ProcessesKept k' (k'.rememberLeader pid) := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split
    · exact .modifyProcess _ _ _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · exact .of_eq rfl
  unfold retireExitTask
  split
  · exact (signal.trans (leader _)).trans (.of_eq rfl)
  · exact signal.trans (.of_eq rfl)

private theorem childrenOf_nil {k k' : KernelData} {t : Tid} (hk : k.childrenOf t = [])
    (h : ∀ q p', k'.process? q = some p' →
      ∃ p, k.process? q = some p ∧ p'.parentThread = p.parentThread) :
    k'.childrenOf t = [] := by
  unfold KernelData.childrenOf
  apply List.filterMap_eq_nil_iff.mpr
  intro ⟨q, p'⟩ member
  have get : k'.process? q = some p' := by
    unfold KernelData.process?
    rw [Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  obtain ⟨p, hp, hparent⟩ := h q p' get
  have member0 : (q, p) ∈ k.processes.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by
      rw [← Std.TreeMap.get?_eq_getElem?]
      exact hp)
  have none := List.filterMap_eq_nil_iff.mp hk (q, p) member0
  simp only [hparent]
  exact none

private theorem noExternalZombie_of {k k' : KernelData} (hk : NoExternalZombie k)
    (h : ∀ q p', k'.process? q = some p' → ∃ p, k.process? q = some p ∧
      p'.parentThread = p.parentThread ∧ p'.leaderExitStatus = p.leaderExitStatus) :
    NoExternalZombie k' := by
  intro q p' found
  obtain ⟨p, hp, hparent, hleader⟩ := h q p' found
  have zombie := hk q p hp
  simp only [Process.exitStatus, Option.isSome_map] at zombie ⊢
  rw [hparent, hleader]
  exact zombie

private theorem ProcessesKept.lookup {k k' : KernelData} (h : ProcessesKept k k') (q : ProcessId)
    (p' : LinuxUser.Process) (found : k'.process? q = some p') :
    ∃ p, k.process? q = some p ∧ ProcessKept p p' := by
  obtain ⟨f, hf, hq⟩ := h q
  rw [found] at hq
  cases hk : k.process? q with
  | none => rw [hk] at hq; cases hq
  | some p =>
    rw [hk, Option.map_some, Option.some.injEq] at hq
    exact ⟨p, rfl, hq ▸ hf p⟩

private theorem startGroupExit_kept (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : ExitStatus) (entry : SyscallEntry)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    let work : Task.ExitWork := ⟨process.groupExit.getD status, .cleanup, none, none, false⟩
    let next := startGroupExit k tid task process status
    next.tasks = (k.modifyTask tid
      (fun t => { t with phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false })).tasks ∧
      next.spaces = k.spaces ∧ next.backing = k.backing ∧ next.openFiles = k.openFiles ∧
      next.ttys = k.ttys ∧ next.notifyingChild = k.notifyingChild ∧
      next.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace := by
  have noRetarget (kernel : KernelData) :
      kernel.retargetSignals tid task (~~~task.blockedSignals) = kernel := by
    unfold KernelData.retargetSignals
    simp [quiet]
  simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil,
    Exit.beginThread, Task.exitWork, phase, noRetarget, Option.isSome_none, Bool.false_eq_true,
    ite_false, Task.heldWait, Id.run, pure]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem startGroupExit_sockets (k : KernelData) (t : Tid) (task : Task)
    (proc : LinuxUser.Process) (status : ExitStatus) {entry : SyscallEntry}
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    (startGroupExit k t task proc status).sockets = k.sockets := by
  have noRetarget (s : KernelData) : s.retargetSignals t task (~~~task.blockedSignals) = s := by
    simp [KernelData.retargetSignals, quiet]
  simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil, Exit.beginThread,
    Task.exitWork, phase, noRetarget, Option.isSome_none, Bool.false_eq_true, ite_false, Id.run, pure]
  split <;> rfl

theorem startGroupExit_openFiles (k : KernelData) (tid : Tid) (task : Task)
    (process : LinuxUser.Process) (status : ExitStatus) (entry : SyscallEntry)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    (startGroupExit k tid task process status).openFiles = k.openFiles :=
  (startGroupExit_kept k tid task process status entry phase quiet).2.2.2.1

private theorem startGroupExit_lookup (k : KernelData) (tid : Tid) (task : Task)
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

private theorem retireExitTask_kept (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (retireExitTask k tid pid).openFiles = k.openFiles ∧ (retireExitTask k tid pid).ttys = k.ttys := by
  have signal : (k.retireSignalTarget pid tid).openFiles = k.openFiles ∧
      (k.retireSignalTarget pid tid).ttys = k.ttys := by
    unfold KernelData.retireSignalTarget
    split <;> exact ⟨rfl, rfl⟩
  have leader (k' : KernelData) : (k'.rememberLeader pid).openFiles = k'.openFiles ∧
      (k'.rememberLeader pid).ttys = k'.ttys := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split <;> exact ⟨rfl, rfl⟩
  unfold retireExitTask
  split
  · exact ⟨(leader _).1.trans signal.1, (leader _).2.trans signal.2⟩
  · exact signal

theorem retireExitTask_expired (k : KernelData) (t : Tid) (pid : ProcessId) (file : OpenFileId)
    (s : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    retireExitTask (expiredKernel k file s dl tm) t pid =
      expiredKernel (retireExitTask k t pid) file s dl
        {tm with observations := tm.observations.erase (.threadCpu t)} := by
  have signal (base : KernelData) :
      (expiredKernel base file s dl tm).retireSignalTarget pid t =
      expiredKernel (base.retireSignalTarget pid t) file s dl tm := by
    unfold KernelData.retireSignalTarget
    split <;> split <;> first | rfl | contradiction
  have leader (base : KernelData) :
      (expiredKernel base file s dl tm).rememberLeader pid =
      expiredKernel (base.rememberLeader pid) file s dl tm := by
    unfold KernelData.rememberLeader
    simp only [Id.run, expiredKernel_task?]
    split <;> rfl
  simp only [retireExitTask, signal]
  split
  · rw [leader]
    rfl
  · rfl

theorem publishRetired_openFiles (k : KernelData) (tid : Tid) (pid : ProcessId)
    (status reported : ExitStatus) :
    (finishLoneExit (retireExitTask k tid pid) pid status reported).openFiles = k.openFiles :=
  (retireExitTask_kept k tid pid).1

theorem publishRetired_ttys (k : KernelData) (tid : Tid) (pid : ProcessId)
    (status reported : ExitStatus) :
    (finishLoneExit (retireExitTask k tid pid) pid status reported).ttys = k.ttys :=
  (retireExitTask_kept k tid pid).2

def nextExitStage : Task.ExitStage → Option Task.ExitStage
  | .cleanup => some .release
  | .release => some .notify
  | .notify => none

def nextExitWork (work : Task.ExitWork) : Option Task.ExitWork :=
  if work.stage = .cleanup ∧ work.pfExiting = false then some { work with pfExiting := true }
  else (nextExitStage work.stage).map fun stage => { work with stage }

def exitStagesLeft (work : Task.ExitWork) : Nat :=
  match work.stage with
  | .cleanup => if work.pfExiting then 3 else 4
  | .release => 2
  | .notify => 1

theorem exitStagesLeft_next {work work' : Task.ExitWork} (h : nextExitWork work = some work') :
    exitStagesLeft work' + 1 = exitStagesLeft work := by
  obtain ⟨status, stage, store, wait, entered⟩ := work
  cases stage <;> cases entered <;> simp [nextExitWork, nextExitStage] at h <;> subst h <;> rfl

def exitStepKernel (k : KernelData) (tid : Tid) (work : Task.ExitWork) : KernelData :=
  { k.modifyTask tid (fun t => { t with phase := .exiting work }) with current := none }

structure ExitAlone (k : KernelData) (tid : Tid) (task : Task) (proc : LinuxUser.Process) :
    Prop where
  found : k.task? tid = some task
  group : k.process? task.process = some proc
  alone : k.tasks.toList = [(tid, task)]
  robust : task.robustHead = 0
  namespaceReady : ExitNamespaceReady k task.process
  children : k.childrenOf tid = []
  modeled : proc.parentThread = none
  notifying : k.notifyingChild = none
  zombies : NoExternalZombie k

structure StagedKillAlone (k : KernelData) (tid : Tid) (task : Task) (proc : LinuxUser.Process) :
    Prop where
  found : k.task? tid = some task
  group : k.process? task.process = some proc
  alone : k.tasks.toList = [(tid, task)]
  robust : task.robustHead = 0
  outsideInit : task.process ≠ .namespaceInit
  children : k.childrenOf tid = []
  modeled : proc.parentThread = none
  external : proc.externalParent.isSome = true
  notifying : k.notifyingChild = none
  zombies : NoExternalZombie k

theorem StagedKillAlone.exitAlone {k tid task proc} (h : StagedKillAlone k tid task proc) :
    ExitAlone k tid task proc :=
  ⟨h.found,h.group,h.alone,h.robust,.inl h.outsideInit,h.children,h.modeled,h.notifying,h.zombies⟩

theorem StagedKillAlone.expired {k tid task proc} (h : StagedKillAlone k tid task proc)
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    StagedKillAlone (expiredKernel k file state deadline time) tid task proc :=
  ⟨h.found,h.group,h.alone,h.robust,h.outsideInit,h.children,h.modeled,h.external,h.notifying,
    h.zombies.of_processes rfl⟩

theorem ExitAlone.of_nested {k : KernelData} {tid : Tid} {task : Task} {proc : LinuxUser.Process}
    (found : k.task? tid = some task) (tasks : k.tasks.toList = [(tid, task)])
    (processes : k.processes.toList = [(task.process, proc)]) (nested : k.hostFacts.nestedPidNamespace = .known true)
    (robust : task.robustHead = 0) (modeled : proc.parentThread = none)
    (live : proc.leaderExitStatus = none) (notifying : k.notifyingChild = none) :
    ExitAlone k tid task proc := by
  have lookup {pid p} (hp : k.process? pid = some p) : pid = task.process ∧ p = proc := by
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hp
    simpa [processes] using mem
  refine ⟨found, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by simp [processes]), tasks,
    robust, .inr ⟨nested, ?_⟩, ?_, modeled, notifying, ?_⟩
  · intro q different
    cases eq : k.process? q with
    | none => rfl
    | some p => exact (different (lookup eq).1).elim
  · simp [KernelData.childrenOf, processes, modeled]
  · intro pid p hp
    obtain ⟨_, rfl⟩ := lookup hp
    simp [Process.exitStatus, live]

structure ExitingAlone (k : KernelData) (tid : Tid) (work : Task.ExitWork) : Prop where
  current : k.current = none ∨ k.current = some tid
  notifying : k.notifyingChild = none
  task : ∃ task, k.task? tid = some task ∧ task.phase = .exiting work ∧
    k.tasks.toList = [(tid, task)] ∧ task.robustHead = 0 ∧ ExitNamespaceReady k task.process ∧
    ∃ proc, k.process? task.process = some proc ∧ proc.parentThread = none ∧
      proc.groupExit = some work.status
  store : work.childTidStore = none
  children : k.childrenOf tid = []
  zombies : NoExternalZombie k

inductive ExitStep where
  | enter
  | stage (stage : Task.ExitStage)

def stagedWork (proc : LinuxUser.Process) (status : ExitStatus) : ExitStep → Task.ExitWork
  | .enter => ⟨proc.groupExit.getD status, .cleanup, none, none, false⟩
  | .stage stage => ⟨proc.groupExit.getD status, stage, none, none, true⟩

theorem ExitingAlone.start {k : KernelData} {tid : Tid} {task : Task} {proc : LinuxUser.Process}
    (h : ExitAlone k tid task proc) {entry : SyscallEntry} (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (status : ExitStatus) :
    ExitingAlone (startGroupExit k tid task proc status) tid (stagedWork proc status .enter) ∧
      (startGroupExit k tid task proc status).current = none := by
  obtain ⟨tasks, -, -, -, -, notifying, nested⟩ := startGroupExit_kept k tid task proc status entry phase quiet
  have lookup := startGroupExit_lookup k tid task proc status entry phase quiet h.group
  have kept : ∀ q p', (startGroupExit k tid task proc status).process? q = some p' →
      ∃ p, k.process? q = some p ∧ p'.parentThread = p.parentThread ∧
        p'.leaderExitStatus = p.leaderExitStatus := by
    intro q p' found
    rw [lookup] at found
    split at found
    · rename_i same
      subst q
      cases found
      exact ⟨proc, h.group, rfl, rfl⟩
    · exact ⟨p', found, rfl, rfl⟩
  refine ⟨⟨.inl rfl, notifying.trans h.notifying, ?_, rfl,
    childrenOf_nil h.children fun q p' found => ?_, noExternalZombie_of h.zombies kept⟩, rfl⟩
  · refine ⟨{ task with
      phase := .exiting (stagedWork proc status .enter), pendingSignals := [],
      rseq := none, rseqNotify := false },
      ?_, rfl, ?_, h.robust, ?_, ?_⟩
    · rw [startGroupExit_task k tid task proc status entry h.found phase quiet tid, ite_eq_left rfl]
      rfl
    · rw [tasks]
      exact aloneModify k tid task _ h.found h.alone
    · rcases h.namespaceReady with outside | ⟨safe, only⟩
      · exact .inl outside
      · exact .inr ⟨nested.trans safe, fun q different => by
          rw [lookup, ite_eq_right (Ne.symm different), only q different]⟩
    · refine ⟨{ proc with groupExit := some (proc.groupExit.getD status) }, ?_, h.modeled, rfl⟩
      rw [lookup, ite_eq_left rfl]
  · obtain ⟨p, hp, hparent, -⟩ := kept q p' found
    exact ⟨p, hp, hparent⟩

private theorem retargetSignals_lone {k : KernelData} {t : Tid} {task member : Task}
    (members : k.threadsInOrder task.process = [(t, member)]) (mask : BitVec 64) :
    k.retargetSignals t task mask = k := by
  unfold KernelData.retargetSignals
  split
  · rfl
  · dsimp only
    have empty : ((k.threadsInOrder task.process).dropWhile (fun p => p.1 != t) ++
        (k.threadsInOrder task.process).takeWhile (fun p => p.1 != t)).drop 1 = [] := by
      simp [members]
    erw [empty]
    rfl

theorem startGroupExit_user_trapped (k : KernelData) (t : Tid) (task : Task)
    (proc : LinuxUser.Process) (status : ExitStatus) (trap : Trap) (user : task.phase = .user) :
    startGroupExit k t {task with phase := .trapped trap} proc status =
      startGroupExit k t task proc status := by
  simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil,
    Exit.beginThread, Task.exitWork, user, Task.heldWait]
  rfl

theorem trappedGroup_tables {k : KernelData} {t : Tid} {task : Task} {proc : LinuxUser.Process}
    (located : k.task? t = some task) (alone : k.tasks.toList = [(t,task)])
    (group : k.process? task.process = some proc) {trap : Trap} (phase : task.phase = .trapped trap)
    (status : ExitStatus) :
    let next := startGroupExit k t task proc status
    let updated := { task with
      phase := .exiting (stagedWork proc status .enter), pendingSignals := [], rseq := none,
      rseqNotify := false }
    next.task? t = some updated ∧ next.tasks.toList = [(t,updated)] ∧
      next.spaces = k.spaces ∧ next.backing = k.backing ∧ next.notifyingChild = k.notifyingChild ∧
      next.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace ∧ next.namespaceReaper = k.namespaceReaper ∧
      ∀ q, next.process? q = if task.process = q then some {proc with groupExit := some (proc.groupExit.getD status)}
        else k.process? q := by
  intro next updated
  let work := stagedWork proc status .enter
  let prepared := {k with pendingExecs := k.pendingExecs.filter fun id _ =>
    !((k.task? id).any (fun (member : Task) => member.process == task.process))}
  let marked := prepared.modifyProcess task.process fun p =>
    {p with groupExit := some (proc.groupExit.getD status)}
  let modify := fun x : Task => {x with phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false}
  let exiting := marked.modifyTask t modify
  have members : marked.threadsInOrder task.process = [(t, task)] := by
    change ((k.tasks.toList.filter _).mergeSort _) = _
    simp [alone]
  have list : exiting.tasks.toList = [(t, modify task)] := aloneModify marked t task modify located alone
  have done : exiting.onlyLiveThread t task.process = true := by
    simp [KernelData.onlyLiveThread, list]
  have eqn : next = {exiting.modifyProcess task.process (fun p =>
      {p with groupExit := p.groupExit <|> some (proc.groupExit.getD status)}) with current := none} := by
    change {Exit.beginThread marked t task (proc.groupExit.getD status) false with current := none} = _
    simp only [Exit.beginThread, Task.exitWork, phase, retargetSignals_lone members, Task.heldWait,
      Option.isSome_none, Bool.false_eq_true, ite_false, Id.run, pure]
    change { (if !exiting.onlyLiveThread t task.process then exiting else _) with current := none } = _
    erw [done]
    rfl
  have lookup (q : ProcessId) : next.process? q =
      if task.process = q then some {proc with groupExit := some (proc.groupExit.getD status)}
      else k.process? q := by
    rw [eqn]
    change (exiting.modifyProcess _ _).process? q = _
    rw [process?_modify]
    change (if task.process = q then (marked.process? task.process).map _ else marked.process? q) = _
    simp only [marked, process?_modify]
    by_cases same : task.process = q
    · subst q
      simp [show prepared.process? task.process = some proc from group]
    · simp [same, prepared, KernelData.process?]
  have found : next.task? t = some (modify task) := by
    rw [eqn]
    change (marked.modifyTask t modify).task? t = _
    rw [task?_modifyTask, ite_eq_left rfl, show marked.task? t = some task from located]
    rfl
  exact ⟨found, by rw [eqn]; exact list, by rw [eqn]; rfl, by rw [eqn]; rfl,
    by rw [eqn]; rfl, by rw [eqn]; rfl, by rw [eqn]; rfl, lookup⟩

theorem ExitingAlone.trapped {k : KernelData} {t : Tid} {task : Task} {proc : LinuxUser.Process}
    (h : ExitAlone k t task proc) {trap : Trap} (phase : task.phase = .trapped trap)
    (status : ExitStatus) :
    let next := startGroupExit k t task proc status
    let work := stagedWork proc status .enter
    ExitingAlone next t work ∧ next.spaces = k.spaces ∧ next.backing = k.backing ∧
      next.task? t = some { task with
        phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false } := by
  intro next work
  let modify := fun x : Task => {x with phase := .exiting work, pendingSignals := [], rseq := none, rseqNotify := false}
  obtain ⟨found,list,spaces,backing,notifying,nested,_,lookup⟩ := trappedGroup_tables h.found h.alone h.group phase status
  have kept : ∀ q p', next.process? q = some p' → ∃ p, k.process? q = some p ∧
      p'.parentThread = p.parentThread ∧ p'.leaderExitStatus = p.leaderExitStatus := by
    intro q p' found
    rw [lookup] at found
    split at found
    · rename_i same
      subst q
      cases found
      exact ⟨proc, h.group, rfl, rfl⟩
    · exact ⟨p', found, rfl, rfl⟩
  refine ⟨⟨.inl rfl, notifying.trans h.notifying, ?_, rfl,
    childrenOf_nil h.children (fun q p' hp => ?_), noExternalZombie_of h.zombies kept⟩,
    spaces, backing, found⟩
  · refine ⟨modify task, found, rfl, list, h.robust, ?_,
      {proc with groupExit := some (proc.groupExit.getD status)}, ?_, h.modeled, rfl⟩
    · rcases h.namespaceReady with outside | ⟨safe, only⟩
      · exact .inl outside
      · exact .inr ⟨nested.trans safe, fun q different => by
          change next.process? q = none
          rw [lookup, ite_eq_right (Ne.symm different), only q different]⟩
    · change next.process? task.process = _
      rw [lookup, ite_eq_left rfl]
  · obtain ⟨p, hp, parent, _⟩ := kept q p' hp
    exact ⟨p, hp, parent⟩

theorem ExitingAlone.schedule {k : KernelData} {tid : Tid} {work : Task.ExitWork}
    (h : ExitingAlone k tid work) : ExitingAlone { k with current := some tid } tid work :=
  ⟨.inr rfl, h.notifying, h.task, h.store, h.children, h.zombies.of_processes rfl⟩

theorem ExitingAlone.finish {k : KernelData} {tid : Tid} {work work' : Task.ExitWork}
    (h : ExitingAlone k tid work) (next : nextExitWork work = some work') :
    ExitingAlone (exitStepKernel k tid work') tid work' ∧
      (exitStepKernel k tid work').current = none := by
  have same : work'.status = work.status ∧ work'.childTidStore = work.childTidStore := by
    unfold nextExitWork at next
    split at next
    · cases next
      exact ⟨rfl, rfl⟩
    · cases hs : nextExitStage work.stage <;> simp [hs] at next
      subst next
      exact ⟨rfl, rfl⟩
  obtain ⟨task, found, phase, alone, robust, namespaceReady, proc, group, modeled,
    status⟩ := h.task
  refine ⟨⟨.inl rfl, h.notifying, ⟨{ task with phase := .exiting work' }, ?_, rfl,
    aloneModify k tid task _ found alone, robust, namespaceReady, proc, group, modeled,
    by rw [same.1]; exact status⟩, same.2.trans h.store, h.children, h.zombies.of_processes rfl⟩,
    rfl⟩
  change (k.modifyTask tid _).task? tid = _
  rw [task?_modifyTask, ite_eq_left rfl, found]
  rfl

theorem ExitAlone.expired {k : KernelData} {tid : Tid} {task : Task} {proc : LinuxUser.Process}
    (h : ExitAlone k tid task proc) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    ExitAlone (expiredKernel k file state deadline time) tid task proc :=
  ⟨h.found, h.group, h.alone, h.robust, h.namespaceReady, h.children, h.modeled,
    h.notifying, h.zombies.of_processes rfl⟩

theorem ExitingAlone.expired {k : KernelData} {tid : Tid} {work : Task.ExitWork}
    (h : ExitingAlone k tid work) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    ExitingAlone (expiredKernel k file state deadline time) tid work :=
  ⟨h.current, h.notifying, h.task, h.store, h.children, h.zombies.of_processes rfl⟩

theorem ExitingAlone.gone {k : KernelData} {tid : Tid} {work : Task.ExitWork}
    (h : ExitingAlone k tid work) {t : Tid} (different : t ≠ tid) : k.task? t = none := by
  obtain ⟨task, -, -, alone, -⟩ := h.task
  cases other : k.task? t with
  | none => rfl
  | some task' => exact absurd (eq_of_task?_alone alone other) different

end Kernel

section Stages

private theorem runCleanupWithGrowths (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (cpu : CpuInfo) {growths : Option (List (AddressSpaceId × Nat))} (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entered : work.pfExiting = true) (robust : task.robustHead = 0)
    (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .release, answers, [], growths, cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, finishExitStage, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entered, Exit.cleanup, Exit.robustCleanup, robust,
    Exit.mmShared, alone, modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.run, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]

private theorem runEnter (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (cpu : CpuInfo) {growths : Option (List (AddressSpaceId × Nat))} (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entering : work.pfExiting = false)
    (status : ((k.process? task.process).bind (·.groupExit)).getD work.status = work.status) :
    (Exit.advance work).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨enterExit k tid work, answers, [], growths, cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, enterExit, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entering, status, modifyKernel, setKernel, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

private theorem runCleanup (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (cpu : CpuInfo) (current : k.current = some tid)
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entered : work.pfExiting = true) (robust : task.robustHead = 0) (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .release, answers, [], some [], cpu⟩) :=
  runCleanupWithGrowths k tid task work answers cpu current found phase stage child entered robust alone

private theorem runReleaseWithGrowths (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (cpu : CpuInfo) {growths : Option (List (AddressSpaceId × Nat))}
    (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work) (stage : work.stage = .release)
    (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .notify, answers, [], growths, cpu⟩) := by
  have list : (finishExitStage k tid work .notify).tasks.toList =
      [(tid, { task with phase := .exiting { work with stage := .notify } })] :=
    aloneModify k tid task _ found alone
  have released : (finishExitStage k tid work .notify).releaseDeparted [task] =
      .ok (finishExitStage k tid work .notify) :=
    releaseDeparted_terminal (by simp [list, Task.holdsResources, Task.exitWork])
  have outputs := setReleased_sameSockets ⟨k, answers, [], growths, cpu⟩
    (finishExitStage k tid work .notify) rfl
  simp only [exit_release_run k tid task work none answers [] growths cpu current found stage,
    released, outputs, Except.map] <;> rfl

private theorem runRelease (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (cpu : CpuInfo)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .notify, answers, [], some [], cpu⟩) :=
  runReleaseWithGrowths k tid task work answers cpu current found phase stage alone

theorem lastTask_notify (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) (located : k.task? t = some task) (alone : k.tasks.toList = [(t,task)])
    (phase : task.phase = .exiting (stagedWork proc status .enter)) (robust : task.robustHead = 0)
    (group : ((k.process? task.process).bind (·.groupExit)).getD (proc.groupExit.getD status) =
      proc.groupExit.getD status) :
    ∃ dst fin, dst.current = some t ∧ dst.task? t = some fin ∧ dst.tasks.toList = [(t,fin)] ∧
      fin.phase = .exiting (stagedWork proc status (.stage .notify)) ∧ fin.process = task.process ∧
      dst.processes = k.processes ∧ dst.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace ∧
      dst.namespaceReaper = k.namespaceReaper ∧
      (Exit.runStages t).run ⟨k,[],[],none,{}⟩ =
        ((Exit.advance (stagedWork proc status (.stage .notify))).run ⟨dst,[],[],none,{}⟩).map
          (fun result => ((),result.2)) := by
  let w₀ := stagedWork proc status .enter
  let w₁ := stagedWork proc status (.stage .cleanup)
  let w₂ := stagedWork proc status (.stage .release)
  let w₃ := stagedWork proc status (.stage .notify)
  let k₁ := enterExit {k with current := some t} t w₀
  let k₂ := finishExitStage {k₁ with current := some t} t w₁ .release
  let k₃ := finishExitStage {k₂ with current := some t} t w₂ .notify
  let at₁ := {task with phase := .exiting w₁}
  let at₂ := {task with phase := .exiting w₂}
  let at₃ := {task with phase := .exiting w₃}
  have f₁ : k₁.task? t = some at₁ := by
    change (({k with current := some t} : KernelData).modifyTask t _).task? t = _
    rw [task?_modifyTask, ite_eq_left rfl]; change (k.task? t).map _ = _; rw [located]; rfl
  have l₁ : k₁.tasks.toList = [(t,at₁)] := aloneModify _ t task _ located alone
  have f₂ : k₂.task? t = some at₂ := by
    rw [finishExitStage_task,ite_eq_left rfl]; change (k₁.task? t).map _ = _; rw [f₁]; rfl
  have l₂ : k₂.tasks.toList = [(t,at₂)] := aloneModify _ t at₁ _ f₁ l₁
  have f₃ : k₃.task? t = some at₃ := by
    rw [finishExitStage_task,ite_eq_left rfl]; change (k₂.task? t).map _ = _; rw [f₂]; rfl
  have l₃ : k₃.tasks.toList = [(t,at₃)] := aloneModify _ t at₂ _ f₂ l₂
  refine ⟨{k₃ with current := some t},at₃,rfl,f₃,l₃,rfl,rfl,rfl,rfl,rfl,?_⟩
  apply runStages_notify t k k₁ k₂ k₃ w₀ w₁ w₂ w₃ none [] none {}
  · simp [located,Task.exitWork,phase,w₀]
  · simp [f₁,Task.exitWork,at₁]
  · simp [f₂,Task.exitWork,at₂]
  · simp [f₃,Task.exitWork,at₃]
  · simp [w₀,stagedWork]
  · simp [w₁,stagedWork]
  · simp [w₁,stagedWork]
  · simp [w₂,stagedWork]
  · simp [w₃,stagedWork]
  · exact runEnter _ t task w₀ [] {} rfl located phase rfl rfl rfl group
  · exact runCleanupWithGrowths _ t at₁ w₁ [] {} rfl f₁ rfl rfl rfl rfl robust l₁
  · exact runReleaseWithGrowths _ t at₂ w₂ [] {} rfl f₂ rfl rfl l₂

private theorem retired_empty (k : KernelData) (tid : Tid) (task : Task)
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

private theorem retired_namespace (k : KernelData) (t : Tid) (pid : ProcessId) :
    let retired := retireExitTask k t pid
    retired.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace ∧ retired.namespaceReaper = k.namespaceReaper := by
  let key := fun (s : KernelData) => (s.hostFacts.nestedPidNamespace,s.namespaceReaper)
  have signal : key (k.retireSignalTarget pid t) = key k := by
    unfold KernelData.retireSignalTarget; split <;> rfl
  have leader (s : KernelData) : key (s.rememberLeader pid) = key s := by
    unfold KernelData.rememberLeader; split <;> rfl
  have kept : key (retireExitTask k t pid) = key k := by
    unfold retireExitTask
    split <;> first | exact (leader _).trans signal | exact signal
  exact ⟨congrArg Prod.fst kept,congrArg Prod.snd kept⟩

theorem notify_last_parent (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (work : Task.ExitWork) (current : k.current = some t) (found : k.task? t = some task)
    (alone : k.tasks.toList = [(t,task)]) (phase : task.phase = .exiting work) (stage : work.stage = .notify)
    (group : k.process? task.process = some proc) (committed : proc.groupExit = some work.status)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = k.namespaceReaper → ∀ pid child,
      k.process? pid = some child → pid ≠ task.process → child.exitStatus.isSome = true ∧ child.parentThread = some t) :
    ((lastExitParent task.process t k.namespaceReaper proc.parentThread).isSome = true → (Exit.advance work).run ⟨k,[],[],none,{}⟩ =
      .error (.gap "missing parent thread of an exiting process")) ∧
    (lastExitParent task.process t k.namespaceReaper proc.parentThread = none →
    ∃ dst : KernelData, (Exit.advance work).run ⟨k,[],[],none,{}⟩ =
        .ok (.exits,⟨dst,[],[.exit task.process work.status],none,{}⟩) ∧ dst.tasks.isEmpty = true) := by
  let retired := retireExitTask k t task.process
  let ctx : Context := ⟨k,[],[],none,{}⟩
  obtain ⟨ns,reaper⟩ := retired_namespace k t task.process
  have kept := ProcessesKept.retire k t task.process
  obtain ⟨update,frame,lookup⟩ := kept task.process
  let p := update proc
  have entry : retired.process? task.process = some p := by rw [lookup,group]; rfl
  obtain ⟨pp,_,pg,_⟩ := frame proc
  have noGlobal : task.process.requireNotGlobalInit retired.hostFacts.nestedPidNamespace = .ok () := ns ▸ ordinary
  obtain ⟨adopted,q,reparent,empty,foundP,ns',qg,qp⟩ := reparent_last_ordinary retired t task p ctx
    (retired_empty k t task found alone) entry noGlobal (by
      intro init leader pid q fq ne
      obtain ⟨old,fo,hp,_,hg,hl⟩ := kept.lookup _ _ fq
      obtain ⟨zombie,owner⟩ := children init (leader.trans reaper) _ _ fo ne
      exact ⟨by simpa only [Process.exitStatus,hg,hl] using zombie,hp.trans owner⟩)
  have gone : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans empty)
  have advance := runExitNotify_last k adopted t task q work [] none {} none current found phase
    stage reparent gone foundP (ns' ▸ noGlobal)
  have status : q.groupExit.getD work.status = work.status := by rw [show q.groupExit = some work.status from qg.trans (pg.trans committed)]; rfl
  simp only [status,ite_self] at advance
  rw [finishProcess_last adopted _ q _ _ foundP empty] at advance
  have parent : q.parentThread = lastExitParent task.process t k.namespaceReaper proc.parentThread := by
    simpa only [show p.parentThread = proc.parentThread from pp, show retired.namespaceReaper = k.namespaceReaper from reaper] using qp
  constructor
  · intro missing
    simpa only [parent,missing,↓reduceIte] using advance
  · intro noParent
    simp only [show q.parentThread = none from parent.trans noParent,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at advance
    refine ⟨_,advance,?_⟩
    split <;> exact empty

theorem fatal_last_parent (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) (trap : Trap) (found : k.task? t = some task)
    (alone : k.tasks.toList = [(t,task)]) (phase : task.phase = .trapped trap)
    (group : k.process? task.process = some proc) (robust : task.robustHead = 0)
    (clear : task.clearChildTid = 0)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = k.namespaceReaper → ∀ pid child,
      k.process? pid = some child → pid ≠ task.process →
        child.exitStatus.isSome = true ∧ child.parentThread = some t) :
    ((lastExitParent task.process t k.namespaceReaper proc.parentThread).isSome = true → runOutcome k [] (Exit.fatal task.process status) =
      .error (.gap "missing parent thread of an exiting process")) ∧
    (lastExitParent task.process t k.namespaceReaper proc.parentThread = none →
    ∃ dst : KernelData, runOutcome k [] (Exit.fatal task.process status) =
        .ok ⟨.exits,dst,[.exit task.process (proc.groupExit.getD status)]⟩ ∧ dst.tasks.isEmpty = true) := by
  let queued := startGroupExit k t task proc status
  let updated := { task with
    phase := .exiting (stagedWork proc status .enter), pendingSignals := [], rseq := none,
    rseqNotify := false }
  let marked := {proc with groupExit := some (proc.groupExit.getD status)}
  obtain ⟨f,l,_,_,_,ns,reaper,lookup⟩ := trappedGroup_tables found alone group phase status
  have pg : queued.process? updated.process = some marked := (lookup _).trans (ite_eq_left rfl)
  obtain ⟨notify,last,cur,entry,list,ph,pid,table,ns',reaper',stages⟩ :=
    lastTask_notify queued t updated proc status f l rfl robust (by rw [pg]; rfl)
  have orig : last.process = task.process := pid
  have nq (p : ProcessId) : notify.process? p = queued.process? p := by simp [KernelData.process?, table]
  have endGroup : notify.process? last.process = some marked := (nq _).trans (orig ▸ pg)
  have finished := notify_last_parent notify t last marked _ cur entry list ph rfl
    endGroup rfl (by rw [orig,ns']; exact ns ▸ ordinary) (by
      intro init owner id child hz ne
      rw [nq,lookup] at hz
      have other : task.process ≠ id := fun same => ne (same.symm.trans orig.symm)
      rw [ite_eq_right other] at hz
      exact children (orig.symm.trans init) (owner.trans (reaper'.trans reaper)) id child hz
        (fun eq => ne (eq.trans orig.symm)))
  have members : k.threadsInOrder task.process = [(t,task)] := by
    change ((k.tasks.toList.filter _).mergeSort _) = _
    simp [alone]
  have size : queued.tasks.size = 1 := by rw [←Std.TreeMap.length_toList,l]; rfl
  constructor
  · intro missing
    have stopped := finished.1 (by simpa only [orig,show notify.namespaceReaper = k.namespaceReaper from reaper'.trans reaper,show marked.parentThread = proc.parentThread from rfl] using missing)
    have ran := fatal_group_alone_stages k t task proc status trap group members phase robust clear ordinary size
    rw [stages,stopped] at ran
    simp only [runOutcome,ran]; rfl
  · intro noParent
    obtain ⟨dst,advance,gone⟩ := finished.2 (by simpa only [orig,show notify.namespaceReaper = k.namespaceReaper from reaper'.trans reaper,show marked.parentThread = proc.parentThread from rfl] using noParent)
    refine ⟨dst,fatal_group_alone_runs k t task proc status trap group members phase robust clear ordinary
      size dst _ ?_,gone⟩
    rw [stages,advance,orig]; rfl

theorem forcedFatal_last_namespace_gap (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) (trap : Trap) (found : k.task? t = some task)
    (alone : k.tasks.toList = [(t,task)]) (phase : task.phase = .trapped trap)
    (group : k.process? task.process = some proc) (robust : task.robustHead = 0)
    (clear : task.clearChildTid = 0) (init : task.process = .namespaceInit)
    (owner : t = k.namespaceReaper) (nested : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (other : ProcessId) (child : LinuxUser.Process) (different : other ≠ task.process)
    (present : k.process? other = some child)
    (remains : ¬(child.exitStatus.isSome = true ∧ child.parentThread = some t)) :
    runOutcome (k.clearUnkillable task.process) [] (Exit.fatal task.process status) =
      .error (.gap "PID namespace shutdown with remaining processes") := by
  let base := k.clearUnkillable task.process
  let reset := {proc with unkillableCleared := true}
  have b : base = k.modifyProcess task.process (fun p => {p with unkillableCleared := true}) := by
    simp [base, KernelData.clearUnkillable, init]
  have hgroup : base.process? task.process = some reset := by
    rw [b,process?_modify,ite_eq_left rfl,group]; rfl
  have hother : base.process? other = some child := by
    rw [b,process?_modify,ite_eq_right (Ne.symm different)]; exact present
  have hf : base.task? t = some task := b ▸ found
  have hl : base.tasks.toList = [(t,task)] := b ▸ alone
  let queued := startGroupExit base t task reset status
  let updated := { task with
    phase := .exiting (stagedWork reset status .enter), pendingSignals := [], rseq := none,
    rseqNotify := false }
  let marked := {reset with groupExit := some (reset.groupExit.getD status)}
  obtain ⟨f,l,_,_,_,ns,reaper,lookup⟩ := trappedGroup_tables hf hl hgroup phase status
  have pg : queued.process? updated.process = some marked := (lookup _).trans (ite_eq_left rfl)
  obtain ⟨notify,last,cur,entry,list,ph,pid,table,ns',reaper',stages⟩ :=
    lastTask_notify queued t updated reset status f l rfl robust (by rw [pg]; rfl)
  have orig : last.process = task.process := pid
  have nq : notify.process? other = some child := by
    change notify.processes.get? other = _
    rw [table]
    exact (lookup _).trans ((ite_eq_right (Ne.symm different)).trans hother)
  let retired := retireExitTask notify t last.process
  obtain ⟨retNs,retReaper⟩ := retired_namespace notify t last.process
  obtain ⟨update,frame,atRet⟩ := ProcessesKept.retire notify t last.process other
  have kept : retired.process? other = some (update child) := by rw [atRet,nq]; rfl
  obtain ⟨par,_,g,lstatus⟩ := frame child
  have baseNs : base.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace := b ▸ rfl
  have baseReaper : base.namespaceReaper = k.namespaceReaper := b ▸ rfl
  have noGlobal : last.process.requireNotGlobalInit retired.hostFacts.nestedPidNamespace = .ok () := by
    rw [orig,retNs,ns',ns,baseNs]; exact nested
  have stopped := runExitNotify_namespace_gap notify t last _ cur entry ph rfl (orig.trans init)
    (retired_empty notify t last entry list) (owner.trans (retReaper.trans (reaper'.trans (reaper.trans baseReaper))).symm)
    noGlobal other _ (orig ▸ different) kept (by simpa only [Process.exitStatus,g,lstatus,par] using remains)
  have members : base.threadsInOrder task.process = [(t,task)] := by
    change ((base.tasks.toList.filter _).mergeSort _) = _; simp [hl]
  have size : queued.tasks.size = 1 := by rw [←Std.TreeMap.length_toList,l]; rfl
  have ran := fatal_group_alone_stages base t task reset status trap hgroup members phase robust clear
    (baseNs ▸ nested) size
  rw [stages,stopped] at ran
  change runOutcome base [] (Exit.fatal task.process status) = _
  simp only [runOutcome,ran]; rfl

theorem fatal_last_ordinary (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) (trap : Trap) (found : k.task? t = some task)
    (alone : k.tasks.toList = [(t,task)]) (phase : task.phase = .trapped trap)
    (group : k.process? task.process = some proc) (robust : task.robustHead = 0)
    (clear : task.clearChildTid = 0) (parent : lastExitParent task.process t k.namespaceReaper proc.parentThread = none)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = k.namespaceReaper → ∀ pid child,
      k.process? pid = some child → pid ≠ task.process →
        child.exitStatus.isSome = true ∧ child.parentThread = some t) :
    ∃ dst : KernelData, runOutcome k [] (Exit.fatal task.process status) =
        .ok ⟨.exits,dst,[.exit task.process (proc.groupExit.getD status)]⟩ ∧ dst.tasks.isEmpty = true :=
  (fatal_last_parent k t task proc status trap found alone phase group robust clear
    ordinary children).2 parent

theorem forcedFatal_last (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) (trap : Trap) (found : k.task? t = some task)
    (alone : k.tasks.toList = [(t,task)]) (phase : task.phase = .trapped trap)
    (group : k.process? task.process = some proc) (robust : task.robustHead = 0)
    (clear : task.clearChildTid = 0) (parent : lastExitParent task.process t k.namespaceReaper proc.parentThread = none)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = k.namespaceReaper → ∀ pid child,
      k.process? pid = some child → pid ≠ task.process →
        child.exitStatus.isSome = true ∧ child.parentThread = some t) :
    ∃ dst : KernelData, runOutcome (k.clearUnkillable task.process) [] (Exit.fatal task.process status) =
        .ok ⟨.exits,dst,[.exit task.process (proc.groupExit.getD status)]⟩ ∧ dst.tasks.isEmpty = true := by
  simp only [KernelData.clearUnkillable]
  split
  · let reset := fun (p : LinuxUser.Process) => {p with unkillableCleared := true}
    let next := k.modifyProcess task.process reset
    have entry : next.process? task.process = some (reset proc) := by
      rw [process?_modify,ite_eq_left rfl,group]; rfl
    apply fatal_last_ordinary next t task (reset proc) status trap found alone phase entry robust clear parent ordinary
    intro init owner pid child lookup different
    rw [process?_modify,ite_eq_right (Ne.symm different)] at lookup
    exact children init owner _ _ lookup different
  · exact fatal_last_ordinary k t task proc status trap found alone phase group robust clear parent ordinary children

theorem forcedFatal_last_missing_parent (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) (trap : Trap) (found : k.task? t = some task)
    (alone : k.tasks.toList = [(t,task)]) (phase : task.phase = .trapped trap)
    (group : k.process? task.process = some proc) (robust : task.robustHead = 0)
    (clear : task.clearChildTid = 0) (missing : (lastExitParent task.process t k.namespaceReaper proc.parentThread).isSome = true)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = k.namespaceReaper → ∀ pid child,
      k.process? pid = some child → pid ≠ task.process →
        child.exitStatus.isSome = true ∧ child.parentThread = some t) :
    runOutcome (k.clearUnkillable task.process) [] (Exit.fatal task.process status) =
      .error (.gap "missing parent thread of an exiting process") := by
  simp only [KernelData.clearUnkillable]
  split
  · let reset := fun (p : LinuxUser.Process) => {p with unkillableCleared := true}
    let next := k.modifyProcess task.process reset
    have entry : next.process? task.process = some (reset proc) := by
      rw [process?_modify,ite_eq_left rfl,group]; rfl
    apply (fatal_last_parent next t task (reset proc) status trap found alone phase entry robust clear ordinary ?_).1 missing
    intro init owner pid child lookup different
    rw [process?_modify,ite_eq_right (Ne.symm different)] at lookup
    exact children init owner _ _ lookup different
  · exact (fatal_last_parent k t task proc status trap found alone phase group robust clear ordinary children).1 missing

private theorem runAdvance_extra (k next : KernelData) (cpu : CpuInfo) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (events : List Event) (answers : List Answer)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work)
    (ran : (Exit.advance work).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.exits, ⟨next, answers, events, some [], cpu⟩)) (nonempty : answers ≠ []) :
    runOutcome k answers (advanceExit work) cpu = .error (.input .extra) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  have grown : (advanceExit work).run ⟨k, answers, [], none, cpu⟩ =
      .ok (.exits, ⟨next, answers, events, none, cpu⟩) := by
    unfold advanceExit
    apply growingStacks_run_ok _ _ ⟨next, answers, events, some [], cpu⟩
    exact ran
  simp only [runOutcome, grown]
  cases answers with
  | nil => exact absurd rfl nonempty
  | cons _ _ => rfl

private theorem engine_exit_stage_input (s : KernelState) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (err : ReplyError)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo Machine.Profile.platform) =
      .error (.input err)) :
    Engine.step Machine.Profile.platform s (.reply answers) = .reject := by
  obtain ⟨ref, htaskRef, saved⟩ := taskAt?_of_task? found
  have noPending : s.external.pendingSyscall? tid = none := by
    simp [KernelData.pendingSyscall?, htaskRef, saved, phase, Task.Phase.syscallEntry?]
  simp [Engine.step, current, noPending, found, phase, ran, Step.Result.ofStop]

private theorem ExitingAlone.retired {k : KernelData} {tid : Tid} {work : Task.ExitWork}
    (h : ExitingAlone k tid work) {task : Task} (found : k.task? tid = some task) :
    ExitNamespaceReady (retireExitTask k tid task.process) task.process ∧
      (retireExitTask k tid task.process).childrenOf tid = [] ∧
      (retireExitTask k tid task.process).tasks.toList = [] ∧
      ∃ proc, (retireExitTask k tid task.process).process? task.process = some proc ∧
        proc.parentThread = none ∧
        proc.groupExit = some work.status := by
  obtain ⟨task', found', -, alone, -, ready, proc, group, modeled, status⟩ := h.task
  rw [found] at found'
  cases found'
  have kept := ProcessesKept.retire k tid task.process
  refine ⟨?_, childrenOf_nil h.children fun q p' found => ?_, retired_empty k tid task found alone, ?_⟩
  · rcases ready with outside | ⟨nested, only⟩
    · exact .inl outside
    · exact .inr ⟨(retireExitTask_nested _ _ _).trans nested, fun q different => by
        obtain ⟨g, _, get⟩ := kept q
        rw [get, only _ different]; rfl⟩
  · obtain ⟨p, hp, hkept⟩ := kept.lookup q p' found
    exact ⟨p, hp, hkept.1⟩
  · obtain ⟨f, hf, hq⟩ := kept task.process
    rw [group, Option.map_some] at hq
    obtain ⟨a, b, c, -⟩ := hf proc
    exact ⟨f proc, hq, a.trans modeled, c.trans status⟩

private theorem ExitingAlone.runStages {k : KernelData} {t : Tid} {initial : Task.ExitWork}
    (queued : ExitingAlone k t initial) (stage : initial.stage = .cleanup)
    (entering : initial.pfExiting = false) {original : Task} (located : k.task? t = some original) :
    ∃ final : KernelData,
      (Exit.runStages t).run ⟨k, [], [], none, {}⟩ =
        .ok ((), ⟨final, [], [.exit original.process initial.status], none, {}⟩) ∧
      ∀ u, final.task? u = none := by
  let work := {initial with pfExiting := true}
  let entered := enterExit {k with current := some t} t initial
  let task := {original with phase := .exiting work}
  have h : ExitingAlone entered t work :=
    (queued.schedule.finish (work' := work) (by simp [nextExitWork, stage, entering, work])).1
  have found : entered.task? t = some task := by
    change (({k with current := some t} : KernelData).modifyTask t _).task? t = _
    rw [task?_modifyTask, ite_eq_left rfl]
    change (k.task? t).map _ = _
    rw [located]; rfl
  let k₂ := finishExitStage {entered with current := some t} t work .release
  let w₂ := {work with stage := .release}
  let k₃ := finishExitStage {k₂ with current := some t} t w₂ .notify
  obtain ⟨task₁, f₁, ph₁, l₁, robust, _⟩ := h.task
  have sameTask : task₁ = task := Option.some.inj (f₁.symm.trans found)
  subst task₁
  have h₂ : ExitingAlone k₂ t w₂ :=
    (h.schedule.finish (work' := w₂) (by simp [nextExitWork, work, stage, nextExitStage, w₂])).1
  have h₃ := (h₂.schedule.finish (work' := {w₂ with stage := .notify}) rfl).1
  obtain ⟨task₂, f₂, ph₂, l₂, _⟩ := h₂.task
  obtain ⟨task₃, f₃, ph₃, _⟩ := h₃.task
  change k₃.task? t = some task₃ at f₃
  have pid : task₃.process = task.process := by
    have k₃p := finishExitStage_taskProcess {k₂ with current := some t} t w₂ .notify
    have k₂p := finishExitStage_taskProcess {entered with current := some t} t work .release
    change (k₃.task? t).map _ = (k₂.task? t).map _ at k₃p
    change (k₂.task? t).map _ = (entered.task? t).map _ at k₂p
    exact Option.some.inj (by simpa only [f₃, found, Option.map_some] using k₃p.trans k₂p)
  have f₃' : ({k₃ with current := some t} : KernelData).task? t = some task₃ := f₃
  obtain ⟨ready, noChildren, noTasks, proc, group, modeled, committed⟩ := h₃.schedule.retired f₃'
  let retired := retireExitTask {k₃ with current := some t} t task₃.process
  let final := finishLoneExit retired task₃.process work.status work.status
  change proc.groupExit = some work.status at committed
  change retired.tasks.toList = [] at noTasks
  have publish : retired.finishProcess task₃.process (proc.groupExit.getD work.status)
      (if t == task₃.process.leaderTid then work.status else proc.groupExit.getD work.status) =
      .ok (final, [.exit task₃.process work.status]) := by
    rw [committed]
    simp only [Option.getD_some, ite_self]
    exact finishProcess_lone _ _ _ _ _ group modeled noTasks
  refine ⟨final, ?_, ?_⟩
  · change (Exit.runStages t).run _ = .ok ((), ⟨final, [], [.exit task.process work.status], none, {}⟩)
    rw [← pid]
    obtain ⟨first, ff, phase, _, _, _, parent, initialGroup, _, status⟩ := queued.task
    rw [located] at ff
    cases ff
    apply runStages_four t k entered k₂ k₃ final initial work w₂ {work with stage := .notify}
    · simp [located, Task.exitWork, phase]
    · simp [found, Task.exitWork, ph₁]
    · simp [f₂, Task.exitWork, ph₂]
    · simp [show k₃.task? t = some task₃ from f₃, Task.exitWork, ph₃, w₂]
    · simp [entering]
    · simp [work, queued.store]
    · simp [work, stage]
    · simp [w₂]
    · rfl
    · apply runEnter ({k with current := some t} : KernelData) t original initial [] {} rfl located phase stage queued.store entering
      change ((k.process? original.process).bind _).getD _ = _
      rw [initialGroup]; simp [status]
    · exact runCleanupWithGrowths _ t task work [] {} rfl found ph₁ stage h.store rfl robust l₁
    · exact runReleaseWithGrowths _ t task₂ w₂ [] {} rfl f₂ ph₂ rfl l₂
    · exact exit_notify_run _ t task₃ proc {work with stage := .notify} none [] {} rfl f₃' ph₃
        rfl ready noChildren noTasks group final _ publish _
  · intro u
    cases located : final.task? u with
    | none => rfl
    | some other =>
      have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr located
      change (u, other) ∈ retired.tasks.toList at hm
      simp only [noTasks, List.not_mem_nil] at hm

theorem ExitAlone.fatal_retired {k : KernelData} {t : Tid} {task : Task} {proc : LinuxUser.Process}
    (h : ExitAlone k t task proc) {trap : Trap} (phase : task.phase = .trapped trap)
    (clear : task.clearChildTid = 0) (status : ExitStatus) :
    ∃ final : KernelData, runOutcome k [] (Exit.fatal task.process status) =
      .ok ⟨.exits, final, [.exit task.process (proc.groupExit.getD status)]⟩ ∧
      ∀ u, final.task? u = none := by
  obtain ⟨exiting, _, _, found⟩ := ExitingAlone.trapped h phase status
  obtain ⟨final, stages, gone⟩ := exiting.runStages rfl rfl found
  obtain ⟨_, _, _, list, _⟩ := exiting.task
  have members : k.threadsInOrder task.process = [(t,task)] := by
    change ((k.tasks.toList.filter _).mergeSort _) = _
    simp [h.alone]
  exact ⟨final, fatal_group_alone_runs k t task proc status trap h.group members phase h.robust
    clear h.namespaceReady.notGlobal (by rw [← Std.TreeMap.length_toList, list]; rfl) final _ stages, gone⟩

theorem ExitingAlone.reply_extra {s : KernelState} {tid : Tid} {work : Task.ExitWork}
    (h : ExitingAlone s.external tid work) (current : s.external.current = some tid)
    {answers : List Answer} (nonempty : answers ≠ []) :
    Engine.step Machine.Profile.platform s (.reply answers) = .reject := by
  obtain ⟨task, found, phase, alone, robust, _, proc, group, -, status⟩ := h.task
  apply engine_exit_stage_input s tid task work answers .extra current found phase
  cases stage : work.stage with
  | cleanup =>
    cases entered : work.pfExiting with
    | false =>
      exact runAdvance_extra _ _ _ tid task work [] answers current found phase
        (runEnter _ tid task work answers _ current found phase stage h.store entered
          (by simp [group, status])) nonempty
    | true =>
      exact runAdvance_extra _ _ _ tid task work [] answers current found phase
        (runCleanup _ tid task work answers _ current found phase stage h.store entered robust
          alone) nonempty
  | release =>
    exact runAdvance_extra _ _ _ tid task work [] answers current found phase
      (runRelease _ tid task work answers _ current found phase stage alone) nonempty
  | notify =>
    obtain ⟨ready, noChildren, noTasks, proc, group, modeled, -⟩ := h.retired found
    have publish := finishProcess_lone _ task.process proc (proc.groupExit.getD work.status)
      (if tid == task.process.leaderTid then work.status else proc.groupExit.getD work.status)
      group modeled noTasks
    exact runAdvance_extra _ _ _ tid task work _ answers current found phase
      (exit_notify_run _ tid task proc work none answers _ current found phase stage ready noChildren
        noTasks group _ _ publish) nonempty

end Stages

section VM

theorem advancesFrom_cons {Decision Event : Type} {L : DecisionSemantics Decision Event}
    {stop : List Event → Bool} {productive : Decision → Bool} {Allowed : Decision → Prop}
    {x y : L.State} {d : Decision} {events : List Event} (allowed : Allowed d)
    (stepped : L.step x d = .next y events) (going : stop events = false)
    (rest : L.AdvancesFrom stop productive Allowed y) : L.AdvancesFrom stop productive Allowed x := by
  obtain ⟨decisions, hall, hend⟩ := rest
  refine ⟨d :: decisions, ?_, ?_⟩
  · intro d' member
    rcases List.mem_cons.mp member with rfl | member
    · exact allowed
    · exact hall d' member
  · rw [DecisionSemantics.trace_cons_next stepped going]
    rcases hend with stopped | ⟨exhausted, count⟩
    · exact .inl stopped
    · refine .inr ⟨exhausted, ?_⟩
      rw [countOf_cons]
      omega

private theorem engine_schedule_exiting_current {s : KernelState} {t : Tid} {task : Task}
    {work : Task.ExitWork} (hcurrent : s.external.current = some t)
    (htask : s.external.task? t = some task) (hphase : task.phase = .exiting work) :
    Engine.step Machine.Profile.platform s (.schedule t) = .next s [] := by
  obtain ⟨ref, href, hrefTask⟩ := taskAt?_of_task? htask
  simp only [Engine.step, Engine.schedule, href, hcurrent, Option.isNone_some, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hrefTask]
  simp [hphase, Id.run]
  rfl

private theorem engine_run_idle {s : KernelState} (inputs : StepInputs)
    (hcurrent : s.external.current = none) :
    Engine.step Machine.Profile.platform s (.run inputs) = .reject := by
  simp [Engine.step, hcurrent]

private theorem engine_reply_idle {s : KernelState} (answers : List Answer)
    (hcurrent : s.external.current = none) (hnotify : s.external.notifyingChild = none) :
    Engine.step Machine.Profile.platform s (.reply answers) = .reject := by
  simp [Engine.step, hcurrent, hnotify]

private theorem engine_run_exiting {s : KernelState} {t : Tid} {task : Task}
    {work : Task.ExitWork} (inputs : StepInputs) (hcurrent : s.external.current = some t)
    (htask : s.external.task? t = some task) (hphase : task.phase = .exiting work) :
    Engine.step Machine.Profile.platform s (.run inputs) = .reject := by
  obtain ⟨ref, href, hrefTask⟩ := taskAt?_of_task? htask
  have hnone : s.external.userExecution? t = none := by
    simp [KernelData.userExecution?, href, hrefTask, hphase, Task.Phase.isUser]
  simp [Engine.step, hcurrent, hnone]

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}

private theorem Agrees.exitingStep {x : State img} (agreement : Agrees L x) {d : Decision}
    {tid : Tid} {task task' : Task} {work' : Task.ExitWork} {r : Resume KernelData}
    {next : KernelData} {events : List Event}
    (decision : d = .schedule tid ∨ ∃ answers, d = .reply answers)
    (engine : Engine.step Machine.Profile.platform x.machine d =
      .next { x.machine with external := next } events)
    (found : x.machine.external.task? tid = some task)
    (alone : x.machine.external.tasks.toList = [(tid, task)])
    (position : x.positions tid = some (.kernel r)) (found' : next.task? tid = some task')
    (phase' : task'.phase = .exiting work') (space : task'.space = task.space)
    (gone : ∀ t, t ≠ tid → next.task? t = none) (spaces : next.spaces = x.machine.external.spaces)
    (backing : next.backing = x.machine.external.backing) :
    step img K x d = .next ⟨{ x.machine with external := next }, x.positions⟩ events := by
  have lifted (other : Tid) (pos : Position img) (present : x.positions other = some pos) :
      other = tid := by
    have agrees := agreement.tasks other pos present
    cases pos with
    | user thread =>
      obtain ⟨task'', _, found'', _⟩ := agrees
      exact eq_of_task?_alone alone found''
    | kernel resume =>
      obtain ⟨task'', found'', _⟩ := agrees
      exact eq_of_task?_alone alone found''
  have own : ownPositions img x d { x.machine with external := next } = some x.positions := by
    rcases decision with rfl | ⟨answers, rfl⟩
    · rfl
    · simp only [ownPositions, Option.some.injEq]
      funext other
      unfold born
      cases present : x.positions other with
      | some pos => rfl
      | none =>
        have different : other ≠ tid := fun same => by
          rw [same, position] at present
          cases present
        change (if (x.machine.external.task? other).isNone && (next.task? other).isSome then _
          else _) = _
        rw [gone other different]
        simp
  have settles (other : Tid) :
      settleTask img K x.machine.external { x.machine with external := next } other
        (x.positions other) = some (x.positions other) := by
    cases present : x.positions other with
    | none => rfl
    | some pos =>
      have same := lifted other pos present
      subst other
      rw [position] at present
      cases present
      exact settleTask_kernel found' (by simp [userContext?, phase'])
  have machine : MachineOk img { x.machine with external := next } x.positions := by
    intro any
    obtain ⟨⟨sid, ⟨space₀, mapped, code⟩, shared⟩, cpu, configured⟩ := agreement.machine any
    refine ⟨⟨sid, ⟨space₀, ?_, ?_⟩, ?_⟩, cpu.external next, configured.external next⟩
    · change next.spaces.get? sid = some space₀
      rw [spaces]
      exact mapped
    · change ∀ x ∈ img.code, _
      rw [backing]
      exact code
    · intro other pos present
      have same := lifted other pos present
      subst other
      obtain ⟨original, saved, same⟩ := shared tid pos present
      rw [found] at saved
      cases saved
      exact ⟨task', found', space.trans same⟩
  simp only [step, engine, nextPositions, own, Option.bind_some, settle_eq settles machine]

structure ExitStaged (x : State img) (tid : Tid) (work : Task.ExitWork) : Prop where
  kernel : ExitingAlone x.machine.external tid work
  position : ∃ r, x.positions tid = some (.kernel r)

variable {tid : Tid} {work : Task.ExitWork}

theorem ExitStaged.start {z : State img} {k : KernelData} {task : Task} {proc : LinuxUser.Process}
    {status : ExitStatus} {entry : SyscallEntry} (h : ExitAlone k tid task proc)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (hz : z.machine.external = startGroupExit k tid task proc status)
    (position : ∃ r, z.positions tid = some (.kernel r)) :
    ExitStaged z tid (stagedWork proc status .enter) ∧ z.machine.external.current = none := by
  obtain ⟨staged, idle⟩ := ExitingAlone.start h phase quiet status
  rw [← hz] at staged idle
  exact ⟨⟨staged, position⟩, idle⟩

theorem Agrees.reply_exitGroup_staged {x : State img} (ha : Agrees L x) {task : Task}
    {proc : LinuxUser.Process} {entry : SyscallEntry} {r : Resume KernelData}
    (h : ExitAlone x.machine.external tid task proc)
    (current : x.machine.external.current = some tid) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (filters : task.seccompFilters = [])
    (number : Engine.syscallNumber entry.context = ExitGroup.number)
    (position : x.positions tid = some (.kernel r)) :
    let status :=
      ExitStatus.exited (((Engine.syscallArguments entry.context).arg1.setWidth 32).setWidth 8).toNat
    ∃ y, (linuxUserVM img K).step x (.reply [.yield]) = .next y [] ∧ y.positions = x.positions ∧
      y.machine.external = startGroupExit x.machine.external tid task proc status ∧
      ExitStaged y tid (stagedWork proc status .enter) := by
  intro status
  let y : State img :=
    ⟨{ x.machine with external := startGroupExit x.machine.external tid task proc status },
      x.positions⟩
  obtain ⟨hstep, -⟩ := ha.reply_exitGroup tid task proc entry r current h.found phase quiet filters
    h.group h.alone number position h.namespaceReady.notGlobal
  exact ⟨y, hstep, rfl, rfl, (ExitStaged.start (z := y) h phase quiet rfl ⟨r, position⟩).1⟩

theorem ExitStaged.schedule {x : State img} (ha : Agrees L x) (h : ExitStaged x tid work)
    (idle : x.machine.external.current = none) :
    ∃ y, (linuxUserVM img K).step x (.schedule tid) = .next y [] ∧ y.positions = x.positions ∧
      y.machine.external = { x.machine.external with current := some tid } ∧
      ExitStaged y tid work := by
  obtain ⟨task, found, phase, alone, -⟩ := h.kernel.task
  obtain ⟨r, position⟩ := h.position
  have engine := engine_schedule_exiting x.machine tid task work idle h.kernel.notifying found phase
  have vm := Agrees.exitingStep ha (.inl rfl) engine found alone position found phase rfl
    (fun t different => h.kernel.gone different) rfl rfl
  exact ⟨_, vm, rfl, rfl, h.kernel.schedule, h.position⟩

theorem ExitStaged.schedule_current {x : State img} (ha : Agrees L x) (h : ExitStaged x tid work)
    (current : x.machine.external.current = some tid) :
    (linuxUserVM img K).step x (.schedule tid) = .next x [] := by
  obtain ⟨task, found, phase, alone, -⟩ := h.kernel.task
  obtain ⟨r, position⟩ := h.position
  have engine := engine_schedule_exiting_current current found phase
  exact Agrees.exitingStep ha (.inl rfl) engine found alone position found phase rfl
    (fun t different => h.kernel.gone different) rfl rfl

theorem ExitStaged.reply_nil {x : State img} (ha : Agrees L x) (h : ExitStaged x tid work)
    (current : x.machine.external.current = some tid) :
    (∃ work', nextExitWork work = some work' ∧ ∃ y,
        (linuxUserVM img K).step x (.reply []) = .next y [] ∧ y.positions = x.positions ∧
        y.machine.external = exitStepKernel x.machine.external tid work' ∧
        ExitStaged y tid work') ∨
      (work.stage = .notify ∧ ∃ task y, x.machine.external.task? tid = some task ∧
        (linuxUserVM img K).step x (.reply []) = .next y [.exit task.process work.status] ∧
        (∀ t, y.positions t = none) ∧
        y.machine.external = finishLoneExit (retireExitTask x.machine.external tid task.process)
          task.process work.status work.status) := by
  obtain ⟨task, found, phase, alone, robust, _, proc₀, group₀, -, status₀⟩ :=
    h.kernel.task
  obtain ⟨r, position⟩ := h.position
  have staged (work' : Task.ExitWork) (next : nextExitWork work = some work')
      (ran : runOutcome x.machine.external [] (advanceExit work)
        (Engine.cpuInfo Machine.Profile.platform) =
        .ok ⟨.exits, exitStepKernel x.machine.external tid work', []⟩) :
      ∃ work', nextExitWork work = some work' ∧ ∃ y,
        (linuxUserVM img K).step x (.reply []) = .next y [] ∧ y.positions = x.positions ∧
        y.machine.external = exitStepKernel x.machine.external tid work' ∧
        ExitStaged y tid work' := by
    have found' : (exitStepKernel x.machine.external tid work').task? tid =
        some { task with phase := .exiting work' } := by
      change (x.machine.external.modifyTask tid _).task? tid = _
      rw [task?_modifyTask, ite_eq_left rfl, found]
      rfl
    have engine := engine_exit_stage x.machine tid task work
      ⟨.exits, exitStepKernel x.machine.external tid work', []⟩ [] current found phase ran
      rfl rfl (by rw [found']; rfl) (areasKept_of_memory rfl rfl)
    have vm := Agrees.exitingStep ha (.inr ⟨[], rfl⟩) engine found alone position found' rfl rfl
      (fun t different => by
        change (x.machine.external.modifyTask tid _).task? t = _
        rw [task?_modifyTask, ite_eq_right (Ne.symm different)]
        exact h.kernel.gone different) rfl rfl
    exact ⟨work', next, _, vm, rfl, rfl, (h.kernel.finish next).1, h.position⟩
  cases stage : work.stage with
  | cleanup =>
    cases entered : work.pfExiting with
    | false =>
      exact .inl (staged _ (by simp [nextExitWork, stage, entered])
        (exit_enter_alone _ tid task work _ current found phase stage h.kernel.store entered
          (by simp [group₀, status₀])))
    | true =>
      exact .inl (staged _ (by simp [nextExitWork, nextExitStage, stage, entered])
        (exit_cleanup_alone _ tid task work _ current found phase stage h.kernel.store entered
          robust alone))
  | release =>
    exact .inl (staged _ (by simp [nextExitWork, nextExitStage, stage])
      (exit_release_alone _ tid task work _ current found phase stage alone))
  | notify =>
    obtain ⟨ready, noChildren, -, proc, group, modeled, status⟩ := h.kernel.retired found
    obtain ⟨vm, -⟩ := Agrees.reply_exitGroup_notify (L := L) tid task proc work current found phase
      stage alone ready noChildren group modeled
    simp only [status, Option.getD_some, ite_self] at vm
    exact .inr ⟨rfl, task, _, found, vm, fun _ => rfl, rfl⟩

theorem ExitStaged.reply {x : State img} (ha : Agrees L x) (h : ExitStaged x tid work)
    (current : x.machine.external.current = some tid) (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      (answers = [] ∧ ∃ work', nextExitWork work = some work' ∧ ∃ y,
        (linuxUserVM img K).step x (.reply answers) = .next y [] ∧ y.positions = x.positions ∧
        y.machine.external = exitStepKernel x.machine.external tid work' ∧
        ExitStaged y tid work') ∨
      (answers = [] ∧ work.stage = .notify ∧ ∃ task y, x.machine.external.task? tid = some task ∧
        (linuxUserVM img K).step x (.reply answers) = .next y [.exit task.process work.status] ∧
        (∀ t, y.positions t = none) ∧
        y.machine.external = finishLoneExit (retireExitTask x.machine.external tid task.process)
          task.process work.status work.status) := by
  cases answers with
  | cons answer rest => exact .inl (vm_reject (h.kernel.reply_extra current (by simp)))
  | nil =>
    rcases h.reply_nil ha current with staged | notify
    · exact .inr (.inl ⟨rfl, staged⟩)
    · exact .inr (.inr ⟨rfl, notify⟩)

theorem ExitStaged.every {x : State img} (ha : Agrees L x) (h : ExitStaged x tid work)
    (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule tid ∧ (linuxUserVM img K).step x d = .next x []) ∨
      (d = .schedule tid ∧ x.machine.external.current = none ∧ ∃ y,
        (linuxUserVM img K).step x d = .next y [] ∧ y.positions = x.positions ∧
        y.machine.external = { x.machine.external with current := some tid } ∧
        ExitStaged y tid work) ∨
      (d = .reply [] ∧ x.machine.external.current = some tid ∧ ∃ work',
        nextExitWork work = some work' ∧ ∃ y,
        (linuxUserVM img K).step x d = .next y [] ∧ y.positions = x.positions ∧
        y.machine.external = exitStepKernel x.machine.external tid work' ∧
        ExitStaged y tid work') ∨
      (d = .reply [] ∧ x.machine.external.current = some tid ∧ work.stage = .notify ∧
        ∃ task y, x.machine.external.task? tid = some task ∧
        (linuxUserVM img K).step x d = .next y [.exit task.process work.status] ∧
        (∀ t, y.positions t = none) ∧
        y.machine.external = finishLoneExit (retireExitTask x.machine.external tid task.process)
          task.process work.status work.status) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) := by
  obtain ⟨task, found, phase, alone, -⟩ := h.kernel.task
  cases d with
  | schedule u =>
    by_cases hu : u = tid
    · subst hu
      rcases h.kernel.current with idle | current
      · exact .inr (.inr (.inl ⟨rfl, idle, h.schedule ha idle⟩))
      · exact .inr (.inl ⟨rfl, h.schedule_current ha current⟩)
    · refine .inl (vm_reject (engine_schedule_absent ?_))
      cases other : x.machine.external.task? u with
      | none => rfl
      | some task' => exact absurd (eq_of_task?_alone alone other) hu
  | run inputs =>
    rcases h.kernel.current with idle | current
    · exact .inl (vm_reject (engine_run_idle inputs idle))
    · exact .inl (vm_reject (engine_run_exiting inputs current found phase))
  | reply answers =>
    rcases h.kernel.current with idle | current
    · exact .inl (vm_reject (engine_reply_idle answers idle h.kernel.notifying))
    · rcases h.reply ha current answers with rejected | ⟨rfl, staged⟩ | ⟨rfl, notify⟩
      · exact .inl rejected
      · exact .inr (.inr (.inr (.inl ⟨rfl, current, staged⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, current, notify⟩))))
  | resume u answers =>
    refine .inl (vm_reject (engine_resume_notBlocked u answers ?_))
    intro task' found' entry wait blocked
    obtain rfl := eq_of_task?_alone alone found'
    rw [found] at found'
    cases found'
    rw [phase] at blocked
    exact nomatch blocked
  | trigger file answers =>
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨file, answers, rfl, fun _ _ hstep => ha.trigger hstep⟩)))))
  | network id event =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨id, event, rfl, fun _ _ hstep =>
      ha.network hstep⟩))))))
  | externalPipeEnd id =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨id, rfl, fun _ _ =>
      externalPipeEnd_ne_next⟩))))))
  | reapExternal pid =>
    exact .inl (vm_reject (engine_reap_noExternalZombie pid h.kernel.zombies))

theorem ExitStaged.advances {x : State img} (ha : Agrees L x) (h : ExitStaged x tid work)
    {Allowed : Decision → Prop} (hschedule : Allowed (.schedule tid))
    (hreply : Allowed (.reply [])) :
    (linuxUserVM img K).AdvancesFrom exitStops productive Allowed x := by
  have current {y : State img} (hay : Agrees L y) (hy : ExitStaged y tid work)
      (selected : y.machine.external.current = some tid) :
      (linuxUserVM img K).AdvancesFrom exitStops productive Allowed y := by
    rcases hy.reply_nil hay selected with ⟨stage, -, z, hz, -⟩ | ⟨-, task, z, -, hz, -⟩
    · exact DecisionSemantics.advancesFrom_step _ _ _ hreply hz (.inl rfl)
    · exact DecisionSemantics.advancesFrom_step _ _ _ hreply hz (.inr rfl)
  rcases h.kernel.current with idle | selected
  · obtain ⟨y, hy, -, hk, staged⟩ := h.schedule ha idle
    exact advancesFrom_cons hschedule hy rfl
      (current (ha.schedule hy) staged (by rw [hk]))
  · exact current ha h selected

theorem ExitStaged.expired {x : State img} (h : ExitStaged x tid work) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    ExitStaged (expiredState x file state deadline time) tid work := by
  obtain ⟨r, position⟩ := h.position
  exact ⟨h.kernel.expired file state deadline time, r,
    by simp only [expiredState, refreshAll, position, Option.map_some, Position.refresh_kernel]⟩

end VM

section From

def nextExitStep : ExitStep → Option ExitStep
  | .enter => some (.stage .cleanup)
  | .stage stage => (nextExitStage stage).map .stage

theorem nextExitWork_stagedWork (proc : LinuxUser.Process) (status : ExitStatus) (step : ExitStep) :
    nextExitWork (stagedWork proc status step) = (nextExitStep step).map (stagedWork proc status) := by
  rcases step with _ | (_ | _ | _) <;> rfl

theorem exitStagesLeft_nextStep {proc : LinuxUser.Process} {status : ExitStatus}
    {step step' : ExitStep} (h : nextExitStep step = some step') :
    exitStagesLeft (stagedWork proc status step') + 1 = exitStagesLeft (stagedWork proc status step) :=
  exitStagesLeft_next (by rw [nextExitWork_stagedWork, h]; rfl)

def stagedKernel (k : KernelData) (tid : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) : ExitStep → KernelData
  | .enter => startGroupExit k tid task proc status
  | .stage .cleanup =>
    exitStepKernel { startGroupExit k tid task proc status with current := some tid } tid
      (stagedWork proc status (.stage .cleanup))
  | .stage .release =>
    exitStepKernel { exitStepKernel { startGroupExit k tid task proc status with
        current := some tid } tid (stagedWork proc status (.stage .cleanup)) with
        current := some tid } tid (stagedWork proc status (.stage .release))
  | .stage .notify =>
    exitStepKernel { exitStepKernel { exitStepKernel { startGroupExit k tid task proc status with
        current := some tid } tid (stagedWork proc status (.stage .cleanup)) with
        current := some tid } tid (stagedWork proc status (.stage .release)) with
        current := some tid } tid (stagedWork proc status (.stage .notify))

variable {k : KernelData} {tid : Tid} {task : Task} {proc : LinuxUser.Process}
  {status : ExitStatus}

theorem exitGroupKernel_staged (k : KernelData) (tid : Tid) (task : Task)
    (proc : LinuxUser.Process) (status : ExitStatus) :
    exitGroupKernel k tid task proc status =
      finishLoneExit (retireExitTask { stagedKernel k tid task proc status (.stage .notify) with
        current := some tid } tid task.process) task.process (proc.groupExit.getD status)
        (proc.groupExit.getD status) :=
  rfl

theorem stagedKernel_sockets {entry : SyscallEntry} (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (step : ExitStep) :
    (stagedKernel k tid task proc status step).sockets = k.sockets := by
  have start := startGroupExit_sockets k tid task proc status phase quiet
  cases step with
  | enter => exact start
  | stage stage => cases stage <;> exact start

theorem exitGroupKernel_sockets {entry : SyscallEntry} (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) :
    (exitGroupKernel k tid task proc status).sockets = k.sockets := by
  rw [exitGroupKernel_staged]
  have kept (base : KernelData) :
      (retireExitTask base tid task.process).sockets = base.sockets := by
    have signal : (base.retireSignalTarget task.process tid).sockets = base.sockets := by
      unfold KernelData.retireSignalTarget
      split <;> rfl
    have leader (state : KernelData) :
        (state.rememberLeader task.process).sockets = state.sockets := by
      unfold KernelData.rememberLeader
      split <;> rfl
    unfold retireExitTask
    split <;> simp only [leader, signal]
  change (retireExitTask { stagedKernel k tid task proc status (.stage .notify) with
    current := some tid } tid task.process).sockets = k.sockets
  rw [kept]
  exact stagedKernel_sockets phase quiet (.stage .notify)

theorem exitGroupKernel_process {entry : SyscallEntry} (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (group : k.process? task.process = some proc) :
    let next := exitGroupKernel k tid task proc status
    match proc.externalParent with
    | none => next.process? task.process = none
    | some _ => ∃ retained, next.process? task.process = some retained ∧
        retained.exitStatus = some (proc.groupExit.getD status) := by
  let before : KernelData :=
    { stagedKernel k tid task proc status (.stage .notify) with current := some tid }
  have found : before.process? task.process =
      some { proc with groupExit := some (proc.groupExit.getD status) } := by
    change (startGroupExit k tid task proc status).process? task.process = _
    rw [startGroupExit_lookup _ _ _ _ _ _ phase quiet group, ite_eq_left rfl]
  obtain ⟨f, keeps, get⟩ := ProcessesKept.retire before tid task.process task.process
  rw [found, Option.map_some] at get
  have parent := (keeps { proc with groupExit := some (proc.groupExit.getD status) }).2.1
  dsimp only
  rw [exitGroupKernel_staged, finishLoneExit_process _ _ _ _ _ get, parent]
  cases proc.externalParent <;> simp [Process.exitStatus]

theorem stagedKernel_current (step : ExitStep) :
    (stagedKernel k tid task proc status step).current = none := by
  rcases step with _ | (_ | _ | _) <;> rfl

theorem stagedKernel_next {step step' : ExitStep} (h : nextExitStep step = some step') :
    exitStepKernel { stagedKernel k tid task proc status step with current := some tid } tid
      (stagedWork proc status step') = stagedKernel k tid task proc status step' := by
  rcases step with _ | (_ | _ | _) <;> rcases step' with _ | (_ | _ | _) <;>
    simp [nextExitStep, nextExitStage] at h <;> rfl

theorem stagedKernel_task {entry : SyscallEntry} (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (step : ExitStep) :
    (stagedKernel k tid task proc status step).task? tid =
      some { task with
        phase := .exiting (stagedWork proc status step), pendingSignals := [], rseq := none,
        rseqNotify := false } := by
  have begun : (startGroupExit k tid task proc status).task? tid =
      some { task with
        phase := .exiting (stagedWork proc status .enter), pendingSignals := [], rseq := none,
        rseqNotify := false } := by
    rw [startGroupExit_task k tid task proc status entry found phase quiet tid, ite_eq_left rfl]
    rfl
  have next {step step' : ExitStep} (hn : nextExitStep step = some step')
      (prev : (stagedKernel k tid task proc status step).task? tid =
        some { task with
        phase := .exiting (stagedWork proc status step), pendingSignals := [], rseq := none,
        rseqNotify := false }) :
      (stagedKernel k tid task proc status step').task? tid =
        some { task with
        phase := .exiting (stagedWork proc status step'), pendingSignals := [], rseq := none,
        rseqNotify := false } := by
    rw [← stagedKernel_next hn]
    change (({ stagedKernel k tid task proc status step with current := some tid } :
      KernelData).modifyTask tid _).task? tid = _
    rw [task?_modifyTask, ite_eq_left rfl]
    change ((stagedKernel k tid task proc status step).task? tid).map _ = _
    rw [prev]
    rfl
  have cleanup := next (step := .enter) rfl begun
  have release := next (step := .stage .cleanup) rfl cleanup
  have notify := next (step := .stage .release) rfl release
  rcases step with _ | (_ | _ | _)
  · exact begun
  · exact cleanup
  · exact release
  · exact notify

theorem exitGroupKernel_ttys {entry : SyscallEntry} (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) :
    (exitGroupKernel k tid task proc status).ttys = k.ttys := by
  rw [exitGroupKernel_staged, publishRetired_ttys]
  exact (startGroupExit_kept k tid task proc status entry phase quiet).2.2.2.2.1

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}

structure StagedFrom (x : State img) (k : KernelData) (tid : Tid) (task : Task)
    (proc : LinuxUser.Process) (status : ExitStatus) (step : ExitStep) : Prop where
  found : k.task? tid = some task
  pending : ∃ entry, task.phase = .syscall entry
  quiet : task.signalPending = false
  kernel : x.machine.external = stagedKernel k tid task proc status step ∨
    x.machine.external = { stagedKernel k tid task proc status step with current := some tid }
  staged : ExitStaged x tid (stagedWork proc status step)

theorem StagedFrom.start {z : State img} {entry : SyscallEntry} (h : ExitAlone k tid task proc)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (hz : z.machine.external = startGroupExit k tid task proc status)
    (position : ∃ r, z.positions tid = some (.kernel r)) :
    StagedFrom z k tid task proc status .enter :=
  ⟨h.found, ⟨entry, phase⟩, quiet, .inl hz, (ExitStaged.start h phase quiet hz position).1⟩

variable {step : ExitStep}

theorem StagedFrom.every {x : State img} (ha : Agrees L x)
    (h : StagedFrom x k tid task proc status step) (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule tid ∧ ∃ y, (linuxUserVM img K).step x d = .next y [] ∧
        y.machine.external.openFiles = x.machine.external.openFiles ∧
        StagedFrom y k tid task proc status step) ∨
      (d = .reply [] ∧ ∃ step', nextExitStep step = some step' ∧ ∃ y,
        (linuxUserVM img K).step x d = .next y [] ∧
        y.machine.external.openFiles = x.machine.external.openFiles ∧
        StagedFrom y k tid task proc status step') ∨
      (d = .reply [] ∧ step = .stage .notify ∧ ∃ y,
        (linuxUserVM img K).step x d =
          .next y [.exit task.process (proc.groupExit.getD status)] ∧
        (∀ t, y.positions t = none) ∧
        y.machine.external.openFiles = x.machine.external.openFiles ∧
        y.machine.external = exitGroupKernel k tid task proc status) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) := by
  obtain ⟨entry, phase⟩ := h.pending
  have scheduled (current : x.machine.external.current = some tid) :
      x.machine.external = { stagedKernel k tid task proc status step with current := some tid } := by
    rcases h.kernel with idle | kernelIs
    · rw [idle, stagedKernel_current] at current
      cases current
    · exact kernelIs
  rcases h.staged.every ha d with rejected | ⟨rfl, same⟩ | ⟨rfl, idle, y, hy, positions, hk, staged⟩ |
    ⟨rfl, current, work', next, y, hy, positions, hk, staged⟩ |
    ⟨rfl, current, notify, task', y, found', hy, gone, hk⟩ | externalStep
  · exact .inl rejected
  · exact .inr (.inl ⟨rfl, x, same, rfl, h⟩)
  · refine .inr (.inl ⟨rfl, y, hy, by rw [hk], h.found, ⟨entry, phase⟩, h.quiet, .inr ?_, staged⟩)
    rcases h.kernel with unscheduled | kernelIs
    · rw [hk, unscheduled]
    · rw [kernelIs] at idle
      cases idle
  · rw [nextExitWork_stagedWork] at next
    cases hs : nextExitStep step with
    | none => simp [hs] at next
    | some step' =>
      simp only [hs, Option.map_some, Option.some.injEq] at next
      subst next
      refine .inr (.inr (.inl ⟨rfl, step', rfl, y, hy, by rw [hk]; rfl, h.found, ⟨entry, phase⟩,
        h.quiet, .inl ?_, staged⟩))
      rw [hk, scheduled current]
      exact stagedKernel_next hs
  · have kernelIs := scheduled current
    have found'' : (stagedKernel k tid task proc status step).task? tid = some task' := by
      rw [kernelIs] at found'
      exact found'
    rw [stagedKernel_task h.found phase h.quiet] at found''
    cases found''
    obtain rfl : step = .stage .notify := by
      rcases step with _ | (_ | _ | _)
      all_goals first | rfl | cases notify
    refine .inr (.inr (.inr (.inl ⟨rfl, rfl, y, hy, gone, ?_, ?_⟩)))
    · rw [hk]
      exact publishRetired_openFiles _ _ _ _ _
    · rw [hk, kernelIs]
      rfl
  · exact .inr (.inr (.inr (.inr externalStep)))

theorem StagedFrom.advances {x : State img} (ha : Agrees L x)
    (h : StagedFrom x k tid task proc status step) {Allowed : Decision → Prop}
    (hschedule : Allowed (.schedule tid)) (hreply : Allowed (.reply [])) :
    (linuxUserVM img K).AdvancesFrom exitStops productive Allowed x :=
  h.staged.advances ha hschedule hreply

end From

end LinuxUserProofs.VM
