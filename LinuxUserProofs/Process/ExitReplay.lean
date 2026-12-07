import LinuxUserProofs.Process.ExitFrame
import LinuxUserProofs.VM.GrowingStacks

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls

theorem select_exit (p : Machine.Platform) (s : KernelState) (tid : Tid) {t : Task}
    {work : Task.ExitWork} (idle : s.external.current = none)
    (ready : s.external.notifyingChild = none) (found : s.external.task? tid = some t)
    (phase : t.phase = .exiting work) :
    Engine.step p s (.schedule tid) = .next {s with external.current := some tid} [] := by
  obtain ⟨ref, atTask, task⟩ := taskAt?_of_task? found
  simp [Engine.step, Engine.schedule, idle, ready, atTask, task, phase, Task.exitWork]

theorem areasKept_unregistered (k next : KernelData)
    (unregistered : ∀ tid task, next.task? tid = some task → task.rseq = none) :
    Rseq.areasKept k next = true := by
  unfold Rseq.areasKept
  apply List.all_eq_true.mpr
  rintro ⟨tid, task⟩ member
  simp [unregistered tid task (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)]

theorem exit_reply (p : Machine.Platform) (s : KernelState) (tid : Tid)
    {task : Task} {work : Task.ExitWork} {next : KernelData} {events : List Event}
    {answers : List Answer} (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (handler : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo p) =
      .ok ⟨.exits, next, events⟩)
    (areas : Rseq.areasKept s.external next = true)
    (idle : next.current = none) (retired : (next.task? tid).any (·.exitWork.isNone) = false) :
    Engine.step p s (.reply answers) = .next {s with external := next} events := by
  obtain ⟨ref, atTask, same⟩ := taskAt?_of_task? found
  have noPending : s.external.pendingSyscall? tid = none := by
    simp [KernelData.pendingSyscall?, atTask, same, phase, Task.Phase.syscallEntry?]
  simp [Engine.step, current, noPending, found, phase, handler, Engine.completeSyscall,
    Rseq.guardTransition, areas, idle, retired]

def afterCleanup (k : KernelData) (tid : Tid) (task : Task) (work : Task.ExitWork) : KernelData :=
  let work := if work.pfExiting then {work with stage := .release} else
    {work with pfExiting := true, status := ((k.process? task.process).bind (·.groupExit)).getD work.status}
  {k.modifyTask tid (fun t => {t with phase := .exiting work}) with current := none}

theorem cleanup_body (k : KernelData) (tid : Tid) (task : Task) (work : Task.ExitWork)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (stage : work.stage = .cleanup) (started : work.childTidStore = none)
    (robust : task.robustHead = 0) (privateSpace : Exit.mmShared k tid task = false)
    (answers : List Answer) (cpu : CpuInfo) :
    (Exit.advance work).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.exits, ⟨afterCleanup k tid task work, answers, [], some [], cpu⟩) := by
  have active : k.currentTask? = some task := by simp [KernelData.currentTask?, current, found]
  cases flag : work.pfExiting <;>
    simp [Exit.advance, current, getCurrent, getCurrentTask, active, stage, started, afterCleanup,
      flag, Exit.cleanup, Exit.robustCleanup, robust, privateSpace, modifyKernel, setKernel,
      bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
      Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

theorem cleanup_reply (p : Machine.Platform) (s : KernelState) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (started : work.childTidStore = none)
    (robust : task.robustHead = 0) (privateSpace : Exit.mmShared s.external tid task = false)
    (unregistered : ∀ id t, s.external.task? id = some t → t.rseq = none) :
    Engine.step p s (.reply []) = .next {s with external := afterCleanup s.external tid task work} [] := by
  let next := afterCleanup s.external tid task work
  have body := cleanup_body s.external tid task work current found stage started robust privateSpace [] (Engine.cpuInfo p)
  have wrapped := VM.growingStacks_run_ok _ ⟨s.external, [], [], none, Engine.cpuInfo p⟩ _ _ body
  have result : runOutcome s.external [] (advanceExit work) (Engine.cpuInfo p) = .ok ⟨.exits, next, []⟩ := by
    simp only [runOutcome, advanceExit, wrapped, bind, Except.bind]
    rfl
  refine exit_reply p s tid current found phase result ?_ rfl ?_
  · apply areasKept_unregistered
    intro id t ht
    change (s.external.modifyTask tid _).task? id = some t at ht
    rw [task?_modifyTask] at ht
    split at ht
    · subst id
      simp only [found, Option.map_some, Option.some.injEq] at ht
      subst t
      exact unregistered tid task found
    · exact unregistered id t ht
  · change ((s.external.modifyTask tid _).task? tid).any _ = false
    simp [task?_modifyTask, found, Task.exitWork]

end LinuxUserProofs.EngineProjection
