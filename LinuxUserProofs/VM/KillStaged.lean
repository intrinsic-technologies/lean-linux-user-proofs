import LinuxUserProofs.VM.GrowthSite
import LinuxUserProofs.VM.CallSteps

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

def killedKernel (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (stage : ExitStep) : KernelData :=
  stagedKernel k t task proc (.killed Signal.SIGSEGV true) stage

def killedExitKernel (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process) :
    KernelData :=
  exitGroupKernel k t task proc (.killed Signal.SIGSEGV true)

structure KilledFrom {img : Image KernelData} (x : State img) (k : KernelData) (t : Tid)
    (task : Task) (proc : LinuxUser.Process) (stage : ExitStep) : Prop where
  found : ∃ trap, k.task? t = some { task with phase := .trapped trap }
  uncommitted : proc.groupExit = none
  kernel : TimersExpired (killedKernel k t task proc stage) x.machine.external ∨
    TimersExpired { killedKernel k t task proc stage with current := some t } x.machine.external
  staged : ExitStaged x t (stagedWork proc (.killed Signal.SIGSEGV true) stage)

def KilledFromEvery : Prop :=
  ∀ {img : Image KernelData} {K : Knows} {L : Lifting img K} {x : State img} {k : KernelData}
    {t : Tid} {task : Task} {proc : LinuxUser.Process} {stage : ExitStep},
    Agrees L x → KilledFrom x k t task proc stage → ∀ d : Decision,
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule t ∧ ∃ y, (linuxUserVM img K).step x d = .next y [] ∧
        y.machine.external.openFiles = x.machine.external.openFiles ∧
        KilledFrom y k t task proc stage) ∨
      (d = .reply [] ∧ ∃ stage', nextExitStep stage = some stage' ∧ ∃ y,
        (linuxUserVM img K).step x d = .next y [] ∧
        y.machine.external.openFiles = x.machine.external.openFiles ∧
        KilledFrom y k t task proc stage') ∨
      (d = .reply [] ∧ stage = (.stage .notify) ∧ ∃ y,
        (linuxUserVM img K).step x d =
          .next y [.exit task.process (.killed Signal.SIGSEGV true)] ∧
        (∀ t', y.positions t' = none) ∧
        y.machine.external.openFiles = x.machine.external.openFiles ∧
        TimersExpired (killedExitKernel k t task proc) y.machine.external) ∨
      (∃ file answers y, d = .trigger file answers ∧
        (linuxUserVM img K).step x d = .next y [] ∧ Agrees L y ∧
        KilledFrom y k t task proc stage ∧ armedCount y.machine.external + 1 = armedCount x.machine.external) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events)

def killedStagedDecisions (inputs : StepInputs) (t : Tid) : List Decision :=
  [.run inputs, .schedule t, .reply [], .schedule t, .reply [], .schedule t, .reply [], .schedule t, .reply []]

def PushKilledStaged : Prop :=
  ∀ {img : Image KernelData} {G : Image.Instrs engineMachine img} {x : State img},
    Agrees G.lifting x →
  ∀ {t : Tid} {th : Thread KernelData} {p rsp : BitVec 64} {ib : List UInt8} {task : Task},
    PushSite G.knows x t th p ib rsp task →
  ∀ {length : Nat}, 0 < ib.length → ib.length < 2 ^ 32 → notRepString ib = true →
    (∀ i : KernelInstr, ib[0]? ≠ i.bytes[0]?) →
    (∀ k : KernelData, CodeAt k p ib → p.toNat + ib.length ≤ Memory.userLimit →
      refusal (Attempt.fetch k) p = none) →
    PushFaults G.knows th t task p ib length →
  ∀ {proc : LinuxUser.Process}, StagedKillAlone x.machine.external t task proc →
    proc.groupExit = none → Engine.forcedHandler proc task Signal.SIGSEGV = none →
    task.clearChildTid ≠ 0 →
  ∀ {inputs : StepInputs},
    (inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind) →
    ∃ y, step img G.knows x (.run inputs) = .next y [.trap t (pushTrapAt (rsp - 8))] ∧
      y.positions t = some (.kernel (.thread th)) ∧ (∀ t', t' ≠ t → y.positions t' = none) ∧
      y.machine.external =
        killedKernel (pushTrappedAt x.machine.external t task (rsp - 8)) t task proc .enter ∧
      y.machine.external.current = none ∧ Agrees G.lifting y ∧
      ExitStaged y t (stagedWork proc (.killed Signal.SIGSEGV true) .enter) ∧
      KilledFrom y (pushTrappedAt x.machine.external t task (rsp - 8)) t task proc .enter

def PushKilledStagedTrace : Prop :=
  ∀ {img : Image KernelData} {G : Image.Instrs engineMachine img} {x : State img},
    Agrees G.lifting x →
  ∀ {t : Tid} {th : Thread KernelData} {p rsp : BitVec 64} {ib : List UInt8} {task : Task},
    PushSite G.knows x t th p ib rsp task →
  ∀ {length : Nat}, 0 < ib.length → ib.length < 2 ^ 32 → notRepString ib = true →
    (∀ i : KernelInstr, ib[0]? ≠ i.bytes[0]?) →
    (∀ k : KernelData, CodeAt k p ib → p.toNat + ib.length ≤ Memory.userLimit →
      refusal (Attempt.fetch k) p = none) →
    PushFaults G.knows th t task p ib length →
  ∀ {proc : LinuxUser.Process}, StagedKillAlone x.machine.external t task proc →
    proc.groupExit = none → Engine.forcedHandler proc task Signal.SIGSEGV = none →
    task.clearChildTid ≠ 0 →
  ∀ {inputs : StepInputs},
    (inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind) →
    ∃ y : State img, (linuxUserVM img G.knows).run x (killedStagedDecisions inputs t) =
        ⟨y, [.trap t (pushTrapAt (rsp - 8)), .exit task.process (.killed Signal.SIGSEGV true)],
          .exhausted⟩ ∧
      (∀ t', y.positions t' = none) ∧
      y.machine.external = killedExitKernel (pushTrappedAt x.machine.external t task (rsp - 8)) t
        task proc

def TrapStaged : Prop :=
  ∀ {img : Image KernelData} {K : Knows} {L : Lifting img K} {x : State img}, Agrees L x →
  ∀ {t : Tid} {th : Thread KernelData} {task : Task} {proc : LinuxUser.Process}
    {args : CFG.Values Value Reg.count} {mem : KernelData} {r : Resume KernelData} {p : BitVec 64},
    Running x t th → x.machine.external.task? t = some task →
    th.step img = .kernel args mem r → Thread.pc img th = some p → KernelAt img.code p .hlt →
    StagedKillAlone x.machine.external t task proc → proc.groupExit = none →
    Engine.forcedHandler proc task Signal.SIGSEGV = none → task.clearChildTid ≠ 0 →
  ∀ inputs : StepInputs,
    let k := (Hlt.afterHlt (attemptState x.machine inputs.bits) t task).external
    (∃ y, step img K x (.run inputs) = .next y [.trap t (Hlt.gpTrap x.machine 0)] ∧
      y.positions t = some (.kernel r) ∧ (∀ t', t' ≠ t → y.positions t' = none) ∧
      y.machine.external = killedKernel k t task proc .enter ∧
      y.machine.external.current = none ∧ Agrees L y ∧
      ExitStaged y t (stagedWork proc (.killed Signal.SIGSEGV true) .enter) ∧
      KilledFrom y k t task proc .enter) ∧
    ∃ z : State img, (linuxUserVM img K).run x (killedStagedDecisions inputs t) =
        ⟨z, [.trap t (Hlt.gpTrap x.machine 0), .exit task.process (.killed Signal.SIGSEGV true)],
          .exhausted⟩ ∧
      (∀ t', z.positions t' = none) ∧ z.machine.external = killedExitKernel k t task proc

private theorem TimersExpired.current_eq {a b : KernelData} (h : TimersExpired a b) :
    b.current = a.current := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem TimersExpired.lookup_eq {a b : KernelData} (h : TimersExpired a b) (t : Tid) :
    b.task? t = a.task? t := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem KilledFrom.expired {img : Image KernelData} {x : State img} {k : KernelData} {t : Tid}
    {task : Task} {proc : LinuxUser.Process} {stage : ExitStep}
    (h : KilledFrom x k t task proc stage)
    {file : OpenFileId} {opened : OpenFile} {s : Timerfd.State} {dl : Deadline} (tm : TimeState)
    (found : x.machine.external.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd s) (armed : s.timer = .armed dl) :
    KilledFrom (expiredState x file s dl tm) k t task proc stage :=
  ⟨h.found, h.uncommitted, h.kernel.imp (·.appendExpiry tm found target armed)
    (·.appendExpiry tm found target armed), h.staged.expired _ _ _ _⟩

private theorem TimersExpired.publishRetired {a b : KernelData} (h : TimersExpired a b)
    (t : Tid) (pid : ProcessId) (status : ExitStatus) :
    TimersExpired (finishLoneExit (retireExitTask a t pid) pid status status)
      (finishLoneExit (retireExitTask b t pid) pid status status) := by
  apply h.mapKernel (fun k => finishLoneExit (retireExitTask k t pid) pid status status)
    (fun k => publishRetired_openFiles k t pid status status)
  intro k file s dl tm
  refine ⟨{tm with observations := tm.observations.erase (.threadCpu t)}, ?_⟩
  rw [retireExitTask_expired]
  rfl

private abbrev fatalStatus : ExitStatus := .killed Signal.SIGSEGV true

private theorem killedKernel_process {k : KernelData} {t : Tid} {task : Task} {trap : Trap}
    (found : k.task? t = some {task with phase := .trapped trap}) (proc : LinuxUser.Process)
    (stage : ExitStep) :
    ((killedKernel k t task proc stage).task? t).map Task.process = some task.process := by
  have first := (startGroupExit_taskProcess k t t task proc (.killed Signal.SIGSEGV true)).trans
    (congrArg (Option.map Task.process) found)
  have keep (data : KernelData) (work : Task.ExitWork) :
      ((exitStepKernel {data with current := some t} t work).task? t).map Task.process =
        (data.task? t).map Task.process := by
    unfold exitStepKernel
    change ((({data with current := some t} : KernelData).modifyTask t _).task? t).map _ = _
    rw [task?_modifyTask, ite_eq_left rfl]
    change ((data.task? t).map _).map _ = _
    cases data.task? t <;> rfl
  rcases stage with _ | (_ | _ | _)
  · exact first
  · exact (keep _ _).trans first
  · exact (keep _ _).trans ((keep _ _).trans first)
  · exact (keep _ _).trans ((keep _ _).trans ((keep _ _).trans first))

private theorem KilledFrom.scheduledHistory {img : Image KernelData} {x : State img}
    {k : KernelData} {t : Tid} {task : Task} {proc : LinuxUser.Process} {stage : ExitStep}
    (h : KilledFrom x k t task proc stage) (current : x.machine.external.current = some t) :
    TimersExpired { killedKernel k t task proc stage with current := some t } x.machine.external := by
  rcases h.kernel with idle | past
  · have eq := idle.current_eq
    rw [current, show (killedKernel k t task proc stage).current = none from stagedKernel_current stage] at eq
    cases eq
  · exact past

private theorem KilledFrom.process_eq {img : Image KernelData} {x : State img}
    {k : KernelData} {t : Tid} {task task' : Task} {proc : LinuxUser.Process} {stage : ExitStep}
    (h : KilledFrom x k t task proc stage) (cur : x.machine.external.current = some t)
    (found : x.machine.external.task? t = some task') : task'.process = task.process := by
  obtain ⟨trap, hf⟩ := h.found
  have lookup : x.machine.external.task? t = (killedKernel k t task proc stage).task? t :=
    (h.scheduledHistory cur).lookup_eq t
  have eq := killedKernel_process hf proc stage
  rw [← lookup, found] at eq
  exact Option.some.inj eq

theorem KilledFrom.every : KilledFromEvery := by
  intro img K L x k t task proc stage ha h d
  rcases h.staged.every ha d with rejected | ⟨rfl, same⟩ | ⟨rfl, idle, y, hy, _, hk, staged⟩ |
    ⟨rfl, cur, stage', next, y, hy, _, hk, staged⟩ |
    ⟨rfl, cur, notify, task', y, found, hy, gone, hk⟩ | ⟨file, answers, rfl, _⟩ | delivery | outside
  · exact .inl rejected
  · exact .inr (.inl ⟨rfl, x, same, rfl, h⟩)
  · refine .inr (.inl ⟨rfl, y, hy, by rw [hk], h.found, h.uncommitted, .inr ?_, staged⟩)
    rw [hk]
    rcases h.kernel with past | past
    · exact past.mapKernel (fun a => {a with current := some t}) (fun _ => rfl)
        (fun _ _ _ _ tm => ⟨tm, rfl⟩)
    · have eq := idle.symm.trans past.current_eq
      cases eq
  · rw [nextExitWork_stagedWork] at next
    cases hs : nextExitStep stage with
    | none => simp [hs] at next
    | some step' =>
      simp only [hs, Option.map_some, Option.some.injEq] at next
      subst stage'
      refine .inr (.inr (.inl ⟨rfl, step', rfl, y, hy, by rw [hk]; rfl, h.found,
        h.uncommitted, .inl ?_, staged⟩))
      rw [hk]
      change TimersExpired (stagedKernel k t task proc fatalStatus step') _
      rw [← stagedKernel_next hs]
      exact (h.scheduledHistory cur).mapKernel (fun a => exitStepKernel a t _) (fun _ => rfl)
        (fun _ _ _ _ tm => ⟨tm, rfl⟩)
  · obtain rfl : stage = .stage .notify := by
      rcases stage with _ | (_ | _ | _) <;> first | rfl | cases notify
    have pid := h.process_eq cur found
    have status : (stagedWork proc fatalStatus (.stage .notify)).status = fatalStatus := by
      change proc.groupExit.getD _ = _
      rw [h.uncommitted]; rfl
    rw [pid, status] at hy hk
    refine .inr (.inr (.inr (.inl ⟨rfl, rfl, y, hy, gone, ?_, ?_⟩)))
    · rw [hk, publishRetired_openFiles]
    · rw [hk]
      change TimersExpired (exitGroupKernel _ _ _ _ _) _
      rw [exitGroupKernel_staged, h.uncommitted]
      exact (h.scheduledHistory cur).publishRetired t task.process fatalStatus
  · rcases ha.trigger_every file answers with rejected | ⟨_, s, dl, tm, hf, ht, hs, hy, drop⟩
    · exact .inl rejected
    · exact .inr (.inr (.inr (.inr (.inl ⟨file, answers, _, rfl, hy, ha.expired _ _ _ _,
        h.expired tm hf ht hs, drop⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl delivery)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr outside)))))

private theorem KilledFrom.advance {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x : State img} {k : KernelData} {t : Tid} {task : Task} {proc : LinuxUser.Process}
    {a b : ExitStep} (next : nextExitStep a = some b) (ha : Agrees L x)
    (h : KilledFrom x k t task proc a) (exactKernel : x.machine.external = killedKernel k t task proc a) :
    ∃ s z : State img, (linuxUserVM img K).step x (.schedule t) = .next s [] ∧
      (linuxUserVM img K).step s (.reply []) = .next z [] ∧ Agrees L z ∧
      KilledFrom z k t task proc b ∧ z.machine.external = killedKernel k t task proc b := by
  obtain ⟨s, hs, _, sk, sw⟩ := h.staged.schedule ha (by rw [exactKernel]; exact stagedKernel_current a)
  rcases sw.reply_nil (ha.schedule hs) (by rw [sk]) with
    ⟨b', hb, z, hz, _, zk, zw⟩ | ⟨hn, _⟩
  · rw [nextExitWork_stagedWork, next] at hb
    have eqWork := Option.some.inj hb
    subst b'
    have eq : z.machine.external = killedKernel k t task proc b := by
      rw [zk, sk, exactKernel]
      exact stagedKernel_next next
    exact ⟨s, z, hs, hz, (ha.schedule hs).reply hz,
      ⟨h.found, h.uncommitted, .inl (eq ▸ TimersExpired.refl _), zw⟩, eq⟩
  · rcases a with _ | (_ | _ | _) <;> solve | cases next | cases hn

theorem KilledFrom.trace {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x y : State img} {inputs : StepInputs} {trap : Trap} {k : KernelData}
    {t : Tid} {task : Task} {proc : LinuxUser.Process}
    (hs : step img K x (.run inputs) = .next y [.trap t trap]) (ha : Agrees L y)
    (hk : KilledFrom y k t task proc .enter)
    (he : y.machine.external = killedKernel k t task proc .enter) :
    ∃ z : State img, (linuxUserVM img K).run x (killedStagedDecisions inputs t) =
      ⟨z, [.trap t trap, .exit task.process (.killed Signal.SIGSEGV true)], .exhausted⟩ ∧
      (∀ t', z.positions t' = none) ∧ z.machine.external = killedExitKernel k t task proc := by
  obtain ⟨s0, y0, h0a, h0b, a0, w0, k0⟩ := hk.advance (b := .stage .cleanup) rfl ha he
  obtain ⟨s1, y1, h1, h2, a1, w1, k1⟩ := w0.advance (b := .stage .release) rfl a0 k0
  obtain ⟨s2, y2, h3, h4, a2, w2, k2⟩ := w1.advance (b := (.stage .notify)) rfl a1 k1
  obtain ⟨s3, h5, _, sk, sw⟩ := w2.staged.schedule a2 (by rw [k2]; rfl)
  have cur : s3.machine.external.current = some t := by rw [sk]
  have scheduled : KilledFrom s3 k t task proc (.stage .notify) :=
    ⟨hk.found, hk.uncommitted, .inr (by rw [sk, k2]; exact .refl _), sw⟩
  rcases sw.reply_nil (a2.schedule h5) cur with ⟨_, hn, _⟩ | ⟨_, task', z, ht, h6, gone, kernel⟩
  · cases hn
  · have pid := scheduled.process_eq cur ht
    have status : (stagedWork proc fatalStatus (.stage .notify)).status = fatalStatus := by
      change proc.groupExit.getD _ = _
      rw [hk.uncommitted]; rfl
    rw [pid, status] at h6
    refine ⟨z, ?_, gone, ?_⟩
    · change (linuxUserVM img K).step x (.run inputs) = _ at hs
      simp only [killedStagedDecisions, DecisionSemantics.run_cons_next hs,
        DecisionSemantics.run_cons_next h0a, DecisionSemantics.run_cons_next h0b,
        DecisionSemantics.run_cons_next h1, DecisionSemantics.run_cons_next h2,
        DecisionSemantics.run_cons_next h3, DecisionSemantics.run_cons_next h4,
        DecisionSemantics.run_cons_next h5, DecisionSemantics.run_cons_next h6,
        DecisionSemantics.run_nil]
      rfl
    · rw [kernel, sk, k2, pid]
      rfl

private theorem StagedKillAlone.trapped {k : KernelData} {t : Tid} {task : Task} {proc : LinuxUser.Process}
    (h : StagedKillAlone k t task proc) {trap : Trap} :
    StagedKillAlone (k.setTask t {task with phase := .trapped trap}) t {task with phase := .trapped trap} proc :=
  ⟨by rw [task?_setTask, ite_eq_left rfl],
    h.group, toList_setTask_alone h.alone, h.robust, h.outsideInit, h.children, h.modeled,
    h.external, h.notifying, h.zombies.of_processes rfl⟩

theorem fatal_trapped_retired {k : KernelData} {t : Tid} {task : Task} {proc : LinuxUser.Process}
    (h : StagedKillAlone k t task proc) (fresh : proc.groupExit = none) (clear : task.clearChildTid = 0)
    (trap : Trap) :
    let base := k.setTask t {task with phase := .trapped trap}
    ∃ final, Syscalls.runOutcome base [] (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) =
      .ok ⟨.exits, final, [.exit task.process (.killed Signal.SIGSEGV true)]⟩ ∧
      ∀ u, final.task? u = none := by
  intro base
  have alone := h.trapped (trap := trap)
  simpa only [fresh, Option.getD_none] using
    (alone.exitAlone.fatal_retired (trap := trap) rfl clear (.killed Signal.SIGSEGV true))

private theorem killedKernel_start {k : KernelData} {t : Tid} {task : Task}
    {proc : LinuxUser.Process} (h : StagedKillAlone k t task proc) (user : task.phase = .user)
    (clear : task.clearChildTid ≠ 0) (trap : Trap) :
    let base := k.setTask t {task with phase := .trapped trap}
    let next := killedKernel base t task proc .enter
    Syscalls.runOutcome base [] (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) =
      .ok ⟨.exits, next, []⟩ ∧
    ExitingAlone next t (stagedWork proc (.killed Signal.SIGSEGV true) .enter) ∧
    next.spaces = k.spaces ∧ next.backing = k.backing ∧
    next.task? t = some {task with
      phase := .exiting (stagedWork proc fatalStatus .enter)
      pendingSignals := [], rseq := none, rseqNotify := false} := by
  intro base next
  let trapped := {task with phase := .trapped trap}
  have alone : StagedKillAlone base t trapped proc := h.trapped (trap := trap)
  let status := ExitStatus.killed Signal.SIGSEGV true
  have members : base.threadsInOrder trapped.process = [(t, trapped)] := by
    change ((base.tasks.toList.filter _).mergeSort _) = _
    simp [alone.alone]
  have eqn : startGroupExit base t trapped proc status = next :=
    startGroupExit_user_trapped base t task proc status trap user
  have ran := fatal_group_staged base trapped.process proc status [(t, trapped)] alone.group
    members (t, trapped) (by simp) clear (by change task.process.requireNotGlobalInit base.hostFacts.nestedPidNamespace = .ok (); simp [ProcessId.requireNotGlobalInit, h.outsideInit])
  change Syscalls.runOutcome base [] _ = .ok ⟨.exits, startGroupExit base t trapped proc status, []⟩ at ran
  obtain ⟨staged, spaces, backing, found⟩ := ExitingAlone.trapped alone.exitAlone (trap := trap) rfl status
  rw [eqn] at ran staged spaces backing found
  exact ⟨ran, staged, spaces, backing, found⟩

section
variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {x : State img}
    {t : Tid} {task : Task} {proc : LinuxUser.Process} {th : Thread KernelData}

private theorem positions_other_of_alone (ha : Agrees L x) (hr : Running x t th)
    (alone : StagedKillAlone x.machine.external t task proc) {u : Tid} (hne : u ≠ t) :
    x.positions u = none := by
  obtain ⟨⟨_, _, lookup⟩, _⟩ := ha.machine ⟨_, _, hr.position⟩
  cases hp : x.positions u with
  | none => rfl
  | some pos =>
    obtain ⟨_, found, _⟩ := lookup u pos hp
    exact (hne (eq_of_task?_alone alone.alone found)).elim

private theorem settle_killed (ha : Agrees L x) (hr : Running x t th)
    (alone : StagedKillAlone x.machine.external t task proc)
    {m : KernelState} {base : Tid → Option (Position img)} {pos : Position img}
    (atTask : base t = some pos) (other : ∀ u, u ≠ t → base u = none)
    (resumeOk : ResumeOk L pos.resume)
    {exiting : Task} {work : Task.ExitWork} (found : m.external.task? t = some exiting)
    (phase : exiting.phase = .exiting work) (space : exiting.space = task.space)
    (spaces : m.external.spaces = x.machine.external.spaces)
    (backing : m.external.backing = x.machine.external.backing)
    (ready : ProcessorReady m) (setup : SyscallSetup m) :
    ∃ ps, settle img K x.machine.external m base = some ps ∧
      ps t = some (.kernel pos.resume) ∧ (∀ u, u ≠ t → ps u = none) ∧ Agrees L ⟨m, ps⟩ := by
  let ps (u : Tid) : Option (Position img) := if u = t then some (.kernel pos.resume) else none
  obtain ⟨⟨sid, code, lookup⟩, _⟩ := ha.machine ⟨_, _, hr.position⟩
  obtain ⟨_, found₀, sidEq⟩ := lookup t _ hr.position
  rw [alone.found] at found₀
  cases found₀
  have hs : settle img K x.machine.external m base = some ps := by
    apply settle_eq
    · intro u
      by_cases eq : u = t
      · subst u
        rw [atTask, settleTask_exiting found phase]
        simp [ps]
      · rw [other u eq]
        simp only [ps, eq, ↓reduceIte]
        rfl
    · intro _
      refine ⟨⟨sid, code.of_eq spaces backing, ?_⟩, ready, setup⟩
      intro u p hp
      by_cases eq : u = t
      · subst u
        exact ⟨_, found, space.trans sidEq⟩
      · simp [ps, eq] at hp
  refine ⟨ps, hs, by simp [ps], fun u hu => by simp [ps, hu], Agrees.settle ?_ hs⟩
  intro u p hp
  by_cases eq : u = t
  · subst u
    rw [atTask] at hp
    cases hp
    exact resumeOk
  · rw [other u eq] at hp
    cases hp

end

theorem Agrees.settle_access_killed {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x : State img} (ha : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} {proc : LinuxUser.Process} (hr : Running x t th)
    (alone : StagedKillAlone x.machine.external t task proc) (user : task.phase = .user)
    (uncomm : proc.groupExit = none) (clear : task.clearChildTid ≠ 0)
    (inputs : StepInputs) (length skip : Nat) (addr : BitVec 64) (trace : List (String × String) := []) :
    let base := pushTrappedAt x.machine.external t task addr
    let next := killedKernel base t task proc .enter
    let stopped := afterPageFault (storeAccessFaultState (attemptState x.machine inputs.bits) length skip trace)
      t task addr 6
    let m := {stopped with external := next}
    (Syscalls.runOutcome base [] (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) =
        .ok ⟨.exits, next, []⟩ →
      (next.task? t).all (·.exitWork.isSome) = true →
      step img K x (.run inputs) = match LinuxUserProofs.VM.settle img K x.machine.external m x.positions with
        | some ps => .next ⟨m, ps⟩ [.trap t (pushTrapAt addr)]
        | none => .stuck) →
    ∃ y, step img K x (.run inputs) = .next y [.trap t (pushTrapAt addr)] ∧
      y.positions t = some (.kernel (.thread th)) ∧ (∀ u, u ≠ t → y.positions u = none) ∧
      y.machine.external = next ∧ y.machine.external.current = none ∧ Agrees L y ∧
      ExitStaged y t (stagedWork proc (.killed Signal.SIGSEGV true) .enter) ∧
      KilledFrom y base t task proc .enter := by
  intro base next stopped m run
  obtain ⟨ran, exiting, spaces, backing, found⟩ :=
    killedKernel_start alone user clear (pushTrapAt addr)
  obtain ⟨_, ready, setup⟩ := ha.machine ⟨_, _, hr.position⟩
  have ready' : ProcessorReady m :=
    ⟨ready.efer, ready.cr4, ready.debug, ready.aet, ready.event, ready.active, rfl,
      @DecoderFeatures.of_sameControls (Profile.bindings 0) KernelData x.machine _
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ready.features,
      ready.cr0Value, ready.cr4Value, ready.supported⟩
  obtain ⟨ps, settled, kept, other, agrees⟩ :=
    settle_killed ha hr alone (m := m) hr.position (fun _ h => positions_other_of_alone ha hr alone h)
      (ha.tasks t _ hr.position).resumeOk found rfl rfl spaces backing ready' ⟨setup.lstar, setup.sce⟩
  have staged : ExitStaged (⟨m,ps⟩ : State img) t (stagedWork proc (.killed Signal.SIGSEGV true) .enter) :=
    ⟨exiting, _, kept⟩
  refine ⟨⟨m, ps⟩, ?_, kept, other, rfl, rfl, agrees, staged,
    ⟨pushTrapAt addr, ?_⟩, uncomm, .inl (.refl _), staged⟩
  · rw [run ran (by rw [show next.task? t = _ from found]; rfl), settled]
  · change (x.machine.external.setTask t _).task? t = _
    rw [task?_setTask, ite_eq_left rfl]

theorem Agrees.run_push_killed_staged_vm : PushKilledStaged := by
  intro img G x ha t th p rsp ib task site length hne hshort hplain hkernel hrefuse hfault
    proc alone uncomm fatal clear inputs fails
  obtain ⟨rip, addr, user, store, _, _, _, _, refuse, fault, _, stuck⟩ :=
    site.facts ha hne hshort hplain hkernel hrefuse hfault
  subst p
  rw [← addr]
  apply ha.settle_access_killed site.running alone user uncomm clear inputs length 336 (pushAddr x.machine)
  intro ran exiting
  exact ha.run_push_killed (length := length) site.running.current site.running.position site.entry user
    (by rw [store]; exact stuck) site.code hne hshort hplain refuse fault
    (by rw [addr]; exact site.unmapped) alone.group fatal (by rw [addr]; exact fails)
    (result := ⟨.exits, killedKernel (pushTrappedAt x.machine.external t task (pushAddr x.machine))
      t task proc .enter, []⟩) (by
      rw [pushFault_external, pushTrap_eq]
      simpa only [KernelData.clearUnkillable, beq_eq_false_iff_ne.mpr alone.outsideInit, Bool.false_eq_true, ↓reduceIte, pushTrappedAt] using ran) exiting

theorem Agrees.run_push_killed_staged_trace : PushKilledStagedTrace := by
  intro img G x ha t th p rsp ib task site length hne hshort hplain hkernel hrefuse hfault
    proc alone uncomm fatal clear inputs fails
  obtain ⟨_, hs, _, _, kernel, _, agrees, _, inv⟩ :=
    Agrees.run_push_killed_staged_vm ha site hne hshort hplain hkernel hrefuse hfault alone
      uncomm fatal clear fails
  exact KilledFrom.trace hs agrees inv kernel

theorem Agrees.run_trap_staged_vm : TrapStaged := by
  intro img K L x ha t th task proc args mem r p hr found₀ hstep pc hlt alone uncomm fatal clear inputs
  obtain ⟨_, found', user⟩ := hr.user
  rw [found₀] at found'
  cases found'
  obtain ⟨store, _, _, atPc⟩ := ha.running hr
  obtain rfl := Option.some.inj (atPc.symm.trans pc)
  let trap := Hlt.gpTrap x.machine 0
  let base := (Hlt.afterHlt (attemptState x.machine inputs.bits) t task).external
  let next := killedKernel base t task proc .enter
  let m : KernelState := { Hlt.afterHlt (attemptState x.machine inputs.bits) t task with external := next }
  obtain ⟨ran, exiting, spaces, backing, found⟩ := killedKernel_start alone user clear trap
  have hs := ha.run_trap hr.current hr.position found₀ user
    (by rw [Thread.withStore_eq_self store]; exact hstep) hlt alone.group fatal inputs
  obtain ⟨_, ready, setup⟩ := ha.machine ⟨_, _, hr.position⟩
  have ready' : ProcessorReady m :=
    ⟨ready.efer, ready.cr4, ready.debug, ready.aet, ready.event, ready.active, rfl,
      @DecoderFeatures.of_sameControls (Profile.bindings 0) KernelData x.machine _
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ready.features,
      ready.cr0Value, ready.cr4Value, ready.supported⟩
  obtain ⟨_, _, _, hb, hsig, _⟩ := (ha.tasks t _ hr.position).user found₀ user
  obtain ⟨ps, settled, kept, other, agrees⟩ :=
    settle_killed ha hr alone (m := m) (pos := .kernel r) (setPosition_same x.positions t _)
      (fun u h => (setPosition_other _ _ h).trans (positions_other_of_alone ha hr alone h))
      (ResumeOk.of_kernel hb hsig hstep) found rfl rfl spaces backing ready' ⟨setup.lstar, setup.sce⟩
  have staged : ExitStaged (⟨m,ps⟩ : State img) t (stagedWork proc (.killed Signal.SIGSEGV true) .enter) :=
    ⟨exiting, _, kept⟩
  have inv : KilledFrom (⟨m,ps⟩ : State img) base t task proc .enter := by
    refine ⟨⟨trap, ?_⟩, uncomm, .inl (.refl _), staged⟩
    change (x.machine.external.setTask t _).task? t = _
    rw [task?_setTask, ite_eq_left rfl]
    rfl
  have fatalStep : step img K x (.run inputs) = .next ⟨m,ps⟩ [.trap t trap] := by
    rw [hs]
    simp only [KernelData.clearUnkillable, beq_eq_false_iff_ne.mpr alone.outsideInit, Bool.false_eq_true, ↓reduceIte]
    rw [show Syscalls.runOutcome base [] _ = .ok ⟨.exits, next, []⟩ from ran]
    simp only
    rw [settled]
  exact ⟨⟨⟨m,ps⟩, fatalStep, kept, other, rfl, rfl, agrees, staged, inv⟩,
    KilledFrom.trace fatalStep agrees inv rfl⟩

end LinuxUserProofs.VM
