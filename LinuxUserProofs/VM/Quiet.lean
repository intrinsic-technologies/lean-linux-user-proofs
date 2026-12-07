import LinuxUserProofs.VM.Reply
import LinuxUserProofs.VM.Schedule
import LinuxUserProofs.VM.LoadImage

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Syscall

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {k₀ : KernelData}

structure TaskQuiet (task : Task) : Prop where
  filters : task.seccompFilters = []
  signals : task.signalPending = false
  registration : task.rseq = none
  notify : task.rseqNotify = false

def Quiet (k : KernelData) : Prop :=
  ∀ t task, k.task? t = some task → TaskQuiet task

theorem Quiet.noRseq {k : KernelData} (h : Quiet k) : NoRseq k :=
  fun t task found => (h t task found).registration

structure CallerQuiet (k : KernelData) (task : Task) : Prop extends TaskQuiet task where
  noRseq : NoRseq k

def CurrentQuiet (k : KernelData) : Prop :=
  ∀ task, k.currentTask? = some task → TaskQuiet task ∧ NoRseq k

theorem TaskQuiet.withPhase {task : Task} (h : TaskQuiet task) (phase : Task.Phase) :
    TaskQuiet { task with phase } :=
  ⟨h.filters, h.signals, h.registration, h.notify⟩

theorem CallerQuiet.withPhase {k : KernelData} {task : Task} (h : CallerQuiet k task)
    (phase : Task.Phase) : CallerQuiet k {task with phase} :=
  ⟨h.toTaskQuiet.withPhase phase, h.noRseq⟩

theorem Quiet.current {k : KernelData} (h : Quiet k) : CurrentQuiet k := by
  intro task htask
  cases hcur : k.current with
  | none => simp [KernelData.currentTask?, hcur] at htask
  | some t =>
    have : k.task? t = some task := by simpa [KernelData.currentTask?, hcur] using htask
    exact ⟨h t task this, h.noRseq⟩

theorem CurrentQuiet.task {k : KernelData} (h : CurrentQuiet k) {t : Tid} {task : Task}
    (hcurrent : k.current = some t) (htask : k.task? t = some task) : CallerQuiet k task := by
  obtain ⟨quiet, regs⟩ := h task (by simp [KernelData.currentTask?, hcurrent, htask])
  exact ⟨quiet, regs⟩

theorem CurrentQuiet.setTask {k : KernelData} {t : Tid} {task : Task} (hcurrent : k.current = some t)
    (htask : CallerQuiet k task) : CurrentQuiet (k.setTask t task) := by
  intro task' h'
  simp only [KernelData.currentTask?, setTask_current, hcurrent, Option.bind_some,
    task?_setTask, ↓reduceIte, Option.some.injEq] at h'
  subst h'
  exact ⟨htask.toTaskQuiet, htask.noRseq.setTask t htask.registration⟩

theorem CurrentQuiet.updateTask {k : KernelData} {t : Tid} {before after : Task}
    (h : CurrentQuiet k) (found : k.task? t = some before)
    (registration : after.rseq = before.rseq) (keep : TaskQuiet before → TaskQuiet after) :
    CurrentQuiet (k.setTask t after) := by
  intro task lookup
  cases current : k.current with
  | none => simp [KernelData.currentTask?, current] at lookup
  | some u =>
    simp only [KernelData.currentTask?, setTask_current, current, Option.bind_some, task?_setTask]
      at lookup
    split at lookup
    · rename_i same
      subst same
      cases lookup
      have q := h.task current found
      exact ⟨keep q.toTaskQuiet, q.noRseq.setTask _ (registration.trans q.registration)⟩
    · have q := h.task current lookup
      exact ⟨q.toTaskQuiet, q.noRseq.setTask _ (registration.trans (q.noRseq _ _ found))⟩

theorem Quiet.setTask {k : KernelData} (h : Quiet k) (t : Tid) {task : Task}
    (htask : TaskQuiet task) : Quiet (k.setTask t task) := by
  intro t' task' h'
  rw [task?_setTask] at h'
  split at h'
  · cases h'; exact htask
  · exact h t' task' h'

theorem Quiet.of_tasks {k k' : KernelData} (h : Quiet k) (htasks : k'.tasks = k.tasks) :
    Quiet k' := by
  intro t task h'
  have : k.task? t = some task := by unfold KernelData.task? at h' ⊢; rw [← htasks]; exact h'
  exact h t task this

theorem CurrentQuiet.of_tasks {k k' : KernelData} (h : CurrentQuiet k)
    (hcurrent : k'.current = k.current) (htasks : k'.tasks = k.tasks) : CurrentQuiet k' := by
  intro task h'
  have : k.currentTask? = some task := by
    unfold KernelData.currentTask? KernelData.task? at h' ⊢
    rw [← hcurrent, ← htasks]
    exact h'
  exact ⟨(h task this).1, (h task this).2.of_tasks htasks⟩

theorem Quiet.of_load {p : Platform} {executable : Loader.Executable} {input : Loader.Input}
    {launch : Loader.Launch} {choice : Loader.Choice} {tid : Tid} {s : KernelState}
    (h : Loader.load p executable input launch choice tid = .ok s) : Quiet s.external := by
  obtain ⟨interpreter, rfl⟩ := load_ok_build h
  intro t task htask
  simp only [Loader.build, Machine.ThreadContext.installUser, Machine.initialState] at htask
  change (KernelData.setTask _ tid _).task? t = some task at htask
  rw [task?_setTask] at htask
  split at htask
  · cases htask; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [KernelData.task?] at htask

theorem Quiet.run {s u : KernelData} (h : Quiet s) (hsame : SameTasks s u) : Quiet u :=
  h.of_tasks hsame.tasks

theorem Quiet.syscall {s : KernelState} {t : Tid} {task : Task} {bits : List Bool}
    (h : Quiet s.external) (htask : s.external.task? t = some task) :
    Quiet (pending s t task bits).external :=
  h.setTask t ((h t task htask).withPhase _)

theorem Quiet.reply {k : KernelData} {t : Tid} {task : Task} (h : Quiet k)
    (htask : k.task? t = some task) : Quiet (k.setTask t { task with phase := .user }) :=
  h.setTask t ((h t task htask).withPhase _)

theorem Quiet.schedule {s s' : KernelState} {u : Tid} {events : List Event}
    (h : Quiet s.external)
    (ready : ScheduleReady s u)
    (hengine : Engine.step Machine.Profile.platform s (.schedule u) = .next s' events) :
    Quiet s'.external := by
  have hsignals : (s.external.task? u).all (fun task => !task.signalPending) := by
    cases hu : s.external.task? u with
    | none => rfl
    | some task => simp [(h u task hu).signals]
  obtain ⟨-, hcases⟩ := schedule_next hsignals ready hengine
  have hout : ∀ kernel, Outgoing s kernel → Quiet kernel := by
    intro kernel ho
    cases ho with
    | none => exact h
    | user _ htask₀ => exact h.setTask _ ((h _ _ htask₀).withPhase _)
    | starting => exact h
  rcases hcases with ⟨-, rfl⟩ | ⟨target, kernel, htarget, hne, ho, ⟨c, a, -, rfl⟩ | ⟨c, -, rfl⟩⟩
  · exact h
  · exact (hout kernel ho).of_tasks rfl
  · have hk : Quiet { kernel with current := some u } := (hout kernel ho).of_tasks rfl
    refine hk.setTask u ?_
    have : kernel.task? u = some target := by
      cases ho with
      | none => exact htarget
      | starting => exact htarget
      | user hcur₀ htask₀ =>
        rw [task?_setTask]
        split
        · rename_i heq
          subst heq
          exact absurd hcur₀ hne
        · exact htarget
    exact ((hout kernel ho) u target this).withPhase _

theorem Quiet.engine_reply {s s' : KernelState} {t : Tid} {task : Task} {e : SyscallEntry}
    {answers : List Syscalls.Answer} {result : Syscalls.Result} {events : List Event}
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hphase : task.phase = .syscall e) (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok result)
    (hout : ∀ context fpstate, result.outcome ≠ .restores context fpstate)
    (hquiet : Quiet result.kernel)
    (hengine : Engine.step Machine.Profile.platform s (.reply answers) = .next s' events) :
    Quiet s'.external := by
  obtain ⟨call, hcall, hcalltask, hcallentry⟩ := pendingSyscall?_of hcurrent htask hphase
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcall] at hengine
  unfold Engine.replySyscall Engine.seccompVerdict at hengine
  simp only [hcalltask, hfilters, hcallentry, syscallNumber_eq, hexec] at hengine
  unfold Engine.completeSyscall at hengine
  simp only [Rseq.guardTransition, hquiet.noRseq.areasKept, ↓reduceIte] at hengine
  cases ho : result.outcome with
  | returns value =>
    simp only [ho] at hengine
    split at hengine
    · exact (gap_ite_ne_next hengine).elim
    cases hc : result.kernel.pendingSyscall? t with
    | none => simp [hc] at hengine
    | some caller =>
      have hfound : result.kernel.task? t = some caller.task := by
        simp [KernelData.PendingSyscall.task, KernelData.TaskAt.task]
      simp only [hc] at hengine
      unfold Engine.resumeSyscall at hengine
      rw [deliverSignals_quiet ?_ ?_ _ none] at hengine
      · simp only [Step.Result.next.injEq] at hengine
        rw [← hengine.1]
        exact hquiet.setTask t ((hquiet t _ hfound).withPhase _)
      · show ((result.kernel.setTask t { caller.task with phase := .user }).task? t).all _
        simp [task?_setTask]
        exact (hquiet t _ hfound).signals
      · show ((result.kernel.setTask t { caller.task with phase := .user }).task? t).all _
        simp [task?_setTask, (hquiet t _ hfound).notify]
  | executes entry stackPointer =>
    simp only [ho] at hengine
    split at hengine
    · rename_i tid caller before hcurrent' hcaller hbefore
      split at hengine
      · cases hengine
      · have htask' : result.kernel.task? tid = some caller := by
          simpa [KernelData.currentTask?, hcurrent'] using hcaller
        have hsignals : (result.kernel.task? tid).all (fun task => !task.signalPending) := by
          simp [htask', (hquiet tid caller htask').signals]
        rw [deliverSignals_quiet hsignals (by
          change (result.kernel.task? tid).all _
          simp [htask', (hquiet tid caller htask').notify]) _ none] at hengine
        simp only [Step.Result.next.injEq] at hengine
        rw [← hengine.1]
        exact hquiet
    · cases hengine
  | restores context fpstate => exact absurd ho (hout context fpstate)
  | blocked =>
    simp only [ho] at hengine
    have kept (next : Step.Result.next {s with external := {result.kernel with current := none}}
        result.events = .next s' events) : Quiet s'.external := by
      cases next
      exact hquiet.of_tasks rfl
    split at hengine
    · exact kept hengine
    · split at hengine
      · split at hengine
        · cases hengine
        · cases hengine
          apply Quiet.of_tasks (k := Rseq.scheduleRefreshFor result.kernel t) _ rfl
          intro u task found
          change (result.kernel.tasks.modify t Rseq.scheduleRefresh)[u]? = some task at found
          rw [Std.TreeMap.getElem?_modify] at found
          split at found
          · obtain ⟨old, lookup, rfl⟩ := Option.map_eq_some_iff.mp found
            have q := hquiet t old lookup
            rw [scheduleRefresh_eq (by simp [q.registration, q.notify])]
            exact q
          · exact hquiet u task found
      · cases hengine
  | exits =>
    simp only [ho] at hengine
    split at hengine
    · simp at hengine
    · simp only [Step.Result.next.injEq] at hengine
      rw [← hengine.1]
      exact hquiet

theorem engine_reply_input (s : KernelState) (t : Tid) (task : Task) (e : SyscallEntry)
    (answers : List Syscalls.Answer) (err : Syscalls.ReplyError)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hphase : task.phase = .syscall e) (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .error (.input err)) :
    Engine.step Machine.Profile.platform s (.reply answers) = .reject := by
  obtain ⟨call, hcall, hcalltask, hcallentry⟩ := pendingSyscall?_of hcurrent htask hphase
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcall]
  unfold Engine.replySyscall Engine.seccompVerdict
  simp only [hcalltask, hfilters, hcallentry, syscallNumber_eq, hexec]
  rfl

theorem Agrees.reply_input {x : State img} {t : Tid} {task : Task} {e : SyscallEntry}
    {answers : List Syscalls.Answer} {err : Syscalls.ReplyError}
    (hcurrent : x.machine.external.current = some t)
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .error (.input err)) :
    step img K x (.reply answers) = .reject := by
  simp only [step, engine_reply_input x.machine t task e answers err hcurrent htask hphase hfilters
    hexec]

def ReplyReturns (L : Lifting img K) (x : State img) (answers : List Syscalls.Answer) (t : Tid)
    (f : Sym) (cont : Nat) (s : List (Frame KernelData)) (body : Body KernelData) (task : Task)
    (e : SyscallEntry) (value : BitVec 64) (k' : KernelData) : Prop :=
  let k := k'.setTask t { task with phase := .user }
  let th : Thread KernelData := ⟨f, cont, 0, ⟨argsOf (e.complete value), body, k⟩, s⟩
  let y : State img := ⟨returned x.machine e value k,
    setPosition (refreshAll k x.positions) t (some (.user th))⟩
  step img K x (.reply answers) = .next y [] ∧ Agrees L y

theorem Agrees.reply_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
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
    (hb : F.blocks cont = some body) (answers : List Syscalls.Answer) :
    step img K x (.reply answers) = .reject ∨
      ∃ (value : BitVec 64) (k' : KernelData) (task' : Task) (e' : SyscallEntry), R value k' ∧
        k'.task? t = some task' ∧ task'.phase = .syscall e' ∧
        ReplyReturns L x answers t f cont s body task' e' value k' := by
  rcases hexec answers with ⟨err, hrej⟩ | ⟨value, k', hR, hok⟩
  · exact Or.inl (Agrees.reply_input hcurrent htask hphase hfilters hrej)
  · right
    obtain ⟨task', e', hktask, hkphase, hstep⟩ :=
      h.reply_syscall hcurrent hpos htask hphase hfilters hok rfl (heffect value k' hR) haddr hF hb
    exact ⟨value, k', task', e', hR, hktask, hkphase, hstep⟩

def CodeKept (k₀ k : KernelData) (code : CodeMap) : Prop :=
  ∀ sid (space : AddressSpace), k₀.space? sid = some space → ∀ b ∈ code,
    Memory.byte space k.backing b.1.toNat = Memory.byte space k₀.backing b.1.toNat

theorem CodeKept.of_backing {k₀ k : KernelData} {code : CodeMap} (h : k.backing = k₀.backing) :
    CodeKept k₀ k code :=
  fun _ _ _ _ _ => by rw [h]

theorem ReturnsToCaller.of_memory {k₀ k : KernelData} {t : Tid} {e : SyscallEntry}
    {value a : BitVec 64} (hcurrent : k.current = some t)
    (hpending : ∀ task, k₀.task? t = some task →
      task.phase = .syscall e ∧ task.signalPending = false)
    (htasks : k.tasks = k₀.tasks) (hspaces : k.spaces = k₀.spaces) (hcode : CodeKept k₀ k img.code)
    (hprocesses : k.processes = k₀.processes) (hrip : (e.complete value).RIP = a)
    (hready : ThreadReady (e.complete value)) (hhandler : ¬HandlerAt k₀ t a)
    (hrestart : Syscalls.Errno.restartCode? value = none)
    (notify : ∀ task, k₀.task? t = some task → task.rseqNotify = false)
    (areas : Rseq.areasKept k₀ k) :
    ReturnsToCaller img k₀ k t value a where
  current := hcurrent
  caller task htask := ⟨task, e, by unfold KernelData.task?; rw [htasks]; exact htask,
    (hpending task htask).1, rfl, hrip, hready, (hpending task htask).2⟩
  notify task found := notify task (by simpa only [KernelData.task?, htasks] using found)
  areas := areas
  others t' _ := by unfold KernelData.task?; rw [htasks]
  code sid hc := by
    obtain ⟨space, hspace, hbytes⟩ := hc
    refine ⟨space, by unfold KernelData.space?; rw [hspaces]; exact hspace, fun x hx => ?_⟩
    obtain ⟨hlow, mapping, hmapping, hexec, hbyte⟩ := hbytes x hx
    exact ⟨hlow, mapping, hmapping, hexec, (hcode sid space hspace x hx).trans hbyte⟩
  handler₀ := hhandler
  handler h := hhandler ((HandlerAt.congr (by unfold KernelData.task?; rw [htasks])
    hprocesses).mp h)
  restart := hrestart

theorem Agrees.reply_memory_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData} (R : BitVec 64 → KernelData → Prop)
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hquiet : CallerQuiet x.machine.external task)
    (hexec : ∀ answers, (∃ err, Syscalls.execute x.machine.external
        (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers profileCpu =
          .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute x.machine.external
        (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers profileCpu =
          .ok ⟨.returns value, k', []⟩)
    (hmemory : ∀ value k', R value k' → k'.current = x.machine.external.current ∧
      k'.tasks = x.machine.external.tasks ∧ k'.spaces = x.machine.external.spaces ∧
      CodeKept x.machine.external k' img.code)
    (hprocesses : ∀ value k', R value k' → k'.processes = x.machine.external.processes)
    (hrestart : ∀ value k', R value k' → Syscalls.Errno.restartCode? value = none)
    (haddr : ∀ value, img.blockAddr f cont = some (e.complete value).RIP)
    (hready : ∀ value, ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body)
    (hhandler : ∀ value, ¬HandlerAt x.machine.external t (e.complete value).RIP)
    (answers : List Syscalls.Answer) :
    step img K x (.reply answers) = .reject ∨
      ∃ (value : BitVec 64) (k' : KernelData), R value k' ∧
        ReplyReturns L x answers t f cont s body task e value k' := by
  rcases hexec answers with ⟨err, hrej⟩ | ⟨value, k', hR, hok⟩
  · exact Or.inl (Agrees.reply_input hcurrent htask hphase hquiet.filters hrej)
  · right
    obtain ⟨hkcurrent, hktasks, hkspaces, hkcode⟩ := hmemory value k' hR
    have heffect : ReturnsToCaller img x.machine.external k' t value (e.complete value).RIP :=
      ReturnsToCaller.of_memory (hkcurrent.trans hcurrent)
        (fun task' htask' => by rw [htask] at htask'; cases htask'; exact ⟨hphase, hquiet.signals⟩)
        hktasks hkspaces hkcode (hprocesses value k' hR) rfl (hready value) (hhandler value)
        (hrestart value k' hR)
        (fun other found => by rw [htask] at found; cases found; exact hquiet.notify)
        (hquiet.noRseq.of_tasks hktasks).areasKept
    obtain ⟨task', e', hktask, hkphase, hstep⟩ :=
      h.reply_syscall hcurrent hpos htask hphase hquiet.filters hok rfl heffect (haddr value) hF hb
    have hlook : k'.task? t = x.machine.external.task? t := by
      unfold KernelData.task?; rw [hktasks]
    obtain rfl : task' = task := Option.some.inj (hktask.symm.trans (hlook.trans htask))
    obtain rfl : e' = e := by
      rw [hphase] at hkphase
      exact (Task.Phase.syscall.inj hkphase).symm
    exact ⟨value, k', hR, hstep⟩

theorem Agrees.reply_gone {x : State img} {answers : List Syscalls.Answer} {m : KernelState}
    {events : List Event}
    (hengine : Engine.step Machine.Profile.platform x.machine (.reply answers) = .next m events)
    (hgone : ∀ t pos, x.positions t = some pos → m.external.task? t = none)
    (hborn : ∀ t, x.machine.external.task? t = none → m.external.task? t = none) :
    step img K x (.reply answers) = .next ⟨m, fun _ => none⟩ events ∧
      Agrees L ⟨m, fun _ => none⟩ := by
  have hb : born x m = x.positions := by
    funext t'
    unfold born
    cases hp : x.positions t' with
    | some pos => rfl
    | none =>
      cases hx : x.machine.external.task? t' with
      | none => simp [hborn t' hx]
      | some _ => simp
  have hsettle : ∀ t', settleTask img K x.machine.external m t' (x.positions t') =
      some ((fun _ => none) t') := by
    intro t'
    cases hp : x.positions t' with
    | none => rfl
    | some pos => exact settleTask_gone (hgone t' pos hp) _
  refine ⟨?_, agrees_none _⟩
  simp only [step, hengine, nextPositions, ownPositions, hb, Option.bind_some,
    settle_eq hsettle (fun ⟨_, _, hp⟩ => nomatch hp)]

theorem entryOf_number (s : KernelState) (bits : List Bool) :
    (entryOf (attemptState s bits)).context.get .rax &&& 0xffffffff =
      (ThreadContext.capture s).get .rax &&& 0xffffffff := by
  change (ThreadContext.capture (afterSyscall (attemptState s bits))).get .rax &&& _ = _
  rw [afterSyscall_rax]
  rfl

theorem entryOf_arguments (s : KernelState) (bits : List Bool) :
    Engine.syscallArguments (entryOf (attemptState s bits)).context =
      Engine.syscallArguments (ThreadContext.capture s) := by
  have keep : ∀ (i : Nat) (h : i < 16), i ≠ 1 → i ≠ 11 →
      (ThreadContext.capture (afterSyscall (attemptState s bits))).GPR[i] = s.GPR[i] := by
    intro i h h1 h11
    change (afterSyscall (attemptState s bits)).GPR[i] = _
    rw [afterSyscall_gpr, Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
  simp only [Engine.syscallArguments, entryOf, ThreadContext.get]
  congr 1 <;> exact keep _ (by decide) (by decide) (by decide)

theorem Agrees.syscall_memory_every {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {args : CFG.Values Value Reg.count} {mem : KernelData}
    {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {F : Func KernelData}
    {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hquiet : CallerQuiet x.machine.external task)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem (.block f site cont s))
    (hsys : KernelAt img.code x.machine.RIP .syscall)
    (haddr : img.blockAddr f cont = some (BitVec.add x.machine.RIP 2#64))
    (hF : img.func f = some F) (hb : F.blocks cont = some body) (inputs : StepInputs)
    (R : BitVec 64 → KernelData → Prop)
    (hexec : ∀ answers, (∃ err, Syscalls.execute (pending x.machine t task inputs.bits).external
        ((entryOf (attemptState x.machine inputs.bits)).context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments (entryOf (attemptState x.machine inputs.bits)).context) answers
          profileCpu =
          .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute (pending x.machine t task inputs.bits).external
        ((entryOf (attemptState x.machine inputs.bits)).context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments (entryOf (attemptState x.machine inputs.bits)).context) answers
          profileCpu =
          .ok ⟨.returns value, k', []⟩)
    (hmemory : ∀ value k', R value k' →
      k'.current = (pending x.machine t task inputs.bits).external.current ∧
      k'.tasks = (pending x.machine t task inputs.bits).external.tasks ∧
      k'.spaces = (pending x.machine t task inputs.bits).external.spaces ∧
      CodeKept (pending x.machine t task inputs.bits).external k' img.code)
    (hprocesses : ∀ value k', R value k' →
      k'.processes = (pending x.machine t task inputs.bits).external.processes)
    (hrestart : ∀ value k', R value k' → Syscalls.Errno.restartCode? value = none)
    (hhandler : ¬HandlerAt x.machine.external t (BitVec.add x.machine.RIP 2#64)) :
    let m := pending x.machine t task inputs.bits
    let e := entryOf (attemptState x.machine inputs.bits)
    let y : State img :=
      ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel (.block f site cont s)))⟩
    step img K x (.run inputs) = .next y [] ∧ Agrees L y ∧
      ∀ answers, step img K y (.reply answers) = .reject ∨
        ∃ (value : BitVec 64) (k' : KernelData), R value k' ∧
          ReplyReturns L y answers t f cont s body task e value k' := by
  intro m e y
  obtain ⟨hrun, hy⟩ := h.run_syscall hcurrent hpos htask huser hstep hsys inputs
  obtain ⟨hytask, hcomplete⟩ := h.syscall_entered hcurrent hpos htask huser hsys inputs
  refine ⟨hrun, hy, fun answers => ?_⟩
  refine hy.reply_memory_every (x := y) (task := { task with phase := .syscall e }) R hcurrent
    (setPosition_same _ _ _) hytask rfl ⟨hquiet.toTaskQuiet.withPhase _,
      hquiet.noRseq.setTask t hquiet.registration⟩ hexec hmemory hprocesses hrestart
    (fun value => by rw [(hcomplete value).1]; exact haddr) (fun value => (hcomplete value).2)
    hF hb (fun value hh => hhandler ?_) answers
  rw [(hcomplete value).1] at hh
  exact (HandlerAt.congr (k₀ := x.machine.external) (k := m.external) (by rw [hytask, htask]; rfl)
    rfl).mp hh

end LinuxUserProofs.VM
