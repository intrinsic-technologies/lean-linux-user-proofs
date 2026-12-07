import LinuxUserProofs.VM.Run

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Syscall

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {k₀ : KernelData}

def NoRseq (k : KernelData) : Prop :=
  ∀ t task, k.task? t = some task → task.rseq = none

theorem NoRseq.of_tasks {k k' : KernelData} (h : NoRseq k) (eq : k'.tasks = k.tasks) :
    NoRseq k' := by
  intro t task found
  apply h t task
  simpa only [KernelData.task?, eq] using found

theorem NoRseq.setTask {k : KernelData} (h : NoRseq k) (t : Tid) {task : Task}
    (reg : task.rseq = none) : NoRseq (k.setTask t task) := by
  intro u other found
  rw [task?_setTask] at found
  split at found
  · cases found; exact reg
  · exact h u other found

theorem onFork_unregistered (shareMemory : Bool) (parent child : Task)
    (registration : parent.rseq = none) :
    (Rseq.onFork shareMemory parent child).rseq = none ∧
      (Rseq.onFork shareMemory parent child).rseqNotify = false := by
  cases shareMemory <;> simp [Rseq.onFork, Rseq.clear, registration]

theorem NoRseq.areasKept {before after : KernelData} (h : NoRseq after) :
    Rseq.areasKept before after = true := by
  apply List.all_eq_true.mpr
  rintro ⟨t, task⟩ mem
  simp [h t task (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem)]

theorem areasKept_of_memory {before after : KernelData}
    (spaces : after.spaces = before.spaces) (backing : after.backing = before.backing) :
    Rseq.areasKept before after = true := by
  apply List.all_eq_true.mpr
  rintro ⟨t, task⟩ _
  dsimp only
  cases task.rseq with
  | none => rfl
  | some area =>
    cases before.task? t with
    | none => rfl
    | some old =>
      by_cases same : old.space = task.space
      · cases before; cases after; cases spaces; cases backing
        simp [same]
        exact .inr rfl
      · simp [same]

theorem onUserReturn_quiet {s : KernelState} {t : Tid} (events : List Event)
    (h : (s.external.task? t).all (fun task => !task.rseqNotify)) :
    Rseq.onUserReturn t (.next s events) = .next s events := by
  cases ht : s.external.task? t with
  | none => simp [Rseq.onUserReturn, Rseq.refreshIfNotified, ht]
  | some task =>
    have notify : task.rseqNotify = false := by simpa [ht] using h
    simp [Rseq.onUserReturn, Rseq.refreshIfNotified, ht, notify]

theorem deliverSignals_quiet {p : Machine.Platform} {s : KernelState} {t : Tid}
    (h : (s.external.task? t).all (fun task => !task.signalPending))
    (notify : (s.external.task? t).all (fun task => !task.rseqNotify)) (events : List Event)
    (interrupted : Option (BitVec 64 × Syscalls.Errno)) :
    Engine.deliverSignals p s t events interrupted =
      match interrupted with
      | some (number, code) => .next (Engine.settleInterrupted s number code none) events
      | none => .next s events := by
  unfold Engine.deliverSignals
  cases ht : s.external.task? t with
  | none =>
    rcases interrupted with _ | ⟨_, _⟩ <;> exact onUserReturn_quiet events notify
  | some task =>
    have quiet : task.signalPending = false := by simpa [ht] using h
    simp only [quiet, Bool.false_eq_true, ↓reduceIte]
    rcases interrupted with _ | ⟨_, _⟩ <;> exact onUserReturn_quiet events notify

abbrev profileCpu : Syscalls.CpuInfo := Engine.cpuInfo Machine.Profile.platform

theorem syscallNumber_eq (c : ThreadContext) :
    Engine.syscallNumber c = c.get .rax &&& 0xffffffff := by
  apply BitVec.eq_of_toNat_eq
  simp only [Engine.syscallNumber, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show BitVec.toNat (0xffffffff : BitVec 64) = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

def returned (s : KernelState) (e : SyscallEntry) (value : BitVec 64) (k : KernelData) :
    KernelState :=
  { (e.complete value).install s with CPL := 3, Next_IP := (e.complete value).RIP, external := k }

theorem restartCode?_eq_none_of_lt {value : BitVec 64} (h : value.toNat < 2 ^ 64 - 516) :
    Syscalls.Errno.restartCode? value = none := by
  unfold Syscalls.Errno.restartCode?
  rw [List.find?_eq_none]
  intro e he
  simp only [Syscalls.Errno.restartCodes, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [beq_iff_eq]
  rintro rfl
  revert h
  rcases he with rfl | rfl | rfl | rfl <;> decide

theorem Syscalls.Errno.result_toNat (e : Syscalls.Errno) : e.result.toNat = 2 ^ 64 - e.val := by
  obtain ⟨v, h1, h2⟩ := e
  simp only [Syscalls.Errno.result, BitVec.toNat_ofInt]
  have : (-Int.ofNat v) % ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) - v := by
    simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
    omega
  rw [this]
  omega

theorem Syscalls.Errno.result_inj {e c : Syscalls.Errno} (h : e.result = c.result) : e = c := by
  have := congrArg BitVec.toNat h
  rw [Syscalls.Errno.result_toNat, Syscalls.Errno.result_toNat] at this
  obtain ⟨v, h1, h2⟩ := e; obtain ⟨w, h3, h4⟩ := c
  simp only at this
  exact Subtype.ext (by simp only; omega)

theorem Syscalls.Errno.restart_cases {e : Syscalls.Errno} (h : Syscalls.Errno.restartCode? e.result ≠ none) :
    e = .ERESTARTSYS ∨ e = .ERESTARTNOINTR ∨ e = .ERESTARTNOHAND ∨ e = .ERESTART_RESTARTBLOCK := by
  unfold Syscalls.Errno.restartCode? at h
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  have mem := List.mem_of_find?_eq_some hc
  have eq := List.find?_some hc
  simp only [beq_iff_eq] at eq
  have := Syscalls.Errno.result_inj eq.symm
  subst this
  simpa [Syscalls.Errno.restartCodes] using mem

theorem not_restart_of {P : Syscalls.Errno → Prop} {e : Syscalls.Errno}
    (hP : P e) (no : ∀ c ∈ Syscalls.Errno.restartCodes, ¬P c) : Syscalls.Errno.restartCode? e.result = none := by
  cases h : Syscalls.Errno.restartCode? e.result with
  | none => rfl
  | some c =>
    exfalso
    have := Syscalls.Errno.restart_cases (e := e) (by rw [h]; simp)
    simp only [Syscalls.Errno.restartCodes, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at no
    rcases this with rfl | rfl | rfl | rfl
    · exact no.1 hP
    · exact no.2.1 hP
    · exact no.2.2.1 hP
    · exact no.2.2.2 hP

theorem restartCode?_ofNat {n : Nat} (h : n ≤ Syscalls.Files.maxRwCount) :
    Syscalls.Errno.restartCode? (BitVec.ofNat 64 n) = none :=
  restartCode?_eq_none_of_lt (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Syscalls.Files.maxRwCount at h; omega)]
    unfold Syscalls.Files.maxRwCount at h; omega)

theorem restartCode?_tid {t : Tid} (h : t.val ≤ pidMaxLimit) :
    Syscalls.Errno.restartCode? (BitVec.ofNat 64 t.val) = none :=
  restartCode?_eq_none_of_lt (by
    unfold pidMaxLimit at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)

theorem engine_reply_returns (s : KernelState) (t : Tid) (task task' : Task) (e e' : SyscallEntry)
    (answers : List Syscalls.Answer) (result : Syscalls.Result) (value : BitVec 64)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hphase : task.phase = .syscall e) (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok result)
    (hout : result.outcome = .returns value) (hrestart : Syscalls.Errno.restartCode? value = none)
    (hkcurrent : result.kernel.current = some t)
    (hktask : result.kernel.task? t = some task') (hkphase : task'.phase = .syscall e')
    (hksignals : task'.signalPending = false) (notify : task'.rseqNotify = false)
    (areas : Rseq.areasKept s.external result.kernel = true) :
    Engine.step Machine.Profile.platform s (.reply answers) =
      .next (returned s e' value (result.kernel.setTask t { task' with phase := .user }))
        result.events := by
  obtain ⟨call, hcall, hcalltask, hcallentry⟩ := pendingSyscall?_of hcurrent htask hphase
  obtain ⟨caller, hcaller, hcallertask, hcallerentry⟩ :=
    pendingSyscall?_of hkcurrent hktask hkphase
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcall]
  unfold Engine.replySyscall Engine.seccompVerdict
  simp only [hcalltask, hfilters, hcallentry, syscallNumber_eq, hexec]
  unfold Engine.completeSyscall Engine.resumeSyscall Engine.returnFromSyscall
  simp only [Rseq.guardTransition, areas, ↓reduceIte, hout, hrestart, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hcaller,
    hcallertask, hcallerentry]
  rw [deliverSignals_quiet ?_ ?_ _ none]
  · rfl
  · show ((result.kernel.setTask t { task' with phase := .user }).task? t).all _
    simp [task?_setTask]
    exact hksignals
  · show ((result.kernel.setTask t { task' with phase := .user }).task? t).all _
    simp [task?_setTask, notify]

theorem gap_ite_ne_next {condition : Prop} [Decidable condition] {left right : Gap}
    {s : KernelState} {events : List Event} :
    (if condition then Step.Result.gap left else .gap right) ≠ .next s events := by
  by_cases branch : condition <;> simp [branch]

#print axioms gap_ite_ne_next

theorem engine_reply_restart {s : KernelState} {t : Tid} {task : Task} {e : SyscallEntry}
    {answers : List Syscalls.Answer} {result : Syscalls.Result} {value : BitVec 64}
    {m : KernelState} {events : List Event}
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hphase : task.phase = .syscall e) (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok result)
    (hout : result.outcome = .returns value)
    (hstep : Engine.step Machine.Profile.platform s (.reply answers) = .next m events) :
    Syscalls.Errno.restartCode? value = none := by
  obtain ⟨call, hcall, hcalltask, hcallentry⟩ := pendingSyscall?_of hcurrent htask hphase
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hcall] at hstep
  unfold Engine.replySyscall Engine.seccompVerdict at hstep
  simp only [hcalltask, hfilters, hcallentry, syscallNumber_eq, hexec] at hstep
  unfold Engine.completeSyscall at hstep
  unfold Rseq.guardTransition at hstep
  split at hstep
  case isFalse => cases hstep
  simp only [hout] at hstep
  cases h : Syscalls.Errno.restartCode? value with
  | none => rfl
  | some c =>
    simp only [h, Option.isSome_some, ↓reduceIte] at hstep
    exact (gap_ite_ne_next hstep).elim

theorem engine_reply_exits (s : KernelState) (t : Tid) (task : Task) (e : SyscallEntry)
    (answers : List Syscalls.Answer) (result : Syscalls.Result)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hphase : task.phase = .syscall e) (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok result)
    (hout : result.outcome = .exits) (hgone : result.kernel.task? t = none)
    (hnone : result.kernel.current = none) (areas : Rseq.areasKept s.external result.kernel) :
    Engine.step Machine.Profile.platform s (.reply answers) =
      .next { s with external := result.kernel } result.events := by
  obtain ⟨call, hcall, hcalltask, hcallentry⟩ := pendingSyscall?_of hcurrent htask hphase
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcall]
  unfold Engine.replySyscall Engine.seccompVerdict
  simp only [hcalltask, hfilters, hcallentry, syscallNumber_eq, hexec]
  simp [Engine.completeSyscall, Rseq.guardTransition, areas, hout, hgone, hnone]

open Syscalls in
theorem engine_exit_stage (s : KernelState) (tid : Tid) (task : Task) (work : Task.ExitWork)
    (result : Result) (answers : List Answer)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo Machine.Profile.platform) = .ok result)
    (exits : result.outcome = .exits) (idle : result.kernel.current = none)
    (stillExiting : (result.kernel.task? tid).any (·.exitWork.isNone) = false)
    (areas : Rseq.areasKept s.external result.kernel) :
    Engine.step Machine.Profile.platform s (.reply answers) =
      .next { s with external := result.kernel } result.events := by
  obtain ⟨ref, htaskRef, saved⟩ := taskAt?_of_task? found
  have noPending : s.external.pendingSyscall? tid = none := by
    simp [KernelData.pendingSyscall?, htaskRef, saved, phase, Task.Phase.syscallEntry?]
  simp [Engine.step, current, noPending, found, phase, ran, Engine.completeSyscall, Rseq.guardTransition,
    areas, exits, idle, stillExiting]

theorem Agrees.reply_returns_currentSpace {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task task' : Task} {e : SyscallEntry}
    {value : BitVec 64} {k : KernelData} {answers : List Syscalls.Answer} {events : List Event}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task)
    (hengine : Engine.step Machine.Profile.platform x.machine (.reply answers) =
      .next (returned x.machine e value k) events)
    (hkcurrent : k.current = some t) (hktask : k.task? t = some task')
    (hkuser : task'.phase = .user) (hkspace : task'.space = task.space)
    (hkother : ∀ t', t' ≠ t → k.task? t' = x.machine.external.task? t')
    (hkcode : CodeInSpace img x.machine.external task.space → CodeInSpace img k task.space)
    (haddr : img.blockAddr f cont = some (e.complete value).RIP)
    (hready : ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body)
    (hhandler₀ : ¬HandlerAt x.machine.external t (e.complete value).RIP)
    (hhandler : ¬HandlerAt k t (e.complete value).RIP) :
    let th : Thread KernelData := ⟨f, cont, 0, ⟨argsOf (e.complete value), body, k⟩, s⟩
    let y : State img := ⟨returned x.machine e value k,
      setPosition (refreshAll k x.positions) t (some (.user th))⟩
    step img K x (.reply answers) = .next y events ∧ Agrees L y := by
  intro th y
  have hm : (returned x.machine e value k).external = k := rfl
  have hmcurrent : (returned x.machine e value k).external.current = some t := hkcurrent
  have hborn : born x (returned x.machine e value k) = x.positions := by
    funext t'
    unfold born
    cases hp : x.positions t' with
    | some pos => rfl
    | none =>
      by_cases ht : t' = t
      · subst ht; rw [hpos] at hp; exact nomatch hp
      · have : (returned x.machine e value k).external.task? t' =
            x.machine.external.task? t' := by rw [hm]; exact hkother t' ht
        simp only [this]
        cases x.machine.external.task? t' <;> rfl
  have hsettle : ∀ t', settleTask img K x.machine.external (returned x.machine e value k) t'
      (x.positions t') =
      some (y.positions t') := by
    intro t'
    by_cases ht : t' = t
    · subst ht
      simp only [y, setPosition_same, hpos]
      have hc : userContext? (returned x.machine e value k) t' task'.phase =
          some (e.complete value) := by
        rw [hkuser, userContext?_user hmcurrent]
        rfl
      rw [settleTask_user (by rw [hm]; exact hktask) hc (hready.readyIn _) (fun _ => rfl)
        fun h => HandlerEvidence.not_of hhandler₀ hhandler rfl h.2]
      simp only [Position.resume_kernel, hm, Resume.settle_cont (K := K) haddr,
        Thread.enter_of_blocks hF hb, Option.map_some]
      rfl
    · simp only [y]
      rw [setPosition_other _ _ ht]
      exact settleTask_others h ht hcurrent hmcurrent (by rw [hm]; exact hkother t' ht)
  have hok : MachineOk img (returned x.machine e value k) y.positions := by
    refine MachineOk.of_agrees h (setPosition_refreshAll_dom ⟨_, hpos⟩)
      (fun t' task₀ _ _ htask₀ => ?_) (fun sid hc shared => ?_)
      (fun hp => hp.install _ _ _ _) (fun hs => hs.install _ _ _ _)
    · rw [hm]
      by_cases ht : t' = t
      · subst ht
        rw [htask] at htask₀
        cases htask₀
        exact ⟨task', hktask, hkspace⟩
      · exact ⟨task₀, (hkother t' ht).trans htask₀, rfl⟩
    · obtain ⟨caller, found, space⟩ := shared t _ hpos
      obtain rfl := Option.some.inj (found.symm.trans htask)
      subst sid
      exact hkcode hc
  have hstep : step img K x (.reply answers) = .next y events := by
    simp only [step, hengine, nextPositions, ownPositions, hborn, Option.bind_some,
      settle_eq hsettle hok]
    rfl
  exact ⟨hstep, h.reply hstep⟩

theorem Agrees.reply_returns {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task task' : Task} {e : SyscallEntry}
    {value : BitVec 64} {k : KernelData} {answers : List Syscalls.Answer} {events : List Event}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task)
    (hengine : Engine.step Machine.Profile.platform x.machine (.reply answers) =
      .next (returned x.machine e value k) events)
    (hkcurrent : k.current = some t) (hktask : k.task? t = some task')
    (hkuser : task'.phase = .user) (hkspace : task'.space = task.space)
    (hkother : ∀ t', t' ≠ t → k.task? t' = x.machine.external.task? t')
    (hkcode : ∀ sid, CodeInSpace img x.machine.external sid → CodeInSpace img k sid)
    (haddr : img.blockAddr f cont = some (e.complete value).RIP)
    (hready : ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body)
    (hhandler₀ : ¬HandlerAt x.machine.external t (e.complete value).RIP)
    (hhandler : ¬HandlerAt k t (e.complete value).RIP) :
    let th : Thread KernelData := ⟨f, cont, 0, ⟨argsOf (e.complete value), body, k⟩, s⟩
    let y : State img := ⟨returned x.machine e value k,
      setPosition (refreshAll k x.positions) t (some (.user th))⟩
    step img K x (.reply answers) = .next y events ∧ Agrees L y := by
  exact h.reply_returns_currentSpace hcurrent hpos htask hengine hkcurrent hktask hkuser
    hkspace hkother (hkcode task.space) haddr hready hF hb hhandler₀ hhandler

structure ReturnsToCaller (img : Image KernelData) (k₀ k : KernelData) (t : Tid)
    (value a : BitVec 64) : Prop where
  current : k.current = some t
  caller : ∀ task, k₀.task? t = some task → ∃ task' e', k.task? t = some task' ∧
    task'.phase = .syscall e' ∧ task'.space = task.space ∧ (e'.complete value).RIP = a ∧
    ThreadReady (e'.complete value) ∧ task'.signalPending = false
  notify : ∀ task, k.task? t = some task → task.rseqNotify = false
  areas : Rseq.areasKept k₀ k = true
  others : ∀ t', t' ≠ t → k.task? t' = k₀.task? t'
  code : ∀ sid, CodeInSpace img k₀ sid → CodeInSpace img k sid
  handler₀ : ¬HandlerAt k₀ t a
  handler : ¬HandlerAt k t a
  restart : Syscalls.Errno.restartCode? value = none

theorem ReturnsToCaller.of_kept {k₀ k : KernelData} {t : Tid} {e : SyscallEntry}
    {value a : BitVec 64} (hcurrent : k.current = some t)
    (hpending : ∀ task, k₀.task? t = some task →
      task.phase = .syscall e ∧ task.signalPending = false)
    (htasks : k.tasks = k₀.tasks) (hspaces : k.spaces = k₀.spaces)
    (hbacking : k.backing = k₀.backing) (hprocesses : k.processes = k₀.processes)
    (hrip : (e.complete value).RIP = a) (hready : ThreadReady (e.complete value))
    (hhandler : ¬HandlerAt k₀ t a) (hrestart : Syscalls.Errno.restartCode? value = none)
    (notify : ∀ task, k₀.task? t = some task → task.rseqNotify = false) :
    ReturnsToCaller img k₀ k t value a where
  current := hcurrent
  caller task htask := ⟨task, e, by unfold KernelData.task?; rw [htasks]; exact htask,
    (hpending task htask).1, rfl, hrip, hready, (hpending task htask).2⟩
  notify task found := notify task (by simpa only [KernelData.task?, htasks] using found)
  areas := areasKept_of_memory hspaces hbacking
  others t' _ := by unfold KernelData.task?; rw [htasks]
  code _ hc := hc.of_eq hspaces hbacking
  handler₀ := hhandler
  handler h := hhandler ((HandlerAt.congr (by unfold KernelData.task?; rw [htasks])
    hprocesses).mp h)
  restart := hrestart

theorem ReturnsToCaller.of_setTask {k₀ : KernelData} {t : Tid} {task task' : Task}
    {e' : SyscallEntry} {value a : BitVec 64} (hcurrent : k₀.current = some t)
    (htask : k₀.task? t = some task) (hphase : task'.phase = .syscall e')
    (hspace : task'.space = task.space) (hrip : (e'.complete value).RIP = a)
    (hready : ThreadReady (e'.complete value)) (hsignals : task'.signalPending = false)
    (hprocess : task'.process = task.process) (hhandler : ¬HandlerAt k₀ t a)
    (hrestart : Syscalls.Errno.restartCode? value = none) (notify : task'.rseqNotify = false) :
    ReturnsToCaller img k₀ (k₀.setTask t task') t value a where
  current := hcurrent
  caller task₀ htask₀ := by
    rw [htask] at htask₀
    obtain rfl := Option.some.inj htask₀
    exact ⟨task', e', by rw [task?_setTask]; simp, hphase, hspace, hrip, hready, hsignals⟩
  notify other found := by
    rw [task?_setTask, ite_eq_left rfl] at found
    cases found; exact notify
  areas := areasKept_of_memory rfl rfl
  others t' ht := by rw [task?_setTask]; simp [Ne.symm ht]
  code _ hc := hc.of_eq rfl rfl
  handler₀ := hhandler
  handler h := hhandler ((HandlerAt.congr (k₀ := k₀) (k := k₀.setTask t task')
    (by rw [task?_setTask, htask]; simp [hprocess]) rfl).mp h)
  restart := hrestart

theorem ReturnsToCaller.of_backing {k₀ : KernelData} {t : Tid} {e : SyscallEntry}
    {backing : BackingStore} {value a : BitVec 64} (hcurrent : k₀.current = some t)
    (hpending : ∀ task, k₀.task? t = some task →
      task.phase = .syscall e ∧ task.signalPending = false)
    (hcode : ∀ sid (space : AddressSpace), k₀.space? sid = some space → ∀ x ∈ img.code,
      Memory.byte space backing x.1.toNat = Memory.byte space k₀.backing x.1.toNat)
    (hrip : (e.complete value).RIP = a) (hready : ThreadReady (e.complete value))
    (hhandler : ¬HandlerAt k₀ t a) (hrestart : Syscalls.Errno.restartCode? value = none)
    (notify : ∀ task, k₀.task? t = some task → task.rseqNotify = false)
    (areas : Rseq.areasKept k₀ { k₀ with backing }) :
    ReturnsToCaller img k₀ { k₀ with backing } t value a where
  current := hcurrent
  caller task htask := ⟨task, e, htask, (hpending task htask).1, rfl, hrip, hready,
    (hpending task htask).2⟩
  notify := notify
  areas := areas
  others _ _ := rfl
  code sid hc := by
    obtain ⟨space, hspace, hbytes⟩ := hc
    exact ⟨space, hspace, fun x hx => by
      obtain ⟨hlow, mapping, hmapping, hexec, hbyte⟩ := hbytes x hx
      exact ⟨hlow, mapping, hmapping, hexec, (hcode sid space hspace x hx).trans hbyte⟩⟩
  handler₀ := hhandler
  handler := hhandler
  restart := hrestart

theorem Agrees.reply_syscall {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {value a : BitVec 64} {answers : List Syscalls.Answer} {result : Syscalls.Result}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok result)
    (hout : result.outcome = .returns value)
    (heffect : ReturnsToCaller img x.machine.external result.kernel t value a)
    (haddr : img.blockAddr f cont = some a) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) :
    ∃ (task' : Task) (e' : SyscallEntry), result.kernel.task? t = some task' ∧
      task'.phase = .syscall e' ∧
      let k := result.kernel.setTask t { task' with phase := .user }
      let th : Thread KernelData := ⟨f, cont, 0, ⟨argsOf (e'.complete value), body, k⟩, s⟩
      let y : State img := ⟨returned x.machine e' value k,
        setPosition (refreshAll k x.positions) t (some (.user th))⟩
      step img K x (.reply answers) = .next y result.events ∧ Agrees L y := by
  obtain ⟨task', e', hktask, hkphase, hkspace, hrip, hready, hksignals⟩ :=
    heffect.caller task htask
  refine ⟨task', e', hktask, hkphase, ?_⟩
  have hengine := engine_reply_returns x.machine t task task' e e' answers result value hcurrent
    htask hphase hfilters hexec hout heffect.restart heffect.current hktask hkphase hksignals
    (heffect.notify _ hktask) heffect.areas
  refine h.reply_returns (task' := { task' with phase := .user }) hcurrent hpos htask hengine
    heffect.current (by rw [task?_setTask]; simp) rfl hkspace (fun t' ht => ?_)
    (fun sid hc => (heffect.code sid hc).of_eq rfl rfl) (by rw [hrip]; exact haddr) hready hF hb
    (by rw [hrip]; exact heffect.handler₀) (by
      rw [hrip]
      exact fun hh => heffect.handler ((HandlerAt.congr (k₀ := result.kernel)
        (k := result.kernel.setTask t { task' with phase := .user })
        (by rw [task?_setTask, hktask]; simp) rfl).mp hh))
  rw [task?_setTask]
  simp only [Ne.symm ht, ↓reduceIte]
  exact heffect.others t' ht

theorem Agrees.reply_kept {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {value : BitVec 64} {answers : List Syscalls.Answer} {result : Syscalls.Result}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = []) (hsignals : task.signalPending = false)
    (hexec : Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok result)
    (hout : result.outcome = .returns value)
    (hkcurrent : result.kernel.current = x.machine.external.current)
    (hktasks : result.kernel.tasks = x.machine.external.tasks)
    (hkspaces : result.kernel.spaces = x.machine.external.spaces)
    (hkbacking : result.kernel.backing = x.machine.external.backing)
    (hkprocesses : result.kernel.processes = x.machine.external.processes)
    (haddr : img.blockAddr f cont = some (e.complete value).RIP)
    (hready : ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body)
    (hhandler : ¬HandlerAt x.machine.external t (e.complete value).RIP)
    (hrestart : Syscalls.Errno.restartCode? value = none) (notify : task.rseqNotify = false) :
    let k := result.kernel.setTask t { task with phase := .user }
    let th : Thread KernelData := ⟨f, cont, 0, ⟨argsOf (e.complete value), body, k⟩, s⟩
    let y : State img := ⟨returned x.machine e value k,
      setPosition (refreshAll k x.positions) t (some (.user th))⟩
    step img K x (.reply answers) = .next y result.events ∧ Agrees L y := by
  have heffect : ReturnsToCaller img x.machine.external result.kernel t value
      (e.complete value).RIP :=
    ReturnsToCaller.of_kept (hkcurrent.trans hcurrent)
      (fun task' htask' => by rw [htask] at htask'; cases htask'; exact ⟨hphase, hsignals⟩)
      hktasks hkspaces hkbacking hkprocesses rfl hready hhandler hrestart
      (fun other found => by rw [htask] at found; cases found; exact notify)
  obtain ⟨task', e', hktask, hkphase, hstep⟩ :=
    h.reply_syscall hcurrent hpos htask hphase hfilters hexec hout heffect haddr hF hb
  have hlook : result.kernel.task? t = x.machine.external.task? t := by
    unfold KernelData.task?; rw [hktasks]
  obtain rfl : task' = task := Option.some.inj (hktask.symm.trans (hlook.trans htask))
  obtain rfl : e' = e := by
    rw [hphase] at hkphase
    exact (Task.Phase.syscall.inj hkphase).symm
  exact hstep

theorem Agrees.reply_backing {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {value : BitVec 64} {answers : List Syscalls.Answer} {backing : BackingStore}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = []) (hsignals : task.signalPending = false)
    (hexec : Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu =
        .ok ⟨.returns value, { x.machine.external with backing }, []⟩)
    (hcode : ∀ sid (space : AddressSpace), x.machine.external.space? sid = some space →
      ∀ b ∈ img.code,
        Memory.byte space backing b.1.toNat = Memory.byte space x.machine.external.backing b.1.toNat)
    (haddr : img.blockAddr f cont = some (e.complete value).RIP)
    (hready : ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body)
    (hhandler : ¬HandlerAt x.machine.external t (e.complete value).RIP)
    (hrestart : Syscalls.Errno.restartCode? value = none) (notify : task.rseqNotify = false)
    (areas : Rseq.areasKept x.machine.external { x.machine.external with backing }) :
    let k := { x.machine.external with backing }.setTask t { task with phase := .user }
    let th : Thread KernelData := ⟨f, cont, 0, ⟨argsOf (e.complete value), body, k⟩, s⟩
    let y : State img := ⟨returned x.machine e value k,
      setPosition (refreshAll k x.positions) t (some (.user th))⟩
    step img K x (.reply answers) = .next y [] ∧ Agrees L y := by
  have heffect : ReturnsToCaller img x.machine.external { x.machine.external with backing } t
      value (e.complete value).RIP :=
    ReturnsToCaller.of_backing hcurrent
      (fun task' htask' => by rw [htask] at htask'; cases htask'; exact ⟨hphase, hsignals⟩) hcode
      rfl hready hhandler hrestart
      (fun other found => by rw [htask] at found; cases found; exact notify) areas
  obtain ⟨task', e', hktask, hkphase, hstep⟩ :=
    h.reply_syscall hcurrent hpos htask hphase hfilters hexec rfl heffect haddr hF hb
  obtain rfl : task' = task := Option.some.inj (hktask.symm.trans htask)
  obtain rfl : e' = e := by
    rw [hphase] at hkphase
    exact (Task.Phase.syscall.inj hkphase).symm
  exact hstep

theorem Agrees.syscall_returns {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} {args : CFG.Values Value Reg.count} {mem : KernelData} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hfilters : task.seccompFilters = [])
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem (.block f site cont s))
    (hsys : KernelAt img.code x.machine.RIP .syscall)
    (haddr : img.blockAddr f cont = some (BitVec.add x.machine.RIP 2#64))
    (hF : img.func f = some F) (hb : F.blocks cont = some body) (inputs : StepInputs)
    {value : BitVec 64} {answers : List Syscalls.Answer} {result : Syscalls.Result}
    (hexec : Syscalls.execute (pending x.machine t task inputs.bits).external
      ((entryOf (attemptState x.machine inputs.bits)).context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments (entryOf (attemptState x.machine inputs.bits)).context) answers
        profileCpu =
        .ok result)
    (hout : result.outcome = .returns value)
    (heffect : ReturnsToCaller img (pending x.machine t task inputs.bits).external result.kernel t
      value (BitVec.add x.machine.RIP 2#64)) :
    let m := pending x.machine t task inputs.bits
    let y : State img :=
      ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel (.block f site cont s)))⟩
    step img K x (.run inputs) = .next y [] ∧
      ∃ (task' : Task) (e' : SyscallEntry), result.kernel.task? t = some task' ∧
        task'.phase = .syscall e' ∧
        let k := result.kernel.setTask t { task' with phase := .user }
        let th' : Thread KernelData := ⟨f, cont, 0, ⟨argsOf (e'.complete value), body, k⟩, s⟩
        let z : State img := ⟨returned m e' value k,
          setPosition (refreshAll k y.positions) t (some (.user th'))⟩
        step img K y (.reply answers) = .next z result.events ∧ Agrees L z := by
  intro m y
  obtain ⟨hrun, hy⟩ := h.run_syscall hcurrent hpos htask huser hstep hsys inputs
  obtain ⟨hytask, -⟩ := h.syscall_entered hcurrent hpos htask huser hsys inputs
  refine ⟨hrun, ?_⟩
  let e := entryOf (attemptState x.machine inputs.bits)
  exact hy.reply_syscall (x := y) (task := { task with phase := .syscall e }) hcurrent
    (setPosition_same _ _ _) hytask rfl hfilters hexec hout heffect haddr hF hb

end LinuxUserProofs.VM
