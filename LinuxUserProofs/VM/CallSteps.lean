import LinuxUserProofs.VM.ExitStaged
import LinuxUserProofs.VM.TimerProcess

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine

section Store

variable {img : Image KernelData}

def transferStore : CFG.Transfer Value KernelData Target Target.sig Reg.count → Option KernelData
  | .jump l => some l.store
  | .call l _ => some l.store
  | .returned o => some o.store
  | .stuck => none

theorem enter_store {f : Sym} {b : Nat} {args : CFG.Values Value Reg.count} {m : KernelData}
    {stack : List (Frame KernelData)} {t : Thread KernelData}
    (h : Thread.Outcome.ofOption (Thread.enter img f b args m stack) = .next t) :
    t.cursor.store = m := by
  obtain ⟨F, body, -, -, rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp h)
  rfl

theorem enterFn_store {f : Sym} {args : CFG.Values Value Reg.count} {m : KernelData}
    {stack : List (Frame KernelData)} {t : Thread KernelData}
    (h : Thread.Outcome.ofOption (Thread.enterFn img f args m stack) = .next t) :
    t.cursor.store = m := by
  obtain ⟨F, body, -, -, rfl⟩ := Thread.enterFn_eq_some (Thread.Outcome.ofOption_eq_next.mp h)
  rfl

theorem enterAt_store {a : BitVec 64} {args : CFG.Values Value Reg.count} {m : KernelData}
    {stack : List (Frame KernelData)} {t : Thread KernelData}
    (h : Thread.Outcome.ofOption (Thread.enterAt img a args m stack) = .next t) :
    t.cursor.store = m := by
  unfold Thread.enterAt at h
  split at h
  · cases h
  · exact enterFn_store h

theorem ret_store {s : List (Frame KernelData)} {o : CFG.Output Value KernelData Reg.count}
    {u : Thread KernelData} (h : Thread.ret img s o = .next u) : u.cursor.store = o.store := by
  cases s with
  | nil => cases h
  | cons frame rest =>
    cases frame with
    | call g k guard =>
      simp only [Thread.ret] at h
      split at h
      · exact enter_store h
      · cases h
    | restorer =>
      simp only [Thread.ret] at h
      split at h
      · exact enterAt_store h
      · cases h
    | signal r => cases h

theorem ret_ne_kernel {s : List (Frame KernelData)} {o : CFG.Output Value KernelData Reg.count}
    {args : CFG.Values Value Reg.count} {m : KernelData} {r : Resume KernelData} :
    Thread.ret img s o ≠ .kernel args m r := by
  cases s with
  | nil => simp [Thread.ret]
  | cons frame rest =>
    cases frame with
    | call g k guard =>
      simp only [Thread.ret]
      split <;> simp
    | restorer =>
      simp only [Thread.ret]
      split <;> simp
    | signal r => simp [Thread.ret]

theorem transfer_store {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    {tr : CFG.Transfer Value KernelData Target Target.sig Reg.count} {u : Thread KernelData}
    (h : Thread.transfer img f b stack tr = .next u) : transferStore tr = some u.cursor.store := by
  rcases tr with ⟨target, args, m⟩ | ⟨⟨target, args, m⟩, ⟨contTarget, kept, arity, guard⟩⟩ |
    o | _
  · cases target <;> simp only [Thread.transfer, transferStore] at h ⊢
    all_goals first
      | rw [enter_store h]
      | rw [enterFn_store h]
      | rw [enterAt_store h]
      | cases h
      | (split at h <;> cases h)
  · cases target <;> cases contTarget <;> simp only [Thread.transfer, transferStore] at h ⊢
    all_goals first
      | rw [enter_store h]
      | rw [enterFn_store h]
      | rw [enterAt_store h]
      | cases h
  · simp only [Thread.transfer, transferStore] at h ⊢
    rw [ret_store h]
  · cases h

theorem transfer_kernel_store {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    {tr : CFG.Transfer Value KernelData Target Target.sig Reg.count}
    {args : CFG.Values Value Reg.count} {m : KernelData} {r : Resume KernelData}
    (h : Thread.transfer img f b stack tr = .kernel args m r) : transferStore tr = some m := by
  rcases tr with ⟨target, args', m'⟩ | ⟨⟨target, args', m'⟩, ⟨contTarget, kept, arity, guard⟩⟩ |
    o | _
  · cases target <;> simp only [Thread.transfer, transferStore] at h ⊢
    all_goals first
      | exact absurd h Thread.Outcome.ofOption_ne_kernel
      | cases h
      | (split at h
         · cases h; rfl
         · cases h)
  · cases target <;> cases contTarget <;> simp only [Thread.transfer, transferStore] at h ⊢
    all_goals first
      | exact absurd h Thread.Outcome.ofOption_ne_kernel
      | (cases h; rfl)
      | cases h
  · exact absurd h ret_ne_kernel
  · cases h

theorem terminator_store {n : Nat} (code : X86.UserProcess.CodeMap)
    (terminator : Terminator Target Target.sig Reg.count n) (scope : CFG.Values Value n)
    (k k' : KernelData) (h : transferStore (terminator.eval (dialect code) scope k) = some k') :
    k' = k := by
  cases terminator with
  | br edge =>
    simp only [Terminator.eval, Edge.eval, transferStore, Option.some.injEq] at h; exact h.symm
  | condBr condition onTrue onFalse =>
    simp only [Terminator.eval] at h
    split at h <;>
      simp only [Edge.eval, transferStore, Option.some.injEq] at h <;> exact h.symm
  | switchBr i cases | switchCall i cases _ =>
    simp only [Terminator.eval] at h
    split at h <;> simp_all [transferStore, Edge.eval]
  | call callee cont =>
    simp only [Terminator.eval, Edge.eval, transferStore, Option.some.injEq] at h; exact h.symm
  | ret returned tag =>
    simp only [Terminator.eval, transferStore, Option.some.injEq] at h; exact h.symm

theorem body_eval_store {n : Nat} (code : X86.UserProcess.CodeMap) (body : Body KernelData n)
    (scope : CFG.Values Value n) (k k' : KernelData)
    (h : transferStore (body.eval (dialect code) scope k) = some k') :
    k' = { k with backing := k'.backing } := by
  induction body generalizing k with
  | letOp op operands next ih =>
    simp only [Block.eval, dialect] at h
    cases heval : op.eval code (scope.select operands) k with
    | none => simp only [heval, transferStore] at h; cases h
    | some result =>
      rcases result with ⟨value, k₁⟩
      simp only [heval] at h
      calc
        k' = { k₁ with backing := k'.backing } := ih _ k₁ h
        _ = { k with backing := k'.backing } := by
          rw [op_eval_backing code op _ k k₁ value heval]
  | terminate terminator =>
    rw [terminator_store code terminator scope k k' h]

theorem body_advance_store {n : Nat} (code : X86.UserProcess.CodeMap) {body : Body KernelData n}
    {count : Nat} {scope : CFG.Values Value n} {k : KernelData}
    {cursor : Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    (h : body.advance (dialect code) count scope k = some cursor) :
    cursor.store = { k with backing := cursor.store.backing } := by
  induction count generalizing n k with
  | zero =>
    simp only [Block.advance, Option.some.injEq] at h
    subst cursor
    rfl
  | succ count ih =>
    cases body with
    | terminate terminator =>
      simp only [Block.advance, Option.some.injEq] at h
      subst cursor
      rfl
    | letOp op operands next =>
      simp only [Block.advance, dialect] at h
      cases heval : op.eval code (scope.select operands) k with
      | none => simp only [heval] at h; cases h
      | some result =>
        rcases result with ⟨value, k₁⟩
        simp only [heval] at h
        calc
          cursor.store = { k₁ with backing := cursor.store.backing } := ih h
          _ = { k with backing := cursor.store.backing } := by
            rw [op_eval_backing code op _ k k₁ value heval]

theorem thread_step_store {t u : Thread KernelData} (h : t.step img = .next u) :
    u.cursor.store = { t.cursor.store with backing := u.cursor.store.backing } := by
  obtain ⟨F, hF⟩ := Thread.step_func h (by simp)
  by_cases hinside : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hF hinside] at h
    cases hadvance : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
    | none => simp only [hadvance] at h; cases h
    | some c =>
      simp only [hadvance, Thread.Outcome.next.injEq] at h
      subst u
      exact body_advance_store img.code hadvance
  · rw [Thread.step_last hF hinside] at h
    exact body_eval_store img.code _ _ _ _ (transfer_store h)

theorem thread_step_kernel_store {t : Thread KernelData} {args : CFG.Values Value Reg.count}
    {m : KernelData} {r : Resume KernelData} (h : t.step img = .kernel args m r) :
    m = { t.cursor.store with backing := m.backing } := by
  obtain ⟨F, hF⟩ := Thread.step_func h (by simp)
  by_cases hinside : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hF hinside] at h
    cases hadvance : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
    | none => simp only [hadvance] at h; cases h
    | some c => simp only [hadvance] at h; cases h
  · rw [Thread.step_last hF hinside] at h
    exact body_eval_store img.code _ _ _ _ (transfer_kernel_store h)

theorem stepsN_store {n : Nat} {t u : Thread KernelData} (h : StepsN img n t u) :
    u.cursor.store = { t.cursor.store with backing := u.cursor.store.backing } := by
  induction h with
  | zero => rfl
  | @succ n a b c hstep _ ih =>
    calc
      c.cursor.store = { b.cursor.store with backing := c.cursor.store.backing } := ih
      _ = { a.cursor.store with backing := c.cursor.store.backing } := by
        rw [thread_step_store hstep]

theorem stepsN_blockStep {F : Func KernelData} (t : Thread KernelData)
    (hF : img.func t.fn = some F) :
    ∃ k u, k ≤ (F.counts t.label).length - t.index ∧ StepsN img k t u ∧
      u.step img = t.blockStep img := by
  generalize hm : (F.counts t.label).length - t.index = m
  induction m generalizing t with
  | zero =>
    have hlt : ¬ t.index + 1 < (F.counts t.label).length := by omega
    exact ⟨0, t, Nat.le_refl _, .zero t,
      by rw [Thread.step_last hF hlt, Thread.blockStep_of_func hF]⟩
  | succ m ih =>
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hstep := Thread.step_inside hF hlt
      cases hadv : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
      | none =>
        refine ⟨0, t, Nat.zero_le _, .zero t, ?_⟩
        rw [hstep, hadv, Thread.blockStep_of_func hF, Cursor.finish_of_advance_none hadv]
        rfl
      | some c =>
        rw [hadv] at hstep
        obtain ⟨k, u, hk, hr, hu⟩ := ih { t with index := t.index + 1, cursor := c } hF
          (by show (F.counts t.label).length - (t.index + 1) = m; omega)
        refine ⟨k + 1, u, by omega, .succ hstep hr, ?_⟩
        rw [hu, Thread.blockStep_of_func (t := { t with index := t.index + 1, cursor := c }) hF,
          Thread.blockStep_of_func hF]
        show Thread.transfer img t.fn t.label t.stack (c.finish (dialect img.code)) = _
        rw [Cursor.finish_of_advance hadv]
    · exact ⟨0, t, Nat.zero_le _, .zero t,
        by rw [Thread.step_last hF hlt, Thread.blockStep_of_func hF]⟩

theorem stepsN_of_blockStep_append {F : Func KernelData} {t u : Thread KernelData}
    (hF : img.func t.fn = some F) (h : t.blockStep img = .next u) (s : List (Frame KernelData)) :
    StepsN img (max 1 ((F.counts t.label).length - t.index)) (t.withStack (t.stack ++ s))
      (u.withStack (u.stack ++ s)) :=
  StepsN.of_blockStep (t := t.withStack (t.stack ++ s)) hF (Thread.blockStep_append_next h s)

end Store

section Calls

variable {img : Image KernelData} {K : Knows} {α : Type}

structure ReplyEvery (K : Knows) (tid : Tid) (y : State img) : Prop where
  some : ∃ answers z, (linuxUserVM img K).step y (.reply answers) = .next z []
  every : ∀ answers, (linuxUserVM img K).step y (.reply answers) = .reject ∨
    ∃ z u, (linuxUserVM img K).step y (.reply answers) = .next z [] ∧ Running z tid u ∧
      OnlyTask z.machine tid ∧ armedCount z.machine.external ≤ armedCount y.machine.external ∧
      z.machine.external.processes = y.machine.external.processes

theorem PhaseChanged.processes {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t) :
    k'.processes = k.processes := by
  obtain ⟨task, phase, -, -, -, rfl⟩ := h
  rfl

structure CallAt (L : Lifting img K) (tid : Tid) (args : CFG.Values Value Reg.count)
    (F : Func KernelData) (f : Sym) (site cont : Nat) (s : List (Frame KernelData))
    (P : KernelData → Prop) (y : State img) (regs : CFG.Values Value Reg.count)
    (k₀ : KernelData) : Prop where
  agrees : Agrees L y
  pending : PendingCall y tid f site cont s regs
  number : callNumber regs = callNumber args
  live : ∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = args[i]
  alone : OnlyTask y.machine tid
  ready : P k₀
  phase : PhaseChanged k₀ y.machine.external tid

def TaskAlone (k : KernelData) (tid : Tid) : Prop :=
  ∀ t' task, k.task? t' = some task → t' = tid

theorem TaskAlone.onlyTask {s : KernelState} {tid : Tid} (h : TaskAlone s.external tid) :
    OnlyTask s tid :=
  h

theorem TaskAlone.of_tasks {k k' : KernelData} {tid : Tid} (h : TaskAlone k tid)
    (tasks : k'.tasks = k.tasks) : TaskAlone k' tid := by
  intro t' task found
  exact h t' task (by simpa only [KernelData.task?, tasks] using found)

theorem CallAt.taskAlone {L : Lifting img K} {tid : Tid} {args : CFG.Values Value Reg.count}
    {F : Func KernelData} {f : Sym} {site cont : Nat} {s : List (Frame KernelData)}
    {P : KernelData → Prop} {y : State img} {regs : CFG.Values Value Reg.count} {k₀ : KernelData}
    (h : CallAt L tid args F f site cont s P y regs k₀) : TaskAlone y.machine.external tid :=
  h.alone

theorem TaskAlone.phaseChanged {k k' : KernelData} {tid : Tid} (h : TaskAlone k tid)
    (hc : PhaseChanged k k' tid) : TaskAlone k' tid := by
  obtain ⟨task, phase, -, -, -, rfl⟩ := hc
  intro t' task' found
  by_cases e : tid = t'
  · exact e.symm
  · simp only [LinuxUserProofs.task?_setTask, e, ↓reduceIte] at found
    exact h t' task' found

theorem TaskAlone.step {tid : Tid} {t u : Thread KernelData} (h : t.step img = .next u)
    (alone : TaskAlone t.cursor.store tid) : TaskAlone u.cursor.store tid := by
  rw [thread_step_store h]
  exact alone

theorem TaskAlone.stepsN {tid : Tid} {n : Nat} {t u : Thread KernelData} (h : StepsN img n t u)
    (alone : TaskAlone t.cursor.store tid) : TaskAlone u.cursor.store tid := by
  rw [stepsN_store h]
  exact alone

inductive CallSteps (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Keep : (KernelData → Prop) → Prop) (Q : List α → Thread KernelData → Prop) :
    Nat → List α → Thread KernelData → Prop where
  | stop {n : Nat} {acc : List α} {t : Thread KernelData} (h : Q acc t) :
      CallSteps L tid obs Keep Q n acc t
  | step {n : Nat} {acc : List α} {t u : Thread KernelData} (h : t.step img = .next u)
      (tail : CallSteps L tid obs Keep Q n acc u) : CallSteps L tid obs Keep Q (n + 1) acc t
  | call {n : Nat} {acc : List α} {t : Thread KernelData} {args : CFG.Values Value Reg.count}
      {m : KernelData} {f : Sym} {F : Func KernelData} {site cont : Nat}
      {s : List (Frame KernelData)} (P : KernelData → Prop) (keep : Keep P)
      (h : t.step img = .kernel args m (.block f site cont s)) (hsite : SysCall img f F site cont)
      (ready : P t.cursor.store)
      (reply : ∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → ReplyEvery K tid y)
      (tail : ∀ y regs k₀ answers z u, CallAt L tid args F f site cont s P y regs k₀ →
        (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u →
        CallSteps L tid obs Keep Q n (acc ++ obs y.machine (.reply answers)) u) :
      CallSteps L tid obs Keep Q (n + 2) acc t

variable {L : Lifting img K} {tid : Tid} {obs : KernelState → Decision → List α}
  {Keep : (KernelData → Prop) → Prop} {Q : List α → Thread KernelData → Prop}

theorem CallSteps.mono {n n' : Nat} {acc : List α} {t : Thread KernelData}
    (h : CallSteps L tid obs Keep Q n acc t) (hn : n ≤ n') :
    CallSteps L tid obs Keep Q n' acc t := by
  induction h generalizing n' with
  | stop hq => exact .stop hq
  | step hs _ ih =>
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
    exact .step hs (ih (by omega))
  | call P keep hs hsite ready reply _ ih =>
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 2 := ⟨n' - 2, by omega⟩
    exact .call P keep hs hsite ready reply fun y regs k₀ answers z u hc hz hr =>
      ih y regs k₀ answers z u hc hz hr (by omega)

theorem CallSteps.steps {k n : Nat} {acc : List α} {t u : Thread KernelData}
    (hs : StepsN img k t u) (h : CallSteps L tid obs Keep Q n acc u) :
    CallSteps L tid obs Keep Q (k + n) acc t := by
  induction hs with
  | zero => simpa using h
  | @succ k a b c hstep _ ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    exact .step hstep (ih h)

theorem CallSteps.imp {Q' : List α → Thread KernelData → Prop} {n : Nat} {acc : List α}
    {t : Thread KernelData} (h : CallSteps L tid obs Keep Q n acc t)
    (hQ : ∀ acc u, Q acc u → Q' acc u) : CallSteps L tid obs Keep Q' n acc t := by
  induction h with
  | stop hq => exact .stop (hQ _ _ hq)
  | step hs _ ih => exact .step hs ih
  | call P keep hs hsite ready reply _ ih => exact .call P keep hs hsite ready reply ih

theorem CallSteps.bind {Q' : List α → Thread KernelData → Prop} {n m : Nat} {acc : List α}
    {t : Thread KernelData} (h : CallSteps L tid obs Keep Q n acc t)
    (hQ : ∀ acc u, Q acc u → CallSteps L tid obs Keep Q' m acc u) :
    CallSteps L tid obs Keep Q' (n + m) acc t := by
  induction h with
  | stop hq => exact (hQ _ _ hq).mono (by omega)
  | @step n' _ _ _ hs _ ih =>
    rw [show n' + 1 + m = (n' + m) + 1 by omega]
    exact .step hs ih
  | @call n' _ _ _ _ _ _ _ _ _ P keep hs hsite ready reply _ ih =>
    rw [show n' + 2 + m = (n' + m) + 2 by omega]
    exact .call P keep hs hsite ready reply ih

theorem Running.thread_eq {x : State img} {u u' : Thread KernelData} (h : Running x tid u)
    (h' : Running x tid u') : u = u' := by
  have := h.position.symm.trans h'.position
  simp only [Option.some.injEq, Position.user.injEq] at this
  exact this

theorem CallSteps.call_of {n : Nat} {acc : List α} {t : Thread KernelData}
    {args : CFG.Values Value Reg.count} {m : KernelData} {f : Sym} {F : Func KernelData}
    {site cont : Nat} {s : List (Frame KernelData)} (P : KernelData → Prop) (keep : Keep P)
    (h : t.step img = .kernel args m (.block f site cont s)) (hsite : SysCall img f F site cont)
    (ready : P t.cursor.store)
    (hreply : ∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ →
      (∃ answers z, (linuxUserVM img K).step y (.reply answers) = .next z []) ∧
      ∀ answers, (linuxUserVM img K).step y (.reply answers) = .reject ∨
        ∃ z u, (linuxUserVM img K).step y (.reply answers) = .next z [] ∧ Running z tid u ∧
          OnlyTask z.machine tid ∧ armedCount z.machine.external ≤ armedCount y.machine.external ∧
          z.machine.external.processes = y.machine.external.processes ∧
          CallSteps L tid obs Keep Q n (acc ++ obs y.machine (.reply answers)) u) :
    CallSteps L tid obs Keep Q (n + 2) acc t := by
  refine .call P keep h hsite ready
    (fun y regs k₀ hc => ⟨(hreply y regs k₀ hc).1, fun answers => ?_⟩)
    (fun y regs k₀ answers z u hc hz hr => ?_)
  · rcases (hreply y regs k₀ hc).2 answers with hr | ⟨z, u, hz, hrun, halone, harmed, hkept, -⟩
    · exact .inl hr
    · exact .inr ⟨z, u, hz, hrun, halone, harmed, hkept⟩
  · rcases (hreply y regs k₀ hc).2 answers with hrej | ⟨z', u', hz', hrun', -, -, -, hsteps⟩
    · rw [hrej] at hz; cases hz
    · rw [hz] at hz'
      cases hz'
      rwa [hr.thread_eq hrun']

end Calls

section Game

variable {img : Image KernelData} {K : Knows} {α : Type}

def PendingCalls (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Keep : (KernelData → Prop) → Prop) (next : List α → Thread KernelData → Prop)
    (acc : List α) (x : State img) : Prop :=
  ∃ (args : CFG.Values Value Reg.count) (F : Func KernelData) (f : Sym) (site cont : Nat)
    (s : List (Frame KernelData)) (P : KernelData → Prop) (regs : CFG.Values Value Reg.count)
    (k₀ : KernelData), Keep P ∧ CallAt L tid args F f site cont s P x regs k₀ ∧
    (∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → ReplyEvery K tid y) ∧
    ∀ y regs k₀ answers z u, CallAt L tid args F f site cont s P y regs k₀ →
      (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u →
      next (acc ++ obs y.machine (.reply answers)) u

def PendingSteps (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Keep : (KernelData → Prop) → Prop) (Q : List α → Thread KernelData → Prop) (n : Nat)
    (acc : List α) (x : State img) : Prop :=
  PendingCalls L tid obs Keep (CallSteps L tid obs Keep Q n) acc x

def CallsHold (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Keep : (KernelData → Prop) → Prop) (Q : Nat → List α → Thread KernelData → Prop)
    (x : State img) (acc : List α) (b : Nat) : Prop :=
  NoExternalZombie x.machine.external ∧
  ((∃ th n, Running x tid th ∧ OnlyTask x.machine tid ∧ n ≤ b ∧
    CallSteps L tid obs Keep (Q (b - n)) n acc th) ∨
  ∃ n, n + 1 ≤ b ∧ PendingSteps L tid obs Keep (Q (b - (n + 1))) n acc x)

theorem StepOk.budget {obs : KernelState → Decision → List α}
    {Holds : State img → List Event → List α → Nat → Prop}
    {Done : State img → List Event → List α → Prop} {x : State img} {evs : List Event}
    {acc : List α} {b b' : Nat} {d : Decision}
    (h : (linuxUserVM img K).StepOk exitStops productive (fun x d => obs x.machine d) Holds Done x
      evs acc b d) (hb : b ≤ b') :
    (linuxUserVM img K).StepOk exitStops productive (fun x d => obs x.machine d) Holds Done x evs
      acc b' d := by
  unfold DecisionSemantics.StepOk at h ⊢
  split at h
  · trivial
  · exact h
  · rename_i y events _
    cases hs : exitStops events with
    | true => simp only [hs, ↓reduceIte] at h ⊢; exact h
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨b'', hb'', hcost⟩ := h
      exact ⟨b'', hb'', by omega⟩

variable (G : Image.Instrs engineMachine img) {obs : KernelState → Decision → List α}

def ProcessControl.leadCalls (C : ProcessControl G.lifting programDecision obs) (tid : Tid)
    (Keep : (KernelData → Prop) → Prop)
    (Q : List Event → Nat → List α → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = []) :
    ProcessControl G.lifting programDecision obs where
  Holds x evs acc b := C.Holds x evs acc b ∨ CallsHold G.lifting tid obs Keep (Q evs) x acc b
  Done := C.Done
  step x evs acc b d ha hx hd := by
    rcases hx with hc | ⟨hzombies, ⟨th, n, hrun, halone, hn, hsteps⟩ |
      ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep, hcall, hreply, htail⟩⟩
    · exact StepOk.mono (C.step x evs acc b d ha hc hd) fun _ _ _ _ h => .inl h
    · cases hsteps with
      | stop hq =>
        exact StepOk.budget (StepOk.mono (C.step x evs acc (b - n) d ha
          (hterminal x evs acc (b - n) th ha hrun halone hq) hd) fun _ _ _ _ h => .inl h)
          (Nat.sub_le b n)
      | @step n' _ _ th' hs hrest =>
        unfold DecisionSemantics.StepOk
        rcases ha.lone_running G hrun halone hs d with hrej | ⟨rfl, hvm⟩ |
          ⟨inputs, y, rfl, hvm, hrun', -, halone', same⟩ | ⟨file, answers, rfl, -⟩ |
          ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
        · rw [hrej]; trivial
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hschedObs]
          exact ⟨b, .inr ⟨hzombies, .inl ⟨th, n' + 1, hrun, halone, hn, .step hs hrest⟩⟩,
            by simp [costOf, productive]⟩
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hrunObs]
          refine ⟨b - 1, .inr ⟨hzombies.of_processes same.processes,
            .inl ⟨th', n', hrun', halone', by omega, ?_⟩⟩,
            by simp only [costOf, productive, ↓reduceIte]; omega⟩
          rwa [show b - 1 - n' = b - (n' + 1) by omega]
        · exact hd.elim
        · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
        · exact hd.elim
        · exact hd.elim
      | @call n' _ _ args m f F site cont s P keep hs hsite ready reply tail =>
        unfold DecisionSemantics.StepOk
        rcases ha.lone_call G hrun halone hs hsite d with hrej | ⟨rfl, hvm⟩ |
          ⟨inputs, y, rfl, hvm, hy, halone', hphase, regs, hp, hnum, hlive⟩ |
          ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
        · rw [hrej]; trivial
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hschedObs]
          exact ⟨b, .inr ⟨hzombies, .inl ⟨th, n' + 2, hrun, halone, hn,
            .call P keep hs hsite ready reply tail⟩⟩, by simp [costOf, productive]⟩
        · rw [hvm]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            hrunObs]
          have hstore : th.cursor.store = x.machine.external := by
            obtain ⟨task, htask, huser⟩ := hrun.user
            exact ((ha.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
          have hc : CallAt G.lifting tid args F f site cont s P y regs x.machine.external :=
            ⟨hy, hp, hnum, hlive, halone', hstore ▸ ready, hphase⟩
          refine ⟨b - 1, .inr ⟨hzombies.of_processes hphase.processes,
            .inr ⟨n', by omega, args, F, f, site, cont, s, P, regs,
            x.machine.external, keep, hc, reply, fun y' regs' k₀' answers z u hc' hz hr => ?_⟩⟩,
            by simp only [costOf, productive, ↓reduceIte]; omega⟩
          rw [show b - 1 - (n' + 1) = b - (n' + 2) by omega]
          exact tail y' regs' k₀' answers z u hc' hz hr
        · exact hd.elim
        · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
        · exact hd.elim
        · exact hd.elim
    · unfold DecisionSemantics.StepOk
      rcases hcall.pending.any hcall.agrees d with hrej | ⟨rfl, hvm⟩ | ⟨answers, rfl⟩ |
        ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [hrej]; trivial
      · rw [hvm]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          hschedObs]
        exact ⟨b, .inr ⟨hzombies, .inr ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep,
          hcall, hreply, htail⟩⟩, by simp [costOf, productive]⟩
      · rcases (hreply x regs k₀ hcall).every answers with hrej |
          ⟨z, u, hz, hrun, halone, -, hprocesses⟩
        · rw [hrej]; trivial
        · rw [hz]
          simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          refine ⟨b - 1, .inr ⟨hzombies.of_processes hprocesses,
            .inl ⟨u, n, hrun, halone, by omega, ?_⟩⟩,
            by simp only [costOf, productive, ↓reduceIte]; omega⟩
          rw [show b - 1 - n = b - (n + 1) by omega]
          exact htail x regs k₀ answers z u hcall hz hrun
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
      · exact hd.elim
      · exact hd.elim
  advance x evs acc b ha hx := by
    rcases hx with hc | ⟨-, ⟨th, n, hrun, halone, hn, hsteps⟩ |
      ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep, hcall, hreply, htail⟩⟩
    · exact C.advance _ _ _ _ ha hc
    · cases hsteps with
      | stop hq => exact C.advance _ _ _ _ ha (hterminal x evs acc _ th ha hrun halone hq)
      | step hs _ =>
        obtain ⟨y, hvm, -, -⟩ := G.run_step hs ha hrun {}
        exact DecisionSemantics.advancesFrom_step _ _ _ (d := .run {}) trivial hvm (.inl rfl)
      | call P keep hs hsite =>
        obtain ⟨y, hvm, -⟩ := ha.run_call G hrun hs hsite {}
        exact DecisionSemantics.advancesFrom_step _ _ _ (d := .run {}) trivial hvm (.inl rfl)
    · obtain ⟨answers, z, hz⟩ := (hreply x regs k₀ hcall).some
      exact DecisionSemantics.advancesFrom_step _ _ _ (d := .reply answers) trivial hz (.inl rfl)

section LeadCalls

variable {C : ProcessControl G.lifting programDecision obs} {tid : Tid}
  {Keep : (KernelData → Prop) → Prop} {Q : List Event → Nat → List α → Thread KernelData → Prop}
  {hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
    OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b}
  {hrunObs : ∀ s inputs, obs s (.run inputs) = []}
  {hschedObs : ∀ s t, obs s (.schedule t) = []}

theorem ProcessControl.leadCalls_holds {x : State img} {evs : List Event} {acc : List α}
    {b n : Nat} {th : Thread KernelData} (hrun : Running x tid th) (halone : OnlyTask x.machine tid)
    (hzombies : NoExternalZombie x.machine.external)
    (h : CallSteps G.lifting tid obs Keep (Q evs b) n acc th) :
    (C.leadCalls G tid Keep Q hterminal hrunObs hschedObs).Holds x evs acc (b + n) :=
  .inr ⟨hzombies, .inl ⟨th, n, hrun, halone, by omega, by rwa [Nat.add_sub_cancel]⟩⟩

theorem ProcessControl.leadCalls_count
    (hcount : ∀ x evs acc n d y events, Agrees G.lifting x → C.Holds x evs acc n →
      programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external) :
    ∀ x evs acc n d y events, Agrees G.lifting x →
      (C.leadCalls G tid Keep Q hterminal hrunObs hschedObs).Holds x evs acc n →
      programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external := by
  intro x evs acc b d y events ha hx hd hstep
  rcases hx with hc | ⟨hzombies, ⟨th, n, hrun, halone, hn, hsteps⟩ |
    ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep, hcall, hreply, htail⟩⟩
  · exact hcount x evs acc b d y events ha hc hd hstep
  · cases hsteps with
    | stop hq =>
      exact hcount x evs acc _ d y events ha (hterminal x evs acc _ th ha hrun halone hq) hd hstep
    | step hs _ => exact ha.lone_running_armedCount G hrun halone hs hd hstep
    | call P keep hs hsite =>
      rcases ha.lone_call G hrun halone hs hsite d with hrej | ⟨-, hvm⟩ |
        ⟨inputs, z, rfl, hvm, -, -, hphase, -⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [hrej] at hstep; cases hstep
      · rw [hvm] at hstep; cases hstep; exact Nat.le_refl _
      · rw [hvm] at hstep
        cases hstep
        obtain ⟨task, phase, -, -, -, heq⟩ := hphase
        rw [heq]
        exact Nat.le_refl _
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
      · exact hd.elim
      · exact hd.elim
  · rcases hcall.pending.any hcall.agrees d with hrej | ⟨-, hvm⟩ | ⟨answers, rfl⟩ |
      ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · rw [hrej] at hstep; cases hstep
    · rw [hvm] at hstep; cases hstep; exact Nat.le_refl _
    · rcases (hreply x regs k₀ hcall).every answers with hrej | ⟨z, u, hz, -, -, harmed, -⟩
      · rw [hrej] at hstep; cases hstep
      · rw [hz] at hstep
        cases hstep
        exact harmed
    · exact hd.elim
    · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
    · exact hd.elim
    · exact hd.elim

def ExpiryKeeps (P : KernelData → Prop) : Prop :=
  ∀ k file opened state deadline time, k.openFiles.openFiles.get? file = some opened →
    opened.target = .timerfd state → state.timer = .armed deadline → P k →
    P (expiredKernel k file state deadline time)

theorem ExpiryKeeps.armed {P : KernelData → Prop} (h : ExpiryKeeps P) {k file state deadline}
    (armed : ArmedTimer k file state deadline) (time : TimeState) (hp : P k) :
    P (expiredKernel k file state deadline time) := by
  obtain ⟨opened, found, target, harmed⟩ := armed
  exact h k file opened state deadline time found target harmed hp

theorem ExpiryKeeps.of_armed {P : KernelData → Prop}
    (h : ∀ k file state deadline time, ArmedTimer k file state deadline → P k →
      P (expiredKernel k file state deadline time)) : ExpiryKeeps P :=
  fun k file _ state deadline time found target armed hp =>
    h k file state deadline time (.intro found target armed) hp

theorem ExpiryKeeps.along {P : KernelData → Prop} (keeps : ExpiryKeeps P)
    {k k'} (times : TimersExpired k k') (h : P k) : P k' := by
  induction times with
  | refl => exact h
  | expire time found target armed rest ih => exact ih (keeps _ _ _ _ _ time found target armed h)

theorem expiredKernel_setTask (k : KernelData) (t : Tid) (task : Task) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    expiredKernel (k.setTask t task) file state deadline time =
      (expiredKernel k file state deadline time).setTask t task := rfl

theorem PhaseChanged.expired {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t)
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    PhaseChanged (expiredKernel k file state deadline time)
      (expiredKernel k' file state deadline time) t := by
  obtain ⟨task, phase, htask, hruns, hruns', rfl⟩ := h
  exact ⟨task, phase, by rw [expiredKernel_task?]; exact htask, hruns, hruns',
    expiredKernel_setTask _ _ _ _ _ _ _⟩

theorem CallAt.expired {tid : Tid} {args : CFG.Values Value Reg.count} {F : Func KernelData}
    {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {P : KernelData → Prop}
    {x : State img} {regs : CFG.Values Value Reg.count} {k₀ : KernelData}
    (h : CallAt G.lifting tid args F f site cont s P x regs k₀) (hkeep : ExpiryKeeps P)
    {file : OpenFileId} {opened : OpenFile} {state : Timerfd.State} {deadline : Deadline}
    (time : TimeState) (hf : x.machine.external.openFiles.openFiles.get? file = some opened)
    (ht : opened.target = .timerfd state) (hs : state.timer = .armed deadline) :
    CallAt G.lifting tid args F f site cont s P (expiredState x file state deadline time) regs
      (expiredKernel k₀ file state deadline time) := by
  have hf₀ : k₀.openFiles.openFiles.get? file = some opened := by
    obtain ⟨task, phase, -, -, -, heq⟩ := h.phase
    rw [heq] at hf
    exact hf
  exact ⟨h.agrees.expired file state deadline time, h.pending.expired file state deadline time,
    h.number, h.live, onlyTask_expiredKernel h.alone file state deadline time,
    hkeep k₀ file opened state deadline time hf₀ ht hs h.ready,
    h.phase.expired file state deadline time⟩

theorem ProcessControl.leadCalls_stable
    {Q : List Event → Nat → List α → Thread KernelData → Prop}
    {hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b}
    (hstable : ∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
      C.Holds x evs acc n → x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds (expiredState x file state deadline time) evs acc n)
    (hsegment : ∀ (x : State img) evs b n acc th file opened state deadline time,
      Agrees G.lifting x → Running x tid th → OnlyTask x.machine tid →
      CallSteps G.lifting tid obs ExpiryKeeps (Q evs b) n acc th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      CallSteps G.lifting tid obs ExpiryKeeps (Q evs b) n acc
        (th.withStore (expiredKernel th.cursor.store file state deadline time)))
    :
    ∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
      (C.leadCalls G tid ExpiryKeeps Q hterminal hrunObs hschedObs).Holds x evs acc n →
      x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      (C.leadCalls G tid ExpiryKeeps Q hterminal hrunObs hschedObs).Holds
        (expiredState x file state deadline time) evs acc n := by
  intro x evs acc b file opened state deadline time ha hx hf ht hs
  rcases hx with hc | ⟨hzombies, ⟨th, n, hrun, halone, hn, hsteps⟩ |
    ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep, hcall, hreply, htail⟩⟩
  · exact .inl (hstable x evs acc b file opened state deadline time ha hc hf ht hs)
  · have hstore : th.cursor.store = x.machine.external := by
      obtain ⟨task, htask, huser⟩ := hrun.user
      exact ((ha.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
    have hsteps' := hsegment x evs _ n acc th file opened state deadline time ha hrun halone hsteps
      (by rw [hstore]; exact hf) ht hs
    rw [hstore] at hsteps'
    exact .inr ⟨hzombies.of_processes rfl, .inl ⟨_, n, hrun.expired file state deadline time,
      onlyTask_expiredKernel halone file state deadline time, hn, hsteps'⟩⟩
  · exact .inr ⟨hzombies.of_processes rfl, .inr ⟨n, hn, args, F, f, site, cont, s, P, regs, _,
      hkeep, hcall.expired G hkeep time hf ht hs, hreply, htail⟩⟩

theorem armedCount_eq_zero {k : KernelData} (h : NoArmedTimer k) : armedCount k = 0 := by
  unfold LinuxUserProofs.VM.armedCount
  have hempty : (armedTimers k).isEmpty = true := by
    rw [Std.TreeMap.isEmpty_iff_forall_not_mem]
    intro id hmem
    rw [Std.TreeMap.mem_iff_isSome_getElem?] at hmem
    simp only [armedTimers, Std.TreeMap.getElem?_filter'] at hmem
    cases hf : k.openFiles.openFiles[id]? with
    | none => simp [hf] at hmem
    | some file =>
      rw [hf] at hmem
      simp only [Option.isSome_filter, Option.any_some] at hmem
      unfold isArmed at hmem
      split at hmem
      · rename_i state ht
        split at hmem
        · rename_i deadline hs
          exact h id file state deadline (by rw [Std.TreeMap.get?_eq_getElem?]; exact hf) ht hs
        · cases hmem
      · cases hmem
  rw [Std.TreeMap.isEmpty_eq_size_eq_zero] at hempty
  simpa using hempty

theorem noArmedTimer_of_armedCount {k : KernelData} (h : armedCount k = 0) : NoArmedTimer k := by
  intro id file state deadline hf ht hs
  have hget : (armedTimers k)[id]? = some file := by
    rw [Std.TreeMap.get?_eq_getElem?] at hf
    simp [armedTimers, hf, isArmed, ht, hs]
  have hc : (armedTimers k).contains id = true := by
    simp only [Std.TreeMap.contains_eq_isSome_getElem?, hget, Option.isSome_some]
  have hn := Std.TreeMap.isEmpty_eq_false_of_contains hc
  rw [Std.TreeMap.isEmpty_eq_size_eq_zero] at hn
  unfold LinuxUserProofs.VM.armedCount at h
  simp [h] at hn

def ProcessControl.unarmed {L : Lifting img K} (C : ProcessControl L programDecision obs)
    (hkeep : ∀ x evs acc b d y events, Agrees L x → C.Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img K).step x d = .next y events → NoArmedTimer y.machine.external) :
    ProcessControl L NonNetwork obs where
  Holds x evs acc b := C.Holds x evs acc b ∧ NoArmedTimer x.machine.external
  Done := C.Done
  step x evs acc b d ha h nonNetwork := by
    by_cases hp : programDecision d
    · have hc := C.step x evs acc b d ha h.1 hp
      unfold DecisionSemantics.StepOk at hc ⊢
      cases hs : (linuxUserVM img K).step x d with
      | reject => trivial
      | stuck => rw [hs] at hc; exact hc
      | next y events =>
        rw [hs] at hc
        have hy := hkeep x evs acc b d y events ha h.1 h.2 hp hs
        cases he : exitStops events with
        | true => simpa only [he, ↓reduceIte] using hc
        | false =>
          simp only [he, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          obtain ⟨b', hnext, hcost⟩ := hc
          exact ⟨b', ⟨hnext, hy⟩, hcost⟩
    · obtain ⟨file, answers, rfl⟩ : ∃ file answers, d = .trigger file answers := by
        cases d <;> simp_all [programDecision, NonNetwork]
      simp only [DecisionSemantics.StepOk, vm_reject (engine_trigger_unarmed file answers h.2)]
  advance x evs acc b ha h := by
    obtain ⟨decisions, allowed, advances⟩ := C.advance x evs acc b ha h.1
    exact ⟨decisions, fun d mem => (allowed d mem).nonNetwork, advances⟩

theorem PhaseChanged.armedCount {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t) :
    armedCount k' = armedCount k := by
  obtain ⟨task, phase, -, -, -, rfl⟩ := h
  rfl

theorem ProcessControl.leadCalls_unarmed
    (hkeep : ∀ x evs acc b d y events, Agrees G.lifting x → C.Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external) :
    ∀ x evs acc b d y events, Agrees G.lifting x →
      (C.leadCalls G tid Keep Q hterminal hrunObs hschedObs).Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external := by
  intro x evs acc b d y events ha hx hnone hd hstep
  rcases hx with hc | ⟨hzombies, ⟨th, n, hrun, halone, hn, hsteps⟩ |
    ⟨n, hn, args, F, f, site, cont, s, P, regs, k₀, hkeep', hcall, hreply, htail⟩⟩
  · exact hkeep x evs acc b d y events ha hc hnone hd hstep
  · cases hsteps with
    | stop hq =>
      exact hkeep x evs acc _ d y events ha (hterminal x evs acc _ th ha hrun halone hq) hnone hd
        hstep
    | step hs _ =>
      rcases ha.lone_running G hrun halone hs d with hrej | ⟨-, hvm⟩ |
        ⟨inputs, z, rfl, hvm, -, -, -, same⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [hrej] at hstep; cases hstep
      · rw [hvm] at hstep; cases hstep; exact hnone
      · rw [hvm] at hstep; cases hstep; exact hnone.of_openFiles same.openFiles
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
      · exact hd.elim
      · exact hd.elim
    | call P keep hs hsite =>
      rcases ha.lone_call G hrun halone hs hsite d with hrej | ⟨-, hvm⟩ |
        ⟨inputs, z, rfl, hvm, -, -, hphase, -⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [hrej] at hstep; cases hstep
      · rw [hvm] at hstep; cases hstep; exact hnone
      · rw [hvm] at hstep; cases hstep; exact hphase.noArmedTimer hnone
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
      · exact hd.elim
      · exact hd.elim
  · rcases hcall.pending.any hcall.agrees d with hrej | ⟨-, hvm⟩ | ⟨answers, rfl⟩ |
      ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · rw [hrej] at hstep; cases hstep
    · rw [hvm] at hstep; cases hstep; exact hnone
    · rcases (hreply x regs k₀ hcall).every answers with hrej | ⟨z, u, hz, -, -, harmed, -⟩
      · rw [hrej] at hstep; cases hstep
      · rw [hz] at hstep
        cases hstep
        exact noArmedTimer_of_armedCount (by have := armedCount_eq_zero hnone; omega)
    · exact hd.elim
    · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)] at hstep; cases hstep
    · exact hd.elim
    · exact hd.elim

theorem ProcessControl.leadCalls_statement (Keep : (KernelData → Prop) → Prop)
    (Q : List Event → Nat → List α → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (hkeep : ∀ x evs acc b d y events, Agrees G.lifting x → C.Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external)
    (network : (C.leadCalls G tid Keep Q hterminal hrunObs hschedObs).RejectsNetwork)
    {x : State img} {th : Thread KernelData} {n b : Nat} (ha : Agrees G.lifting x)
    (hrun : Running x tid th) (halone : OnlyTask x.machine tid)
    (hnone : NoArmedTimer x.machine.external) (hzombies : NoExternalZombie x.machine.external)
    (h : CallSteps G.lifting tid obs Keep (Q [] b) n [] th) :
    CanAdvanceFromAllowed x.machine NoOutsidePipeActions ∧
    ∀ decisions : Nat → Decision, (∀ i, NoOutsidePipeActions (decisions i)) →
      Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ n y, (machine.trace exitStops x.machine (prefixOf decisions n)).ending = .stopped ∧
        y.machine = (machine.trace exitStops x.machine (prefixOf decisions n)).state ∧
        Agrees G.lifting y ∧
        C.Done y (machine.trace exitStops x.machine (prefixOf decisions n)).events
          (machine.records exitStops obs x.machine (prefixOf decisions n)) :=
  (((C.leadCalls G tid Keep Q hterminal hrunObs hschedObs).unarmed
    (ProcessControl.leadCalls_unarmed G hkeep)).withNetwork
    (fun x evs acc b ha hx => network x evs acc b ha hx.1)).statement_allowed G.runRule ha
    ⟨ProcessControl.leadCalls_holds G hrun halone hzombies h, hnone⟩

theorem ProcessControl.leadCalls_statement_withTimers
    (Q : List Event → Nat → List α → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Q evs b acc th → C.Holds x evs acc b)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (hcount : ∀ x evs acc n d y events, Agrees G.lifting x → C.Holds x evs acc n →
      programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external)
    (hstable : ∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
      C.Holds x evs acc n → x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds (expiredState x file state deadline time) evs acc n)
    (hsegment : ∀ (x : State img) evs b n acc th file opened state deadline time,
      Agrees G.lifting x → Running x tid th → OnlyTask x.machine tid →
      CallSteps G.lifting tid obs ExpiryKeeps (Q evs b) n acc th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      CallSteps G.lifting tid obs ExpiryKeeps (Q evs b) n acc
        (th.withStore (expiredKernel th.cursor.store file state deadline time)))
    (htriggerObs : ∀ s file answers, obs s (.trigger file answers) = [])
    (network : (C.leadCalls G tid ExpiryKeeps Q hterminal hrunObs hschedObs).RejectsNetwork)
    {x : State img} {th : Thread KernelData} {n b : Nat} (ha : Agrees G.lifting x)
    (hrun : Running x tid th) (halone : OnlyTask x.machine tid)
    (hzombies : NoExternalZombie x.machine.external)
    (h : CallSteps G.lifting tid obs ExpiryKeeps (Q [] b) n [] th) :
    CanAdvanceFromAllowed x.machine NoOutsidePipeActions ∧
    ∀ decisions : Nat → Decision, (∀ i, NoOutsidePipeActions (decisions i)) →
      Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ n y, (machine.trace exitStops x.machine (prefixOf decisions n)).ending = .stopped ∧
        y.machine = (machine.trace exitStops x.machine (prefixOf decisions n)).state ∧
        Agrees G.lifting y ∧
        C.Done y (machine.trace exitStops x.machine (prefixOf decisions n)).events
          (machine.records exitStops obs x.machine (prefixOf decisions n)) :=
  ProcessControl.statement_withTimers (C.leadCalls G tid ExpiryKeeps Q hterminal hrunObs hschedObs)
    (ProcessControl.leadCalls_count G hcount)
    (ProcessControl.leadCalls_stable G hstable hsegment) htriggerObs network G.runRule ha
    (ProcessControl.leadCalls_holds G hrun halone hzombies h)

end LeadCalls

section Invariant

variable {img : Image KernelData} {K : Knows} {α : Type}

theorem expiryKeeps_taskAlone (tid : Tid) : ExpiryKeeps (TaskAlone · tid) :=
  fun _ _ _ _ _ _ _ _ _ h => h

abbrev CallsStep (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (R : Nat → List α → Thread KernelData → Prop)
    (n : Nat) (acc : List α) (u : Thread KernelData) : Prop :=
  Q acc u ∨
    (∃ n' u', n = n' + 1 ∧ u.step img = .next u' ∧ R n' acc u') ∨
    ∃ (n' : Nat) (args : CFG.Values Value Reg.count) (m : KernelData) (f : Sym)
      (F : Func KernelData) (site cont : Nat) (s : List (Frame KernelData))
      (P : KernelData → Prop), n = n' + 2 ∧ ExpiryKeeps P ∧
      u.step img = .kernel args m (.block f site cont s) ∧ SysCall img f F site cont ∧
      P u.cursor.store ∧
      (∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → ReplyEvery K tid y) ∧
      ∀ y regs k₀ answers z u', CallAt L tid args F f site cont s P y regs k₀ →
        (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u' →
        R n' (acc ++ obs y.machine (.reply answers)) u'

def CallsProgress (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (Inv : Nat → List α → Thread KernelData → Prop) :
    Prop :=
  ∀ n acc u, Inv n acc u → CallsStep L tid obs Q Inv n acc u

def CallsExpiryKept (Inv : Nat → List α → Thread KernelData → Prop) : Prop :=
  ∀ n acc u file opened state deadline time, Inv n acc u →
    u.cursor.store.openFiles.openFiles.get? file = some opened →
    opened.target = .timerfd state → state.timer = .armed deadline →
    Inv n acc (u.withStore (expiredKernel u.cursor.store file state deadline time))

theorem CallsExpiryKept.armed {Inv : Nat → List α → Thread KernelData → Prop}
    (h : CallsExpiryKept Inv) {n acc u} (hi : Inv n acc u) {file state deadline}
    (armed : ArmedTimer u.cursor.store file state deadline) (time : TimeState) :
    Inv n acc (u.withStore (expiredKernel u.cursor.store file state deadline time)) := by
  obtain ⟨opened, found, target, harmed⟩ := armed
  exact h n acc u file opened state deadline time hi found target harmed

theorem CallsExpiryKept.of_armed {Inv : Nat → List α → Thread KernelData → Prop}
    (h : ∀ n acc u file state deadline time, Inv n acc u →
      ArmedTimer u.cursor.store file state deadline →
      Inv n acc (u.withStore (expiredKernel u.cursor.store file state deadline time))) :
    CallsExpiryKept Inv :=
  fun n acc u file _ state deadline time hi found target armed =>
    h n acc u file state deadline time hi (.intro found target armed)

structure CallsInvariant (L : Lifting img K) (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (Inv : Nat → List α → Thread KernelData → Prop) :
    Prop where
  next : CallsProgress L tid obs Q Inv
  expired : CallsExpiryKept Inv

variable {L : Lifting img K} {tid : Tid} {obs : KernelState → Decision → List α}
  {Q : List α → Thread KernelData → Prop} {Inv : Nat → List α → Thread KernelData → Prop}

theorem CallsStep.stop {R : Nat → List α → Thread KernelData → Prop} {n : Nat} {acc : List α}
    {u : Thread KernelData} (h : Q acc u) : CallsStep L tid obs Q R n acc u :=
  .inl h

theorem CallsStep.step {R : Nat → List α → Thread KernelData → Prop} {n : Nat} {acc : List α}
    {u u' : Thread KernelData} (h : u.step img = .next u') (rest : R n acc u') :
    CallsStep L tid obs Q R (n + 1) acc u :=
  .inr (.inl ⟨n, u', rfl, h, rest⟩)

theorem CallsStep.call {R : Nat → List α → Thread KernelData → Prop} {n : Nat} {acc : List α}
    {u : Thread KernelData} {args : CFG.Values Value Reg.count} {m : KernelData} {f : Sym}
    {F : Func KernelData} {site cont : Nat} {s : List (Frame KernelData)}
    (P : KernelData → Prop) (keep : ExpiryKeeps P)
    (h : u.step img = .kernel args m (.block f site cont s)) (hsite : SysCall img f F site cont)
    (ready : P u.cursor.store)
    (reply : ∀ y regs k₀, CallAt L tid args F f site cont s P y regs k₀ → ReplyEvery K tid y)
    (rest : ∀ y regs k₀ answers z u', CallAt L tid args F f site cont s P y regs k₀ →
      (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u' →
      R n (acc ++ obs y.machine (.reply answers)) u') :
    CallsStep L tid obs Q R (n + 2) acc u :=
  .inr (.inr ⟨n, args, m, f, F, site, cont, s, P, rfl, keep, h, hsite, ready, reply, rest⟩)

theorem CallsStep.callSteps {R : Nat → List α → Thread KernelData → Prop} {n : Nat}
    {acc : List α} {u : Thread KernelData} (h : CallsStep L tid obs Q R n acc u)
    (rest : ∀ n' acc' u', n' < n → R n' acc' u' → CallSteps L tid obs ExpiryKeeps Q n' acc' u') :
    CallSteps L tid obs ExpiryKeeps Q n acc u := by
  rcases h with hq | ⟨n', u', rfl, hs, hu'⟩ |
    ⟨n', args, m, f, F, site, cont, s, P, rfl, hkeep, hs, hsite, hready, hreply, htail⟩
  · exact .stop hq
  · exact .step hs (rest n' acc u' (by omega) hu')
  · exact .call P hkeep hs hsite hready hreply fun y regs k₀ answers z u' hc hz hr =>
      rest n' _ u' (by omega) (htail y regs k₀ answers z u' hc hz hr)

theorem CallsProgress.callSteps (h : CallsProgress L tid obs Q Inv) :
    ∀ n acc u, Inv n acc u → CallSteps L tid obs ExpiryKeeps Q n acc u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro acc u hu
    exact (h n acc u hu).callSteps fun n' acc' u' lt hu' => ih n' lt acc' u' hu'

theorem CallsInvariant.callSteps (h : CallsInvariant L tid obs Q Inv) :
    ∀ n acc u, Inv n acc u → CallSteps L tid obs ExpiryKeeps Q n acc u :=
  h.next.callSteps

theorem CallsInvariant.of_end
    (hQ : ∀ acc u file opened state deadline time, Q acc u →
      u.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      Q acc (u.withStore (expiredKernel u.cursor.store file state deadline time))) :
    CallsInvariant L tid obs Q fun _ acc u => Q acc u where
  next _ _ _ hq := .inl hq
  expired _ acc u file opened state deadline time hq hf ht hs :=
    hQ acc u file opened state deadline time hq hf ht hs

end Invariant

end Game

section Exit

variable {img : Image KernelData} {α : Type} (G : Image.Instrs engineMachine img)
  {obs : KernelState → Decision → List α}

local instance : Std.LawfulBEqCmp (compare : Tid → Tid → Ordering) where
  compare_eq_iff_beq {a b} := by
    constructor
    · intro h
      have := Std.LawfulEqCmp.eq_of_compare h
      subst this
      simp
    · intro h
      have : a = b := by simpa using h
      subst this
      exact Std.ReflCmp.compare_self

theorem toList_setTask_alone {k : KernelData} {t : Tid} {task task' : Task}
    (h : k.tasks.toList = [(t, task)]) : (k.setTask t task').tasks.toList = [(t, task')] := by
  have hp := Std.TreeMap.toList_insert_perm (t := k.tasks) (k := t) (v := task')
  rw [h] at hp
  simp at hp
  exact hp

structure ExitReady (k : KernelData) (tid : Tid) : Prop where
  quiet : CurrentQuiet k
  positive : 0 < tid.val
  alone : ∃ task proc, ExitAlone k tid task proc ∧ proc.groupExit = none

theorem ExitReady.phaseChanged {k k' : KernelData} {tid : Tid} (h : ExitReady k tid)
    (hp : PhaseChanged k k' tid) : ExitReady k' tid := by
  obtain ⟨task₀, proc, ready, fresh⟩ := h.alone
  have hquiet := hp.currentQuiet h.quiet
  obtain ⟨task, phase, htask, -, -, rfl⟩ := hp
  have htask₀ := ready.found
  rw [htask] at htask₀
  cases htask₀
  exact ⟨hquiet, h.positive, { task₀ with phase }, proc, ⟨by rw [task?_setTask]; simp, ready.group,
    toList_setTask_alone ready.alone, ready.robust, ready.namespaceReady, ready.children, ready.modeled,
    ready.notifying, ready.zombies.of_processes rfl⟩, fresh⟩

def exitStatus (regs : CFG.Values Value Reg.count) : Nat :=
  (((callArguments regs).arg1.setWidth 32).setWidth 8).toNat

def ExitThread (img : Image KernelData) (tid : Tid) (Fin : KernelData → Nat → Prop)
    (th : Thread KernelData) : Prop :=
  ∃ (args : CFG.Values Value Reg.count) (m : KernelData) (f : Sym) (F : Func KernelData)
    (site cont : Nat) (s : List (Frame KernelData)),
    th.step img = .kernel args m (.block f site cont s) ∧ SysCall img f F site cont ∧
    Live (F.live site) 7 ∧ callNumber args = Syscalls.ExitGroup.number ∧
    ExitReady th.cursor.store tid ∧ Fin th.cursor.store (exitStatus args)

theorem ExitThread.imp {img : Image KernelData} {tid : Tid} {Fin Fin' : KernelData → Nat → Prop}
    {th : Thread KernelData} (h : ExitThread img tid Fin th) (hFin : ∀ k st, Fin k st → Fin' k st) :
    ExitThread img tid Fin' th := by
  obtain ⟨args, m, f, F, site, cont, s, hs, hsite, hlive, hnum, hready, hfin⟩ := h
  exact ⟨args, m, f, F, site, cont, s, hs, hsite, hlive, hnum, hready, hFin _ _ hfin⟩

def HltThread (img : Image KernelData) (tid : Tid) (Fin : KernelData → Prop)
    (th : Thread KernelData) : Prop :=
  ∃ (args : CFG.Values Value Reg.count) (m : KernelData) (r : Resume KernelData) (p : BitVec 64)
    (task : Task) (proc : LinuxUser.Process),
    th.step img = .kernel args m r ∧ Thread.pc img th = some p ∧ KernelAt img.code p .hlt ∧
    StagedKillAlone th.cursor.store tid task proc ∧ proc.groupExit = none ∧
    Engine.forcedHandler proc task Signal.SIGSEGV = none ∧ Fin th.cursor.store

def ReturnThread (img : Image KernelData) (s : List (Frame KernelData))
    (o : CFG.Output Value KernelData Reg.count) (th : Thread KernelData) : Prop :=
  ∃ F, img.func th.fn = some F ∧ ¬ (th.index + 1 < (F.counts th.label).length) ∧ th.stack = s ∧
    th.cursor.finish (dialect img.code) = .returned o

theorem ReturnThread.step {img : Image KernelData} {s : List (Frame KernelData)}
    {o : CFG.Output Value KernelData Reg.count} {th : Thread KernelData}
    (h : ReturnThread img s o th) : th.step img = Thread.ret img s o := by
  obtain ⟨F, hf, last, hs, hout⟩ := h
  rw [Thread.step_last hf last, hout, Thread.transfer_returned, hs]

def ProcessControl.exitCall (tid : Tid) (Fin : KernelData → Nat → Prop) :
    ProcessControl G.lifting programDecision obs where
  Holds x evs _ b := evs = [] ∧
    ((∃ th, Running x tid th ∧ OnlyTask x.machine tid ∧ ExitThread img tid Fin th ∧ 6 ≤ b) ∨
      (∃ f site cont s regs k₀, PendingCall x tid f site cont s regs ∧
        callNumber regs = Syscalls.ExitGroup.number ∧ ExitReady x.machine.external tid ∧
        PhaseChanged k₀ x.machine.external tid ∧ Fin k₀ (exitStatus regs) ∧ 5 ≤ b) ∨
      (∃ k₀ k task proc st step, PhaseChanged k₀ k tid ∧ Fin k₀ st ∧ proc.groupExit = none ∧
        StagedFrom x k tid task proc (.exited st) step ∧
        exitStagesLeft (stagedWork proc (.exited st) step) ≤ b))
  Done y evs _ := (∀ t', y.positions t' = none) ∧ ∃ k₀ k task proc st, Fin k₀ st ∧
    PhaseChanged k₀ k tid ∧ k.task? tid = some task ∧ (∃ entry, task.phase = .syscall entry) ∧
    task.signalPending = false ∧ y.machine.external = exitGroupKernel k tid task proc (.exited st) ∧
    evs = [.exit task.process (.exited st)]
  step x evs acc b d ha h hd := by
    obtain ⟨rfl, ⟨th, hrun, halone, ⟨args, m, f, F, site, cont, s, hs, hsite, hlive7, hnum, hready,
      hfin⟩, hb⟩ | ⟨f, site, cont, s, regs, k₀, hp, hnum, hready, hphase, hfin, hb⟩ |
      ⟨k₀, k, task, proc, st, stage, hphase, hfin, hfresh, hstaged, hb⟩⟩ := h
    · unfold DecisionSemantics.StepOk
      have hstore : th.cursor.store = x.machine.external := by
        obtain ⟨task, htask, huser⟩ := hrun.user
        exact ((ha.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
      have hzombies : NoExternalZombie x.machine.external := by
        obtain ⟨_, _, ready, -⟩ := hready.alone
        exact hstore ▸ ready.zombies
      rcases ha.lone_call G hrun halone hs hsite d with hrej | ⟨rfl, hvm⟩ |
        ⟨inputs, y, rfl, hvm, -, -, hphase, regs, hp, hnum', hlive⟩ | ⟨file, answers, rfl, -⟩ |
        ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [hrej]; trivial
      · rw [hvm]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ⟨b, ⟨trivial, .inl ⟨th, hrun, halone, ⟨args, m, f, F, site, cont, s, hs, hsite, hlive7,
          hnum, hready, hfin⟩, hb⟩⟩, by simp [costOf, productive]⟩
      · rw [hvm]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hst : exitStatus regs = exitStatus args := by
          simp only [exitStatus, callArguments, hlive 7 (by decide) hlive7]
        refine ⟨b - 1, ⟨trivial, .inr (.inl ⟨f, site, cont, s, regs, x.machine.external, hp,
          hnum'.trans hnum, (hstore ▸ hready).phaseChanged hphase, hphase,
          by rw [hst]; exact hstore ▸ hfin, by omega⟩)⟩,
          by simp only [costOf, productive, ↓reduceIte]; omega⟩
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
      · exact hd.elim
      · exact hd.elim
    · obtain ⟨task, proc, ready, hfresh⟩ := hready.alone
      obtain ⟨task', e, htask', hpending, -⟩ := hp.entry
      rw [ready.found] at htask'
      cases htask'
      have hquiet := (hready.quiet.task hp.current ready.found).signals
      unfold DecisionSemantics.StepOk
      rcases hp.every_of ha (hp.reply_exitGroup_every ha hready.quiet hnum ready.found ready.group
          ready.alone hready.positive ready.robust ready.namespaceReady ready.children ready.modeled) d with
        hrej | ⟨rfl, hvm⟩ | ⟨answers, rfl, ⟨-, z, hz, -, hpositions, hkernel⟩ |
          ⟨-, z, hz, -, hnone, hkernel⟩⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [hrej]; trivial
      · rw [hvm]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ⟨b, ⟨trivial, .inr (.inl ⟨f, site, cont, s, regs, k₀, hp, hnum, hready, hphase, hfin,
          hb⟩)⟩, by simp [costOf, productive]⟩
      · rw [hz]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        refine ⟨b - 1, ⟨trivial, .inr (.inr ⟨k₀, x.machine.external, task, proc, exitStatus regs,
          .enter, hphase, hfin, hfresh, StagedFrom.start ready hpending hquiet hkernel
          ⟨_, by rw [hpositions]; exact hp.position⟩,
          by simp only [exitStagesLeft, stagedWork, Bool.false_eq_true, ite_false]; omega⟩)⟩,
          by simp only [costOf, productive, ↓reduceIte]; omega⟩
      · rw [hz]
        simp only [hfresh, Option.getD_none]
        have hstop : exitStops [.exit task.process (.exited (exitStatus regs))] = true := rfl
        simp only [exitStatus] at hstop
        simp only [hstop, ↓reduceIte]
        exact ⟨fun t' => by rw [hnone], k₀, x.machine.external, task, proc, exitStatus regs,
          hfin, hphase, ready.found, ⟨e, hpending⟩, hquiet, hkernel, rfl⟩
      · exact hd.elim
      · rw [vm_reject (engine_reap_noExternalZombie pid ready.zombies)]; trivial
      · exact hd.elim
      · exact hd.elim
    · unfold DecisionSemantics.StepOk
      rcases hstaged.every ha d with hrej | ⟨rfl, y, hy, -, hnext⟩ |
        ⟨rfl, stage', hstage, y, hy, -, hnext⟩ | ⟨rfl, -, y, hy, hnone, -, hkernel⟩ |
        ⟨file, answers, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [hrej]; trivial
      · rw [hy]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ⟨b, ⟨trivial, .inr (.inr ⟨k₀, k, task, proc, st, stage, hphase, hfin, hfresh, hnext,
          hb⟩)⟩, by simp [costOf, productive]⟩
      · rw [hy]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hleft := exitStagesLeft_nextStep (proc := proc) (status := .exited st) hstage
        refine ⟨b - 1, ⟨trivial, .inr (.inr ⟨k₀, k, task, proc, st, stage', hphase, hfin, hfresh,
          hnext, by omega⟩)⟩, by simp only [costOf, productive, ↓reduceIte]; omega⟩
      · rw [hy]
        simp only [hfresh, Option.getD_none]
        have hstop : exitStops [.exit task.process (.exited st)] = true := rfl
        simp only [hstop, ↓reduceIte]
        exact ⟨fun t' => by rw [hnone], k₀, k, task, proc, st, hfin, hphase, hstaged.found,
          hstaged.pending, hstaged.quiet, hkernel, rfl⟩
      · exact hd.elim
      · exact hd.elim
      · exact hd.elim
  advance x evs acc b ha h := by
    obtain ⟨-, ⟨th, hrun, halone, ⟨args, m, f, F, site, cont, s, hs, hsite, -⟩, -⟩ |
      ⟨f, site, cont, s, regs, k₀, hp, hnum, hready, -⟩ |
      ⟨k₀, k, task, proc, st, stage, -, -, -, hstaged, -⟩⟩ := h
    · obtain ⟨y, hvm, -⟩ := ha.run_call G hrun hs hsite {}
      exact DecisionSemantics.advancesFrom_step _ _ _ (d := .run {}) trivial hvm (.inl rfl)
    · obtain ⟨task, proc, ready, -⟩ := hready.alone
      obtain ⟨z, hz, -⟩ := hp.reply_exitGroup ha hready.quiet hnum ready.found ready.group
        ready.alone hready.positive ready.robust ready.namespaceReady ready.children ready.modeled
      exact DecisionSemantics.advancesFrom_step _ _ _ (d := .reply [.value tid.val]) trivial hz
        (.inr rfl)
    · exact hstaged.advances ha trivial trivial

theorem ProcessControl.exitCall_unarmed (tid : Tid) (Fin : KernelData → Nat → Prop) :
    ∀ x evs acc b d y events, Agrees G.lifting x →
      (ProcessControl.exitCall G (obs := obs) tid Fin).Holds x evs acc b →
      NoArmedTimer x.machine.external → programDecision d →
      (linuxUserVM img G.knows).step x d = .next y events → NoArmedTimer y.machine.external := by
  intro x evs acc b d y events ha h hnone hd hstep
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
    · rw [hvm] at hstep; cases hstep; exact hnone
    · rw [hvm] at hstep; cases hstep; exact hphase.noArmedTimer hnone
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
    · rw [hvm] at hstep; cases hstep; exact hnone
    · rw [hz] at hstep
      cases hstep
      exact hnone.of_openFiles (by
        rw [hkernel]
        exact startGroupExit_openFiles _ _ _ _ _ e hpending hquiet)
    · rw [hz] at hstep
      cases hstep
      exact hnone.of_openFiles (by
        rw [hkernel]
        exact (exitGroupKernel_facts _ _ _ _ _ e ready.found hpending hquiet ready.alone).2.2)
    · exact hd.elim
    · rw [vm_reject (engine_reap_noExternalZombie pid ready.zombies)] at hstep; cases hstep
    · exact hd.elim
    · exact hd.elim
  · rcases hstaged.every ha d with hrej | ⟨-, z, hz, hfiles, -⟩ | ⟨-, stage', -, z, hz, hfiles, -⟩ |
      ⟨-, -, z, hz, -, hfiles, -⟩ | ⟨file, answers, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · rw [hrej] at hstep; cases hstep
    · rw [hz] at hstep; cases hstep; exact hnone.of_openFiles hfiles
    · rw [hz] at hstep; cases hstep; exact hnone.of_openFiles hfiles
    · rw [hz] at hstep; cases hstep; exact hnone.of_openFiles hfiles
    · exact hd.elim
    · exact hd.elim
    · exact hd.elim

end Exit

section Syscalls

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {x : State img} {t : Tid}
  {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}

theorem PendingCall.reply_memory_ok (h : Agrees L x) {n a : BitVec 64} {F : Func KernelData}
    {body : Body KernelData} (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = n)
    {answers : List Syscalls.Answer} {value : BitVec 64} {k' : KernelData}
    (hok : Syscalls.execute x.machine.external n (callArguments regs) answers profileCpu =
      .ok ⟨.returns value, k', []⟩)
    (hmemory : k'.current = x.machine.external.current ∧ k'.tasks = x.machine.external.tasks ∧
      k'.spaces = x.machine.external.spaces ∧ CodeKept x.machine.external k' img.code)
    (hprocesses : k'.processes = x.machine.external.processes)
    (hrestart : Syscalls.Errno.restartCode? value = none)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a) :
    ∃ scope z, ReturnedRegs regs value scope ∧
      CallReturns L x answers t f cont s body k' scope z := by
  obtain ⟨task, e, htask, hphase, hnum, hargs, hcont⟩ := hp.entry
  have hrip : (e.complete value).RIP = a := by
    have := (hcont value).1
    rw [haddr, Option.some.injEq] at this
    exact this.symm
  have hq := hquiet.task hp.current htask
  obtain ⟨hkcurrent, hktasks, hkspaces, hkcode⟩ := hmemory
  have heffect : ReturnsToCaller img x.machine.external k' t value (e.complete value).RIP :=
    ReturnsToCaller.of_memory (hkcurrent.trans hp.current)
      (fun task' htask' => by rw [htask] at htask'; cases htask'; exact ⟨hphase, hq.signals⟩)
      hktasks hkspaces hkcode hprocesses rfl (hcont value).2.1 (by rw [hrip]; exact hhandler)
      hrestart (fun other found => by rw [htask] at found; cases found; exact hq.notify)
      (hq.noRseq.of_tasks hktasks).areasKept
  obtain ⟨task', e', hktask, hkphase, hstep⟩ :=
    h.reply_syscall hp.current hp.position htask hphase hq.filters
      (by rw [hnum, hargs, hnumber]; exact hok) rfl heffect (hcont value).1 hF hb
  have hlook : k'.task? t = x.machine.external.task? t := by
    unfold KernelData.task?; rw [hktasks]
  obtain rfl : task' = task := Option.some.inj (hktask.symm.trans (hlook.trans htask))
  obtain rfl : e' = e := by
    rw [hphase] at hkphase
    exact (Task.Phase.syscall.inj hkphase).symm
  obtain ⟨z, hz⟩ := ReplyReturns.callReturns (L := L) hstep (hkcurrent.trans hp.current) hktask
    hphase
  exact ⟨_, z, (hcont value).2.2, hz⟩

open LinuxUser.Syscalls in
theorem PendingCall.reply_archPrctl_setFs_every {F : Func KernelData} {body : Body KernelData} {a}
    (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (quiet : CurrentQuiet x.machine.external) (num : callNumber regs = ArchPrctl.number)
    (opt : (callArguments regs).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (kvm : NoKvm x.machine.external) (hf : img.func f = some F)
    (hb : F.blocks cont = some body) (addr : img.blockAddr f cont = some a)
    (handler : ¬HandlerAt x.machine.external t a) :
    let base := (callArguments regs).arg2
    let low := base.toNat < Syscalls.Memory.Range.taskSize
    (∃ scope z, ReturnedRegs (if low then withFsBase regs base else regs)
        (if low then 0 else Errno.EPERM.result) scope ∧
      PhaseChanged x.machine.external z.machine.external t ∧
      (linuxUserVM img K).step x (.reply []) = .next z [] ∧
      Running z t ⟨f, cont, 0, ⟨scope, body, z.machine.external⟩, s⟩) ∧
    ∀ answers, answers ≠ [] → (linuxUserVM img K).step x (.reply answers) = .reject := by
  dsimp only
  obtain ⟨task, e, found, phase, _⟩ := hp.entry
  by_cases low : (callArguments regs).arg2.toNat < Syscalls.Memory.Range.taskSize
  · rw [ite_eq_left low, ite_eq_left low]
    obtain ⟨k', scope, z, changed, saved, ret⟩ := hp.reply_archPrctl h quiet num opt low
      kvm.allKvmReferenced hf hb addr handler
    refine ⟨⟨scope, z, saved, changed.trans ret.store, ret.step, ret.running⟩, ?_⟩
    intro answers nonempty
    apply hp.reply_input quiet (err := .extra)
    rw [num, archPrctl_setFS_exact _ _ _ _ _ _ hp.current found phase opt low kvm, ite_eq_right nonempty]
  · rw [ite_eq_right low, ite_eq_right low]
    have present : x.machine.external.currentTask?.isSome = true := by
      simp only [KernelData.currentTask?, hp.current, Option.bind_some, found, Option.isSome_some]
    have exec := archPrctl_setFS_eperm_exact (cpu := profileCpu) x.machine.external
      (callArguments regs) [] opt (Nat.le_of_not_gt low) kvm present
    obtain ⟨scope, z, saved, ret⟩ := hp.reply_memory_ok h quiet num exec
      ⟨rfl, rfl, rfl, CodeKept.of_backing rfl⟩ rfl (by decide) hf hb addr handler
    refine ⟨⟨scope, z, saved, ret.store, ret.step, ret.running⟩, ?_⟩
    intro answers nonempty
    apply hp.reply_input quiet (err := .extra)
    rw [num, archPrctl_setFS_eperm_exact _ _ _ opt (Nat.le_of_not_gt low) kvm present,
      ite_eq_right nonempty]

theorem replyEvery_of_memory (h : Agrees L x) {n a : BitVec 64} {F : Func KernelData}
    {body : Body KernelData} (hp : PendingCall x t f site cont s regs)
    (halone : OnlyTask x.machine t) (R : BitVec 64 → KernelData → Prop)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = n)
    (hexec : ∀ answers, (∃ err, Syscalls.execute x.machine.external n (callArguments regs) answers
        profileCpu = .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute x.machine.external n (callArguments regs) answers
        profileCpu = .ok ⟨.returns value, k', []⟩)
    (hmemory : ∀ value k', R value k' → k'.current = x.machine.external.current ∧
      k'.tasks = x.machine.external.tasks ∧ k'.spaces = x.machine.external.spaces ∧
      CodeKept x.machine.external k' img.code)
    (hprocesses : ∀ value k', R value k' → k'.processes = x.machine.external.processes)
    (hrestart : ∀ value k', R value k' → Syscalls.Errno.restartCode? value = none)
    (harmed : ∀ value k', R value k' → armedCount k' ≤ armedCount x.machine.external)
    (hsome : ∃ answers value k', R value k' ∧ Syscalls.execute x.machine.external n
      (callArguments regs) answers profileCpu = .ok ⟨.returns value, k', []⟩)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a) :
    ReplyEvery K t x where
  some := by
    obtain ⟨answers, value, k', hR, hok⟩ := hsome
    obtain ⟨scope, z, -, hret⟩ := hp.reply_memory_ok h hquiet hnumber hok (hmemory value k' hR)
      (hprocesses value k' hR) (hrestart value k' hR) hF hb haddr hhandler
    exact ⟨answers, z, hret.step⟩
  every answers := by
    rcases hp.reply_memory_every h R hquiet hnumber hexec hmemory hprocesses hrestart hF hb haddr
      hhandler
      answers with hr | ⟨value, k', hR, scope, z, -, hret⟩
    · exact .inl hr
    · refine .inr ⟨z, _, hret.step, hret.running,
        hret.onlyTask (hmemory value k' hR).2.1 halone, ?_, ?_⟩
      · rw [hret.store.armedCount]
        exact harmed value k' hR
      · rw [hret.store.processes]
        exact hprocesses value k' hR

theorem replyEvery_write (h : Agrees L x) {a : BitVec 64} {F : Func KernelData}
    {body : Body KernelData} (hp : PendingCall x t f site cont s regs)
    (halone : OnlyTask x.machine t) (hquiet : CurrentQuiet x.machine.external)
    (hnumber : callNumber regs = Syscalls.Files.Write.number)
    (hready : WriteReady x.machine.external (callArguments regs))
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a) :
    ReplyEvery K t x :=
  replyEvery_of_memory h hp halone _ hquiet hnumber
    (fun answers => write_every _ _ answers hready)
    (fun _ _ hout => hout.memory) (fun _ _ hout => hout.processes) (fun _ _ hout => hout.restart)
    (fun _ _ hout => Nat.le_of_eq hout.armedCount)
    (by
      obtain ⟨value, k', hout, hok⟩ := write_reply_exists _ _ hready profileCpu
      exact ⟨[], value, k', hout, hok⟩)
    hF hb haddr hhandler

theorem TtyWrite.setPhase {k : KernelData} {args : Syscalls.RawArguments} {tty : TtyId}
    {bytes : List UInt8} {task : Task} (h : TtyWrite k args tty bytes)
    (hcurrent : k.current = some t) (htask : k.task? t = some task)
    (hruns : task.heldWait = none) (phase : Task.Phase)
    (hruns' : ({ task with phase } : Task).heldWait = none) :
    TtyWrite (k.setTask t { task with phase }) args tty bytes := by
  have hcur : (k.setTask t { task with phase }).currentTask? = some { task with phase } := by
    simp [KernelData.currentTask?, hcurrent, task?_setTask]
  have hcur₀ : k.currentTask? = some task := by simp [KernelData.currentTask?, hcurrent, htask]
  have htable : (k.setTask t { task with phase }).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?, hcur, hcur₀]; rfl
  have hspace : (k.setTask t { task with phase }).currentSpace? = k.currentSpace? := by
    simp only [KernelData.currentSpace?, hcur, hcur₀]; rfl
  obtain ⟨⟨table, entry, file, ht, he, hf, htty, hw, hnb⟩, hterminal,
    ⟨space, hs, hr, hbytes, hacc⟩, hlen, hcap, hkvm⟩ := h
  refine ⟨⟨table, entry, file, htable.trans ht, he, hf, htty, hw, hnb⟩, hterminal,
    ⟨space, hspace.trans hs, hr, hbytes, hacc⟩, hlen, hcap, ?_⟩
  rw [allKvmReferenced_setTask k t task _ htask hruns hruns']
  exact hkvm

theorem TtyWrite.phaseChanged {k k' : KernelData} {args : Syscalls.RawArguments} {tty : TtyId}
    {bytes : List UInt8} (h : TtyWrite k args tty bytes) (hp : PhaseChanged k k' t)
    (hcurrent : k.current = some t) : TtyWrite k' args tty bytes := by
  obtain ⟨task, phase, htask, hruns, hruns', rfl⟩ := hp
  exact h.setPhase hcurrent htask hruns phase hruns'

end Syscalls


end LinuxUserProofs.VM
