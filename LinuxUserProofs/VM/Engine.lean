import LinuxUserProofs.VM.Run
import LinuxUserPrelude.Execution.Runs
import X86Proofs.VM.Instrs
import X86Proofs.VM.Contract

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

theorem _root_.X86Proofs.DecisionSemantics.run_append {Decision Event : Type}
    {L : DecisionSemantics Decision Event} {x y : L.State} {ds₁ ds₂ : List Decision}
    {events : List Event} (h : L.run x ds₁ = ⟨y, events, .exhausted⟩) :
    L.run x (ds₁ ++ ds₂) = { L.run y ds₂ with events := events ++ (L.run y ds₂).events } := by
  induction ds₁ generalizing x events with
  | nil =>
    simp only [DecisionSemantics.run_nil, Run.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    rfl
  | cons d rest ih =>
    simp only [List.cons_append]
    cases hstep : L.step x d with
    | next x' events' =>
      rw [DecisionSemantics.run_cons_next hstep] at h ⊢
      simp only [Run.mk.injEq] at h
      obtain ⟨hstate, hevents, hend⟩ := h
      have := ih (x := x') (events := (L.run x' rest).events) (by
        cases hr : L.run x' rest
        simp only [hr] at hstate hend
        rw [hstate, hend])
      rw [this, ← hevents, List.append_assoc]
    | reject =>
      rw [DecisionSemantics.run_cons_reject hstep] at h
      exact nomatch h
    | stuck =>
      rw [DecisionSemantics.run_cons_stuck hstep] at h
      exact nomatch h

variable {img : Image KernelData}

theorem regsAt_argsOf (m : Nat) (c : ThreadContext) :
    RegsAt m (argsOf c) (c.install (default : KernelState)) :=
  fun i hi _ => argsOf_get c i hi

theorem resumeOk_of_frames {σ : Type} {img : Image σ} {base : Nat} :
    ∀ r : Resume σ, (∃ e, img.entry (Resume.frames r).1 = some e ∧
      StackOk img base e.func.sig.ret (Resume.frames r).2) → X86Proofs.VM.ResumeOk img base r
  | .block _ _ _ _, ⟨_, he, hs⟩ => .block he hs
  | .thread _, ⟨_, he, hs⟩ => .thread he hs
  | .sigreturn r, h => .sigreturn (resumeOk_of_frames r h)

def _root_.X86Proofs.VM.Image.Instrs.lifting (G : Image.Instrs engineMachine img) :
    Lifting img G.knows where
  Boundary t c := ThreadAt G 0 t (c.install (default : KernelState))
  StackOk f s := ∃ e, img.entry f = some e ∧ X86Proofs.VM.StackOk img 0 e.func.sig.ret s
  resumes {t c} h := by
    obtain ⟨e, he, hrip⟩ := h.rip
    refine ⟨?_, h.at_knows⟩
    simp only [Thread.pc, Thread.nextAddr, he, Option.map_some, Option.some.injEq]
    rw [← hrip, install_rip]
  context {t c c'} h hres := by
    refine h.of_at ?_ hres.2
    obtain ⟨e, he, hrip⟩ := h.rip
    have hpc := hres.1
    simp only [Thread.pc, Thread.nextAddr, he, Option.map_some, Option.some.injEq] at hpc
    rw [install_rip, install_rip, ← hpc]
    rw [install_rip] at hrip
    exact hrip.symm
  store k h := (ThreadAt.withStore k).mpr h
  stack {t c} h := by
    obtain ⟨e, he, -, -, -, -, -, -, -, -, -, -, -, hstack⟩ := h
    exact ⟨e, he, hstack⟩
  enter {f b c s t} k _ haddr hs ht := by
    obtain ⟨e, he, hstack⟩ := hs
    rw [Image.blockAddr_of_entry he, Option.some.injEq] at haddr
    exact ThreadAt.enter he ht (by rw [install_rip, haddr]) (regsAt_argsOf _ c) hstack
  fnAt {a h} hfn := by
    obtain ⟨e, he, haddr, -⟩ := G.fnAt a h hfn
    refine ⟨e.func, Image.func_of_entry he, ?_⟩
    rw [Image.blockAddr_of_entry he, ← haddr]
    rfl
  handler {a h r} hfn hr := by
    obtain ⟨e, he, -, hc⟩ := G.fnAt a h hfn
    exact ⟨e, he, StackOk.handler hc (G.fnSig h e he) (resumeOk_of_frames r hr) (by decide)⟩
  kernel {t c args m r} h hk := by
    obtain ⟨target, bytes, hbytes, hcode⟩ := h.kernel hk
    rw [install_rip] at hcode
    cases target with
    | sys =>
      obtain rfl : bytes = [0x0F, 0x05] := by simpa [Target.kernelBytes] using hbytes
      exact ⟨.syscall, hcode⟩
    | sigreturn =>
      obtain rfl : bytes = [0x0F, 0x05] := by simpa [Target.kernelBytes] using hbytes
      exact ⟨.syscall, hcode⟩
    | trap =>
      simp only [Target.kernelBytes, List.mem_cons, List.not_mem_nil, or_false] at hbytes
      rcases hbytes with rfl | rfl | rfl
      · exact ⟨.hlt, hcode⟩
      · exact ⟨.ud2, hcode⟩
      · exact ⟨.int3, hcode⟩
    | «local» _ => simp [Target.kernelBytes] at hbytes
    | fn _ => simp [Target.kernelBytes] at hbytes
    | dyn => simp [Target.kernelBytes] at hbytes
  sysNumber {t c args m r F body} h hk hF hb hsys := by
    refine h.kernel_sys_rax hk ?_
    obtain ⟨e, he, -, is, -, hdrop, hbody, -⟩ := h
    rw [Image.func_of_entry he, Option.some.injEq] at hF
    subst hF
    have hblock := ((G.fn t.fn e he).block t.label body hb).block
    have := congrArg (fun p : Σ n, InstrsOn KernelData Target Target.sig n =>
      Body.callsSys p.2.block) hdrop
    simp only at this
    rw [hbody, ← this, InstrsOn.callsSys_drop, hblock]
    exact hsys

theorem _root_.X86Proofs.VM.Image.Instrs.runRule (G : Image.Instrs engineMachine img) :
    RunRule G.lifting := by
  intro t t' s hrel hstep inputs
  have hat : ThreadAt G 0 t s :=
    hrel.boundary.congr (by rw [install_rip]; rfl) fun r => (Reg.read_install r s default).symm
  have hrel' : ThreadRel G 0 t s :=
    ⟨hat, hrel.store, ⟨hrel.user, fun _ _ => ReadyMidRepAt.of_inputs hrel.ready, hrel.rep,
      hrel.fsgs⟩, hrel.code⟩
  obtain ⟨_, _, hrun⟩ := G.step hrel' hstep
  obtain ⟨u, hengine, hsame, hfixed, hrelu⟩ := hrun inputs
  refine ⟨u, hengine, ⟨hrelu.ready.user, hrelu.ready.ready 0 true, hrelu.ready.rep,
    hrelu.ready.fsgs, hrel.setup.of_fixedPart_clearRep hfixed, hrelu.code, hrelu.store, ?_⟩, hsame⟩
  exact hrelu.boundary.congr (by rw [install_rip]; rfl) fun r => Reg.read_install r u default

def RunsAgree (img : Image KernelData) (K : Knows) (L : Lifting img K) : Prop :=
  ∀ (x : State img), Agrees L x → ∀ decisions : List Decision,
    ((linuxUserVM img K).run x decisions).ending ≠ .stuck →
      (machine.run x.machine decisions).ending = ((linuxUserVM img K).run x decisions).ending ∧
      (machine.run x.machine decisions).events = ((linuxUserVM img K).run x decisions).events ∧
      ((linuxUserVM img K).run x decisions).state.machine =
        (machine.run x.machine decisions).state ∧
      Agrees L ((linuxUserVM img K).run x decisions).state

theorem _root_.X86Proofs.VM.Image.Instrs.run_agrees (G : Image.Instrs engineMachine img) :
    RunsAgree img G.knows G.lifting :=
  fun _ h decisions hstuck => LinuxUserProofs.VM.run_agrees G.runRule h decisions hstuck

structure Running (x : State img) (tid : Tid) (th : Thread KernelData) : Prop where
  current : x.machine.external.current = some tid
  position : x.positions tid = some (.user th)
  user : ∃ task, x.machine.external.task? tid = some task ∧ task.phase = .user

variable (G : Image.Instrs engineMachine img)

inductive StepsN (img : Image KernelData) : Nat → Thread KernelData → Thread KernelData → Prop
  | zero (t : Thread KernelData) : StepsN img 0 t t
  | succ {n : Nat} {a b c : Thread KernelData} (h : a.step img = .next b)
      (rest : StepsN img n b c) : StepsN img (n + 1) a c

theorem StepsN.of_reaches {th th' : Thread KernelData} (h : Thread.InstrReaches img th th') :
    ∃ n, StepsN img n th th' := by
  induction h with
  | refl t => exact ⟨0, .zero t⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hs hn⟩

theorem _root_.X86Proofs.VM.Image.Instrs.run_step {a b : Thread KernelData}
    (hs : a.step img = .next b) {x : State img} (h : Agrees G.lifting x) {tid : Tid}
    (hrun : Running x tid a) (i : StepInputs) :
    ∃ y, (linuxUserVM img G.knows).step x (.run i) = .next y [] ∧ Running y tid b ∧
      Agrees G.lifting y := by
  obtain ⟨task, htask, huser⟩ := hrun.user
  have hstore : a.cursor.store = x.machine.external :=
    ((h.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
  have hstep : (a.withStore x.machine.external).step img = .next b := by
    rw [Thread.withStore_eq_self hstore]
    exact hs
  obtain ⟨u, hvm, hengine, -, -, hagree⟩ :=
    h.run_ordinary G.runRule hrun.current hrun.position htask huser hstep i
  have hrel := h.instrRel hrun.current hrun.position htask huser
  rw [Thread.withStore_eq_self hstore] at hrel
  obtain ⟨u', hengine', -, hsame⟩ := G.runRule a b x.machine hrel hs i
  rw [hengine] at hengine'
  injection hengine' with hu
  subst hu
  refine ⟨_, hvm, ⟨hsame.current.trans hrun.current, setPosition_same _ _ _, task, ?_, huser⟩,
    hagree⟩
  unfold KernelData.task?
  rw [hsame.tasks]
  exact htask

theorem _root_.X86Proofs.VM.Image.Instrs.run_steps {n : Nat} {th th' : Thread KernelData}
    (hr : StepsN img n th th') {x : State img} (h : Agrees G.lifting x) {tid : Tid}
    (hrun : Running x tid th) (inputs : List StepInputs) (hlen : inputs.length = n) :
    ∃ y, (linuxUserVM img G.knows).run x (inputs.map .run) = ⟨y, [], .exhausted⟩ ∧
      Running y tid th' ∧ Agrees G.lifting y := by
  induction hr generalizing x inputs with
  | zero => exact ⟨x, by rw [List.length_eq_zero_iff.mp hlen]; rfl, hrun, h⟩
  | succ hs _ ih =>
    cases inputs with
    | nil => exact nomatch hlen
    | cons i rest =>
      obtain ⟨y, hvm, hrun', hy⟩ := G.run_step hs h hrun i
      obtain ⟨z, hz, hrunz, hagz⟩ := ih hy hrun' rest (by simpa using hlen)
      refine ⟨z, ?_, hrunz, hagz⟩
      rw [List.map_cons, DecisionSemantics.run_cons_next hvm, hz]
      rfl

private theorem machine_trace_runs (s : KernelState) (inputs : List StepInputs)
    (finished : (machine.run s (inputs.map .run)).ending = .exhausted) :
    let result := machine.run s (inputs.map .run)
    Engine.trace Machine.Profile.platform s (inputs.map .run) = .next result.state result.events := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    cases first : machine.step s (.run i) with
    | reject => simp [DecisionSemantics.run_cons_reject first] at finished
    | stuck => simp [DecisionSemantics.run_cons_stuck first] at finished
    | next t events =>
      simp only [List.map_cons, DecisionSemantics.run_cons_next first] at finished ⊢
      have stepped := machine_step_next.mp first
      obtain ⟨tid, _, _, found, _⟩ := engine_run_user stepped
      have live : s.external.tasks.isEmpty = false :=
        Std.TreeMap.isEmpty_eq_false_of_contains (a := tid) (by
          rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?]
          change (s.external.task? tid).isSome = true
          rw [found]
          rfl)
      simp only [Engine.trace, live, Bool.false_eq_true, ↓reduceIte, stepped]
      erw [ih t finished]

theorem StepsN.run_prelude {img : Image KernelData} (G : Image.Instrs engineMachine img)
    {n : Nat} {a b : Thread KernelData} (steps : StepsN img n a b) {x : State img}
    {tid : Tid} (agrees : Agrees G.lifting x) (running : Running x tid a) (inputs : Nat → StepInputs) :
    ∃ y, LinuxUserPrelude.run Machine.Profile.platform x.machine (fun i => .run (inputs i)) n =
        .next y.machine [] ∧ Running y tid b ∧ Agrees G.lifting y := by
  let attempts := (List.range n).map inputs
  obtain ⟨y, advanced, here, remains⟩ := G.run_steps steps agrees running attempts (by simp [attempts])
  have ok : ((linuxUserVM img G.knows).run x (attempts.map .run)).ending ≠ .stuck := by
    simp [advanced]
  obtain ⟨ended, events, state⟩ := run_machine img G.knows x (attempts.map .run) ok
  rw [advanced] at ended events state
  have trace := machine_trace_runs x.machine attempts ended
  dsimp only at trace ended events state
  erw [events, ← state] at trace
  refine ⟨y, ?_, here, remains⟩
  simpa only [LinuxUserPrelude.run, LinuxUserPrelude.decisionsBefore, attempts, List.map_map, Function.comp_def] using trace

theorem _root_.X86Proofs.VM.Image.Instrs.run_reaches {th th' : Thread KernelData}
    (hr : Thread.InstrReaches img th th') {x : State img} (h : Agrees G.lifting x) {tid : Tid}
    (hrun : Running x tid th) :
    ∃ n, ∀ inputs : List StepInputs, inputs.length = n → ∃ y,
      (linuxUserVM img G.knows).run x (inputs.map .run) = ⟨y, [], .exhausted⟩ ∧
      Running y tid th' ∧ Agrees G.lifting y := by
  obtain ⟨n, hn⟩ := StepsN.of_reaches hr
  exact ⟨n, G.run_steps hn h hrun⟩

theorem _root_.X86Proofs.VM.Satisfies.run {f : Sym} {S : FnSpec KernelData}
    (hf : Satisfies img f S) (G : Image.Instrs engineMachine img) {c : S.Ctx}
    {args : CFG.Values Value Reg.count} {m : KernelData} (hpre : S.pre c args m)
    {s : List (Frame KernelData)} {t : Thread KernelData}
    (ht : Thread.enterFn img f args m s = some t) {x : State img} (h : Agrees G.lifting x)
    {tid : Tid} (hrun : Running x tid t) :
    ∃ o, S.post c o ∧ ∃ n, ∀ inputs : List StepInputs, inputs.length = n → ∃ y u,
      (linuxUserVM img G.knows).run x (inputs.map .run) = ⟨y, [], .exhausted⟩ ∧
      Running y tid u ∧ u.step img = Thread.ret img s o ∧ Agrees G.lifting y := by
  obtain ⟨o, hpost, t₀, u, ht₀, hreach, hret⟩ := hf.under hpre s
  rw [ht] at ht₀
  obtain rfl := Option.some.inj ht₀
  obtain ⟨_, hreach', rfl⟩ := (Thread.instr_simulates img).reaches hreach rfl
  obtain ⟨u', hu', hstep⟩ := Thread.instr_block (img := img) u
  obtain ⟨n, hn⟩ := G.run_reaches (hreach'.trans hu') h hrun
  refine ⟨o, hpost, n, fun inputs hlen => ?_⟩
  obtain ⟨y, hy, hrun', hagree⟩ := hn inputs hlen
  exact ⟨y, u', hy, hrun', hstep.trans hret, hagree⟩

def Answers (K : CFG.Values Value Reg.count → KernelData → Resume KernelData → Thread KernelData →
    Prop) (tid : Tid) : Prop :=
  ∀ (x : State img) (th : Thread KernelData) (args : CFG.Values Value Reg.count) (m : KernelData)
    (r : Resume KernelData), Agrees G.lifting x → Running x tid th →
    th.step img = .kernel args m r → (∃ t', K args m r t') →
    ∃ (ds : List Decision) (y : State img) (events : List Event) (t' : Thread KernelData),
      (linuxUserVM img G.knows).run x ds = ⟨y, events, .exhausted⟩ ∧ Running y tid t' ∧
      K args m r t' ∧ Agrees G.lifting y

theorem _root_.X86Proofs.VM.Image.Instrs.run_execK
    {K : CFG.Values Value Reg.count → KernelData → Resume KernelData → Thread KernelData → Prop}
    {tid : Tid} (hK : Answers G K tid) {t : Thread KernelData}
    {P : CFG.Output Value KernelData Reg.count → Prop} (he : Thread.ExecK img K t P)
    {x : State img} (h : Agrees G.lifting x) (hrun : Running x tid t) :
    ∃ o, P o ∧ ∃ (ds : List Decision) (y : State img) (events : List Event)
      (u : Thread KernelData), (linuxUserVM img G.knows).run x ds = ⟨y, events, .exhausted⟩ ∧
      Running y tid u ∧ u.step img = .done o ∧ Agrees G.lifting y := by
  induction he generalizing x with
  | @done t P o hdone hP =>
    obtain ⟨u, hu, hstep⟩ := Thread.instr_block (img := img) t
    obtain ⟨n, hn⟩ := G.run_reaches hu h hrun
    obtain ⟨y, hy, hrun', hagree⟩ := hn (List.replicate n ({} : StepInputs)) List.length_replicate
    exact ⟨o, hP, _, y, [], u, hy, hrun', hstep.trans hdone, hagree⟩
  | @next t v P hnext _ ih =>
    obtain ⟨u, hu, hstep⟩ := Thread.instr_block (img := img) t
    obtain ⟨n, hn⟩ := G.run_reaches (hu.tail (hstep.trans hnext)) h hrun
    obtain ⟨y, hy, hrun', hagree⟩ := hn (List.replicate n ({} : StepInputs)) List.length_replicate
    obtain ⟨o, hP, ds, z, events, w, hz, hrunz, hw, hagz⟩ := ih hagree hrun'
    refine ⟨o, hP, (List.replicate n ({} : StepInputs)).map .run ++ ds, z, [] ++ events, w, ?_,
      hrunz, hw, hagz⟩
    rw [DecisionSemantics.run_append hy, hz]
  | @kernel t P args m r hker hex _ ih =>
    obtain ⟨u, hu, hstep⟩ := Thread.instr_block (img := img) t
    obtain ⟨n, hn⟩ := G.run_reaches hu h hrun
    obtain ⟨y, hy, hrun', hagree⟩ := hn (List.replicate n ({} : StepInputs)) List.length_replicate
    obtain ⟨ds, z, events, t', hz, hrunz, hKt, hagz⟩ :=
      hK y u args m r hagree hrun' (hstep.trans hker) hex
    obtain ⟨o, hP, ds', w, events', v, hw, hrunw, hv, hagw⟩ := ih t' hKt hagz hrunz
    refine ⟨o, hP, (List.replicate n ({} : StepInputs)).map .run ++ (ds ++ ds'), w,
      [] ++ (events ++ events'), v, ?_, hrunw, hv, hagw⟩
    rw [DecisionSemantics.run_append hy, DecisionSemantics.run_append hz, hw]

theorem _root_.X86Proofs.VM.SatisfiesK.run
    {K : CFG.Values Value Reg.count → KernelData → Resume KernelData → Thread KernelData → Prop}
    {f : Sym} {S : FnSpec KernelData} (hf : SatisfiesK img K f S)
    (G : Image.Instrs engineMachine img) {tid : Tid} (hK : Answers G K tid) {c : S.Ctx}
    {args : CFG.Values Value Reg.count} {m : KernelData} (hpre : S.pre c args m)
    {t : Thread KernelData} (ht : Thread.enterFn img f args m [] = some t) {x : State img}
    (h : Agrees G.lifting x) (hrun : Running x tid t) :
    ∃ o, S.post c o ∧ ∃ (ds : List Decision) (y : State img) (events : List Event)
      (u : Thread KernelData), (linuxUserVM img G.knows).run x ds = ⟨y, events, .exhausted⟩ ∧
      Running y tid u ∧ u.step img = .done o ∧ Agrees G.lifting y := by
  obtain ⟨t₀, ht₀, he⟩ := hf c args m hpre
  rw [ht] at ht₀
  obtain rfl := Option.some.inj ht₀
  exact G.run_execK hK he h hrun

theorem StepsN.of_blockStep {img : Image KernelData} {t u : Thread KernelData}
    {F : Func KernelData} (hF : img.func t.fn = some F)
    (hs : t.blockStep img = .next u) :
    StepsN img (max 1 ((F.counts t.label).length - t.index)) t u := by
  generalize hm : (F.counts t.label).length - t.index = m
  induction m generalizing t with
  | zero =>
    have hlt : ¬ t.index + 1 < (F.counts t.label).length := by omega
    have hstep : t.step img = .next u := by
      rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF]
      exact hs
    exact .succ hstep (.zero u)
  | succ m ih =>
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hstep := Thread.step_inside hF hlt
      cases hadv : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
      | none =>
        rw [Thread.blockStep_of_func hF, Cursor.finish_of_advance_none hadv] at hs
        cases hs
      | some c =>
        rw [hadv] at hstep
        have hblock : ({ t with index := t.index + 1, cursor := c } : Thread KernelData).blockStep img = .next u := by
          rw [Thread.blockStep_of_func (t := { t with index := t.index + 1, cursor := c }) hF]
          change Thread.transfer img t.fn t.label t.stack (c.finish (dialect img.code)) = _
          rw [Cursor.finish_of_advance hadv, ← Thread.blockStep_of_func hF]
          exact hs
        have hrest := ih (t := { t with index := t.index + 1, cursor := c }) hF hblock (by show (F.counts t.label).length - (t.index + 1) = m; omega)
        have heq : max 1 (m + 1) = max 1 m + 1 := by omega
        rw [heq]
        exact .succ hstep hrest
    · have hstep : t.step img = .next u := by
        rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF]
        exact hs
      have heq : max 1 (m + 1) = 1 := by omega
      rw [heq]
      exact .succ hstep (.zero u)

theorem StepsN.trans {img : Image KernelData} {a b c : Thread KernelData}
    {n m : Nat} (hab : StepsN img n a b) (hbc : StepsN img m b c) :
    StepsN img (n + m) a c := by
  induction hab with
  | zero => simpa using hbc
  | succ h _ ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using StepsN.succ h (ih hbc)

theorem Thread.step_append_next {img : Image KernelData} {t u : Thread KernelData}
    (h : t.step img = .next u) (stack : List (Frame KernelData)) :
    (t.withStack (t.stack ++ stack)).step img = .next (u.withStack (u.stack ++ stack)) := by
  obtain ⟨F, found⟩ := Thread.step_func h (by simp)
  by_cases inside : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inside] at h
    cases advanced : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
    | none => simp only [advanced] at h; cases h
    | some cursor =>
      simp only [advanced] at h
      cases h
      rw [Thread.step_inside (t := t.withStack (t.stack ++ stack)) found inside]
      simp only [Thread.withStack_cursor, Thread.withStack_label, Thread.withStack_index, advanced]
      rfl
  · rw [Thread.step_last found inside] at h
    rw [Thread.step_last (t := t.withStack (t.stack ++ stack)) found inside]
    exact Thread.transfer_append_next h stack

theorem StepsN.append {img : Image KernelData} {t u : Thread KernelData} {n : Nat}
    (h : StepsN img n t u) (stack : List (Frame KernelData)) :
    StepsN img n (t.withStack (t.stack ++ stack)) (u.withStack (u.stack ++ stack)) := by
  induction h with
  | zero => exact .zero _
  | succ step rest ih => exact .succ (Thread.step_append_next step stack) ih

end LinuxUserProofs.VM
