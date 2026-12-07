import LinuxUserProofs.VM.Process
import LinuxUserProofs.VM.ExternalPipe
import LinuxUserProofs.Step.Tasks
import LinuxUserProofs.Step.Growth

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

inductive KernelInstr where
  | syscall
  | hlt
  | ud2
  | int3
  deriving DecidableEq

def KernelInstr.bytes : KernelInstr → List UInt8
  | .syscall => [0x0F, 0x05]
  | .hlt => [0xF4]
  | .ud2 => [0x0F, 0x0B]
  | .int3 => [0xCC]

def KernelAt (code : CodeMap) (a : BitVec 64) (i : KernelInstr) : Prop :=
  ∀ x ∈ codeRange a i.bytes, x ∈ code

def Resume.frames {σ : Type} : Resume σ → Sym × List (Frame σ)
  | .block f _ _ s => (f, s)
  | .thread t => (t.fn, t.stack)
  | .sigreturn r => Resume.frames r

structure Lifting (img : Image KernelData) (K : Knows) where
  Boundary : Thread KernelData → ThreadContext → Prop
  StackOk : Sym → List (Frame KernelData) → Prop
  resumes : ∀ {t c}, Boundary t c → Thread.resumes img K t c
  context : ∀ {t c c'}, Boundary t c → Thread.resumes img K t c' → Boundary t c'
  store : ∀ {t c} (k : KernelData), Boundary t c → Boundary (t.withStore k) c
  stack : ∀ {t c}, Boundary t c → StackOk t.fn t.stack
  enter : ∀ {f b c s t} (k : KernelData), ThreadReadyIn img.code c →
    img.blockAddr f b = some c.RIP → StackOk f s → Thread.enter img f b (argsOf c) k s = some t →
    Boundary t c
  fnAt : ∀ {a h}, img.fnAt a = some h → ∃ F, img.func h = some F ∧ img.blockAddr h F.entry = some a
  handler : ∀ {a h r}, img.fnAt a = some h → StackOk (Resume.frames r).1 (Resume.frames r).2 →
    StackOk h [.restorer, .signal r]
  kernel : ∀ {t c args m r}, Boundary t c → t.step img = .kernel args m r →
    ∃ i, KernelAt img.code c.RIP i
  sysNumber : ∀ {t c args m r F body}, Boundary t c → t.step img = .kernel args m r →
    img.func t.fn = some F → F.blocks t.label = some body → Body.callsSys body = true →
    args[0]'(by decide) = Reg.ofContext (Reg.ofIndex 0) c

variable {img : Image KernelData} {K : Knows} {k₀ : KernelData}

section Resumptions

variable (L : Lifting img K)

inductive ResumeOk : Resume KernelData → Prop where
  | block {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} :
      L.StackOk f s → (∀ r, Frame.signal r ∈ s → ResumeOk r) → ResumeOk (.block f site cont s)
  | thread {t : Thread KernelData} :
      (∃ c, L.Boundary t c) → (∀ r, Frame.signal r ∈ t.stack → ResumeOk r) → ResumeOk (.thread t)
  | sigreturn {r : Resume KernelData} : ResumeOk r → ResumeOk (.sigreturn r)

def SignalsOk (s : List (Frame KernelData)) : Prop :=
  ∀ r, Frame.signal r ∈ s → ResumeOk L r

end Resumptions

variable {L : Lifting img K}

theorem ResumeOk.stackOk {r : Resume KernelData} (h : ResumeOk L r) :
    L.StackOk (Resume.frames r).1 (Resume.frames r).2 := by
  induction h with
  | block hs _ => exact hs
  | thread hb _ =>
    obtain ⟨c, hb⟩ := hb
    exact L.stack hb
  | sigreturn _ ih => exact ih

theorem ResumeOk.signals {r : Resume KernelData} (h : ResumeOk L r) :
    SignalsOk L (Resume.frames r).2 := by
  induction h with
  | block _ hsig => exact hsig
  | thread _ hsig => exact hsig
  | sigreturn _ ih => exact ih

theorem ResumeOk.of_boundary {t : Thread KernelData} {c : ThreadContext} (hb : L.Boundary t c)
    (hsig : SignalsOk L t.stack) : ResumeOk L (.thread t) :=
  .thread ⟨c, hb⟩ hsig

theorem Frame.innermostSignal_mem {σ : Type} {s : List (Frame σ)} {r : Resume σ}
    (h : Frame.innermostSignal s = some r) : Frame.signal r ∈ s := by
  induction s with
  | nil => exact nomatch h
  | cons fr rest ih =>
    cases fr with
    | call g k guard => exact List.mem_cons_of_mem _ (ih h)
    | restorer => exact List.mem_cons_of_mem _ (ih h)
    | signal r' =>
      simp only [Frame.innermostSignal_signal, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self

theorem Resume.settle_store {mem : KernelData} {c : ThreadContext} {r : Resume KernelData}
    {t : Thread KernelData} (h : Resume.settle img K mem c r = some t) : t.cursor.store = mem := by
  have hhandler : ∀ r', Resume.handler img mem c r' = some t → t.cursor.store = mem := by
    intro r' hh
    unfold Resume.handler Thread.enterAt at hh
    split at hh
    · exact nomatch hh
    · obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some hh
      rfl
  match r, h with
  | .block f site cont s, h =>
    simp only [Resume.settle] at h
    split at h
    · obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some h
      rfl
    · split at h
      · obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some h
        rfl
      · exact hhandler _ h
  | .thread t₀, h =>
    simp only [Resume.settle] at h
    split at h
    · cases h
      rfl
    · exact hhandler _ h
  | .sigreturn r', h =>
    simp only [Resume.settle] at h
    exact Resume.settle_store h

theorem ResumeOk.handler {r : Resume KernelData} {mem : KernelData} {c : ThreadContext}
    {t : Thread KernelData} (hr : ResumeOk L r) (hready : ThreadReadyIn img.code c)
    (h : Resume.handler img mem c r = some t) :
    L.Boundary t c ∧ SignalsOk L t.stack ∧ t.cursor.store = mem := by
  unfold Resume.handler Thread.enterAt at h
  split at h
  · exact nomatch h
  · rename_i hname hfnAt
    obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enterFn_eq_some h
    obtain ⟨F', hF', haddr⟩ := L.fnAt hfnAt
    rw [hF] at hF'
    obtain rfl := Option.some.inj hF'
    refine ⟨L.enter mem hready haddr (L.handler hfnAt hr.stackOk)
      (Thread.enter_of_blocks hF hb _ _ _), ?_, rfl⟩
    intro r' hr'
    simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or,
      Frame.signal.injEq] at hr'
    subst hr'
    exact hr

theorem ResumeOk.settle {r : Resume KernelData} {mem : KernelData} {c : ThreadContext}
    {t : Thread KernelData} (hr : ResumeOk L r) (hready : ThreadReadyIn img.code c)
    (h : Resume.settle img K mem c r = some t) :
    L.Boundary t c ∧ SignalsOk L t.stack ∧ t.cursor.store = mem := by
  cases hr with
  | @block f site cont s hs hsig =>
    simp only [Resume.settle] at h
    split at h
    · rename_i haddr
      refine ⟨L.enter mem hready haddr hs h, ?_, ?_⟩
      · rw [Thread.enter_stack_eq h]; exact hsig
      · obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some h; rfl
    · split at h
      · rename_i _ haddr
        refine ⟨L.enter mem hready haddr hs h, ?_, ?_⟩
        · rw [Thread.enter_stack_eq h]; exact hsig
        · obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some h; rfl
      · exact (ResumeOk.block hs hsig).handler hready h
  | @thread t₀ hb hsig =>
    simp only [Resume.settle] at h
    split at h
    · rename_i hres
      cases h
      obtain ⟨c₀, hb₀⟩ := hb
      exact ⟨L.store mem (L.context hb₀ hres), hsig, rfl⟩
    · exact (ResumeOk.thread hb hsig).handler hready h
  | sigreturn hr' =>
    simp only [Resume.settle] at h
    exact hr'.settle hready h

section Invariant

variable (L)

structure InstrRel (t : Thread KernelData) (s : KernelState) : Prop where
  user : UserCurrent s.external
  ready : ReadyMidRepAt 0 true s
  rep : s.Repeat_String_Operation = true → RepStringIn img.code s.RIP
  fsgs : UserSegmentsReady s.CS s.FS s.GS
  setup : SyscallSetup s
  code : CodeIn img.code s
  store : t.cursor.store = s.external
  boundary : L.Boundary t (ThreadContext.capture s)

def RunRule : Prop :=
  ∀ (t t' : Thread KernelData) (s : KernelState), InstrRel L t s → t.step img = .next t' →
    ∀ inputs : StepInputs, ∃ u, Engine.step Machine.Profile.platform s (.run inputs) = .next u [] ∧
      InstrRel L t' u ∧ SameTasks s.external u.external

def TaskAgrees (m : KernelState) (t : Tid) : Position img → Prop
  | .user th => ∃ task c, m.external.task? t = some task ∧ userContext? m t task.phase = some c ∧
      ThreadReadyIn img.code c ∧ L.Boundary th c ∧ SignalsOk L th.stack ∧
      th.cursor.store = m.external ∧ (task.phase = .user → m.CPL = 3)
  | .kernel r => ∃ task, m.external.task? t = some task ∧ userContext? m t task.phase = none ∧
      ResumeOk L r

structure Agrees (x : State img) : Prop where
  machine : MachineOk img x.machine x.positions
  tasks : ∀ t pos, x.positions t = some pos → TaskAgrees L x.machine t pos

end Invariant

theorem TaskAgrees.resumeOk {m : KernelState} {t : Tid} {pos : Position img}
    (h : TaskAgrees L m t pos) : ResumeOk L pos.resume := by
  cases pos with
  | user th =>
    obtain ⟨task, c, -, -, -, hb, hsig, -, -⟩ := h
    exact .of_boundary hb hsig
  | kernel r =>
    obtain ⟨task, -, -, hr⟩ := h
    exact hr

theorem settle_some {m : KernelState} {base positions : Tid → Option (Position img)}
    (h : settle img K k₀ m base = some positions) :
    (∀ t, settleTask img K k₀ m t (base t) = some (positions t)) ∧ MachineOk img m positions := by
  unfold settle at h
  split at h
  · rename_i hall
    simp only at h
    split at h
    · rename_i hok
      cases h
      exact ⟨fun t => (Option.some_get (hall t)).symm, hok⟩
    · exact nomatch h
  · exact nomatch h

theorem settle_eq {m : KernelState} {base f : Tid → Option (Position img)}
    (hf : ∀ t, settleTask img K k₀ m t (base t) = some (f t)) (hok : MachineOk img m f) :
    settle img K k₀ m base = some f := by
  have hall : ∀ t, (settleTask img K k₀ m t (base t)).isSome := fun t => by rw [hf t]; rfl
  have hfun : (fun t => (settleTask img K k₀ m t (base t)).get (hall t)) = f := by
    funext t
    simp only [hf t, Option.get_some]
  unfold settle
  rw [dite_eq_left hall]
  simp only [hfun, hok, ↓reduceIte]

theorem TaskAgrees.settle {m : KernelState} {t : Tid} {pos pos' : Position img}
    (hpos : ResumeOk L pos.resume)
    (h : settleTask img K k₀ m t (some pos) = some (some pos')) : TaskAgrees L m t pos' := by
  simp only [settleTask] at h
  split at h
  · exact nomatch h
  · rename_i task htask
    split at h
    · rename_i hc
      split at h
      · rename_i r
        cases h
        exact ⟨task, htask, hc, hpos⟩
      · split at h
        · cases h
          exact ⟨task, htask, hc, hpos⟩
        · exact nomatch h
    · rename_i c hc
      split at h
      · rename_i hguard
        obtain ⟨hready, hcpl, -⟩ := hguard
        cases hs : Resume.settle img K m.external c pos.resume with
        | none => rw [hs] at h; exact nomatch h
        | some th =>
          rw [hs] at h
          cases h
          obtain ⟨hb, hsig, hstore⟩ := hpos.settle hready hs
          exact ⟨task, c, htask, hc, hready, hb, hsig, hstore, hcpl⟩
      · exact nomatch h

theorem Agrees.settle {m : KernelState} {base positions : Tid → Option (Position img)}
    (hbase : ∀ t pos, base t = some pos → ResumeOk L pos.resume)
    (h : settle img K k₀ m base = some positions) : Agrees L ⟨m, positions⟩ := by
  obtain ⟨htasks, hok⟩ := settle_some h
  refine ⟨hok, fun t pos' hpos' => ?_⟩
  have hs := htasks t
  dsimp only at hpos'
  rw [hpos'] at hs
  cases hb : base t with
  | none => rw [hb] at hs; simp [settleTask] at hs
  | some pos =>
    rw [hb] at hs
    exact TaskAgrees.settle (hbase t pos hb) hs

theorem memory_space_of {k : KernelData} {t : Tid} {task : Task} {space : AddressSpace}
    (hcurrent : k.current = some t) (htask : k.task? t = some task)
    (hspace : k.space? task.space = some space) : Memory.space k = space := by
  simp [Memory.space, KernelData.currentSpace?, KernelData.currentTask?, hcurrent, htask, hspace]

theorem codeIn_of_space {m : KernelState} {t : Tid} {task : Task} {sid : AddressSpaceId}
    (hcurrent : m.external.current = some t) (htask : m.external.task? t = some task)
    (hsid : task.space = sid) (h : CodeInSpace img m.external sid) : CodeIn img.code m := by
  obtain ⟨space, hspace, hcode⟩ := h
  subst hsid
  have hmem := memory_space_of hcurrent htask hspace
  intro x hx
  obtain ⟨hlow, mapping, hmapping, hexec, hbyte⟩ := hcode x hx
  refine ⟨hlow, mapping, ?_, hexec, ?_⟩
  · change (Memory.space m.external).mappingAt? x.1.toNat = some mapping
    rw [hmem]; exact hmapping
  · change Memory.byte (Memory.space m.external) m.external.backing x.1.toNat = x.2
    rw [hmem]; exact hbyte

theorem space_of_codeIn {m : KernelState} {t : Tid} {task : Task}
    (hcurrent : m.external.current = some t) (htask : m.external.task? t = some task)
    (hspace : (m.external.space? task.space).isSome = true) (h : CodeIn img.code m) :
    CodeInSpace img m.external task.space := by
  obtain ⟨space, hspace'⟩ := Option.isSome_iff_exists.mp hspace
  have hmem := memory_space_of hcurrent htask hspace'
  refine ⟨space, hspace', fun x hx => ?_⟩
  obtain ⟨hlow, mapping, hmapping, hexec, hbyte⟩ := h x hx
  refine ⟨hlow, mapping, ?_, hexec, ?_⟩
  · have : (Memory.space m.external).mappingAt? x.1.toNat = some mapping := hmapping
    rwa [hmem] at this
  · have : Memory.byte (Memory.space m.external) m.external.backing x.1.toNat = x.2 := hbyte
    rwa [hmem] at this

theorem CodeInSpace.of_eq {k k' : KernelData} {sid : AddressSpaceId}
    (hspaces : k'.spaces = k.spaces) (hbacking : k'.backing = k.backing)
    (h : CodeInSpace img k sid) : CodeInSpace img k' sid := by
  obtain ⟨space, hspace, hcode⟩ := h
  refine ⟨space, ?_, ?_⟩
  · unfold KernelData.space? at hspace ⊢
    rw [hspaces]; exact hspace
  · rw [hbacking]; exact hcode

theorem userContext?_user {m : KernelState} {t : Tid} (hcurrent : m.external.current = some t) :
    userContext? m t .user = some (ThreadContext.capture m) := by
  simp [userContext?, hcurrent]

theorem userContext?_of_not_current {m m' : KernelState} {t : Tid} (phase : Task.Phase)
    (hne : m.external.current ≠ some t) (hne' : m'.external.current ≠ some t) :
    userContext? m' t phase = userContext? m t phase := by
  cases phase with
  | user => simp [userContext?, hne, hne']
  | _ => rfl

theorem userContext?_current {m m' : KernelState} {t : Tid} {phase : Task.Phase}
    (hcurrent : m'.external.current = m.external.current) (h : userContext? m t phase = none) :
    userContext? m' t phase = none := by
  cases phase with
  | user =>
    simp only [userContext?, hcurrent] at h ⊢
    split at h
    · exact nomatch h
    · rename_i hne
      simp [hne]
  | parked c => exact nomatch h
  | syscall _ => rfl
  | blocked _ _ => rfl
  | interrupted _ _ => rfl
  | trapped _ => rfl
  | starting _ _ | exiting _ | exec => rfl

theorem userContext?_of_current {m m' : KernelState} {t : Tid} (phase : Task.Phase)
    (hcurrent : m'.external.current = m.external.current) (hne : m.external.current ≠ some t) :
    userContext? m' t phase = userContext? m t phase := by
  cases phase with
  | user =>
    have hne' : m'.external.current ≠ some t := hcurrent ▸ hne
    simp [userContext?, hne, hne']
  | _ => rfl

theorem lift_at_of_install {ρ : RegMap} {n : Nat} {regs : Values Value n} {u : KernelState}
    (h : At ρ regs ((ThreadContext.capture u).install (default : KernelState))) : At ρ regs u :=
  fun i j hij =>
    let ⟨hj, hval⟩ := h i j hij
    ⟨hj, hval.trans (Reg.read_install _ u default)⟩

theorem TaskAgrees.user {m : KernelState} {t : Tid} {th : Thread KernelData} {task : Task}
    (h : TaskAgrees L m t (.user th)) (htask : m.external.task? t = some task)
    (huser : task.phase = .user) :
    m.external.current = some t ∧ m.CPL = 3 ∧ ThreadReadyIn img.code (ThreadContext.capture m) ∧
      L.Boundary th (ThreadContext.capture m) ∧ SignalsOk L th.stack ∧
      th.cursor.store = m.external := by
  obtain ⟨task', c, htask', hc, hready, hb, hsig, hstore, hcpl⟩ := h
  rw [htask] at htask'
  cases htask'
  rw [huser] at hc hcpl
  simp only [userContext?] at hc
  split at hc
  · rename_i hcurrent
    cases hc
    exact ⟨hcurrent, hcpl rfl, hready, hb, hsig, hstore⟩
  · exact nomatch hc

theorem TaskAgrees.kernel_context {m : KernelState} {t : Tid} {r : Resume KernelData} {task : Task}
    (h : TaskAgrees L m t (.kernel r)) (htask : m.external.task? t = some task) :
    userContext? m t task.phase = none ∧ ResumeOk L r := by
  obtain ⟨task', htask', hc, hr⟩ := h
  rw [htask] at htask'
  cases htask'
  exact ⟨hc, hr⟩

theorem Agrees.instrRel {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    {task : Task} (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.user th)) (htask : x.machine.external.task? t = some task)
    (huser : task.phase = .user) :
    InstrRel L (th.withStore x.machine.external) x.machine := by
  obtain ⟨-, hcpl, hready, hb, -, -⟩ := (h.tasks t _ hpos).user htask huser
  obtain ⟨⟨sid, hcode, hspaces⟩, hproc, hsetup⟩ := h.machine ⟨t, _, hpos⟩
  obtain ⟨task', htask', hsid⟩ := hspaces t _ hpos
  rw [htask] at htask'
  cases htask'
  have hspace : (x.machine.external.space? task.space).isSome = true := by
    obtain ⟨space, hspace, -⟩ := hcode
    rw [hsid, hspace]; rfl
  exact ⟨⟨t, task, hcurrent, htask, huser, hspace⟩,
    readyMidRepAt_install' (tsc := 0) (pageFaultPresent := true) hready.ready hproc hcpl,
    hready.rep, hready.ready.fsgs, hsetup, codeIn_of_space hcurrent htask hsid hcode, rfl,
    L.store _ hb⟩

theorem Thread.transfer_stack {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    {tr : CFG.Transfer Value KernelData Target Target.sig Reg.count} {t' : Thread KernelData}
    (h : Thread.transfer img f b stack tr = .next t') :
    t'.stack = stack ∨ (∃ g k guard, t'.stack = .call g k guard :: stack) ∨
      ∃ fr, stack = fr :: t'.stack := by
  have hopt : ∀ {o : Option (Thread KernelData)} {st : List (Frame KernelData)},
      (∀ u, o = some u → u.stack = st) → Thread.Outcome.ofOption o = .next t' → t'.stack = st := by
    intro o st hst ho
    rw [Thread.Outcome.ofOption_eq_next] at ho
    exact hst t' ho
  match tr, h with
  | .jump ⟨.local b', args, m⟩, h => exact .inl (hopt (fun _ => Thread.enter_stack_eq) h)
  | .jump ⟨.fn g, args, m⟩, h => exact .inl (hopt (fun _ => Thread.enterFn_stack_eq) h)
  | .jump ⟨.dyn, args, m⟩, h => exact .inl (hopt (fun _ => Thread.enterAt_stack_eq) h)
  | .jump ⟨.sys, args, m⟩, h => exact nomatch h
  | .jump ⟨.trap, args, m⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, args, m⟩, h =>
    have h' := (Thread.transfer_jump_sigreturn img f b stack args m).symm.trans h
    split at h' <;> exact nomatch h'
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' =>
        exact .inr (.inl ⟨f, k, guard, hopt (fun _ => Thread.enter_stack_eq) h⟩)
      | fn g =>
        exact .inr (.inl ⟨f, k, guard, hopt (fun _ => Thread.enterFn_stack_eq) h⟩)
      | dyn =>
        exact .inr (.inl ⟨f, k, guard, hopt (fun _ => Thread.enterAt_stack_eq) h⟩)
      | sys => exact nomatch h
      | trap => exact nomatch h
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h =>
    simp only [Thread.transfer_returned] at h
    match stack, h with
    | [], h => exact nomatch h
    | .call g k guard :: rest, h =>
      simp only [Thread.ret_call] at h
      split at h
      · exact .inr (.inr ⟨_, by rw [hopt (fun _ => Thread.enter_stack_eq) h]⟩)
      · exact nomatch h
    | .restorer :: rest, h =>
      simp only [Thread.ret_restorer] at h
      split at h
      · exact .inr (.inr ⟨_, by rw [hopt (fun _ => Thread.enterAt_stack_eq) h]⟩)
      · exact nomatch h
    | .signal _ :: rest, h => exact nomatch h
  | .stuck, h => exact nomatch h

theorem Thread.step_stack {t t' : Thread KernelData} (h : t.step img = .next t') :
    t'.stack = t.stack ∨ (∃ g k guard, t'.stack = .call g k guard :: t.stack) ∨
      ∃ fr, t.stack = fr :: t'.stack := by
  obtain ⟨F, hF⟩ := Thread.step_func h (by simp)
  by_cases hlt : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hF hlt] at h
    split at h
    · cases h
      exact .inl rfl
    · exact nomatch h
  · rw [Thread.step_last hF hlt] at h
    exact Thread.transfer_stack h

theorem SignalsOk.step {t t' : Thread KernelData} (hsig : SignalsOk L t.stack)
    (h : t.step img = .next t') : SignalsOk L t'.stack := by
  intro r hr
  rcases Thread.step_stack h with he | ⟨g, k, guard, he⟩ | ⟨fr, he⟩
  · rw [he] at hr; exact hsig r hr
  · rw [he] at hr
    rcases List.mem_cons.mp hr with h' | h'
    · exact nomatch h'
    · exact hsig r h'
  · exact hsig r (by rw [he]; exact List.mem_cons_of_mem _ hr)

theorem Thread.step_kernel {t : Thread KernelData} {args : CFG.Values Value Reg.count}
    {m : KernelData} {r : Resume KernelData} (h : t.step img = .kernel args m r) :
    (∃ k, r = .block t.fn t.label k t.stack) ∨
      ∃ r', r = .sigreturn r' ∧ Frame.innermostSignal t.stack = some r' := by
  obtain ⟨F, hF⟩ := Thread.step_func h (by simp)
  by_cases hlt : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hF hlt] at h
    split at h <;> exact nomatch h
  · rw [Thread.step_last hF hlt] at h
    generalize t.cursor.finish (dialect img.code) = tr at h
    match tr, h with
    | .jump ⟨.local b', args, m⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
    | .jump ⟨.fn g, args, m⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
    | .jump ⟨.dyn, args, m⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
    | .jump ⟨.sys, args, m⟩, h => exact nomatch h
    | .jump ⟨.trap, args, m⟩, h => exact nomatch h
    | .jump ⟨.sigreturn, args, m⟩, h =>
      rw [Thread.transfer_jump_sigreturn] at h
      split at h
      · rename_i r' hr'
        cases h
        exact .inr ⟨r', rfl, hr'⟩
      · exact nomatch h
    | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
      cases target with
      | «local» k =>
        cases label with
        | «local» b' => exact absurd h Thread.Outcome.ofOption_ne_kernel
        | fn g => exact absurd h Thread.Outcome.ofOption_ne_kernel
        | dyn => exact absurd h Thread.Outcome.ofOption_ne_kernel
        | sys =>
          rw [Thread.transfer_call_sys] at h
          cases h
          exact .inl ⟨k, rfl⟩
        | trap =>
          rw [Thread.transfer_call_trap] at h
          cases h
          exact .inl ⟨k, rfl⟩
        | sigreturn => exact nomatch h
      | _ => cases label <;> exact nomatch h
    | .returned o, h =>
      simp only [Thread.transfer_returned] at h
      match t.stack, h with
      | [], h => exact nomatch h
      | .call g k guard :: rest, h =>
        simp only [Thread.ret_call] at h
        split at h
        · exact absurd h Thread.Outcome.ofOption_ne_kernel
        · exact nomatch h
      | .restorer :: rest, h =>
        simp only [Thread.ret_restorer] at h
        split at h
        · exact absurd h Thread.Outcome.ofOption_ne_kernel
        · exact nomatch h
      | .signal _ :: rest, h => exact nomatch h
    | .stuck, h => exact nomatch h

theorem ResumeOk.of_kernel {t : Thread KernelData} {c : ThreadContext}
    {args : CFG.Values Value Reg.count} {m : KernelData} {r : Resume KernelData}
    (hb : L.Boundary t c) (hsig : SignalsOk L t.stack) (h : t.step img = .kernel args m r) :
    ResumeOk L r := by
  rcases Thread.step_kernel h with ⟨k, rfl⟩ | ⟨r', rfl, hr⟩
  · exact .block (L.stack hb) hsig
  · exact .sigreturn (hsig r' (Frame.innermostSignal_mem hr))

theorem engine_run_user {s u : KernelState} {inputs : StepInputs} {events : List Event}
    (h : Engine.step Machine.Profile.platform s (.run inputs) = .next u events) :
    ∃ t task, s.external.current = some t ∧ s.external.task? t = some task ∧
      task.phase = .user ∧ (s.external.space? task.space).isSome = true := by
  cases hcurrent : s.external.current with
  | none =>
    simp only [Engine.step, hcurrent, Option.isNone_none, Bool.true_and] at h
    split at h <;> cases h
  | some t =>
    cases href : s.external.userExecution? t with
    | none =>
      simp [Engine.step, hcurrent, href] at h
    | some ref =>
      refine ⟨t, ref.task, rfl, TaskAt.lookup ref.toTaskAt, ?_, ref.spacePresent⟩
      have huser := ref.user
      change ref.task.phase.isUser = true at huser
      revert huser
      cases ref.task.phase <;> simp [Task.Phase.isUser]

theorem resumeOk_setPosition {m : KernelState} {positions : Tid → Option (Position img)} {t : Tid}
    {p : Position img} (hagree : ∀ t' pos, positions t' = some pos → TaskAgrees L m t' pos)
    (hp : ResumeOk L p.resume) :
    ∀ t' pos, setPosition positions t (some p) t' = some pos → ResumeOk L pos.resume := by
  intro t' pos hpos
  by_cases ht : t' = t
  · subst ht
    rw [setPosition_same] at hpos
    cases hpos
    exact hp
  · rw [setPosition_other _ _ ht] at hpos
    exact (hagree t' pos hpos).resumeOk

theorem resumeOk_setPosition_none {m : KernelState} {positions : Tid → Option (Position img)}
    {t : Tid} (hagree : ∀ t' pos, positions t' = some pos → TaskAgrees L m t' pos) :
    ∀ t' pos, setPosition positions t none t' = some pos → ResumeOk L pos.resume := by
  intro t' pos hpos
  by_cases ht : t' = t
  · subst ht
    rw [setPosition_same] at hpos
    exact nomatch hpos
  · rw [setPosition_other _ _ ht] at hpos
    exact (hagree t' pos hpos).resumeOk

theorem grownStep_next {positions : Tid → Option (Position img)} {th th' : Thread KernelData}
    {s : KernelState} {inputs : StepInputs}
    (h : grownStep img positions th s inputs = .next th') :
    ∃ k, (growthStore? s inputs = some k ∨ retryStore? s inputs = some k) ∧
      SpaceOk img k positions ∧ (th.withStore k).step img = .next th' := by
  unfold grownStep at h
  split at h
  · exact nomatch h
  · rename_i grown hgrowth
    split at h
    · rename_i space
      split at h
      · split at h
        · rename_i repaired hrepair
          split at h
          · exact ⟨repaired, Or.inr hrepair, by assumption, h⟩
          · exact nomatch h
        · exact nomatch h
      · exact ⟨grown, Or.inl hgrowth, space, h⟩
    · exact nomatch h

theorem retryStore?_user {s : KernelState} {inputs : StepInputs} {k : KernelData} {t : Tid}
    (h : retryStore? s inputs = some k) (hcurrent : s.external.current = some t) :
    k.current = some t ∧ ∃ task, k.task? t = some task ∧ task.phase = .user := by
  unfold retryStore? at h
  rw [hcurrent] at h
  obtain ⟨_, same, h⟩ := Option.bind_eq_some_iff.mp h
  cases same
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨repaired, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨user, _, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  refine ⟨user.selected, user.task, (Option.some_get user.present).symm, ?_⟩
  have phase := user.user
  change user.task.phase.isUser = true at phase
  revert phase
  cases user.task.phase <;> simp [Task.Phase.isUser]

theorem growthStore?_user {s : KernelState} {inputs : StepInputs} {k : KernelData} {t : Tid}
    (h : growthStore? s inputs = some k) (hcurrent : s.external.current = some t) :
    k.current = some t ∧ ∃ task, k.task? t = some task ∧ task.phase = .user := by
  unfold growthStore? at h
  split at h
  · exact nomatch h
  · rw [hcurrent] at h
    simp only at h
    split at h
    · exact nomatch h
    · split at h
      · rename_i task trap stopped hrun
        have hstopped := run_trap_current hrun
        obtain ⟨-, -, task₀, start, count, permissions, kind, htask₀, -, rfl⟩ :=
          growStack?_eq_some h
        have hcur : (StackGrowth.grow stopped.external task₀.space start count permissions
            kind).current = stopped.external.current := by
          unfold StackGrowth.grow; split <;> rfl
        have htasks : (StackGrowth.grow stopped.external task₀.space start count permissions
            kind).tasks = stopped.external.tasks := by
          unfold StackGrowth.grow; split <;> rfl
        refine ⟨hcur.trans hstopped, { task₀ with phase := .user }, ?_, rfl⟩
        rw [task?_modifyTask]
        simp only [↓reduceIte]
        change ((StackGrowth.grow stopped.external task₀.space start count permissions
          kind).tasks.get? t).map _ = _
        rw [htasks]
        change (stopped.external.task? t).map _ = _
        rw [htask₀]
        rfl
      · exact nomatch h

theorem Agrees.instrRel_external {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.user th)) (htask : x.machine.external.task? t = some task)
    (huser : task.phase = .user) {k : KernelData} (hkcurrent : k.current = some t)
    {task' : Task} (hktask : k.task? t = some task') (hkuser : task'.phase = .user)
    (hspace : SpaceOk img k x.positions) :
    InstrRel L (th.withStore k) { x.machine with external := k } := by
  have hrel := h.instrRel hcurrent hpos htask huser
  obtain ⟨-, -, -, hb, -, -⟩ := (h.tasks t _ hpos).user htask huser
  obtain ⟨sid, hcode, hlifted⟩ := hspace
  obtain ⟨task'', htask'', hsid⟩ := hlifted t _ hpos
  rw [hktask] at htask''
  cases htask''
  have hthread := ReadyMidRepAt.thread hrel.ready hrel.fsgs
  have hproc := (ReadyMidRepAt.processor hrel.ready).external k
  have hcpl := ReadyMidRepAt.cpl hrel.ready
  have hpresent : (k.space? task'.space).isSome = true := by
    obtain ⟨space, hs, -⟩ := hcode
    rw [hsid, hs]
    rfl
  exact ⟨⟨t, task', hkcurrent, hktask, hkuser, hpresent⟩,
    readyMidRepAt_install' (tsc := 0) (pageFaultPresent := true) hthread hproc hcpl,
    hrel.rep, hrel.fsgs, hrel.setup.external k,
    codeIn_of_space (m := { x.machine with external := k }) hkcurrent hktask hsid hcode, rfl,
    L.store k hb⟩

theorem Agrees.run (hrun : RunRule L) {x y : State img} {inputs : StepInputs}
    {events : List Event} (h : Agrees L x) (hstep : step img K x (.run inputs) = .next y events) :
    Agrees L y := by
  obtain ⟨hengine, hnext⟩ := step_next hstep
  obtain ⟨own, hown, hsettle⟩ := nextPositions_some hnext
  obtain ⟨t, task, hcurrent, htask, huser, -⟩ := engine_run_user hengine
  simp only [ownPositions, hcurrent] at hown
  split at hown
  case h_2 => exact nomatch hown
  rename_i th hpos
  obtain ⟨m, positions⟩ := y
  obtain ⟨-, -, -, hb, hsig, -⟩ := (h.tasks t _ hpos).user htask huser
  have hsig' : SignalsOk L (th.withStore x.machine.external).stack := hsig
  have hb' := L.store x.machine.external hb
  refine Agrees.settle (base := own) ?_ hsettle
  cases ho : (th.withStore x.machine.external).step img with
  | next th' =>
    rw [ho] at hown
    cases hown
    obtain ⟨u, -, hrel, -⟩ := hrun _ th' x.machine (h.instrRel hcurrent hpos htask huser) ho inputs
    exact resumeOk_setPosition h.tasks (.of_boundary hrel.boundary (hsig'.step ho))
  | kernel args mem r =>
    rw [ho] at hown
    cases hown
    exact resumeOk_setPosition h.tasks (ResumeOk.of_kernel hb' hsig' ho)
  | done o => rw [ho] at hown; exact nomatch hown
  | stuck =>
    rw [ho] at hown
    simp only [runPositions, stuckPositions] at hown
    split at hown
    · rename_i th' hg
      cases hown
      obtain ⟨k, hk, hspace, hkstep⟩ := grownStep_next hg
      obtain ⟨hkcurrent, task', hktask, hkuser⟩ :=
        hk.elim (growthStore?_user · hcurrent) (retryStore?_user · hcurrent)
      have hsigk : SignalsOk L (th.withStore k).stack := hsig
      obtain ⟨u, -, hrel, -⟩ := hrun _ th' _ (h.instrRel_external hcurrent hpos htask huser
        hkcurrent hktask hkuser hspace) hkstep inputs
      exact resumeOk_setPosition h.tasks (.of_boundary hrel.boundary (hsigk.step hkstep))
    · split at hown
      · cases hown
        exact fun t' pos hpos => (h.tasks t' pos hpos).resumeOk
      · exact nomatch hown

theorem Agrees.schedule {x y : State img} {t : Tid} {events : List Event} (h : Agrees L x)
    (hstep : step img K x (.schedule t) = .next y events) : Agrees L y := by
  obtain ⟨-, hnext⟩ := step_next hstep
  obtain ⟨own, hown, hsettle⟩ := nextPositions_some hnext
  simp only [ownPositions, Option.some.injEq] at hown
  subst hown
  obtain ⟨m, positions⟩ := y
  exact Agrees.settle (fun t pos hpos => (h.tasks t pos hpos).resumeOk) hsettle

theorem Agrees.resume {x y : State img} {t : Tid} {answers : List Syscalls.Answer}
    {events : List Event} (h : Agrees L x)
    (hstep : step img K x (.resume t answers) = .next y events) : Agrees L y := by
  obtain ⟨-, hnext⟩ := step_next hstep
  obtain ⟨own, hown, hsettle⟩ := nextPositions_some hnext
  simp only [ownPositions, Option.some.injEq] at hown
  subst hown
  obtain ⟨m, positions⟩ := y
  exact Agrees.settle (fun t pos hpos => (h.tasks t pos hpos).resumeOk) hsettle

theorem Agrees.trigger {x y : State img} {file : LinuxUser.OpenFileId}
    {answers : List Syscalls.Answer} {events : List Event} (h : Agrees L x)
    (hstep : step img K x (.trigger file answers) = .next y events) : Agrees L y := by
  obtain ⟨-, hnext⟩ := step_next hstep
  obtain ⟨own, hown, hsettle⟩ := nextPositions_some hnext
  simp only [ownPositions, Option.some.injEq] at hown
  subst hown
  obtain ⟨m, positions⟩ := y
  exact Agrees.settle (fun t pos hpos => (h.tasks t pos hpos).resumeOk) hsettle

theorem Agrees.reply {x y : State img} {answers : List Syscalls.Answer} {events : List Event}
    (h : Agrees L x) (hstep : step img K x (.reply answers) = .next y events) : Agrees L y := by
  obtain ⟨-, hnext⟩ := step_next hstep
  obtain ⟨own, hown, hsettle⟩ := nextPositions_some hnext
  simp only [ownPositions, Option.some.injEq] at hown
  subst hown
  obtain ⟨m, positions⟩ := y
  refine Agrees.settle (fun t pos hpos => ?_) hsettle
  unfold born at hpos
  split at hpos
  · rename_i pos' hpos'
    cases hpos
    exact (h.tasks t _ hpos').resumeOk
  · split at hpos
    · cases hcur : x.machine.external.current with
      | none => rw [hcur] at hpos; exact nomatch hpos
      | some t₀ =>
        rw [hcur] at hpos
        exact (h.tasks t₀ pos hpos).resumeOk
    · exact nomatch hpos

theorem Agrees.reapExternal {x y : State img} (h : Agrees L x) {pid : ProcessId} {events : List Event}
    (hstep : step img K x (.reapExternal pid) = .next y events) : Agrees L y := by
  obtain ⟨-, hnext⟩ := step_next hstep
  obtain ⟨own, hown, hsettle⟩ := nextPositions_some hnext
  simp only [ownPositions, Option.some.injEq] at hown
  subst hown
  obtain ⟨m, positions⟩ := y
  exact Agrees.settle (fun t pos hpos => (h.tasks t pos hpos).resumeOk) hsettle

theorem Agrees.network {x y : State img} (h : Agrees L x) {id : SocketId} {event : Socket.NetworkEvent} {events : List Event}
    (hstep : step img K x (.network id event) = .next y events) : Agrees L y := by
  obtain ⟨-, hnext⟩ := step_next hstep
  obtain ⟨own, hown, hsettle⟩ := nextPositions_some hnext
  simp only [ownPositions, Option.some.injEq] at hown
  subst hown
  obtain ⟨m, positions⟩ := y
  exact Agrees.settle (fun t pos hpos => (h.tasks t pos hpos).resumeOk) hsettle

theorem Agrees.externalPipeEnd {x y : State img} (h : Agrees L x) {id : PipeId} {events : List Event}
    (hstep : step img K x (.externalPipeEnd id) = .next y events) : Agrees L y := by
  obtain ⟨-, hnext⟩ := step_next hstep
  obtain ⟨own, hown, hsettle⟩ := nextPositions_some hnext
  simp only [ownPositions, Option.some.injEq] at hown
  subst hown
  obtain ⟨m, positions⟩ := y
  exact Agrees.settle (fun t pos hpos => (h.tasks t pos hpos).resumeOk) hsettle

theorem externalPipeEnd_ne_next {x y : State img} {id : PipeId} {events : List Event}
    (hstep : step img K x (.externalPipeEnd id) = .next y events) : False :=
  engine_externalPipeEnd_ne_next (step_next hstep).1

theorem Agrees.of_step (hrun : RunRule L) {x y : State img} {d : Decision} {events : List Event}
    (h : Agrees L x) (hstep : step img K x d = .next y events) : Agrees L y := by
  cases d with
  | schedule t => exact h.schedule hstep
  | run inputs => exact h.run hrun hstep
  | reply answers => exact h.reply hstep
  | resume t answers => exact h.resume hstep
  | trigger file answers => exact h.trigger hstep
  | reapExternal pid => exact h.reapExternal hstep
  | network id event => exact h.network hstep
  | externalPipeEnd id => exact h.externalPipeEnd hstep

theorem Agrees.run_level (hrun : RunRule L) {x : State img} (h : Agrees L x)
    (decisions : List Decision) : Agrees L ((linuxUserVM img K).run x decisions).state := by
  induction decisions generalizing x with
  | nil => exact h
  | cons d rest ih =>
    cases hstep : VM.step img K x d with
    | next y events =>
      rw [DecisionSemantics.run_cons_next (L := linuxUserVM img K) hstep]
      exact ih (h.of_step hrun hstep)
    | reject =>
      rw [DecisionSemantics.run_cons_reject (L := linuxUserVM img K) hstep]
      exact h
    | stuck =>
      rw [DecisionSemantics.run_cons_stuck (L := linuxUserVM img K) hstep]
      exact h

theorem run_agrees (hrun : RunRule L) {x : State img} (h : Agrees L x) (decisions : List Decision)
    (hstuck : ((linuxUserVM img K).run x decisions).ending ≠ .stuck) :
    (machine.run x.machine decisions).ending = ((linuxUserVM img K).run x decisions).ending ∧
      (machine.run x.machine decisions).events = ((linuxUserVM img K).run x decisions).events ∧
      ((linuxUserVM img K).run x decisions).state.machine =
        (machine.run x.machine decisions).state ∧
      Agrees L ((linuxUserVM img K).run x decisions).state :=
  let ⟨hend, hevents, hstate⟩ := run_machine img K x decisions hstuck
  ⟨hend, hevents, hstate, h.run_level hrun decisions⟩

end LinuxUserProofs.VM
