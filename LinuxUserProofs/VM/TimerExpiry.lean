import LinuxUserProofs.VM.Engine
import LinuxUserProofs.VM.Timer
import X86Proofs.VM.Table
import LinuxUserProofs.Lift.Eval

namespace LinuxUserProofs.VM

section

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser

def ExpiryLocal (code : X86.UserProcess.CodeMap) : {n : Nat} →
    Block (OpOn KernelData) Target Target.sig Reg.count n → Prop
  | _, .terminate _ => True
  | _, .letOp op _ next =>
      (∀ args k file state deadline time,
        op.eval code args (expiredKernel k file state deadline time) =
          (op.eval code args k).map fun result =>
            (result.1, expiredKernel result.2 file state deadline time)) ∧
      (∀ args k value k', op.eval code args k = some (value, k') →
        k' = { k with backing := k'.backing }) ∧
      ExpiryLocal code next

theorem ExpiryLocal.advance {code : X86.UserProcess.CodeMap} {n : Nat}
    {body : Body KernelData n} (hlocal : ExpiryLocal code body)
    {count : Nat} {scope : Values Value n} {k : KernelData}
    {cursor : Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    (hadvance : body.advance (dialect code) count scope k = some cursor)
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    body.advance (dialect code) count scope (expiredKernel k file state deadline time) =
        some { cursor with store := expiredKernel cursor.store file state deadline time } ∧
      ExpiryLocal code cursor.body ∧
      cursor.store = { k with backing := cursor.store.backing } := by
  induction count generalizing n k with
  | zero =>
    simp only [Block.advance, Option.some.injEq] at hadvance
    subst cursor
    exact ⟨rfl, hlocal, rfl⟩
  | succ count ih =>
    cases body with
    | terminate terminator =>
      simp only [Block.advance, Option.some.injEq] at hadvance
      subst cursor
      exact ⟨rfl, trivial, rfl⟩
    | letOp op operands next =>
      rcases hlocal with ⟨hcommute, hkeep, htail⟩
      simp only [Block.advance, dialect] at hadvance ⊢
      cases heval : op.eval code (scope.select operands) k with
      | none => simp only [heval] at hadvance; cases hadvance
      | some result =>
        rcases result with ⟨value, k'⟩
        simp only [heval] at hadvance
        rw [hcommute, heval]
        simp only [Option.map_some]
        obtain ⟨hshift, hlocal', hkeep'⟩ := ih htail hadvance
        refine ⟨hshift, hlocal', ?_⟩
        calc
          cursor.store = { k' with backing := cursor.store.backing } := hkeep'
          _ = { k with backing := cursor.store.backing } := by rw [hkeep _ _ _ _ heval]

section

variable {img : Image KernelData}
    (himage : ∀ f F b body, img.func f = some F → F.blocks b = some body →
      ExpiryLocal img.code body)
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState)

include himage

theorem enter_expiredKernel {f : Sym} {b : Nat} {args : Values Value Reg.count}
    {k : KernelData} {stack : List (Frame KernelData)} {th : Thread KernelData}
    (henter : Thread.Outcome.ofOption (Thread.enter img f b args k stack) = .next th) :
    Thread.Outcome.ofOption
        (Thread.enter img f b args (expiredKernel k file state deadline time) stack) =
        .next (th.withStore (expiredKernel th.cursor.store file state deadline time)) ∧
      ExpiryLocal img.code th.cursor.body ∧ th.cursor.store = k := by
  have hsome := Thread.Outcome.ofOption_eq_next.mp henter
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enter_eq_some hsome
  exact ⟨by simp only [Thread.enter, hF, hb, Thread.Outcome.ofOption_some]; rfl,
    himage _ _ _ _ hF hb, rfl⟩

theorem enterFn_expiredKernel {f : Sym} {args : Values Value Reg.count}
    {k : KernelData} {stack : List (Frame KernelData)} {th : Thread KernelData}
    (henter : Thread.Outcome.ofOption (Thread.enterFn img f args k stack) = .next th) :
    Thread.Outcome.ofOption
        (Thread.enterFn img f args (expiredKernel k file state deadline time) stack) =
        .next (th.withStore (expiredKernel th.cursor.store file state deadline time)) ∧
      ExpiryLocal img.code th.cursor.body ∧ th.cursor.store = k := by
  unfold Thread.enterFn at henter ⊢
  split at henter
  · cases henter
  · rename_i F hF
    exact enter_expiredKernel himage file state deadline time henter

theorem enterAt_expiredKernel {a : BitVec 64} {args : Values Value Reg.count}
    {k : KernelData} {stack : List (Frame KernelData)} {th : Thread KernelData}
    (henter : Thread.Outcome.ofOption (Thread.enterAt img a args k stack) = .next th) :
    Thread.Outcome.ofOption
        (Thread.enterAt img a args (expiredKernel k file state deadline time) stack) =
        .next (th.withStore (expiredKernel th.cursor.store file state deadline time)) ∧
      ExpiryLocal img.code th.cursor.body ∧ th.cursor.store = k := by
  unfold Thread.enterAt at henter ⊢
  split at henter
  · cases henter
  · rename_i f hf
    exact enterFn_expiredKernel himage file state deadline time henter

theorem edge_transfer_expiredKernel {n : Nat}
    (edge : Edge Target Target.sig n) (scope : Values Value n)
    {k : KernelData} {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    {th : Thread KernelData}
    (hstep : Thread.transfer img f b stack (.jump (edge.eval scope k)) = .next th) :
    Thread.transfer img f b stack
        (.jump (edge.eval scope (expiredKernel k file state deadline time))) =
        .next (th.withStore (expiredKernel th.cursor.store file state deadline time)) ∧
      ExpiryLocal img.code th.cursor.body ∧ th.cursor.store = k := by
  rcases edge with ⟨target, arguments⟩
  cases target <;> simp only [Edge.eval, Thread.transfer] at hstep ⊢
  all_goals first
    | exact enter_expiredKernel himage file state deadline time hstep
    | exact enterFn_expiredKernel himage file state deadline time hstep
    | exact enterAt_expiredKernel himage file state deadline time hstep
    | cases hstep
    | (split at hstep <;> cases hstep)

theorem terminator_transfer_expiredKernel {n : Nat}
    (terminator : Terminator Target Target.sig Reg.count n) (scope : Values Value n)
    {k : KernelData} {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    {th : Thread KernelData}
    (hstep : Thread.transfer img f b stack (terminator.eval (dialect img.code) scope k) =
      .next th) :
    Thread.transfer img f b stack
        (terminator.eval (dialect img.code) scope (expiredKernel k file state deadline time)) =
        .next (th.withStore (expiredKernel th.cursor.store file state deadline time)) ∧
      ExpiryLocal img.code th.cursor.body ∧ th.cursor.store = k := by
  have callCase (callee : Edge Target Target.sig n) (cont : Cont Target Target.sig Reg.count n)
      (hstep : Thread.transfer img f b stack (.call (callee.eval scope k) (cont.eval scope)) = .next th) :
      Thread.transfer img f b stack
        (.call (callee.eval scope (expiredKernel k file state deadline time)) (cont.eval scope)) =
          .next (th.withStore (expiredKernel th.cursor.store file state deadline time)) ∧
        ExpiryLocal img.code th.cursor.body ∧ th.cursor.store = k := by
    rcases callee with ⟨target, arguments⟩
    rcases cont with ⟨contTarget, kept, arity, guard⟩
    cases target <;> cases contTarget <;>
      simp only [Edge.eval, Cont.eval, Thread.transfer] at hstep ⊢
    all_goals first
      | exact enter_expiredKernel himage file state deadline time hstep
      | exact enterFn_expiredKernel himage file state deadline time hstep
      | exact enterAt_expiredKernel himage file state deadline time hstep
      | cases hstep
  cases terminator with
  | br edge => exact edge_transfer_expiredKernel himage file state deadline time edge scope hstep
  | condBr condition onTrue onFalse =>
    simp only [Terminator.eval] at hstep ⊢
    split at hstep
    · rename_i hcondition
      simp only [hcondition, ↓reduceIte]
      exact edge_transfer_expiredKernel himage file state deadline time onTrue scope hstep
    · rename_i hcondition
      simp only [hcondition]
      exact edge_transfer_expiredKernel himage file state deadline time onFalse scope hstep
  | switchBr key cases =>
    simp only [Terminator.eval] at hstep ⊢
    split at hstep
    · rename_i edge _
      exact edge_transfer_expiredKernel himage file state deadline time edge scope hstep
    · cases hstep
  | switchCall key cases cont =>
    simp only [Terminator.eval] at hstep ⊢
    split at hstep
    · exact callCase _ cont hstep
    · cases hstep
  | call callee cont => exact callCase callee cont hstep
  | ret returned tag =>
    simp only [Terminator.eval, Thread.transfer] at hstep ⊢
    cases stack with
    | nil => cases hstep
    | cons frame rest =>
      cases frame with
      | call g cont guard =>
        simp only [Thread.ret] at hstep ⊢
        split at hstep
        · rename_i hguard
          simp only [hguard, ↓reduceIte]
          exact enter_expiredKernel himage file state deadline time hstep
        · cases hstep
      | restorer =>
        simp only [Thread.ret] at hstep ⊢
        split at hstep
        · exact enterAt_expiredKernel himage file state deadline time hstep
        · cases hstep
      | signal r => cases hstep

theorem ExpiryLocal.finish {n : Nat} {body : Body KernelData n}
    (hlocal : ExpiryLocal img.code body) {scope : Values Value n}
    {k : KernelData} {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    {th : Thread KernelData}
    (hstep : Thread.transfer img f b stack (body.eval (dialect img.code) scope k) = .next th) :
    Thread.transfer img f b stack
        (body.eval (dialect img.code) scope (expiredKernel k file state deadline time)) =
        .next (th.withStore (expiredKernel th.cursor.store file state deadline time)) ∧
      ExpiryLocal img.code th.cursor.body ∧
      th.cursor.store = { k with backing := th.cursor.store.backing } := by
  induction body generalizing k th with
  | letOp op operands next ih =>
    rcases hlocal with ⟨hcommute, hkeep, htail⟩
    simp only [Block.eval, dialect] at hstep ⊢
    cases heval : op.eval img.code (scope.select operands) k with
    | none => simp only [heval, Thread.transfer] at hstep; cases hstep
    | some result =>
      rcases result with ⟨value, k'⟩
      simp only [heval] at hstep
      rw [hcommute, heval]
      simp only [Option.map_some]
      obtain ⟨hshift, hlocal', hkeep'⟩ := ih htail hstep
      refine ⟨hshift, hlocal', ?_⟩
      calc
        th.cursor.store = { k' with backing := th.cursor.store.backing } := hkeep'
        _ = { k with backing := th.cursor.store.backing } := by rw [hkeep _ _ _ _ heval]
  | terminate terminator =>
    obtain ⟨hshift, hlocal', hstore⟩ :=
      terminator_transfer_expiredKernel himage file state deadline time terminator scope hstep
    exact ⟨hshift, hlocal', by rw [hstore]⟩

end

theorem thread_step_expiredKernel {img : Image KernelData}
    (himage : ∀ f F b body, img.func f = some F → F.blocks b = some body →
      ExpiryLocal img.code body)
    {th th' : Thread KernelData} (hlocal : ExpiryLocal img.code th.cursor.body)
    (hstep : th.step img = .next th')
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    (th.withStore (expiredKernel th.cursor.store file state deadline time)).step img =
        .next (th'.withStore (expiredKernel th'.cursor.store file state deadline time)) ∧
      ExpiryLocal img.code th'.cursor.body ∧
      th'.cursor.store = { th.cursor.store with backing := th'.cursor.store.backing } := by
  cases hF : img.func th.fn with
  | none => simp only [Thread.step, hF] at hstep; cases hstep
  | some F =>
    by_cases hinside : th.index + 1 < (F.counts th.label).length
    · rw [Thread.step_inside hF hinside] at hstep
      rw [Thread.step_inside (t := th.withStore
        (expiredKernel th.cursor.store file state deadline time)) hF hinside]
      cases hadvance : th.cursor.advance (dialect img.code) (F.counts th.label)[th.index] with
      | none => simp only [hadvance] at hstep; cases hstep
      | some cursor =>
        simp only [hadvance, Thread.Outcome.next.injEq] at hstep
        subst th'
        obtain ⟨hshift, hlocal', hkeep⟩ := hlocal.advance hadvance file state deadline time
        refine ⟨?_, hlocal', hkeep⟩
        simp only [Thread.withStore, Cursor.advance]
        rw [hshift]
    · rw [Thread.step_last hF hinside] at hstep
      rw [Thread.step_last (t := th.withStore
        (expiredKernel th.cursor.store file state deadline time)) hF hinside]
      exact hlocal.finish himage file state deadline time hstep

theorem stepsN_expiredKernel {img : Image KernelData}
    (himage : ∀ f F b body, img.func f = some F → F.blocks b = some body →
      ExpiryLocal img.code body)
    {n : Nat} {th th' : Thread KernelData} (hlocal : ExpiryLocal img.code th.cursor.body)
    (hsteps : StepsN img n th th')
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    StepsN img n
        (th.withStore (expiredKernel th.cursor.store file state deadline time))
        (th'.withStore (expiredKernel th'.cursor.store file state deadline time)) ∧
      ExpiryLocal img.code th'.cursor.body ∧
      th'.cursor.store = { th.cursor.store with backing := th'.cursor.store.backing } := by
  induction hsteps with
  | zero t => exact ⟨.zero _, hlocal, rfl⟩
  | @succ n a b c hstep rest ih =>
    obtain ⟨hshift, hlocal', hkeep⟩ :=
      thread_step_expiredKernel himage hlocal hstep file state deadline time
    obtain ⟨hsteps', hlast, hlastKeep⟩ := ih hlocal'
    refine ⟨.succ hshift hsteps', hlast, ?_⟩
    calc
      c.cursor.store = { b.cursor.store with backing := c.cursor.store.backing } := hlastKeep
      _ = { a.cursor.store with backing := c.cursor.store.backing } := by rw [hkeep]

end

section

open LinuxUser.Machine
open LinuxUserProofs.Platform
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs

theorem stateOf_replace_external (p : BitVec 64) (entries : List (Reg × Value))
    (k l : KernelData) : stateOf p entries l = { stateOf p entries k with external := l } := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [stateOf, List.foldr_cons] at ih ⊢
    rw [ih]
    rcases entry with ⟨reg, val⟩
    cases reg <;> rfl

theorem read_stateOf_replace (p : BitVec 64) (entries : List (Reg × Value))
    (k l : KernelData) (r : Reg) : r.read (stateOf p entries l) = r.read (stateOf p entries k) := by
  rw [stateOf_replace_external p entries k l]
  cases r <;> rfl

theorem readable_expired (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) (a : BitVec 64) (n : Nat) :
    Readable (expiredKernel k file state deadline time) a n = Readable k a n := rfl

theorem writable_expired (code : CodeMap) (k : KernelData) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) (a : BitVec 64) (n : Nat) :
    Writable code (expiredKernel k file state deadline time) a n = Writable code k a n := rfl

theorem applyWrites_backing (s : KernelState) (writes : List Write) :
    (applyWrites s writes).external = { s.external with backing := (applyWrites s writes).external.backing } := by
  induction writes generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih]
    suffices h : (w.apply s).external = { s.external with backing := (w.apply s).external.backing } by
      rw [h]
    rcases w with @⟨n, op, v⟩
    cases op <;> try rfl
    case mem addr =>
      obtain ⟨backing, hb⟩ := memStore_kernel_eq s.external addr v
      change memStore s.external addr v = { s.external with backing := (memStore s.external addr v).backing }
      rw [hb]

theorem op_eval_backing {n : Nat} (code : CodeMap) (op : OpOn KernelData n)
    (args : Values Value n) (k k' : KernelData) (value : Value)
    (h : op.eval code args k = some (value, k')) :
    k' = { k with backing := k'.backing } := by
  cases op with
  | const v => cases h; rfl
  | pure f => cases h; rfl
  | out p e reads o => cases h; rfl
  | expect v =>
    simp only [OpOn.eval] at h
    split at h <;> cases h
    rfl
  | cut p => cases h
  | exec p pre e reads =>
    simp only [OpOn.eval] at h
    split at h
    · cases h
      simpa only [Op.state, stateOf_external] using
        applyWrites_backing (Op.state p reads args k) (e (Op.state p reads args k)).writes
    · cases h

theorem out_eval_expired (code : CodeMap) (p : BitVec 64) (e : KernelState → Effect)
    (F : List StatusFlag) (locality : LocalWith F e) (reads : List Reg) (o : EffectPart)
    (args : Values Value reads.length) (k : KernelData) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    OpOn.eval code (.out p e reads o) args (expiredKernel k file state deadline time) =
      (OpOn.eval code (.out p e reads o) args k).map fun result =>
        (result.1, expiredKernel result.2 file state deadline time) := by
  have ho : Obs (Op.state p reads args (expiredKernel k file state deadline time))
      (Op.state p reads args k) := by
    unfold Op.state
    rw [stateOf_replace_external p _ k (expiredKernel k file state deadline time)]
    exact ⟨rfl, fun _ => by simp only [stateOf_external]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hf : (Op.state p reads args (expiredKernel k file state deadline time)).RFLAGS =
      (Op.state p reads args k).RFLAGS := by
    unfold Op.state
    rw [stateOf_replace_external p _ k (expiredKernel k file state deadline time)]
  have ha : FlagsAgree F (Op.state p reads args (expiredKernel k file state deadline time))
      (Op.state p reads args k) := by
    intro f _
    rw [hf]
  simp only [OpOn.eval, Option.map_some]
  cases o with
  | reg r => simp only [EffectPart.value, locality.writes _ _ ho ha]
  | flag f => simp only [EffectPart.value, locality.flag _ _ ho ha f (by rw [hf])]
  | target => simp only [EffectPart.value, locality.rip _ _ ho ha]

theorem read_opState_expired (p : BitVec 64) (reads : List Reg) (args : Values Value reads.length)
    (k : KernelData) (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline)
    (time : TimeState) (r : Reg) :
    r.read (Op.state p reads args (expiredKernel k file state deadline time)) =
      r.read (Op.state p reads args k) := read_stateOf_replace p _ k _ r

theorem expiryLocal_cons (code : CodeMap) {n arity : Nat} (op : OpOn KernelData arity)
    (args : Vector (Fin n) arity)
    (next : Block (OpOn KernelData) Target Target.sig Reg.count (n + 1))
    (h : ∀ args k file state deadline time,
      op.eval code args (expiredKernel k file state deadline time) =
        (op.eval code args k).map fun result =>
          (result.1, expiredKernel result.2 file state deadline time))
    (tail : ExpiryLocal code next) : ExpiryLocal code (.letOp op args next) :=
  ⟨h, fun args k value k' h => op_eval_backing code op args k k' value h, tail⟩

theorem expiryLocal_table_nil (code : CodeMap) :
    ∀ b body, (Table.nil : Table (Body KernelData)).get? b = some body → ExpiryLocal code body := by
  intro b body h
  cases h

theorem expiryLocal_table_node (code : CodeMap) (v : Body KernelData) (l r : Table (Body KernelData))
    (hv : ExpiryLocal code v)
    (hl : ∀ b body, l.get? b = some body → ExpiryLocal code body)
    (hr : ∀ b body, r.get? b = some body → ExpiryLocal code body) :
    ∀ b body, (Table.node v l r).get? b = some body → ExpiryLocal code body := by
  intro b body h
  cases b with
  | zero => cases h; exact hv
  | succ b =>
    simp only [Table.get?] at h
    split at h
    · exact hl _ _ h
    · exact hr _ _ h

end

end LinuxUserProofs.VM
