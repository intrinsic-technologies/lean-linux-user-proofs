import LinuxUserProofs.Musl.Exit
import LinuxUserProofs.Musl.WrapperCompose

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.Exit.Generated

namespace ExitProof

variable {img : Image KernelData}

theorem ret_ne_kernel {args : CFG.Values Value Reg.count} {m : KernelData} {r : Resume KernelData}
    (stack : List (Frame KernelData)) (o : CFG.Output Value KernelData Reg.count) :
    Thread.ret img stack o ≠ .kernel args m r := by
  intro h
  match stack, h with
  | [], h => cases h
  | .call g k guard :: rest, h =>
    simp only [Thread.ret] at h
    split at h
    · exact Thread.Outcome.ofOption_ne_kernel h
    · cases h
  | .restorer :: rest, h =>
    simp only [Thread.ret] at h
    split at h
    · exact Thread.Outcome.ofOption_ne_kernel h
    · cases h
  | .signal _ :: _, h => cases h

theorem edge_kernel {n : Nat} {edge : Edge Target Target.sig n} {scope : Values Value n}
    {k : KernelData} {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    {args : CFG.Values Value Reg.count} {m : KernelData} {r : Resume KernelData}
    {file : OpenFileId} {state : Timerfd.State} {deadline : Deadline} {time : TimeState}
    (h : Thread.transfer img f b stack (.jump (edge.eval scope k)) = .kernel args m r) :
    Thread.transfer img f b stack (.jump (edge.eval scope (expiredKernel k file state deadline time))) =
      .kernel args (expiredKernel m file state deadline time) r := by
  rcases edge with ⟨target, arguments⟩
  cases target <;> simp only [Edge.eval, Thread.transfer] at h ⊢
  all_goals first
    | exact absurd h Thread.Outcome.ofOption_ne_kernel
    | (cases h <;> rfl)
    | (split at h <;> cases h <;> rfl)

private theorem call_kernel {n : Nat} {edge : Edge Target Target.sig n} {cont : Cont Target Target.sig Reg.count n} {scope : Values Value n}
    {k : KernelData} {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    {args : CFG.Values Value Reg.count} {m : KernelData} {r : Resume KernelData}
    {file : OpenFileId} {state : Timerfd.State} {deadline : Deadline} {time : TimeState}
    (h : Thread.transfer img f b stack (.call (edge.eval scope k) (cont.eval scope)) = .kernel args m r) :
    Thread.transfer img f b stack (.call (edge.eval scope (expiredKernel k file state deadline time)) (cont.eval scope)) =
      .kernel args (expiredKernel m file state deadline time) r := by
  rcases edge with ⟨target, arguments⟩
  rcases cont with ⟨contTarget, kept, arity, guard⟩
  cases target <;> cases contTarget <;>
    simp only [Edge.eval, Cont.eval, Thread.transfer] at h ⊢
  all_goals first
    | exact absurd h Thread.Outcome.ofOption_ne_kernel
    | (cases h <;> rfl)

theorem transfer_kernel_expiredKernel {n : Nat} {body : Body KernelData n}
    (hl : ExpiryLocal img.code body) {scope : Values Value n} {k : KernelData} {f : Sym} {b : Nat}
    {stack : List (Frame KernelData)} {args : CFG.Values Value Reg.count} {m : KernelData}
    {r : Resume KernelData} (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline)
    (time : TimeState)
    (h : Thread.transfer img f b stack (body.eval (dialect img.code) scope k) = .kernel args m r) :
    Thread.transfer img f b stack
        (body.eval (dialect img.code) scope (expiredKernel k file state deadline time)) =
      .kernel args (expiredKernel m file state deadline time) r := by
  induction body generalizing k with
  | letOp op operands next ih =>
    rcases hl with ⟨hcommute, -, htail⟩
    simp only [Block.eval, dialect] at h ⊢
    cases heval : op.eval img.code (scope.select operands) k with
    | none => simp only [heval, Thread.transfer] at h; cases h
    | some result =>
      rcases result with ⟨value, k'⟩
      simp only [heval] at h
      rw [hcommute, heval]
      simp only [Option.map_some]
      exact ih htail h
  | terminate terminator =>
    cases terminator with
    | br edge =>
      exact edge_kernel h
    | condBr condition onTrue onFalse =>
      simp only [Block.eval, Terminator.eval] at h ⊢
      split at h
      · rename_i hc
        simp only [hc, ↓reduceIte]
        exact edge_kernel h
      · rename_i hc
        simp only [hc]
        exact edge_kernel h
    | switchBr key cases =>
      simp only [Block.eval, Terminator.eval] at h ⊢
      split at h
      · rename_i edge _
        exact edge_kernel h
      · simp only [Thread.transfer] at h
        cases h
    | switchCall key cases cont =>
      simp only [Block.eval, Terminator.eval] at h ⊢
      split at h
      · exact call_kernel h
      · cases h
    | call callee cont => exact call_kernel h
    | ret returned tag =>
      simp only [Block.eval, Terminator.eval, Thread.transfer] at h
      exact absurd h (ret_ne_kernel _ _)

theorem step_kernel_expiredKernel {th : Thread KernelData} (hl : ExpiryLocal img.code th.cursor.body)
    {args : CFG.Values Value Reg.count} {m : KernelData} {r : Resume KernelData}
    (h : th.step img = .kernel args m r) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    (th.withStore (expiredKernel th.cursor.store file state deadline time)).step img =
      .kernel args (expiredKernel m file state deadline time) r := by
  obtain ⟨F, hF⟩ := Thread.step_func h (by simp)
  by_cases hin : th.index + 1 < (F.counts th.label).length
  · rw [Thread.step_inside hF hin] at h
    split at h <;> exact nomatch h
  · rw [Thread.step_last hF hin] at h
    rw [Thread.step_last (t := th.withStore _) hF hin]
    exact transfer_kernel_expiredKernel hl file state deadline time h

theorem step_kernel_timers {th : Thread KernelData} (hl : ExpiryLocal img.code th.cursor.body)
    {args : CFG.Values Value Reg.count} {m k : KernelData} {r : Resume KernelData}
    (h : th.step img = .kernel args m r) (ht : TimersExpired th.cursor.store k) :
    ∃ m', (th.withStore k).step img = .kernel args m' r := by
  refine ExpiryKeeps.along (P := fun k => ∃ m', (th.withStore k).step img = .kernel args m' r)
    ?_ ht ⟨m, h⟩
  rintro k file opened state deadline time - - - ⟨m', hs⟩
  exact ⟨_, step_kernel_expiredKernel (th := th.withStore k) hl hs file state deadline time⟩

theorem exitThread_timers {tid : Tid} {Fin : KernelData → Nat → Prop} {th : Thread KernelData}
    {k : KernelData} (h : ExitThread img tid Fin th) (hl : ExpiryLocal img.code th.cursor.body)
    (keep : ∀ st, ExpiryKeeps fun k => Fin k st) (ht : TimersExpired th.cursor.store k) :
    ExitThread img tid Fin (th.withStore k) := by
  obtain ⟨args, m, f, F, site, cont, s, hs, hsite, hlive, hnum, hready, hfin⟩ := h
  obtain ⟨m', hs'⟩ := step_kernel_timers hl hs ht
  refine ⟨args, m', f, F, site, cont, s, hs', hsite, hlive, hnum, ?_, ExpiryKeeps.along (keep _) ht hfin⟩
  exact ExpiryKeeps.along (P := fun k => ExitReady k tid)
    (fun _ _ _ _ _ _ _ _ _ r => r.expired) ht hready

theorem keptApart_store32 (m : KernelData) (b : BitVec 64) (v : BitVec 32) :
    KeptApart m (memStore m b v) [(b, 4)] :=
  ⟨memStore_kernel_eq m b v, fun _ ha hap =>
    memLoad_memStore_apart_kernel m v ha (hap (b, 4) (List.mem_singleton_self _))⟩

theorem keptApart_mono_empty {m₀ m : KernelData} {W W' : List Range} (h : KeptApart m₀ m W)
    (hsub : ∀ w ∈ W, w ∈ W' ∨ w.2 = 0) : KeptApart m₀ m W' :=
  ⟨h.1, fun a ha hap => h.2 a ha fun w hw => (hsub w hw).elim (hap w) fun h0 i _ j hj => by omega⟩

theorem callsKeptApart_mono {a b : KernelData} {t : Tid} {u : Task → Task} {W W' : List Range}
    (h : CallsKeptApart a b t u W) (hsub : ∀ w ∈ W, w ∈ W') : CallsKeptApart a b t u W' :=
  ⟨h.1, fun x low ap => h.2 x low fun w hw => ap w (hsub w hw)⟩

theorem callsKeptApart_after_kept {a b c : KernelData} {t u w w'} (bytes : KeptApart a b w)
    (h : CallsKeptApart b c t u w') : CallsKeptApart a c t u (w ++ w') := by
  obtain ⟨bk,rfl⟩ := bytes.1
  obtain ⟨⟨task,p,k,found,times,back⟩,kept⟩ := h
  refine ⟨⟨task,p,{k with backing := a.backing},found,
    times.mapKernel (fun z => {z with backing := a.backing}) (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm,rfl⟩),?_⟩,
    fun x low apart => ?_⟩
  · obtain ⟨cb,rfl⟩ : ∃ y, c = {k with backing := y} := ⟨_,back⟩
    rfl
  · exact (kept x low fun r hr => Apart.of_space bytes.space (apart r (List.mem_append_right _ hr))).trans
      (bytes.2 x low fun r hr => apart r (List.mem_append_left _ hr))

theorem callsKeptApart_refl {a : KernelData} {t : Tid} {task : Task} (found : a.task? t = some task)
    (w : List Range) : CallsKeptApart a a t id w := by
  refine ⟨⟨task,task.phase,a,found,?_,rfl⟩,fun _ _ _ => rfl⟩
  change TimersExpired (a.setTask t task) a
  rw [setTask_of_found found]
  exact .refl _

theorem apart_shrink {m : KernelData} {a b : BitVec 64} {n n' k : Nat} (h : Apart m a n b k)
    (hn : n' ≤ n) : Apart m a n' b k :=
  fun i hi j hj => h i (by omega) j hj

abbrev exitAt (b : Nat) (body : Body KernelData) (v : CFG.Values Value Reg.count) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"exit", b, 0, ⟨v, body, m⟩, s⟩

variable {π : Placement}

theorem lock_addr (hplaced : Fn.exit.code.Placed π img.code) :
    π.pc Fn.exit.code 5 + 8 + BitVec.signExtend 64 (π.rel32 Fn.exit.code 0) = π.sym "exit_lock.0" :=
  hplaced.pcrel_eq_sym (r := 0) (rl := ⟨0x15, .pc32, "exit_lock.0", -4⟩) rfl (.inl rfl) (by decide)

def locked (c : ExitCall) (s : ExitSyms) : KernelData :=
  memStore (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) s.lock c.tid

theorem locked_kept (c : ExitCall) (s : ExitSyms) :
    KeptApart c.mem (locked c s) [(c.rsp - 8, 8), (s.lock, 4)] :=
  (KeptApart.store _ _ _).trans (keptApart_store32 _ _ _)

theorem exit_entry (hF : img.func "exit" = some (Fn.exit.ir π))
    (hplaced : Fn.exit.code.Placed π img.code) {c : ExitCall}
    (h : ExitOk img img.code (ExitSyms.of π) c) (stack : List (Frame KernelData)) :
    ∃ w, (exitAt 0 (Fn.exit.b0 π) c.args c.mem stack).blockStep img =
        .next (exitAt 1 (Fn.exit.b1 π) w (locked c (ExitSyms.of π)) stack) ∧
      w[0] = ⟨64, 0⟩ ∧ w[3] = ⟨64, c.code.setWidth 64⟩ ∧ w[4] = ⟨64, c.rsp - 8⟩ ∧
      VM.RegistersKeptBut [0, 2, 3, 4, 19] c.args w := by
  have hpush := (h.push (c.rsp - 8, 8) (by simp)).2
  have k1 := KeptApart.store c.mem (c.rsp - 8) (c.args[3].get 64)
  have fsAp := h.readsApart c.fs (by simp) _ (List.mem_singleton_self _)
  have tidAp := h.readsApart (c.self + 0x30) (by simp) _ (List.mem_singleton_self _)
  have lockAp := h.readsApart (π.sym "exit_lock.0") (by simp [ExitSyms.of]) _ (List.mem_singleton_self _)
  have fsRd : Readable (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (c.args[53].get 64) 8 :=
    k1.readable h.self.1
  have fsLd : memLoad (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (c.args[53].get 64) 64 = c.self := by
    rw [memLoad_memStore_apart_kernel _ _ h.self.1.1 fsAp]; exact h.self.2
  have tidRd : Readable (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (c.self + 48) 4 :=
    k1.readable h.tid.1
  have tidLd : memLoad (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (c.self + 48) 32 = c.tid :=
    memLoad_memStore_apart_kernel _ _ h.tid.1.1 (apart_shrink tidAp (by decide))
  have lockWr : Writable img.code (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (π.sym "exit_lock.0") 4 :=
    k1.writable h.unlocked.2.1
  have lockLd : memLoad (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (π.sym "exit_lock.0") 32 = 0 := by
    rw [memLoad_memStore_apart_kernel _ _ h.unlocked.1.1 (apart_shrink lockAp (by decide))]
    exact h.unlocked.2.2
  have zf : (cmpSpec ((0 : BitVec 64).setWidth 32) c.tid).ZF = false := by
    have ne := h.tid.2
    simp only [cmpSpec, subSpec, beq_eq_false_iff_ne, ne_eq]
    intro e
    exact ne (by bv_omega)
  refine ⟨?w, ?step, ?r0, ?r3, ?r4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.exit.b0_eval]
    dsimp only
    rw [lock_addr hplaced]
    have inl : InLine (π.sym "exit_lock.0") 4 := h.lockInLine
    simp only [hpush, fsRd, fsLd, tidRd, tidLd, lockWr, lockLd, inl, true_and, beq_self_eq_true,
      ↓reduceIte, zf, Bool.false_eq_true, Thread.transfer_jump_local, Thread.enter_of_func hF,
      Fn.exit.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case r0 => rfl
  case r3 =>
    have low : (c.args[7].get 64).setWidth 32 = c.args[7].get 32 :=
      BitVec.setWidth_setWidth_of_le c.args[7].bits (by decide)
    show (⟨64, ((c.args[7].get 64).setWidth 32).setWidth 64⟩ : Value) = _
    rw [low]
  case r4 => rfl
  case keep => program_kept_but


section Blocks

variable (hF : img.func "exit" = some (Fn.exit.ir π))
include hF

theorem exit_test {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (h0 : w[0] = ⟨64, 0⟩) :
    ∃ w', (exitAt 1 (Fn.exit.b1 π) w m stack).blockStep img =
      .next (exitAt 7 (Fn.exit.b7 π) w' m stack) ∧ VM.RegistersKeptBut [19] w w' := by
  have z : (BitVec.setWidth 32 (w[0].get 64) == 0) = true := by rw [h0]; decide
  refine ⟨?w, ?step, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.exit.b1_eval]
    simp only [BitVec.and_self, testFlags, Option.getD_some, z, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func hF, Fn.exit.ir, Table.reduceGet?,
      Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case keep => program_kept_but

theorem exit_call7 {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (hw : Writable img.code m (w[4].get 64 - 8) 8) :
    ∃ args, (exitAt 7 (Fn.exit.b7 π) w m stack).blockStep img =
        .ofOption (Thread.enterFn img "__funcs_on_exit" args
          (memStore m (w[4].get 64 - 8) (π.pc Fn.exit.code 16))
          (.call "exit" 8 (some ⟨64, π.pc Fn.exit.code 16⟩) :: stack)) ∧
      args[4] = ⟨64, w[4].get 64 - 8⟩ ∧ VM.RegistersKeptBut [4] w args := by
  refine ⟨?args, ?step, ?r4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.exit.b7_eval]
    simp only [hw, ↓reduceIte]
    rfl
  case r4 => rfl
  case keep => program_kept_but

theorem exit_call8 {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (hw : Writable img.code m (w[4].get 64 - 8) 8) :
    ∃ args, (exitAt 8 (Fn.exit.b8 π) w m stack).blockStep img =
        .ofOption (Thread.enterFn img "__libc_exit_fini" args
          (memStore m (w[4].get 64 - 8) (π.pc Fn.exit.code 17))
          (.call "exit" 9 (some ⟨64, π.pc Fn.exit.code 17⟩) :: stack)) ∧
      args[4] = ⟨64, w[4].get 64 - 8⟩ ∧ VM.RegistersKeptBut [4] w args := by
  refine ⟨?args, ?step, ?r4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.exit.b8_eval]
    simp only [hw, ↓reduceIte]
    rfl
  case r4 => rfl
  case keep => program_kept_but

theorem exit_call9 {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (hw : Writable img.code m (w[4].get 64 - 8) 8) :
    ∃ args, (exitAt 9 (Fn.exit.b9 π) w m stack).blockStep img =
        .ofOption (Thread.enterFn img "__funcs_on_exit" args
          (memStore m (w[4].get 64 - 8) (π.pc Fn.exit.code 19))
          (.call "exit" 10 (some ⟨64, π.pc Fn.exit.code 19⟩) :: stack)) ∧
      args[4] = ⟨64, w[4].get 64 - 8⟩ ∧ VM.RegistersKeptBut [0, 4] w args := by
  refine ⟨?args, ?step, ?r4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.exit.b9_eval]
    simp only [hw, ↓reduceIte]
    rfl
  case r4 => rfl
  case keep => program_kept_but

theorem exit_call10 {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (hw : Writable img.code m (w[4].get 64 - 8) 8) :
    ∃ args, (exitAt 10 (Fn.exit.b10 π) w m stack).blockStep img =
        .ofOption (Thread.enterFn img "_Exit" args
          (memStore m (w[4].get 64 - 8) (π.pc Fn.exit.code 21))
          (.call "exit" 11 (some ⟨64, π.pc Fn.exit.code 21⟩) :: stack)) ∧
      args[4] = ⟨64, w[4].get 64 - 8⟩ ∧
      args[7] = ⟨64, ((w[3].get 64).setWidth 32).setWidth 64⟩ ∧ VM.RegistersKeptBut [4, 7] w args := by
  refine ⟨?args, ?step, ?r4, ?r7, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.exit.b10_eval]
    simp only [hw, ↓reduceIte]
    rfl
  case r4 => rfl
  case r7 => rfl
  case keep => program_kept_but

end Blocks

section Stop

variable {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α}

theorem stop_segment {Q : List α → Thread KernelData → Prop} {Fin : KernelData → Nat → Prop}
    {v : Thread KernelData} {a : List α} (hexit : ExitThread img tid Fin v)
    (hloc : ExpiryLocal img.code v.cursor.body) (keep : ∀ st, ExpiryKeeps fun k => Fin k st)
    (done : ∀ k, TimersExpired v.cursor.store k → ExitThread img tid Fin (v.withStore k) →
      Q a (v.withStore k)) :
    CallsSegment L tid obs Q 0 a v := by
  let I := fun (_ : Nat) (a' : List α) (u : Thread KernelData) =>
    a' = a ∧ ∃ k, TimersExpired v.cursor.store k ∧ u = v.withStore k
  refine ⟨I, ?_, ?_, rfl, v.cursor.store, .refl _, by cases v; rfl⟩
  · rintro _ _ _ ⟨rfl, k, ht, rfl⟩
    exact .inl (done k ht (exitThread_timers hexit hloc keep ht))
  · rintro - _ _ _ file opened state dl tm ⟨rfl, k, ht, rfl⟩ hf hta har
    exact ⟨rfl, _, ht.appendExpiry tm hf hta har, rfl⟩

end Stop

def allWrites (c : ExitCall) (s : ExitSyms) : List Range :=
  c.writes s ++ exitFiniWrites (c.rsp - 16) c.hook

structure BlockAt (c : ExitCall) (W : List Range) (R : Nat) (w : CFG.Values Value Reg.count)
    (m : KernelData) : Prop where
  rsp : w[4] = ⟨64, c.rsp - 8⟩
  rbx : w[3] = ⟨64, c.code.setWidth 64⟩
  saved : VM.RegistersPreserved exitPassed c.args w
  mem : KeptApart c.mem m W
  obs : c.effects.observe m = R

theorem slot_eq (c : ExitCall) : c.rsp - 8 - 8 = c.rsp - 16 := by bv_omega

section Ok

variable {c : ExitCall} (h : ExitOk img img.code (ExitSyms.of π) c)
include h

theorem ExitOk.slot : Readable c.mem (c.rsp - 16) 8 ∧ Writable img.code c.mem (c.rsp - 16) 8 :=
  h.push (c.rsp - 16, 8) (by simp)

omit h in
theorem slot_mem : (c.rsp - 16, 8) ∈ c.writes (ExitSyms.of π) := by simp [ExitCall.writes]

theorem calls_of_kept {a b : KernelData} {W₀ W : List Range} (ha : KeptApart c.mem a W₀)
    (hab : KeptApart a b W) : ∃ t, CallsKeptApart a b t id W := by
  obtain ⟨t, -, ready⟩ := h.ready
  obtain ⟨task, proc, alone, fresh⟩ := ready.alone
  have found : b.task? t = some task := by
    obtain ⟨_, rfl⟩ := ha.1
    obtain ⟨_, rfl⟩ := hab.1
    exact alone.found
  refine ⟨t, ?_⟩
  simpa only [List.append_nil] using callsKeptApart_after_kept hab (callsKeptApart_refl found [])

theorem observe_kept {a b : KernelData} {W₀ W : List Range} (ha : KeptApart c.mem a W₀)
    (hab : KeptApart a b W) (hW : ∀ w ∈ W, w ∈ c.writes (ExitSyms.of π) ∨ w.2 = 0) :
    c.effects.observe b = c.effects.observe a := by
  obtain ⟨t, k⟩ := calls_of_kept h ha (keptApart_mono_empty hab hW)
  exact h.frame t a b ha.space k

end Ok

section Calls

variable {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α} {acc : List α} {stack : List (Frame KernelData)}
  {c : ExitCall}

abbrev finiResult (π : Placement) (c : ExitCall) : Nat :=
  c.effects.result c.entries (π.sym "_fini") (c.effects.observe c.mem)

theorem status_eq {args w : CFG.Values Value Reg.count}
    (h7 : args[7] = ⟨64, ((w[3].get 64).setWidth 32).setWidth 64⟩)
    (h3 : w[3] = ⟨64, c.code.setWidth 64⟩) : underscoreExitStatus args = c.status := by
  simp only [underscoreExitStatus, ExitCall.status, h7, h3, Value.get_mk64]
  show (BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.setWidth 64 c.code))))).toNat = _
  congr 1
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  have : i < 32 := by omega
  have : i < 64 := by omega
  simp [*]

theorem tail10 (hF : img.func "exit" = some (Fn.exit.ir π))
    (h : ExitOk img img.code (ExitSyms.of π) c)
    (ex : SatisfiesCalls img "_Exit" (underscoreExitSpec img)) (cur : c.mem.current = some tid)
    (alone : TaskAlone c.mem tid) {w : CFG.Values Value Reg.count} {m : KernelData}
    (hb : BlockAt c (allWrites c (ExitSyms.of π)) (finiResult π c) w m) :
    CallsSegment L tid obs (CallsEnd img (exitSpec img (ExitSyms.of π)) c stack tid obs acc)
      (2 + (1 + callsBudget img "_Exit" (underscoreExitSpec img) 0 + 1 + 0)) acc
      (exitAt 10 (Fn.exit.b10 π) w m stack) := by
  have r4 : w[4].get 64 - 8 = c.rsp - 16 := by rw [hb.rsp, Value.get_mk64, slot_eq]
  have wr : Writable img.code m (w[4].get 64 - 8) 8 := r4 ▸ hb.mem.writable (ExitOk.slot h).2
  obtain ⟨args, step, a4, a7, keep⟩ := exit_call10 hF (stack := stack) wr
  let mE := memStore m (w[4].get 64 - 8) (π.pc Fn.exit.code 21)
  have kE : KeptApart m mE [(c.rsp - 16, 8)] := r4 ▸ KeptApart.store m _ _
  have kAll : KeptApart c.mem mE (allWrites c (ExitSyms.of π) ++ [(c.rsp - 16, 8)]) := hb.mem.trans kE
  obtain ⟨t₀, cur₀, ready₀⟩ := h.ready
  obtain rfl : t₀ = tid := Option.some.inj (cur₀.symm.trans cur)
  have readyE : ExitReady mE t₀ := by
    obtain ⟨_, e⟩ := kAll.1
    rw [e]
    obtain ⟨task, proc, al, fresh⟩ := ready₀.alone
    refine ⟨ready₀.quiet, ready₀.positive, task, proc, ⟨al.found, al.group, al.alone, al.robust,
      al.namespaceReady, al.children, al.modeled, al.notifying, ?_⟩, fresh⟩
    exact al.zombies
  have curE : mE.current = some t₀ := by
    obtain ⟨_, e⟩ := kAll.1
    rw [e]
    exact cur
  have aloneE : TaskAlone mE t₀ := by
    obtain ⟨_, e⟩ := kAll.1
    rw [e]
    exact alone
  obtain ⟨j, u, bound, path, name, stk, transfer⟩ := before_transfer (exitAt 10 (Fn.exit.b10 π) w m stack) hF
  have loc (hi : ExpiryLocalImage img) : ExpiryLocal img.code (exitAt 10 (Fn.exit.b10 π) w m stack).cursor.body :=
    hi "exit" _ 10 _ hF rfl
  change j ≤ 2 at bound
  apply (CallsSegment.mono · (Nat.add_le_add_right bound _))
  apply CallsInvariant.steps loc path
  apply SatisfiesCalls.call_cont ex (c := (args, mE)) (limit := 0) (Nat.le_refl 0)
    ⟨rfl, rfl, t₀, curE, readyE⟩ curE aloneE
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (transfer.trans (by simpa only [name, stk] using step))
  · intro o rs post
    exact False.elim post
  · rintro v rs - ⟨rfl, hloc, hexit⟩
    refine stop_segment hexit hloc ?keep ?done
    case keep =>
      rintro st k file opened state dl tm hf ht hs ⟨hst, hk⟩
      exact ⟨hst, CallsKeptApart.expiredKernel hk file opened state dl tm hf ht hs⟩
    case done =>
      intro k _ hk
      have fin : ∀ k' st, (st = underscoreExitStatus args ∧ CallsKeptApart mE k' t₀ id []) →
          st = c.status ∧ c.effects.observe k' = finiResult π c ∧
            CallsKeptApart c.mem k' t₀ id (c.writes (ExitSyms.of π) ++ exitFiniWrites (c.rsp - 16) c.hook) := by
        rintro k' st ⟨rfl, hk'⟩
        refine ⟨status_eq a7 hb.rbx, ?_, ?_⟩
        · have mk : CallsKeptApart m k' t₀ id (c.writes (ExitSyms.of π)) :=
            callsKeptApart_mono (callsKeptApart_after_kept kE hk') (by
              intro x hx
              simp only [List.append_nil, List.mem_singleton] at hx
              subst hx
              exact slot_mem)
          rw [h.frame t₀ m k' hb.mem.space mk, hb.obs]
        · refine callsKeptApart_mono (callsKeptApart_after_kept kAll hk') ?_
          intro x hx
          simp only [List.append_nil, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hx
          · exact List.mem_append_left _ slot_mem
      exact .inr ⟨.inl (hk.imp fun _ _ _ => trivial), [], ⟨rfl, hloc, hk.imp fin⟩, rfl⟩

theorem slot_aligned (h : ExitOk img img.code (ExitSyms.of π) c) :
    (c.rsp - 16 + 8).toNat % 16 = 0 := by
  have a := h.aligned
  have low := (ExitOk.slot h).1.1
  unfold Memory.userLimit at low
  bv_omega

theorem hook_pre (h : ExitOk img img.code (ExitSyms.of π) c) {args : CFG.Values Value Reg.count}
    {m : KernelData} {W : List Range} {ret : BitVec 64} (a4 : args[4] = ⟨64, c.rsp - 16⟩)
    (df : args[22].get 1 = 0) (hm : KeptApart c.mem m W) (low : ret.toNat < Memory.userLimit)
    (wide : RegsWide Activation.calleeSavedNumbers args) :
    (arrayFnSpec img.code emptyFootprint).pre (args, memStore m (c.rsp - 16) ret) args
      (memStore m (c.rsp - 16) ret) := by
  have k := hm.trans (KeptApart.store m (c.rsp - 16) ret)
  have rd := k.readable (ExitOk.slot h).1
  have wr := k.writable (ExitOk.slot h).2
  have g4 : args[4].get 64 = c.rsp - 16 := by rw [a4]; rfl
  refine ⟨rfl, rfl, df, g4 ▸ slot_aligned h, g4 ▸ rd, ?_, ?_, fun r hr => by simp [emptyFootprint] at hr,
    wide, fun w hw => by simp [emptyFootprint] at hw, fun r hr => by simp [emptyFootprint] at hr⟩
  · rw [g4, memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ (hm.writable (ExitOk.slot h).2)]
    exact low
  · intro x hx
    rw [g4] at hx
    simp only [emptyFootprint, HookFootprint.writesAt, BitVec.sub_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨rd.sub (b := c.rsp - 16) (k := 0) (Nat.le_refl _) (by omega),
      wr.sub (b := c.rsp - 16) (k := 0) (Nat.le_refl _) (by omega)⟩

theorem hookCall (hF : img.func "exit" = some (Fn.exit.ir π))
    (h : ExitOk img img.code (ExitSyms.of π) c)
    (hook : Satisfies img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint)) {n : Nat}
    (bounded : PureCallBound img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint) (fun _ => n))
    {Q : List α → Thread KernelData → Prop} {T : Nat} {W : List Range} {R : Nat}
    (hW : (c.rsp - 16, 8) ∈ W) {w : CFG.Values Value Reg.count} {m : KernelData}
    (hb : BlockAt c W R w m) {b cont : Nat} {body body' : Body KernelData}
    {args : CFG.Values Value Reg.count} {ret : BitVec 64}
    (step : (exitAt b body w m stack).blockStep img =
      .ofOption (Thread.enterFn img "__funcs_on_exit" args (memStore m (c.rsp - 16) ret)
        (.call "exit" cont (some ⟨64, ret⟩) :: stack)))
    (hb' : (Fn.exit.ir π).blocks b = some body) (hc : (Fn.exit.ir π).blocks cont = some body')
    (a4 : args[4] = ⟨64, c.rsp - 16⟩) (keep : VM.RegistersKeptBut [0, 4] w args)
    (low : ret.toNat < Memory.userLimit)
    (tail : ∀ w' m', BlockAt c W R w' m' → CallsSegment L tid obs Q T acc (exitAt cont body' w' m' stack)) :
    CallsSegment L tid obs Q (max 1 ((Fn.exit.counts b).length - 0) + (n + 1 + T)) acc
      (exitAt b body w m stack) := by
  have df : args[22].get 1 = 0 := by
    rw [keep.get 22 (by decide) (by decide), hb.saved.get 22 (by decide) (by decide)]
    exact h.df
  have wide : RegsWide Activation.calleeSavedNumbers args := by
    apply RegsWide.calleeSavedNumbers_of_get
    · rw [keep.get 3 (by decide) (by decide), hb.rbx, Value.get_mk64]
    · rw [keep.get 5 (by decide) (by decide), hb.saved.get 5 (by decide) (by decide)]
      exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [keep.get 12 (by decide) (by decide), hb.saved.get 12 (by decide) (by decide)]
      exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [keep.get 13 (by decide) (by decide), hb.saved.get 13 (by decide) (by decide)]
      exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [keep.get 14 (by decide) (by decide), hb.saved.get 14 (by decide) (by decide)]
      exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [keep.get 15 (by decide) (by decide), hb.saved.get 15 (by decide) (by decide)]
      exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
  have pre := hook_pre h a4 df hb.mem low wide
  obtain ⟨e, _, he, _⟩ := hook _ _ _ pre
  let frames := Frame.call "exit" cont (some ⟨64, ret⟩) :: stack
  have he' : Thread.enterFn img "__funcs_on_exit" args (memStore m (c.rsp - 16) ret) frames =
      some (e.withStack frames) := by
    rw [Thread.enterFn_stack (stack := []) frames, he]; rfl
  have step' : (exitAt b body w m stack).blockStep img = .next (e.withStack frames) := by
    rw [step, he']; rfl
  have path := StepsN.of_blockStep hF step'
  apply CallsInvariant.steps (fun hi => hi "exit" _ b _ hF hb') path
  apply CallsInvariant.of_satisfies hook bounded pre he'
  rintro o ⟨r4, saved, tag, kept⟩
  have slotLoad : memLoad (memStore m (c.rsp - 16) ret) (c.rsp - 16) 64 = ret :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ (hb.mem.writable (ExitOk.slot h).2)
  have g4 : args[4].get 64 = c.rsp - 16 := by rw [a4]; rfl
  have accepted : Frame.accepts (some ⟨64, ret⟩) o.tag = true := by
    change o.tag = some ⟨64, memLoad (memStore m (c.rsp - 16) ret) (args[4].get 64) 64⟩ at tag
    rw [tag, g4, slotLoad]
    simp [Frame.accepts]
  refine ⟨_, ret_call_next img "exit" cont _ stack o _ body' accepted hF hc, tail _ _ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · change o.values[4] = ⟨64, args[4].get 64 + 8⟩ at r4
    rw [r4, g4]
    congr 1
    bv_omega
  · rw [saved.get 3 (by decide) (by decide), keep.get 3 (by decide) (by decide), hb.rbx]
  · intro i hi
    have hs : i ∈ calleeSaved := by revert i; decide
    have hk : i.val ∉ [0, 4] := by revert i hi; decide
    rw [saved i hs, keep i hk, hb.saved i hi]
  · have k := (hb.mem.trans (KeptApart.store m (c.rsp - 16) ret)).trans kept
    refine keptApart_mono_empty k ?_
    intro x hx
    change x ∈ (W ++ [(c.rsp - 16, 8)]) ++ emptyFootprint.writesAt (args[4].get 64) at hx
    simp only [emptyFootprint, HookFootprint.writesAt, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl) | rfl
    · exact .inl hx
    · exact .inl hW
    · exact .inr rfl
  · rw [← hb.obs]
    refine observe_kept h hb.mem ((KeptApart.store m (c.rsp - 16) ret).trans kept) ?_
    intro x hx
    change x ∈ [(c.rsp - 16, 8)] ++ emptyFootprint.writesAt (args[4].get 64) at hx
    simp only [emptyFootprint, HookFootprint.writesAt, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl slot_mem
    · exact .inr rfl

theorem pc_low (hplaced : Fn.exit.code.Placed π img.code)
    (hlow : ∀ x ∈ img.code, x.1.toNat < Memory.userLimit) :
    (π.pc Fn.exit.code 16).toNat < Memory.userLimit ∧ (π.pc Fn.exit.code 17).toNat < Memory.userLimit ∧
      (π.pc Fn.exit.code 19).toNat < Memory.userLimit := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hlow _ (hplaced.instr_bytes (j := 16) (bytes := [0xE8]) rfl _
      (mem_codeRange _ [0xE8] 0 (by simp)))
  · simpa using hlow _ (hplaced.instr_bytes (j := 17) (bytes := [0x31]) rfl _
      (mem_codeRange _ [0x31] 0 (by simp)))
  · simpa using hlow _ (hplaced.instr_bytes (j := 19) (bytes := [0x89]) (by kernel_rfl) _
      (mem_codeRange _ [0x89] 0 (by simp)))

theorem finiCall (hF : img.func "exit" = some (Fn.exit.ir π))
    (hplaced : Fn.exit.code.Placed π img.code) (h : ExitOk img img.code (ExitSyms.of π) c)
    (fini : Satisfies img "__libc_exit_fini" (libcExitFiniSpec img (ExitFiniSyms.of π)))
    {B : Nat → Nat}
    (bounded : PureCallBound img "__libc_exit_fini" (libcExitFiniSpec img (ExitFiniSyms.of π))
      (fun c => B c.entries.length))
    {Q : List α → Thread KernelData → Prop} {T : Nat} {w : CFG.Values Value Reg.count}
    {m : KernelData} (hb : BlockAt c (c.writes (ExitSyms.of π)) (c.effects.observe c.mem) w m)
    (tail : ∀ w' m', BlockAt c (allWrites c (ExitSyms.of π)) (finiResult π c) w' m' →
      CallsSegment L tid obs Q T acc (exitAt 9 (Fn.exit.b9 π) w' m' stack)) :
    CallsSegment L tid obs Q (max 1 ((Fn.exit.counts 8).length - 0) + (B c.entries.length + 1 + T))
      acc (exitAt 8 (Fn.exit.b8 π) w m stack) := by
  have r4 : w[4].get 64 - 8 = c.rsp - 16 := by rw [hb.rsp, Value.get_mk64, slot_eq]
  have wr : Writable img.code m (w[4].get 64 - 8) 8 := r4 ▸ hb.mem.writable (ExitOk.slot h).2
  obtain ⟨args, step, a4, keep⟩ := exit_call8 hF (stack := stack) wr
  rw [r4] at step a4
  let m8 := memStore m (c.rsp - 16) (π.pc Fn.exit.code 17)
  have k8 : KeptApart c.mem m8 (c.writes (ExitSyms.of π)) :=
    keptApart_mono_empty (hb.mem.trans (KeptApart.store m (c.rsp - 16) _)) (by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact .inl hx
      · exact .inl slot_mem)
  have slotLoad : memLoad m8 (c.rsp - 16) 64 = π.pc Fn.exit.code 17 :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ (hb.mem.writable (ExitOk.slot h).2)
  have low := (pc_low hplaced h.codeLow).2.1
  have atFini : c.AtFini (ExitSyms.of π) args m8 := {
    rsp := a4
    df := by
      rw [keep.get 22 (by decide) (by decide), hb.saved.get 22 (by decide) (by decide)]
      exact h.df
    rbx := by rw [keep.get 3 (by decide) (by decide), hb.rbx]
    saved := fun i hi => by
      have hk : i.val ∉ [4] := by revert i hi; decide
      rw [keep i hk, hb.saved i hi]
    ret := k8.readable (ExitOk.slot h).1
    retLow := by rw [slotLoad]; exact low
    space := k8.space
    kept := calls_of_kept h (KeptApart.refl c.mem []) k8 }
  have pre : (libcExitFiniSpec img (ExitFiniSyms.of π)).pre ⟨args, m8, c.entries, c.hook, c.effects⟩
      args m8 := ⟨rfl, rfl, h.fini args m8 atFini⟩
  obtain ⟨e, _, he, _⟩ := fini _ _ _ pre
  let frames := Frame.call "exit" 9 (some ⟨64, π.pc Fn.exit.code 17⟩) :: stack
  have he' : Thread.enterFn img "__libc_exit_fini" args m8 frames = some (e.withStack frames) := by
    rw [Thread.enterFn_stack (stack := []) frames, he]; rfl
  have step' : (exitAt 8 (Fn.exit.b8 π) w m stack).blockStep img = .next (e.withStack frames) := by
    rw [step, he']; rfl
  have path := StepsN.of_blockStep hF step'
  apply CallsInvariant.steps (fun hi => hi "exit" _ 8 _ hF rfl) path
  apply CallsInvariant.of_satisfies fini bounded pre he'
  rintro o ⟨r4', saved, tag, kept, obsE⟩
  have g4 : args[4].get 64 = c.rsp - 16 := by rw [a4]; rfl
  have accepted : Frame.accepts (some ⟨64, π.pc Fn.exit.code 17⟩) o.tag = true := by
    change o.tag = some ⟨64, memLoad m8 (args[4].get 64) 64⟩ at tag
    rw [tag, g4, slotLoad]
    simp [Frame.accepts]
  refine ⟨_, ret_call_next img "exit" 9 _ stack o _ (Fn.exit.b9 π) accepted hF rfl, tail _ _ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · change o.values[4] = ⟨64, args[4].get 64 + 8⟩ at r4'
    rw [r4', g4]
    congr 1
    bv_omega
  · rw [saved.get 3 (by decide) (by decide), keep.get 3 (by decide) (by decide), hb.rbx]
  · intro i hi
    have hs : i ∈ calleeSaved := by revert i; decide
    have hk : i.val ∉ [4] := by revert i hi; decide
    rw [saved i hs, keep i hk, hb.saved i hi]
  · change KeptApart m8 o.store (exitFiniWrites (args[4].get 64) c.hook) at kept
    rw [g4] at kept
    refine KeptApart.mono (k8.trans kept) ?_
    intro x hx
    exact hx
  · change c.effects.observe o.store = c.effects.result c.entries (π.sym "_fini") (c.effects.observe m8) at obsE
    rw [obsE, observe_kept h (KeptApart.refl c.mem []) k8 (fun x hx => .inl hx)]

theorem hook7 (hF : img.func "exit" = some (Fn.exit.ir π))
    (hplaced : Fn.exit.code.Placed π img.code) (h : ExitOk img img.code (ExitSyms.of π) c)
    (hook : Satisfies img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint)) {n : Nat}
    (bounded : PureCallBound img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint) (fun _ => n))
    {Q : List α → Thread KernelData → Prop} {T : Nat} {w : CFG.Values Value Reg.count}
    {m : KernelData} (hb : BlockAt c (c.writes (ExitSyms.of π)) (c.effects.observe c.mem) w m)
    (tail : ∀ w' m', BlockAt c (c.writes (ExitSyms.of π)) (c.effects.observe c.mem) w' m' →
      CallsSegment L tid obs Q T acc (exitAt 8 (Fn.exit.b8 π) w' m' stack)) :
    CallsSegment L tid obs Q (max 1 ((Fn.exit.counts 7).length - 0) + (n + 1 + T)) acc
      (exitAt 7 (Fn.exit.b7 π) w m stack) := by
  have r4 : w[4].get 64 - 8 = c.rsp - 16 := by rw [hb.rsp, Value.get_mk64, slot_eq]
  have wr : Writable img.code m (w[4].get 64 - 8) 8 := r4 ▸ hb.mem.writable (ExitOk.slot h).2
  obtain ⟨args, step, a4, keep⟩ := exit_call7 hF (stack := stack) wr
  rw [r4] at step a4
  exact hookCall hF h hook bounded slot_mem hb step rfl rfl a4
    (fun i hi => keep i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega))
    (pc_low hplaced h.codeLow).1 tail

theorem hook9 (hF : img.func "exit" = some (Fn.exit.ir π))
    (hplaced : Fn.exit.code.Placed π img.code) (h : ExitOk img img.code (ExitSyms.of π) c)
    (hook : Satisfies img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint)) {n : Nat}
    (bounded : PureCallBound img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint) (fun _ => n))
    {Q : List α → Thread KernelData → Prop} {T : Nat} {w : CFG.Values Value Reg.count}
    {m : KernelData} (hb : BlockAt c (allWrites c (ExitSyms.of π)) (finiResult π c) w m)
    (tail : ∀ w' m', BlockAt c (allWrites c (ExitSyms.of π)) (finiResult π c) w' m' →
      CallsSegment L tid obs Q T acc (exitAt 10 (Fn.exit.b10 π) w' m' stack)) :
    CallsSegment L tid obs Q (max 1 ((Fn.exit.counts 9).length - 0) + (n + 1 + T)) acc
      (exitAt 9 (Fn.exit.b9 π) w m stack) := by
  have r4 : w[4].get 64 - 8 = c.rsp - 16 := by rw [hb.rsp, Value.get_mk64, slot_eq]
  have wr : Writable img.code m (w[4].get 64 - 8) 8 := r4 ▸ hb.mem.writable (ExitOk.slot h).2
  obtain ⟨args, step, a4, keep⟩ := exit_call9 hF (stack := stack) wr
  rw [r4] at step a4
  exact hookCall hF h hook bounded (List.mem_append_left _ slot_mem) hb step rfl rfl a4 keep
    (pc_low hplaced h.codeLow).2.2 tail

theorem toBlock7 (hF : img.func "exit" = some (Fn.exit.ir π))
    (hplaced : Fn.exit.code.Placed π img.code) (h : ExitOk img img.code (ExitSyms.of π) c)
    {Q : List α → Thread KernelData → Prop} {T : Nat}
    (tail : ∀ w m, BlockAt c (c.writes (ExitSyms.of π)) (c.effects.observe c.mem) w m →
      CallsSegment L tid obs Q T acc (exitAt 7 (Fn.exit.b7 π) w m stack)) :
    CallsSegment L tid obs Q (8 + (2 + T)) acc (exitAt 0 (Fn.exit.b0 π) c.args c.mem stack) := by
  obtain ⟨w, s0, r0, r3, r4, k0⟩ := exit_entry hF hplaced h stack
  obtain ⟨w', s1, k1⟩ := exit_test hF (m := locked c (ExitSyms.of π)) (stack := stack) r0
  have p0 := StepsN.of_blockStep hF s0
  change StepsN img 8 _ _ at p0
  have p1 := StepsN.of_blockStep hF s1
  change StepsN img 2 _ _ at p1
  apply CallsInvariant.steps (fun hi => hi "exit" _ 0 _ hF rfl) p0
  apply CallsInvariant.steps (fun hi => hi "exit" _ 1 _ hF rfl) p1
  have kl : KeptApart c.mem (locked c (ExitSyms.of π)) (c.writes (ExitSyms.of π)) :=
    (locked_kept c _).mono (by intro x hx; simp only [ExitCall.writes, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)
  refine tail w' _ ⟨?_, ?_, ?_, kl, ?_⟩
  · rw [k1.get 4 (by decide) (by decide), r4]
  · rw [k1.get 3 (by decide) (by decide), r3]
  · intro i hi
    have h1 : i.val ∉ [19] := by revert i hi; decide
    have h0 : i.val ∉ [0, 2, 3, 4, 19] := by revert i hi; decide
    rw [k1 i h1, k0 i h0]
  · exact observe_kept h (KeptApart.refl c.mem []) kl (fun x hx => .inl hx)

end Calls

def capB (B : Nat → Nat) : Nat → Nat
  | 0 => B 0
  | l + 1 => max (capB B l) (B (l + 1))

theorem le_capB (B : Nat → Nat) : ∀ {i l : Nat}, i ≤ l → B i ≤ capB B l
  | i, 0, hi => by obtain rfl : i = 0 := by omega
                   exact Nat.le_refl _
  | i, l + 1, hi => by
    by_cases e : i = l + 1
    · subst e; exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_capB B (by omega)) (Nat.le_max_left _ _)

end ExitProof

open ExitProof in
@[vm_spec "exit"]
theorem exit_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "exit" = some ⟨Fn.exit.fn, π⟩) (placed : Fn.exit.code.Placed π img.code)
    (_linked : exitEnv.Linked π img.code) (holds : exitEnv.HoldsCalls img π) :
    SatisfiesCalls img "exit" (exitSpec img (ExitSyms.of π)) := by
  have hF : img.func "exit" = some (Fn.exit.ir π) := Image.func_of_entry entry
  obtain ⟨⟨hook, fini, ex, -⟩, ⟨n, hookBound⟩, B, finiBound⟩ := holds
  intro limit
  refine ⟨8 + (2 + (max 1 ((Fn.exit.counts 7).length - 0) + (n + 1 +
    (max 1 ((Fn.exit.counts 8).length - 0) + (capB B limit + 1 +
    (max 1 ((Fn.exit.counts 9).length - 0) + (n + 1 +
    (2 + (1 + callsBudget img "_Exit" (underscoreExitSpec img) 0 + 1 + 0))))))))), ?_⟩
  rintro c args m size ⟨rfl, rfl, h⟩ stack
  have entered : Thread.enterFn img "exit" c.args c.mem stack =
      some (exitAt 0 (Fn.exit.b0 π) c.args c.mem stack) := by
    rw [Thread.enterFn_of_func hF]; exact Thread.enter_of_blocks hF rfl ..
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  have seg := toBlock7 (L := L) (obs := obs) (acc := acc) (stack := stack) hF placed h fun w m hb =>
    hook7 hF placed h hook hookBound hb fun w m hb =>
      finiCall hF placed h fini finiBound hb fun w m hb =>
        hook9 hF placed h hook hookBound hb fun w m hb =>
          tail10 hF h ex taskEntry.current taskEntry.alone hb
  have cap : B c.entries.length ≤ capB B limit := le_capB B size
  exact seg.mono (by omega)

example : ExitContract := exit_satisfies

end LinuxUserProofs.Musl
