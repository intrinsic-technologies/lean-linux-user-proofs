import LinuxUserProofs.Musl.LibcStartMain.Stage2Spec
import LinuxUserProofs.Musl.WrapperCompose
import LinuxUserProofs.VM.AllocationCursor

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated
open LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.libc_start_main_stage2

namespace Stage2Proof

variable {img : Image KernelData} {π : Placement}

section CallStop

variable {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α}
  {Q R : List α → Thread KernelData → Prop} {n b : Nat} {acc : List α} {t : Thread KernelData}

private theorem stepMap {I J : Nat → List α → Thread KernelData → Prop}
    (h : CallsStep L tid obs Q I n acc t) (d : Nat)
    (done : Q acc t → CallsStep L tid obs R J (n + d) acc t)
    (more : ∀ k a v, I k a v → J (k + d) a v) :
    CallsStep L tid obs R J (n + d) acc t := by
  rcases h with hq | ⟨k, v, rfl, hs, hi⟩ |
    ⟨k, args, m, f, F, site, cont, s, P, rfl, hkeep, hs, hsite, hp, every, tail⟩
  · exact done hq
  · exact .inr (.inl ⟨k + d, v, by omega, hs, more _ _ _ hi⟩)
  · exact .inr (.inr ⟨k + d, args, m, f, F, site, cont, s, P, by omega, hkeep, hs, hsite, hp,
      every, fun y regs k₀ answers z v hc hz hv => more _ _ _ (tail y regs k₀ answers z v hc hz hv)⟩)

private theorem segNext (h : CallsSegment L tid obs Q n acc t) :
    CallsStep L tid obs Q (CallsSegment L tid obs Q) n acc t := by
  obtain ⟨I, progress, stable, hi⟩ := h
  have hnext : CallsStep L tid obs Q I n acc t := progress n acc t hi
  exact stepMap hnext 0 (fun hq => .inl hq) fun _ _ _ hk => ⟨I, progress, stable, hk⟩

private theorem segExpired (loc : ExpiryLocalImage img) :
    CallsExpiryKept (CallsSegment L tid obs Q) := by
  rintro n a v file opened state deadline time ⟨I, progress, stable, hi⟩ hf ht hs
  exact ⟨I, progress, stable, stable loc n a v file opened state deadline time hi hf ht hs⟩

private theorem segExtend (I : Nat → List α → Thread KernelData → Prop)
    (start : I n acc t) (stable : ExpiryLocalImage img → CallsExpiryKept I)
    (progress : ∀ k a v, I k a v → CallsStep L tid obs Q
      (fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u) k a v) :
    CallsSegment L tid obs Q n acc t := by
  refine ⟨fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u, ?_, ?_, .inl start⟩
  · rintro k a v (hi | h)
    · exact progress k a v hi
    · exact stepMap (J := fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u) (segNext h) 0
        (fun hq => .inl hq) fun _ _ _ hk => .inr hk
  · rintro loc k a v file opened state deadline time (hi | h) hf ht hs
    · exact .inl (stable loc k a v file opened state deadline time hi hf ht hs)
    · exact .inr (segExpired loc k a v file opened state deadline time h hf ht hs)

private theorem segThen (h : CallsSegment L tid obs Q n acc t)
    (tail : ∀ a v, Q a v → CallsStep L tid obs R (CallsSegment L tid obs R) b a v) :
    CallsSegment L tid obs R (n + b) acc t := by
  obtain ⟨I, progress, stable, hi⟩ := h
  let First := fun k a v => ∃ r, k = r + b ∧ I r a v
  apply segExtend First ⟨n, rfl, hi⟩
  · rintro loc _ a v file opened state deadline time ⟨r, rfl, hr⟩ hf ht hs
    exact ⟨r, rfl, stable loc r a v file opened state deadline time hr hf ht hs⟩
  · rintro _ a v ⟨r, rfl, hr⟩
    have first : CallsStep L tid obs Q I r a v := progress r a v hr
    apply stepMap first b _ (fun k _ _ hk => .inl ⟨k, rfl, hk⟩)
    intro hq
    rw [Nat.add_comm r b]
    exact stepMap (tail a v hq) r (fun hR => .inl hR) fun _ _ _ hseg =>
      .inr (hseg.mono (Nat.le_add_right _ _))

theorem callStop {g : Sym} {S : CallsSpec} {limit N : Nat} (hg : CallsBudgetAt img g S limit N)
    {c args m cont guard} (hc : S.size c ≤ limit) (hp : S.pre c args m)
    (current : m.current = some tid) (alone : TaskAlone m tid)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (call : t.step img = .ofOption
      (Thread.enterFn img g args m (.call t.fn cont guard :: t.stack)))
    (ret : ∀ o rs, S.post c o rs → ∃ v, Thread.ret img (.call t.fn cont guard :: t.stack) o = .next v ∧
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) v)
    (stop : ∀ v rs, (ExitThread img tid (fun _ _ => True) v ∨ HltThread img tid (fun _ => True) v) →
      S.exit c tid v rs → Q (acc ++ callsObserved obs rs) v) :
    CallsSegment L tid obs Q (1 + N + 1 + b) acc t := by
  obtain ⟨u, entry, runs⟩ := hg c args m hc hp (.call t.fn cont guard :: t.stack)
  rw [entry] at call
  obtain ⟨Inv, progress, stable, start⟩ := runs K L tid current alone α obs acc
  have callee : CallsSegment L tid obs (CallsEnd img S c (.call t.fn cont guard :: t.stack)
      tid obs acc) N acc u := ⟨Inv, progress, stable, start⟩
  have handoff : ∀ a v, CallsEnd img S c (.call t.fn cont guard :: t.stack) tid obs acc a v →
      CallsStep L tid obs Q (CallsSegment L tid obs Q) (b + 1) a v := by
    intro a v hend
    rcases hend.returnOrStop with ⟨o, rs, returns, post, rfl⟩ | ⟨endpoint, rs, he, rfl⟩
    · obtain ⟨w, hret, next⟩ := ret o rs post
      exact .step (returns.step.trans hret) next
    · exact .stop (stop v rs endpoint he)
  have called := segThen callee handoff
  have path : StepsN img 1 t u := .succ call (.zero u)
  simpa only [Nat.add_assoc, Nat.add_comm b 1] using CallsInvariant.steps locality path called

end CallStop

theorem current_memStore (mem : KernelData) (a : BitVec 64) {n : Nat} (v : BitVec n) :
    (memStore mem a v).current = mem.current := by
  obtain ⟨backing, h⟩ := memStore_kernel_eq mem a v
  rw [h]

private theorem writes_current (s : KernelState) (writes : List Write) :
    (applyWrites s writes).external.current = s.external.current := by
  induction writes generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih]
    rcases w with @⟨n, op, v⟩
    cases op <;> first | rfl | exact current_memStore ..

theorem opsKeep_current (x : Option Tid) (code : CodeMap) :
    OpsKeep (fun k : KernelData => k.current = x) code := by
  intro n op args k k' v h hk
  cases op with
  | const | pure | out => cases h; exact hk
  | cut => cases h
  | expect =>
    simp only [OpOn.eval] at h
    split at h <;> cases h
    exact hk
  | exec p pre e reads =>
    simp only [OpOn.eval] at h
    split at h <;> cases h
    exact (writes_current ..).trans (by simpa only [Op.state, stateOf_external] using hk)

theorem reply_current {K : Knows} {L : Lifting img K} {tid : Tid} {args : CFG.Values Value Reg.count}
    {F : Func KernelData} {f : Sym} {site cont : Nat} {s : List (Frame KernelData)}
    {P : KernelData → Prop} {y z : VM.State img} {regs : CFG.Values Value Reg.count} {k : KernelData}
    {answers : List Syscalls.Answer} {u : Thread KernelData}
    (hc : CallAt L tid args F f site cont s P y regs k)
    (hz : (linuxUserVM img K).step y (.reply answers) = .next z []) (hr : Running z tid u) :
    u.cursor.store.current = k.current := by
  obtain ⟨rt, lookup, user⟩ := hr.user
  have store := ((hc.agrees.reply hz).tasks _ _ hr.position).user lookup user
  rw [store.2.2.2.2.2, hr.current]
  obtain ⟨task, phase, _, _, _, eq⟩ := hc.phase
  have cur := hc.pending.current
  rw [eq] at cur
  exact cur.symm

theorem budget_current {f : Sym} {S : CallsSpec} {limit N : Nat}
    (contract : CallsBudgetAt img f S limit N) (C : S.Ctx → Option Tid)
    (entry : ∀ c args k, S.pre c args k → k.current = C c) :
    CallsBudgetAt img f (S.withReturnStore fun c k => k.current = C c) limit N := by
  intro c args k size pre stack
  obtain ⟨t, ht, play⟩ := contract c args k size pre stack
  refine ⟨t, ht, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨I, advance, expired, start⟩ := play K L tid taskEntry.current taskEntry.alone α obs acc
  let J := fun n a (u : Thread KernelData) => I n a u ∧ u.cursor.store.current = C c
  refine ⟨J, ?_, ?_, start, ?_⟩
  · rintro n a u ⟨hi, kept⟩
    rcases advance n a u hi with stop | ⟨n', v, rfl, step, hv⟩ |
      ⟨n', raw, m, sym, F, site, cont, stk, P, rfl, stable, step, sc, hp, every, tail⟩
    · left
      rcases stop with ⟨F, o, logs, hf, last, hs, hout, post, eq⟩ | ⟨exit, logs, post, eq⟩
      · have finish := Block.eval_store (opsKeep_current (C c) img.code) u.cursor.body
          u.cursor.scope _ kept
        change TransferStore _ (u.cursor.finish _) at finish
        rw [hout] at finish
        exact .inl ⟨F, o, logs, hf, last, hs, hout, ⟨post, finish⟩, eq⟩
      · exact .inr ⟨exit, logs, post, eq⟩
    · exact .inr (.inl ⟨n', v, rfl, step, hv, step_store (opsKeep_current (C c) img.code) step kept⟩)
    · let P' := fun k => P k ∧ k.current = C c
      have forget {y regs k} (atCall : CallAt L tid raw F sym site cont stk P' y regs k) :
          CallAt L tid raw F sym site cont stk P y regs k := {atCall with ready := atCall.ready.1}
      refine .inr (.inr ⟨n', raw, m, sym, F, site, cont, stk, P', rfl, ?_, step, sc,
        ⟨hp, kept⟩, fun _ _ _ hc => every _ _ _ (forget hc), ?_⟩)
      · intro k file opened state deadline time hf ht hs h
        exact ⟨stable _ _ _ _ _ _ hf ht hs h.1, by rw [expiredKernel_current]; exact h.2⟩
      · intro y regs k ans z v hc hz hr
        exact ⟨tail _ _ _ _ _ _ (forget hc) hz hr, (reply_current hc hz hr).trans hc.ready.2⟩
  · rintro localImg n a u file opened state deadline time ⟨hi, kept⟩ hf ht hs
    exact ⟨expired localImg _ _ _ _ _ _ _ _ hi hf ht hs, (expiredKernel_current _ _ _ _ _).trans kept⟩
  · rw [Thread.enterFn_store ht]
    exact entry c args k pre

theorem callsKeptApart_after_kept {a b c : KernelData} {t u w w'} (bytes : KeptApart a b w)
    (h : CallsKeptApart b c t u w') : CallsKeptApart a c t u (w ++ w') := by
  obtain ⟨bk, rfl⟩ := bytes.1
  obtain ⟨⟨task, p, k, found, times, back⟩, kept⟩ := h
  refine ⟨⟨task, p, {k with backing := a.backing}, found,
    times.mapKernel (fun z => {z with backing := a.backing}) (fun _ => rfl)
      (fun _ _ _ _ tm => ⟨tm, rfl⟩), ?_⟩, fun x low apart => ?_⟩
  · obtain ⟨cb, rfl⟩ : ∃ y, c = {k with backing := y} := ⟨_, back⟩
    rfl
  · exact (kept x low fun r hr => Apart.of_space bytes.space (apart r (List.mem_append_right _ hr))).trans
      (bytes.2 x low fun r hr => apart r (List.mem_append_left _ hr))

theorem callsKeptApart_refl {a : KernelData} {t : Tid} {task : Task} (found : a.task? t = some task)
    (w : List Range) : CallsKeptApart a a t id w := by
  refine ⟨⟨task, task.phase, a, found, ?_, rfl⟩, fun _ _ _ => rfl⟩
  change TimersExpired (a.setTask t task) a
  rw [setTask_of_found found]
  exact .refl _

theorem callsKeptApart_of_kept {a b : KernelData} {t : Tid} {task : Task} {w : List Range}
    (h : KeptApart a b w) (found : a.task? t = some task) : CallsKeptApart a b t id w := by
  have found' : b.task? t = some task := by
    obtain ⟨_, rfl⟩ := h.1
    exact found
  simpa only [List.append_nil] using callsKeptApart_after_kept h (callsKeptApart_refl found' [])

theorem task_of_readable {m : KernelData} {p : BitVec 64} {n : Nat} (h : Readable m p (n + 1))
    {t : Tid} (cur : m.current = some t) : ∃ task, m.task? t = some task := by
  obtain ⟨mapping, hm, _⟩ := h.2 0 (by omega)
  have present := Memory.space_present m _ mapping hm
  cases ht : m.task? t with
  | some task => exact ⟨task, rfl⟩
  | none =>
    simp [KernelData.currentSpace?, KernelData.currentTask?, cur, ht] at present

def bmax (B : Nat → Nat) : Nat → Nat
  | 0 => B 0
  | n + 1 => max (B (n + 1)) (bmax B n)

theorem le_bmax (B : Nat → Nat) {i : Nat} : ∀ {n}, i ≤ n → B i ≤ bmax B n
  | 0, h => by rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with lt | ge
    · exact Nat.le_trans (le_bmax B (Nat.le_of_lt_succ lt)) (Nat.le_max_right _ _)
    · rw [Nat.le_antisymm h ge]; exact Nat.le_max_left _ _

theorem startInit_nextPage {s : StartInitSyms}
    (contract : Satisfies img "__libc_start_init" (libcStartInitSpec img s)) :
    Satisfies img "__libc_start_init" { libcStartInitSpec img s with
      post := fun c o => (libcStartInitSpec img s).post c o ∧
        o.store.backing.nextPage = c.mem.backing.nextPage } := by
  intro c args m pre
  obtain ⟨t, o, enter, run, post⟩ := contract c args m pre
  refine ⟨t, o, enter, run, post, ?_⟩
  rw [exec_nextPage run, Thread.enterFn_store enter, pre.2.1]

theorem rets_low (hplaced : code.Placed π img.code)
    (hlow : ∀ x ∈ img.code, x.1.toNat < Memory.userLimit) :
    (π.pc code 11).toNat < Memory.userLimit ∧ (π.pc code 15).toNat < Memory.userLimit ∧
      (π.pc code 17).toNat ≤ Memory.userLimit := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hlow _ (hplaced.instr_bytes (j := 11) (bytes := [0x89]) rfl _
      (mem_codeRange _ [0x89] 0 (by simp)))
  · simpa using hlow _ (hplaced.instr_bytes (j := 15) (bytes := [0x89]) rfl _
      (mem_codeRange _ [0x89] 0 (by simp)))
  · have lastByte := hlow _ (hplaced.1 _ (mem_codeRange π.base (code.fill π) 49 (by change 49 < 50; decide)))
    change (π.base + 49).toNat < Memory.userLimit at lastByte
    change (π.base + 50).toNat ≤ Memory.userLimit
    rw [show π.base + 50 = (π.base + 49) + 1 from (BitVec.add_assoc π.base 49 1).symm]
    rw [BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.succ_le_of_lt lastByte)

abbrev s2At (b : Nat) (body : Body KernelData) (v : CFG.Values Value Reg.count) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"libc_start_main_stage2", b, 0, ⟨v, body, m⟩, s⟩

noncomputable def pushed (c : Stage2Call) (π : Placement) : KernelData :=
  memStore (memStore (memStore (memStore (memStore c.mem (c.rsp - 8) (c.args[13].get 64))
    (c.rsp - 16) (c.args[12].get 64)) (c.rsp - 24) (c.args[5].get 64)) (c.rsp - 32)
    (c.args[3].get 64)) (c.rsp - 48) (π.pc code 11)

theorem argc_low (c : Stage2Call) : (c.args[6].get 64).setWidth 32 = c.argc :=
  BitVec.setWidth_setWidth_of_le c.args[6].bits (by decide)

theorem shl3 (x : BitVec 64) : x <<< 3 = 8 * x := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  rfl

section Blocks

variable (hF : img.func "libc_start_main_stage2" = some (ir π))
include hF

theorem entry_step {c : Stage2Call} (w8 : Writable img.code c.mem (c.rsp - 8) 8)
    (w16 : Writable img.code c.mem (c.rsp - 16) 8) (w24 : Writable img.code c.mem (c.rsp - 24) 8)
    (w32 : Writable img.code c.mem (c.rsp - 32) 8) (w48 : Writable img.code c.mem (c.rsp - 48) 8)
    (stack : List (Frame KernelData)) :
    ∃ a, (s2At 0 (b0 π) c.args c.mem stack).blockStep img =
        .ofOption (Thread.enterFn img "__libc_start_init" a (pushed c π)
          (.call "libc_start_main_stage2" 1 (some ⟨64, π.pc code 11⟩) :: stack)) ∧
      a[4] = ⟨64, c.rsp - 48⟩ ∧ a[3] = ⟨64, c.argc.signExtend 64⟩ ∧ a[5] = ⟨64, c.argv⟩ ∧
      a[12] = ⟨64, c.mainAddr⟩ ∧ a[13] = ⟨64, c.envp⟩ ∧
      RegistersKeptBut [0, 3, 4, 5, 12, 13] c.args a := by
  refine ⟨?a, ?step, ?r4, ?r3, ?r5, ?r12, ?r13, ?keep⟩
  case step =>
    have x16 := w16.memStore (c.rsp - 8) (c.args[13].get 64)
    have x24 := (w24.memStore (c.rsp - 8) (c.args[13].get 64)).memStore (c.rsp - 16) (c.args[12].get 64)
    have x32 := ((w32.memStore (c.rsp - 8) (c.args[13].get 64)).memStore (c.rsp - 16)
      (c.args[12].get 64)).memStore (c.rsp - 24) (c.args[5].get 64)
    have x48 := (((w48.memStore (c.rsp - 8) (c.args[13].get 64)).memStore (c.rsp - 16)
      (c.args[12].get 64)).memStore (c.rsp - 24) (c.args[5].get 64)).memStore (c.rsp - 32)
      (c.args[3].get 64)
    rw [Thread.blockStep_enter hF, b0_eval]
    simp only [w8, x16, x24, x32, x48, ↓reduceIte]
    rw [Thread.transfer_call_fn_of _ _ _ _ _ _ _ rfl]
    rfl
  case r4 => rfl
  case r3 =>
    show (⟨64, BitVec.signExtend 64 (BitVec.setWidth 32 (c.args[6].get 64))⟩ : Value) = _
    rw [argc_low]
  case r5 => rfl
  case r12 => rfl
  case r13 =>
    show (⟨64, c.args[2].get 64 + BitVec.signExtend 64 (BitVec.setWidth 32 (c.args[6].get 64)) <<< 3 + 8⟩ : Value) = ⟨64, c.argv + 8 * c.argc.signExtend 64 + 8⟩
    rw [argc_low, shl3]
  case keep => program_kept_but

theorem main_step {v : CFG.Values Value Reg.count} {m : KernelData} {g : Sym}
    (hw : Writable img.code m (v[4].get 64 - 8) 8) (low : (v[12].get 64).toNat < Memory.userLimit)
    (found : img.fnAt (v[12].get 64) = some g) (stack : List (Frame KernelData)) :
    ∃ a, (s2At 1 (b1 π) v m stack).blockStep img =
        .ofOption (Thread.enterFn img g a (memStore m (v[4].get 64 - 8) (π.pc code 15))
          (.call "libc_start_main_stage2" 2 (some ⟨64, π.pc code 15⟩) :: stack)) ∧
      a[2] = ⟨64, v[13].get 64⟩ ∧ a[4] = ⟨64, v[4].get 64 - 8⟩ ∧ a[6] = ⟨64, v[5].get 64⟩ ∧
      a[7] = ⟨64, ((v[3].get 64).setWidth 32).setWidth 64⟩ ∧ RegistersKeptBut [2, 4, 6, 7] v a := by
  refine ⟨?a, ?step, ?r2, ?r4, ?r6, ?r7, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, b1_eval]
    simp only [hw, low, and_self, ↓reduceIte]
    rw [Thread.transfer_call_dyn_of (hk := rfl)]
    change Thread.Outcome.ofOption (Thread.enterAt img (v[12].get 64) _ _ _) = _
    rw [Thread.enterAt_of_fnAt found]
  case r2 => rfl
  case r4 => rfl
  case r6 => rfl
  case r7 => rfl
  case keep => program_kept_but

theorem exit_step {v : CFG.Values Value Reg.count} {m : KernelData}
    (hw : Writable img.code m (v[4].get 64 - 8) 8) (stack : List (Frame KernelData)) :
    ∃ a, (s2At 2 (b2 π) v m stack).blockStep img =
        .ofOption (Thread.enterFn img "exit" a (memStore m (v[4].get 64 - 8) (π.pc code 17))
          (.call "libc_start_main_stage2" 3 (some ⟨64, π.pc code 17⟩) :: stack)) ∧
      a[4] = ⟨64, v[4].get 64 - 8⟩ ∧ a[7] = ⟨64, ((v[0].get 64).setWidth 32).setWidth 64⟩ ∧
      RegistersKeptBut [4, 7] v a := by
  refine ⟨?a, ?step, ?r4, ?r7, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, b2_eval]
    simp only [hw, ↓reduceIte]
    rw [Thread.transfer_call_fn_of _ _ _ _ _ _ _ rfl]
  case r4 => rfl
  case r7 => rfl
  case keep => program_kept_but

end Blocks

section Segments

variable {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α} {acc : List α} {stack : List (Frame KernelData)}

noncomputable abbrev spec2 (img : Image KernelData) (π : Placement) : VM.CallsSpec :=
  libcStartMainStage2Spec img (StartInitSyms.of π) (stage2ExitSpec img π)

theorem exitTail (hF : img.func "libc_start_main_stage2" = some (ir π))
    (hplaced : code.Placed π img.code) {c : Stage2Call}
    (ok : Stage2Ok img img.code (StartInitSyms.of π) (stage2ExitSpec img π) c)
    (exitCalls : SatisfiesCalls img "exit" (stage2ExitSpec img π)) {Lim : Nat}
    (hLim : c.exitLimit ≤ Lim) {a' : CFG.Values Value Reg.count} {m' : KernelData}
    (atMain : c.AtMain (StartInitSyms.of π) a' m') {o : CFG.Output Value KernelData Reg.count}
    {rs₁ : List (KernelState × Decision)} (post : c.main.post a' m' o rs₁)
    (ocur : o.store.current = some tid) (oalone : TaskAlone o.store tid) :
    CallsSegment L tid obs (CallsEnd img (spec2 img π) c stack tid obs acc)
      (((counts 2).length - 0) + (1 + callsBudget img "exit" (stage2ExitSpec img π) Lim + 1 + 0))
      (acc ++ callsObserved obs rs₁) (s2At 2 (b2 π) o.values o.store stack) := by
  obtain ⟨_, r4, rd, wr⟩ := ok.mainReturns a' m' o rs₁ atMain post
  have slot : o.values[4].get 64 - 8 = a'[4].get 64 := by rw [r4, Value.get_mk64]; exact BitVec.add_sub_cancel _ _
  rw [← slot] at rd wr
  obtain ⟨args, step, a4, a7, keep⟩ := exit_step hF wr stack
  let m'' := memStore o.store (o.values[4].get 64 - 8) (π.pc code 17)
  have k'' : KeptApart o.store m'' [(o.values[4].get 64 - 8, 8)] := KeptApart.store _ _ _
  obtain ⟨task, found⟩ := task_of_readable (n := 7) rd ocur
  have loaded : memLoad m'' (o.values[4].get 64 - 8) 64 = π.pc code 17 :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ wr
  have atExit : Stage2Call.AtExit o args m'' := {
    nextPage := nextPage_memStore ..
    rdi := by
      rw [a7]
      congr 2
      exact BitVec.setWidth_setWidth_of_le o.values[0].bits (by decide)
    rsp := a4
    others := fun i h7 h4 => keep i (by
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h
      · exact h4 (Fin.ext h)
      · exact h7 (Fin.ext h))
    ret := k''.readable rd
    retLow := by rw [loaded]; exact (rets_low hplaced ok.codeLow).2.2
    kept := ⟨tid, callsKeptApart_of_kept k'' found⟩ }
  obtain ⟨pre, size⟩ := ok.exitPre a' m' o rs₁ args m'' atMain post atExit
  have cur'' : m''.current = some tid := (current_memStore ..).trans ocur
  have alone'' : TaskAlone m'' tid := by obtain ⟨_, e⟩ := k''.1; rw [e]; exact oalone
  let start := s2At 2 (b2 π) o.values o.store stack
  obtain ⟨j, u, bound, path, name, stk, transfer⟩ := before_transfer start hF
  have loc (hi : ExpiryLocalImage img) : ExpiryLocal img.code start.cursor.body :=
    hi "libc_start_main_stage2" _ 2 _ hF rfl
  change j ≤ (counts 2).length - 0 at bound
  apply (CallsSegment.mono · (Nat.add_le_add_right bound _))
  apply CallsInvariant.steps loc path
  apply callStop (exitCalls.budget Lim) (c := c.exitCtx args m'') (Nat.le_trans size hLim) pre cur'' alone''
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (transfer.trans (by simpa only [name, stk] using step))
  · intro o' rs post'
    exact False.elim post'
  · intro v rs₂ endpoint he
    refine .inr ⟨endpoint, rs₁ ++ rs₂, ⟨a', m', atMain, .inr ⟨o, rs₁, args, m'', rs₂, post,
      atExit, pre, he, rfl⟩⟩, ?_⟩
    simp only [callsObserved, List.flatMap_append, List.append_assoc]

def initWrites (c : Stage2Call) : List Range :=
  c.writes ++ [(c.rsp - 56, 8), (c.rsp - 64, 8), (c.rsp - 80, 8)] ++ c.hook.writesAt (c.rsp - 80)

structure AfterInit (s : StartInitSyms) (c : Stage2Call) (v : CFG.Values Value Reg.count)
    (m : KernelData) : Prop where
  rsp : v[4] = ⟨64, c.rsp - 40⟩
  rbx : v[3] = ⟨64, c.argc.signExtend 64⟩
  rbp : v[5] = ⟨64, c.argv⟩
  r12 : v[12] = ⟨64, c.mainAddr⟩
  r13 : v[13] = ⟨64, c.envp⟩
  saved : VM.RegistersPreserved stage2Passed c.args v
  mem : KeptApart c.mem m (initWrites c)
  obs : c.effects.observe m = c.effects.initResult s.init c.entries (c.effects.observe c.mem)
  nextPage : m.backing.nextPage = c.mem.backing.nextPage

theorem setWidth_signExtend (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

theorem slot_mem (c : Stage2Call) : (c.rsp - 48, 8) ∈ c.writes := by
  simp [Stage2Call.writes]

theorem mainTail (hF : img.func "libc_start_main_stage2" = some (ir π))
    (hplaced : code.Placed π img.code) {c : Stage2Call}
    (ok : Stage2Ok img img.code (StartInitSyms.of π) (stage2ExitSpec img π) c)
    (exitCalls : SatisfiesCalls img "exit" (stage2ExitSpec img π)) {Lim : Nat}
    (hLim : c.ctxSize img ≤ Lim) (cur : c.mem.current = some tid) (alone : TaskAlone c.mem tid)
    {v : CFG.Values Value Reg.count} {m : KernelData} (h : AfterInit (StartInitSyms.of π) c v m) :
    CallsSegment L tid obs (CallsEnd img (spec2 img π) c stack tid obs acc)
      (((counts 1).length - 0) + (1 + Lim + 1 +
        (((counts 2).length - 0) + (1 + callsBudget img "exit" (stage2ExitSpec img π) Lim + 1 + 0))))
      acc (s2At 1 (b1 π) v m stack) := by
  have slot : v[4].get 64 - 8 = c.rsp - 48 := by
    rw [h.rsp, Value.get_mk64, BitVec.sub_sub]; rfl
  have W := ok.written _ (slot_mem c)
  have wr : Writable img.code m (v[4].get 64 - 8) 8 := slot ▸ h.mem.writable W.2
  have low : (v[12].get 64).toNat < Memory.userLimit := by rw [h.r12]; exact ok.mainLow
  obtain ⟨g, found, mainSat⟩ := ok.main
  have found' : img.fnAt (v[12].get 64) = some g := by rw [h.r12]; exact found
  obtain ⟨a', step, a2, a4, a6, a7, keep⟩ := main_step hF wr low found' stack
  rw [slot] at step a4
  let m' := memStore m (c.rsp - 48) (π.pc code 15)
  have kStore : KeptApart m m' [(c.rsp - 48, 8)] := KeptApart.store _ _ _
  have loaded : memLoad m' (c.rsp - 48) 64 = π.pc code 15 :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ (h.mem.writable W.2)
  obtain ⟨task, found₀⟩ := task_of_readable (n := 7) ok.ret cur
  have foundM : m.task? tid = some task := by obtain ⟨_, rfl⟩ := h.mem.1; exact found₀
  have kept' : KeptApart c.mem m' (initWrites c) :=
    (h.mem.trans kStore).mono fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hx
      · rw [List.mem_singleton.mp hx]
        exact List.mem_append_left _ (List.mem_append_left _ (slot_mem c))
  have g22 := keep.get 22 (by decide) (by decide)
  have s22 := h.saved.get 22 (by decide) (by decide)
  have atMain : c.AtMain (StartInitSyms.of π) a' m' := {
    nextPage := (nextPage_memStore ..).trans h.nextPage
    rdi := by
      rw [a7, h.rbx, Value.get_mk64, setWidth_signExtend]
    rsi := by rw [a6, h.rbp]; rfl
    rdx := by rw [a2, h.r13]; rfl
    rsp := a4
    df := by rw [g22, s22]; exact ok.df
    rbx := by rw [keep.get 3 (by decide) (by decide)]; exact h.rbx
    rbp := by rw [keep.get 5 (by decide) (by decide)]; exact h.rbp
    r12 := by rw [keep.get 12 (by decide) (by decide)]; exact h.r12
    r13 := by rw [keep.get 13 (by decide) (by decide)]; exact h.r13
    saved := fun i hi => by
      have hk : i.val ∉ [2, 4, 6, 7] := by revert i hi; decide
      rw [keep i hk, h.saved i hi]
    ret := kStore.readable (h.mem.readable W.1)
    retLow := by rw [loaded]; exact (rets_low hplaced ok.codeLow).2.1
    kept := ⟨tid, callsKeptApart_of_kept kept' found₀⟩
    observed := by
      rw [← h.obs]
      exact ok.frame m m' tid h.mem.space
        (callsKeptApart_of_kept (kStore.mono fun x hx => by
          rw [List.mem_singleton.mp hx]; exact slot_mem c) foundM) }
  obtain ⟨mpre, msize⟩ := ok.mainPre a' m' atMain
  have budget := (budget_current (mainSat.budget c.mainLimit) (fun x => x.2.current)
    (fun x args k pre => by rw [pre.2.1])).returnAlone
  have alone' : TaskAlone m' tid := by obtain ⟨_, e⟩ := kept'.1; rw [e]; exact alone
  have cur' : m'.current = some tid := by
    rw [current_memStore]; obtain ⟨_, rfl⟩ := h.mem.1; exact cur
  let start := s2At 1 (b1 π) v m stack
  obtain ⟨j, u, bound, path, name, stk, transfer⟩ := before_transfer start hF
  have loc (hi : ExpiryLocalImage img) : ExpiryLocal img.code start.cursor.body :=
    hi "libc_start_main_stage2" _ 1 _ hF rfl
  change j ≤ (counts 1).length - 0 at bound
  have hb : callsBudget img g c.main.toCallsSpec c.mainLimit ≤ Lim :=
    Nat.le_trans (c.main_budget_le img found) hLim
  apply (CallsSegment.mono · (Nat.add_le_add bound (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left hb 1) 1) _)))
  apply CallsInvariant.steps loc path
  apply callStop budget (c := (a', m')) msize ⟨rfl, rfl, mpre⟩ cur' alone'
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (transfer.trans (by simpa only [name, stk] using step))
  · rintro o rs ⟨⟨post, ocur⟩, t, tcur, talone⟩
    obtain ⟨tag, -⟩ := ok.mainReturns a' m' o rs atMain post
    have accepted : Frame.accepts (some ⟨64, π.pc code 15⟩) o.tag = true := by
      rw [tag, a4, Value.get_mk64, loaded]
      simp [Frame.accepts]
    refine ⟨_, ?_, exitTail hF hplaced ok exitCalls (Nat.le_trans ?_ hLim) atMain post
      (ocur.trans cur') (by
        obtain rfl : t = tid := Option.some.inj (tcur.symm.trans (ocur.trans cur'))
        exact talone)⟩
    · rw [name, stk]
      exact ret_call_next img _ 2 _ stack o (ir π) (b2 π) accepted hF rfl
    · simp only [Stage2Call.ctxSize]
      omega
  · intro w rs endpoint he
    exact .inr ⟨endpoint, rs, ⟨a', m', atMain, .inl ⟨he, endpoint⟩⟩, rfl⟩

noncomputable abbrev mainPart (img : Image KernelData) (π : Placement) (Lim : Nat) : Nat :=
  ((counts 1).length - 0) + (1 + Lim + 1 +
    (((counts 2).length - 0) + (1 + callsBudget img "exit" (stage2ExitSpec img π) Lim + 1 + 0)))

theorem entrySegment (hF : img.func "libc_start_main_stage2" = some (ir π))
    (hplaced : code.Placed π img.code) {c : Stage2Call}
    (ok : Stage2Ok img img.code (StartInitSyms.of π) (stage2ExitSpec img π) c)
    (startInit : Satisfies img "__libc_start_init" (libcStartInitSpec img (StartInitSyms.of π)))
    {B : Nat → Nat}
    (bounded : PureCallBound img "__libc_start_init" (libcStartInitSpec img (StartInitSyms.of π))
      (fun c => B c.entries.length))
    (exitCalls : SatisfiesCalls img "exit" (stage2ExitSpec img π)) {Lim : Nat}
    (hLim : c.ctxSize img ≤ Lim) (cur : c.mem.current = some tid) (alone : TaskAlone c.mem tid) :
    CallsSegment L tid obs (CallsEnd img (spec2 img π) c stack tid obs acc)
      (max 1 ((counts 0).length - 0) + (B c.entries.length + 1 + mainPart img π Lim))
      acc (s2At 0 (b0 π) c.args c.mem stack) := by
  have W (k : BitVec 64) (hk : (c.rsp - k, 8) ∈ c.writes) := ok.written _ hk
  have W8 := W 8 (by simp [Stage2Call.writes])
  have W16 := W 16 (by simp [Stage2Call.writes])
  have W24 := W 24 (by simp [Stage2Call.writes])
  have W32 := W 32 (by simp [Stage2Call.writes])
  have W48 := W 48 (by simp [Stage2Call.writes])
  obtain ⟨a, step, a4, a3, a5, a12, a13, keepA⟩ :=
    entry_step hF W8.2 W16.2 W24.2 W32.2 W48.2 stack
  let m1 := memStore c.mem (c.rsp - 8) (c.args[13].get 64)
  let m2 := memStore m1 (c.rsp - 16) (c.args[12].get 64)
  let m3 := memStore m2 (c.rsp - 24) (c.args[5].get 64)
  let m4 := memStore m3 (c.rsp - 32) (c.args[3].get 64)
  have k4 : KeptApart c.mem m4 _ :=
    (((KeptApart.store c.mem _ _).trans (KeptApart.store m1 _ _)).trans
      (KeptApart.store m2 _ _)).trans (KeptApart.store m3 _ _)
  have kP : KeptApart c.mem (pushed c π) c.writes :=
    (k4.trans (KeptApart.store m4 (c.rsp - 48) (π.pc code 11))).mono fun x hx => by
      simp only [List.mem_append, List.mem_singleton, or_assoc] at hx
      rcases hx with h | h | h | h | h <;> subst h <;> simp [Stage2Call.writes]
  have loaded : memLoad (pushed c π) (c.rsp - 48) 64 = π.pc code 11 :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ (k4.writable W48.2)
  obtain ⟨task, found₀⟩ := task_of_readable (n := 7) ok.ret cur
  have atSI : c.AtStartInit a (pushed c π) := {
    nextPage := by simp only [pushed, nextPage_memStore]
    rsp := a4
    df := by rw [keepA.get 22 (by decide) (by decide)]; exact ok.df
    rbx := a3
    rbp := a5
    r12 := a12
    r13 := a13
    saved := fun i hi => by
      have hk : i.val ∉ [0, 3, 4, 5, 12, 13] := by revert i hi; decide
      exact keepA i hk
    ret := kP.readable W48.1
    retLow := by rw [loaded]; exact (rets_low hplaced ok.codeLow).1
    kept := kP.afterTimers }
  let ctx : LibcStartInitCall := ⟨a, pushed c π, c.entries, c.hook, c.effects⟩
  have pre : (libcStartInitSpec img (StartInitSyms.of π)).pre ctx a (pushed c π) :=
    ⟨rfl, rfl, ok.startInit a (pushed c π) atSI⟩
  have satNP := startInit_nextPage startInit
  obtain ⟨e, _, he, _⟩ := satNP _ _ _ pre
  let frames := Frame.call "libc_start_main_stage2" 1 (some ⟨64, π.pc code 11⟩) :: stack
  have he' : Thread.enterFn img "__libc_start_init" a (pushed c π) frames = some (e.withStack frames) := by
    rw [Thread.enterFn_stack (stack := []) frames, he]; rfl
  have step' : (s2At 0 (b0 π) c.args c.mem stack).blockStep img = .next (e.withStack frames) := by
    rw [step, he']; rfl
  have path := StepsN.of_blockStep hF step'
  apply CallsInvariant.steps (fun hi => hi "libc_start_main_stage2" _ 0 _ hF rfl) path
  apply CallsInvariant.of_satisfies satNP bounded pre he'
  rintro o ⟨⟨r4, saved, tag, kept, observed⟩, np⟩
  have g4 : a[4].get 64 = c.rsp - 48 := by rw [a4]; rfl
  have accepted : Frame.accepts (some ⟨64, π.pc code 11⟩) o.tag = true := by
    change o.tag = some ⟨64, memLoad (pushed c π) (a[4].get 64) 64⟩ at tag
    rw [tag, g4, loaded]
    simp [Frame.accepts]
  have writes_eq : ctx.pushes ++ ctx.hookWrites =
      [(c.rsp - 56, 8), (c.rsp - 64, 8), (c.rsp - 80, 8)] ++ c.hook.writesAt (c.rsp - 80) := by
    simp only [LibcStartInitCall.pushes, LibcStartInitCall.hookWrites, LibcStartInitCall.rsp]
    rw [g4, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have mem : KeptApart c.mem o.store (initWrites c) := by
    have k := kP.trans kept
    rw [writes_eq] at k
    simpa only [initWrites, List.append_assoc] using k
  have saved' (i : Fin Reg.count) (hi : i ∈ stage2Passed) : o.values[i] = a[i] := by
    have hs : i ∈ calleeSaved := by revert i; decide
    exact saved i hs
  have after : AfterInit (StartInitSyms.of π) c o.values o.store := {
    rsp := by
      change o.values[4] = ⟨64, a[4].get 64 + 8⟩ at r4
      rw [r4, g4]
      congr 1
      bv_omega
    rbx := by rw [saved.get 3 (by decide) (by decide)]; exact a3
    rbp := by rw [saved.get 5 (by decide) (by decide)]; exact a5
    r12 := by rw [saved.get 12 (by decide) (by decide)]; exact a12
    r13 := by rw [saved.get 13 (by decide) (by decide)]; exact a13
    saved := fun i hi => by
      have hk : i.val ∉ [0, 3, 4, 5, 12, 13] := by revert i hi; decide
      rw [saved' i hi, keepA i hk]
    mem := mem
    obs := by
      change c.effects.observe o.store =
        c.effects.initResult (StartInitSyms.of π).init c.entries (c.effects.observe (pushed c π)) at observed
      rw [observed, ok.frame c.mem (pushed c π) tid rfl (callsKeptApart_of_kept kP found₀)]
    nextPage := np.trans (by simp only [ctx, pushed, nextPage_memStore]) }
  exact ⟨_, ret_call_next img _ 1 _ stack o (ir π) (b1 π) accepted hF rfl,
    mainTail hF hplaced ok exitCalls hLim cur alone after⟩

end Segments

end Stage2Proof

open Stage2Proof in
@[vm_spec "libc_start_main_stage2"]
theorem libcStartMainStage2_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "libc_start_main_stage2" = some ⟨Fn.libc_start_main_stage2.fn, π⟩)
    (hplaced : Fn.libc_start_main_stage2.code.Placed π img.code)
    (_linked : libcStartMainStage2Env.Linked π img.code)
    (holds : libcStartMainStage2Env.HoldsCalls img π) :
    SatisfiesCalls img "libc_start_main_stage2"
      (libcStartMainStage2Spec img (StartInitSyms.of π) (stage2ExitSpec img π)) := by
  have hF : img.func "libc_start_main_stage2" = some (ir π) := Image.func_of_entry entry
  obtain ⟨⟨startInit, exitCalls, -⟩, B, bounded⟩ := holds
  intro Lim
  refine ⟨max 1 ((counts 0).length - 0) + (bmax B Lim + 1 + mainPart img π Lim), ?_⟩
  rintro c _ _ size ⟨rfl, rfl, ok⟩ stack
  refine ⟨s2At 0 (b0 π) c.args c.mem stack, ?_, ?_⟩
  · rw [Thread.enterFn_of_func hF]
    exact Thread.enter_of_blocks hF rfl ..
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  have hLim : c.ctxSize img ≤ Lim := size
  have hB : B c.entries.length ≤ bmax B Lim :=
    le_bmax B (Nat.le_trans (by simp only [Stage2Call.ctxSize]; omega) hLim)
  exact (entrySegment hF hplaced ok startInit bounded exitCalls hLim taskEntry.current taskEntry.alone).mono (by omega)

example : LibcStartMainStage2Contract := libcStartMainStage2_satisfies
end LinuxUserProofs.Musl
