import LinuxUserProofs.VM.CallContract
import X86Proofs.VM.ReadOnlyData

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine

private theorem writes_nextPage (s : KernelState) (writes : List Write) :
    (applyWrites s writes).external.backing.nextPage = s.external.backing.nextPage := by
  induction writes generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih]
    rcases w with @⟨n, op, v⟩
    cases op <;> first | rfl | exact nextPage_memStore ..

theorem opsKeep_nextPage (page : Nat) (code : CodeMap) :
    OpsKeep (fun k : KernelData => k.backing.nextPage = page) code := by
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
    exact (writes_nextPage ..).trans (by simpa only [Op.state, stateOf_external] using hk)

theorem exec_nextPage {img : Image KernelData} {t o} (h : Thread.Exec img t o) :
    o.store.backing.nextPage = t.cursor.store.backing.nextPage :=
  h.store (opsKeep_nextPage _ _) rfl

private theorem advance_store {code : CodeMap} {I : KernelData → Prop}
    (hop : OpsKeep I code) {n : Nat} {body : Body KernelData n} {count : Nat}
    {scope : Values Value n} {k : KernelData}
    {c : Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    (h : body.advance (dialect code) count scope k = some c) (hk : I k) : I c.store := by
  induction count generalizing n k with
  | zero => cases h; exact hk
  | succ count ih =>
    cases body with
    | terminate => cases h; exact hk
    | letOp op operands tail =>
      simp only [Block.advance, dialect_eval] at h
      split at h
      · rename_i v k' he
        exact ih h (hop op _ _ k' v he hk)
      · cases h

theorem step_store {img : Image KernelData} {t u : Thread KernelData} {I : KernelData → Prop}
    (hop : OpsKeep I img.code) (step : t.step img = .next u) (ht : I t.cursor.store) :
    I u.cursor.store := by
  obtain ⟨F, hf⟩ := Thread.step_func step (by simp)
  by_cases inside : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hf inside] at step
    split at step
    · rename_i c hc
      cases step
      exact advance_store hop hc ht
    · cases step
  · rw [Thread.step_last hf inside, ← Thread.blockStep_of_func hf] at step
    have h := Thread.blockStep_store hop ht
    rw [step] at h
    exact h

theorem StepsN.nextPage {img : Image KernelData} {n t u} (h : StepsN img n t u) :
    u.cursor.store.backing.nextPage = t.cursor.store.backing.nextPage := by
  induction h with
  | zero => rfl
  | succ step _ ih => exact ih.trans (step_store (opsKeep_nextPage _ _) step rfl)

def CallsSpec.withReturnStore (S : CallsSpec) (H : S.Ctx → KernelData → Prop) : CallsSpec :=
  { S with post := fun c o rs => S.post c o rs ∧ H c o.store }

theorem SatisfiesCalls.withReturnStore {img : Image KernelData} {f : Sym} {S : CallsSpec}
    (contract : SatisfiesCalls img f S) (H : S.Ctx → KernelData → Prop)
    (result : S.Ctx → KernelData → Prop) (project : ∀ c k, H c k → result c k)
    (good : KernelState × Decision → Prop)
    (entry : ∀ c args k, S.pre c args k → H c k)
    (ops : ∀ c, OpsKeep (H c) img.code)
    (expiry : ∀ c, ExpiryKeeps (H c))
    (history : ∀ c o rs, S.post c o rs → ∀ r ∈ rs, good r)
    (reply : ∀ c {K} {L : Lifting img K} {tid args F sym site cont stack}
      {P : KernelData → Prop} {y regs k answers z u},
      CallAt L tid args F sym site cont stack P y regs k →
      (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid u →
      good (y.machine, .reply answers) → H c k → H c u.cursor.store) :
    SatisfiesCalls img f (S.withReturnStore result) := by
  intro limit
  obtain ⟨N, budget⟩ := contract limit
  refine ⟨N, ?_⟩
  intro c args k size pre stack
  obtain ⟨t, ht, play⟩ := budget c args k size pre stack
  refine ⟨t, ht, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let record := fun (s : KernelState) (d : Decision) => [(s,d)]
  obtain ⟨I, advance, expired, start⟩ := play K L tid taskEntry.current taskEntry.alone _ record []
  let J := fun n a (u : Thread KernelData) => ∃ rs, I n rs u ∧
    a = acc ++ callsObserved obs rs ∧ ((∀ r ∈ rs, good r) → H c u.cursor.store)
  refine ⟨J, ?_, ?_, [], start, by simp [callsObserved], ?_⟩
  · rintro n _ u ⟨rs, hi, rfl, kept⟩
    rcases advance n rs u hi with stop | ⟨n', v, rfl, step, hv⟩ |
      ⟨n', raw, m, sym, F, site, cont, stk, P, rfl, stable, step, sc, hp, every, tail⟩
    · left
      rcases stop with ⟨F, o, logs, hf, last, hs, hout, post, eq⟩ | ⟨exit, logs, post, eq⟩
      · have same : rs = logs := by simpa [callsObserved, record] using eq
        clear eq
        subst rs
        have finish := Block.eval_store (ops c) u.cursor.body u.cursor.scope _ (kept (history _ _ _ post))
        change TransferStore _ (u.cursor.finish _) at finish
        rw [hout] at finish
        exact .inl ⟨F, o, logs, hf, last, hs, hout, ⟨post, project _ _ finish⟩, rfl⟩
      · have same : rs = logs := by simpa [callsObserved, record] using eq
        clear eq
        subst rs
        exact .inr ⟨exit, logs, post, rfl⟩
    · exact .inr (.inl ⟨n', v, rfl, step, rs, hv, rfl, fun ok => step_store (ops c) step (kept ok)⟩)
    · let valid := ∀ r ∈ rs, good r
      let P' := fun k => P k ∧ (valid → H c k)
      have forget {y regs k} (atCall : CallAt L tid raw F sym site cont stk P' y regs k) :
          CallAt L tid raw F sym site cont stk P y regs k := {atCall with ready := atCall.ready.1}
      refine .inr (.inr ⟨n', raw, m, sym, F, site, cont, stk, P', rfl, ?_, step, sc,
        ⟨hp, kept⟩, fun _ _ _ hc => every _ _ _ (forget hc), ?_⟩)
      · intro k file opened state deadline time hf ht hs h
        exact ⟨stable _ _ _ _ _ _ hf ht hs h.1,
          fun ok => expiry c _ _ _ _ _ _ hf ht hs (h.2 ok)⟩
      · intro y regs k ans z v hc hz hr
        refine ⟨rs ++ [(y.machine, .reply ans)], tail _ _ _ _ _ _ (forget hc) hz hr, ?_, ?_⟩
        · simp [callsObserved, List.append_assoc]
        · intro all
          exact reply c (forget hc) hz hr (all _ (by simp))
            (hc.ready.2 fun r mem => all r (List.mem_append_left _ mem))
  · rintro localImg n a u file opened state deadline time ⟨rs, hi, ha, kept⟩ hf ht hs
    exact ⟨rs, expired localImg _ _ _ _ _ _ _ _ hi hf ht hs, ha,
      fun ok => expiry c _ _ _ _ _ _ hf ht hs (kept ok)⟩
  · intro _
    rw [Thread.enterFn_store ht]
    exact entry c args k pre

theorem CallsBudgetAt.returnAlone {img : Image KernelData} {f : Sym} {S : CallsSpec}
    {limit N : Nat} (contract : CallsBudgetAt img f S limit N) :
    CallsBudgetAt img f (S.withReturnStore fun _ k => ∃ t, k.current = some t ∧ TaskAlone k t)
      limit N := by
  intro c args k size pre stack
  obtain ⟨t, ht, play⟩ := contract c args k size pre stack
  refine ⟨t, ht, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨I, advance, expired, start⟩ := play K L tid taskEntry.current taskEntry.alone α obs acc
  let J := fun n a (u : Thread KernelData) =>
    I n a u ∧ u.cursor.store.current = some tid ∧ TaskAlone u.cursor.store tid
  refine ⟨J, ?_, ?_, start, ?_⟩
  · rintro n a u ⟨hi, cur, lone⟩
    rcases advance n a u hi with stop | ⟨n', v, rfl, step, hv⟩ |
      ⟨n', raw, m, sym, F, site, cont, stk, P, rfl, stable, step, sc, hp, every, tail⟩
    · left
      rcases stop with ⟨F, o, logs, hf, last, hs, hout, post, eq⟩ | ⟨exit, logs, post, eq⟩
      · have same := body_eval_store img.code u.cursor.body u.cursor.scope u.cursor.store o.store
          (by change transferStore (u.cursor.finish _) = _; rw [hout]; rfl)
        refine .inl ⟨F, o, logs, hf, last, hs, hout, ⟨post, tid, ?_, ?_⟩, eq⟩
        · rw [same]; exact cur
        · rw [same]; exact lone
      · exact .inr ⟨exit, logs, post, eq⟩
    · have same := thread_step_store step
      exact .inr (.inl ⟨n', v, rfl, step, hv, by rw [same]; exact cur, by rw [same]; exact lone⟩)
    · refine .inr (.inr ⟨n', raw, m, sym, F, site, cont, stk, P, rfl, stable, step, sc, hp,
        every, ?_⟩)
      intro y regs k₀ ans z v hc hz hr
      refine ⟨tail _ _ _ _ _ _ hc hz hr, ?_⟩
      have agrees := Agrees.reply hc.agrees hz
      obtain ⟨task, ctx, -, -, -, -, -, store, -⟩ := agrees.tasks tid (.user v) hr.position
      rcases (every _ _ _ hc).every ans with rejected | ⟨z', v', hz', -, only, -⟩
      · rw [hz] at rejected; cases rejected
      · rw [hz] at hz'
        cases hz'
        exact ⟨by rw [store]; exact hr.current, by rw [store]; exact only⟩
  · rintro localImg n a u file opened state deadline time ⟨hi, cur, lone⟩ hf ht hs
    exact ⟨expired localImg _ _ _ _ _ _ _ _ hi hf ht hs,
      (expiredKernel_current _ _ _ _ _).trans cur,
      expiryKeeps_taskAlone tid _ _ _ _ _ _ hf ht hs lone⟩
  · rw [Thread.enterFn_store ht]
    exact ⟨taskEntry.current, taskEntry.alone⟩

theorem SatisfiesCalls.returnAlone {img : Image KernelData} {f : Sym} {S : CallsSpec}
    (h : SatisfiesCalls img f S) :
    SatisfiesCalls img f (S.withReturnStore fun _ k => ∃ t, k.current = some t ∧ TaskAlone k t) :=
  fun limit => let ⟨N, budget⟩ := h limit; ⟨N, budget.returnAlone⟩

end LinuxUserProofs.VM
