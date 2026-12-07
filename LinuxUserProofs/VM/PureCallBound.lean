import LinuxUserProofs.VM.CallContract

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser

def PureCallBound (img : Image KernelData) (f : Sym) (S : FnSpec KernelData)
    (bound : S.Ctx → Nat) : Prop :=
  ∀ c args m, S.pre c args m → ∀ t, Thread.enterFn img f args m [] = some t →
    ∀ n u, StepsN img n t u → n ≤ bound c

theorem PureCallBound.under {img : Image KernelData} {f : Sym} {S : FnSpec KernelData}
    {bound : S.Ctx → Nat} (h : PureCallBound img f S bound) {c args m t n u}
    (hp : S.pre c args m) (he : Thread.enterFn img f args m [] = some t)
    (hs : StepsN img n t u) (s : List (Frame KernelData)) :
    n ≤ bound c ∧ Thread.enterFn img f args m s = some (t.withStack s) ∧
      StepsN img n (t.withStack s) (u.withStack (u.stack ++ s)) := by
  refine ⟨h c args m hp t he n u hs, ?_, ?_⟩
  · rw [Thread.enterFn_stack (stack := []) s, he]
    rfl
  · simpa only [Thread.enterFn_stack_eq he, List.nil_append] using hs.append s

def PrefixBound (img : Image KernelData) (t : Thread KernelData) (cap : Nat) : Prop :=
  ∀ n u, StepsN img n t u → n ≤ cap

theorem prefixBound_of_block {img : Image KernelData} {t : Thread KernelData}
    {F : Func KernelData} {b : Nat} (hf : img.func t.fn = some F)
    (next : ∀ v, t.blockStep img = .next v → PrefixBound img v b) :
    PrefixBound img t (max 1 ((F.counts t.label).length - t.index) + b) := by
  intro n u p
  induction p with
  | zero => exact Nat.zero_le _
  | @succ n t v u step rest ih =>
    by_cases inside : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside hf inside] at step
      split at step
      · rename_i c advanced
        cases step
        have same : Thread.Inside img {t with index := t.index + 1, cursor := c} t :=
          ⟨rfl, rfl, rfl, Cursor.finish_of_advance advanced⟩
        have bound := ih hf (fun v h => next v (same.blockStep.symm.trans h))
        change n ≤ max 1 ((F.counts t.label).length - (t.index + 1)) + b at bound
        omega
      · contradiction
    · rw [Thread.step_last hf inside, ← Thread.blockStep_of_func hf] at step
      have := next v step n u rest
      omega

theorem prefixBound_at {img : Image KernelData} {f label args m stack t}
    {F : Func KernelData} {body : Body KernelData} {tail : Nat}
    (hf : img.func f = some F) (hb : F.blocks label = some body)
    (entry : Thread.enter img f label args m stack = some t)
    (next : ∀ v, Thread.transfer img f label stack (body.eval (dialect img.code) args m) = .next v →
      PrefixBound img v tail) :
    PrefixBound img t (max 1 (F.counts label).length + tail) := by
  rw [Thread.enter_of_blocks hf hb] at entry
  cases entry
  apply prefixBound_of_block hf
  simpa only [Thread.blockStep_enter hf] using next

theorem PureCallBound.of_decreasing {img : Image KernelData} {f : Sym} {S : FnSpec KernelData}
    {bound : S.Ctx → Nat}
    (ranked : ∀ c args m, S.pre c args m → ∀ t, Thread.enterFn img f args m [] = some t →
      ∃ (region : Thread KernelData → Prop) (rank : Thread KernelData → Nat),
        region t ∧ rank t ≤ bound c ∧ ∀ u v, region u → u.step img = .next v →
          region v ∧ rank v < rank u) :
    PureCallBound img f S bound := by
  intro c args m hp t ht n u hs
  obtain ⟨region, rank, hstart, hbound, hnext⟩ := ranked c args m hp t ht
  suffices le : ∀ {k a b}, StepsN img k a b → region a → k ≤ rank a from
    Nat.le_trans (le hs hstart) hbound
  intro k a b steps
  induction steps with
  | zero => exact fun _ => Nat.zero_le _
  | succ step _ ih =>
    intro ha
    obtain ⟨hb, hlt⟩ := hnext _ _ ha step
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hb) hlt)

theorem PureCallBound.of_terminal_block {img : Image KernelData} {f : Sym} {S : FnSpec KernelData}
    {F : Func KernelData} (hf : img.func f = some F)
    (ends : ∀ c args m, S.pre c args m → ∀ t, Thread.enterFn img f args m [] = some t →
      ∀ v, t.blockStep img ≠ .next v) :
    PureCallBound img f S (fun _ => (F.counts F.entry).length) := by
  apply PureCallBound.of_decreasing
  intro c args m hp t he
  obtain ⟨G, body, hg, _, ent⟩ := Thread.enterFn_eq_some he
  have : G = F := Option.some.inj (hg.symm.trans hf)
  subst G
  refine ⟨fun u => u.fn = f ∧ u.label = F.entry ∧ ∀ v, u.blockStep img ≠ .next v,
    fun u => (F.counts F.entry).length - u.index, ⟨?_, ?_, ends c args m hp t he⟩,
    Nat.sub_le _ _, ?_⟩
  · rw [ent]
  · rw [ent]
  intro u v hu hs
  obtain ⟨hfn, hl, hlast⟩ := hu
  have hF : img.func u.fn = some F := hfn ▸ hf
  by_cases hlt : u.index + 1 < (F.counts u.label).length
  · rw [Thread.step_inside hF hlt] at hs
    cases hadv : u.cursor.advance (dialect img.code) (F.counts u.label)[u.index] with
    | none => rw [hadv] at hs; cases hs
    | some cur =>
      rw [hadv] at hs
      cases hs
      refine ⟨⟨hfn, hl, ?_⟩, ?_⟩
      · intro w h
        apply hlast w
        rw [Thread.blockStep_of_func hF]
        rw [Thread.blockStep_of_func (t := {u with index := u.index + 1, cursor := cur}) hF] at h
        change Thread.transfer img u.fn u.label u.stack (cur.finish (dialect img.code)) = _ at h
        rwa [Cursor.finish_of_advance hadv] at h
      · change (F.counts F.entry).length - (u.index + 1) < (F.counts F.entry).length - u.index
        rw [hl] at hlt
        omega
  · rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF] at hs
    exact False.elim (hlast v hs)

theorem transfer_under_next {img : Image KernelData} {f : Sym} {b : Nat}
    {stack s : List (Frame KernelData)}
    {tr : CFG.Transfer Value KernelData Target Target.sig Reg.count} {w : Thread KernelData}
    (h : Thread.transfer img f b (stack ++ s) tr = .next w) :
    (∃ u, Thread.transfer img f b stack tr = .next u ∧ w = u.withStack (u.stack ++ s)) ∨
      (stack = [] ∧ ∃ o, tr = .returned o ∧ Thread.ret img s o = .next w) := by
  have key : ∀ {o : Option (Thread KernelData)} (st : List (Frame KernelData)),
      (∀ t, o = some t → t.stack = st) →
      Thread.Outcome.ofOption (o.map (·.withStack (st ++ s))) = .next w →
      ∃ u, Thread.Outcome.ofOption o = .next u ∧ w = u.withStack (u.stack ++ s) := by
    intro o st hst hw
    cases o with
    | none => exact nomatch hw
    | some u =>
      simp only [Option.map_some, Thread.Outcome.ofOption_some, Thread.Outcome.next.injEq] at hw
      exact ⟨u, rfl, by rw [hst u rfl]; exact hw.symm⟩
  match tr, h with
  | .jump ⟨.local b', args, m⟩, h =>
    rw [Thread.transfer_jump_local, Thread.enter_stack (stack := stack)] at h
    exact .inl (key stack (fun _ => Thread.enter_stack_eq) h)
  | .jump ⟨.fn g, args, m⟩, h =>
    rw [Thread.transfer_jump_fn, Thread.enterFn_stack (stack := stack)] at h
    exact .inl (key stack (fun _ => Thread.enterFn_stack_eq) h)
  | .jump ⟨.dyn, args, m⟩, h =>
    rw [Thread.transfer_jump_dyn, Thread.enterAt_stack (stack := stack)] at h
    exact .inl (key stack (fun _ => Thread.enterAt_stack_eq) h)
  | .jump ⟨.sys, args, m⟩, h => exact nomatch h
  | .jump ⟨.trap, args, m⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, args, m⟩, h =>
    rw [Thread.transfer_jump_sigreturn] at h
    split at h <;> exact nomatch h
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' =>
        rw [Thread.transfer_call_local, Thread.enter_stack (stack := .call f k guard :: stack)] at h
        exact .inl (key (.call f k guard :: stack) (fun _ => Thread.enter_stack_eq) h)
      | fn g =>
        rw [Thread.transfer_call_fn, Thread.enterFn_stack (stack := .call f k guard :: stack)] at h
        exact .inl (key (.call f k guard :: stack) (fun _ => Thread.enterFn_stack_eq) h)
      | dyn =>
        rw [Thread.transfer_call_dyn, Thread.enterAt_stack (stack := .call f k guard :: stack)] at h
        exact .inl (key (.call f k guard :: stack) (fun _ => Thread.enterAt_stack_eq) h)
      | sys => exact nomatch h
      | trap => exact nomatch h
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h =>
    simp only [Thread.transfer_returned] at h ⊢
    match stack, h with
    | [], h => exact .inr ⟨rfl, o, rfl, h⟩
    | .call g k guard :: rest, h =>
      simp only [List.cons_append, Thread.ret_call] at h ⊢
      split at h
      · rename_i hacc
        simp only [hacc, ↓reduceIte]
        rw [Thread.enter_stack (stack := rest)] at h
        exact .inl (key rest (fun _ => Thread.enter_stack_eq) h)
      · exact nomatch h
    | .restorer :: rest, h =>
      simp only [List.cons_append, Thread.ret_restorer] at h ⊢
      split at h
      · rw [Thread.enterAt_stack (stack := rest)] at h
        exact .inl (key rest (fun _ => Thread.enterAt_stack_eq) h)
      · exact nomatch h
    | .signal _ :: rest, h => exact nomatch h
  | .stuck, h => exact nomatch h

theorem step_under_next {img : Image KernelData} {t w : Thread KernelData}
    {s : List (Frame KernelData)} (h : (t.withStack (t.stack ++ s)).step img = .next w) :
    (∃ u, t.step img = .next u ∧ w = u.withStack (u.stack ++ s)) ∨
      (∃ o, t.step img = .done o ∧ t.stack = [] ∧ Thread.ret img s o = .next w) := by
  obtain ⟨F, found⟩ := Thread.step_func h (by simp)
  simp only [Thread.withStack_fn] at found
  by_cases inside : t.index + 1 < (F.counts t.label).length
  · left
    rw [Thread.step_inside (t := t.withStack _) found inside] at h
    rw [Thread.step_inside found inside]
    simp only [Thread.withStack_cursor, Thread.withStack_label, Thread.withStack_index] at h
    cases adv : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
    | none => simp only [adv] at h; exact nomatch h
    | some c =>
      simp only [adv, Thread.Outcome.next.injEq] at h ⊢
      exact ⟨_, rfl, h.symm⟩
  · rw [Thread.step_last (t := t.withStack _) found inside] at h
    rw [Thread.step_last found inside]
    simp only [Thread.withStack_cursor, Thread.withStack_label, Thread.withStack_fn,
      Thread.withStack_stack] at h
    rcases transfer_under_next h with ⟨u, hu, rfl⟩ | ⟨hs, o, htr, hret⟩
    · exact .inl ⟨u, hu, rfl⟩
    · refine .inr ⟨o, ?_, hs, hret⟩
      rw [htr, hs]
      rfl

theorem StepsN.under_cases {img : Image KernelData} {s : List (Frame KernelData)} :
    ∀ {n : Nat} {t w : Thread KernelData}, StepsN img n (t.withStack (t.stack ++ s)) w →
      (∃ u, StepsN img n t u ∧ w = u.withStack (u.stack ++ s)) ∨
      ∃ k u o v r, StepsN img k t u ∧ u.step img = .done o ∧ Thread.ret img s o = .next v ∧
        StepsN img r v w ∧ n = k + 1 + r := by
  intro n
  induction n with
  | zero =>
    intro t w h
    cases h
    exact .inl ⟨t, .zero t, rfl⟩
  | succ n ih =>
    intro t w h
    cases h with
    | succ step rest =>
      rcases step_under_next step with ⟨u, hu, rfl⟩ | ⟨o, hdone, -, hret⟩
      · rcases ih rest with ⟨u', p, rfl⟩ | ⟨k, u', o, v, r, p, hd, hr, q, rfl⟩
        · exact .inl ⟨u', .succ hu p, rfl⟩
        · exact .inr ⟨k + 1, u', o, v, r, .succ hu p, hd, hr, q, by omega⟩
      · exact .inr ⟨0, t, o, _, n, .zero t, hdone, hret, rest, by omega⟩

theorem StepsN.done_unique {img : Image KernelData} :
    ∀ {k n : Nat} {t u u' : Thread KernelData} {o o' : CFG.Output Value KernelData Reg.count},
      StepsN img k t u → u.step img = .done o → StepsN img n t u' → u'.step img = .done o' →
        o = o' := by
  intro k
  induction k with
  | zero =>
    intro n t u u' o o' p hd q hd'
    cases p
    cases q with
    | zero => exact Thread.Outcome.done.inj (hd.symm.trans hd')
    | succ step _ => exact nomatch hd.symm.trans step
  | succ k ih =>
    intro n t u u' o o' p hd q hd'
    cases p with
    | succ step rest =>
      cases q with
      | zero => exact nomatch hd'.symm.trans step
      | succ step' rest' =>
        cases Thread.Outcome.next.inj (step.symm.trans step')
        exact ih rest hd rest' hd'

theorem PrefixBound.mono {img : Image KernelData} {t : Thread KernelData} {a b : Nat}
    (h : PrefixBound img t a) (hab : a ≤ b) : PrefixBound img t b :=
  fun n u p => Nat.le_trans (h n u p) hab

theorem PrefixBound.of_steps {img : Image KernelData} {a b : Thread KernelData} {n cap : Nat}
    (path : StepsN img n a b) (tail : PrefixBound img b cap) : PrefixBound img a (n + cap) := by
  induction path with
  | zero => simpa using tail
  | succ step _ ih =>
    intro k v p
    cases p with
    | zero => omega
    | succ hs rest =>
      cases Thread.Outcome.next.inj (hs.symm.trans step)
      have := ih tail _ _ rest
      omega

theorem PureCallBound.of_prefixBound {img : Image KernelData} {f : Sym} {S : FnSpec KernelData}
    {bound : S.Ctx → Nat}
    (h : ∀ c args m, S.pre c args m → ∀ t, Thread.enterFn img f args m [] = some t →
      PrefixBound img t (bound c)) :
    PureCallBound img f S bound := h

theorem PureCallBound.call {img : Image KernelData} {g : Sym} {S : FnSpec KernelData}
    {bound : S.Ctx → Nat} (hs : Satisfies img g S) (hb : PureCallBound img g S bound)
    {c : S.Ctx} {args : CFG.Values Value Reg.count} {m : KernelData}
    {s : List (Frame KernelData)} {t : Thread KernelData} (hp : S.pre c args m)
    (he : Thread.enterFn img g args m s = some t) {tail : Nat}
    (ret : ∀ o, S.post c o → ∀ v, Thread.ret img s o = .next v → PrefixBound img v tail) :
    PrefixBound img t (bound c + 1 + tail) := by
  have he₀ : Thread.enterFn img g args m [] = some (t.withStack []) := by
    rw [Thread.enterFn_stack (stack := s) [], he]
    rfl
  have ht : (t.withStack []).withStack ((t.withStack []).stack ++ s) = t := by
    rw [Thread.withStack_withStack, Thread.withStack_stack, List.nil_append,
      ← Thread.enterFn_stack_eq he, Thread.withStack_self]
  obtain ⟨o₀, post₀, k₀, u₀, path₀, done₀⟩ := hs.steps hp he₀
  intro n w p
  rw [← ht] at p
  rcases StepsN.under_cases p with ⟨u, q, -⟩ | ⟨k, u, o, v, r, q, hdone, hret, rest, rfl⟩
  · have := hb c args m hp _ he₀ n u q
    omega
  · have hk := hb c args m hp _ he₀ k u q
    have same := StepsN.done_unique q hdone path₀ done₀
    subst same
    have := ret o post₀ v hret r w rest
    omega

end LinuxUserProofs.VM
