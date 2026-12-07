import LinuxUserProofs.VM.PureCallBound

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine

variable {img : Image KernelData} {K : Knows} {α : Type}

variable {L : Lifting img K} {tid : Tid} {obs : KernelState → Decision → List α}
  {Q R : List α → Thread KernelData → Prop} {n b : Nat} {acc : List α} {t u : Thread KernelData}

private theorem CallsStep.map {I J : Nat → List α → Thread KernelData → Prop}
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

theorem CallsSegment.mono (h : CallsSegment L tid obs Q n acc t) {m : Nat} (hbound : n ≤ m) :
    CallsSegment L tid obs Q m acc t := by
  obtain ⟨I, progress, stable, hi⟩ := h
  let d := m - n
  let J := fun k a v => ∃ r, k = r + d ∧ I r a v
  refine ⟨J, ?_, ?_, n, by dsimp [d]; omega, hi⟩
  · rintro _ a v ⟨r, rfl, hr⟩
    have hnext : CallsStep L tid obs Q I r a v := progress r a v hr
    exact hnext.map d (fun hq => .inl hq) fun k a v hk => ⟨k, rfl, hk⟩
  · rintro loc _ a v file opened state deadline time ⟨r, rfl, hr⟩ hf ht hs
    exact ⟨r, rfl, stable loc r a v file opened state deadline time hr hf ht hs⟩

private theorem CallsSegment.next (h : CallsSegment L tid obs Q n acc t) :
    CallsStep L tid obs Q (CallsSegment L tid obs Q) n acc t := by
  obtain ⟨I, progress, stable, hi⟩ := h
  have hnext : CallsStep L tid obs Q I n acc t := progress n acc t hi
  exact hnext.map 0 (fun hq => .inl hq) fun _ _ _ hk => ⟨I, progress, stable, hk⟩

private theorem CallsSegment.expired (loc : ExpiryLocalImage img) :
    CallsExpiryKept (CallsSegment L tid obs Q) := by
  rintro n a v file opened state deadline time ⟨I, progress, stable, hi⟩ hf ht hs
  exact ⟨I, progress, stable, stable loc n a v file opened state deadline time hi hf ht hs⟩

private theorem CallsSegment.extend (I : Nat → List α → Thread KernelData → Prop)
    (start : I n acc t) (stable : ExpiryLocalImage img → CallsExpiryKept I)
    (progress : ∀ k a v, I k a v → CallsStep L tid obs Q
      (fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u) k a v) :
    CallsSegment L tid obs Q n acc t := by
  refine ⟨fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u, ?_, ?_, .inl start⟩
  · rintro k a v (hi | h)
    · exact progress k a v hi
    · exact h.next.map (J := fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u) 0
        (fun hq => .inl hq) fun _ _ _ hk => .inr hk
  · rintro loc k a v file opened state deadline time (hi | h) hf ht hs
    · exact .inl (stable loc k a v file opened state deadline time hi hf ht hs)
    · exact .inr (CallsSegment.expired loc k a v file opened state deadline time h hf ht hs)

theorem CallsSegment.thenNext (h : CallsSegment L tid obs Q n acc t)
    (tail : ∀ a v, Q a v → CallsStep L tid obs R (CallsSegment L tid obs R) b a v) :
    CallsSegment L tid obs R (n + b) acc t := by
  obtain ⟨I, progress, stable, hi⟩ := h
  let First := fun k a v => ∃ r, k = r + b ∧ I r a v
  apply CallsSegment.extend First ⟨n, rfl, hi⟩
  · rintro loc _ a v file opened state deadline time ⟨r, rfl, hr⟩ hf ht hs
    exact ⟨r, rfl, stable loc r a v file opened state deadline time hr hf ht hs⟩
  · rintro _ a v ⟨r, rfl, hr⟩
    have first : CallsStep L tid obs Q I r a v := progress r a v hr
    apply first.map b _ (fun k _ _ hk => .inl ⟨k, rfl, hk⟩)
    intro hq
    rw [Nat.add_comm r b]
    exact (tail a v hq).map r (fun hR => .inl hR) fun _ _ _ hseg =>
      .inr (hseg.mono (Nat.le_add_right _ _))

theorem CallsInvariant.bind (h : CallsSegment L tid obs Q n acc t)
    (tail : ∀ a v, Q a v → CallsSegment L tid obs R b a v) :
    CallsSegment L tid obs R (n + b) acc t := by
  exact h.thenNext fun a v hq => (tail a v hq).next

theorem CallsInvariant.steps (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (hs : StepsN img n t u) (tail : CallsSegment L tid obs Q b acc u) :
    CallsSegment L tid obs Q (n + b) acc t := by
  let Prefix := fun k a (v : Thread KernelData) =>
    (ExpiryLocalImage img → ExpiryLocal img.code v.cursor.body) ∧
      ∃ r w, k = r + b ∧ StepsN img r v w ∧ CallsSegment L tid obs Q b a w
  apply CallsSegment.extend Prefix ⟨locality, n, u, rfl, hs, tail⟩
  · rintro loc k a v file opened state deadline time ⟨hl, r, w, hk, path, hw⟩ hf ht hs
    have moved := stepsN_expiredKernel loc (hl loc) path file state deadline time
    refine ⟨hl, r, _, hk, moved.1, CallsSegment.expired loc b a w file opened state deadline time hw ?_ ht hs⟩
    rw [moved.2.2]
    exact hf
  · rintro _ a v ⟨hl, r, w, rfl, path, hw⟩
    cases path with
    | zero =>
      rw [Nat.zero_add]
      exact hw.next.map 0 (fun hq => .inl hq) fun _ _ _ h => .inr h
    | @succ r v mid w step rest =>
      refine .inr (.inl ⟨r + b, mid, by omega, step, .inl ⟨?_, r, w, rfl, rest, hw⟩⟩)
      intro loc
      exact (thread_step_expiredKernel loc (hl loc) step 0 {} ⟨.monotonic, 0⟩ default).2.1

private theorem step_append_done {o : CFG.Output Value KernelData Reg.count}
    (h : u.step img = .done o) (s : List (Frame KernelData)) :
    (u.withStack (u.stack ++ s)).step img = Thread.ret img s o := by
  obtain ⟨F, hf⟩ := Thread.step_func h (by simp)
  by_cases hinside : u.index + 1 < (F.counts u.label).length
  · rw [Thread.step_inside hf hinside] at h
    split at h <;> contradiction
  · rw [Thread.step_last hf hinside] at h
    obtain ⟨hs, hout⟩ := Thread.transfer_eq_done h
    rw [Thread.step_last (t := u.withStack _) hf hinside, Thread.withStack_cursor, hout,
      Thread.transfer_returned, Thread.withStack_stack, hs, List.nil_append]

theorem CallsInvariant.of_satisfies {f : Sym} {S : FnSpec KernelData} {bound : S.Ctx → Nat}
    (hf : Satisfies img f S) (hb : PureCallBound img f S bound) {c args m s}
    (hp : S.pre c args m) (he : Thread.enterFn img f args m s = some t)
    (tail : ∀ o, S.post c o → ∃ v, Thread.ret img s o = .next v ∧ CallsSegment L tid obs Q b acc v) :
    CallsSegment L tid obs Q (bound c + 1 + b) acc t := by
  have he₀ : Thread.enterFn img f args m [] = some (t.withStack []) := by
    rw [Thread.enterFn_stack (stack := s) [], he]
    rfl
  obtain ⟨o, post, k, u, path, hout⟩ := hf.steps hp he₀
  obtain ⟨hk, hentry, under⟩ := hb.under hp he₀ path s
  rw [he] at hentry
  rw [← Option.some.inj hentry] at under
  obtain ⟨v, hret, hv⟩ := tail o post
  have step := (step_append_done hout s).trans hret
  have full := under.trans (.succ step (.zero v))
  exact (CallsInvariant.steps (fun loc => loc.enterFn he) full hv).mono (by omega)

theorem CallsInvariant.syscallSite (At : List α → Thread KernelData → Prop)
    (stable : ExpiryLocalImage img → CallsExpiryKept (fun _ => At)) (atSite : At acc t)
    (site : ∀ a u, At a u →
      ∃ (args : CFG.Values Value Reg.count) (m : KernelData) (f : Sym) (F : Func KernelData)
        (site cont : Nat) (s : List (Frame KernelData)) (P : KernelData → Prop),
        ExpiryKeeps P ∧ u.step img = .kernel args m (.block f site cont s) ∧
        SysCall img f F site cont ∧ P u.cursor.store ∧
        (∀ y regs k, CallAt L tid args F f site cont s P y regs k → ReplyEvery K tid y) ∧
        ∀ y regs k answers z v, CallAt L tid args F f site cont s P y regs k →
          (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid v →
          CallsSegment L tid obs Q b (a ++ obs y.machine (.reply answers)) v) :
    CallsSegment L tid obs Q (b + 2) acc t := by
  let Site := fun k a u => k = b + 2 ∧ At a u
  apply CallsSegment.extend Site ⟨rfl, atSite⟩
  · rintro loc _ a u file opened state deadline time ⟨rfl, hu⟩ hf ht hs
    exact ⟨rfl, stable loc 0 a u file opened state deadline time hu hf ht hs⟩
  · rintro _ a u ⟨rfl, hu⟩
    obtain ⟨args, m, f, F, site, cont, s, P, hkeep, step, hsite, hp, every, tail⟩ := site a u hu
    exact .inr (.inr ⟨b, args, m, f, F, site, cont, s, P, rfl, hkeep, step, hsite, hp, every,
      fun y regs k answers z v hc hz hv => .inr (tail y regs k answers z v hc hz hv)⟩)

theorem CallsInvariant.inlineSyscall {f : Sym} {F : Func KernelData} {site cont : Nat}
    (hsite : SysCall img f F site cont) (Raw : CFG.Values Value Reg.count → Prop)
    (enter : ∀ k, TimersExpired t.cursor.store k → ∃ raw, Raw raw ∧
      (t.withStore k).step img = .kernel raw k (.block f site cont t.stack))
    (pending : ∀ raw, Raw raw → ∀ y regs k,
      CallAt L tid raw F f site cont t.stack (TimersExpired t.cursor.store) y regs k →
        ReplyEvery K tid y ∧ ∀ answers z v,
          (linuxUserVM img K).step y (.reply answers) = .next z [] → Running z tid v →
          CallsSegment L tid obs Q b (acc ++ obs y.machine (.reply answers)) v) :
    CallsSegment L tid obs Q (b + 2) acc t := by
  let At := fun a u => a = acc ∧ ∃ k, TimersExpired t.cursor.store k ∧ u = t.withStore k
  apply CallsInvariant.syscallSite (t := t) At _ ⟨rfl, _, .refl _, by cases t; rfl⟩
  · rintro a _ ⟨rfl, k, hist, rfl⟩
    obtain ⟨raw, hraw, step⟩ := enter k hist
    refine ⟨raw, k, f, F, site, cont, t.stack, TimersExpired t.cursor.store,
      ?_, step, hsite, hist, ?_, ?_⟩
    · intro k file opened state deadline time hf ht hs earlier
      exact earlier.appendExpiry time hf ht hs
    · exact fun y regs k atCall => (pending raw hraw y regs k atCall).1
    · exact fun y regs k answers z v atCall => (pending raw hraw y regs k atCall).2 answers z v
  · rintro loc n a u file opened state deadline time ⟨ha, k, hist, rfl⟩ hf ht hs
    exact ⟨ha, _, hist.appendExpiry time hf ht hs, rfl⟩

theorem SatisfiesCalls.call_cont {g : Sym} {S : CallsSpec} (hg : SatisfiesCalls img g S)
    {c args m limit cont guard} (hc : S.size c ≤ limit) (hp : S.pre c args m)
    (current : m.current = some tid) (alone : TaskAlone m tid)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (call : t.step img = .ofOption
      (Thread.enterFn img g args m (.call t.fn cont guard :: t.stack)))
    (ret : ∀ o rs, S.post c o rs → ∃ v, Thread.ret img (.call t.fn cont guard :: t.stack) o = .next v ∧
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) v)
    (stop : ∀ v rs, (ExitThread img tid (fun _ _ => True) v ∨ HltThread img tid (fun _ => True) v) →
      S.exit c tid v rs → CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) v) :
    CallsSegment L tid obs Q (1 + callsBudget img g S limit + 1 + b) acc t := by
  obtain ⟨u, entry, runs⟩ := hg.budget limit c args m hc hp (.call t.fn cont guard :: t.stack)
  rw [entry] at call
  have callee : CallsSegment L tid obs (CallsEnd img S c (.call t.fn cont guard :: t.stack)
      tid obs acc) (callsBudget img g S limit) acc u := runs K L tid current alone α obs acc
  have handoff : ∀ a v, CallsEnd img S c (.call t.fn cont guard :: t.stack) tid obs acc a v →
      CallsStep L tid obs Q (CallsSegment L tid obs Q) (b + 1) a v := by
    intro a v hend
    rcases hend.returnOrStop with ⟨o, rs, returns, post, rfl⟩ | ⟨endpoint, rs, he, rfl⟩
    · obtain ⟨w, hret, next⟩ := ret o rs post
      exact .step (returns.step.trans hret) next
    · exact ((stop v rs endpoint he).mono (Nat.le_succ b)).next
  have called := callee.thenNext handoff
  have path : StepsN img 1 t u := .succ call (.zero u)
  simpa only [Nat.add_assoc, Nat.add_comm b 1] using CallsInvariant.steps locality path called

end LinuxUserProofs.VM
