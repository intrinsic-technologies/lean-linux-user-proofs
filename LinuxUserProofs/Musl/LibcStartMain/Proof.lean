import LinuxUserProofs.Musl.LibcStartMain
import LinuxUserProofs.Musl.InitLibc.Unmapped

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated

namespace LibcStartMainProof

variable {img : Image KernelData} {π : Placement}

section Compose

variable {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α} {Q R : List α → Thread KernelData → Prop}
  {n b : Nat} {acc : List α} {t u : Thread KernelData}

theorem segment_imp (h : CallsSegment L tid obs Q n acc t) (f : ∀ a v, Q a v → R a v) :
    CallsSegment L tid obs R n acc t := by
  obtain ⟨I, progress, stable, hi⟩ := h
  refine ⟨I, fun k a v hk => ?_, stable, hi⟩
  rcases progress k a v hk with hq | hs | hc
  · exact .inl (f _ _ hq)
  · exact .inr (.inl hs)
  · exact .inr (.inr hc)

private theorem step_map {I J : Nat → List α → Thread KernelData → Prop}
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

private theorem segment_next (h : CallsSegment L tid obs Q n acc t) :
    CallsStep L tid obs Q (CallsSegment L tid obs Q) n acc t := by
  obtain ⟨I, progress, stable, hi⟩ := h
  have hnext : CallsStep L tid obs Q I n acc t := progress n acc t hi
  exact step_map hnext 0 (fun hq => .inl hq) fun _ _ _ hk => ⟨I, progress, stable, hk⟩

private theorem segment_expired (loc : ExpiryLocalImage img) :
    CallsExpiryKept (CallsSegment L tid obs Q) := by
  rintro n a v file opened state deadline time ⟨I, progress, stable, hi⟩ hf ht hs
  exact ⟨I, progress, stable, stable loc n a v file opened state deadline time hi hf ht hs⟩

private theorem segment_extend (I : Nat → List α → Thread KernelData → Prop)
    (start : I n acc t) (stable : ExpiryLocalImage img → CallsExpiryKept I)
    (progress : ∀ k a v, I k a v → CallsStep L tid obs Q
      (fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u) k a v) :
    CallsSegment L tid obs Q n acc t := by
  refine ⟨fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u, ?_, ?_, .inl start⟩
  · rintro k a v (hi | h)
    · exact progress k a v hi
    · exact step_map (J := fun r a u => I r a u ∨ CallsSegment L tid obs Q r a u)
        (segment_next h) 0 (fun hq => .inl hq) fun _ _ _ hk => .inr hk
  · rintro loc k a v file opened state deadline time (hi | h) hf ht hs
    · exact .inl (stable loc k a v file opened state deadline time hi hf ht hs)
    · exact .inr (segment_expired loc k a v file opened state deadline time h hf ht hs)

private theorem segment_thenNext (h : CallsSegment L tid obs Q n acc t)
    (tail : ∀ a v, Q a v → CallsStep L tid obs R (CallsSegment L tid obs R) b a v) :
    CallsSegment L tid obs R (n + b) acc t := by
  obtain ⟨I, progress, stable, hi⟩ := h
  let First := fun k a v => ∃ r, k = r + b ∧ I r a v
  apply segment_extend First ⟨n, rfl, hi⟩
  · rintro loc _ a v file opened state deadline time ⟨r, rfl, hr⟩ hf ht hs
    exact ⟨r, rfl, stable loc r a v file opened state deadline time hr hf ht hs⟩
  · rintro _ a v ⟨r, rfl, hr⟩
    have first : CallsStep L tid obs Q I r a v := progress r a v hr
    apply step_map first b _ (fun k _ _ hk => .inl ⟨k, rfl, hk⟩)
    intro hq
    rw [Nat.add_comm r b]
    exact step_map (tail a v hq) r (fun hR => .inl hR) fun _ _ _ hseg =>
      .inr (hseg.mono (Nat.le_add_right _ _))

theorem call_stop {g : Sym} {S : CallsSpec} (hg : SatisfiesCalls img g S)
    {c args m limit cont guard} (hc : S.size c ≤ limit) (hp : S.pre c args m)
    (current : m.current = some tid) (alone : TaskAlone m tid)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (call : t.step img = .ofOption
      (Thread.enterFn img g args m (.call t.fn cont guard :: t.stack)))
    (ret : ∀ o rs, S.post c o rs → ∃ v, Thread.ret img (.call t.fn cont guard :: t.stack) o = .next v ∧
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) v)
    (stop : ∀ v rs, (ExitThread img tid (fun _ _ => True) v ∨ HltThread img tid (fun _ => True) v) →
      S.exit c tid v rs → Q (acc ++ callsObserved obs rs) v) :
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
      exact .inr (.inl ⟨b, w, rfl, returns.step.trans hret, next⟩)
    · exact .inl (stop v rs endpoint he)
  have called := segment_thenNext callee handoff
  have path : StepsN img 1 t u := .succ call (.zero u)
  simpa only [Nat.add_assoc, Nat.add_comm b 1] using CallsInvariant.steps locality path called

theorem tail_stop {g : Sym} {S : CallsSpec} (hg : SatisfiesCalls img g S)
    {c args m limit} (hc : S.size c ≤ limit) (hp : S.pre c args m)
    (current : m.current = some tid) (alone : TaskAlone m tid)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (jump : t.step img = .ofOption (Thread.enterFn img g args m t.stack))
    (done : ∀ a v, CallsEnd img S c t.stack tid obs acc a v → Q a v) :
    CallsSegment L tid obs Q (1 + callsBudget img g S limit) acc t := by
  obtain ⟨u, entry, runs⟩ := hg.budget limit c args m hc hp t.stack
  rw [entry] at jump
  have callee : CallsSegment L tid obs (CallsEnd img S c t.stack tid obs acc)
      (callsBudget img g S limit) acc u := runs K L tid current alone α obs acc
  exact CallsInvariant.steps locality (.succ jump (.zero u)) (segment_imp callee done)

end Compose

private theorem writes_current (s : KernelState) (writes : List Write) :
    (applyWrites s writes).external.current = s.external.current := by
  induction writes generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih]
    rcases w with @⟨n, op, v⟩
    cases op <;> first | rfl | skip
    rename_i a
    obtain ⟨b, e⟩ := memStore_kernel_eq s.external a v
    show (memStore s.external a v).current = _
    rw [e]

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

theorem initLibc_current {s : InitLibcSyms}
    (h : SatisfiesCalls img "__init_libc" (initLibcSpec img s)) :
    SatisfiesCalls img "__init_libc" ((initLibcSpec img s).withReturnStore
      fun c k => k.current = c.mem.current) := by
  refine h.withReturnStore (fun c k => k.current = c.mem.current) _ (fun _ _ hk => hk)
    (fun _ => True) ?entry (fun c => opsKeep_current _ _) ?expiry (fun _ _ _ _ _ _ => trivial) ?reply
  case entry =>
    rintro c args k ⟨-, rfl, -⟩
    rfl
  case expiry =>
    intro c k file opened state deadline time _ _ _ hk
    simpa only [expiredKernel_current] using hk
  case reply =>
    intro c K L tid args F sym site cont stack P y regs k answers z u atCall step running _ hk
    have agrees := Agrees.reply atCall.agrees step
    obtain ⟨task, ctx, -, -, -, -, -, store, -⟩ := agrees.tasks tid (.user u) running.position
    rw [store, running.current, ← hk, ← atCall.phase.current, atCall.pending.current]

abbrev mainAt (b : Nat) (body : Body KernelData) (v : CFG.Values Value Reg.count) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__libc_start_main", b, 0, ⟨v, body, m⟩, s⟩

def pushed {ε : Type} (c : LibcStartMainCall ε) : KernelData :=
  memStore (memStore (memStore c.mem (c.rsp - 8) (c.args[12].get 64)) (c.rsp - 16) (c.args[5].get 64))
    (c.rsp - 24) (c.args[3].get 64)

def atCall {ε : Type} (c : LibcStartMainCall ε) (π : Placement) : KernelData :=
  memStore (pushed c) (c.rsp - 32) (π.pc Fn.__libc_start_main.code 10)

theorem ret_low (hplaced : Fn.__libc_start_main.code.Placed π img.code)
    (hlow : ∀ x ∈ img.code, x.1.toNat < Memory.userLimit) :
    (π.pc Fn.__libc_start_main.code 10).toNat < Memory.userLimit := by
  simpa using hlow _ (hplaced.instr_bytes (j := 10) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))

theorem argc_low (v : Value) : BitVec.signExtend 64 (BitVec.setWidth 32 (v.get 64)) =
    (v.get 32).signExtend 64 := by
  have : (v.get 64).setWidth 32 = v.get 32 := BitVec.setWidth_setWidth_of_le v.bits (by decide)
  rw [this]

section Block0

variable {E : VM.CallsSpec} {c : LibcStartMainCall E.Ctx}

theorem atCall_kept {ε : Type} {c : LibcStartMainCall ε} : KeptApart c.mem (atCall c π) c.writes := by
  have k := (((KeptApart.store c.mem (c.rsp - 8) (c.args[12].get 64)).trans
    (KeptApart.store _ (c.rsp - 16) (c.args[5].get 64))).trans
    (KeptApart.store _ (c.rsp - 24) (c.args[3].get 64))).trans
    (KeptApart.store (pushed c) (c.rsp - 32) (π.pc Fn.__libc_start_main.code 10))
  exact k.mono (by intro x hx; simpa [LibcStartMainCall.writes, LibcStartMainCall.pushes] using hx)

theorem block0 (hF : img.func "__libc_start_main" = some (Fn.__libc_start_main.ir π))
    (hplaced : Fn.__libc_start_main.code.Placed π img.code)
    {libcOk libcPost libcRun frame}
    (ok : LibcStartMainOk img img.code (LibcStartMainSyms.of π) E c libcOk libcPost libcRun frame)
    (stack : List (Frame KernelData)) :
    ∃ args, (mainAt 0 (Fn.__libc_start_main.b0 π) c.args c.mem stack).blockStep img =
        .ofOption (Thread.enterFn img "__init_libc" args (atCall c π)
          (.call "__libc_start_main" 1 (some ⟨64, π.pc Fn.__libc_start_main.code 10⟩) :: stack)) ∧
      c.AtInitLibc args (atCall c π) := by
  have w := fun x hx => (ok.written x hx).2
  have k1 := KeptApart.store c.mem (c.rsp - 8) (c.args[12].get 64)
  have k2 := k1.trans (KeptApart.store _ (c.rsp - 16) (c.args[5].get 64))
  have k3 := k2.trans (KeptApart.store _ (c.rsp - 24) (c.args[3].get 64))
  have h1 : Writable img.code c.mem (Value.get 64 c.args[4] - 8) 8 := w (c.rsp - 8, 8) (by simp [LibcStartMainCall.writes, LibcStartMainCall.pushes])
  have h2 : Writable img.code (memStore c.mem (Value.get 64 c.args[4] - 8) (Value.get 64 c.args[12]))
      (Value.get 64 c.args[4] - 16) 8 :=
    k1.writable (w (c.rsp - 16, 8) (by simp [LibcStartMainCall.writes, LibcStartMainCall.pushes]))
  have h3 : Writable img.code (memStore (memStore c.mem (Value.get 64 c.args[4] - 8) (Value.get 64 c.args[12]))
      (Value.get 64 c.args[4] - 16) (Value.get 64 c.args[5])) (Value.get 64 c.args[4] - 24) 8 :=
    k2.writable (w (c.rsp - 24, 8) (by simp [LibcStartMainCall.writes, LibcStartMainCall.pushes]))
  have h4' : Readable (pushed c) c.argv 8 :=
    k3.readable (ok.argv.1.sub (Nat.le_refl _) (by omega))
  have h4 : Readable (pushed c) (Value.get 64 c.args[2]) 8 := h4'
  have h5 : Writable img.code (pushed c) (Value.get 64 c.args[4] - 32) 8 :=
    k3.writable (w (c.rsp - 32, 8) (by simp [LibcStartMainCall.writes, LibcStartMainCall.pushes]))
  have kc : KeptApart c.mem (atCall c π) c.writes := atCall_kept
  refine ⟨?args, ?step, ?atLibc⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__libc_start_main.b0_eval]
    dsimp only
    simp only [pushed] at h4 h5
    simp only [h1, h2, h3, h4, h5, ↓reduceIte]
    rfl
  case atLibc =>
    refine ⟨?_, ?_, ?_, rfl, ok.df, rfl, ?_, rfl, ?_, ?_, ?_, kc.afterTimers⟩
    · exact (((UnmappedKept.store c.mem (c.rsp - 8) (c.args[12].get 64)).trans
        (UnmappedKept.store _ (c.rsp - 16) (c.args[5].get 64))).trans
        (UnmappedKept.store _ (c.rsp - 24) (c.args[3].get 64))).trans
        (UnmappedKept.store (pushed c) (c.rsp - 32) (π.pc Fn.__libc_start_main.code 10))
    · show (⟨64, _⟩ : Value) = ⟨64, c.argv + 8 * c.argc.signExtend 64 + 8⟩
      rw [argc_low]
      congr 1
      show c.argv + (c.argc.signExtend 64) <<< 3 + 8 = _
      congr 1
      congr 1
      generalize c.argc.signExtend 64 = x
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
      rfl
    · show (⟨64, memLoad (pushed c) (c.args[2].get 64) 64⟩ : Value) = _
      rw [show memLoad (pushed c) (c.args[2].get 64) 64 = memLoad c.mem c.argv 64 from
        ok.argv_after_pushes]
    · show (⟨64, _⟩ : Value) = _
      rw [argc_low]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact kc.readable (ok.written (c.rsp - 32, 8) (by simp [LibcStartMainCall.writes])).1
    · rw [atCall, memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ h5]
      exact ret_low hplaced ok.codeLow

end Block0

theorem saved_kept {E : VM.CallsSpec} {s : LibcStartMainSyms} {c : LibcStartMainCall E.Ctx}
    {args : CFG.Values Value Reg.count} {m : KernelData} {o rs}
    (ok : LibcStartMainOk img img.code s E c) (at' : c.AtInitLibc args m)
    (post : (initLibcSpec img s.libc).post (c.initLibcCall args m) o rs) :
    Memory.space o.store = Memory.space m ∧
      ∀ a ∈ c.savedWords, a.toNat + 8 ≤ Memory.userLimit → memLoad o.store a 64 = memLoad m a 64 := by
  exact (ok.savedApart args m at').preserved post

section Block1

variable {E : VM.CallsSpec} {s : LibcStartMainSyms} {c : LibcStartMainCall E.Ctx}

theorem pushed_words {libcOk libcPost libcRun frame}
    (ok : LibcStartMainOk img img.code s E c libcOk libcPost libcRun frame) :
    memLoad (atCall c π) (c.rsp - 24) 64 = c.args[3].get 64 ∧
      memLoad (atCall c π) (c.rsp - 16) 64 = c.args[5].get 64 ∧
      memLoad (atCall c π) (c.rsp - 8) 64 = c.args[12].get 64 := by
  have hp := ok.stackApart
  simp only [LibcStartMainCall.writes, LibcStartMainCall.pushes, List.cons_append, List.nil_append,
    List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hp
  obtain ⟨⟨a12, a13, a14⟩, ⟨a23, a24⟩, a34⟩ := hp
  have w := fun x hx => (ok.written x hx).2
  have w1 : Writable img.code c.mem (c.rsp - 8) 8 := w (c.rsp - 8, 8) (by simp [LibcStartMainCall.writes, LibcStartMainCall.pushes])
  have w2 : Writable img.code c.mem (c.rsp - 16) 8 := w (c.rsp - 16, 8) (by simp [LibcStartMainCall.writes, LibcStartMainCall.pushes])
  have w3 : Writable img.code c.mem (c.rsp - 24) 8 := w (c.rsp - 24, 8) (by simp [LibcStartMainCall.writes, LibcStartMainCall.pushes])
  let m1 := memStore c.mem (c.rsp - 8) (c.args[12].get 64)
  let m2 := memStore m1 (c.rsp - 16) (c.args[5].get 64)
  have s1 : Memory.space m1 = Memory.space c.mem := space_memStore ..
  have s2 : Memory.space m2 = Memory.space c.mem := (space_memStore ..).trans s1
  have s3 : Memory.space (pushed c) = Memory.space c.mem := (space_memStore ..).trans s2
  have keep {m : KernelData} {p q : BitVec 64} (v : BitVec 64) (sp : Memory.space m = Memory.space c.mem)
      (ap : Apart c.mem p 8 q 8) (low : p.toNat + 8 ≤ Memory.userLimit) :
      memLoad (memStore m q v) p 64 = memLoad m p 64 :=
    (KeptApart.store m q v).2 p low (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact Apart.of_space sp ap)
  have own {m : KernelData} {p : BitVec 64} (v : BitVec 64) (sp : Memory.space m = Memory.space c.mem)
      (hw : Writable img.code c.mem p 8) : memLoad (memStore m p v) p 64 = v :=
    memLoad_memStore_kernel img.code _ _ (by decide) (by decide) _ (by
      exact ⟨hw.1, Accessible.of_space sp hw.2.1, fun x hx => Apart.of_space sp (hw.2.2 x hx)⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [atCall, keep _ s3 a34.1 w3.1, pushed, own _ s2 w3]
  · rw [atCall, keep _ s3 a24 w2.1, pushed, keep _ s2 a23 w2.1, own _ s1 w2]
  · rw [atCall, keep _ s3 a14 w1.1, pushed, keep _ s2 a13 w1.1, keep _ s1 a12 w1.1,
      own _ rfl w1]

theorem stage2_addr (hplaced : Fn.__libc_start_main.code.Placed π img.code) :
    π.pc Fn.__libc_start_main.code 13 + 7 + BitVec.signExtend 64 (π.rel32 Fn.__libc_start_main.code 1) =
      π.sym "libc_start_main_stage2" :=
  hplaced.pcrel_eq_sym (r := 1) (rl := ⟨0x28, .pc32, "libc_start_main_stage2", -4⟩) rfl (.inl rfl)
    (by decide)

theorem block1 {ε : Type} {c : LibcStartMainCall ε} (hF : img.func "__libc_start_main" = some (Fn.__libc_start_main.ir π))
    (hplaced : Fn.__libc_start_main.code.Placed π img.code)
    (linked : libcStartMainEnv.Linked π img.code) {v : CFG.Values Value Reg.count} {m : KernelData}
    (stack : List (Frame KernelData)) (r4 : v[4] = ⟨64, c.rsp - 24⟩)
    (rd : ∀ a ∈ c.savedWords, Readable m a 8) (l3 : memLoad m (c.rsp - 24) 64 = c.args[3].get 64)
    (l5 : memLoad m (c.rsp - 16) 64 = c.args[5].get 64)
    (l12 : memLoad m (c.rsp - 8) 64 = c.args[12].get 64) :
    ∃ args, (mainAt 1 (Fn.__libc_start_main.b1 π) v m stack).blockStep img =
        .ofOption (Thread.enterFn img "libc_start_main_stage2" args m stack) ∧
      args[4] = ⟨64, c.rsp⟩ ∧ args[7] = ⟨64, v[12].get 64⟩ ∧
      args[6] = ⟨64, ((v[5].get 64).setWidth 32).setWidth 64⟩ ∧ args[2] = ⟨64, v[3].get 64⟩ ∧
      args[3] = ⟨64, c.args[3].get 64⟩ ∧ args[5] = ⟨64, c.args[5].get 64⟩ ∧
      args[12] = ⟨64, c.args[12].get 64⟩ ∧
      VM.RegistersPreserved [13, 14, 15, 22, 39, 50, 51, 53] v args := by
  have g4 : v[4].get 64 = c.rsp - 24 := by rw [r4]; rfl
  have e8 : c.rsp - 24 + 8 = c.rsp - 16 := by bv_omega
  have e16 : c.rsp - 24 + 16 = c.rsp - 8 := by bv_omega
  have e24 : c.rsp - 24 + 24 = c.rsp := by bv_omega
  have q1 : Readable m (c.rsp - 24) 8 := rd _ (by simp [LibcStartMainCall.savedWords])
  have q2 : Readable m (c.rsp - 16) 8 := rd _ (by simp [LibcStartMainCall.savedWords])
  have q3 : Readable m (c.rsp - 8) 8 := rd _ (by simp [LibcStartMainCall.savedWords])
  have below : (π.sym "libc_start_main_stage2").toNat < Memory.userLimit := by
    have := linked.1
    simp only [VmEnvironmentFragment.CalleesBelow, libcStartMainEnv, List.map, AllOf] at this
    unfold Memory.userLimit
    omega
  refine ⟨?args, ?step, ?r4, ?r7, ?r6, ?r2, ?r3, ?r5, ?r12, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__libc_start_main.b1_eval]
    simp only [g4, e8, e16, q1, q2, q3, stage2_addr hplaced, below, and_self, ↓reduceIte]
    rfl
  case r7 => rfl
  case r6 => rfl
  case r2 => rfl
  case r4 => show (⟨64, c.rsp - 24 + 24⟩ : Value) = _; rw [e24]
  case r3 => show (⟨64, memLoad m (c.rsp - 24) 64⟩ : Value) = _; rw [l3]
  case r5 => show (⟨64, memLoad m (c.rsp - 16) 64⟩ : Value) = _; rw [l5]
  case r12 => show (⟨64, memLoad m (c.rsp - 8) 64⟩ : Value) = _; rw [l12]
  case keep =>
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Block1

theorem setWidth_signExtend (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [show i < 64 by omega, hi]

section Return

variable {E : VM.CallsSpec} {c : LibcStartMainCall E.Ctx}

theorem atCall_ret {libcOk libcPost libcRun frame}
    (ok : LibcStartMainOk img img.code (LibcStartMainSyms.of π) E c libcOk libcPost libcRun frame) :
    memLoad (atCall c π) (c.rsp - 32) 64 = π.pc Fn.__libc_start_main.code 10 := by
  have k3 := ((KeptApart.store c.mem (c.rsp - 8) (c.args[12].get 64)).trans
    (KeptApart.store _ (c.rsp - 16) (c.args[5].get 64))).trans
    (KeptApart.store _ (c.rsp - 24) (c.args[3].get 64))
  exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _
    (k3.writable (ok.written (c.rsp - 32, 8) (by simp [LibcStartMainCall.writes])).2)

theorem atCall_current {ε : Type} {c : LibcStartMainCall ε} : (atCall c π).current = c.mem.current := by
  obtain ⟨b, e⟩ := (atCall_kept (c := c) (π := π)).1
  rw [e]

theorem atStage2_of_returned {libcOk libcPost libcRun frame tlsPost} {args a2 : CFG.Values Value Reg.count} {o rs} {tid : Tid}
    (ok : LibcStartMainOk img img.code (LibcStartMainSyms.of π) E c libcOk libcPost libcRun frame)
    (at0 : c.AtInitLibc args (atCall c π))
    (post : (c.initLibcCall args (atCall c π)).Returned (InitLibcSyms.of π) tlsPost o rs)
    (cur : c.mem.current = some tid)
    (r4 : a2[4] = ⟨64, c.rsp⟩) (r7 : a2[7] = ⟨64, o.values[12].get 64⟩)
    (r6 : a2[6] = ⟨64, ((o.values[5].get 64).setWidth 32).setWidth 64⟩)
    (r2 : a2[2] = ⟨64, o.values[3].get 64⟩) (r3 : a2[3] = ⟨64, c.args[3].get 64⟩)
    (r5 : a2[5] = ⟨64, c.args[5].get 64⟩) (r12 : a2[12] = ⟨64, c.args[12].get 64⟩)
    (keep : VM.RegistersPreserved [13, 14, 15, 22, 39, 50, 51, 53] o.values a2) :
    c.AtStage2 o a2 o.store := by
  obtain ⟨-, saved, -, -, found, -⟩ := post
  have v12 : o.values[12] = ⟨64, c.mainAddr⟩ := (saved 12 (by decide)).trans at0.r12
  have v5 : o.values[5] = ⟨64, c.argc.signExtend 64⟩ := (saved 5 (by decide)).trans at0.rbp
  have v3 : o.values[3] = ⟨64, c.argv⟩ := (saved 3 (by decide)).trans at0.rbx
  obtain ⟨task, ht, -⟩ := found tid (by
    change (atCall c π).current = some tid
    rw [atCall_current, cur])
  refine ⟨.refl _, ?_, ?_, ?_, r4, ?_, keep, ⟨tid, CallsKeptApart.refl ht []⟩⟩
  · rw [r7, v12]; rfl
  · rw [r6, v5]
    show (⟨64, ((c.argc.signExtend 64).setWidth 32).setWidth 64⟩ : Value) = _
    rw [setWidth_signExtend]
  · rw [r2, v3]; rfl
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact r3.trans (ok.wide 3 (by decide)).symm
    · exact r5.trans (ok.wide 5 (by decide)).symm
    · exact r12.trans (ok.wide 12 (by decide)).symm

theorem atStage2 {args a2 : CFG.Values Value Reg.count} {o rs} {tid : Tid}
    (ok : LibcStartMainOk img img.code (LibcStartMainSyms.of π) E c)
    (at0 : c.AtInitLibc args (atCall c π))
    (post : (initLibcSpec img (InitLibcSyms.of π)).post (c.initLibcCall args (atCall c π)) o rs)
    (cur : c.mem.current = some tid)
    (r4 : a2[4] = ⟨64, c.rsp⟩) (r7 : a2[7] = ⟨64, o.values[12].get 64⟩)
    (r6 : a2[6] = ⟨64, ((o.values[5].get 64).setWidth 32).setWidth 64⟩)
    (r2 : a2[2] = ⟨64, o.values[3].get 64⟩) (r3 : a2[3] = ⟨64, c.args[3].get 64⟩)
    (r5 : a2[5] = ⟨64, c.args[5].get 64⟩) (r12 : a2[12] = ⟨64, c.args[12].get 64⟩)
    (keep : VM.RegistersPreserved [13, 14, 15, 22, 39, 50, 51, 53] o.values a2) :
    c.AtStage2 o a2 o.store :=
  atStage2_of_returned ok at0 post cur r4 r7 r6 r2 r3 r5 r12 keep

end Return

end LibcStartMainProof
open LibcStartMainProof in
@[vm_spec "__libc_start_main"]
theorem libcStartMain_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "__libc_start_main" = some ⟨Fn.__libc_start_main.fn, π⟩)
    (placed : Fn.__libc_start_main.code.Placed π img.code)
    (linked : libcStartMainEnv.Linked π img.code) (holds : libcStartMainEnv.HoldsCalls img π) :
    SatisfiesCalls img "__libc_start_main"
      (libcStartMainSpec img (LibcStartMainSyms.of π) (stage2ExitSpec img π)) := by
  have hF : img.func "__libc_start_main" = some (Fn.__libc_start_main.ir π) := Image.func_of_entry entry
  obtain ⟨hLibc, hStage2, -⟩ := holds
  have hL := (initLibc_unmapped (initLibc_current hLibc)).returnAlone
  intro limit
  refine ⟨10 + (1 + callsBudget img "__init_libc" ((((initLibcSpec img (InitLibcSyms.of π)).withReturnStore
      fun c k => k.current = c.mem.current).withReturnStore
        fun c k => UnmappedKept c.mem k).withReturnStore
        fun _ k => ∃ t, k.current = some t ∧ TaskAlone k t) limit + 1 + (8 + (1 + callsBudget img "libc_start_main_stage2"
      (libcStartMainStage2Spec img (StartInitSyms.of π) (stage2ExitSpec img π)) limit))), ?_⟩
  rintro c args m size ⟨rfl, rfl, ok⟩ stack
  have entered : Thread.enterFn img "__libc_start_main" c.args c.mem stack =
      some (mainAt 0 (Fn.__libc_start_main.b0 π) c.args c.mem stack) := by
    rw [Thread.enterFn_of_func hF]; exact Thread.enter_of_blocks hF rfl ..
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨a0, step0, at0⟩ := block0 hF placed ok stack
  obtain ⟨j, u, bound, path, name, stk, transfer⟩ :=
    before_transfer (mainAt 0 (Fn.__libc_start_main.b0 π) c.args c.mem stack) hF
  change j ≤ 10 at bound
  have loc0 (hi : ExpiryLocalImage img) :
      ExpiryLocal img.code (mainAt 0 (Fn.__libc_start_main.b0 π) c.args c.mem stack).cursor.body :=
    hi "__libc_start_main" _ 0 _ hF rfl
  apply (CallsSegment.mono · (Nat.add_le_add_right bound _))
  apply CallsInvariant.steps loc0 path
  have szLibc : (c.initLibcCall a0 (atCall c π)).ctxSize ≤ limit := Nat.le_trans (Nat.le_add_right _ _) size
  have curCall : (atCall c π).current = some tid := atCall_current.trans taskEntry.current
  have aloneCall : TaskAlone (atCall c π) tid := by
    obtain ⟨b, e⟩ := (atCall_kept (c := c) (π := π)).1
    rw [e]; exact taskEntry.alone
  refine call_stop hL (c := c.initLibcCall a0 (atCall c π)) (args := a0) (m := atCall c π) szLibc ⟨rfl, rfl, ok.initLibc _ _ at0⟩
    curCall aloneCall (fun hi => (stepsN_expiredKernel hi (loc0 hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (transfer.trans (by simpa only [name, stk] using step0)) ?ret ?stop
  case stop =>
    intro v rs endpoint hexit
    exact .inr ⟨endpoint, rs, ⟨a0, atCall c π, at0, .inl hexit⟩, rfl⟩
  case ret =>
    rintro o rs ⟨⟨⟨post, hcur⟩, unmapped⟩, t, tcur, talone⟩
    rw [name, stk]
    have post' := post
    obtain ⟨o4, -, tag, -⟩ := post'
    have g4 : (c.initLibcCall a0 (atCall c π)).rsp = c.rsp - 32 := by
      show a0[4].get 64 = _
      rw [at0.rsp]; rfl
    have accepted : Frame.accepts (some ⟨64, π.pc Fn.__libc_start_main.code 10⟩) o.tag = true := by
      rw [tag]
      change Frame.accepts _ (some ⟨64, memLoad (atCall c π) (c.initLibcCall a0 (atCall c π)).rsp 64⟩) = true
      rw [g4, atCall_ret ok]
      simp [Frame.accepts]
    refine ⟨_, ret_call_next img "__libc_start_main" 1 _ stack o _ (Fn.__libc_start_main.b1 π)
      accepted hF rfl, ?_⟩
    obtain ⟨space, loads⟩ := saved_kept ok at0 post
    have words := pushed_words (π := π) ok
    have wr := fun x hx => (ok.written x hx).1
    have readable (a) (ha : a ∈ c.savedWords) : Readable (atCall c π) a 8 := by
      apply atCall_kept.readable
      apply wr (a, 8)
      simp only [LibcStartMainCall.savedWords, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [LibcStartMainCall.writes, LibcStartMainCall.pushes]
    have rd (a) (ha : a ∈ c.savedWords) : Readable o.store a 8 :=
      ⟨(readable a ha).1, Accessible.of_space space (readable a ha).2⟩
    have l (a) (ha : a ∈ c.savedWords) := loads a ha (readable a ha).1
    have r4 : o.values[4] = ⟨64, c.rsp - 24⟩ := by
      rw [o4]
      show (⟨64, (c.initLibcCall a0 (atCall c π)).rsp + 8⟩ : Value) = _
      have e : c.rsp - 32 + 8 = c.rsp - 24 := by bv_omega
      rw [g4, e]
    obtain ⟨a2, step1, b4, b7, b6, b2, b3, b5, b12, keep⟩ := block1 hF placed linked stack r4 rd
      ((l _ (by simp [LibcStartMainCall.savedWords])).trans words.1)
      ((l _ (by simp [LibcStartMainCall.savedWords])).trans words.2.1)
      ((l _ (by simp [LibcStartMainCall.savedWords])).trans words.2.2)
    have at2 := atStage2 ok at0 post taskEntry.current b4 b7 b6 b2 b3 b5 b12 keep
    obtain ⟨j1, u1, bound1, path1, name1, stk1, transfer1⟩ :=
      before_transfer (mainAt 1 (Fn.__libc_start_main.b1 π) o.values o.store stack) hF
    change j1 ≤ 8 at bound1
    have loc1 (hi : ExpiryLocalImage img) :
        ExpiryLocal img.code (mainAt 1 (Fn.__libc_start_main.b1 π) o.values o.store stack).cursor.body :=
      hi "__libc_start_main" _ 1 _ hF rfl
    apply (CallsSegment.mono · (Nat.add_le_add_right bound1 _))
    apply CallsInvariant.steps loc1 path1
    have sz2 : (c.stage2Call a2 o.store).ctxSize img ≤ limit := by
      rw [c.stage2Call_size img at2]
      exact Nat.le_trans (Nat.le_add_left _ _) size
    have cur2 : o.store.current = some tid := hcur.trans curCall
    have alone2 : TaskAlone o.store tid := by
      obtain rfl : t = tid := Option.some.inj (tcur.symm.trans cur2)
      exact talone
    refine tail_stop hStage2 (c := c.stage2Call a2 o.store) (args := a2) (m := o.store) sz2
      ⟨rfl, rfl, ok.stage2 a0 (atCall c π) o rs a2 o.store at0 post unmapped at2⟩ cur2 alone2
      (fun hi => (stepsN_expiredKernel hi (loc1 hi) path1 0 {} ⟨.monotonic, 0⟩ default).2.1)
      (by rw [stk1]; exact transfer1.trans step1) ?done
    intro a w hend
    rw [stk1] at hend
    rcases hend.returnOrStop with ⟨-, -, -, ⟨⟩, -⟩ | ⟨endpoint, rs₂, hexit, rfl⟩
    · refine .inr ⟨endpoint, rs ++ rs₂, ⟨a0, atCall c π, at0, .inr ⟨o, rs, a2, o.store, rs₂, post, unmapped, at2,
        hexit, rfl⟩⟩, ?_⟩
      simp [callsObserved, List.flatMap_append, List.append_assoc]

example : LibcStartMainContract := libcStartMain_satisfies

end LinuxUserProofs.Musl
