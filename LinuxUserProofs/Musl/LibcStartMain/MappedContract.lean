import LinuxUserProofs.Musl.LibcStartMain.MappedProof
import LinuxUserProofs.Musl.InitLibc.MappedContract

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM LibcStartMain.Generated

namespace LibcStartMainProof
variable {img : Image KernelData} {π : Placement}

set_option maxRecDepth 1600 in
theorem mappedStage2 {K} {L : Lifting img K} {tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α}
    (entry : img.entry "__libc_start_main" = some ⟨Fn.__libc_start_main.fn,π⟩)
    (placed : Fn.__libc_start_main.code.Placed π img.code) (linked : libcStartMainEnv.Linked π img.code)
    (hStage2 : SatisfiesCalls img "libc_start_main_stage2"
      (libcStartMainStage2Spec img (StartInitSyms.of π) (stage2ExitSpec img π)))
    {c : LibcStartMainCall (stage2ExitSpec img π).Ctx} {limit : Nat} (stack : List (Frame KernelData))
    (size : (libcStartMainMappedSpec img (LibcStartMainSyms.of π) (stage2ExitSpec img π)).size c ≤ limit)
    (pre : (libcStartMainMappedSpec img (LibcStartMainSyms.of π) (stage2ExitSpec img π)).pre c c.args c.mem)
    {a0 : CFG.Values Value Reg.count} {o : CFG.Output Value KernelData Reg.count} {rs : List (KernelState × Decision)} (at0 : c.AtInitLibc a0 (atCall c π))
    (post : (initLibcMappedSpec img (InitLibcSyms.of π)).post (c.initLibcCall a0 (atCall c π)) o rs)
    (unmapped : UnmappedKeptAllocating (atCall c π) o.store)
    (loads : ∀ a ∈ c.savedWords, Readable (atCall c π) a 8 →
      Readable o.store a 8 ∧ memLoad o.store a 64 = memLoad (atCall c π) a 64)
    (cur : c.mem.current = some tid) (cur2 : o.store.current = some tid) (alone2 : TaskAlone o.store tid)
    {u} (returns : ReturnThread img (.call "__libc_start_main" 1 (some ⟨64,π.pc Fn.__libc_start_main.code 10⟩) :: stack) o u) :
    let Q := CallsEnd (K := K) img (libcStartMainMappedSpec img (LibcStartMainSyms.of π) (stage2ExitSpec img π)) c stack tid obs acc
    CallsStep L tid obs Q (CallsSegment L tid obs Q)
      ((8 + (1 + callsBudget img "libc_start_main_stage2"
        (libcStartMainStage2Spec img (StartInitSyms.of π) (stage2ExitSpec img π)) limit)) + 1)
      (acc ++ callsObserved obs rs) u := by
  have hF := Image.func_of_entry entry
  have ok := pre.2.2
  have post' : (c.initLibcCall a0 (atCall c π)).Returned (InitLibcSyms.of π) _ o rs := post
  obtain ⟨o4, -, tag, -⟩ := post'
  have g4 : (c.initLibcCall a0 (atCall c π)).rsp = c.rsp - 32 := by
    change a0[4].get 64 = c.rsp - 32
    rw [at0.rsp]; rfl
  have accepted : Frame.accepts (some ⟨64, π.pc Fn.__libc_start_main.code 10⟩) o.tag = true := by
    rw [tag]
    change Frame.accepts _ (some ⟨64, memLoad (atCall c π) (c.initLibcCall a0 (atCall c π)).rsp 64⟩) = true
    rw [g4, atCall_ret ok]
    simp [Frame.accepts]
  refine .inr (.inl ⟨_, _, rfl, returns.step.trans (ret_call_next img "__libc_start_main" 1 _ stack o _ (Fn.__libc_start_main.b1 π)
    accepted hF rfl), ?_⟩)
  have words := pushed_words (π := π) ok
  have wr := fun x hx => (ok.written x hx).1
  have readable (a) (ha : a ∈ c.savedWords) : Readable (atCall c π) a 8 := by
    apply atCall_kept.readable
    apply wr (a, 8)
    simp only [LibcStartMainCall.savedWords, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [LibcStartMainCall.writes, LibcStartMainCall.pushes]
  have rd (a) (ha : a ∈ c.savedWords) : Readable o.store a 8 :=
    (loads a ha (readable a ha)).1
  have l (a) (ha : a ∈ c.savedWords) := (loads a ha (readable a ha)).2
  have r4 : o.values[4] = ⟨64, c.rsp - 24⟩ := by
    rw [o4]
    show (⟨64, (c.initLibcCall a0 (atCall c π)).rsp + 8⟩ : Value) = _
    have e : c.rsp - 32 + 8 = c.rsp - 24 := by bv_omega
    rw [g4, e]
  obtain ⟨a2, step1, b4, b7, b6, b2, b3, b5, b12, keep⟩ := block1 hF placed linked stack r4 rd
    ((l _ (by simp [LibcStartMainCall.savedWords])).trans words.1)
    ((l _ (by simp [LibcStartMainCall.savedWords])).trans words.2.1)
    ((l _ (by simp [LibcStartMainCall.savedWords])).trans words.2.2)
  have at2 := atStage2_of_returned (tlsPost := (initTlsMappedSpec img (InitTlsSyms.of π)).post) ok at0 post cur b4 b7 b6 b2 b3 b5 b12 keep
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
  refine tail_stop hStage2 (c := c.stage2Call a2 o.store) (args := a2) (m := o.store) sz2
    ⟨rfl, rfl, ok.stage2 a0 (atCall c π) o rs a2 o.store at0 post unmapped at2⟩ cur2 alone2
    (fun hi => (stepsN_expiredKernel hi (loc1 hi) path1 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (by rw [stk1]; exact transfer1.trans step1) ?done
  intro a w hend
  rw [stk1] at hend
  rcases hend.returnOrStop with ⟨-, -, -, ⟨⟩, -⟩ | ⟨endpoint, rs₂, hexit, rfl⟩
  · refine .inl (.inr ⟨endpoint, rs ++ rs₂, ⟨a0, atCall c π, at0, .inr ⟨o, rs, a2, o.store, rs₂, post, unmapped, at2,
      hexit, rfl⟩⟩, ?_⟩)
    simp [callsObserved, List.flatMap_append, List.append_assoc]

set_option maxRecDepth 1600 in
theorem mappedContract : LibcStartMainMappedContract := by
  intro img π πl πt ρ entry placed linked stage2 libEntry libPlaced _ source deployed same tls G dtv limit
  let E := stage2ExitSpec img π
  let S := libcStartMainMappedSpec img (LibcStartMainSyms.of π) E
  obtain ⟨cap,bounded⟩ := deployed
  obtain ⟨remTLS,replies⟩ := InitTls.MmapEntry.contractReplies tls.entry tls.placed tls.copyEntry
    tls.copyPlaced tls.libc tls.env G dtv limit
  have syms : InitTlsSyms.of πt = InitTlsSyms.of πl := tls.syms.trans (congrArg InitLibcSyms.tls same.symm)
  rw [syms] at replies
  have linkedTls : MappedTlsPlaced img πl πt ρ :=
    ⟨tls.entry,tls.placed,tls.copyEntry,tls.copyPlaced,tls.copyAt,tls.libc,syms,tls.linked,tls.env⟩
  let tail := 8 + (1 + callsBudget img "libc_start_main_stage2" (libcStartMainStage2Spec img (StartInitSyms.of π) E) limit) + 1
  let b := 2 + (cap + 1 + (9+52)) + tail
  refine ⟨146 + 24*limit + 24 + remTLS + (b+1),?_⟩
  intro c s S' size tlsSize pre stack
  have ok := pre.2.2
  obtain ⟨t,a0,lib,entered,at0,enteredLib,steps⟩ := mappedInitLibcSteps entry placed libEntry c pre stack
  refine ⟨t,entered,?_⟩
  let lc := c.initLibcCall a0 (atCall c π)
  let libStack := Frame.call "__libc_start_main" 1 (some ⟨64,π.pc Fn.__libc_start_main.code 10⟩) :: stack
  have symbols : (InitLibcSyms.of πl).tls = (InitLibcSyms.of π).tls := congrArg InitLibcSyms.tls same
  have libOk : InitLibcMappedOk (InitLibcSyms.of πl) img.code lc := same ▸ ok.initLibc _ _ at0
  have hf := Image.func_of_entry entry
  have loc (localImg : ExpiryLocalImage img) : ExpiryLocal img.code t.cursor.body := by
    have eq := (Thread.enterFn_of_func hf c.args c.mem stack).trans
      (Thread.enter_of_blocks hf (b := 0) (body := Fn.__libc_start_main.b0 π) rfl ..)
    cases Option.some.inj (entered.symm.trans eq)
    exact localImg _ _ 0 _ hf rfl
  obtain ⟨args,m,atTls,word,back,loads,prior,walkToCall⟩ := InitLibc.mappedMmapPrefix libEntry libPlaced linkedTls G
    lc libOk libStack steps enteredLib loc
  have libSize : lc.ctxSize ≤ limit := Nat.le_trans (Nat.le_add_right _ _) size
  intro tid x run agrees one nz
  obtain ⟨n,bound,walk⟩ := walkToCall tid x run agrees one nz
  refine ⟨n,remTLS+(b+1),by omega,by omega,InitTls.runPrefix_map walk ?_⟩
  rintro y ⟨regs,hp,header,⟨ag,solo,noz⟩,start⟩
  have ts := (libOk.tls args m atTls).1
  have atCaller : lc.AtInitTls (InitLibcSyms.of π) args m := same ▸ atTls
  have tsSize := tlsSize a0 (atCall c π) args m at0 atCaller
  have tsSize' : (InitTlsCall.mk args m lc.phdrs).mappedSize (InitTlsSyms.of πl) ≤ limit := by
    change (InitTlsCall.mk args m lc.phdrs).mappedSize (InitLibcSyms.of πl).tls ≤ limit
    rw [same]
    exact tsSize
  have rep := replies ⟨args,m,lc.phdrs⟩ tsSize' ts.1 ts.2 _ tid y regs ag solo noz hp start
  refine ⟨a0,atCall c π,args,m,.call "__libc_start_main" 1 (some ⟨64,π.pc Fn.__libc_start_main.code 10⟩),
    .call "__init_libc" 19 (some ⟨64,πl.pc Fn.__init_libc.code 59⟩),at0,atCaller,?_⟩
  change MappedTlsHandoff G S c stack _ (InitLibcSyms.of π).tls _ _ _ _ _ _
  rw [← same]
  apply InitLibc.mappedCallerHandoff libEntry atTls word rep
  · intro u rs fault
    change TlsMmapLowFault G.knows img _ (InitLibcSyms.of πl).tls _ _ _ at fault
    rw [symbols] at fault
    exact ⟨a0,atCall c π,at0,args,m,atCaller,fault⟩
  · intro u rs crash
    change (initTlsMappedSpec img (InitLibcSyms.of πl).tls).exit _ _ _ _ at crash
    rw [symbols] at crash
    exact ⟨a0,atCall c π,at0,.inl (.inr ⟨args,m,atCaller,crash⟩)⟩
  intro addr mapped v z o log alloc call post hist α obs acc
  have saved : lc.CallerFrame (InitLibcSyms.of πl) c.savedWords (fun tc => tc.staticWrites (InitLibcSyms.of πl).tls) := by
    rw [same]
    exact ok.savedApart _ _ at0
  apply InitLibc.mappedAfterTlsReplay libEntry libPlaced libOk source bounded libStack atTls back loads
    start hp solo prior header alloc call post hist saved obs acc
  · intro out rs u ret finished frame task words
    have curM := (start.kernel hp.current ts.1 ts.2).2.2.2.2.2
    have cur : c.mem.current = some tid := by
      obtain ⟨bk,rfl⟩ := back
      exact (atCall_current (π := π) (c := c)).symm.trans curM
    exact mappedStage2 entry placed linked stage2 stack size pre at0 (same ▸ finished) frame words cur
      task.current task.alone ret
  · intro u rs hlt
    have stopped : lc.Crashed img (InitLibcSyms.of π) (initTlsMappedSpec img (InitLibcSyms.of π).tls).post tid u rs := by
      rw [← same]
      exact hlt
    have cert := hlt.1
    obtain ⟨a,k,r,p,t,proc,h,pc,loc,alone,group,sig,_⟩ := cert
    exact .inl (.inr ⟨.inr ⟨a,k,r,p,t,proc,h,pc,loc,alone,group,sig,trivial⟩,rs,
      ⟨a0,atCall c π,at0,.inl (.inl stopped)⟩,rfl⟩)

end LibcStartMainProof
end LinuxUserProofs.Musl
