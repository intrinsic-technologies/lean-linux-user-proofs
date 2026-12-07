import LinuxUserProofs.Musl.InitTls.MappedGeometry

namespace LinuxUserProofs.Musl.InitTls

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open Generated.Fn.__init_tls
open MappedThreadPointer hiding mappedWrites

private noncomputable abbrev copyRegions (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) : List Range :=
  [(c.rsp-80,56),(block,(c.tlsSize s).toNat)]

private theorem pushInside {c s cm base block} (geo : MappedTpOk c s cm base block) :
    (c.rsp-80).toNat ≤ (c.rsp-32).toNat ∧ (c.rsp-32).toNat+8 ≤ (c.rsp-80).toNat+56 := by
  have h := (stackSlice geo 32 8 (by decide) (by decide)).loc
  change (c.rsp-32).toNat = (c.rsp-80).toNat+48 at h
  omega

private structure CopyRead (c : InitTlsCall) (s : InitTlsSyms) (base : KernelData)
    (block a : BitVec 64) (n : Nat) : Prop where
  old : Readable c.mem a n
  away : ∀ w ∈ copyRegions c s block, Apart base a n w.1 w.2

private theorem sliceRead {c s cm base block g a n off} (ok : MappedOk c s cm)
    (geo : MappedTpOk c s cm base block) (x : Slice c s block g a n off)
    (notBlock : g ≠ .block) (stack : g ≠ .stack ∨ 56 ≤ off) :
    CopyRead c s base block a n := by
  have member : g.range c s block ∈ c.staticWrites s := by
    cases g <;> first | exact (notBlock rfl).elim | simp [Region.range, InitTlsCall.staticWrites, InitTlsCall.writes, List.dropLast]
  have inner : Slice c s block .stack (c.rsp-80) 56 0 := ⟨by simp [Region.range],by change 0+56 ≤ 80; decide⟩
  have buf : Slice c s block .block block (c.tlsSize s).toNat 0 := ⟨by simp [Region.range],by simp [Region.range]⟩
  refine ⟨(ok.written _ member).1.sub ?_ ?_,?_⟩
  · rw [x.loc]; omega
  · rw [x.loc]; have := x.fit; omega
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · apply x.apart inner ok geo
      rcases stack with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · obtain rfl := List.mem_singleton.mp hw
      exact x.apart buf ok geo (.inl notBlock)

private theorem outsideRead {c s cm base block} (geo : MappedWritesOk c s cm block base)
    {a n} (read : Readable c.mem a n) (member : (a,n) ∈ c.reads s) :
    CopyRead c s base block a n := by
  refine ⟨read,?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · have stk := Region.stack.mem c s block
    exact (geo.readsApart _ member _ stk).sub (geo.written _ stk).1.1 (Nat.le_refl _) (by dsimp [Region.range]; omega)
  · obtain rfl := List.mem_singleton.mp hw
    exact geo.readsApart _ member _ (Region.block.mem c s block)

private theorem copyReadSub {c s base block a n} (h : CopyRead c s base block a n) (i : Nat) (hi : i < n) :
    CopyRead c s base block (a + BitVec.ofNat 64 i) 1 := by
  have loc := LinuxUserProofs.toNat_add_ofNat h.old.1 hi
  exact ⟨h.old.sub (by omega) (by omega), fun w hw =>
    ((h.away w hw).symm.sub h.old.1 (by omega) (by omega)).symm⟩

private theorem copyRegisters {c s k tid regs v result args} (start : MmapEntry c s k tid regs)
    (returned : ReturnedRegs regs result v) (keep : RegistersPreserved calleeSaved v args)
    {cm} (ok : MappedOk c s cm) :
    args[22].get 1 = 0 ∧ (∀ i : Fin Reg.count, i ∈ [3,5,12,13] → args[i] = ⟨64,args[i].get 64⟩) ∧
    RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args args := by
  have across : RegistersPreserved calleeSaved regs args := by
    intro i hi
    rw [keep i hi]
    apply returned.2
    all_goals revert i; decide
  have saved := (start.saved.mono (show [5,12,13,14,15,22,39,50,51] ⊆ _ by decide)).trans
    (across.mono (show [5,12,13,14,15,22,39,50,51] ⊆ _ by decide))
  refine ⟨by rw [saved.get 22 (by decide) (by decide)]; exact ok.df,?_,saved⟩
  intro i hi
  rw [across i (by revert i; decide)]
  by_cases eq : i = 3
  · subst i; exact start.wide
  · rw [start.saved i (by revert i; decide)]
    exact ok.wide i hi

private theorem copiedLoads {c s cm base block} (geo : MappedTpOk c s cm base block)
    {m out : KernelData} (view : Memory.space m = Memory.space base) {ws : List Range}
    (kept : LoadsKept m m out ws)
    (inside : ∀ w ∈ ws,
      ((c.rsp-80).toNat ≤ w.1.toNat ∧ w.1.toNat+w.2 ≤ (c.rsp-80).toNat+48) ∨
      (block.toNat ≤ w.1.toNat ∧ w.1.toNat+w.2 ≤ block.toNat+(c.tlsSize s).toNat)) :
    LoadsKept base m out (copyRegions c s block) := by
  intro a bits low away
  apply kept a bits low
  intro w hw
  apply Apart.of_space view
  rcases inside w hw with h | h
  · have bound := (geo.written _ (Region.stack.mem c s block)).1.1
    change (c.rsp-80).toNat+80 ≤ Memory.userLimit at bound
    exact (away _ (List.mem_cons_self ..)).sub (by change (c.rsp-80).toNat+56 ≤ Memory.userLimit; omega) h.1 (by change w.1.toNat+w.2 ≤ (c.rsp-80).toNat+56; have := h.2; omega)
  · exact (away _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).sub
      (geo.written _ (Region.block.mem c s block)).1.1 h.1 h.2

private theorem mainRead {c s cm base block} (ok : MappedOk c s cm)
    (geo : MappedTpOk c s cm base block) (off : Nat) (fit : off+8 ≤ 48) :
    CopyRead c s base block (s.mainTls + BitVec.ofNat 64 off) 8 :=
  sliceRead ok geo (baseSlice geo .mainTls off 8 fit) (by decide) (.inl (by decide))

private theorem libcRead {c s cm base block} (ok : MappedOk c s cm)
    (geo : MappedTpOk c s cm base block) (off : Nat) (fit : off+8 ≤ 32) :
    CopyRead c s base block (s.libc + (16 + BitVec.ofNat 64 off)) 8 := by
  rw [← BitVec.add_assoc]
  exact sliceRead ok geo (baseSlice geo .libcFields off 8 fit) (by decide) (.inl (by decide))

private theorem mappedCopyContinuation {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (env : initTlsEnv.HoldsCalls img π) (G : Image.Instrs engineMachine img) (c : InitTlsCall)
    (ok : MappedOk c (InitTlsSyms.of π) img.code)
    (images : TlsMmapCode img.code c.mem (Memory.space c.mem))
    {stack tid y regs} (one : OnlyTask y.machine tid)
    (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (start : MmapEntry c (InitTlsSyms.of π) y.machine.external tid regs) :
    MappedCopyContinuation π G c (InitTlsSyms.of π) stack tid y regs (initTlsThreadPointerBudget img) := by
  let s := InitTlsSyms.of π
  intro addr base v z alloc returned resumed
  let block := BitVec.ofNat 64 addr
  obtain ⟨writes,geo,read,load⟩ := allocatedGeometry start hp ok images alloc
  obtain ⟨_,_,_,cur,tasks,_,_,orig⟩ := allocated_space start hp ok images alloc
  obtain ⟨early,k,prepared,_,times,phase⟩ := start.memory
  have ph := PhaseChanged.memory phase (phase.current.symm.trans hp.current)
  have tm := TimersExpired.memory times
  have oldLoad := memLoad_of_memory (ph.1.trans tm.1) (ph.2.trans tm.2.1)
  have resultMem := PhaseChanged.memory resumed.store cur
  have resultLoad := memLoad_of_memory resultMem.1 resultMem.2
  have view : Memory.space z.machine.external = Memory.space base :=
    congrArg (fun x : Option AddressSpace => x.getD {}) resultMem.1
  have sp := (congrArg (Value.get 64) (returned.2 4 (by decide) (by decide) (by decide) (by decide))).trans start.rsp
  have slot : v[4].get 64-8 = c.rsp-32 := by rw [sp]; bv_omega
  have slotW := (stackSlice geo 32 8 (by decide) (by decide)).write geo
  have pushWr : Writable img.code z.machine.external (v[4].get 64-8) 8 := by
    rw [slot]
    exact ⟨slotW.1,Accessible.of_space view slotW.2.1,fun x hx => (slotW.2.2 x hx).of_space view⟩
  refine ⟨pushWr,?_⟩
  intro args argBlock argSp keep
  let pc := π.pc code 81
  let cc : CopyTlsCall := ⟨args,memStore z.machine.external (v[4].get 64-8) pc,c.mods s⟩
  change CopyTlsOk s.libc img.code cc ∧ _
  have push := KeptApart.store z.machine.external (v[4].get 64-8) pc
  have space : Memory.space cc.mem = Memory.space base := push.space.trans view
  have pushed : LoadsKept base z.machine.external cc.mem (copyRegions c s block) := by
    intro a bits low away
    apply memLoad_memStore_apart_kernel _ _ low
    apply Apart.of_space view
    rw [slot]
    have bounds := pushInside geo
    have top := (geo.written _ (Region.stack.mem c s block)).1.1
    change (c.rsp-80).toNat+80 ≤ Memory.userLimit at top
    exact (away _ (List.mem_cons_self ..)).sub (by change (c.rsp-80).toNat+56 ≤ Memory.userLimit; omega) bounds.1 bounds.2
  have before {a bits} (h : CopyRead c s base block a (bits/8)) :
      memLoad cc.mem a bits = memLoad early a bits :=
    (pushed a bits h.old.1 h.away).trans ((resultLoad a bits).trans ((load h.old).trans (oldLoad a bits)))
  have ccSp : cc.rsp = c.rsp-32 := argSp.trans slot
  have ccBlock : cc.block = block := argBlock
  have libcBefore (off : Nat) (hf : off+8 ≤ 32) := before (bits := 64) (libcRead ok geo off hf)
  have moduleBefore (off : Nat) (hf : off+8 ≤ 48) := before (bits := 64) (mainRead ok geo off hf)
  have sz : memLoad cc.mem (s.libc+24) 64 = c.tlsSize s := (libcBefore 8 (by decide)).trans (prepared.fields (.inr 1))
  have al : memLoad cc.mem (s.libc+32) 64 = c.align s := (libcBefore 16 (by decide)).trans (prepared.fields (.inr 2))
  have td : cc.td s.libc = mappedTd c s block := by
    change -memLoad cc.mem (s.libc+32) 64 &&& (cc.block + memLoad cc.mem (s.libc+24) 64 - 200) = _
    rw [sz,al,ccBlock]; rfl
  have pcAt : memLoad cc.mem cc.rsp 64 = pc := by
    change memLoad (memStore _ _ pc) (args[4].get 64) 64 = pc
    rw [argSp]; exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ pushWr
  obtain ⟨byte,inCode⟩ := placed.byte_mem (i := code.offsets.get 81) (by decide +kernel)
  have low : (memLoad cc.mem cc.rsp 64).toNat < Memory.userLimit := pcAt ▸ ok.codeLow _ inCode
  have present : (c.tls s).isSome := ok.fits.module
  have imageMem : (c.image s,(c.len s).toNat) ∈ c.reads s := by simp [InitTlsCall.reads,present]
  have imgRead : Readable c.mem (c.image s) (c.len s).toNat := ok.image present
  have imgAt : Readable cc.mem (c.image s) (c.len s).toNat :=
    ⟨imgRead.1,Accessible.of_space space (read imgRead).2⟩
  have atCopy := writes.of_space space
  obtain ⟨df,wide,saved⟩ := copyRegisters start returned keep ok
  have mainZero : memLoad cc.mem s.mainTls 64 = memLoad c.mem s.mainTls 64 := by
    have h := moduleBefore 0 (by decide)
    change memLoad cc.mem (s.mainTls+0#64) 64 = memLoad early (s.mainTls+0#64) 64 at h
    rw [BitVec.add_zero] at h
    exact h.trans (prepared.fields (.inl 0))
  obtain ⟨ready,apart,inside⟩ := mappedCopyLayout ok args cc.mem
    (fun w hw => (atCopy.written w hw).1) (fun w hw => (atCopy.written w hw).2.1)
    (fun w hw => (atCopy.written w hw).2.2) atCopy.apart imgAt (atCopy.readsApart _ imageMem)
    atCopy.aligned atCopy.fits df wide ccSp ccBlock td low
    ((libcBefore 0 (by decide)).trans (prepared.fields (.inr 0))) mainZero
    ((moduleBefore 8 (by decide)).trans (prepared.fields (.inl 1))) ((moduleBefore 16 (by decide)).trans (prepared.fields (.inl 2)))
    ((moduleBefore 40 (by decide)).trans (prepared.fields (.inl 5)))
  refine ⟨ready,?_⟩
  intro o post α obs acc
  apply mappedThreadPointer_segment entry placed env c ok alloc tid orig cur
    (TaskAlone.of_tasks one tasks) geo _ _ _ stack G.lifting α obs acc
  change (copyTlsSpec s.libc img.code).post cc o at post
  obtain ⟨rax,rsp,regsOut,_,cnt,link,frame⟩ := post.1
  have copies := copiedLoads geo space post.2.2 inside
  have after {a bits} (h : CopyRead c s base block a (bits/8)) :
      memLoad o.store a bits = memLoad early a bits :=
    (copies a bits h.old.1 h.away).trans (before h)
  have libc (off : Nat) (fit : off+8 ≤ 32) := after (bits := 64) (libcRead ok geo off fit)
  have main (off : Nat) (fit : off+8 ≤ 48) := after (bits := 64) (mainRead ok geo off fit)
  have readonly (a : BitVec 64) (r : Readable c.mem a 8) (hr : (a,8) ∈ c.reads s) :
      memLoad o.store a 64 = memLoad c.mem a 64 :=
    (after (bits := 64) (outsideRead writes r hr)).trans
      (prepared.loads _ _ r.1 (ok.readsApart _ hr))
  have bottom := Region.stack.mem c s block
  have buf := Region.block.mem c s block
  have top := (geo.written _ bottom).1.1
  change (c.rsp-80).toNat+80 ≤ Memory.userLimit at top
  have pureFrame : KeptApart z.machine.external o.store (mappedWrites c s block) := by
    refine ⟨(push.trans frame).1,?_⟩
    intro a low away
    have narrow : ∀ w ∈ copyRegions c s block, Apart base a 8 w.1 w.2 := by
      intro w hw
      apply Apart.of_space view.symm
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (away _ bottom).sub top (Nat.le_refl _) (by change (c.rsp-80).toNat+56 ≤ (c.rsp-80).toNat+80; omega)
      · obtain rfl := List.mem_singleton.mp hw
        exact away _ buf
    exact (copies a 64 low narrow).trans (pushed a 64 low narrow)
  have imageRange := outsideRead writes imgRead imageMem
  have copied := post.2.1 apart
  have mods : cc.mods = c.mods s := rfl
  rw [td,ccBlock,mods,InitTlsCall.mods,ite_eq_left present] at copied
  rw [td,ccBlock] at link
  rw [ccBlock] at cnt
  have defaultRead : CopyRead c s base block s.defaultStacksize 4 :=
    sliceRead ok geo (show Slice c s block .defaultStack s.defaultStacksize 4 0 from
      ⟨by simp [Region.range],by change 0+4 ≤ 4; decide⟩) (by decide) (.inl (by decide))
  refine ⟨wrapper_after_call resumed.store (.refl _) pureFrame cur,?_,?_,
    saved.trans (regsOut.mono (by decide)),?_,
    readonly _ ok.ret (by simp [InitTlsCall.reads]),readonly s.sysinfo ok.sysinfo (by simp [InitTlsCall.reads]),
    link,cnt.trans ((libcBefore 24 (by decide)).trans (prepared.fields (.inr 3))),
    (libc 0 (by decide)).trans (prepared.fields (.inr 0)),(libc 8 (by decide)).trans (prepared.fields (.inr 1)),
    (libc 16 (by decide)).trans (prepared.fields (.inr 2)),(libc 24 (by decide)).trans (prepared.fields (.inr 3)),
    (main 8 (by decide)).trans (prepared.fields (.inl 1)),(main 16 (by decide)).trans (prepared.fields (.inl 2)),
    (main 24 (by decide)).trans (prepared.fields (.inl 3)),(main 32 (by decide)).trans (prepared.fields (.inl 4)),
    (main 40 (by decide)).trans (prepared.fields (.inl 5)),(after (bits := 32) defaultRead).trans prepared.stackSize,
    copied.1,?_⟩
  · rw [rax,Value.get_mk64,td]
  · rw [rsp,Value.get_mk64,ccSp]; bv_omega
  · exact (after (bits := 64) (sliceRead ok geo (stackSlice geo 8 8 (by decide) (by decide))
      (by decide) (.inr (by decide)))).trans prepared.rbx
  · intro i hi
    have byte := copyReadSub imageRange i hi
    have loc := LinuxUserProofs.toNat_add_ofNat imgRead.1 hi
    have fit : (c.image s + BitVec.ofNat 64 i).toNat + 1 ≤ (c.image s).toNat + (c.len s).toNat := by
      change i < (c.len s).toNat at hi
      omega
    exact (copied.2.1 i hi).trans ((before (bits := 8) byte).trans
      (prepared.loads _ 8 byte.old.1 (fun w hw =>
        ((ok.readsApart _ imageMem w hw).symm.sub imgRead.1 (show (c.image s).toNat ≤ _ by rw [loc]; omega) fit).symm)))

theorem MmapEntry.contractReplies {img : Image KernelData} {π ρ : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (copy : img.entry "__copy_tls" = some ⟨Generated.Fn.__copy_tls.fn,ρ⟩)
    (copyPlaced : Generated.Fn.__copy_tls.code.Placed ρ img.code)
    (libc : π.sym "__libc" = ρ.sym "__libc") (env : initTlsEnv.HoldsCalls img π)
    (G : Image.Instrs engineMachine img) (reg : TlsDtvRegisters G) (limit : Nat) :
    ∃ remaining : Nat, ∀ c : InitTlsCall, let s := InitTlsSyms.of π
      c.mappedSize s ≤ limit → InitTlsOk s img.code c (TlsNeedsMapping s img.code c) (c.staticWrites s) →
      TlsMmapCode img.code c.mem (Memory.space c.mem) → ∀ stack tid y regs,
      Agrees G.lifting y → OnlyTask y.machine tid → NoExternalZombie y.machine.external →
      PendingCall y tid "__init_tls" 19 20 stack regs → MmapEntry c s y.machine.external tid regs →
      InitTlsMappedReplies G c s π ρ tid stack remaining y := by
  have source := env.1.1
  obtain ⟨B,mono,bounded⟩ := env.2
  refine ⟨2 + (B limit + 1 + initTlsThreadPointerBudget img),?_⟩
  intro c s size ok images stack tid y regs ag one hz hp start
  have resume := mappedCopyContinuation entry placed env G c ok images one hp start
  have le := mono _ _ size
  exact MmapEntry.repliesOfBound entry copy copyPlaced G reg c s libc ok images ag one hz hp
    start source B mono bounded resume (by omega)

theorem initTlsMapped_satisfies : InitTlsMappedContract := by
  apply mappedInitTlsOfContinuation
  intro img π ρ entry placed _ _ _ _ _ env G limit
  refine ⟨initTlsThreadPointerBudget img,?_⟩
  intro c s size ok images stack tid y regs ag one hp start
  exact mappedCopyContinuation entry placed env G c ok images one hp start

end LinuxUserProofs.Musl.InitTls
