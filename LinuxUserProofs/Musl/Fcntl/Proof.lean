import LinuxUserProofs.Musl.Fcntl
import LinuxUserProofs.Musl.WrapperCompose

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

open Fcntl.Generated.Fn.fcntl

private abbrev Regs := Values Value Reg.count

private abbrev atBlock (label : Nat) (body : Body KernelData) (v : Regs)
    (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"fcntl", label, 0, ⟨v, body, m⟩, stack⟩

private theorem apartFrameSlot {cm v m depth} (w : WrapperEntry cm v m depth) {i n p l}
    (size : n ≤ i) (inside : i ≤ depth) (ap : Apart m p l (wrapperFrame v depth).1 depth) :
    Apart m p l (v[4].get 64 - BitVec.ofNat 64 i) n := by
  have off := w.offset i inside
  exact ap.sub w.frame.1.1 (by omega) (by omega)

private theorem storeInFrame {cm v m depth k} (w : WrapperEntry cm v m depth) {i n : Nat}
    (val : BitVec n) (size : n/8 ≤ i) (inside : i ≤ depth)
    (prev : KeptApart m k [wrapperFrame v depth]) :
    KeptApart m (memStore k (v[4].get 64 - BitVec.ofNat 64 i) val) [wrapperFrame v depth] := by
  have store := memStore_kernel_eq k (v[4].get 64 - BitVec.ofNat 64 i) val
  refine ⟨by obtain ⟨b,hs⟩ := store; obtain ⟨_,rfl⟩ := prev.1; exact ⟨b,hs⟩,?_⟩
  intro p low ap
  exact (memLoad_memStore_apart_kernel k val low
    (prev.apart (apartFrameSlot w size inside (ap _ List.mem_cons_self)))).trans (prev.2 p low ap)

private def frameMem (v : Regs) (m : KernelData) : KernelData :=
  let p := v[4].get 64
  let m₁ := memStore m (p-40) (v[2].get 64)
  let m₂ := memStore m₁ (p-72) (p+8)
  let m₃ := memStore m₂ (p-80) (16 : BitVec 32)
  memStore m₃ (p-64) (p-56)

private theorem frameMem_kept {cm v m} (w : WrapperEntry cm v m fcntlDepth) :
    KeptApart m (frameMem v m) [wrapperFrame v fcntlDepth] := by
  apply storeInFrame w (i := 64) _ (by decide) (by decide)
  apply storeInFrame w (i := 80) _ (by decide) (by decide)
  apply storeInFrame w (i := 72) _ (by decide) (by decide)
  exact storeInFrame w (i := 40) _ (by decide) (by decide) (.refl _ _)

private def regsWith (v : Regs) (rax := v[0]) (rcx := v[1]) (rdx := v[2]) (rsp := v[4])
    (rsi := v[6]) (rdi := v[7]) (r10 := v[10]) (zf := v[19]) : Regs :=
  #v[rax, rcx, rdx, v[3], rsp, v[5], rsi, rdi,
    v[8], v[9], r10, v[11], v[12], v[13], v[14], v[15],
    v[16], v[17], v[18], zf, v[20], v[21], v[22], v[23],
    v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31],
    v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
    v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47],
    v[48], v[49], v[50], v[51], v[52], v[53], v[54]]

private def dispatchRegs (v : Regs) (setfl : Bool) : Regs :=
  regsWith v (rcx := ⟨64,v[4].get 64-56⟩) (rsp := ⟨64,v[4].get 64-88⟩)
    (rdi := ⟨64,((v[7].get 64).setWidth 32).signExtend 64⟩) (r10 := ⟨64,v[2].get 64⟩)
    (zf := Value.ofBool setfl)

private def commandRegs (v : Regs) (setfl : Bool) : Regs :=
  regsWith (dispatchRegs v setfl)
    (rsi := ⟨64,((v[6].get 64).setWidth 32).signExtend 64⟩)
    (r10 := ⟨64,fcntlArgument ((v[6].get 64).setWidth 32) (v[2].get 64)⟩)

private def syscallRegs (v : Regs) (setfl : Bool) : Regs :=
  let a := commandRegs v setfl
  regsWith a (rax := ⟨64,72⟩) (rdx := ⟨64,a[10].get 64⟩)

private theorem setup {img : Image KernelData} {π v m stack}
    (hf : img.func "fcntl" = some (ir π)) (w : WrapperEntry img.code v m fcntlDepth)
    (command : FcntlCommand ((v[6].get 64).setWidth 32)) :
    ∃ n ≤ 21, ∃ a, StepsN img n (atBlock 0 (b0 π) v m stack)
        (atBlock 11 (b11 π) a (frameMem v m) stack) ∧
      callNumber a = Fcntl.number ∧ callArguments a = fcntlArguments v ∧
      a[4].get 64 = v[4].get 64 - 88 ∧ RegistersPreserved calleeSaved v a := by
  let cmd := (v[6].get 64).setWidth 32
  have wr40 := (w.slot (i := 40) (n := 8) (by decide) (by decide)).1
  have wr72 := (w.slot (i := 72) (n := 8) (by decide) (by decide)).1
  have wr80 := (w.slot (i := 80) (n := 4) (by decide) (by decide)).1
  have wr64 := (w.slot (i := 64) (n := 8) (by decide) (by decide)).1
  change Writable img.code m (v[4].get 64 - 40) 8 at wr40
  change Writable img.code m (v[4].get 64 - 72) 8 at wr72
  change Writable img.code m (v[4].get 64 - 80) 4 at wr80
  change Writable img.code m (v[4].get 64 - 64) 8 at wr64
  have cmdRange : cmd = 1 ∨ cmd = 2 ∨ cmd = 3 ∨ cmd = 4 := command
  have c7 : (cmpSpec cmd 7).ZF = false := by rcases cmdRange with h|h|h|h <;> rw [h] <;> decide
  have c9 : (cmpSpec cmd 9).ZF = false := by rcases cmdRange with h|h|h|h <;> rw [h] <;> decide
  have c1030 : (cmpSpec cmd 1030).ZF = false := by rcases cmdRange with h|h|h|h <;> rw [h] <;> decide
  by_cases eq : cmd = 4
  · have c4 : (cmpSpec cmd 4).ZF = true := by rw [cmpSpec_ZF]; exact beq_iff_eq.mpr eq
    let a := dispatchRegs v true
    let c := commandRegs v true
    refine ⟨15,by decide,syscallRegs v true,?_,by change (72 : BitVec 64) &&& 0xffffffff = 72; decide +kernel,?_,rfl,?_⟩
    · refine StepsN.trans (m := 4) (StepsN.of_blockStep (t := atBlock 0 (b0 π) v m stack)
          (u := atBlock 9 (b9 π) a (frameMem v m) stack) hf ?_) ?_
      · rw [Thread.blockStep_enter hf, b0_eval]
        dsimp only
        rw [ite_eq_left wr40, ite_eq_left (wr72.memStore ..), ite_eq_left ((wr80.memStore ..).memStore ..), ite_eq_left (((wr64.memStore ..).memStore ..).memStore ..)]
        rw [show (cmpSpec ((v[6].get 64).setWidth 32) 4).ZF = _ from c4]
        simp only [↓reduceIte]
        rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b9 π) rfl]
        rfl
      refine StepsN.trans (m := 2) (StepsN.of_blockStep (t := atBlock 9 (b9 π) a (frameMem v m) stack)
          (u := atBlock 10 (b10 π) c (frameMem v m) stack) hf ?_) ?_
      · rw [Thread.blockStep_enter hf, b9_eval]
        rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b10 π) rfl]
        have arg : fcntlArgument cmd (v[2].get 64) = (v[2].get 64 ||| 0x8000) := ite_eq_left eq
        dsimp only [c,commandRegs]
        rw [show (v[6].get 64).setWidth 32 = cmd from rfl,arg,eq]
        rfl
      apply StepsN.of_blockStep (t := atBlock 10 (b10 π) c (frameMem v m) stack) hf
      rw [Thread.blockStep_enter hf, b10_eval]
      rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b11 π) rfl]
      rfl
    · rfl
    · change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _
      program_keep <;> subst_vars <;> rfl
  · have c4 : (cmpSpec cmd 4).ZF = false := by rw [cmpSpec_ZF]; exact beq_eq_false_iff_ne.mpr eq
    let a := dispatchRegs v false
    let c := commandRegs v false
    refine ⟨21,by decide,syscallRegs v false,?_,by change (72 : BitVec 64) &&& 0xffffffff = 72; decide +kernel,?_,rfl,?_⟩
    · refine StepsN.trans (m := 10) (StepsN.of_blockStep (t := atBlock 0 (b0 π) v m stack)
          (u := atBlock 1 (b1 π) a (frameMem v m) stack) hf ?_) ?_
      · rw [Thread.blockStep_enter hf, b0_eval]
        dsimp only
        rw [ite_eq_left wr40, ite_eq_left (wr72.memStore ..), ite_eq_left ((wr80.memStore ..).memStore ..), ite_eq_left (((wr64.memStore ..).memStore ..).memStore ..)]
        rw [show (cmpSpec ((v[6].get 64).setWidth 32) 4).ZF = _ from c4]
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b1 π) rfl]
        rfl
      refine StepsN.trans (m := 8) (StepsN.of_blockStep (t := atBlock 1 (b1 π) a (frameMem v m) stack)
          (u := atBlock 2 (b2 π) a (frameMem v m) stack) hf ?_) ?_
      · rw [Thread.blockStep_enter hf, b1_eval]
        rw [show (cmpSpec ((a[6].get 64).setWidth 32) 7).ZF = _ from c7]
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b2 π) rfl]
        rfl
      refine StepsN.trans (m := 6) (StepsN.of_blockStep (t := atBlock 2 (b2 π) a (frameMem v m) stack)
          (u := atBlock 23 (b23 π) a (frameMem v m) stack) hf ?_) ?_
      · rw [Thread.blockStep_enter hf, b2_eval]
        rw [show (cmpSpec ((a[6].get 64).setWidth 32) 9).ZF = _ from c9]
        simp only [Bool.not_false,↓reduceIte]
        rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b23 π) rfl]
        rfl
      refine StepsN.trans (m := 4) (StepsN.of_blockStep (t := atBlock 23 (b23 π) a (frameMem v m) stack)
          (u := atBlock 42 (b42 π) a (frameMem v m) stack) hf ?_) ?_
      · rw [Thread.blockStep_enter hf, b23_eval]
        rw [show (cmpSpec ((a[6].get 64).setWidth 32) 1030).ZF = _ from c1030]
        simp only [Bool.not_false,↓reduceIte]
        rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b42 π) rfl]
        rfl
      refine StepsN.trans (m := 2) (StepsN.of_blockStep (t := atBlock 42 (b42 π) a (frameMem v m) stack)
          (u := atBlock 10 (b10 π) c (frameMem v m) stack) hf ?_) ?_
      · rw [Thread.blockStep_enter hf, b42_eval]
        rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b10 π) rfl]
        have arg : fcntlArgument cmd (v[2].get 64) = v[2].get 64 := ite_eq_right eq
        dsimp only [c,commandRegs]
        rw [show (v[6].get 64).setWidth 32 = cmd from rfl,arg]
        rfl
      apply StepsN.of_blockStep (t := atBlock 10 (b10 π) c (frameMem v m) stack) hf
      rw [Thread.blockStep_enter hf, b10_eval]
      rw [Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b11 π) rfl]
      rfl
    · rfl
    · change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _
      program_keep <;> subst_vars <;> rfl

private def afterResult (v : Regs) : Regs := regsWith v (rdi := ⟨64,v[0].get 64⟩)

private def retArgs (v : Regs) : Regs := regsWith (afterResult v) (rsp := ⟨64,v[4].get 64-8⟩)

private def finishOutput (v : Regs) (m : KernelData) : Output Value KernelData Reg.count :=
  ⟨regsWith v (rsp := ⟨64,v[4].get 64+96⟩),some ⟨64,memLoad m (v[4].get 64+88) 64⟩,m⟩

private theorem fcntlPostKept {cm c rs} (o : Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (fcntlSpec cm).post c {o with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨t,s,d,val,dst,hc,hr,before,call,res,rsp,regs,tag,after⟩
  exact ⟨t,s,d,val,dst,hc,hr,before,call,res,rsp,regs,tag,
    CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd⟩

set_option maxHeartbeats 800000 in
private theorem convertResult {cm v m} {fm base dst : KernelData} {tid} {val link : BitVec 64} {scope : Regs}
    (w : WrapperEntry cm v m fcntlDepth) (frame : KeptApart m fm [wrapperFrame v fcntlDepth])
    (hsp : base.currentSpace? = fm.currentSpace?) (hbk : base.backing = fm.backing)
    (dstCur : dst.current = some tid) (after : PhaseChanged dst base tid)
    (sp : scope[4].get 64 = v[4].get 64-88) (rax : scope[0].get 64 = val)
    (saved : RegistersPreserved calleeSaved v scope) (low : link.toNat < Memory.userLimit) :
    let a := retArgs scope
    let k := memStore base (scope[4].get 64-8) link
    Writable cm base (scope[4].get 64-8) 8 ∧ (syscallRetSpec cm).pre (a,k) a k ∧
    ∀ u, (syscallRetSpec cm).post (a,k) u →
      Frame.accepts (some ⟨64,link⟩) u.tag = true ∧
      Readable u.store (u.values[4].get 64+88) 8 ∧
      (memLoad u.store (u.values[4].get 64+88) 64).toNat < Memory.userLimit ∧
      WrapperReturned v m fcntlDepth val dst tid (finishOutput u.values u.store) := by
  dsimp only
  let p := v[4].get 64
  let a := retArgs scope
  let k := memStore base (scope[4].get 64-8) link
  have view := (congrArg (fun z => z.getD {}) hsp).trans frame.space
  have R {p n} (h : Readable m p n) : Readable base p n := ⟨h.1,Accessible.of_space view h.2⟩
  have W {p n} (h : Writable cm m p n) : Writable cm base p n :=
    ⟨h.1,Accessible.of_space view h.2.1,fun x hx => Apart.of_space view (h.2.2 x hx)⟩
  have q : scope[4].get 64-8 = p-96 := by rw [sp]; change p-88-8=p-96; bv_omega
  have sp' : a[4].get 64 = p-96 := q
  have write : Writable cm base (scope[4].get 64-8) 8 :=
    q ▸ W (w.slot (i := 96) (n := 8) (by decide) (by decide)).1
  have F : KeptApart base k [wrapperFrame v fcntlDepth] := by
    have writes := KeptApart.store base (scope[4].get 64-8) link
    refine ⟨writes.1,fun addr bound apart => writes.2 addr bound ?_⟩
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    change Apart base addr 8 (scope[4].get 64-8) 8; rw [q]
    exact Apart.of_space view (apartFrameSlot w (i := 96) (by decide) (by decide)
      (Apart.of_space view.symm (apart _ List.mem_cons_self)))
  have same {a} (read : Readable m a 8) (sep : Apart m a 8 (p-128) 128) :
      memLoad k a 64 = memLoad m a 64 :=
    (F.load (R read) (fun _ h => List.mem_singleton.mp h ▸ Apart.of_space view sep)).trans
      ((memLoad_of_memory hsp hbk _ _).trans (frame.load read fun _ h => List.mem_singleton.mp h ▸ sep))
  have outside := w.stackApart (i := 0) (j := 128) (n := 8) (l := 128)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change Apart m (p-0) 8 (p-128) 128 at outside
  rw [show p-0=p from BitVec.sub_zero _] at outside
  have fsSep := w.apartSlot (i := 128) (n := 128) (by decide) (by decide) w.fsApart
  have word := same w.fs fsSep
  have origRet := same w.ret outside
  have pres : RegistersPreserved calleeSaved scope a := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have av := saved.trans pres
  have fs : a[53].get 64 = v[53].get 64 := congrArg (Value.get 64) (av 53 (by decide))
  have slot : errnoSlot k (v[53].get 64) = errnoSlotOf v m := congrArg (· + (0x34 : BitVec 64)) word
  have valEq : a[7].get 64 = val := rax
  have pushed : memLoad k (a[4].get 64) 64 = link :=
    memLoad_memStore_kernel cm _ _ (by decide) (by decide) _ write
  have read := R (w.slot (i := 96) (n := 8) (by decide) (by decide)).2
  have mview := F.space.trans view
  refine ⟨write,⟨rfl,rfl,?_,?_,fun _ => w.retErrorOk 96 (by decide) sp' fs mview slot⟩,?_⟩
  · change Readable k (a[4].get 64) 8; rw [sp']; exact F.readable read
  · change (memLoad k (a[4].get 64) 64).toNat < _; rw [pushed]; exact low
  intro u hp
  obtain ⟨r4,regs,tag,failure,success⟩ := hp
  change u.tag = some ⟨64,memLoad k (a[4].get 64) 64⟩ at tag
  rw [pushed] at tag
  change u.values[4] = ⟨64,a[4].get 64+8⟩ at r4
  have endPtr : u.values[4].get 64+88 = p := by rw [r4]; change a[4].get 64+8+88 = _; rw [sp']; bv_omega
  have result : u.values[4].get 64+96 = p+8 := by rw [r4]; change a[4].get 64+8+96 = _; rw [sp']; bv_omega
  have endSaved : RegistersPreserved calleeSaved u.values (finishOutput u.values u.store).values := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have eff : (if ErrorResult val then u.values[0] = ⟨64,-1⟩ ∧
        memLoad u.store (errnoSlotOf v m) 32 = (-val).setWidth 32
      else u.values[0] = ⟨64,val⟩) ∧ KeptApart k u.store
        (wrapperFrame v fcntlDepth :: errnoWrites val (errnoSlotOf v m)) := by
    by_cases err : ErrorResult val
    · obtain ⟨r0,errno,_,writes⟩ := failure (valEq ▸ err)
      change memLoad u.store (errnoSlot k (a[53].get 64)) 32 = (-a[7].get 64).setWidth 32 at errno
      change KeptApart k u.store [(a[4].get 64-16,8),(a[4].get 64-32,8),(errnoSlot k (a[53].get 64),4)] at writes
      rw [fs,slot,valEq] at errno
      rw [sp',fs,slot,BitVec.sub_sub,BitVec.sub_sub] at writes
      refine ⟨by simpa only [err,↓reduceIte] using And.intro r0 errno,⟨writes.1,?_⟩⟩
      intro addr bound apart
      have region := Apart.of_space mview.symm (apart _ List.mem_cons_self)
      apply writes.2 addr bound
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Apart.of_space mview (apartFrameSlot w (i := 112) (n := 8) (by decide) (by decide) region)
      · exact Apart.of_space mview (apartFrameSlot w (i := 128) (n := 8) (by decide) (by decide) region)
      · exact apart _ (by simp [errnoWrites,err])
    · obtain ⟨r0,store⟩ := success (valEq ▸ err)
      change u.values[0] = ⟨64,a[7].get 64⟩ at r0
      rw [valEq] at r0
      exact ⟨by simpa only [err,↓reduceIte] using r0,store ▸ KeptApart.refl _ _⟩
  have retSep : ∀ y ∈ (wrapperFrame v fcntlDepth :: errnoWrites val (errnoSlotOf v m)), Apart k p 8 y.1 y.2 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact Apart.of_space mview outside
    · unfold errnoWrites at h
      split at h <;> try contradiction
      obtain rfl := List.mem_singleton.mp h
      have sep := w.apartSlot (i := 0) (n := 8) (by decide) (by decide) w.errnoApart
      change Apart m _ 4 (p-0) 8 at sep
      rw [show p-0=p from BitVec.sub_zero _] at sep
      exact Apart.of_space mview sep.symm
  have readFinal := eff.2.readable (F.readable (R w.ret))
  have finalWord := (eff.2.load (F.readable (R w.ret)) retSep).trans origRet
  have whole : KeptApart base u.store (wrapperFrame v fcntlDepth :: errnoWrites val (errnoSlotOf v m)) :=
    (F.trans eff.2).mono (by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
      · exact h)
  have ended := wrapper_after_call after (.refl _) whole dstCur
  rw [endPtr]
  refine ⟨by simp [Frame.accepts,tag],readFinal,finalWord ▸ w.retLow,eff.1,?_,av.trans (regs.trans endSaved),?_,ended⟩
  · exact congrArg (fun b : BitVec 64 => (⟨64,b⟩ : Value)) result
  · change some (⟨64,memLoad u.store (u.values[4].get 64+88) 64⟩ : Value) = _; rw [endPtr,finalWord]

private theorem returnBlock {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m rs}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {u : Output Value KernelData Reg.count} {stack : List (Frame KernelData)}
    (hf : img.func "fcntl" = some (ir π)) (hr : Readable u.store (u.values[4].get 64+88) 8)
    (low : (memLoad u.store (u.values[4].get 64+88) 64).toNat < Memory.userLimit)
    (post : (fcntlSpec img.code).post (v,m) (finishOutput u.values u.store) rs) :
    CallsSegment L tid (obs : KernelState → Decision → List α) (CallsEnd img (fcntlSpec img.code) (v,m) stack tid obs acc)
      2 (acc ++ callsObserved obs rs) ⟨"fcntl",14,0,⟨u.values,b14 π,u.store⟩,stack⟩ := by
  let base : Thread KernelData := ⟨"fcntl",14,0,⟨u.values,b14 π,u.store⟩,[]⟩
  have block : base.blockStep img = .done (finishOutput u.values u.store) := by
    rw [Thread.blockStep_enter hf,b14_eval,ite_eq_left ⟨hr,low⟩]; rfl
  obtain ⟨n,t,bound,path,name,same,done_⟩ := before_transfer base hf
  have done := done_.trans block
  have found : img.func t.fn = some (ir π) := name ▸ hf
  have last : ¬t.index+1 < ((ir π).counts t.label).length := by
    intro inside; rw [Thread.step_inside found inside] at done; split at done <;> contradiction
  rw [Thread.step_last found last] at done
  obtain ⟨_,out⟩ := Thread.transfer_eq_done done
  have under := path.append stack
  have hloc (hi : ExpiryLocalImage img) : ExpiryLocal img.code base.cursor.body := hi "fcntl" _ 14 _ hf rfl
  have seg := segment_returned (tid := tid) (s := stack) (S := fcntlSpec img.code) (c := (v,m)) (L := L) (obs := obs) (acc := acc) (u := t.withStack (t.stack ++ stack))
    found last (fun hi => (stepsN_expiredKernel hi (hloc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by simp only [Thread.withStack_stack,same,base,List.nil_append]) out post (fun o => fcntlPostKept o)
  change n ≤ 2 at bound
  exact (CallsInvariant.steps (t := base.withStack (base.stack ++ stack)) (fun hi => hloc hi) under seg).mono (by omega)

private theorem site {img : Image KernelData} {π} (entry : img.entry "fcntl" = some ⟨fn,π⟩) :
    SysCall img "fcntl" (ir π) 11 12 := by
  refine ⟨Image.func_of_entry entry,⟨rfl,_,rfl,rfl⟩,_,Image.blockAddr_of_entry entry 11,?_⟩
  rw [Image.blockAddr_of_entry entry 12]
  change some (π.base + 126) = some ((π.base + 124) + 2)
  rw [BitVec.add_assoc]; rfl

private theorem kernelStep {img : Image KernelData} {π v m stack} (hf : img.func "fcntl" = some (ir π)) :
    ∃ raw, (atBlock 11 (b11 π) v m stack).step img = .kernel raw m (.block "fcntl" 11 12 stack) ∧
      callNumber raw = callNumber v ∧ callArguments raw = callArguments v ∧
      RegistersPreserved (4 :: calleeSaved) v raw := by
  refine ⟨?_,?step,?number,?args,?_⟩
  case step =>
    rw [Thread.step_last (t := atBlock 11 (b11 π) v m stack) hf (by change ¬1 < 1; decide)]
    change Thread.transfer img _ _ _ ((b11 π).eval _ v m) = _
    rw [b11_eval]; rfl
  case number => rfl
  case args => rfl
  change RegistersPreserved [4,3,5,12,13,14,15,22,39,50,51,53] _ _
  program_keep <;> subst_vars <;> rfl

private theorem returnedSegment {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} {stack : List (Frame KernelData)}
    {s : KernelState} {val dst fm base cap scope}
    (hf : img.func "fcntl" = some (ir π)) (placed : code.Placed π img.code)
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => cap))
    (w : WrapperEntry img.code v m fcntlDepth) (frame : KeptApart m fm [wrapperFrame v fcntlDepth])
    (cur : m.current = some tid) (pre : CallsKeptApart m s.external tid id [wrapperFrame v fcntlDepth])
    (call : CallReplied s (.reply []) Fcntl.number (· = fcntlArguments v) val dst)
    (dstCur : dst.current = some tid) (after : PhaseChanged dst base tid)
    (space : base.currentSpace? = fm.currentSpace?) (back : base.backing = fm.backing)
    (sp : (scope : Regs)[4].get 64 = v[4].get 64-88) (rax : scope[0].get 64 = val)
    (saved : RegistersPreserved calleeSaved v scope) :
    CallsSegment L tid obs (CallsEnd img (fcntlSpec img.code) (v,m) stack tid obs acc)
      (1+(1+(cap+1+2))) (acc ++ obs s (.reply [])) (atBlock 12 (b12 π) scope base stack) := by
  let link := π.pc code 36
  have low := w.codeLow _ (placed.instr_bytes (j := 36) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))
  obtain ⟨wr,hp,next⟩ := convertResult w frame space back dstCur after sp rax saved (link := link) (by simpa [link] using low)
  let mid := atBlock 13 (b13 π) (afterResult scope) base stack
  have move : (atBlock 12 (b12 π) scope base stack).blockStep img = .next mid := by
    rw [Thread.blockStep_enter hf,b12_eval,Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b13 π) rfl]
    rfl
  apply CallsInvariant.steps (fun hi => hi "fcntl" _ 12 _ hf rfl) (StepsN.of_blockStep hf move)
  let a := retArgs scope
  let k := memStore base (scope[4].get 64-8) link
  let pushed := Frame.call "fcntl" 14 (some ⟨64,link⟩) :: stack
  obtain ⟨e,_,he,_⟩ := ret _ _ _ hp
  change Thread.enterFn img "__syscall_ret" a k [] = some e at he
  have entered : Thread.enterFn img "__syscall_ret" a k pushed = some (e.withStack pushed) := by
    rw [Thread.enterFn_stack (stack := []) pushed,he]; rfl
  have step : mid.blockStep img = .next (e.withStack pushed) := by
    rw [Thread.blockStep_enter hf,b13_eval]; dsimp only
    rw [ite_eq_left (show Writable img.code base ((afterResult scope)[4].get 64-8) 8 from wr)]
    change Thread.Outcome.ofOption (Thread.enterFn img "__syscall_ret" a k pushed) = _
    rw [entered]; rfl
  apply CallsInvariant.steps (fun hi => hi "fcntl" _ 13 _ hf rfl) (StepsN.of_blockStep hf step)
  apply CallsInvariant.of_satisfies ret bounded hp entered
  intro u post
  obtain ⟨accept,hr,hl,wrapper⟩ := next u post
  refine ⟨_,ret_call_next img _ _ _ _ _ _ _ accept hf (show (ir π).blocks 14 = some (b14 π) from rfl),?_⟩
  have done := returnBlock (L := L) (tid := tid) (u := u) (v := v) (m := m) (obs := obs) (acc := acc) (stack := stack) (rs := [(s,.reply [])]) hf hr hl
    ⟨tid,s,.reply [],val,dst,cur,rfl,pre,call,wrapper⟩
  simpa only [callsObserved,List.flatMap_cons,List.flatMap_nil,List.append_nil] using done

private theorem pendingSegment {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} {stack : List (Frame KernelData)}
    {fm cap raw y regs k}
    (entry : img.entry "fcntl" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => cap))
    (w : WrapperEntry img.code v m fcntlDepth) (frame : KeptApart m fm [wrapperFrame v fcntlDepth])
    (cur : m.current = some tid) (ready : FcntlReady fm (fcntlArguments v))
    (num : callNumber raw = Fcntl.number) (args : callArguments raw = fcntlArguments v)
    (sp : raw[4].get 64 = v[4].get 64-88) (saved : RegistersPreserved calleeSaved v raw)
    (hc : CallAt L tid raw (ir π) "fcntl" 11 12 stack (VM.TimersExpired fm) y regs k) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM img K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd img (fcntlSpec img.code) (v,m) stack tid obs acc)
        (1+(1+(cap+1+2))) (acc ++ obs y.machine (.reply answers)) u := by
  have num' := hc.number.trans num
  have args' := (callArguments_of_live hc.live (show ArgsLive (live 11) from by decide)).trans args
  have cur₀ := hc.phase.current.symm.trans hc.pending.current
  have fmCur : fm.current = some tid := by obtain ⟨_,rfl⟩ := frame.1; exact cur
  have pre := wrapper_before_call frame hc.ready hc.phase fmCur
  have calls : CallsReady fm := by
    obtain ⟨_,rfl⟩ := frame.1
    exact w.ready.withBacking
  have later := CallsReady.expiryKeeps.along hc.ready calls
  have quiet := hc.phase.currentQuiet later.quiet
  have moved := FcntlReady.phase ((fcntlReadyKept _).along hc.ready ready) cur₀ hc.phase
  obtain ⟨val,dst,dcur,dtasks,dspaces,back,proc,armed,run,restart⟩ := FcntlReady.reply moved profileCpu
  have ok : Syscalls.execute y.machine.external Fcntl.number (fcntlArguments v) [] profileCpu =
      .ok ⟨.returns val,dst,[]⟩ := by rw [run]; rfl
  have refuse (ans : List Answer) (ne : ans ≠ []) : (linuxUserVM img K).step y (.reply ans) = .reject := by
    apply hc.pending.reply_input quiet
    rw [num',args',run,ite_eq_right ne]
  obtain ⟨scope,z,registers,returned⟩ := hc.pending.reply_memory_ok hc.agrees quiet num'
    (by rw [args']; exact ok) ⟨dcur,dtasks,dspaces,CodeKept.of_backing back⟩ proc restart
    (Image.func_of_entry entry) (body := b12 π) rfl (Image.blockAddr_of_entry entry 12)
    (fun h => later.noHandler tid _ (hc.phase.handlerAt.mp h))
  refine ⟨⟨⟨[],z,returned.step⟩,?_⟩,?_⟩
  · intro ans
    by_cases empty : ans = []
    · subst ans
      exact .inr ⟨z,_,returned.step,returned.running,returned.onlyTask dtasks hc.alone,
        Nat.le_of_eq (returned.store.armedCount.trans armed),returned.store.processes.trans proc⟩
    · exact .inl (refuse ans empty)
  · intro ans z' u step running
    have empty : ans = [] := by
      by_cases empty : ans = []
      · exact empty
      · rw [refuse ans empty] at step; contradiction
    subst ans
    rw [returned.step] at step
    cases step
    rw [← returned.running.thread_eq running]
    have allSaved : ∀ i : Fin Reg.count, i ∈ 4 :: calleeSaved →
        Live (live 11) i.val ∧ i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 11 := by decide +kernel
    have pres : RegistersPreserved (4 :: calleeSaved) raw scope := by
      intro i hi
      obtain ⟨live',hn,hn',hn''⟩ := allSaved i hi
      exact (registers.2 i.val i.isLt hn hn' hn'').trans (hc.live i.val i.isLt live')
    have dstCur := dcur.trans hc.pending.current
    have space : dst.currentSpace? = y.machine.external.currentSpace? := by
      have tasks : dst.task? = y.machine.external.task? := by
        funext t
        change dst.tasks.get? t = y.machine.external.tasks.get? t
        rw [dtasks]
      simp only [KernelData.currentSpace?,KernelData.currentTask?,dcur,tasks,KernelData.space?,dspaces]
    have tmem := TimersExpired.memory hc.ready
    have pmem := PhaseChanged.memory hc.phase cur₀
    have rmem := PhaseChanged.memory returned.store dstCur
    have made := hc.pending.madeCall
    rw [num',args'] at made
    apply returnedSegment (Image.func_of_entry entry) placed ret bounded w frame cur pre
      ⟨_,rfl,made,[],rfl,ok⟩ dstCur returned.store
      (rmem.1.trans (space.trans (pmem.1.trans tmem.1))) (rmem.2.trans (back.trans (pmem.2.trans tmem.2.1)))
      ((congrArg (Value.get 64) (pres 4 (by decide))).trans sp) _ (saved.trans (pres.mono (by intro i hi; exact List.mem_cons_of_mem 4 hi)))
    rw [registers.1]; rfl

@[vm_spec "fcntl"]
theorem fcntl_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "fcntl" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (_linked : fcntlEnv.Linked π img.code) (holds : fcntlEnv.HoldsCalls img π) :
    SatisfiesCalls img "fcntl" (fcntlSpec img.code) := by
  have hf := Image.func_of_entry entry
  obtain ⟨⟨ret,_,_⟩,cap,bounded⟩ := holds
  let tail := 1+(1+(cap+1+2))
  refine fun _ => ⟨21+(tail+2),?_⟩
  rintro ⟨_,_⟩ v m _ ⟨rfl,rfl,cmd,w,ready⟩ stack
  let start := atBlock 0 (b0 π) v m stack
  have entered : Thread.enterFn img "fcntl" v m stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start,entered,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨n,hn,a,path,num,args,sp,saved⟩ := setup (stack := stack) hf w cmd
  apply (CallsSegment.mono (n := n+(tail+2)) · (Nat.add_le_add_right hn (tail+2)))
  apply CallsInvariant.steps (fun hi => hi.enterFn entered) path
  let Raw := fun (r : Regs) => callNumber r = Fcntl.number ∧ callArguments r = fcntlArguments v ∧
    r[4].get 64 = v[4].get 64-88 ∧ RegistersPreserved calleeSaved v r
  apply CallsInvariant.inlineSyscall (b := tail) (site entry) Raw
  · intro k _
    obtain ⟨r,step,nr,ar,kept⟩ := kernelStep (v := a) (m := k) (stack := stack) hf
    exact ⟨r,⟨nr.trans num,ar.trans args,(congrArg (Value.get 64) (kept 4 (by decide))).trans sp,
      saved.trans (kept.mono (fun _ hi => List.mem_cons_of_mem 4 hi))⟩,step⟩
  · rintro raw ⟨nr,ar,sp',saved'⟩ y regs k hc
    have frame := frameMem_kept w
    exact pendingSegment entry placed ret bounded w frame taskEntry.current (ready _ frame) nr ar sp' saved' hc

example : FcntlContract := fcntl_satisfies

end LinuxUserProofs.Musl
