import LinuxUserProofs.Musl.Close
import LinuxUserProofs.Musl.WrapperCompose

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open Close.Generated.Fn.close

private abbrev Regs := Values Value Reg.count

private theorem offset {cm v m} (w : WrapperEntry cm v m closeDepth) (i : Nat) (hi : i ≤ 48) :
    (v[4].get 64 - BitVec.ofNat 64 i).toNat = (v[4].get 64 - 48).toNat + (48-i) := by
  let p := v[4].get 64
  have lo : (p-48).toNat+48 ≤ 2^47 := w.frame.1.1
  have eq : (48 : BitVec 64) = BitVec.ofNat 64 i + BitVec.ofNat 64 (48-i) := by rw [← BitVec.ofNat_add,Nat.add_sub_of_le hi]; rfl
  change (p-_).toNat = (p-48).toNat + (48-i)
  rw [show p - BitVec.ofNat 64 i = (p-48)+BitVec.ofNat 64 (48-i) from by rw [eq,← BitVec.sub_sub,BitVec.sub_add_cancel]]
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega

private theorem within {cm v m} (w : WrapperEntry cm v m closeDepth) {i : Nat} (li : 8 ≤ i) (hi : i ≤ 48) :
    Writable cm m (v[4].get 64-BitVec.ofNat 64 i) 8 ∧ Readable m (v[4].get 64-BitVec.ofNat 64 i) 8 := by
  have off := offset w i hi
  exact ⟨w.frame.1.sub (by change (v[4].get 64-48).toNat ≤ _; omega) (by change _ ≤ (v[4].get 64-48).toNat+48; omega),
    w.frame.2.sub (by change (v[4].get 64-48).toNat ≤ _; omega) (by change _ ≤ (v[4].get 64-48).toNat+48; omega)⟩

private theorem subframe {cm v m} (w : WrapperEntry cm v m closeDepth) {i : Nat} (li : 8 ≤ i) (hi : i ≤ 48)
    {p n} (ap : Apart m p n (v[4].get 64-48) 48) : Apart m p n (v[4].get 64-BitVec.ofNat 64 i) 8 := by
  have off := offset w i hi
  exact ap.sub w.frame.1.1 (by omega) (by omega)

private theorem stackApart {cm v m} (w : WrapperEntry cm v m closeDepth) {i j : Nat}
    (hi : i ≤ 48) (hj : j ≤ 48) (sep : i+8 ≤ j ∨ j+8 ≤ i) :
    Apart m (v[4].get 64-BitVec.ofNat 64 i) 8 (v[4].get 64-BitVec.ofNat 64 j) 8 := by
  have a := offset w i hi
  have b := offset w j hj
  have c := offset w 0 (by decide)
  change (v[4].get 64 - 0).toNat = (v[4].get 64-48).toNat+48 at c
  have endAt := (congrArg BitVec.toNat (BitVec.sub_zero (v[4].get 64))).symm.trans c
  have low := w.ret.1
  apply w.stack.apart (by omega) (by omega)
  · intro x hx; change (v[4].get 64-48).toNat ≤ _ ∧ _ < (v[4].get 64-48).toNat+48+8; constructor <;> omega
  · intro x hx; change (v[4].get 64-48).toNat ≤ _ ∧ _ < (v[4].get 64-48).toNat+48+8; constructor <;> omega
  · omega

private theorem storeFrame {cm v m} (w : WrapperEntry cm v m closeDepth) {i : Nat} (lo : 8 ≤ i) (hi : i ≤ 48)
    {k} (earlier : KeptApart m k [wrapperFrame v closeDepth]) (val : BitVec 64) :
    KeptApart m (memStore k (v[4].get 64-BitVec.ofNat 64 i) val) [wrapperFrame v closeDepth] := by
  have later := KeptApart.store k (v[4].get 64-BitVec.ofNat 64 i) val
  refine ⟨(earlier.trans later).1,fun a low ap => ?_⟩
  refine (later.2 a low ?_).trans (earlier.2 a low ap)
  intro x h; obtain rfl := List.mem_singleton.mp h
  exact earlier.apart (subframe w lo hi (ap _ List.mem_cons_self))

private def aioArgs (v : Regs) : Regs :=
  #v[v[0], v[1], v[2], v[3], ⟨64,v[4].get 64-16⟩, v[5], v[6], v[7],
    v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
    v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
    v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31],
    v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
    v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47],
    v[48], v[49], v[50], v[51], v[52], v[53], v[54]]

private def cpArgs (v : Regs) : Regs :=
  #v[v[0], ⟨64,0⟩, ⟨64,0⟩, v[3], ⟨64,v[4].get 64-24⟩, v[5], ⟨64,BitVec.signExtend 64 ((v[0].get 64).setWidth 32)⟩, ⟨64,3⟩,
    ⟨64,0⟩, ⟨64,0⟩, v[10], v[11], v[12], v[13], v[14], v[15],
    v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
    v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31],
    v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
    v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47],
    v[48], v[49], v[50], v[51], v[52], v[53], v[54]]

private def retArgs (v : Regs) (m : KernelData) : Regs :=
  let raw : BitVec 32 := if (cmpSpec ((v[0].get 64).setWidth 32) 4294967292).ZF then 0 else (v[0].get 64).setWidth 32
  #v[⟨64,raw.setWidth 64⟩, ⟨64,memLoad m (v[4].get 64+8) 64⟩, ⟨64,0⟩, v[3], ⟨64,v[4].get 64+8⟩, v[5], v[6], ⟨64,BitVec.signExtend 64 raw⟩,
    v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
    v[16], v[17], v[18], Value.ofBool (cmpSpec ((v[0].get 64).setWidth 32) 4294967292).ZF, v[20], v[21], v[22], v[23],
    v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31],
    v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
    v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47],
    v[48], v[49], v[50], v[51], v[52], v[53], v[54]]

private def finalArgs (v : Regs) : Regs :=
  #v[v[0], v[1], v[2], v[3], ⟨64,v[4].get 64+16⟩, v[5], v[6], v[7],
    v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
    v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
    v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31],
    v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
    v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47],
    v[48], v[49], v[50], v[51], v[52], v[53], v[54]]
private theorem fullApart {cm v m} (w : WrapperEntry cm v m closeDepth) {p n}
    (h : Apart m p n (v[4].get 64-48) 56) {i : Nat} (hi : i ≤ 48) :
    Apart m p n (v[4].get 64-BitVec.ofNat 64 i) 8 := by
  have a := offset w i hi
  have z := offset w 0 (by decide)
  change (v[4].get 64-0).toNat = (v[4].get 64-48).toNat+48 at z
  have endAt := (congrArg BitVec.toNat (BitVec.sub_zero (v[4].get 64))).symm.trans z
  have := w.ret.1
  exact h.sub (by omega) (by omega) (by omega)

private theorem shiftError {cm v m k a} (w : WrapperEntry cm v m closeDepth)
    (sp : (a : Regs)[4].get 64 = v[4].get 64-16) (fs : a[53].get 64 = v[53].get 64)
    (space : Memory.space k = Memory.space m) (slot : errnoSlot k (v[53].get 64) = errnoSlotOf v m) :
    SyscallRetErrorOk cm (a,k) := by
  have W {p n} (h : Writable cm m p n) : Writable cm k p n :=
    ⟨h.1,Accessible.of_space space h.2.1,fun x hx => Apart.of_space space (h.2.2 x hx)⟩
  have R {p n} (h : Readable m p n) : Readable k p n := ⟨h.1,Accessible.of_space space h.2⟩
  have F (i : Nat) (hi : i ≤ 48) := Apart.of_space space (fullApart w w.fsApart hi (i := i))
  have S (i j : Nat) (hi : i ≤ 48) (hj : j ≤ 48) (sep : i+8 ≤ j ∨ j+8 ≤ i) :=
    Apart.of_space space (stackApart w hi hj sep)
  constructor
  · exact w.codeLow
  · dsimp only; rw [sp,BitVec.sub_sub]
    exact ⟨W (within w (i := 32) (by decide) (by decide)).1,R (within w (i := 32) (by decide) (by decide)).2⟩
  · dsimp only; rw [sp,BitVec.sub_sub]
    exact ⟨W (within w (i := 48) (by decide) (by decide)).1,R (within w (i := 48) (by decide) (by decide)).2⟩
  · exact fs ▸ R w.fs
  · dsimp only; rw [fs,slot]; exact W w.errno
  · dsimp only; rw [fs,sp,BitVec.sub_sub]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_cons.mp hx with rfl | h
    · exact F 32 (by decide)
    · obtain rfl := List.mem_singleton.mp h; exact S 16 32 (by decide) (by decide) (by decide)
  · dsimp only; rw [fs,sp,BitVec.sub_sub,BitVec.sub_sub]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact F 48 (by decide)
    · exact S 32 48 (by decide) (by decide) (by decide)
    · exact S 16 48 (by decide) (by decide) (by decide)
  · dsimp only; rw [fs,slot,sp]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy
    exact (Apart.of_space space (fullApart w w.errnoApart (i := 16) (by decide))).symm

private theorem outsideStack {cm v m} (w : WrapperEntry cm v m closeDepth) :
    Apart m (v[4].get 64) 8 (v[4].get 64-48) 48 ∧ Apart m (v[53].get 64) 8 (v[4].get 64-48) 48 := by
  have z := offset w 0 (by decide)
  change (v[4].get 64-0).toNat = (v[4].get 64-48).toNat+48 at z
  have endAt := (congrArg BitVec.toNat (BitVec.sub_zero (v[4].get 64))).symm.trans z
  have low := w.ret.1
  have frameLow : (v[4].get 64-48).toNat+48 ≤ Memory.userLimit := w.frame.1.1
  have fa := w.fsApart
  change Apart m _ 8 (v[4].get 64-48) 56 at fa
  exact ⟨w.stack.apart low frameLow (fun _ h => ⟨by dsimp [wrapperFrame,closeDepth]; omega, by dsimp [wrapperFrame,closeDepth]; omega⟩)
    (fun _ h => ⟨by dsimp [wrapperFrame,closeDepth]; omega, by dsimp [wrapperFrame,closeDepth]; omega⟩) (by omega),
    fa.sub (by omega) (Nat.le_refl _) (by omega)⟩

private theorem closedMemory {k dst a val} (out : NoKvm k ∧ CloseOutcome k a val dst) :
    dst.currentSpace? = k.currentSpace? ∧ dst.backing = k.backing := by
  obtain ⟨hc,ht,hs,bk⟩ := out.2.kept out.1
  refine ⟨?_,bk⟩
  cases k; cases dst; dsimp only at hc ht hs; subst_vars; rfl

private def finishOutput (v : Regs) (m : KernelData) : Output Value KernelData Reg.count :=
  ⟨finalArgs v,some ⟨64,memLoad m (v[4].get 64+8) 64⟩,m⟩

private theorem closePostKept {cm c rs} (o : Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (closeSpec cm).post c {o with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨t,s,d,val,dst,hc,hr,before,call,out,res,rsp,regs,tag,after⟩
  exact ⟨t,s,d,val,dst,hc,hr,before,call,out,res,rsp,regs,tag,CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd⟩

private abbrev retMem (o : Output Value KernelData Reg.count) (link : BitVec 64) :=
  memStore o.store (o.values[4].get 64+8) link

private theorem close_test (x : BitVec 32) :
    (cmpSpec x 4294967292).ZF = decide (x = 4294967292) := by
  change (x-4294967292 == 0) = _
  by_cases h : x = 4294967292
  · subst x; rfl
  · have neq : x-4294967292 ≠ 0 := by bv_omega
    exact (beq_eq_false_iff_ne.mpr neq).trans (decide_eq_false h).symm

set_option maxHeartbeats 800000 in
private theorem closeHandoff {cm v m} {c : SyscallCpCall} {o rs link} (w : WrapperEntry cm v m closeDepth)
    (frame : KeptApart m c.mem [wrapperFrame v closeDepth]) (sp : c.rsp = v[4].get 64-32)
    (preserved : RegistersPreserved calleeSaved v c.args)
    (nr : c.number = Files.Close.number) (args : c.arguments = closeArguments v)
    (effects : ∀ k val dst, c.Outcome k val dst → NoKvm k ∧ CloseOutcome k (closeArguments v) val dst)
    (low : (link : BitVec 64).toNat < Memory.userLimit) (post : (syscallCpSpec cm).post c o rs) :
    let q := o.values[4].get 64
    let a := retArgs o.values o.store
    let k := retMem o link
    Readable o.store q 8 ∧ Readable o.store (q+8) 8 ∧ Writable cm o.store (q+8) 8 ∧
    (syscallRetSpec cm).pre (a,k) a k ∧
    ∀ u, (syscallRetSpec cm).post (a,k) u →
      Frame.accepts (some ⟨64,link⟩) u.tag = true ∧
      Readable u.store (u.values[4].get 64+8) 8 ∧ (memLoad u.store (u.values[4].get 64+8) 64).toNat < Memory.userLimit ∧
      (closeSpec cm).post (v,m) (finishOutput u.values u.store) rs := by
  dsimp only
  obtain ⟨t,s,answers,val,dst,cur,rfl,⟨made,⟨initial,times,_,ph⟩,out,ran⟩,rax,rsp,saved,_,mid,after,later⟩ := post
  have effect := effects _ _ _ out
  have eq := closedMemory effect
  have bef := TimersExpired.memory times
  have hc := bef.2.2.1.trans cur
  have preM := PhaseChanged.memory ph hc
  have dstCur := (effect.2.kept effect.1).1.trans (ph.current.trans hc)
  have aftM := PhaseChanged.memory after dstCur
  have fin := TimersExpired.memory later
  have hsp := fin.1.trans (aftM.1.trans (eq.1.trans (preM.1.trans bef.1)))
  have hbk := fin.2.1.trans (aftM.2.trans (eq.2.trans (preM.2.trans bef.2.1)))
  have view := (congrArg (fun z => z.getD {}) hsp).trans frame.space
  let p := v[4].get 64
  have q : o.values[4].get 64 = p-24 := by rw [rsp,sp]; change p-32+8=p-24; bv_omega
  have q' : o.values[4].get 64+8 = p-16 := by rw [q]; bv_omega
  have R {a n} (h : Readable m a n) : Readable o.store a n := ⟨h.1,Accessible.of_space view h.2⟩
  have W {a n} (h : Writable cm m a n) : Writable cm o.store a n :=
    ⟨h.1,Accessible.of_space view h.2.1,fun x hx => Apart.of_space view (h.2.2 x hx)⟩
  have diff := outsideStack w
  have F : KeptApart o.store (retMem o link) [wrapperFrame v closeDepth] := by
    rw [show retMem o link = memStore o.store (p-16) link from congrArg (fun x => memStore o.store x link) q']
    have writes := KeptApart.store o.store (p-16) link
    refine ⟨writes.1,fun addr bound separate => writes.2 addr bound ?_⟩
    intro z hz; obtain rfl := List.mem_singleton.mp hz
    exact Apart.of_space view (subframe w (i := 16) (by decide) (by decide)
      (Apart.of_space view.symm (separate _ List.mem_cons_self)))
  have same {a} (read : Readable m a 8) (sep : Apart m a 8 (p-48) 48) :
      memLoad (retMem o link) a 64 = memLoad m a 64 :=
    (F.load (R read) (fun _ h => List.mem_singleton.mp h ▸ Apart.of_space view sep)).trans
      ((memLoad_of_memory hsp hbk _ _).trans (frame.load read fun _ h => List.mem_singleton.mp h ▸ sep))
  have word := same w.fs diff.2
  have origRet := same w.ret diff.1
  let a := retArgs o.values o.store
  let m' := retMem o link
  have sp' : a[4].get 64 = p-16 := q'
  have pres : RegistersPreserved calleeSaved o.values a := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have av := (preserved.trans saved).trans pres
  have fs : a[53].get 64 = v[53].get 64 := congrArg (Value.get 64) (av 53 (by decide))
  have slot : errnoSlot m' (v[53].get 64) = errnoSlotOf v m := congrArg (· + (0x34 : BitVec 64)) word
  have valEq : a[7].get 64 = closeResult val := by
    change BitVec.signExtend 64 (if (cmpSpec _ _).ZF then _ else _) = _
    rw [rax]; simp only [Value.get_mk64,close_test,decide_eq_true_eq,closeResult]
  have write := W (within w (i := 16) (by decide) (by decide)).1
  have pushed : memLoad m' (a[4].get 64) 64 = link := by
    apply memLoad_memStore_kernel cm _ _ (by decide) (by decide)
    exact q'.symm ▸ write
  have read := R (within w (i := 16) (by decide) (by decide)).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [q]; exact R (within w (i := 24) (by decide) (by decide)).2
  · rw [q']; exact read
  · rw [q']; exact write
  · change (syscallRetSpec cm).pre (a,m') a m'
    refine ⟨rfl,rfl,?_,?_,fun _ => shiftError w sp' fs (F.space.trans view) slot⟩
    · change Readable m' (a[4].get 64) 8; rw [sp']; exact F.readable read
    · change (memLoad m' (a[4].get 64) 64).toNat < _; rw [pushed]; exact low
  intro u hp
  obtain ⟨r4,regs,tag,failure,success⟩ := hp
  change u.tag = some ⟨64,memLoad m' (a[4].get 64) 64⟩ at tag
  rw [pushed] at tag
  change u.values[4] = ⟨64,a[4].get 64+8⟩ at r4
  have endPtr : u.values[4].get 64+8 = p := by rw [r4]; change a[4].get 64+8+8 = _; rw [sp']; bv_omega
  have result : u.values[4].get 64+16 = p+8 := by rw [r4]; change a[4].get 64+8+16 = _; rw [sp']; bv_omega
  have mview := F.space.trans view
  have endSaved : RegistersPreserved calleeSaved u.values (finalArgs u.values) := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have eff : (if ErrorResult (closeResult val) then u.values[0] = ⟨64,-1⟩ ∧
        memLoad u.store (errnoSlotOf v m) 32 = (-(closeResult val)).setWidth 32
      else u.values[0] = ⟨64,closeResult val⟩) ∧ KeptApart m' u.store
        (wrapperFrame v closeDepth :: errnoWrites (closeResult val) (errnoSlotOf v m)) := by
    by_cases err : ErrorResult (closeResult val)
    · obtain ⟨r0,errno,_,writes⟩ := failure (valEq ▸ err)
      change memLoad u.store (errnoSlot m' (a[53].get 64)) 32 = (-a[7].get 64).setWidth 32 at errno
      change KeptApart m' u.store [(a[4].get 64-16,8),(a[4].get 64-32,8),(errnoSlot m' (a[53].get 64),4)] at writes
      rw [fs,slot,valEq] at errno
      rw [sp',fs,slot,BitVec.sub_sub,BitVec.sub_sub] at writes
      refine ⟨by simpa only [err,↓reduceIte] using And.intro r0 errno,⟨writes.1,?_⟩⟩
      intro addr bound apart
      have region := Apart.of_space mview.symm (apart _ List.mem_cons_self)
      apply writes.2 addr bound
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Apart.of_space mview (subframe w (i := 32) (by decide) (by decide) region)
      · exact Apart.of_space mview (subframe w (i := 48) (by decide) (by decide) region)
      · exact apart _ (by simp [errnoWrites,err])
    · obtain ⟨r0,store⟩ := success (valEq ▸ err)
      change u.values[0] = ⟨64,a[7].get 64⟩ at r0
      rw [valEq] at r0
      exact ⟨by simpa only [err,↓reduceIte] using r0,store ▸ KeptApart.refl _ _⟩
  have retSep : ∀ y ∈ (wrapperFrame v closeDepth :: errnoWrites (closeResult val) (errnoSlotOf v m)), Apart m' p 8 y.1 y.2 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact Apart.of_space mview diff.1
    · unfold errnoWrites at h
      split at h <;> try contradiction
      obtain rfl := List.mem_singleton.mp h
      have sep := fullApart w w.errnoApart (i := 0) (by decide)
      change Apart m _ 4 (p-0) 8 at sep
      rw [show p-0=p from BitVec.sub_zero _] at sep
      exact Apart.of_space mview sep.symm
  have readFinal := eff.2.readable (F.readable (R w.ret))
  have finalWord := (eff.2.load (F.readable (R w.ret)) retSep).trans origRet
  have whole : KeptApart o.store u.store (wrapperFrame v closeDepth :: errnoWrites (closeResult val) (errnoSlotOf v m)) :=
    (F.trans eff.2).mono (by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
      · exact h)
  have pre := wrapper_before_call frame times ph cur
  have ended := wrapper_after_call after later whole dstCur
  have mc : m.current = some t := by obtain ⟨_,eq⟩ := frame.1; rw [eq] at cur; exact cur
  have call : CallReplied s (.reply answers) Files.Close.number (· = closeArguments v) val dst := by
    refine ⟨_,rfl,?_,_,rfl,?_⟩ <;> first | simpa only [nr,args] using made | simpa only [nr,args] using ran
  rw [endPtr]
  refine ⟨by simp [Frame.accepts,tag],readFinal,finalWord ▸ w.retLow,t,s,.reply answers,val,dst,mc,rfl,pre,call,effect.2,?_,?_,(av.trans regs).trans endSaved,?_,ended⟩
  · exact eff.1
  · exact congrArg (fun b : BitVec 64 => (⟨64,b⟩ : Value)) result
  · change some (⟨64,memLoad u.store (u.values[4].get 64+8) 64⟩ : Value) = _; rw [endPtr,finalWord]

private theorem returnBlock {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m rs} {α : Type} {obs : KernelState → Decision → List α} {acc : List α} {u : Output Value KernelData Reg.count} {stack : List (Frame KernelData)}
    (hf : img.func "close" = some (ir π)) (hr : Readable u.store (u.values[4].get 64+8) 8)
    (low : (memLoad u.store (u.values[4].get 64+8) 64).toNat < Memory.userLimit)
    (post : (closeSpec img.code).post (v,m) (finishOutput u.values u.store) rs) :
    CallsSegment L tid (obs : KernelState → Decision → List α) (CallsEnd img (closeSpec img.code) (v,m) stack tid obs acc)
      2 (acc ++ callsObserved obs rs) ⟨"close",3,0,⟨u.values,b3 π,u.store⟩,stack⟩ := by
  let base : Thread KernelData := ⟨"close",3,0,⟨u.values,b3 π,u.store⟩,[]⟩
  have block : base.blockStep img = .done (finishOutput u.values u.store) := by
    rw [Thread.blockStep_enter hf,b3_eval,ite_eq_left ⟨hr,low⟩]; rfl
  obtain ⟨n,t,bound,path,name,same,done_⟩ := before_transfer base hf
  have done := done_.trans block
  have found : img.func t.fn = some (ir π) := name ▸ hf
  have last : ¬t.index+1 < ((ir π).counts t.label).length := by
    intro inside; rw [Thread.step_inside found inside] at done; split at done <;> contradiction
  rw [Thread.step_last found last] at done
  obtain ⟨_,out⟩ := Thread.transfer_eq_done done
  have under := path.append stack
  have hloc (hi : ExpiryLocalImage img) : ExpiryLocal img.code base.cursor.body := hi "close" _ 3 _ hf rfl
  have seg := segment_returned (tid := tid) (s := stack) (S := closeSpec img.code) (c := (v,m)) (L := L) (obs := obs) (acc := acc) (u := t.withStack (t.stack ++ stack))
    found last (fun hi => (stepsN_expiredKernel hi (hloc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by simp only [Thread.withStack_stack,same,base,List.nil_append]) out post (fun o => closePostKept o)
  change n ≤ 2 at bound
  exact (CallsInvariant.steps (t := base.withStack (base.stack ++ stack)) (fun hi => hloc hi) under seg).mono (by omega)

private theorem closeCpReady {cm v} {c : SyscallCpCall} (ready : CloseReady c.mem (closeArguments v)) (base : CallsReady c.mem)
    (P : c.Ready = fun k => CloseReady k (closeArguments v))
    (O : c.Outcome = fun k val dst => NoKvm k ∧ CloseOutcome k (closeArguments v) val dst)
    (number : c.number = Files.Close.number) (args : c.arguments = closeArguments v)
    (arg : Readable c.mem (c.rsp+8) 8) (slot : Readable c.mem c.rsp 8)
    (low : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit) : SyscallCpOk cm c := by
  have moved {k k' t} (hc : k.current = some t) (r : c.Ready k) (ph : PhaseChanged k k' t) : CloseReady k' (closeArguments v) := by
    rw [P] at r
    obtain ⟨task,phase,ht,runs,runs',rfl⟩ := ph
    exact r.setPhase hc ht runs phase runs'
  constructor
  · rw [P]; exact ready
  · exact base
  · rw [P]; exact closeReadyKept _
  · intro k k' t hc r _ ph answers
    rw [number,args,O]; have rd := moved hc r ph
    refine (close_every_of_ready _ _ answers rd).imp_right ?_
    rintro ⟨val,dst,out,run⟩; exact ⟨val,dst,⟨rd.2,out⟩,run⟩
  · intro k k' t hc r _ ph
    have rd := moved hc r ph
    obtain ⟨ans,val,dst,out,run⟩ := close_reply_exists _ _ rd profileCpu
    rw [number,args,O]; exact ⟨ans,val,dst,⟨rd.2,out⟩,run⟩
  · rw [O]; exact fun k val dst ⟨hk,out⟩ => out.memory hk
  · rw [O]; exact fun k val dst ⟨hk,out⟩ => out.processes hk
  · rw [O]; exact fun k val dst ⟨_,out⟩ => out.restart
  · rw [O]; exact fun k val dst ⟨hk,out⟩ => out.armedCount hk
  · rw [O]; intro k val dst out; have h := closedMemory out; exact memLoad_of_memory h.1 h.2 _ _
  · exact arg
  · exact slot
  · exact low

private theorem closeContinuation {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {tid acc v m stack π cap}
    (hf : img.func "close" = some (ir π)) (placed : code.Placed π img.code)
    (cp : SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code))
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => cap))
    (w : WrapperEntry img.code v m closeDepth)
    (ready : ReadyKeptApart (fun k => CloseReady k (closeArguments v)) m [wrapperFrame v closeDepth])
    (cur : m.current = some tid) (alone : TaskAlone m tid) (a : Regs) (startMem : KernelData)
    (entryFrame : KeptApart m startMem [wrapperFrame v closeDepth])
    (rsp : a[4].get 64 = v[4].get 64-8) (fd : (a[0].get 64).setWidth 32 = (v[7].get 64).setWidth 32)
    (saved : RegistersPreserved calleeSaved v a) :
    CallsSegment L tid obs (CallsEnd img (closeSpec img.code) (v,m) stack tid obs acc)
      (9+(1+callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0+1+(7+(cap+1+2)))) acc
        ⟨"close",1,0,⟨a,b1 π,startMem⟩,stack⟩ := by
  let p := v[4].get 64
  let l := π.pc code 11
  let tmp := memStore startMem (a[4].get 64-16) (0 : BitVec 64)
  let mem := memStore tmp (a[4].get 64-24) l
  let c : SyscallCpCall := ⟨cpArgs a,mem,fun k => CloseReady k (closeArguments v),
    fun k val dst => NoKvm k ∧ CloseOutcome k (closeArguments v) val dst⟩
  have s24 : a[4].get 64-16 = p-24 := by rw [rsp,BitVec.sub_sub]; rfl
  have s32 : a[4].get 64-24 = p-32 := by rw [rsp,BitVec.sub_sub]; rfl
  have cs : c.rsp = p-32 := s32
  have argAt : c.rsp+8 = p-24 := by change a[4].get 64-24+8 = _; rw [s32]; bv_omega
  have middle : KeptApart m tmp [wrapperFrame v closeDepth] := by
    dsimp only [tmp]; rw [s24]; exact storeFrame w (i := 24) (by decide) (by decide) entryFrame _
  have frame : KeptApart m c.mem [wrapperFrame v closeDepth] := by
    change KeptApart m (memStore tmp _ l) _; rw [s32]; exact storeFrame w (i := 32) (by decide) (by decide) middle _
  have W24 := entryFrame.writable (within w (i := 24) (by decide) (by decide)).1
  have W32 := middle.writable (within w (i := 32) (by decide) (by decide)).1
  have arg6 : memLoad c.mem (c.rsp+8) 64 = 0 := by
    rw [argAt]; change memLoad (memStore tmp _ l) (p-24) 64 = _
    rw [s32,memLoad_memStore_apart_kernel tmp l (within w (i := 24) (by decide) (by decide)).2.1
      (middle.apart (stackApart w (i := 24) (j := 32) (by decide) (by decide) (by decide)))]
    change memLoad (memStore startMem _ (0 : BitVec 64)) (p-24) 64 = _
    rw [s24]; exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ W24
  have pushed : memLoad c.mem c.rsp 64 = l := memLoad_memStore_kernel img.code _ _ (by decide) (by decide) _ (s32 ▸ W32)
  have args : c.arguments = closeArguments v := by
    change RawArguments.mk _ _ _ _ _ (memLoad c.mem (c.rsp+8) 64) = _
    rw [arg6]; congr 1; change BitVec.signExtend 64 ((a[0].get 64).setWidth 32) = _; rw [fd]
  have nr : c.number = Files.Close.number := by change (3 : BitVec 64) &&& 0xffffffff = _; decide +kernel
  have pres : RegistersPreserved calleeSaved a c.args := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have cur' : c.mem.current = some tid := by obtain ⟨_,eq⟩ := frame.1; rw [eq]; exact cur
  have alone' : TaskAlone c.mem tid := by obtain ⟨_,eq⟩ := frame.1; rw [eq]; exact alone
  have cl : CallsReady c.mem := by
    obtain ⟨_,eq⟩ := frame.1; rw [eq]; exact w.ready.withBacking
  have low := w.codeLow _ (placed.instr_bytes (j := 11) (bytes := [0x5a]) rfl _ (mem_codeRange _ [0x5a] 0 (by simp)))
  have cpPre := closeCpReady (cm := img.code) (c := c) (ready _ frame) cl rfl rfl nr args
    (argAt ▸ frame.readable (within w (i := 24) (by decide) (by decide)).2)
    (cs ▸ frame.readable (within w (i := 32) (by decide) (by decide)).2)
    (by rw [pushed]; simpa [l] using low)
  let start : Thread KernelData := ⟨"close",1,0,⟨a,b1 π,startMem⟩,stack⟩
  obtain ⟨j,u,bound,path,name,stk,transfer⟩ := before_transfer start hf
  have loc (hi : ExpiryLocalImage img) : ExpiryLocal img.code start.cursor.body := hi "close" _ 1 _ hf rfl
  have call : start.blockStep img = .ofOption (Thread.enterFn img "__syscall_cp" c.args c.mem (.call "close" 2 (some ⟨64,l⟩)::stack)) := by
    rw [Thread.blockStep_enter hf,b1_eval]; dsimp only
    rw [ite_eq_left (s24 ▸ W24),ite_eq_left (s32 ▸ W32)]; rfl
  change j ≤ 9 at bound
  apply (CallsSegment.mono (m := 9+_) · (Nat.add_le_add_right bound _))
  apply CallsInvariant.steps loc path
  apply SatisfiesCalls.call_cont (L := L) cp (c := c) (limit := 0) (by exact Nat.le_refl 0) ⟨rfl,rfl,cpPre⟩ cur' alone'
    (fun h => (stepsN_expiredKernel h (loc h) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (transfer.trans (by simpa only [name,stk] using call))
  · intro o rs post
    have low18 := w.codeLow _ (placed.instr_bytes (j := 18) (bytes := [0x48]) rfl _ (mem_codeRange _ [0x48] 0 (by simp)))
    let link := π.pc code 18
    obtain ⟨r0,r8,wr,hp,next⟩ := closeHandoff w frame s32 (saved.trans pres) nr args (fun _ _ _ h => h)
      (link := link) (by simpa [link] using low18) post
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tag,_⟩ := post
    have accept : Frame.accepts (some ⟨64,l⟩) o.tag = true := by rw [tag,pushed]; simp [Frame.accepts]
    let start2 : Thread KernelData := ⟨"close",2,0,⟨o.values,b2 π,o.store⟩,stack⟩
    refine ⟨start2,?_,?_⟩
    · rw [name,stk,Thread.ret_call_of_accepts accept,Thread.enter_of_blocks hf (body := b2 π) rfl]; rfl
    let args2 := retArgs o.values o.store
    let mem2 := retMem o link
    let stack2 := Frame.call "close" 3 (some ⟨64,link⟩) :: stack
    obtain ⟨e,_,he,_⟩ := ret _ _ _ hp
    change Thread.enterFn img "__syscall_ret" args2 mem2 [] = some e at he
    have entered : Thread.enterFn img "__syscall_ret" args2 mem2 stack2 = some (e.withStack stack2) := by
      rw [Thread.enterFn_stack (stack := []) stack2,he]; rfl
    have step : start2.blockStep img = .next (e.withStack stack2) := by
      rw [Thread.blockStep_enter hf,b2_eval]; dsimp only
      rw [ite_eq_left r0,ite_eq_left r8,ite_eq_left wr]
      change Thread.Outcome.ofOption (Thread.enterFn img "__syscall_ret" args2 mem2 stack2) = _
      rw [entered]; rfl
    have between := StepsN.of_blockStep hf step
    change StepsN img 7 start2 _ at between
    apply CallsInvariant.steps (fun h => h "close" _ 2 _ hf rfl) between
    apply CallsInvariant.of_satisfies ret bounded hp entered
    intro out hpost
    obtain ⟨accepted,retRead,retLow,closed⟩ := next out hpost
    refine ⟨_,?_,returnBlock hf retRead retLow closed⟩
    rw [Thread.ret_call_of_accepts accepted,Thread.enter_of_blocks hf (body := b3 π) rfl]; rfl
  · intro _ _ _ h; exact False.elim h

@[vm_spec "close"]
theorem close_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "close" = some ⟨fn, π⟩) (placed : code.Placed π img.code)
    (_linked : closeEnv.Linked π img.code) (holds : closeEnv.HoldsCalls img π) :
    SatisfiesCalls img "close" (closeSpec img.code) := by
  have hf : img.func "close" = some (ir π) := Image.func_of_entry entry
  obtain ⟨⟨aio,cp,ret,_⟩,⟨cap,bounded⟩,n,aioBound⟩ := holds
  let reserve := 9+(1+callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0+1+(7+(cap+1+2)))
  refine fun _ => ⟨2+(n+1+reserve),?_⟩
  rintro ⟨_,_⟩ v m _ ⟨rfl,rfl,w,ready⟩ stack
  let start : Thread KernelData := ⟨"close",0,0,⟨v,b0 π,m⟩,stack⟩
  have entered : Thread.enterFn img "close" v m stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start,entered,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let link := π.pc code 2
  let mem := memStore m (v[4].get 64-16) link
  let a := aioArgs v
  have ⟨wr,rd⟩ := within w (i := 16) (by decide) (by decide)
  change Writable img.code m (v[4].get 64-16) 8 at wr
  have frame : KeptApart m mem [wrapperFrame v closeDepth] := storeFrame w (i := 16) (by decide) (by decide) (.refl _ _) _
  have pushed : memLoad mem (a[4].get 64) 64 = link := memLoad_memStore_kernel img.code _ _ (by decide) (by decide) _ wr
  have low := w.codeLow _ (placed.instr_bytes (j := 2) (bytes := [0x48]) rfl _ (mem_codeRange _ [0x48] 0 (by simp)))
  have hp : aioCloseSpec.pre (a,mem) a mem := ⟨rfl,rfl,frame.readable rd,by rw [pushed]; simpa [link] using low⟩
  obtain ⟨e,_,he,_⟩ := aio _ _ _ hp
  change Thread.enterFn img "__aio_close" a mem [] = some e at he
  let stack' := Frame.call "close" 1 (some ⟨64,link⟩) :: stack
  have he' : Thread.enterFn img "__aio_close" a mem stack' = some (e.withStack stack') := by
    rw [Thread.enterFn_stack (stack := []) stack',he]; rfl
  have step : start.blockStep img = .next (e.withStack stack') := by
    rw [Thread.blockStep_enter hf,b0_eval]; dsimp only; rw [ite_eq_left wr]
    change Thread.Outcome.ofOption (Thread.enterFn img "__aio_close" a mem stack') = _
    rw [he']; rfl
  have path :=  StepsN.of_blockStep hf step
  change StepsN img 2 start _ at path
  apply CallsInvariant.steps (fun h => h.enterFn entered) path
  apply CallsInvariant.of_satisfies aio aioBound hp he'
  intro out hout
  obtain ⟨rax,r4,regs,tag,store⟩ := hout
  change out.tag = some ⟨64,memLoad mem (a[4].get 64) 64⟩ at tag
  have accepted : Frame.accepts (some ⟨64,link⟩) out.tag = true := by rw [tag,pushed]; simp [Frame.accepts]
  have rsp : out.values[4].get 64 = v[4].get 64-8 := by rw [r4]; change v[4].get 64-16+8 = _; bv_omega
  have fd : (out.values[0].get 64).setWidth 32 = (v[7].get 64).setWidth 32 := by
    rw [rax]; change (((v[7].get 64).setWidth 32).setWidth 64).setWidth 32 = _; simp
  have first : RegistersPreserved calleeSaved v a := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have keep : RegistersPreserved calleeSaved a out.values := by
    have apart : ∀ i : Fin Reg.count, i ∈ calleeSaved → i.val ∉ [0,4] := by decide +kernel
    exact fun i hi => regs i (apart i hi)
  refine ⟨_,?_,closeContinuation hf placed cp ret bounded w ready taskEntry.current taskEntry.alone out.values out.store (store ▸ frame) rsp fd (first.trans keep)⟩
  rw [Thread.ret_call_of_accepts accepted,Thread.enter_of_blocks hf (body := b1 π) rfl]; rfl

example : CloseContract := close_satisfies
end LinuxUserProofs.Musl
