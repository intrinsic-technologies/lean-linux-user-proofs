import LinuxUserProofs.Musl.InitLibc.SecurePath
import LinuxUserProofs.VM.ReplyCurrent
import LinuxUserProofs.Musl.InitLibc.SecureTrace

namespace LinuxUserProofs.Musl.InitLibc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_libc

abbrev Regs := Values Value Reg.count

abbrev secureBlock (b : Nat) (body : Body KernelData) (v : Regs)
    (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__init_libc", b, 0, ⟨v, body, m⟩, stack⟩

private theorem branch {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (b n : Nat)
    (body next : Body KernelData) (hn : (ir π).blocks n = some next)
    (v : Regs) {w : Regs} (m : KernelData) {out : KernelData} (stack : List (Frame KernelData))
    (ev : body.eval (dialect img.code) v m = .jump ⟨.local n,w,out⟩) :
    StepsN img (max 1 ((ir π).counts b).length) (secureBlock b body v m stack)
      (secureBlock n next w out stack) := by
  apply StepsN.of_blockStep (t := secureBlock b body v m stack) hf
  rw [Thread.blockStep_enter hf,ev,Thread.transfer_jump_local,Thread.enter_of_blocks hf hn]
  rfl

abbrev frameRegs : List (Fin Reg.count) := 4 :: calleeSaved
abbrev loopRegs : List (Fin Reg.count) := [2,6,7,8,9] ++ frameRegs

structure SecurePollAt (c : InitLibcCall) (k : KernelData) : Prop where
  readable : SecurePollReadable k c.frame
  access : AccessOk k .read c.frame.toNat 24 ∧ AccessOk k .write c.frame.toNat 24
  noFile : ∃ sp, k.currentSpace? = some sp ∧ NoFilePages sp c.frame.toNat 24
  limit : ∃ proc lim, k.currentProcess? = some proc ∧ proc.limits.get? RLIMIT_NOFILE = some lim
  targets : ∃ tab, ∃ rd : Poll.Entry → FileOperations.PollReadiness, k.currentFileTable? = some tab ∧ PollTargetsOk k tab stdPollEntries ∧
    ∀ e ∈ stdPollEntries, ∀ ctx, (Poll.readiness k tab e).run ctx = .ok (rd e,ctx)

theorem SecurePollAt.ready {c k a} (h : SecurePollAt c k) (args : c.PollArgs a)
    (input : c.StdPollInput k) (refs : k.allKvmReferenced = true) :
    ∃ sp lim rd, PollReady k a sp lim stdPollBytes rd := by
  obtain ⟨sp,hs,pfd⟩ := input
  obtain ⟨sp',hs',noFile⟩ := h.noFile
  cases Option.some.inj (hs.symm.trans hs')
  obtain ⟨p,lim,hp,hl⟩ := h.limit
  obtain ⟨t,rd,ht,targets,reads⟩ := h.targets
  have count : (a.arg2.setWidth 32).toNat = 3 := by rw [args.2.1]; rfl
  refine ⟨sp,lim,rd,hs,⟨p,hp,hl⟩,?_,?_,?_,?_,?_,?_,?_,?_,refs⟩
  · rw [args.2.2]; rfl
  · rw [count]; decide
  · rw [count]; decide
  · rw [args.1,count]; exact h.access.1
  · rw [args.1,count]; exact h.access.2
  · rw [args.1,count]; exact pfd
  · rw [count]; exact ⟨t,ht,reads,targets⟩
  · rw [args.1,count]; exact noFile

noncomputable def pollSetupStore (m : KernelData) (p : BitVec 64) : KernelData :=
  memStore (memStore (memStore (memStore m (p+16) (0 : BitVec 64))
    p (0 : BitVec 128)) (p+16) (2 : BitVec 32)) (p+8) (1 : BitVec 32)

private theorem writablePfd {code : CodeMap} {m : KernelData} {p : BitVec 64}
    (h : Writable code m p 24) (i n : Nat) (fit : i+n ≤ 24) (inside : i < 24) :
    Writable code m (p+BitVec.ofNat 64 i) n := by
  have off := LinuxUserProofs.toNat_add_ofNat h.1 inside
  exact h.sub (by omega) (by omega)

theorem pollSetup {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (v : Regs) (m : KernelData)
    (stack : List (Frame KernelData)) (c : InitLibcCall) (sp : v[4].get 64 = c.frame)
    (wr : Writable img.code m c.frame 24) (aligned : c.frame.toNat % 16 = 0) :
    ∃ w, StepsN img 9 (secureBlock 21 (b21 π) v m stack)
      (secureBlock 22 (b22 π) w (pollSetupStore m c.frame) stack) ∧
      callNumber w = Poll.number ∧ c.PollArgs (callArguments w) ∧ RegistersPreserved frameRegs v w := by
  let p := c.frame
  have w8 : Writable img.code m (p+16) 8 := writablePfd wr 16 8 (by decide) (by decide)
  have w4 : Writable img.code m (p+16) 4 := writablePfd wr 16 4 (by decide) (by decide)
  have w4' : Writable img.code m (p+8) 4 := writablePfd wr 8 4 (by decide) (by decide)
  have w16 : Writable img.code m p 16 := wr.sub (Nat.le_refl _) (by dsimp [p]; omega)
  refine ⟨?_,branch hf 21 22 _ _ rfl v m stack ?step,?_,?_,?_⟩
  case step =>
    rw [b21_eval,sp]
    dsimp only
    iterate 4 apply Eq.trans (ite_eq_left ?_)
    all_goals first | rfl | exact w8 | exact ⟨w16.memStore .., aligned⟩ |
      exact (w4.memStore ..).memStore .. | exact ((w4'.memStore ..).memStore ..).memStore ..
  · change (7 : BitVec 64) &&& 0xffffffff = 7; decide +kernel
  · exact ⟨rfl,rfl,rfl⟩
  · unfold frameRegs calleeSaved; program_keep <;> subst_vars <;> rfl


private theorem setupByte {cm : CodeMap} {m : KernelData} {p : BitVec 64}
    (wr : Writable cm m p 24) (off i : Nat) {n : Nat} (v : BitVec n)
    (width : n ≤ 128) (range : off+n/8 ≤ 24) (start : off < 24) (hi : i < 24) :
    memByte (memStore m (p+BitVec.ofNat 64 off) v) (p+BitVec.ofNat 64 i) =
      if off ≤ i ∧ i < off+n/8 then storedByte v (i-off) else memByte m (p+BitVec.ofNat 64 i) := by
  have w := writablePfd wr off (n/8) range start
  have addr := LinuxUserProofs.toNat_add_ofNat wr.1 hi
  have source := LinuxUserProofs.toNat_add_ofNat wr.1 start
  split
  · rename_i inside
    have eq : (p+BitVec.ofNat 64 off) + BitVec.ofNat 64 (i-off) = p+BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add,show off+(i-off) = i by omega]
    rw [←eq]
    exact memByte_memStore_kernel cm m _ v width w _ (by omega)
  · rename_i outside
    apply memByte_memStore_apart_kernel m v (by have := wr.1; omega)
    intro x hx j hj cell lhs rhs
    have ex : x = 0 := by omega
    subst x
    rw [show p + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 i from BitVec.add_zero _] at lhs
    have e := (Memory.location_offset_eq _ _ _ lhs).symm.trans (Memory.location_offset_eq _ _ _ rhs)
    rw [addr,LinuxUserProofs.toNat_add_ofNat w.1 hj,source] at e
    change _ % 4096 = _ % 4096 at e
    omega

theorem pollSetupWords {cm : CodeMap} {m : KernelData} {p : BitVec 64}
    (wr : Writable cm m p 24) (j : Nat) (hj : j < 3) :
    memLoad (pollSetupStore m p) (p+BitVec.ofNat 64 (8*j)) 64 = BitVec.ofNat 64 j := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  have bound : 8*j+i < 24 := by omega
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  let a := memStore m (p+16) (0 : BitVec 64)
  let b := memStore a p (0 : BitVec 128)
  let d := memStore b (p+16) (2 : BitVec 32)
  have wa : Writable cm a p 24 := wr.memStore ..
  have wb : Writable cm b p 24 := wa.memStore ..
  have wd : Writable cm d p 24 := wb.memStore ..
  have last := setupByte wd 8 _ (1 : BitVec 32) (by decide) (by decide) (by decide) bound
  have second := setupByte wb 16 _ (2 : BitVec 32) (by decide) (by decide) (by decide) bound
  have first := setupByte wa 0 _ (0 : BitVec 128) (by decide) (by decide) (by decide) bound
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at first
  have high := setupByte wr 16 _ (0 : BitVec 64) (by decide) (by decide) (by decide) bound
  have done_ (j : Fin 3) (i : Fin 8) :
      (let x := 8*j.val+i.val
       if 8 ≤ x ∧ x < 12 then storedByte (1 : BitVec 32) (x-8)
       else if 16 ≤ x ∧ x < 20 then storedByte (2 : BitVec 32) (x-16)
       else if x < 16 then storedByte (0 : BitVec 128) x
       else storedByte (0 : BitVec 64) (x-16)) = storedByte (BitVec.ofNat 64 j.val) i.val := by
    revert j i; decide +kernel
  have simplify (x : Nat) (hx : x < 24) (original : UInt8) :
      (if 0 ≤ x ∧ x < 0+128/8 then storedByte (0 : BitVec 128) (x-0)
       else if 16 ≤ x ∧ x < 16+64/8 then storedByte (0 : BitVec 64) (x-16) else original) =
      if x < 16 then storedByte (0 : BitVec 128) x else storedByte (0 : BitVec 64) (x-16) := by
    by_cases small : x < 16 <;> simp [small,show 16 ≤ x ↔ ¬x<16 by omega,hx]
  exact last.trans (by rw [show memByte d _ = _ from second,show memByte b _ = _ from first,show memByte a _ = _ from high,simplify _ bound]; exact done_ ⟨j,hj⟩ ⟨i,hi⟩)

def SecureSegment : Prop :=
  ∀ {img : Image KernelData} {π : Placement} {K} {L : Lifting img K} {tid}
    {α : Type} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (acc : List α) (budget : Nat) (c : InitLibcCall) (v : Regs) (k : KernelData)
    (stack : List (Frame KernelData)),
    let s := InitLibcSyms.of π
    img.entry "__init_libc" = some ⟨fn,π⟩ → code.Placed π img.code →
    v[4].get 64 = c.frame → c.frame.toNat % 16 = 0 →
    Readable k c.frame 24 → Writable img.code k c.frame 24 →
    Writable img.code k (s.tls.libc+2) 1 →
    SecurePollAt c k → SecureOpenAt s k → CallsReady k → k.current = some tid →
    CStringAt k s.devNull devNullPath → Apart k s.devNull (devNullPath.length+1) c.frame 24 →
    InitLibcCall.SecureFilesKept c.mem k →
    (∃ task proc, StagedKillAlone k tid task proc ∧ task.clearChildTid = s.tls.threadListLock ∧
      proc.groupExit = none ∧ Engine.forcedHandler proc task Signal.SIGSEGV = none) →
    (∀ (w : Regs) (out : KernelData) suffix (task : Task), w[4].get 64 = c.frame → RegistersPreserved calleeSaved v w →
      BytesKeptApart k out (c.secureWrites s) → memLoad out (s.tls.libc+2) 8 = 1 →
      StdFdsOpen out → out.task? tid = some task → task.clearChildTid = s.tls.threadListLock →
      c.SecureDone s suffix (some out) →
      (∃ sp rest, suffix = sp :: rest ∧ CallsKeptApart k sp.1.external tid id [(c.frame,24)]) →
      CallsSegment L tid obs Q budget (acc ++ callsObserved obs suffix) (secureBlock 36 (b36 π) w out stack)) →
    (∀ (fromOpen : Bool) w out suffix task proc, StagedKillAlone out tid task proc →
      proc.groupExit = none → Engine.forcedHandler proc task Signal.SIGSEGV = none →
      task.clearChildTid = s.tls.threadListLock → c.SecureCrashed s suffix (some out) →
      (∃ sp rest, suffix = sp :: rest ∧ CallsKeptApart k sp.1.external tid id [(c.frame,24)]) →
      CallsSegment L tid obs Q budget (acc ++ callsObserved obs suffix)
        (secureBlock (if fromOpen then 34 else 28) (if fromOpen then b34 π else b28 π) w out stack)) →
    CallsSegment L tid obs Q (50+budget) acc (secureBlock 21 (b21 π) v k stack)

private abbrev fixedRegs : List (Fin Reg.count) := [6,7,8,9] ++ frameRegs

local macro "keep_loop" : tactic => `(tactic|
  (change RegistersPreserved [2,6,7,8,9,4,3,5,12,13,14,15,22,39,50,51,53] _ _
   program_keep <;> subst_vars <;> rfl))

section Blocks
variable {img : Image KernelData} {π : Placement}
  (hf : img.func "__init_libc" = some (ir π)) (stack : List (Frame KernelData)) (v : Regs) (k : KernelData)

include hf

private theorem pollSign :
    let bad := ((v[0].get 64).setWidth 32).msb
    ∃ w, StepsN img 2 (secureBlock 23 (b23 π) v k stack)
      (secureBlock (if bad then 28 else 24) (if bad then b28 π else b24 π) w k stack) ∧
      RegistersPreserved loopRegs v w := by
  dsimp only
  cases h : ((v[0].get 64).setWidth 32).msb <;> simp only [Bool.false_eq_true,↓reduceIte]
  · refine ⟨?_,branch hf 23 24 _ _ rfl v k stack ?move,?_⟩
    case move => rw [b23_eval,BitVec.and_self]; change (if (_ : BitVec 32).msb = true then _ else _) = _; rw [h]; rfl
    keep_loop
  · refine ⟨?_,branch hf 23 28 _ _ rfl v k stack ?move,?_⟩
    case move => rw [b23_eval,BitVec.and_self]; change (if (_ : BitVec 32).msb = true then _ else _) = _; rw [h]; rfl
    keep_loop

private theorem openStart (placed : code.Placed π img.code) :
    ∃ w, StepsN img 6 (secureBlock 24 (b24 π) v k stack) (secureBlock 30 (b30 π) w k stack) ∧
      w[2].get 64 = v[7].get 64 ∧ w[8].get 64 = v[4].get 64+24 ∧
      w[9].get 64 = 2 ∧ DevNullOpenArgs (InitLibcSyms.of π) (callArguments w) ∧
      RegistersPreserved frameRegs v w := by
  have addr : π.pc code 80 + 7 + (π.rel32 code 10).signExtend 64 = (InitLibcSyms.of π).devNull :=
    placed.pcrel_eq_sym (r := 10) (rl := ⟨0x186,.pc32,".LC1",-4⟩) rfl (.inl rfl) (by decide)
  refine ⟨?_,branch hf 24 30 _ _ rfl v k stack ?move,?_,?_,?_,?_,?_⟩
  case move => rw [b24_eval,addr]
  all_goals first | rfl | exact ⟨rfl,rfl⟩ | (unfold frameRegs calleeSaved; program_keep <;> subst_vars <;> rfl)

private theorem openGuard (rd : Readable k (v[2].get 64+6) 1) :
    let clear := memLoad k (v[2].get 64+6) 8 &&& 32 = 0
    ∃ w, StepsN img 2 (secureBlock 30 (b30 π) v k stack)
      (secureBlock (if clear then 29 else 31) (if clear then b29 π else b31 π) w k stack) ∧
      RegistersPreserved loopRegs v w := by
  dsimp only
  by_cases h : memLoad k (v[2].get 64+6) 8 &&& 32 = 0
  · rw [ite_eq_left h,ite_eq_left h]
    refine ⟨?_,branch hf 30 29 _ _ rfl v k stack ?move,?_⟩
    case move => rw [b30_eval,ite_eq_left rd,h]; rfl
    keep_loop
  · rw [ite_eq_right h,ite_eq_right h]
    refine ⟨?_,branch hf 30 31 _ _ rfl v k stack ?move,?_⟩
    case move =>
      rw [b30_eval,ite_eq_left rd]
      rw [ite_eq_right (show ¬(testFlags (memLoad k (v[2].get 64+6) 8 &&& 32)).ZF.getD false = true from fun hi => h (beq_iff_eq.mp hi))]
    keep_loop

private theorem openNumber (nr : v[9].get 64 = 2) :
    ∃ w, StepsN img 1 (secureBlock 31 (b31 π) v k stack) (secureBlock 32 (b32 π) w k stack) ∧
      callNumber w = Open.number ∧ RegistersPreserved loopRegs v w := by
  refine ⟨?_,branch hf 31 32 _ _ rfl v k stack ?move,?_,?_⟩
  case move => rw [b31_eval,nr]
  · change (2 : BitVec 64) &&& 0xffffffff = 2; decide +kernel
  keep_loop

private theorem openSign :
    let bad := (v[0].get 64).msb
    ∃ w, StepsN img 2 (secureBlock 33 (b33 π) v k stack)
      (secureBlock (if bad then 34 else 29) (if bad then b34 π else b29 π) w k stack) ∧
      RegistersPreserved loopRegs v w := by
  dsimp only
  cases h : (v[0].get 64).msb <;> simp only [Bool.false_eq_true,↓reduceIte]
  · refine ⟨?_,branch hf 33 29 _ _ rfl v k stack ?move,?_⟩
    case move => rw [b33_eval,BitVec.and_self]; change (if (!(_ : BitVec 64).msb) = true then _ else _) = _; rw [h]; rfl
    keep_loop
  · refine ⟨?_,branch hf 33 34 _ _ rfl v k stack ?move,?_⟩
    case move => rw [b33_eval,BitVec.and_self]; change (if (!(_ : BitVec 64).msb) = true then _ else _) = _; rw [h]; rfl
    keep_loop

private theorem advanceCursor :
    let last := v[8].get 64 = v[2].get 64+8
    ∃ w, StepsN img 3 (secureBlock 29 (b29 π) v k stack)
      (secureBlock (if last then 35 else 30) (if last then b35 π else b30 π) w k stack) ∧
      w[2].get 64 = v[2].get 64+8 ∧ RegistersPreserved fixedRegs v w := by
  dsimp only
  by_cases last : v[8].get 64 = v[2].get 64+8
  · rw [ite_eq_left last,ite_eq_left last]
    refine ⟨?_,branch hf 29 35 _ _ rfl v k stack ?move,?_,?_⟩
    case move => rw [b29_eval,cmpSpec_ZF,ite_eq_left (beq_iff_eq.mpr last)]
    · rfl
    change RegistersPreserved [6,7,8,9,4,3,5,12,13,14,15,22,39,50,51,53] _ _
    program_keep <;> subst_vars <;> rfl
  · rw [ite_eq_right last,ite_eq_right last]
    refine ⟨?_,branch hf 29 30 _ _ rfl v k stack ?move,?_,?_⟩
    case move => rw [b29_eval,cmpSpec_ZF,ite_eq_right (fun h => last (beq_iff_eq.mp h))]
    · rfl
    change RegistersPreserved [6,7,8,9,4,3,5,12,13,14,15,22,39,50,51,53] _ _
    program_keep <;> subst_vars <;> rfl

private theorem setSecure (placed : code.Placed π img.code)
    (write : Writable img.code k ((InitTlsSyms.of π).libc+2) 1) :
    ∃ w, StepsN img 1 (secureBlock 35 (b35 π) v k stack)
      (secureBlock 36 (b36 π) w (memStore k ((InitTlsSyms.of π).libc+2) (1 : BitVec 8)) stack) ∧
      RegistersPreserved frameRegs v w := by
  have addr : π.pc code 99 + 7 + (π.rel32 code 11).signExtend 64 = (InitTlsSyms.of π).libc+2 :=
    placed.pcrel_eq_sym_add (r := 11) (rl := ⟨0x1ce,.pc32,"__libc",-3⟩) rfl (.inl rfl) (by decide)
  refine ⟨?_,branch hf 35 36 _ _ rfl v k stack ?move,?_⟩
  case move => rw [b35_eval,addr]; dsimp only; rw [ite_eq_left write]
  unfold frameRegs calleeSaved; program_keep <;> subst_vars <;> rfl

end Blocks

abbrev siteLabel (opened : Bool) := if opened then 32 else 22
abbrev contLabel (opened : Bool) := if opened then 33 else 23
noncomputable abbrev siteBody (π : Placement) (opened : Bool) := if opened then b32 π else b22 π
noncomputable abbrev contBody (π : Placement) (opened : Bool) := if opened then b33 π else b23 π

private theorem kernelSite {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (opened : Bool) :
    SysCall img "__init_libc" (ir π) (siteLabel opened) (contLabel opened) := by
  cases opened <;> refine ⟨Image.func_of_entry entry,⟨rfl,_,rfl,rfl⟩,_,Image.blockAddr_of_entry entry _,?_⟩
  · rw [Image.blockAddr_of_entry entry]; change some (π.base+0x16c) = some (π.base+0x16a+2); rw [BitVec.add_assoc]; rfl
  · rw [Image.blockAddr_of_entry entry]; change some (π.base+0x1c4) = some (π.base+0x1c2+2); rw [BitVec.add_assoc]; rfl

private theorem kernelEnter {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (opened : Bool) (v : Regs) (k : KernelData)
    (stack : List (Frame KernelData)) :
    ∃ raw, (secureBlock (siteLabel opened) (siteBody π opened) v k stack).step img =
      .kernel raw k (.block "__init_libc" (siteLabel opened) (contLabel opened) stack) ∧
      callNumber raw = callNumber v ∧ callArguments raw = callArguments v ∧
      RegistersPreserved loopRegs v raw := by
  cases opened
  all_goals
    refine ⟨?_,?move,?_,?_,?_⟩
    case move =>
      rw [Thread.step_last (t := secureBlock _ _ v k stack) hf (by change ¬1 < 1; decide)]
      first
      | change Thread.transfer img _ _ _ ((b22 π).eval _ v k) = _
        rw [b22_eval]; rfl
      | change Thread.transfer img _ _ _ ((b32 π).eval _ v k) = _
        rw [b32_eval]; rfl
    all_goals first | rfl | keep_loop

theorem inlineRepair {img : Image KernelData} {π : Placement} {K} {L : Lifting img K}
    {tid} {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {Q : List α → Thread KernelData → Prop} {budget : Nat}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (opened : Bool) (stack : List (Frame KernelData))
    (v : Regs) (k : KernelData) (nr : BitVec 64) (num : callNumber v = nr)
    (P : RawArguments → Prop) (params : ∀ a : RawArguments, a.arg1 = (callArguments v).arg1 →
      a.arg2 = (callArguments v).arg2 → a.arg3 = (callArguments v).arg3 → P a)
    (R : KernelData → BitVec 64 → KernelData → Prop)
    (every : ∀ mid pending a, P a → TimersExpired k mid → PhaseChanged mid pending tid → pending.current = some tid →
      CurrentQuiet pending ∧ (∀ a, ¬HandlerAt pending tid a) ∧
      (∃ ans val dst, Syscalls.execute pending nr a ans profileCpu = .ok ⟨.returns val,dst,[]⟩) ∧
      ∀ ans, (∃ e, Syscalls.execute pending nr a ans profileCpu = .error (.input e)) ∨
        ∃ val dst, R pending val dst ∧ Syscalls.execute pending nr a ans profileCpu = .ok ⟨.returns val,dst,[]⟩)
    (effect : ∀ pending val dst, R pending val dst → dst.current = pending.current ∧ dst.tasks = pending.tasks ∧
      dst.spaces = pending.spaces ∧ (∀ sp, pending.currentSpace? = some sp → ∀ byte ∈ img.code,
        Memory.byte sp dst.backing byte.1.toNat = Memory.byte sp pending.backing byte.1.toNat) ∧
      dst.processes = pending.processes ∧ armedCount dst ≤ armedCount pending ∧
      Errno.restartCode? val = none)
    (tail : ∀ mid (s : KernelState) a ans val dst scope out, TimersExpired k mid → PhaseChanged mid s.external tid →
      s.external.current = some tid → P a → MadeCall s nr (· = a) →
      Syscalls.execute s.external nr a ans profileCpu = .ok ⟨.returns val,dst,[]⟩ →
      R s.external val dst → PhaseChanged dst out tid → scope[0] = (⟨64,val⟩ : Value) →
      RegistersPreserved loopRegs v scope →
      CallsSegment L tid obs Q budget (acc ++ obs s (.reply ans))
        (secureBlock (contLabel opened) (contBody π opened) scope out stack)) :
    CallsSegment L tid obs Q (budget+2) acc (secureBlock (siteLabel opened) (siteBody π opened) v k stack) := by
  let Raw := fun raw : Regs => callNumber raw = nr ∧ callArguments raw = callArguments v ∧ RegistersPreserved loopRegs v raw
  apply CallsInvariant.inlineSyscall (kernelSite entry opened) Raw
  · intro data _
    obtain ⟨r,step,n,a,p⟩ := kernelEnter (Image.func_of_entry entry) opened v data stack
    exact ⟨r,⟨n.trans num,a,p⟩,step⟩
  rintro raw ⟨n,a,p⟩ y regs mid hc
  have arg : P (callArguments regs) := by
    apply params
    all_goals rw [←a]
    · exact congrArg (Value.get 64) (hc.live 7 (by decide) (show Live (live (siteLabel opened)) 7 by cases opened <;> decide +kernel))
    · exact congrArg (Value.get 64) (hc.live 6 (by decide) (show Live (live (siteLabel opened)) 6 by cases opened <;> decide +kernel))
    · exact congrArg (Value.get 64) (hc.live 2 (by decide) (show Live (live (siteLabel opened)) 2 by cases opened <;> decide +kernel))
  have number := hc.number.trans n
  obtain ⟨quiet,noHandler,⟨ans₀,val₀,dst₀,exists_⟩,classify⟩ := every mid y.machine.external _ arg hc.ready hc.phase hc.pending.current
  have handle (ans : List Answer) :
      (linuxUserVM img K).step y (.reply ans) = .reject ∨
      ∃ val dst scope z, Syscalls.execute y.machine.external nr (callArguments regs) ans profileCpu = .ok ⟨.returns val,dst,[]⟩ ∧
        R y.machine.external val dst ∧ ReturnedRegs regs val scope ∧
        CallReturns L y ans tid "__init_libc" (contLabel opened) stack (contBody π opened) dst scope z := by
    rcases classify ans with ⟨e,refused⟩ | ⟨val,dst,r,run⟩
    · exact .inl (hc.pending.reply_input quiet (number ▸ refused))
    obtain ⟨current,tasks,spaces,code,processes,_,restart⟩ := effect _ _ _ r
    obtain ⟨scope,z,saved,ret⟩ := hc.pending.reply_memory_ok_currentSpace hc.agrees quiet number run
      restart ⟨current,tasks,spaces,code⟩ processes (Image.func_of_entry entry)
      (show (ir π).blocks (contLabel opened) = some (contBody π opened) by cases opened <;> rfl)
      (Image.blockAddr_of_entry entry _) (noHandler _)
    exact .inr ⟨val,dst,scope,z,run,r,saved,ret⟩
  constructor
  · constructor
    · rcases classify ans₀ with ⟨_,rej⟩ | ⟨val,dst,r,run⟩
      · rw [exists_] at rej; cases rej
      obtain ⟨c,t,s,code,procs,_,restart⟩ := effect _ _ _ r
      obtain ⟨_,z,_,ret⟩ := hc.pending.reply_memory_ok_currentSpace hc.agrees quiet number run
        restart ⟨c,t,s,code⟩ procs (Image.func_of_entry entry)
        (show (ir π).blocks (contLabel opened) = some (contBody π opened) by cases opened <;> rfl)
        (Image.blockAddr_of_entry entry _) (noHandler _)
      exact ⟨ans₀,z,ret.step⟩
    · intro ans
      obtain reject | ⟨val,dst,scope,z,_,r,_,ret⟩ := handle ans
      · exact .inl reject
      obtain ⟨_,tasks,_,_,proc,armed,_⟩ := effect _ _ _ r
      exact .inr ⟨z,_,ret.step,ret.running,ret.onlyTask tasks hc.alone,ret.store.armedCount ▸ armed,
        ret.store.processes.trans proc⟩
  · intro ans z u step running
    obtain reject | ⟨val,dst,scope,z',run,r,returned,ret⟩ := handle ans
    · rw [reject] at step; contradiction
    rw [ret.step] at step; cases step
    rw [←ret.running.thread_eq running]
    have made := hc.pending.madeCall
    rw [number] at made
    refine tail mid y.machine _ ans val dst scope _ hc.ready hc.phase hc.pending.current arg made run r ret.store returned.1
      (p.trans ?_)
    intro i hi
    have ok : ∀ j : Fin Reg.count, j ∈ loopRegs →
        Live ((ir π).live (siteLabel opened)) j.val ∧ j.val ≠ 0 ∧ j.val ≠ 1 ∧ j.val ≠ 11 := by
      change ∀ j : Fin Reg.count, j ∈ loopRegs → Live (live (siteLabel opened)) j.val ∧ j.val ≠ 0 ∧ j.val ≠ 1 ∧ j.val ≠ 11
      cases opened <;> decide +kernel
    obtain ⟨alive,n0,n1,n11⟩ := ok i hi
    exact (returned.2 i i.isLt n0 n1 n11).trans (hc.live i i.isLt alive)

abbrev FatalReady (s : InitLibcSyms) (tid : Tid) (k : KernelData) : Prop :=
  ∃ task proc, StagedKillAlone k tid task proc ∧ task.clearChildTid = s.tls.threadListLock ∧
    proc.groupExit = none ∧ Engine.forcedHandler proc task Signal.SIGSEGV = none

structure RepairReady (s : InitLibcSyms) (tid : Tid) (k : KernelData) : Prop where
  current : k.current = some tid
  quiet : CurrentQuiet k
  handler : ∀ a, ¬HandlerAt k tid a
  opens : SecureOpenAt s k
  fatal : FatalReady s tid k

theorem RepairReady.timers {s t a b} (h : RepairReady s t a) (hist : TimersExpired a b) :
    RepairReady s t b := by
  apply ExpiryKeeps.along (P := RepairReady s t) _ hist h
  rintro k f o st dl tm found target armed ⟨cur,q,handler,op,task,proc,solo,clear,g,sig⟩
  exact ⟨cur,currentQuiet_expiredKernel q f st dl tm,fun p hit => handler p ((handlerAt_expiredKernel f st dl tm).mp hit),
    SecureOpenAt.expiryKeeps s _ _ _ _ _ _ found target armed op,task,proc,solo.expired ..,clear,g,sig⟩

theorem RepairReady.phase {s t a b} (h : RepairReady s t a) (phase : PhaseChanged a b t) :
    RepairReady s t b := by
  refine ⟨phase.current.trans h.current,phase.currentQuiet h.quiet,fun p hit => h.handler p (phase.handlerAt.mp hit),
    h.opens.phase h.current phase,?_⟩
  obtain ⟨task,proc,solo,clear,g,sig⟩ := h.fatal
  obtain ⟨old,ph,found,_,_,rfl⟩ := phase
  cases Option.some.inj (found.symm.trans solo.found)
  exact ⟨{task with phase := ph},proc,⟨by simp [task?_setTask],solo.group,toList_setTask_alone solo.alone,
    solo.robust,solo.outsideInit,solo.children,solo.modeled,solo.external,solo.notifying,solo.zombies.of_processes rfl⟩,
    clear,g,sig⟩

theorem RepairReady.backing {s t k b} (h : RepairReady s t k)
    (opens : SecureOpenAt s {k with backing := b}) : RepairReady s t {k with backing := b} := by
  obtain ⟨task,proc,solo,clear,g,sig⟩ := h.fatal
  exact ⟨h.current,h.quiet.of_tasks rfl rfl,h.handler,opens,task,proc,⟨solo.found,solo.group,solo.alone,solo.robust,
    solo.outsideInit,solo.children,solo.modeled,solo.external,solo.notifying,solo.zombies.of_processes rfl⟩,clear,g,sig⟩

private theorem RepairReady.openResult {s t k val dst} (h : RepairReady s t k)
    (r : SecureOpenResult k val dst) : RepairReady s t dst := by
  have op := h.opens.afterReply r
  cases r with
  | error _ _ eq => exact eq ▸ h
  | installed _ _ _ _ _ _ _ _ _ _ _ eq =>
    subst dst
    obtain ⟨task,proc,solo,clear,g,sig⟩ := h.fatal
    exact ⟨h.current,h.quiet.of_tasks rfl rfl,h.handler,op,task,proc,⟨solo.found,solo.group,solo.alone,solo.robust,
      solo.outsideInit,solo.children,solo.modeled,solo.external,solo.notifying,solo.zombies.of_processes rfl⟩,clear,g,sig⟩

theorem carryFiles {last a b : KernelData}
    (h : InitLibcCall.SecureFilesKept last a) (hist : TimersExpired a b) :
    InitLibcCall.SecureFilesKept last b := by
  apply ExpiryKeeps.along (P := InitLibcCall.SecureFilesKept last) _ hist h
  rintro k file opened st dl tm hf ht hd ⟨proc,procs,tables,mid,history,files⟩
  refine ⟨proc,procs,tables,_,history.appendExpiry tm (files ▸ hf) ht hd,?_⟩
  exact congrArg (fun fs => (expiredKernel ({k with openFiles := fs}) file st dl tm).openFiles) files

theorem phaseFiles {last a b : KernelData} {tid} (cur : a.current = some tid)
    (h : InitLibcCall.SecureFilesKept last a) (ph : PhaseChanged a b tid) :
    InitLibcCall.SecureFilesKept last b ∧ b.currentFileTable? = a.currentFileTable? := by
  obtain ⟨task,p,found,_,_,rfl⟩ := ph
  have ht : a.currentTask? = some task := by simp [KernelData.currentTask?,cur,found]
  have ht' : (a.setTask tid {task with phase := p}).currentTask? = some {task with phase := p} := by
    simp [KernelData.currentTask?,cur,task?_setTask]
  refine ⟨⟨?_,h.2⟩,?_⟩
  · apply Eq.trans _ h.1
    simp only [KernelData.currentProcess?,ht',ht,Option.bind_some]; rfl
  · simp only [KernelData.currentFileTable?,ht',ht,Option.bind_some]; rfl

theorem timerTable {a b : KernelData} (h : TimersExpired a b) : b.currentFileTable? = a.currentFileTable? := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem readAt {a b : KernelData} (view : b.currentSpace? = a.currentSpace?) {p n}
    (rd : Readable a p n) : Readable b p n := ⟨rd.1,rd.2.of_space (congrArg (·.getD {}) view)⟩

theorem writeAt {a b : KernelData} (view : b.currentSpace? = a.currentSpace?) {cm p n}
    (wr : Writable cm a p n) : Writable cm b p n :=
  ⟨wr.1,wr.2.1.of_space (congrArg (·.getD {}) view),fun x hx => (wr.2.2 x hx).of_space (congrArg (·.getD {}) view)⟩

theorem setupFrame {k : KernelData} {p : BitVec 64} (low : p.toNat+24 ≤ Memory.userLimit) :
    let dst := pollSetupStore k p
    dst = {k with backing := dst.backing} ∧ dst.backing.nextPage = k.backing.nextPage ∧
      LoadsKept k k dst [(p,24)] := by
  let a := memStore k (p+16) (0 : BitVec 64)
  let b := memStore a p (0 : BitVec 128)
  let d := memStore b (p+16) (2 : BitVec 32)
  dsimp only
  constructor
  · unfold pollSetupStore
    obtain ⟨_,h1⟩ := memStore_kernel_eq k (p+16) (0 : BitVec 64)
    obtain ⟨_,h2⟩ := memStore_kernel_eq a p (0 : BitVec 128)
    obtain ⟨_,h3⟩ := memStore_kernel_eq b (p+16) (2 : BitVec 32)
    obtain ⟨_,h4⟩ := memStore_kernel_eq d (p+8) (1 : BitVec 32)
    change memStore d _ _ = _
    rw [h4]; dsimp only [d] at *; rw [h3]; dsimp only [b] at *; rw [h2]; dsimp only [a] at *; rw [h1]
  · constructor
    · unfold pollSetupStore; simp only [nextPage_memStore]
    · intro q n l away
      have apart : Apart k q (n/8) p 24 := away _ (List.mem_singleton_self _)
      have part (j count : Nat) (fit : j+count ≤ 24) (hj : j < 24) :
          Apart k q (n/8) (p+BitVec.ofNat 64 j) count := by
        have addr := LinuxUserProofs.toNat_add_ofNat low hj
        exact apart.sub low (by omega) (by omega)
      have a16 := part 16 8 (by decide) (by decide)
      have b0 := apart.sub (b := p) (k := 16) low (Nat.le_refl _) (by omega)
      have d16 := part 16 4 (by decide) (by decide)
      have e8 := part 8 4 (by decide) (by decide)
      unfold pollSetupStore
      rw [memLoad_memStore_apart_kernel _ _ l (e8.of_space (by simp only [space_memStore])),
        memLoad_memStore_apart_kernel _ _ l (d16.of_space (by simp only [space_memStore])),
        memLoad_memStore_apart_kernel _ _ l (b0.of_space (by simp only [space_memStore])),memLoad_memStore_apart_kernel _ _ l a16]

theorem pathAfterPfd {k dst : KernelData} {p addr : BitVec 64}
    (sp : dst.currentSpace? = k.currentSpace?) (keep : LoadsKept k k dst [(p,24)])
    (str : CStringAt k addr devNullPath) (apart : Apart k addr (devNullPath.length+1) p 24) :
    CStringAt dst addr devNullPath := by
  have byte (i : Nat) (hi : i < devNullPath.length+1) : memLoad dst (addr+BitVec.ofNat 64 i) 8 =
      memLoad k (addr+BitVec.ofNat 64 i) 8 := by
    have pos := LinuxUserProofs.toNat_add_ofNat str.1.1 hi
    have low := str.1.1
    apply keep _ 8 (by change _ + 1 ≤ _; omega)
    intro w hw; cases List.mem_singleton.mp hw
    exact (apart.symm.sub low (by omega) (by omega)).symm
  exact ⟨readAt sp str.1,fun i hi => ⟨(str.2.1 i hi).1,(byte i (by omega)).trans (str.2.1 i hi).2⟩,
    (byte _ (by omega)).trans str.2.2⟩

def AfterPoll : Prop :=
  ∀ {img : Image KernelData} {π : Placement} {K} {L : Lifting img K} {tid}
    {α : Type} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (acc : List α) (budget : Nat) (c : InitLibcCall) (v21 : Regs) (k21 : KernelData)
    (stack : List (Frame KernelData)) (v : Regs) (k : KernelData)
    (sp : KernelState × Decision) (vp : BitVec 64) (kp : KernelData),
    let s := InitLibcSyms.of π
    img.entry "__init_libc" = some ⟨fn,π⟩ → code.Placed π img.code →
    CallReplied sp.1 sp.2 Poll.number c.PollArgs vp kp → c.StdPollInput sp.1.external →
    InitLibcCall.SecureFilesKept c.mem sp.1.external →
    v[0].get 64 = vp → v[7].get 64 = c.frame → v[4].get 64 = c.frame →
    RegistersPreserved calleeSaved v21 v →
    RepairReady s tid k → k.currentSpace? = kp.currentSpace? → k.backing = kp.backing →
    k.currentFileTable? = kp.currentFileTable? → InitLibcCall.SecureFilesKept kp k →
    CallsKeptApart kp k tid id [] →
    Readable kp c.frame 24 → Writable img.code kp (s.tls.libc+2) 1 →
    BytesKeptApart k21 kp (c.secureWrites s) →
    ((vp.setWidth 32).msb = false → ∃ tab, kp.currentFileTable? = some tab ∧ missingStdFds tab ≤ c.nvalCount kp) →
    (∀ (w : Regs) (out : KernelData) suffix (task : Task), w[4].get 64 = c.frame → RegistersPreserved calleeSaved v21 w →
      BytesKeptApart k21 out (c.secureWrites s) → memLoad out (s.tls.libc+2) 8 = 1 →
      StdFdsOpen out → out.task? tid = some task → task.clearChildTid = s.tls.threadListLock →
      c.SecureDone s suffix (some out) → (∃ rest, suffix = sp :: rest) →
      CallsSegment L tid obs Q budget (acc ++ callsObserved obs suffix) (secureBlock 36 (b36 π) w out stack)) →
    (∀ (fromOpen : Bool) w out suffix task proc, StagedKillAlone out tid task proc →
      proc.groupExit = none → Engine.forcedHandler proc task Signal.SIGSEGV = none →
      task.clearChildTid = s.tls.threadListLock → c.SecureCrashed s suffix (some out) →
      (∃ rest, suffix = sp :: rest) →
      CallsSegment L tid obs Q budget (acc ++ callsObserved obs suffix)
        (secureBlock (if fromOpen then 34 else 28) (if fromOpen then b34 π else b28 π) w out stack)) →
    CallsSegment L tid obs Q (39+budget) (acc ++ obs sp.1 sp.2) (secureBlock 23 (b23 π) v k stack)

private structure VisitStore (s : InitLibcSyms) (tid : Tid) (kp last k : KernelData) : Prop where
  ready : RepairReady s tid k
  space : k.currentSpace? = kp.currentSpace?
  backing : k.backing = kp.backing
  table : k.currentFileTable? = last.currentFileTable?
  files : InitLibcCall.SecureFilesKept last k
  calls : CallsKeptApart last k tid id []

private theorem VisitStore.pending {s tid kp last k mid pending} (h : VisitStore s tid kp last k)
    (history : TimersExpired k mid) (ph : PhaseChanged mid pending tid) : VisitStore s tid kp last pending := by
  have ready := h.ready.timers history
  have tm := TimersExpired.memory history
  have pm := PhaseChanged.memory ph ready.current
  obtain ⟨files,table⟩ := phaseFiles ready.current (carryFiles h.files history) ph
  exact ⟨ready.phase ph,pm.1.trans (tm.1.trans h.space), pm.2.trans (tm.2.1.trans h.backing),
    table.trans ((timerTable history).trans h.table),files,
    (h.calls.timers history).phase ph (h.calls.current.symm.trans h.ready.current)⟩

private theorem VisitStore.returned {s tid kp last pending val dst out}
    (h : VisitStore s tid kp last pending) (res : SecureOpenResult pending val dst) (ph : PhaseChanged dst out tid) :
    VisitStore s tid kp dst out := by
  have ready := h.ready.openResult res
  have pm := PhaseChanged.memory ph ready.current
  obtain ⟨files,table⟩ := phaseFiles ready.current (InitLibcCall.SecureFilesKept.refl _) ph
  refine ⟨ready.phase ph,pm.1.trans ?_,pm.2.trans ?_,table,files,CallsKeptApart.of_phase ph ready.current⟩
  all_goals cases res with
    | error _ _ eq => subst dst; first | exact h.space | exact h.backing
    | installed _ _ _ _ _ _ _ _ _ _ _ eq => subst dst; first | exact h.space | exact h.backing

private theorem openPacket {s t k} (h : RepairReady s t k) {a : RawArguments}
    (args : DevNullOpenArgs s a) (ans : List Answer) :
    (∃ e, Syscalls.execute k Open.number a ans profileCpu = .error (.input e)) ∨
      ∃ val dst, SecureOpenResult k val dst ∧
        Syscalls.execute k Open.number a ans profileCpu = .ok ⟨.returns val,dst,[]⟩ := by
  have access sp (hs : k.currentSpace? = some sp) :
      OpenPathAccess k sp (Open.Arguments.decode a).toRequest := by
    obtain ⟨one,two⟩ := args
    simpa only [Open.Arguments.decode,one,two] using (h.opens.path sp hs).devNull_mode a.arg3
  exact secureOpen_every args (h.opens.ready.mode a.arg3) access h.opens.referenced ans

private theorem observeSnoc {α} (obs : KernelState → Decision → List α) (acc : List α)
    (sp : KernelState × Decision) (rs : List (KernelState × Decision)) (r : KernelState × Decision) :
    (acc ++ callsObserved obs (sp :: rs)) ++ obs r.1 r.2 = acc ++ callsObserved obs (sp :: (rs ++ [r])) := by
  simp [callsObserved,List.append_assoc]

private theorem visits {img : Image KernelData} {π : Placement} {K} {L : Lifting img K}
    {tid} {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {Q : List α → Thread KernelData → Prop} {reserve : Nat}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (c : InitLibcCall) (s : InitLibcSyms)
    (stack : List (Frame KernelData)) (base : Regs) (kp : KernelData) (sp : KernelState × Decision)
    (rd : Readable kp c.frame 24) (limit : base[8].get 64 = c.frame+24)
    (number : base[9].get 64 = 2) (args : DevNullOpenArgs s (callArguments base))
    (finish : ∀ w out opens last, RegistersPreserved fixedRegs base w → VisitStore s tid kp last out →
      c.OpenPrefix s kp 3 opens last →
      CallsSegment L tid obs Q reserve (acc ++ callsObserved obs (sp :: opens)) (secureBlock 35 (b35 π) w out stack))
    (crash : ∀ w out opens last i, i < 3 → c.Nval kp i → c.OpenPrefix s kp i opens last →
      ∀ (r : KernelState × Decision) val dst,
        MadeCall r.1 Open.number (fun a => a.arg3 = c.frame+BitVec.ofNat 64 (8*i)) →
        VisitStore s tid kp last r.1.external → CallReplied r.1 r.2 Open.number (DevNullOpenArgs s) val dst →
        val.msb = true → VisitStore s tid kp dst out →
        CallsSegment L tid obs Q reserve (acc ++ callsObserved obs (sp :: (opens ++ [r]))) (secureBlock 34 (b34 π) w out stack))
    (fuel i : Nat) (total : i+fuel = 3) (positive : 0 < fuel) (v : Regs) (k : KernelData) (opens) (last)
    (fixed_ : RegistersPreserved fixedRegs base v) (cursor : v[2].get 64 = c.frame+BitVec.ofNat 64 (8*i))
    (store : VisitStore s tid kp last k) (passed : c.OpenPrefix s kp i opens last) :
    CallsSegment L tid obs Q (10*fuel+reserve) (acc ++ callsObserved obs (sp :: opens)) (secureBlock 30 (b30 π) v k stack) := by
  have hf := Image.func_of_entry entry
  induction fuel generalizing i v k opens last with
  | zero => omega
  | succ fuel ih =>
    have hi : i < 3 := by omega
    let slot := c.frame+BitVec.ofNat 64 (8*i)
    have addr : v[2].get 64+6 = c.frame+BitVec.ofNat 64 (8*i+6) := by
      rw [cursor,BitVec.add_assoc,BitVec.ofNat_add]; rfl
    have low := LinuxUserProofs.toNat_add_ofNat rd.1 (i := 8*i+6) (by omega)
    have read : Readable k (v[2].get 64+6) 1 := by
      rw [addr]
      exact readAt store.space (rd.sub (by omega) (by omega))
    have guard : (memLoad k (v[2].get 64+6) 8 &&& 32 ≠ 0) ↔ c.Nval kp i := by
      rw [addr,memLoad_of_memory store.space store.backing]; rfl
    have advance (w : Regs) (out : KernelData) (xs : List (KernelState × Decision)) (last' : KernelData)
        (fx : RegistersPreserved fixedRegs base w) (ptr : w[2].get 64 = slot)
        (state : VisitStore s tid kp last' out) (records : c.OpenPrefix s kp (i+1) xs last') :
        CallsSegment L tid obs Q (3+(10*fuel+reserve)) (acc ++ callsObserved obs (sp :: xs)) (secureBlock 29 (b29 π) w out stack) := by
      obtain ⟨u,path,dx,kept⟩ := advanceCursor hf stack w out
      have endPtr := (congrArg (Value.get 64) (fx.get 8 (by decide) (by decide))).trans limit
      have nextPtr : w[2].get 64+8 = c.frame+BitVec.ofNat 64 (8*(i+1)) := by
        rw [ptr]; dsimp only [slot]; rw [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]; rfl
      by_cases done_ : fuel = 0
      · subst fuel
        have idx : i+1=3 := by omega
        have eq : w[8].get 64 = w[2].get 64+8 := by rw [endPtr,nextPtr,idx]; rfl
        rw [ite_eq_left eq,ite_eq_left eq] at path
        simpa only [Nat.mul_zero,Nat.zero_add] using
          CallsInvariant.steps (t := secureBlock 29 (b29 π) w out stack) (fun loc => loc _ _ 29 _ hf rfl)
            path (finish u out xs last' (fx.trans kept) state (idx ▸ records))
      · have small : i+1 < 3 := by omega
        have ne : w[8].get 64 ≠ w[2].get 64+8 := by
          rw [endPtr,nextPtr]; intro eq
          have e := (BitVec.add_right_inj _).mp eq
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> contradiction
        rw [ite_eq_right ne,ite_eq_right ne] at path
        exact CallsInvariant.steps (t := secureBlock 29 (b29 π) w out stack) (fun loc => loc _ _ 29 _ hf rfl) path
          (ih (i+1) (by omega) (by omega) u out xs last' (fx.trans kept) (dx.trans nextPtr) state records)
    obtain ⟨w,path,kept⟩ := openGuard hf stack v k read
    have fixedW := fixed_.trans (kept.mono (show fixedRegs ⊆ loopRegs by decide))
    have ptrW := (congrArg (Value.get 64) (kept.get 2 (by decide) (by decide))).trans cursor
    by_cases flag : c.Nval kp i
    case neg =>
      have zero := Classical.not_not.mp (fun nz => flag (guard.mp nz))
      rw [ite_eq_left zero,ite_eq_left zero] at path
      exact (CallsInvariant.steps (t := secureBlock 30 (b30 π) v k stack) (fun loc => loc _ _ 30 _ hf rfl) path
        (advance w k opens last fixedW ptrW store (passed.skip flag))).mono (by omega)
    have nz := guard.mpr flag
    rw [ite_eq_right nz,ite_eq_right nz] at path
    obtain ⟨r,take,num,hold⟩ := openNumber hf stack w k ((congrArg (Value.get 64) (fixedW.get 9 (by decide) (by decide))).trans number)
    have fixedR := fixedW.trans (hold.mono (show fixedRegs ⊆ loopRegs by decide))
    have ptrR := (congrArg (Value.get 64) (hold.get 2 (by decide) (by decide))).trans ptrW
    apply (CallsInvariant.steps (t := secureBlock 30 (b30 π) v k stack) (b := (2+(3+(10*fuel+reserve)))+2)
      (fun loc => loc _ _ 30 _ hf rfl) (path.trans take) ?_).mono (by omega)
    let P := fun a : RawArguments => DevNullOpenArgs s a ∧ a.arg3 = slot
    refine inlineRepair entry true stack r k Open.number num P ?_ SecureOpenResult ?_ ?_ ?_
    · intro a a1 a2 a3
      exact ⟨⟨a1.trans ((congrArg (Value.get 64) (fixedR.get 7 (by decide) (by decide))).trans args.1),
        a2.trans ((congrArg (Value.get 64) (fixedR.get 6 (by decide) (by decide))).trans args.2)⟩,a3.trans ptrR⟩
    · intro mid pending a arg hist ph _
      have moved := (store.pending hist ph).ready
      obtain ⟨ans,run⟩ := moved.opens.reply_exists arg.1
      exact ⟨moved.quiet,moved.handler,⟨ans,_,_,run⟩,openPacket moved arg.1⟩
    · intro pending val dst res
      obtain ⟨cur,tasks,spaces,back,proc,armed⟩ := res.effects
      exact ⟨cur,tasks,spaces,fun sp _ byte _ => by rw [back],proc,Nat.le_of_eq armed,res.restart⟩
    · intro mid machine a ans val dst scope out hist ph _ arg made run res returned rval pres
      let reply : KernelState × Decision := (machine,.reply ans)
      have mode : MadeCall machine Open.number (fun a => a.arg3 = slot) := by
        obtain ⟨t,ref,found,n,eq⟩ := made
        exact ⟨t,ref,found,n,eq ▸ arg.2⟩
      have call : CallReplied reply.1 reply.2 Open.number (DevNullOpenArgs s) val dst := ⟨a,arg.1,made,ans,rfl,run⟩
      have atCall := store.pending hist ph
      have after := atCall.returned res returned
      obtain ⟨u,sign,hold'⟩ := openSign hf stack scope out
      have raw : scope[0].get 64 = val := congrArg (Value.get 64) rval
      rw [raw] at sign
      have traceEq := (observeSnoc obs acc sp opens reply)
      rw [show (acc ++ callsObserved obs (sp :: opens)) ++ obs machine (.reply ans) =
        acc ++ callsObserved obs (sp :: (opens ++ [reply])) from traceEq]
      have through := pres.trans hold'
      cases bad : val.msb with
      | true =>
        rw [bad] at sign
        exact (CallsInvariant.steps (t := secureBlock 33 (b33 π) scope out stack) (fun loc => loc _ _ 33 _ hf rfl) sign
          (crash u out opens last i hi flag passed reply val dst mode atCall call bad after)).mono (by omega)
      | false =>
        rw [bad] at sign
        exact CallsInvariant.steps (t := secureBlock 33 (b33 π) scope out stack) (fun loc => loc _ _ 33 _ hf rfl) sign
          (advance u out _ dst (fixedR.trans (through.mono (show fixedRegs ⊆ loopRegs by decide)))
            ((congrArg (Value.get 64) (through.get 2 (by decide) (by decide))).trans ptrR) after
            (passed.accept hi flag mode atCall.table.symm atCall.files ⟨tid,atCall.calls⟩ atCall.ready.opens call bad))

theorem afterPoll : AfterPoll := by
  intro img π K L tid α obs Q acc budget c v21 k21 stack v k sp vp kp
  intro s entry placed call input files rax rdi rsp saved ready space backing table kept calls read write memFrame enough finish crash
  have hf := Image.func_of_entry entry
  obtain ⟨w,sign,live⟩ := pollSign hf stack v k
  rw [rax] at sign
  have negativeTrace : acc ++ obs sp.1 sp.2 = acc ++ callsObserved obs [sp] := by simp [callsObserved]
  cases negative : (vp.setWidth 32).msb with
  | true =>
    rw [negative] at sign
    obtain ⟨task,proc,solo,clear,g,sig⟩ := ready.fatal
    rw [negativeTrace]
    exact (CallsInvariant.steps (t := secureBlock 23 (b23 π) v k stack) (fun loc => loc _ _ 23 _ hf rfl) sign
      (crash false w k [sp] task proc solo g sig clear
        (InitLibcCall.secureCrashed_of_poll call negative input files kept) ⟨[],rfl⟩)).mono (by omega)
  | false =>
    rw [negative] at sign
    obtain ⟨base,init,dx,limit,nr,raw,fixed_⟩ := openStart hf stack w k placed
    have eqSp := (congrArg (Value.get 64) (live.get 4 (by decide) (by decide))).trans rsp
    have baseSp := (congrArg (Value.get 64) (fixed_.get 4 (by decide) (by decide))).trans eqSp
    have baseSaved := saved.trans ((live.mono (show calleeSaved ⊆ loopRegs by decide)).trans
      (fixed_.mono (show calleeSaved ⊆ frameRegs by decide)))
    have ptr := dx.trans ((congrArg (Value.get 64) (live.get 7 (by decide) (by decide))).trans rdi)
    have visit := visits (L := L) (tid := tid) (obs := obs) (acc := acc) (Q := Q) (reserve := 1+budget)
      entry c s stack base kp sp read (eqSp ▸ limit) nr raw
    have succeed : ∀ u out opens last, RegistersPreserved fixedRegs base u → VisitStore s tid kp last out →
        c.OpenPrefix s kp 3 opens last →
        CallsSegment L tid obs Q (1+budget) (acc ++ callsObserved obs (sp :: opens)) (secureBlock 35 (b35 π) u out stack) := by
      intro u out opens last regs state done_
      let flag := s.tls.libc+2
      let final := memStore out flag (1 : BitVec 8)
      obtain ⟨ret,mark,pres⟩ := setSecure hf stack u out placed (writeAt state.space write)
      apply CallsInvariant.steps (t := secureBlock 35 (b35 π) u out stack) (fun loc => loc _ _ 35 _ hf rfl) mark
      obtain ⟨bk,eq⟩ := memStore_kernel_eq out flag (1 : BitVec 8)
      have written : memLoad final flag 8 = 1 :=
        memLoad_memStore_kernel img.code out flag rfl (by decide) _ (writeAt state.space write)
      have view : Memory.space out = Memory.space k21 :=
        (congrArg (fun (o : Option AddressSpace) => o.getD {}) state.space).trans memFrame.1
      have words : BytesKeptApart k21 final (c.secureWrites s) := by
        refine ⟨(space_memStore ..).trans view,fun q low apart => ?_⟩
        have sep : Apart k21 q 8 flag 1 := apart _ (List.Mem.tail _ (.head _))
        exact (memLoad_memStore_apart_kernel out (1 : BitVec 8) low (sep.of_space view)).trans
          ((memLoad_of_memory state.space state.backing q 64).trans (memFrame.2 q low apart))
      obtain ⟨initial,selected,holes⟩ := enough negative
      obtain ⟨ft,found,full⟩ := done_.stdFdsOpen selected holes
      obtain ⟨task,proc,solo,clear,_,_⟩ := state.ready.fatal
      have fileTable : final.currentFileTable? = last.currentFileTable? := by
        dsimp only [final]; rw [eq]; exact state.table
      have result : InitLibcCall.SecureFilesKept last final := by
        dsimp only [final]; rw [eq]; exact state.files
      have stored : KeptApart out final [(flag,1)] :=
        ⟨⟨bk,eq⟩,fun q low apart => memLoad_memStore_apart_kernel out (1 : BitVec 8) low (apart _ (.head _))⟩
      have carried : CallsKeptApart last final tid id [(flag,1)] :=
        state.calls.stored (state.calls.current.symm.trans state.ready.current) stored
      exact finish ret final (sp::opens) task
        ((congrArg (Value.get 64) (pres.get 4 (by decide) (by decide))).trans
          ((congrArg (Value.get 64) (regs.get 4 (by decide) (by decide))).trans baseSp))
        (baseSaved.trans ((regs.mono (by decide)).trans (pres.mono (by decide))))
        words written ⟨ft,fileTable.trans found,full⟩ (by dsimp only [final]; rw [eq]; exact solo.found) clear
        (done_.done call negative input files fileTable result ⟨tid,carried⟩) ⟨opens,rfl⟩
    have walked := visit succeed (fun u out opens last i hi guard pref r val dst mode prior answered neg endSt => by
      obtain ⟨task,proc,solo,clear,g,sig⟩ := endSt.ready.fatal
      exact (crash true u out _ task proc solo g sig clear
        (pref.fail hi guard mode call negative input files prior.files prior.table ⟨tid,prior.calls⟩ answered neg
          endSt.files) ⟨_,rfl⟩).mono (by omega))
      3 0 rfl (by decide) base k [] kp (RegistersPreserved.refl _ _)
      (ptr.trans (BitVec.add_zero c.frame).symm)
      ⟨ready,space,backing,table,kept,calls⟩ (InitLibcCall.OpenPrefix.start c s kp)
    rw [negativeTrace]
    exact (CallsInvariant.steps (t := secureBlock 23 (b23 π) v k stack) (fun loc => loc _ _ 23 _ hf rfl)
      (sign.trans init) walked).mono (by omega)

end LinuxUserProofs.Musl.InitLibc
