import LinuxUserProofs.Musl.InitLibc.SecureLoop
import LinuxUserProofs.Musl.InitLibc.SecurePath
import LinuxUserProofs.Musl.InitLibc.Name
import LinuxUserProofs.Musl.InitTls.Allocation

namespace LinuxUserProofs.Musl.InitLibc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_libc

private abbrev atBlock (b : Nat) (body : Body KernelData) (v : Values Value Reg.count)
    (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__init_libc", b, 0, ⟨v, body, m⟩, stack⟩

private theorem jump {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (label next : Nat)
    (body target : Body KernelData) (hb : (ir π).blocks next = some target)
    (v : Values Value Reg.count) {w : Values Value Reg.count} (m : KernelData) {m' : KernelData}
    (stack : List (Frame KernelData))
    (eval : body.eval (dialect img.code) v m = .jump ⟨.local next, w, m'⟩) :
    StepsN img (max 1 ((ir π).counts label).length) (atBlock label body v m stack)
      (atBlock next target w m' stack) := by
  have step : (atBlock label body v m stack).blockStep img = .next (atBlock next target w m' stack) := by
    rw [Thread.blockStep_enter hf, eval, Thread.transfer_jump_local, Thread.enter_of_blocks hf hb]
    rfl
  exact StepsN.of_blockStep hf step

private def walkValues (v : Values Value Reg.count) :=
  ([2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 22, 39, 50, 51, 53] : List (Fin Reg.count)).map (v[·])

private theorem walkKept {v w : Values Value Reg.count} (h : walkValues w = walkValues v) :
    RegistersPreserved ([2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 22, 39, 50, 51, 53] : List _) v w := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
  simpa only [walkValues, List.getElem_map] using
    List.getElem_of_eq h (i := j) (by simpa only [walkValues, List.length_map] using hj)

private theorem readableOffset {m : KernelData} {p : BitVec 64} {len off n : Nat}
    (h : Readable m p len) (fit : off + n ≤ len) : Readable m (p + BitVec.ofNat 64 off) n := by
  have bound := h.1
  change p.toNat + len ≤ 2^47 at bound
  apply h.sub <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem envWalk {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) {m : KernelData} {p : BitVec 64}
    {envs : List (BitVec 64)} (ptrs : PointersAt m p envs) (stack : List (Frame KernelData))
    (v : Values Value Reg.count) (i : Nat) (hi : i ≤ envs.length)
    (base : v[8].get 64 = p) (index : v[0].get 64 = BitVec.ofNat 64 i) :
    ∃ w, StepsN img (4 * (envs.length - i + 1)) (atBlock 3 (b3 π) v m stack)
      (atBlock 4 (b4 π) w m stack) ∧ w[0].get 64 = BitVec.ofNat 64 (envs.length + 1) ∧
      w[8] = v[8] ∧ walkValues w = walkValues v := by
  have addr : v[8].get 64 + (v[0].get 64 <<< 3) = p + BitVec.ofNat 64 (8*i) := by
    rw [base, index, BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm 8 i, BitVec.ofNat_mul]
    rfl
  have rd := readableOffset ptrs.1 (off := 8*i) (n := 8) (by omega)
  by_cases inside : i < envs.length
  · obtain ⟨nz, word⟩ := ptrs.2.1 i inside
    have flag : (!(testFlags envs[i]).ZF.getD false) = true := by
      change (!(envs[i] == 0)) = true
      simpa using nz
    obtain ⟨w, path, idx, env, live⟩ : ∃ w, StepsN img 4 (atBlock 3 (b3 π) v m stack)
        (atBlock 3 (b3 π) w m stack) ∧ w[0].get 64 = v[0].get 64 + 1 ∧
        w[8] = v[8] ∧ walkValues w = walkValues v := by
      refine ⟨?_, jump hf 3 3 _ _ rfl v m stack ?move, ?_, ?_, ?_⟩
      case move => rw [b3_eval, addr, ite_eq_left rd, word, BitVec.and_self, ite_eq_left flag]
      all_goals rfl
    obtain ⟨u, tail, count, env', live'⟩ := envWalk hf ptrs stack w (i+1) inside
      (env ▸ base) (idx.trans (by rw [index, BitVec.ofNat_add]; rfl))
    rw [show 4 * (envs.length - i + 1) = 4 + 4 * (envs.length - (i+1) + 1) by omega]
    exact ⟨u, path.trans tail, count, env'.trans env, live'.trans live⟩
  · have eq : i = envs.length := by omega
    subst i
    have word := ptrs.2.2
    simp only [Nat.sub_self, Nat.zero_add, Nat.mul_one]
    refine ⟨?_, jump hf 3 4 _ _ rfl v m stack ?stop, ?_, ?_, ?_⟩
    case stop =>
      rw [b3_eval, addr, ite_eq_left rd, word]
      rfl
    · change v[0].get 64 + 1 = _
      rw [index, BitVec.ofNat_add]
      rfl
    all_goals rfl
termination_by envs.length - i

def zeroWords (m : KernelData) (dst : BitVec 64) : Nat → KernelData
  | 0 => m
  | n+1 => zeroWords (memStore m dst (0 : BitVec 64)) (dst+8) n

private theorem zeroStep {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (v : Values Value Reg.count)
    (m : KernelData) (stack : List (Frame KernelData)) (left : BitVec 64)
    (rcx : v[1].get 64 = left+1) (nz : left+1 ≠ 0) (df : v[22].get 1 = 0)
    (zero : v[0].get 64 = 0) (write : Writable img.code m (v[7].get 64) 8) :
    ∃ w, StepsN img 1 (atBlock 1 (b1 π) v m stack)
      (atBlock (if left = 0 then 2 else 1) (if left = 0 then b2 π else b1 π) w
        (memStore m (v[7].get 64) (0 : BitVec 64)) stack) ∧
      w[0] = v[0] ∧ w[1].get 64 = left ∧ w[7].get 64 = v[7].get 64 + 8 ∧
      w[22] = v[22] ∧ walkValues w = walkValues v := by
  have keep : left + 1 - 1 = left := by bv_omega
  by_cases last : left = 0
  · simp only [ite_eq_left last]
    refine ⟨?_, jump hf 1 2 _ _ rfl v m stack ?done, ?_, ?_, ?_, ?_, ?_⟩
    case done =>
      rw [b1_eval]
      dsimp only
      simp only [zero, rcx, df, write, and_self, or_true, ite_true, last]
      rfl
    all_goals first | rfl | exact last.symm
  · simp only [ite_eq_right last]
    refine ⟨?_, jump hf 1 1 _ _ rfl v m stack ?next, ?_, ?_, ?_, ?_, ?_⟩
    case next =>
      rw [b1_eval]
      dsimp only
      simp only [zero, rcx, ite_eq_right nz, df, write, and_self, or_true, ite_true,
        keep, bne_iff_ne.mpr last]
      rfl
    all_goals rfl

theorem zeroAux {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (n : Nat)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (rcx : v[1].get 64 = BitVec.ofNat 64 (n+1)) (fits : n+1 < 2^64)
    (df : v[22].get 1 = 0) (zero : v[0].get 64 = 0)
    (write : Writable img.code m (v[7].get 64) (8*(n+1))) :
    ∃ w, StepsN img (n+1) (atBlock 1 (b1 π) v m stack)
      (atBlock 2 (b2 π) w (zeroWords m (v[7].get 64) (n+1)) stack) ∧
      walkValues w = walkValues v := by
  have nz : BitVec.ofNat 64 (n+1) ≠ 0 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    change (n+1) % 2^64 = 0 at h
    rw [Nat.mod_eq_of_lt fits] at h
    omega
  rw [BitVec.ofNat_add] at rcx nz
  have wr := write.sub (b := v[7].get 64) (k := 8) (Nat.le_refl _) (by omega)
  obtain ⟨w, path, wz, wc, wp, wd, saved⟩ := zeroStep hf v m stack (BitVec.ofNat 64 n) rcx nz df zero wr
  cases n with
  | zero => exact ⟨w, path, saved⟩
  | succ k =>
    have hn : BitVec.ofNat 64 (k+1) ≠ 0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      change (k+1) % 2^64 = 0 at h
      rw [Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)] at h
      omega
    simp only [ite_eq_right hn] at path
    have low := write.1
    have pos := toNat_add_ofNat low (i := 8) (by omega)
    change (v[7].get 64 + 8).toNat = (v[7].get 64).toNat + 8 at pos
    have remain := write.sub (b := v[7].get 64 + 8) (k := 8*(k+1)) (by omega) (by omega)
    obtain ⟨u, tail, final⟩ := zeroAux hf k w (memStore m (v[7].get 64) (0 : BitVec 64))
      stack wc (by omega) (wd ▸ df) (wz ▸ zero) (wp ▸ remain.memStore _ _)
    rw [wp] at tail
    have both := path.trans tail
    rw [show 1+(k+1) = k+1+1 by omega] at both
    exact ⟨u, both, final.trans saved⟩

theorem startTables {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (c : InitLibcCall)
    {tlsOk tlsWrites}
    (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites)
    (stack : List (Frame KernelData)) :
    ∃ w, StepsN img 45 (atBlock 0 (b0 π) c.args c.mem stack)
      (atBlock 2 (b2 π) w (zeroWords c.mem c.auxBase AUX_CNT) stack) ∧
      w[2].get 64 = c.pn ∧ w[4].get 64 = c.frame ∧ w[8].get 64 = c.envp ∧
      w[9].get 64 = c.auxBase ∧ RegistersPreserved calleeSaved c.args w := by
  have addr : c.rsp - 312 = c.auxBase := by
    change c.rsp - 312 = c.rsp - 344 + 32
    bv_omega
  have wr := (ok.written (c.auxBase, 8 * AUX_CNT) (by
    simp [InitLibcCall.writes])).2
  obtain ⟨v, path, rcx, dest, zero, second, sp, env, tab, keep⟩ :
      ∃ v, StepsN img 7 (atBlock 0 (b0 π) c.args c.mem stack) (atBlock 1 (b1 π) v c.mem stack) ∧
        v[1].get 64 = 38 ∧ v[7].get 64 = c.auxBase ∧ v[0].get 64 = 0 ∧
        v[2].get 64 = c.pn ∧ v[4].get 64 = c.frame ∧ v[8].get 64 = c.envp ∧
        v[9].get 64 = c.auxBase ∧ RegistersPreserved calleeSaved c.args v := by
    refine ⟨?_, jump hf 0 1 _ _ rfl c.args c.mem stack ?move, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case move => rw [b0_eval]
    all_goals first | rfl | exact addr | (unfold calleeSaved; program_keep <;> subst_vars <;> rfl)
  obtain ⟨w, fill, live⟩ := zeroAux hf 37 v c.mem stack rcx (by decide)
    (by rw [keep.get 22 (by decide) (by decide)]; exact ok.df) zero (dest ▸ wr)
  rw [dest] at fill
  have atReg := walkKept live
  refine ⟨w, path.trans fill, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (Value.get 64) (atReg 2 (by decide))).trans second
  · exact (congrArg (Value.get 64) (atReg 4 (by decide))).trans sp
  · exact (congrArg (Value.get 64) (atReg 8 (by decide))).trans env
  · exact (congrArg (Value.get 64) (atReg 9 (by decide))).trans tab
  · intro i hi
    rw [atReg i (by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      grind)]
    exact keep i hi

private theorem auxCompare (key : BitVec 64) :
    (!((cmpSpec key 37).CF || (cmpSpec key 37).ZF)) = true ↔ 37 < key.toNat := by
  rw [cmpSpec_ZF]
  change (!(decide (key.toNat < 37) || (key == 37))) = true ↔ _
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · intro ⟨h, ne⟩
    have neq : key.toNat ≠ 37 := fun h => ne (BitVec.eq_of_toNat_eq h)
    omega
  · intro gt
    exact ⟨by omega, fun eq => by subst key; exact (by decide : ¬37 < (37 : BitVec 64).toNat) gt⟩

private theorem auxAdvance {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (v : Values Value Reg.count) (m : KernelData)
    (stack : List (Frame KernelData)) :
    ∃ w, StepsN img 1 (atBlock 5 (b5 π) v m stack) (atBlock 6 (b6 π) w m stack) ∧
      w[0].get 64 = v[0].get 64 + 16 ∧ w[4] = v[4] ∧ walkValues w = walkValues v := by
  refine ⟨?_, jump hf 5 6 _ _ rfl v m stack ?move, ?_, ?_, ?_⟩
  case move => rw [b5_eval]
  all_goals rfl

def storeAuxPair (m : KernelData) (auxBase : BitVec 64) (pair : Nat × Nat) : KernelData :=
  if pair.1 < AUX_CNT then memStore m (auxBase + BitVec.ofNat 64 (8*pair.1)) (BitVec.ofNat 64 pair.2)
  else m

private theorem auxPair {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (v : Values Value Reg.count) (m : KernelData)
    (stack : List (Frame KernelData)) (key val : Nat) (keyLow : key < 2^64) (nz : key ≠ 0)
    (rd : Readable m (v[0].get 64) 8) (word : memLoad m (v[0].get 64) 64 = BitVec.ofNat 64 key)
    (rd' : Readable m (v[0].get 64 + 8) 8)
    (word' : memLoad m (v[0].get 64 + 8) 64 = BitVec.ofNat 64 val)
    (wr : key < AUX_CNT → Writable img.code m (v[4].get 64 + 32 + BitVec.ofNat 64 (8*key)) 8) :
    ∃ n w, n ≤ 9 ∧ StepsN img n (atBlock 6 (b6 π) v m stack)
      (atBlock 6 (b6 π) w (storeAuxPair m (v[4].get 64 + 32) (key,val)) stack) ∧
      w[0].get 64 = v[0].get 64 + 16 ∧ w[4] = v[4] ∧ walkValues w = walkValues v := by
  let k := BitVec.ofNat 64 key
  have value : k.toNat = key := Nat.mod_eq_of_lt keyLow
  have knz : k ≠ 0 := fun h => nz (value.symm.trans (congrArg BitVec.toNat h))
  have flag : (testFlags k).ZF.getD false ≠ true := fun h => knz (beq_iff_eq.mp h)
  obtain ⟨a, path, cursor, count, sp, live⟩ : ∃ a, StepsN img 3 (atBlock 6 (b6 π) v m stack)
      (atBlock 7 (b7 π) a m stack) ∧ a[0] = v[0] ∧ a[1].get 64 = k ∧ a[4] = v[4] ∧
      walkValues a = walkValues v := by
    refine ⟨?_, jump hf 6 7 _ _ rfl v m stack ?move, ?_, ?_, ?_, ?_⟩
    case move => rw [b6_eval, ite_eq_left rd, word, BitVec.and_self, ite_eq_right flag]
    all_goals rfl
  by_cases small : key < AUX_CNT
  · have take : ¬ (!((cmpSpec k 37).CF || (cmpSpec k 37).ZF)) = true := by
      rw [auxCompare, value]; change key < 38 at small; omega
    obtain ⟨b, test, ptr, reg, rsp, kept⟩ : ∃ b, StepsN img 2 (atBlock 7 (b7 π) a m stack)
        (atBlock 8 (b8 π) b m stack) ∧ b[0] = a[0] ∧ b[1] = a[1] ∧ b[4] = a[4] ∧
        walkValues b = walkValues a := by
      refine ⟨?_, jump hf 7 8 _ _ rfl a m stack ?check, ?_, ?_, ?_, ?_⟩
      case check => rw [b7_eval, count, ite_eq_right take]
      all_goals rfl
    have loc : b[4].get 64 + (b[1].get 64 <<< 3) + 32 =
        v[4].get 64 + 32 + BitVec.ofNat 64 (8*key) := by
      rw [rsp, sp, reg, count, BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm 8 key, BitVec.ofNat_mul]
      change _ + k * 8 + 32 = _ + 32 + k * 8
      bv_omega
    obtain ⟨u, store, cur, rsp', kept'⟩ : ∃ u, StepsN img 3 (atBlock 8 (b8 π) b m stack)
        (atBlock 5 (b5 π) u (storeAuxPair m (v[4].get 64 + 32) (key,val)) stack) ∧
        u[0] = b[0] ∧ u[4] = b[4] ∧ walkValues u = walkValues b := by
      refine ⟨?_, jump hf 8 5 _ _ rfl b m stack ?write, ?_, ?_, ?_⟩
      case write =>
        rw [b8_eval]
        dsimp only
        erw [loc, ptr, cursor, ite_eq_left rd', ite_eq_left (wr small), word']
        simp only [storeAuxPair, small, ite_true]
        rfl
      all_goals first | rfl | exact (ptr.trans cursor).symm
    obtain ⟨w, adv, inc, rsp'', kept''⟩ := auxAdvance hf u _ stack
    exact ⟨9, w, by decide, ((path.trans test).trans store).trans adv,
      by rw [inc, cur, ptr, cursor], rsp''.trans (rsp'.trans (rsp.trans sp)),
      kept''.trans (kept'.trans (kept.trans live))⟩
  · have skip := (auxCompare k).2 (by rw [value]; change ¬key < 38 at small; omega)
    obtain ⟨u, test, cur, rsp, kept⟩ : ∃ u, StepsN img 2 (atBlock 7 (b7 π) a m stack)
        (atBlock 5 (b5 π) u m stack) ∧ u[0] = a[0] ∧ u[4] = a[4] ∧ walkValues u = walkValues a := by
      refine ⟨?_, jump hf 7 5 _ _ rfl a m stack ?cmp, ?_, ?_, ?_⟩
      case cmp => rw [b7_eval, count, ite_eq_left skip]
      all_goals rfl
    obtain ⟨w, adv, inc, rsp', kept'⟩ := auxAdvance hf u m stack
    simp only [storeAuxPair, ite_eq_right small]
    exact ⟨6, w, by decide, (path.trans test).trans adv, by rw [inc, cur, cursor],
      rsp'.trans (rsp.trans sp), kept'.trans (kept.trans live)⟩

private theorem auxTail {m : KernelData} {p : BitVec 64} {head : Nat × Nat} {tail : List (Nat × Nat)}
    (h : AuxvAt m p (head :: tail)) : AuxvAt m (p+16) tail := by
  have offset (n : Nat) : p + 16 + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (16+n) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl
  refine ⟨readableOffset h.1 (off := 16) (n := 16*tail.length+8) (by simp; omega), ?_, ?_⟩
  · intro i hi
    obtain ⟨nz, kl, vl, key, val⟩ := h.2.1 (i+1) (by simpa using hi)
    rw [offset, show 16+16*i = 16*(i+1) by omega, offset, show 16+(16*i+8) = 16*(i+1)+8 by omega]
    exact ⟨nz, kl, vl, key, val⟩
  · rw [offset, show 16+16*tail.length = 16*(head::tail).length by simp; omega]
    exact h.2.2

private theorem auxKept {m m' : KernelData} {p : BitVec 64} {xs : List (Nat × Nat)} {ws : List Range}
    (h : AuxvAt m p xs) (keep : KeptApart m m' ws)
    (apart : ∀ w ∈ ws, Apart m p (16*xs.length+8) w.1 w.2) : AuxvAt m' p xs := by
  have word (i : Nat) (hi : i+8 ≤ 16*xs.length+8) :
      memLoad m' (p+BitVec.ofNat 64 i) 64 = memLoad m (p+BitVec.ofNat 64 i) 64 := by
    have pos := toNat_add_ofNat h.1.1 (i := i) (by omega)
    exact keep.load (readableOffset h.1 hi) fun w hw =>
      ((apart w hw).symm.sub h.1.1 (by omega) (by omega)).symm
  refine ⟨keep.readable h.1, ?_, (word _ (by omega)).trans h.2.2⟩
  intro i hi
  obtain ⟨a,b,c,k,v⟩ := h.2.1 i hi
  exact ⟨a,b,c,(word _ (by omega)).trans k,(word _ (by omega)).trans v⟩

theorem auxWalk {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (pairs : List (Nat × Nat))
    (p frame : BitVec 64) (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (aux : AuxvAt m p pairs) (cur : v[0].get 64 = p) (sp : v[4].get 64 = frame)
    (write : Writable img.code m (frame+32) (8*AUX_CNT))
    (apart : Apart m p (16*pairs.length+8) (frame+32) (8*AUX_CNT)) :
    ∃ n w, n ≤ 9*pairs.length+3 ∧ StepsN img n (atBlock 6 (b6 π) v m stack)
      (atBlock 9 (b9 π) w (pairs.foldl (fun k e => storeAuxPair k (frame+32) e) m) stack) ∧
      walkValues w = walkValues v := by
  induction pairs generalizing m p v with
  | nil =>
    have rd : Readable m p 8 := aux.1
    have word : memLoad m p 64 = 0 := by simpa using aux.2.2
    refine ⟨3, ?_, by decide, jump hf 6 9 _ _ rfl v m stack ?done, ?_⟩
    case done => rw [b6_eval, cur, ite_eq_left rd, word]; rfl
    rfl
  | cons e tail ih =>
    obtain ⟨key,val⟩ := e
    obtain ⟨nz, kl, _, word, word'⟩ := aux.2.1 0 (by simp)
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add, List.getElem_cons_zero] at *
    have rd := readableOffset aux.1 (off := 0) (n := 8) (by omega)
    simp only [BitVec.add_zero] at rd
    have rd' := readableOffset aux.1 (off := 8) (n := 8) (by simp; omega)
    have room (h : key < AUX_CNT) : 8*key+8 ≤ 8*AUX_CNT := by omega
    have pos (h : key < AUX_CNT) := toNat_add_ofNat write.1 (i := 8*key) (by have := room h; omega)
    have wr (h : key < AUX_CNT) : Writable img.code m ((frame+32) + BitVec.ofNat 64 (8*key)) 8 :=
      write.sub (by have := pos h; omega) (by have := pos h; have := room h; omega)
    obtain ⟨n, w, bound, steps, ptr, rsp, live⟩ := auxPair hf v m stack key val kl nz (cur ▸ rd)
      (cur ▸ word) (cur ▸ rd') (cur ▸ word') (sp ▸ wr)
    rw [sp] at steps
    let m' := storeAuxPair m (frame+32) (key,val)
    have state : AuxvAt m' p ((key,val)::tail) ∧ Memory.space m' = Memory.space m := by
      by_cases small : key < AUX_CNT
      · have keep := KeptApart.store m (frame+32+BitVec.ofNat 64 (8*key)) (BitVec.ofNat 64 val)
        simp only [m', storeAuxPair, small, ite_true]
        refine ⟨auxKept aux keep ?_, keep.space⟩
        intro w hw
        obtain rfl := List.mem_singleton.mp hw
        dsimp only; change Apart m p _ (frame+32+BitVec.ofNat 64 (8*key)) 8
        exact apart.sub write.1 (by have := pos small; omega) (by have := pos small; have := room small; omega)
      · simpa only [m', storeAuxPair, ite_eq_right small] using And.intro aux (rfl : Memory.space m = _)
    have low := aux.1.1
    simp only [List.length_cons] at low
    have base := toNat_add_ofNat low (i := 16) (by omega)
    change (p+16).toNat = p.toNat+16 at base
    have tailApart : Apart m (p+16) (16*tail.length+8) (frame+32) (8*AUX_CNT) :=
      (apart.symm.sub low (by omega) (by simp only [List.length_cons]; omega)).symm
    have writable : Writable img.code m' (frame+32) (8*AUX_CNT) :=
      ⟨write.1, write.2.1.of_space state.2, fun x hx => (write.2.2 x hx).of_space state.2⟩
    obtain ⟨k, u, hk, rest, kept⟩ := ih (p+16) w m' (auxTail state.1)
      (by rw [ptr, cur]) ((congrArg (Value.get 64) rsp).trans sp) writable (tailApart.of_space state.2)
    exact ⟨n+k, u, by simp; omega, steps.trans rest, kept.trans live⟩

private structure StoredApart (before after : KernelData) (writes : List Range) : Prop where
  backing : ∃ b, after = {before with backing := b}
  loads : LoadsKept before before after writes

private theorem StoredApart.words {a b ws} (h : StoredApart a b ws) : KeptApart a b ws :=
  ⟨h.backing, fun p => h.loads p 64⟩

private theorem StoredApart.refl (m : KernelData) (ws : List Range) : StoredApart m m ws :=
  ⟨⟨_,rfl⟩, fun _ _ _ _ => rfl⟩

private theorem StoredApart.store (m : KernelData) (p x : BitVec 64) :
    StoredApart m (memStore m p x) [(p,8)] :=
  ⟨memStore_kernel_eq m p x, LoadsKept.store rfl p x⟩

private theorem StoredApart.trans {a b c xs ys} (h : StoredApart a b xs) (g : StoredApart b c ys) :
    StoredApart a c (xs ++ ys) := by
  refine ⟨(h.words.trans g.words).1, h.loads.trans ?_⟩
  exact fun p n low apart => g.loads p n low fun w hw => (apart w hw).of_space h.words.space

private theorem zeroWordsFrame (p : BitVec 64) (m : KernelData) (n : Nat)
    (low : p.toNat + 8*n ≤ Memory.userLimit) :
    StoredApart m (zeroWords m p n) [(p, 8*n)] := by
  induction n generalizing m p with
  | zero => exact .refl _ _
  | succ n ih =>
    have off : (p + 8).toNat = p.toNat + 8 := by
      change p.toNat + 8*(n+1) ≤ 2^47 at low
      rw [BitVec.toNat_add]; change (p.toNat + 8) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)
    let head := StoredApart.store m p 0
    have tail := ih (p+8) (memStore m p (0 : BitVec 64)) (by omega)
    have both := head.trans tail
    refine ⟨both.backing, fun a bits ha apart => both.loads a bits ha ?_⟩
    have whole := apart (p,8*(n+1)) (.head [])
    change Apart m a (bits/8) p (8*(n+1)) at whole
    intro w hw
    change w ∈ [(p,8),(p+8,8*n)] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact whole.sub low (Nat.le_refl _) (by dsimp; omega)
    obtain rfl := List.mem_singleton.mp hw
    exact whole.sub low (by dsimp; omega) (by dsimp; omega)

private theorem ptrsKept {m m' : KernelData} {p : BitVec 64} {xs : List (BitVec 64)} {ws : List Range}
    (h : PointersAt m p xs) (keep : KeptApart m m' ws)
    (apart : ∀ w ∈ ws, Apart m p (8*(xs.length+1)) w.1 w.2) : PointersAt m' p xs := by
  have word (i : Nat) (hi : i ≤ xs.length) :
      memLoad m' (p+BitVec.ofNat 64 (8*i)) 64 = memLoad m (p+BitVec.ofNat 64 (8*i)) 64 := by
    have pos := toNat_add_ofNat h.1.1 (i := 8*i) (by omega)
    exact keep.load (readableOffset h.1 (by omega)) fun w hw =>
      ((apart w hw).symm.sub h.1.1 (by omega) (by omega)).symm
  exact ⟨keep.readable h.1, fun i hi => ⟨(h.2.1 i hi).1, (word i (by omega)).trans (h.2.1 i hi).2⟩,
    (word _ (Nat.le_refl _)).trans h.2.2⟩

def tablesMem (c : InitLibcCall) (s : InitLibcSyms) : KernelData :=
  memStore (memStore (zeroWords c.mem c.auxBase AUX_CNT) s.environ c.envp) (s.tls.libc+8) c.auxv

theorem enterAux {img : Image KernelData} {π : Placement} (hf : img.func "__init_libc" = some (ir π))
    (placed : code.Placed π img.code) (c : InitLibcCall) {tlsOk tlsWrites}
    (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites)
    (stack : List (Frame KernelData)) :
    let s := InitLibcSyms.of π
    ∃ w, StepsN img (52+4*(c.envs.length+1)) (atBlock 0 (b0 π) c.args c.mem stack)
      (atBlock 6 (b6 π) w (tablesMem c s) stack) ∧
      w[0].get 64 = c.auxv ∧ w[2].get 64 = c.pn ∧ w[4].get 64 = c.frame ∧ w[9].get 64 = c.auxBase ∧
      RegistersPreserved calleeSaved c.args w ∧
      AuxvAt (tablesMem c s) c.auxv c.aux := by
  dsimp only
  let s := InitLibcSyms.of π
  let mz := zeroWords c.mem c.auxBase AUX_CNT
  let me := memStore mz s.environ c.envp
  have wz : (c.auxBase,8*AUX_CNT) ∈ c.writes s ++ c.secureWrites s := by simp [InitLibcCall.writes]
  have we : (s.environ,8) ∈ c.writes s ++ c.secureWrites s := by simp [InitLibcCall.writes]
  have wa : (s.tls.libc+8,8) ∈ c.writes s ++ c.secureWrites s := by simp [InitLibcCall.writes]
  have zeroed := zeroWordsFrame c.auxBase c.mem AUX_CNT (ok.written _ wz).1.1
  obtain ⟨v, path, second, rsp, env, tab, keep⟩ := startTables hf c ok stack
  have address : (π.rel32 code 0).signExtend 64 = s.environ :=
    (placed.abs32s_eq_sym (rl := ⟨0x22,.abs32s,"__environ",0⟩) rfl rfl).trans (BitVec.add_zero _)
  have wr := zeroed.words.writable (ok.written _ we).2
  obtain ⟨a, store, count, live⟩ : ∃ a, StepsN img 4 (atBlock 2 (b2 π) v mz stack)
      (atBlock 3 (b3 π) a me stack) ∧ a[0].get 64 = 0 ∧ walkValues a = walkValues v := by
    refine ⟨?_, jump hf 2 3 _ _ rfl v mz stack ?put, ?_, ?_⟩
    case put =>
      rw [b2_eval]
      dsimp only
      rw [address, ite_eq_left wr, env]
    all_goals rfl
  have mem₁ := zeroed.trans (StoredApart.store mz s.environ c.envp)
  have envptrs := ptrsKept ok.envp mem₁.words (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact (ok.readsApart _ wz).1
    obtain rfl := List.mem_singleton.mp h
    exact (ok.readsApart _ we).1)
  have aenv : a[8].get 64 = c.envp := ((walkKept live).get 8 (by decide) (by decide) ▸ env)
  obtain ⟨b, scan, ix, benv, regs⟩ := envWalk hf envptrs stack a 0 (by omega) aenv count
  have loc : π.pc code 17 + 7 + (π.rel32 code 1).signExtend 64 = s.tls.libc+8 :=
    placed.pcrel_eq_sym_add (rl := ⟨0x44,.pc32,"__libc",4⟩) rfl (.inl rfl) (by decide)
  have ptr : b[8].get 64 + (b[0].get 64 <<< 3) = c.auxv := by
    rw [benv, aenv, ix, BitVec.shiftLeft_eq_mul_twoPow]
    change c.envp + _ = c.envp + BitVec.ofNat 64 (8*(c.envs.length+1))
    rw [Nat.mul_comm 8, BitVec.ofNat_mul]; rfl
  have wr' := mem₁.words.writable (ok.written _ wa).2
  obtain ⟨w, record, cursor, live'⟩ : ∃ w, StepsN img 3 (atBlock 4 (b4 π) b me stack)
      (atBlock 6 (b6 π) w (tablesMem c s) stack) ∧ w[0].get 64 = c.auxv ∧ walkValues w = walkValues b := by
    refine ⟨?_, jump hf 4 6 _ _ rfl b me stack ?putAux, ?_, ?_⟩
    case putAux =>
      rw [b4_eval]
      dsimp only
      erw [loc, ite_eq_left wr', ptr]
      rfl
    all_goals rfl
  have saved := walkKept ((live'.trans regs).trans live)
  have total := ((path.trans store).trans scan).trans record
  rw [show 45+4+4*(c.envs.length-0+1)+3 = 52+4*(c.envs.length+1) by omega] at total
  refine ⟨w, total, cursor, (congrArg (Value.get 64) (saved.get 2 (by decide) (by decide))).trans second,
    (congrArg (Value.get 64) (saved.get 4 (by decide) (by decide))).trans rsp,
    (congrArg (Value.get 64) (saved.get 9 (by decide) (by decide))).trans tab,
    keep.trans (saved.mono (by intro i hi; simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; grind)), ?_⟩
  apply auxKept ok.auxv (mem₁.trans (StoredApart.store me (s.tls.libc+8) c.auxv)).words
  intro w hw
  change w ∈ [(c.auxBase,8*AUX_CNT),(s.environ,8),(s.tls.libc+8,8)] at hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact (ok.readsApart _ wz).2.1
  rcases List.mem_cons.mp h with rfl | h
  · exact (ok.readsApart _ we).2.1
  obtain rfl := List.mem_singleton.mp h
  exact (ok.readsApart _ wa).2.1

theorem scanTables {img : Image KernelData} {π : Placement} (hf : img.func "__init_libc" = some (ir π))
    (placed : code.Placed π img.code) (c : InitLibcCall) {tlsOk tlsWrites}
    (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites)
    (stack : List (Frame KernelData)) :
    let s := InitLibcSyms.of π
    ∃ n w, n ≤ 59 + 4*c.envs.length + 9*c.aux.length ∧
      StepsN img n (atBlock 0 (b0 π) c.args c.mem stack)
        (atBlock 9 (b9 π) w (c.aux.foldl (fun k e => storeAuxPair k c.auxBase e) (tablesMem c s)) stack) ∧
      w[2].get 64 = c.pn ∧ w[4].get 64 = c.frame ∧ w[9].get 64 = c.auxBase ∧
      RegistersPreserved calleeSaved c.args w := by
  let s := InitLibcSyms.of π
  obtain ⟨v, path, cur, pn, sp, a, keep, vector⟩ := enterAux hf placed c ok stack
  have raw : (c.auxBase,8*AUX_CNT) ∈ c.writes s ++ c.secureWrites s := by simp [InitLibcCall.writes]
  have wr := (ok.written _ raw).2
  have frame := ((zeroWordsFrame c.auxBase c.mem AUX_CNT wr.1).trans
    (StoredApart.store _ s.environ c.envp)).trans (StoredApart.store _ (s.tls.libc+8) c.auxv)
  have write : Writable img.code (tablesMem c s) c.auxBase (8*AUX_CNT) := frame.words.writable wr
  have apart : Apart (tablesMem c s) c.auxv (16*c.aux.length+8) c.auxBase (8*AUX_CNT) :=
    frame.words.apart (ok.readsApart _ raw).2.1
  obtain ⟨k,w,bound,scan,live⟩ := auxWalk hf c.aux c.auxv c.frame v (tablesMem c s) stack vector
    cur sp write apart
  have saved := walkKept live
  exact ⟨_, w, by omega, path.trans scan,
    (congrArg (Value.get 64) (saved.get 2 (by decide) (by decide))).trans pn,
    (congrArg (Value.get 64) (saved.get 4 (by decide) (by decide))).trans sp,
    (congrArg (Value.get 64) (saved.get 9 (by decide) (by decide))).trans a,
    keep.trans (saved.mono (by intro i hi; simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; grind))⟩

theorem secureHlt {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (openFailed : Bool) (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (tid : Tid) (task : Task) (proc : LinuxUser.Process) (alone : StagedKillAlone m tid task proc)
    (group : proc.groupExit = none) (signal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (P : KernelData → Prop) (here : P m) :
    HltThread img tid P (atBlock (if openFailed then 34 else 28) (if openFailed then b34 π else b28 π) v m stack) := by
  have hf := Image.func_of_entry entry
  cases openFailed
  · change HltThread img tid P (atBlock 28 (b28 π) v m stack)
    refine ⟨?_,m,.block "__init_libc" 28 28 stack,π.blockAddr code 28,task,proc,?step28,?_,?_,alone,group,signal,here⟩
    case step28 =>
      rw [Thread.step_last (t := atBlock 28 (b28 π) v m stack) hf (by change ¬1 < 1; decide)]
      rfl
    · exact (Thread.pc_entry img _ rfl).trans (Image.blockAddr_of_entry entry 28)
    · exact placed.block_bytes_rel32 (b := 28) (bytes := [0xF4]) (by kernel_decide) (by kernel_rfl)
  · change HltThread img tid P (atBlock 34 (b34 π) v m stack)
    refine ⟨?_,m,.block "__init_libc" 34 34 stack,π.blockAddr code 34,task,proc,?step34,?_,?_,alone,group,signal,here⟩
    case step34 =>
      rw [Thread.step_last (t := atBlock 34 (b34 π) v m stack) hf (by change ¬1 < 1; decide)]
      rfl
    · exact (Thread.pc_entry img _ rfl).trans (Image.blockAddr_of_entry entry 34)
    · exact placed.block_bytes_rel32 (b := 34) (bytes := [0xF4]) (by kernel_decide) (by kernel_rfl)

private theorem shortInjective (m : KernelData) (p : BitVec 64) (n : Nat) (short : n ≤ 4096) :
    DestinationInjective m p n := by
  intro x y hx hy ne cell lx ly
  obtain ⟨x₀,x₁⟩ := hx
  obtain ⟨y₀,y₁⟩ := hy
  have off := (Memory.location_offset_eq _ _ _ lx).symm.trans (Memory.location_offset_eq _ _ _ ly)
  change x % 4096 = y % 4096 at off
  omega

private theorem tailWrite {m : KernelData} {cm : CodeMap} {p : BitVec 64} {n : Nat}
    (wr : Writable cm m p (8*(n+1))) : Writable cm m (p+8) (8*n) := by
  have low := wr.1
  change p.toNat + 8*(n+1) ≤ 2^47 at low
  have off : (p+8).toNat = p.toNat+8 := by
    rw [BitVec.toNat_add]; change (p.toNat+8)%2^64 = _; exact Nat.mod_eq_of_lt (by omega)
  exact wr.sub (by omega) (by omega)

private theorem zeroWordsRead {m : KernelData} {cm : CodeMap} {p : BitVec 64} (n i : Nat)
    (small : n ≤ AUX_CNT) (inside : i < n) (wr : Writable cm m p (8*n)) :
    memLoad (zeroWords m p n) (p + BitVec.ofNat 64 (8*i)) 64 = 0 := by
  induction n generalizing i m p with
  | zero => omega
  | succ n ih =>
    have wr' := tailWrite wr
    have head := wr.sub (b := p) (k := 8) (Nat.le_refl _) (by omega)
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero]
      have frame := zeroWordsFrame (p+8) (memStore m p (0 : BitVec 64)) n wr'.1
      have pos : (p+8).toNat = p.toNat+8 := by
        have low := wr.1
        change p.toNat+8*(n+1) ≤ 2^47 at low
        rw [BitVec.toNat_add]; change (p.toNat+8)%2^64 = _; exact Nat.mod_eq_of_lt (by omega)
      have away := (shortInjective m p (8*(n+1)) (by change n+1 ≤ 38 at small; omega)).apart
        head.1 wr'.1 (fun j hj => ⟨by omega, by omega⟩) (fun j hj => ⟨by omega, by omega⟩) (Or.inl (by omega))
      exact (frame.words.2 p head.1 (fun w hw => by
        obtain rfl := List.mem_singleton.mp hw
        exact away.memStore _ _)).trans (memLoad_memStore_kernel cm m p rfl (by decide) _ head)
    | succ i =>
      have addr : p + BitVec.ofNat 64 (8*(i+1)) = p+8+BitVec.ofNat 64 (8*i) := by
        rw [show 8*(i+1) = 8+8*i by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      rw [addr]
      exact ih i (by omega) (by omega) (wr'.memStore _ _)

private theorem auxSlotsApart {m : KernelData} {p : BitVec 64} {i j : Nat}
    (low : p.toNat+8*AUX_CNT ≤ Memory.userLimit) (hi : i < AUX_CNT) (hj : j < AUX_CNT) (ne : i ≠ j) :
    Apart m (p+BitVec.ofNat 64 (8*i)) 8 (p+BitVec.ofNat 64 (8*j)) 8 := by
  have oi := toNat_add_ofNat low (i := 8*i) (by omega)
  have oj := toNat_add_ofNat low (i := 8*j) (by omega)
  apply (shortInjective m p (8*AUX_CNT) (by decide)).apart (by omega) (by omega)
  · intro k hk; exact ⟨by omega, by omega⟩
  · intro k hk; exact ⟨by omega, by omega⟩
  · omega

private theorem auxLoadAfterPair {m : KernelData} {cm : CodeMap} {p : BitVec 64}
    (e : Nat × Nat) (i : Nat) (hi : i < AUX_CNT) (wr : Writable cm m p (8*AUX_CNT)) :
    memLoad (storeAuxPair m p e) (p+BitVec.ofNat 64 (8*i)) 64 =
      if e.1 = i then BitVec.ofNat 64 e.2 else memLoad m (p+BitVec.ofNat 64 (8*i)) 64 := by
  have oi := toNat_add_ofNat wr.1 (i := 8*i) (by omega)
  by_cases same : e.1 = i
  · simp only [storeAuxPair, same, hi, ite_true]
    exact memLoad_memStore_kernel cm m _ rfl (by decide) _ (wr.sub (by omega) (by omega))
  · simp only [storeAuxPair, ite_eq_right same]
    split
    next hk =>
      exact memLoad_memStore_apart_kernel m _ (by have := wr.1; omega) (auxSlotsApart wr.1 hi hk (Ne.symm same))
    next => rfl

private theorem auxFrame {m : KernelData} {p : BitVec 64} (xs : List (Nat × Nat))
    (low : p.toNat+8*AUX_CNT ≤ Memory.userLimit) :
    StoredApart m (xs.foldl (fun k e => storeAuxPair k p e) m) [(p,8*AUX_CNT)] := by
  induction xs generalizing m with
  | nil => exact .refl _ _
  | cons e xs ih =>
    by_cases fits : e.1 < AUX_CNT
    · rw [List.foldl_cons]
      simp only [storeAuxPair, fits, ite_true]
      have r := StoredApart.store m (p+BitVec.ofNat 64 (8*e.1)) (BitVec.ofNat 64 e.2)
      have next := @ih (memStore m (p+BitVec.ofNat 64 (8*e.1)) (BitVec.ofNat 64 e.2))
      have both := r.trans next
      refine ⟨both.backing, fun a bits ha apart => both.loads a bits ha ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · have pos := toNat_add_ofNat low (i := 8*e.1) (by omega)
        change Apart m a (bits/8) (p+BitVec.ofNat 64 (8*e.1)) 8
        have whole : Apart m a (bits/8) p (8*AUX_CNT) := apart _ (.head [])
        exact whole.sub low (by omega) (by omega)
      exact apart w h
    · simpa only [List.foldl_cons, storeAuxPair, ite_eq_right fits] using (ih (m := m))

theorem auxWordsRead {m : KernelData} {cm : CodeMap} {p : BitVec 64}
    (xs : List (Nat × Nat)) (wr : Writable cm m p (8*AUX_CNT))
    (initial : ∀ i < AUX_CNT, memLoad m (p+BitVec.ofNat 64 (8*i)) 64 = 0) (i : Nat) (hi : i < AUX_CNT) :
    memLoad (xs.foldl (fun k e => storeAuxPair k p e) m) (p+BitVec.ofNat 64 (8*i)) 64 =
      BitVec.ofNat 64 (auxValue xs i) := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact initial i hi
  | cons e ys ih =>
    rw [List.reverse_cons, List.foldl_append]
    have frame := auxFrame (m := m) ys.reverse wr.1
    rw [List.foldl_cons, List.foldl_nil, auxLoadAfterPair e i hi (frame.words.writable wr)]
    by_cases h : e.1 = i
    · simp [h, auxValue, List.filter_append]
    · simpa [h, auxValue, List.filter_append] using ih

private abbrev writtenRange (c : InitLibcCall) (s : InitLibcSyms) (i : Fin 9) : Range :=
  (c.writes s)[i.val]'i.isLt

private theorem writtenAt {c s code} {tlsOk tlsWrites}
    (ok : InitLibcOk s code c tlsOk tlsWrites) (i : Fin 9) :
    Readable c.mem (writtenRange c s i).1 (writtenRange c s i).2 ∧
      Writable code c.mem (writtenRange c s i).1 (writtenRange c s i).2 :=
  ok.written _ (List.mem_append_left _ (List.getElem_mem ..))

private theorem rangesApart {c s code} {tlsOk tlsWrites}
    (ok : InitLibcOk s code c tlsOk tlsWrites) (i j : Fin 9) (ne : i ≠ j) :
    Apart c.mem (writtenRange c s i).1 (writtenRange c s i).2 (writtenRange c s j).1 (writtenRange c s j).2 := by
  have pairs := ok.writesApart.sublist (List.sublist_append_left (c.writes s) (c.secureWrites s))
  by_cases lt : i.val < j.val
  · exact List.pairwise_iff_getElem.mp pairs i.val j.val i.isLt j.isLt lt
  · exact (List.pairwise_iff_getElem.mp pairs j.val i.val j.isLt i.isLt (by omega)).symm

private theorem slotApart {m : KernelData} {p q : BitVec 64} {n i : Nat}
    (low : p.toNat+8*AUX_CNT ≤ Memory.userLimit) (hi : i < AUX_CNT)
    (away : Apart m p (8*AUX_CNT) q n) : Apart m (p+BitVec.ofNat 64 (8*i)) 8 q n := by
  have oi := toNat_add_ofNat low (i := 8*i) (by omega)
  exact (away.symm.sub low (by omega) (by omega)).symm

def scannedMem (c : InitLibcCall) (s : InitLibcSyms) : KernelData :=
  c.aux.foldl (fun k e => storeAuxPair k c.auxBase e) (tablesMem c s)

private theorem scannedData {c s cm} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites) :
    (∀ i < AUX_CNT, memLoad (scannedMem c s) (c.auxBase+BitVec.ofNat 64 (8*i)) 64 = c.auxWord i) ∧
    memLoad (scannedMem c s) s.environ 64 = c.envp ∧
    memLoad (scannedMem c s) (s.tls.libc+8) 64 = c.auxv ∧
    StoredApart c.mem (scannedMem c s) [(c.auxBase,8*AUX_CNT),(s.environ,8),(s.tls.libc+8,8)] := by
  let z := zeroWords c.mem c.auxBase AUX_CNT
  let e := memStore z s.environ c.envp
  have wa : Writable cm c.mem c.auxBase (8*AUX_CNT) := (writtenAt ok 1).2
  have we : Writable cm c.mem s.environ 8 := (writtenAt ok 2).2
  have wv : Writable cm c.mem (s.tls.libc+8) 8 := (writtenAt ok 3).2
  have ae : Apart c.mem c.auxBase (8*AUX_CNT) s.environ 8 := rangesApart ok 1 2 (by decide)
  have av : Apart c.mem c.auxBase (8*AUX_CNT) (s.tls.libc+8) 8 := rangesApart ok 1 3 (by decide)
  have ev : Apart c.mem s.environ 8 (s.tls.libc+8) 8 := rangesApart ok 2 3 (by decide)
  have clear := zeroWordsFrame c.auxBase c.mem AUX_CNT wa.1
  have putEnv := StoredApart.store z s.environ c.envp
  have putVec := StoredApart.store e (s.tls.libc+8) c.auxv
  have put := putEnv.trans putVec
  have before := clear.trans put
  have scanned := auxFrame (m := tablesMem c s) c.aux wa.1
  have readSlot (i : Nat) (hi : i < AUX_CNT) : memLoad (tablesMem c s) (c.auxBase+BitVec.ofNat 64 (8*i)) 64 = 0 := by
    have rd := readableOffset (writtenAt ok 1).1 (off := 8*i) (n := 8) (by change 8*i+8 ≤ 8*AUX_CNT; omega)
    exact (put.words.2 _ rd.1 (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | h
      · exact clear.words.apart (slotApart wa.1 hi ae)
      obtain rfl := List.mem_singleton.mp h
      exact clear.words.apart (slotApart wa.1 hi av))).trans (zeroWordsRead AUX_CNT i (Nat.le_refl _) hi wa)
  refine ⟨fun i hi => auxWordsRead c.aux (before.words.writable wa) readSlot i hi, ?_, ?_, ?_⟩
  · refine (scanned.words.2 _ we.1 (fun w hw => ?_)).trans ?_
    · obtain rfl := List.mem_singleton.mp hw
      exact before.words.apart ae.symm
    refine (putVec.words.2 _ we.1 (fun w hw => ?_)).trans ?_
    · obtain rfl := List.mem_singleton.mp hw
      exact (clear.trans putEnv).words.apart ev
    exact memLoad_memStore_kernel cm z s.environ rfl (by decide) _ (clear.words.writable we)
  · refine (scanned.words.2 _ wv.1 (fun w hw => ?_)).trans ?_
    · obtain rfl := List.mem_singleton.mp hw
      exact before.words.apart av.symm
    exact memLoad_memStore_kernel cm e (s.tls.libc+8) rfl (by decide) _ ((clear.trans putEnv).words.writable wv)
  · have all := before.trans scanned
    refine ⟨all.backing, fun p n low apart => all.loads p n low ?_⟩
    intro w hw
    apply apart
    exact (by
      change w ∈ [_,_,_,_] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      grind)

private def sysinfoMem (m : KernelData) (s : InitLibcSyms) (x : BitVec 64) :=
  if x = 0 then m else memStore m s.tls.sysinfo x

private theorem putCapabilities {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (hw sys : BitVec 64) (a : Readable m (v[4].get 64 + 160) 8) (ha : memLoad m (v[4].get 64 + 160) 64 = hw)
    (b : Readable m (v[4].get 64 + 288) 8) (hb : memLoad m (v[4].get 64 + 288) 64 = sys)
    (apart : Apart m (v[4].get 64 + 288) 8 (π.sym "__hwcap") 8)
    (wr : Writable img.code m (π.sym "__hwcap") 8) (wr' : Writable img.code m (π.sym "__sysinfo") 8) :
    ∃ n w, n ≤ 6 ∧ StepsN img n (atBlock 9 (b9 π) v m stack)
      (atBlock 11 (b11 π) w (sysinfoMem (memStore m (π.sym "__hwcap") hw) (InitLibcSyms.of π) sys) stack) ∧
      walkValues w = walkValues v := by
  let m' := memStore m (π.sym "__hwcap") hw
  have loc : π.pc code 29 + 7 + (π.rel32 code 2).signExtend 64 = π.sym "__hwcap" :=
    placed.pcrel_eq_sym (r := 2) rfl (.inl rfl) (by decide)
  have loc' : π.pc code 33 + 7 + (π.rel32 code 3).signExtend 64 = π.sym "__sysinfo" :=
    placed.pcrel_eq_sym (r := 3) rfl (.inl rfl) (by decide)
  have rd : Readable m' (v[4].get 64 + 288) 8 := b.memStore _ _
  have read : memLoad m' (v[4].get 64 + 288) 64 = sys :=
    (memLoad_memStore_apart_kernel m hw b.1 apart).trans hb
  have cmp : (testFlags sys).ZF.getD false = true ↔ sys = 0 := beq_iff_eq
  by_cases zero : sys = 0
  · unfold sysinfoMem
    rw [ite_eq_left zero]
    refine ⟨5, ?_, by decide, jump hf 9 11 _ _ rfl v m stack ?skip, ?_⟩
    case skip =>
      rw [b9_eval]
      dsimp only
      rw [loc, ite_eq_left a, ha, ite_eq_left wr, ite_eq_left rd, read, BitVec.and_self,
        ite_eq_left (cmp.mpr zero)]
    rfl
  · obtain ⟨u,path,sysreg,values⟩ : ∃ u, StepsN img 5 (atBlock 9 (b9 π) v m stack)
        (atBlock 10 (b10 π) u m' stack) ∧ u[0].get 64 = sys ∧ walkValues u = walkValues v := by
      refine ⟨?_,jump hf 9 10 _ _ rfl v m stack ?next,?_,?_⟩
      case next =>
        rw [b9_eval]
        dsimp only
        rw [loc, ite_eq_left a, ha, ite_eq_left wr, ite_eq_left rd, read, BitVec.and_self,
          ite_eq_right (fun h => zero (cmp.mp h))]
      all_goals rfl
    have writable : Writable img.code m' (π.sym "__sysinfo") 8 := wr'.memStore _ _
    obtain ⟨w,finish,kept⟩ : ∃ w, StepsN img 1 (atBlock 10 (b10 π) u m' stack)
        (atBlock 11 (b11 π) w (sysinfoMem m' (InitLibcSyms.of π) sys) stack) ∧ walkValues w = walkValues u := by
      refine ⟨?_,jump hf 10 11 _ _ rfl u m' stack ?put,?_⟩
      case put =>
        rw [b10_eval]
        dsimp only
        erw [loc', ite_eq_left writable, sysreg]
        simp only [sysinfoMem, ite_eq_right zero]
        rfl
      rfl
    exact ⟨6,w,by decide,path.trans finish,kept.trans values⟩

private def nameLive (v : Values Value Reg.count) :=
  ([3,4,5,9,12,13,14,15,22,39,50,51,53] : List (Fin Reg.count)).map (v[·])

private theorem putPageSize {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (c : InitLibcCall) (s : InitLibcSyms := InitLibcSyms.of π) (hs : s = InitLibcSyms.of π)
    (pn : v[2].get 64 = c.pn)
    (a : Readable m (v[4].get 64 + 80) 8) (ha : memLoad m (v[4].get 64 + 80) 64 = c.auxWord 6)
    (wr : Writable img.code m (s.tls.libc + 48) 8)
    (b : Readable m (v[4].get 64 + 280) 8) (hb : memLoad m (v[4].get 64 + 280) 64 = c.auxWord 31)
    (apart : Apart m (v[4].get 64 + 280) 8 (s.tls.libc+48) 8) :
    ∃ n w, n ≤ 9 ∧ StepsN img n (atBlock 11 (b11 π) v m stack)
      (atBlock 12 (b12 π) w (memStore m (s.tls.libc+48) (c.auxWord 6)) stack) ∧
      w[2].get 64 = c.prognameFull s ∧ nameLive w = nameLive v := by
  subst s
  let s := InitLibcSyms.of π
  let m' := memStore m (s.tls.libc+48) (c.auxWord 6)
  have loc : π.pc code 35 + 7 + (π.rel32 code 4).signExtend 64 = s.tls.libc+48 :=
    placed.pcrel_eq_sym_add (r := 4) rfl (.inl rfl) (by decide)
  have cmp : (testFlags c.pn).ZF.getD false = true ↔ c.pn = 0 := beq_iff_eq
  by_cases zero : c.pn = 0
  · obtain ⟨u,path,sp,live⟩ : ∃ u, StepsN img 4 (atBlock 11 (b11 π) v m stack)
        (atBlock 13 (b13 π) u m' stack) ∧ u[4] = v[4] ∧ nameLive u = nameLive v := by
      refine ⟨?_,jump hf 11 13 _ _ rfl v m stack ?next,?_,?_⟩
      case next =>
        rw [b11_eval]
        dsimp only
        erw [loc, ite_eq_left a, ha, ite_eq_left wr, pn, BitVec.and_self, ite_eq_left (cmp.mpr zero)]
      all_goals rfl
    have addr : π.pc code 45 + 7 + (π.rel32 code 7).signExtend 64 = s.empty :=
      placed.pcrel_eq_sym (r := 7) rfl (.inl rfl) (by decide)
    have rd : Readable m' (u[4].get 64 + 280) 8 := sp ▸ b.memStore _ _
    have read : memLoad m' (u[4].get 64 + 280) 64 = c.auxWord 31 := sp ▸
      (memLoad_memStore_apart_kernel m _ b.1 apart).trans hb
    obtain ⟨w, tail, pointer, kept⟩ : ∃ w, StepsN img 5 (atBlock 13 (b13 π) u m' stack)
        (atBlock 12 (b12 π) w m' stack) ∧ w[2].get 64 = c.prognameFull s ∧ nameLive w = nameLive u := by
      refine ⟨?_,jump hf 13 12 _ _ rfl u m' stack ?choose,?_,?_⟩
      case choose =>
        rw [b13_eval]
        rw [addr, ite_eq_left rd, read, BitVec.and_self]
      · change (if (!(testFlags (c.auxWord 31)).ZF.getD false) = true then c.auxWord 31 else s.empty) = _
        simp only [InitLibcCall.prognameFull, zero, ne_eq, not_true_eq_false, ite_false]
        change (if (!(c.auxWord 31 == 0)) = true then _ else _) = if ¬c.auxWord 31 = 0 then _ else _
        simp
        rfl
      · rfl
    exact ⟨9,w,by decide,path.trans tail,pointer,kept.trans live⟩
  · refine ⟨4,?_,by decide,jump hf 11 12 _ _ rfl v m stack ?direct,?_,?_⟩
    case direct =>
      rw [b11_eval]
      dsimp only
      erw [loc, ite_eq_left a, ha, ite_eq_left wr, pn, BitVec.and_self, ite_eq_right (fun h => zero (cmp.mp h))]
    · exact pn.trans (ite_eq_left zero).symm
    · rfl

private theorem pageNameHandoff {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (c : InitLibcCall) (s : InitLibcSyms := InitLibcSyms.of π) (hs : s = InitLibcSyms.of π)
    (pn : v[2].get 64 = c.pn)
    (a : Readable m (v[4].get 64 + 80) 8) (ha : memLoad m (v[4].get 64 + 80) 64 = c.auxWord 6)
    (wr : Writable img.code m (s.tls.libc + 48) 8)
    (b : Readable m (v[4].get 64 + 280) 8) (hb : memLoad m (v[4].get 64 + 280) 64 = c.auxWord 31)
    (apart : Apart m (v[4].get 64 + 280) 8 (s.tls.libc+48) 8)
    (pageFull : Apart m (s.tls.libc+48) 8 (π.sym "__progname_full") 8)
    (pageName : Apart m (s.tls.libc+48) 8 (π.sym "__progname") 8)
    (str : CStringAt m (c.prognameFull s) c.name)
    (sep : Apart m (c.prognameFull s) (c.name.length+1) (s.tls.libc+48) 8)
    (wf : Writable img.code m (π.sym "__progname_full") 8)
    (wn : Writable img.code m (π.sym "__progname") 8)
    (slots : Apart m (π.sym "__progname_full") 8 (π.sym "__progname") 8)
    (sf : Apart m (c.prognameFull s) (c.name.length+1) (π.sym "__progname_full") 8)
    (sn : Apart m (c.prognameFull s) (c.name.length+1) (π.sym "__progname") 8) :
    ∃ n w out, n ≤ 19 + 8*c.name.length ∧ StepsN img n (atBlock 11 (b11 π) v m stack)
      (atBlock 18 (b18 π) w out stack) ∧
      memLoad out (π.sym "__progname_full") 64 = c.prognameFull s ∧
      memLoad out (π.sym "__progname") 64 = c.prognameFull s + BitVec.ofNat 64 (afterLastSlash c.name) ∧
      memLoad out (s.tls.libc+48) 64 = c.auxWord 6 ∧
      RegistersPreserved (4 :: 9 :: calleeSaved) v w ∧
      StoredApart m out [(s.tls.libc+48,8),(π.sym "__progname_full",8),(π.sym "__progname",8)] := by
  obtain ⟨n, u, bound, leadSteps, pointer, live⟩ := putPageSize hf placed v m stack c s hs pn a ha wr b hb apart
  let page := c.auxWord 6
  let mid := memStore m (s.tls.libc+48) page
  have frame := KeptApart.store m (s.tls.libc+48) page
  have same (i : Nat) (hi : i ≤ c.name.length) :
      memLoad mid (c.prognameFull s + BitVec.ofNat 64 i) 8 =
        memLoad m (c.prognameFull s + BitVec.ofNat 64 i) 8 := by
    have pos := toNat_add_ofNat str.1.1 (i := i) (by omega)
    have rd := str.1.sub (b := c.prognameFull s + BitVec.ofNat 64 i) (k := 1) (by omega) (by omega)
    exact memLoad_memStore_apart_kernel m page rd.1
      (sep.symm.sub str.1.1 (by omega) (by change _ + 1 ≤ _; omega)).symm
  have atName : CStringAt mid (c.prognameFull s) c.name :=
    ⟨frame.readable str.1, fun i hi => ⟨(str.2.1 i hi).1,
      (same i (by omega)).trans (str.2.1 i hi).2⟩, (same _ (by omega)).trans str.2.2⟩
  obtain ⟨k, w, out, bound', walk, kept, full, name, loads, backing⟩ :=
    nameWalk hf placed u mid stack _ _ pointer atName (frame.writable wf) (frame.writable wn)
      (frame.apart slots) (frame.apart sf) (frame.apart sn)
  let regs : List (Fin Reg.count) := [3,4,5,9,12,13,14,15,22,39,50,51,53]
  have all : RegistersPreserved regs v u := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
    simpa only [nameLive,regs,List.getElem_map] using
      List.getElem_of_eq live (i := j) (by simpa only [nameLive,regs,List.length_map] using hj)
  have carry : RegistersPreserved (4 :: 9 :: calleeSaved) v u :=
    all.mono (by decide)
  have pageWord := loads (s.tls.libc+48) 64 wr.1 (fun w hw => by
    rcases List.mem_cons.mp hw with rfl | t
    · exact frame.apart pageFull
    obtain rfl := List.mem_singleton.mp t
    exact frame.apart pageName)
  exact ⟨n+k, w, out, by omega, leadSteps.trans walk, full, name, pageWord.trans (memLoad_memStore_kernel img.code m _ rfl (by decide) page wr), carry.trans kept,
    (StoredApart.store m _ page).trans (ys := [(π.sym "__progname_full",8),(π.sym "__progname",8)]) ⟨backing,loads⟩⟩

private abbrev indexed (c : InitLibcCall) (s : InitLibcSyms) (ids : List (Fin 9)) :=
  ids.map (writtenRange c s)

private theorem indexedWord {c s cm m m'} {tlsOk tlsWrites}
    (ok : InitLibcOk s cm c tlsOk tlsWrites) {ids : List (Fin 9)}
    (writes : StoredApart m m' (indexed c s ids)) (space : Memory.space m = Memory.space c.mem)
    (i : Fin 9) (size : (writtenRange c s i).2 = 8) (untouched : i ∉ ids) :
    memLoad m' (writtenRange c s i).1 64 = memLoad m (writtenRange c s i).1 64 := by
  have rd := (writtenAt ok i).1.1
  rw [size] at rd
  apply writes.words.2 _ rd
  intro w hw
  obtain ⟨j, mem, rfl⟩ := List.mem_map.mp hw
  have sep := rangesApart ok i j (fun eq => untouched (eq ▸ mem))
  rw [size] at sep
  exact sep.of_space space

private theorem indexedAux {c s cm m m'} {tlsOk tlsWrites}
    (ok : InitLibcOk s cm c tlsOk tlsWrites) {ids : List (Fin 9)}
    (writes : StoredApart m m' (indexed c s ids)) (space : Memory.space m = Memory.space c.mem)
    (untouched : (1 : Fin 9) ∉ ids) (i : Nat) (hi : i < AUX_CNT) :
    memLoad m' (c.auxBase + BitVec.ofNat 64 (8*i)) 64 = memLoad m (c.auxBase + BitVec.ofNat 64 (8*i)) 64 := by
  have rd : Readable c.mem c.auxBase (8*AUX_CNT) := (writtenAt ok 1).1
  apply writes.words.2 _ (readableOffset rd (n := 8) (off := 8*i) (by omega)).1
  intro w hw
  obtain ⟨j, mem, rfl⟩ := List.mem_map.mp hw
  exact (slotApart rd.1 hi (rangesApart ok 1 j (fun eq => untouched (eq ▸ mem)))).of_space space

private theorem indexedName {c s cm m ids} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites)
    (writes : StoredApart c.mem m (indexed c s ids)) : CStringAt m (c.prognameFull s) c.name := by
  have pre := ok.name
  have load (i : Nat) (hi : i ≤ c.name.length) :
      memLoad m (c.prognameFull s + BitVec.ofNat 64 i) 8 =
      memLoad c.mem (c.prognameFull s + BitVec.ofNat 64 i) 8 := by
    have bound := toNat_add_ofNat pre.1.1 (i := i) (by omega)
    apply writes.loads _ _ (readableOffset pre.1 (off := i) (n := 1) (by omega)).1
    intro w hw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    have away := (ok.readsApart _ (List.mem_append_left _ (List.getElem_mem (l := c.writes s) (n := j.val) j.isLt))).2.2.1
    exact (away.symm.sub pre.1.1 (by omega) (by change _ + 1 ≤ _; omega)).symm
  exact ⟨writes.words.readable pre.1, fun i hi => ⟨(pre.2.1 i hi).1,
    (load i (by omega)).trans (pre.2.1 i hi).2⟩, (load _ (by omega)).trans pre.2.2⟩

private theorem sysinfoStored (m : KernelData) (s : InitLibcSyms) (x : BitVec 64) :
    StoredApart m (sysinfoMem m s x) [(s.tls.sysinfo,8)] := by
  by_cases zero : x = 0
  · rw [sysinfoMem, ite_eq_left zero]; exact .refl _ _
  · rw [sysinfoMem, ite_eq_right zero]; exact .store _ _ _

private abbrev auxSlot (c : InitLibcCall) (i : Nat) := c.auxBase + BitVec.ofNat 64 (8*i)

private theorem slotAddress (c : InitLibcCall) (i : Nat) :
    auxSlot c i = c.frame + BitVec.ofNat 64 (32+8*i) := by
  change c.frame + 32 + _ = _
  rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl


private theorem slotRead {c s cm} {tlsOk tlsWrites}
    (ok : InitLibcOk s cm c tlsOk tlsWrites) (i : Nat) (hi : i < AUX_CNT) :
    Readable c.mem (auxSlot c i) 8 :=
  readableOffset (writtenAt ok 1).1 (by change 8*i+8 ≤ 8*AUX_CNT; omega)

private theorem nameApart {c s cm} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites) (i : Fin 9) :
    Apart c.mem (c.prognameFull s) (c.name.length+1) (writtenRange c s i).1 (writtenRange c s i).2 :=
  (ok.readsApart _ (List.mem_append_left _ (List.getElem_mem ..))).2.2.1

private abbrev capMem (c : InitLibcCall) (s : InitLibcSyms) :=
  sysinfoMem (memStore (scannedMem c s) s.hwcap (c.auxWord 16)) s (c.auxWord 32)

private theorem capData {c s cm} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites) :
    StoredApart (scannedMem c s) (capMem c s) (indexed c s [4,5]) ∧
    memLoad (capMem c s) s.hwcap 64 = c.auxWord 16 ∧
    memLoad (capMem c s) s.tls.sysinfo 64 = c.sysinfo s := by
  let ms := scannedMem c s
  let mh := memStore ms s.hwcap (c.auxWord 16)
  have base : StoredApart c.mem ms (indexed c s [1,2,3]) := (scannedData ok).2.2.2
  have hw : StoredApart ms mh (indexed c s [4]) := .store ..
  have sys : StoredApart mh (capMem c s) (indexed c s [5]) := sysinfoStored ..
  have before : StoredApart c.mem mh (indexed c s [1,2,3,4]) := base.trans hw
  refine ⟨hw.trans sys, (indexedWord ok sys before.words.space 4 rfl (by decide)).trans ?_, ?_⟩
  · exact memLoad_memStore_kernel cm ms _ rfl (by decide) _ (base.words.writable (writtenAt ok 4).2)
  · by_cases zero : c.auxWord 32 = 0
    · change memLoad (if c.auxWord 32 = 0 then mh else _) s.tls.sysinfo 64 =
        (if c.auxWord 32 ≠ 0 then _ else _)
      rw [ite_eq_left zero, ite_eq_right (not_not_intro zero)]
      exact indexedWord ok before rfl 5 rfl (by decide)
    · change memLoad (if c.auxWord 32 = 0 then mh else _) s.tls.sysinfo 64 =
        (if c.auxWord 32 ≠ 0 then _ else _)
      rw [ite_eq_right zero, ite_eq_left zero]
      exact memLoad_memStore_kernel cm mh s.tls.sysinfo rfl (by decide) (c.auxWord 32)
        (before.words.writable (writtenAt ok 5).2)

private theorem setupName {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (c : InitLibcCall) {tlsOk tlsWrites} (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites)
    (stack : List (Frame KernelData)) :
    let s := InitLibcSyms.of π
    ∃ n w out, n ≤ 84 + 4*c.envs.length + 9*c.aux.length + 8*c.name.length ∧
      StepsN img n (atBlock 0 (b0 π) c.args c.mem stack) (atBlock 18 (b18 π) w out stack) ∧
      w[4].get 64 = c.frame ∧ w[9].get 64 = c.auxBase ∧ RegistersPreserved calleeSaved c.args w ∧
      StoredApart (capMem c s) out (indexed c s [6,7,8]) ∧
      memLoad out (s.tls.libc+48) 64 = c.auxWord 6 ∧
      memLoad out s.prognameFull 64 = c.prognameFull s ∧ memLoad out s.progname 64 = c.progname s := by
  let s := InitLibcSyms.of π
  let ms := scannedMem c s
  obtain ⟨n,v,bn,scan,pn,sp,aux,saved⟩ := scanTables hf placed c ok stack
  obtain ⟨slots,_,_,base⟩ := scannedData ok
  obtain ⟨cap,_,_⟩ := capData ok
  have both : StoredApart c.mem (capMem c s) (indexed c s [1,2,3,4,5]) := base.trans cap
  have addr (i : Nat) : v[4].get 64 + BitVec.ofNat 64 (32+8*i) = auxSlot c i := by
    rw [sp, slotAddress]
  have stride (i : Nat) (hi : i < AUX_CNT) (j : Fin 9) (ne : 1 ≠ j) :=
    slotApart (p := c.auxBase) (i := i) (writtenAt ok 1).1.1 hi (rangesApart ok 1 j ne)
  obtain ⟨k,u,bk,put,live⟩ := putCapabilities hf placed v ms stack (c.auxWord 16) (c.auxWord 32)
    ((addr 16).symm ▸ base.words.readable (slotRead ok 16 (by decide)))
    (by rw [show v[4].get 64 + 160 = auxSlot c 16 from addr 16]; exact slots 16 (by decide))
    ((addr 32).symm ▸ base.words.readable (slotRead ok 32 (by decide)))
    (by rw [show v[4].get 64 + 288 = auxSlot c 32 from addr 32]; exact slots 32 (by decide))
    ((addr 32).symm ▸ base.words.apart (stride 32 (by decide) 4 (by decide)))
    (base.words.writable (writtenAt ok 4).2) (base.words.writable (writtenAt ok 5).2)
  have regs := walkKept live
  have addr' (i : Nat) : u[4].get 64 + BitVec.ofNat 64 (32+8*i) = auxSlot c i := by
    rw [regs.get 4 (by decide) (by decide), addr]
  have word (i : Nat) (hi : i < AUX_CNT) :=
    (indexedAux ok cap base.words.space (by decide) i hi).trans (slots i hi)
  obtain ⟨l,w,out,bl,walk,full,name,page,regs',writes⟩ := pageNameHandoff hf placed u (capMem c s) stack c s rfl
    ((congrArg (Value.get 64) (regs.get 2 (by decide) (by decide))).trans pn)
    ((addr' 6).symm ▸ both.words.readable (slotRead ok 6 (by decide))) ((addr' 6).symm ▸ word 6 (by decide))
    (both.words.writable (writtenAt ok 6).2)
    ((addr' 31).symm ▸ both.words.readable (slotRead ok 31 (by decide))) ((addr' 31).symm ▸ word 31 (by decide))
    ((addr' 31).symm ▸ both.words.apart (stride 31 (by decide) 6 (by decide)))
    (both.words.apart (rangesApart ok 6 7 (by decide))) (both.words.apart (rangesApart ok 6 8 (by decide)))
    (indexedName ok both) (both.words.apart (nameApart ok 6))
    (both.words.writable (writtenAt ok 7).2) (both.words.writable (writtenAt ok 8).2)
    (both.words.apart (rangesApart ok 7 8 (by decide)))
    (both.words.apart (nameApart ok 7)) (both.words.apart (nameApart ok 8))
  have kept := (regs.mono (show (4 :: 9 :: calleeSaved) ⊆ _ by decide)).trans regs'
  exact ⟨n+k+l,w,out,by omega,(scan.trans put).trans walk,
    (congrArg (Value.get 64) (kept.get 4 (by decide) (by decide))).trans sp,
    (congrArg (Value.get 64) (kept.get 9 (by decide) (by decide))).trans aux,
    saved.trans (kept.mono (by decide)),writes,page,full,name⟩


private theorem callTls {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (w : Values Value Reg.count)
    (out : KernelData) (stack : List (Frame KernelData)) (frame : BitVec 64)
    (sp : w[4].get 64 = frame) (push : Writable img.code out (frame-8) 8) :
    ∃ args, (atBlock 18 (b18 π) w out stack).blockStep img =
      .ofOption (Thread.enterFn img "__init_tls" args (memStore out (frame-8) (π.pc code 59))
        (.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack)) ∧
      args[4].get 64 = frame-8 ∧ args[7].get 64 = w[9].get 64 ∧
      RegistersPreserved calleeSaved w args := by
  refine ⟨?_, ?move, ?_, ?_, ?_⟩
  case move =>
    rw [Thread.blockStep_enter hf, b18_eval]
    dsimp only
    erw [sp, ite_eq_left push,
      Thread.transfer_call_fn_of (k := 19) img "__init_libc" 18 stack _ _ _ (fr := _) rfl]
  · exact Value.get_mk64 _
  · exact Value.get_mk64 _
  · unfold calleeSaved
    program_keep <;> subst_vars <;> rfl

theorem toInitTls {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (c : InitLibcCall) {tlsOk tlsWrites}
    (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites)
    (stack : List (Frame KernelData)) :
    let s := InitLibcSyms.of π
    ∃ n u args m, n ≤ 86 + 4*c.envs.length + 9*c.aux.length + 8*c.name.length ∧
      StepsN img n (atBlock 0 (b0 π) c.args c.mem stack) u ∧
      u.fn = "__init_libc" ∧ u.stack = stack ∧
      u.step img = .ofOption (Thread.enterFn img "__init_tls" args m
        (.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack)) ∧
      c.AtInitTls s args m ∧ memLoad m (c.frame-8) 64 = π.pc code 59 ∧
      (∃ b, m = {c.mem with backing := b}) ∧ LoadsKept c.mem c.mem m (c.writes s) ∧
      m.backing.nextPage = c.mem.backing.nextPage := by
  let s := InitLibcSyms.of π
  obtain ⟨n,w,out,bn,path,sp,aux,kept,name,page,full,basename⟩ := setupName hf placed c ok stack
  obtain ⟨slots,env,vec,base⟩ := scannedData ok
  obtain ⟨cap,hw,sys⟩ := capData ok
  have before : StoredApart c.mem out (indexed c s [1,2,3,4,5,6,7,8]) := (base.trans cap).trans name
  have wr : Writable img.code out (c.frame-8) 8 := before.words.writable (writtenAt ok 0).2
  obtain ⟨args,call,argSp,argAux,argSaved⟩ := callTls hf w out stack c.frame sp wr
  let m := memStore out (c.frame-8) (π.pc code 59)
  have pushed : StoredApart out m (indexed c s [0]) := .store ..
  have stage : StoredApart (capMem c s) m (indexed c s [6,7,8,0]) := name.trans pushed
  have after : StoredApart (scannedMem c s) m (indexed c s [4,5,6,7,8,0]) := cap.trans stage
  have last : StoredApart c.mem m (indexed c s [1,2,3,4,5,6,7,8,0]) := base.trans after
  have all : StoredApart c.mem m (c.writes s) := by
    refine ⟨last.backing, fun p bits low apart => last.loads p bits low ?_⟩
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact apart _ (List.getElem_mem ..)
  obtain ⟨byte,hbyte⟩ := placed.byte_mem (i := code.offsets.get 59) (by decide +kernel)
  have low : (π.pc code 59).toNat < Memory.userLimit := ok.codeLow _ hbyte
  have ret : memLoad m (c.frame-8) 64 = π.pc code 59 :=
    memLoad_memStore_kernel img.code out _ rfl (by decide) _ wr
  have saved := kept.trans argSaved
  obtain ⟨j,u,bj,toCall,fn,frames,step⟩ := before_transfer (atBlock 18 (b18 π) w out stack) hf
  change j ≤ 2 at bj
  refine ⟨n+j,u,args,m,by omega,path.trans toCall,fn,frames,step.trans call,?_,ret,all.backing,all.loads,
    (nextPage_memStore ..).trans path.nextPage⟩
  exact {
    rsp := argSp, rdi := argAux.trans aux,
    df := (congrArg (Value.get 1) (saved.get 22 (by decide) (by decide))).trans ok.df,
    saved := saved, ret := all.words.readable (writtenAt ok 0).1, retLow := ret ▸ low,
    aux := fun i hi => by
      simpa only [auxArray, List.getElem_map, List.getElem_range, InitLibcCall.auxWord] using
        (indexedAux ok after base.words.space (by decide) i hi).trans (slots i hi),
    globals := {
      environ := (indexedWord ok after base.words.space 2 rfl (by decide)).trans env,
      auxv := (indexedWord ok after base.words.space 3 rfl (by decide)).trans vec,
      hwcap := (indexedWord ok stage (base.trans cap).words.space 4 rfl (by decide)).trans hw,
      sysinfo := (indexedWord ok stage (base.trans cap).words.space 5 rfl (by decide)).trans sys,
      pageSize := (indexedWord ok pushed before.words.space 6 rfl (by decide)).trans page,
      prognameFull := (indexedWord ok pushed before.words.space 7 rfl (by decide)).trans full,
      progname := (indexedWord ok pushed before.words.space 8 rfl (by decide)).trans basename }
    kept := all.words.afterTimers
    nextPage := (nextPage_memStore ..).trans path.nextPage }


private abbrev tlsWithCursor (s : InitTlsSyms) (cm : CodeMap) :=
  (initTlsSpec s cm).withReturnStore fun c k => k.backing.nextPage = c.mem.backing.nextPage

theorem throughInitTls {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (env : initLibcEnv.HoldsCalls img π) (c : InitLibcCall) (ok : InitLibcOk (InitLibcSyms.of π) img.code c)
    (stack : List (Frame KernelData)) {K} {L : Lifting img K} {tid}
    (cur : c.mem.current = some tid) (alone : TaskAlone c.mem tid) {α : Type}
    {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {acc : List α} {b limit : Nat} (size : c.ctxSize ≤ limit)
    (resume : ∀ args m o rs, c.AtInitTls (InitLibcSyms.of π) args m →
      (∃ backing, m = {c.mem with backing}) → LoadsKept c.mem c.mem m (c.writes (InitLibcSyms.of π)) →
      (initTlsSpec (InitTlsSyms.of π) img.code).post ⟨args,m,c.phdrs⟩ o rs →
      o.store.backing.nextPage = c.mem.backing.nextPage →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (atBlock 19 (b19 π) o.values o.store stack)) :
    CallsSegment L tid obs Q (86 + 9*limit +
      (1 + callsBudget img "__init_tls" (tlsWithCursor (InitTlsSyms.of π) img.code) limit + 1 + b)) acc
      (atBlock 0 (b0 π) c.args c.mem stack) := by
  let s := InitLibcSyms.of π
  let S := initTlsSpec s.tls img.code
  obtain ⟨n,u,args,m,bound,path,name,frames,step,pre,word,back,loads,cursor⟩ := toInitTls hf placed c ok stack
  obtain ⟨⟨tls,_,_⟩,_⟩ := env
  change SatisfiesCalls img "__init_tls" S at tls
  let tc : InitTlsCall := ⟨args,m,c.phdrs⟩
  have entryLoc (loc : ExpiryLocalImage img) : ExpiryLocal img.code (b0 π) := loc _ _ 0 _ hf rfl
  have siteLoc (loc : ExpiryLocalImage img) : ExpiryLocal img.code u.cursor.body :=
    (stepsN_expiredKernel loc (entryLoc loc) path 0 {} ⟨.monotonic,0⟩ default).2.1
  have cur' : m.current = some tid := by obtain ⟨bk,rfl⟩ := back; exact cur
  have alone' : TaskAlone m tid := by obtain ⟨bk,rfl⟩ := back; exact alone
  have call := step
  rw [← name, ← frames] at call
  have tail := SatisfiesCalls.call_cont (L := L) (tid := tid) (obs := obs) (Q := Q) (acc := acc)
    (b := b) (initTlsSpec_nextPage tls) (c := tc) (Nat.le_trans (c.tlsSize_le args m) size)
    (show S.pre tc args m from ⟨rfl,rfl,(ok.tls _ _ pre).1⟩) cur' alone' siteLoc call
  apply (CallsInvariant.steps (t := atBlock 0 (b0 π) c.args c.mem stack) entryLoc path
    (tail ?returned ?stopped)).mono
  case returned =>
    intro o rs post
    obtain ⟨post,cursorOut⟩ := post
    have tag := post.2.2.2.1
    change o.tag = some ⟨64, memLoad m (args[4].get 64) 64⟩ at tag
    rw [pre.rsp, word] at tag
    rw [name, frames]
    exact ⟨_,ret_call_next img _ _ _ _ _ _ _ (by rw [tag]; simp [Frame.accepts]) hf
      (show (ir π).blocks 19 = some (b19 π) from rfl),resume args m o rs pre back loads post (cursorOut.trans cursor)⟩
  case stopped => intro v rs _ stopped; exact False.elim stopped
  change c.envs.length + c.aux.length + c.name.length + c.phdrs.length ≤ limit at size
  exact Nat.add_le_add_right (show n ≤ 86 + 9*limit by omega) _


private theorem callSsp {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (w : Values Value Reg.count)
    (m : KernelData) (stack : List (Frame KernelData)) (frame : BitVec 64)
    (sp : w[4].get 64 = frame) (rd : Readable m (frame+232) 8) (push : Writable img.code m (frame-8) 8) :
    ∃ args, (atBlock 19 (b19 π) w m stack).blockStep img =
      .ofOption (Thread.enterFn img "__init_ssp" args (memStore m (frame-8) (π.pc code 61))
        (.call "__init_libc" 20 (some ⟨64,π.pc code 61⟩) :: stack)) ∧
      args[4].get 64 = frame-8 ∧ args[7].get 64 = memLoad m (frame+232) 64 ∧
      RegistersPreserved calleeSaved w args := by
  refine ⟨?_, ?move, ?_, ?_, ?_⟩
  case move =>
    rw [Thread.blockStep_enter hf, b19_eval]
    dsimp only
    erw [sp, ite_eq_left rd, ite_eq_left push,
      Thread.transfer_call_fn_of (k := 20) img "__init_libc" 19 stack _ _ _ (fr := _) rfl]
  · exact Value.get_mk64 _
  · exact Value.get_mk64 _
  · unfold calleeSaved
    program_keep <;> subst_vars <;> rfl

private theorem frameAligned {c s code} {tlsOk tlsWrites} (ok : InitLibcOk s code c tlsOk tlsWrites) : c.frame.toNat % 16 = 0 := by
  have h := ok.aligned
  change (c.rsp-344).toNat % 16 = 0
  simp only [BitVec.toNat_sub, BitVec.toNat_add] at *
  change ((2^64 - 344 + c.rsp.toNat) % (2^64)) % 16 = 0
  change ((c.rsp.toNat + 8) % (2^64)) % 16 = 0 at h
  omega

private theorem tlsEffects {s cm c o rs} (post : (initTlsSpec s cm).post c o rs) :
    ∃ tid, c.mem.current = some tid ∧ CallsKeptApart c.mem o.store tid
        (fun task => {task with clearChildTid := s.threadListLock}) (c.writes s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨tid,cur,frame,_⟩,_⟩ := post
  exact ⟨tid,cur,frame⟩

private theorem tlsReturnState {s cm c o rs} (post : (initTlsSpec s cm).post c o rs) :
    Memory.space o.store = Memory.space c.mem ∧
      ∀ tid, c.mem.current = some tid →
        ∃ task, o.store.task? tid = some task ∧ task.clearChildTid = s.threadListLock := by
  obtain ⟨tid,cur,⟨⟨old,ph,k,found,times,back⟩,_⟩⟩ := tlsEffects post
  have state := TimersExpired.memory times
  constructor
  · rw [back]
    exact congrArg (fun x => x.getD {}) (state.1.trans (currentSpace_setTask _ tid old _ cur found rfl))
  · intro t ht
    cases Option.some.inj (cur.symm.trans ht)
    refine ⟨{old with phase := ph, clearChildTid := s.threadListLock}, ?_, rfl⟩
    rw [back]
    change k.tasks.get? tid = _
    rw [state.2.2.2]
    change (c.mem.setTask tid {old with phase := ph, clearChildTid := s.threadListLock}).task? tid = _
    simp [task?_setTask]

private theorem sspPre {c s cm} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites) {args : Values Value Reg.count} {data : KernelData}
    (pc : BitVec 64) (low : pc.toNat < Memory.userLimit)
    (sp : args[4].get 64 = c.frame-8) (df : args[22].get 1 = 0)
    (rd : Readable data (c.frame-8) 8) (wr : Writable cm data (c.frame-8) 8)
    (wide : RegsWide Activation.calleeSavedNumbers args) :
    let m := memStore data (c.frame-8) pc
    (arrayFnSpec cm emptyFootprint).pre (args,m) args m := by
  have aligned := frameAligned ok
  have ret := memLoad_memStore_kernel cm data _ rfl (by decide) pc wr
  refine ⟨rfl,rfl,df,?_,?_,?_,?_,?_⟩
  · rw [sp, BitVec.sub_add_cancel]
    exact aligned
  · rw [sp]; exact rd.memStore _ _
  · rw [sp, ret]; exact low
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    change Readable _ (args[4].get 64 - 0) 0 ∧ Writable _ _ (args[4].get 64 - 0) 0
    rw [sp,show c.frame-8-0 = c.frame-8 by bv_omega]
    exact ⟨(rd.sub (Nat.le_refl _) (by omega)).memStore _ _, (wr.sub (Nat.le_refl _) (by omega)).memStore _ _⟩
  · refine ⟨?_, wide, ?_, ?_⟩
    · intro r hr; simp [emptyFootprint] at hr
    · intro w hw; simp [emptyFootprint] at hw
    · intro r hr; simp [emptyFootprint] at hr

structure TlsReturnMemory (c : InitLibcCall) (s : InitLibcSyms) (cm : CodeMap)
    (entry out : KernelData) (tlsWrites : List Range) : Prop where
  read : ∀ {a n}, Readable c.mem a n → Readable out a n
  write : ∀ {a n}, Readable c.mem a n → Writable cm c.mem a n → Writable cm out a n
  apart : ∀ {a b n k}, Readable c.mem a n → Readable c.mem b k →
    Apart c.mem a n b k → Apart out a n b k
  word : ∀ {a}, Readable c.mem a 8 → (∀ w ∈ tlsWrites, Apart c.mem a 8 w.1 w.2) →
    memLoad out a 64 = memLoad entry a 64

private theorem builtinReturnMemory {c s cm args m o rs}
    (tls : c.AtInitTls s args m)
    (post : (initTlsSpec s.tls cm).post ⟨args,m,c.phdrs⟩ o rs) :
    TlsReturnMemory c s cm m o.store ((⟨args,m,c.phdrs⟩ : InitTlsCall).writes s.tls) := by
  have base := tls.kept.bytes.1
  have view := (tlsReturnState post).1.trans base
  obtain ⟨_,_,frame⟩ := tlsEffects post
  exact ⟨fun h => ⟨h.1,h.2.of_space view⟩,
    fun _ h => ⟨h.1,h.2.1.of_space view,fun x hx => (h.2.2 x hx).of_space view⟩,
    fun _ _ h => h.of_space view, fun rd sep => frame.2 _ rd.1 fun w hw => (sep w hw).of_space base⟩

theorem throughSspAfterTls {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (source : Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint))
    (cap : Nat) (bound : InitSspBounded img π cap)
    (c : InitLibcCall) {tlsOk tlsWrites} (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites)
    {args m} (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    (o : Output Value KernelData Reg.count)
    (memory : TlsReturnMemory c (InitLibcSyms.of π) img.code m o.store (tlsWrites ⟨args,m,c.phdrs⟩))
    (rsp : o.values[4] = ⟨64,args[4].get 64 + 8⟩)
    (regs : RegistersPreserved calleeSavedButFs args o.values)
    (stack : List (Frame KernelData)) {K} {L : Lifting img K} {tid}
    {α : Type} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc : List α} {b : Nat}
    (resume : ∀ v k, v[4].get 64 = c.frame → RegistersPreserved calleeSaved o.values v →
      KeptApart o.store k [(c.frame-8,8)] → k.backing.nextPage = o.store.backing.nextPage →
      CallsSegment L tid obs Q b acc (atBlock 20 (b20 π) v k stack)) :
    CallsSegment L tid obs Q (2 + (cap + 1 + b)) acc (atBlock 19 (b19 π) o.values o.store stack) := by
  let pc := π.pc code 61
  let pushed := memStore o.store (c.frame-8) pc
  have rd : Readable o.store (c.frame+232) 8 := (slotAddress c 25) ▸ memory.read (slotRead ok 25 (by decide))
  have wr := memory.write (writtenAt ok 0).1 (writtenAt ok 0).2
  have sp : o.values[4].get 64 = c.frame := by
    rw [rsp, Value.get_mk64]
    change args[4].get 64 + 8 = c.frame
    rw [tls.rsp,BitVec.sub_add_cancel]
  obtain ⟨a,move,whereSp,_,saved⟩ := callSsp hf o.values o.store stack c.frame sp rd wr
  obtain ⟨_,incode⟩ := placed.byte_mem (i := code.offsets.get 61) (by decide +kernel)
  have df := ((congrArg (Value.get 1) (saved.get 22 (by decide) (by decide))).trans
    (congrArg (Value.get 1) (regs.get 22 (by decide) (by decide)))).trans tls.df
  have wide : RegsWide Activation.calleeSavedNumbers a := by
    apply RegsWide.calleeSavedNumbers_of_get
    · rw [saved.get 3 (by decide) (by decide), regs.get 3 (by decide) (by decide),
        tls.saved.get 3 (by decide) (by decide)]
      exact ok.wide ⟨3, by decide⟩ (by decide)
    · rw [saved.get 5 (by decide) (by decide), regs.get 5 (by decide) (by decide),
        tls.saved.get 5 (by decide) (by decide)]
      exact ok.wide ⟨5, by decide⟩ (by decide)
    · rw [saved.get 12 (by decide) (by decide), regs.get 12 (by decide) (by decide),
        tls.saved.get 12 (by decide) (by decide)]
      exact ok.wide ⟨12, by decide⟩ (by decide)
    · rw [saved.get 13 (by decide) (by decide), regs.get 13 (by decide) (by decide),
        tls.saved.get 13 (by decide) (by decide)]
      exact ok.wide ⟨13, by decide⟩ (by decide)
    · rw [saved.get 14 (by decide) (by decide), regs.get 14 (by decide) (by decide),
        tls.saved.get 14 (by decide) (by decide)]
      exact ok.wide ⟨14, by decide⟩ (by decide)
    · rw [saved.get 15 (by decide) (by decide), regs.get 15 (by decide) (by decide),
        tls.saved.get 15 (by decide) (by decide)]
      exact ok.wide ⟨15, by decide⟩ (by decide)
  have hp := sspPre ok pc (ok.codeLow _ incode) whereSp df (memory.read (writtenAt ok 0).1) wr wide
  let frames := Frame.call "__init_libc" 20 (some ⟨64,pc⟩) :: stack
  have source' := arrayFnSpec_nextPage source
  obtain ⟨t,o',entry,_,_⟩ := source' (a,pushed) a pushed hp
  have under : Thread.enterFn img "__init_ssp" a pushed frames = some (t.withStack frames) := by
    rw [Thread.enterFn_stack (stack := []) frames, entry]; rfl
  rw [under] at move
  have path : StepsN img 2 (atBlock 19 (b19 π) o.values o.store stack) (t.withStack frames) :=
    StepsN.of_blockStep (F := ir π) hf move
  apply CallsInvariant.steps (fun loc => loc _ _ 19 _ hf rfl) path
  apply CallsInvariant.of_satisfies (b := b) source' (bound := fun _ => cap) bound hp under
  intro out hp'
  obtain ⟨⟨rsp,regs,tag,keeps⟩,same⟩ := hp'
  change out.tag = some ⟨64,memLoad pushed (a[4].get 64) 64⟩ at tag
  have word : memLoad pushed (c.frame-8) 64 = pc := memLoad_memStore_kernel img.code _ _ rfl (by decide) pc wr
  rw [whereSp,word] at tag
  refine ⟨_,ret_call_next img _ _ _ _ _ _ _ (by rw [tag]; simp [Frame.accepts]) hf
    (show (ir π).blocks 20 = some (b20 π) from rfl),resume _ _ ?_ (saved.trans regs) ?_ ?_⟩
  · rw [rsp,Value.get_mk64]
    change a[4].get 64 + 8 = c.frame
    rw [whereSp,BitVec.sub_add_cancel]
  · have noWrites : KeptApart pushed out.store [] := by
      refine ⟨keeps.1,fun p low _ => keeps.2 p low ?_⟩
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      intro i hi j hj
      change j < 0 at hj
      omega
    simpa only [List.append_nil] using (KeptApart.store o.store (c.frame-8) pc).trans noWrites
  · exact same.trans (nextPage_memStore ..)

theorem throughInitSsp {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (source : Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint))
    (cap : Nat) (bound : InitSspBounded img π cap)
    (c : InitLibcCall) (ok : InitLibcOk (InitLibcSyms.of π) img.code c)
    {args m rs} (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    (back : ∃ bk, m = {c.mem with backing := bk})
    (o : Output Value KernelData Reg.count)
    (post : (initTlsSpec (InitTlsSyms.of π) img.code).post ⟨args,m,c.phdrs⟩ o rs)
    (stack : List (Frame KernelData)) {K} {L : Lifting img K} {tid}
    {α : Type} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc : List α} {b : Nat}
    (resume : ∀ v k, v[4].get 64 = c.frame → RegistersPreserved calleeSaved o.values v →
      KeptApart o.store k [(c.frame-8,8)] → k.backing.nextPage = o.store.backing.nextPage →
      CallsSegment L tid obs Q b acc (atBlock 20 (b20 π) v k stack)) :
    CallsSegment L tid obs Q (2 + (cap + 1 + b)) acc (atBlock 19 (b19 π) o.values o.store stack) := by
  obtain ⟨_,rfl⟩ := back
  exact throughSspAfterTls hf placed source cap bound c ok tls o (builtinReturnMemory tls post)
    post.2.1 post.2.2.1 stack resume

private theorem auxWordNat {c s cm} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites) (i : Nat) :
    (c.auxWord i).toNat = auxValue c.aux i := by
  apply Nat.mod_eq_of_lt
  cases h : (c.aux.filter fun e => decide (e.1 = i)).getLast? with
  | none => simp only [auxValue,h,Option.map_none,Option.getD_none]; decide
  | some e =>
    have mem := (List.mem_filter.mp (List.mem_of_getLast? h)).1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    simpa only [auxValue,h,Option.map_some,Option.getD_some] using
      (ok.auxv.2.1 j hj).2.2.1

open LinuxUser.Loader in
private theorem secureWords {c s cm} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites) :
    LibcSecure c.aux ↔ ¬(c.auxWord 11 = c.auxWord 12 ∧ c.auxWord 13 = c.auxWord 14 ∧ c.auxWord 23 = 0) := by
  change ¬(_ = _ ∧ _ = _ ∧ _ = 0) ↔ _
  rw [← auxWordNat ok AT_UID, ← auxWordNat ok AT_EUID, ← auxWordNat ok AT_GID, ← auxWordNat ok AT_EGID,
    ← auxWordNat ok AT_SECURE]
  simp only [BitVec.toNat_eq]
  rfl

private abbrev branchRegs : List (Fin Reg.count) := 4 :: calleeSaved

theorem secureBranchAfterTls {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (c : InitLibcCall)
    {tlsOk tlsWrites} (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites) (v : Values Value Reg.count) (m : KernelData)
    (stack : List (Frame KernelData)) (sp : v[4].get 64 = c.frame)
    (words : ∀ i ∈ ([11,12,13,14,23] : List Nat), Readable m (auxSlot c i) 8 ∧
      memLoad m (auxSlot c i) 64 = c.auxWord i) :
    ∃ n w, n ≤ 9 ∧ StepsN img n (atBlock 20 (b20 π) v m stack)
      (atBlock (if LibcSecure c.aux then 21 else 36) (if LibcSecure c.aux then b21 π else b36 π) w m stack) ∧
      RegistersPreserved branchRegs v w := by
  have atSp (u : Values Value Reg.count) (hu : u[4].get 64 = c.frame) (i : Nat) (hi : i ∈ [11,12,13,14,23]) :
      Readable m (u[4].get 64 + BitVec.ofNat 64 (32+8*i)) 8 ∧
      memLoad m (u[4].get 64 + BitVec.ofNat 64 (32+8*i)) 64 = c.auxWord i := by
    rw [hu, ← slotAddress]; exact words i hi
  obtain ⟨ra,wa⟩ : Readable m (v[4].get 64 + 120) 8 ∧
      memLoad m (v[4].get 64 + 120) 64 = c.auxWord 11 := atSp v sp 11 (by decide)
  obtain ⟨rb,wb⟩ : Readable m (v[4].get 64 + 128) 8 ∧
      memLoad m (v[4].get 64 + 128) 64 = c.auxWord 12 := atSp v sp 12 (by decide)
  by_cases uid : c.auxWord 11 = c.auxWord 12
  case neg =>
    have sec := (secureWords ok).2 (fun h => uid h.1)
    rw [ite_eq_left sec,ite_eq_left sec]
    refine ⟨3,?_,by decide,jump hf 20 21 _ _ rfl v m stack ?branch,?_⟩
    case branch =>
      rw [b20_eval,ite_eq_left rb,ite_eq_left ra,wa,wb,cmpSpec_ZF,ite_eq_right (fun h => uid (beq_iff_eq.mp h))]
    unfold branchRegs calleeSaved; program_keep <;> subst_vars <;> rfl
  obtain ⟨u,path,ku⟩ : ∃ u, StepsN img 3 (atBlock 20 (b20 π) v m stack) (atBlock 25 (b25 π) u m stack) ∧
      RegistersPreserved branchRegs v u := by
    refine ⟨?_,jump hf 20 25 _ _ rfl v m stack ?branch,?_⟩
    case branch => rw [b20_eval,ite_eq_left rb,ite_eq_left ra,wa,wb,cmpSpec_ZF,ite_eq_left (beq_iff_eq.mpr uid)]
    unfold branchRegs calleeSaved; program_keep <;> subst_vars <;> rfl
  have usp := (congrArg (Value.get 64) (ku.get 4 (by decide) (by decide))).trans sp
  obtain ⟨rg,wg⟩ : Readable m (u[4].get 64 + 136) 8 ∧
      memLoad m (u[4].get 64 + 136) 64 = c.auxWord 13 := atSp u usp 13 (by decide)
  obtain ⟨rh,wh⟩ : Readable m (u[4].get 64 + 144) 8 ∧
      memLoad m (u[4].get 64 + 144) 64 = c.auxWord 14 := atSp u usp 14 (by decide)
  by_cases gid : c.auxWord 13 = c.auxWord 14
  case neg =>
    have sec := (secureWords ok).2 (fun h => gid h.2.1)
    rw [ite_eq_left sec,ite_eq_left sec]
    refine ⟨6,?_,by decide,path.trans (jump hf 25 21 _ _ rfl u m stack ?branch),ku.trans ?_⟩
    case branch =>
      rw [b25_eval,ite_eq_left rh,ite_eq_left rg,wg,wh,cmpSpec_ZF,beq_eq_false_iff_ne.mpr gid]
      rfl
    unfold branchRegs calleeSaved; program_keep <;> subst_vars <;> rfl
  obtain ⟨w,more,kw⟩ : ∃ w, StepsN img 3 (atBlock 25 (b25 π) u m stack) (atBlock 26 (b26 π) w m stack) ∧
      RegistersPreserved branchRegs u w := by
    refine ⟨?_,jump hf 25 26 _ _ rfl u m stack ?branch,?_⟩
    case branch =>
      rw [b25_eval,ite_eq_left rh,ite_eq_left rg,wg,wh,cmpSpec_ZF,beq_iff_eq.mpr gid]; rfl
    unfold branchRegs calleeSaved; program_keep <;> subst_vars <;> rfl
  have saved := ku.trans kw
  have wsp := (congrArg (Value.get 64) (saved.get 4 (by decide) (by decide))).trans sp
  obtain ⟨rs,ws⟩ : Readable m (w[4].get 64 + 216) 8 ∧
      memLoad m (w[4].get 64 + 216) 64 = c.auxWord 23 := atSp w wsp 23 (by decide)
  by_cases zero : c.auxWord 23 = 0
  case neg =>
    have sec := (secureWords ok).2 (fun h => zero h.2.2)
    rw [ite_eq_left sec,ite_eq_left sec]
    refine ⟨8,?_,by decide,(path.trans more).trans (jump hf 26 21 _ _ rfl w m stack ?branch),saved.trans ?_⟩
    case branch => rw [b26_eval,ite_eq_left rs,ws,cmpSpec_ZF,beq_eq_false_iff_ne.mpr zero]; rfl
    unfold branchRegs calleeSaved; program_keep <;> subst_vars <;> rfl
  have ordinary : ¬LibcSecure c.aux := fun h => (secureWords ok).1 h ⟨uid,gid,zero⟩
  rw [ite_eq_right ordinary,ite_eq_right ordinary]
  obtain ⟨a,pass,ka⟩ : ∃ a, StepsN img 2 (atBlock 26 (b26 π) w m stack) (atBlock 27 (b27 π) a m stack) ∧
      RegistersPreserved branchRegs w a := by
    refine ⟨?_,jump hf 26 27 _ _ rfl w m stack ?branch,?_⟩
    case branch => rw [b26_eval,ite_eq_left rs,ws,cmpSpec_ZF,beq_iff_eq.mpr zero]; rfl
    unfold branchRegs calleeSaved; program_keep <;> subst_vars <;> rfl
  refine ⟨9,?_,by decide,((path.trans more).trans pass).trans (jump hf 27 36 _ _ rfl a m stack ?branch),
    (saved.trans ka).trans ?_⟩
  case branch => rw [b27_eval]
  unfold branchRegs calleeSaved; program_keep <;> subst_vars <;> rfl

theorem secureBranch {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (c : InitLibcCall)
    (ok : InitLibcOk (InitLibcSyms.of π) img.code c) (v : Values Value Reg.count) (m : KernelData)
    (stack : List (Frame KernelData)) (sp : v[4].get 64 = c.frame)
    (words : ∀ i ∈ ([11,12,13,14,23] : List Nat), Readable m (auxSlot c i) 8 ∧
      memLoad m (auxSlot c i) 64 = c.auxWord i) :
    ∃ n w, n ≤ 9 ∧ StepsN img n (atBlock 20 (b20 π) v m stack)
      (atBlock (if LibcSecure c.aux then 21 else 36) (if LibcSecure c.aux then b21 π else b36 π) w m stack) ∧
      RegistersPreserved branchRegs v w :=
  secureBranchAfterTls hf c ok v m stack sp words

private theorem filesAtExpiry {last : KernelData} :
    ExpiryKeeps (InitLibcCall.SecureFilesKept last) := by
  rintro k file opened st dl tm hf ht hd ⟨proc,procs,tables,mid,hist,files⟩
  refine ⟨proc,procs,tables,_,hist.appendExpiry tm (files ▸ hf) ht hd,?_⟩
  exact congrArg (fun fs => (expiredKernel ({k with openFiles := fs}) file st dl tm).openFiles) files

private theorem doneAtExpiry {c s rs} :
    ExpiryKeeps (fun k => InitLibcCall.SecureDone c s rs (some k)) := by
  rintro k file opened st dl tm hf ht hd ⟨sp,v,kp,opens,eq,ret,sign,len,last,openSteps,out,modes,input,first⟩
  have keep := out k rfl
  refine ⟨sp,v,kp,opens,eq,ret,sign,len,last,openSteps,?_,modes,input,first⟩
  intro m hm
  cases hm
  obtain ⟨t,calls⟩ := keep.2.2
  exact ⟨keep.1,filesAtExpiry _ _ _ _ _ _ hf ht hd keep.2.1,t,
    CallsKeptApart.expiredKernel calls _ _ _ _ _ hf ht hd⟩

private theorem returnAtExpiry {s c rs tlsPost} (out : Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => InitLibcCall.Returned c s tlsPost {out with store := k} rs) := by
  rintro k file opened st dl tm hf ht hd
    ⟨sp,regs,tag,globals,tid,args,m,o,rs',enter,tls,fs,branch⟩
  refine ⟨sp,regs,tag,globals.carry fun _ _ => rfl,tid,args,m,o,rs',enter,tls,fs,?_⟩
  rcases branch with ⟨ordinary,eq,t,frame⟩ | ⟨secure,flag,frame,fds,tail,eq,pollFrom,done_⟩
  · exact .inl ⟨ordinary,eq,t,CallsKeptApart.expiredKernel frame _ _ _ _ _ hf ht hd⟩
  · exact .inr ⟨secure,flag,frame,fds,tail,eq,pollFrom,doneAtExpiry _ _ _ _ _ _ hf ht hd done_⟩

theorem libcReturnOf {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (c : InitLibcCall)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (sp : v[4].get 64 = c.frame) (rd : Readable m c.rsp 8)
    (word : memLoad m c.rsp 64 = memLoad c.mem c.rsp 64)
    (low : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit)
    {rs : List (KernelState × Decision)} {K} {L : Lifting img K} {tid}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {mayFault : Bool} {S : VM.CallsSpec mayFault} {sc : S.Ctx} {endpointMap : Knows}
    {tlsPost : InitTlsCall → Output Value KernelData Reg.count → List (KernelState × Decision) → Prop}
    (toPost : ∀ o rs, c.Returned (InitLibcSyms.of π) tlsPost o rs → S.post sc o rs)
    (finish : ∀ o : Output Value KernelData Reg.count,
      o.store = m → o.values[4] = ⟨64,c.rsp+8⟩ → RegistersPreserved calleeSaved v o.values →
      o.tag = some ⟨64, memLoad c.mem c.rsp 64⟩ → c.Returned (InitLibcSyms.of π) tlsPost o rs) :
    CallsSegment L tid obs (CallsEnd (K := endpointMap) img S sc stack tid obs acc)
      2 (acc ++ callsObserved obs rs) (atBlock 36 (b36 π) v m stack) := by
  have slot : v[4].get 64 + 344 = c.rsp := by rw [sp]; exact BitVec.sub_add_cancel ..
  have past : v[4].get 64 + 352 = c.rsp+8 := by rw [sp]; change c.rsp-344+352 = _; bv_omega
  obtain ⟨o,eval,post⟩ : ∃ o, (b36 π).eval (dialect img.code) v m = .returned o ∧
      c.Returned (InitLibcSyms.of π) tlsPost o rs := by
    refine ⟨?_,?eval,?done⟩
    case eval => rw [b36_eval,slot,ite_eq_left ⟨rd,word ▸ low⟩]
    case done =>
      apply finish _ rfl
      · exact congrArg (fun x => Value.mk 64 x) past
      · unfold calleeSaved; program_keep <;> subst_vars <;> rfl
      · exact congrArg (fun x => some (Value.mk 64 x)) word
  let base := atBlock 36 (b36 π) v m []
  have block : base.blockStep img = .done o := by rw [Thread.blockStep_enter hf, eval]; rfl
  obtain ⟨n,u,bound,path,name,stackEq,transfer⟩ := before_transfer base hf
  have done_ := transfer.trans block
  have found : img.func u.fn = some (ir π) := name ▸ hf
  have last : ¬u.index+1 < ((ir π).counts u.label).length := by
    intro inside
    rw [Thread.step_inside found inside] at done_
    split at done_ <;> contradiction
  rw [Thread.step_last found last] at done_
  have loc (hi : ExpiryLocalImage img) : ExpiryLocal img.code base.cursor.body := hi _ _ 36 _ hf rfl
  let R : VM.CallsSpec := {
    Ctx := InitLibcCall
    pre := fun _ _ _ => True
    post := fun a => a.Returned (InitLibcSyms.of π) tlsPost }
  obtain ⟨I,step,expire,ini⟩ := segment_returned (L := L) (tid := tid) (s := stack) (S := R)
    (c := c) (obs := obs) (acc := acc) (u := u.withStack (u.stack ++ stack)) found last
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by simp only [Thread.withStack_stack,stackEq,base,List.nil_append])
    (Thread.transfer_eq_done done_).2 post returnAtExpiry
  have tail : CallsSegment L tid obs (CallsEnd (K := endpointMap) img S sc stack tid obs acc) 0
      (acc ++ callsObserved obs rs) (u.withStack (u.stack ++ stack)) := by
    refine ⟨I,?_,expire,ini⟩
    intro n a w h
    apply (step n a w h).imp_left
    intro e
    rcases e.returnOrStop with ⟨out,trace,site,ok,hobs⟩ | ⟨_,_,never,_⟩
    · exact CallsEnd.of_returnThread site (toPost out trace ok) hobs
    · exact False.elim never
  change n ≤ 2 at bound
  exact (CallsInvariant.steps (t := base.withStack (base.stack ++ stack)) loc (path.append stack) tail).mono (by omega)

theorem libcReturn {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (c : InitLibcCall)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (sp : v[4].get 64 = c.frame) (rd : Readable m c.rsp 8)
    (word : memLoad m c.rsp 64 = memLoad c.mem c.rsp 64)
    (low : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit)
    {rs : List (KernelState × Decision)} {K} {L : Lifting img K} {tid}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    (finish : ∀ o : Output Value KernelData Reg.count,
      o.store = m → o.values[4] = ⟨64,c.rsp+8⟩ → RegistersPreserved calleeSaved v o.values →
      o.tag = some ⟨64, memLoad c.mem c.rsp 64⟩ → (initLibcSpec img (InitLibcSyms.of π)).post c o rs) :
    CallsSegment L tid obs (CallsEnd img (initLibcSpec img (InitLibcSyms.of π)) c stack tid obs acc)
      2 (acc ++ callsObserved obs rs) (atBlock 36 (b36 π) v m stack) :=
  libcReturnOf hf c v m stack sp rd word low (fun _ _ h => h) finish


private abbrev lateWrites (c : InitLibcCall) (s : InitLibcSyms) := (c.frame-8,8) :: c.secureWrites s

private theorem lateApart {c s cm} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites) (i : Fin 9) (nz : i ≠ 0) :
    ∀ w ∈ lateWrites c s, Apart c.mem (writtenRange c s i).1 (writtenRange c s i).2 w.1 w.2 := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | mem
  · exact rangesApart ok i 0 nz
  · exact (List.pairwise_append.mp ok.writesApart).2.2 _ (List.getElem_mem ..) _ mem

private theorem widenPush {c : InitLibcCall} {s : InitLibcSyms} {a b : KernelData}
    (frame : KeptApart a b [(c.frame-8,8)]) : BytesKeptApart a b (lateWrites c s) :=
  ⟨frame.space,fun p low apart => frame.2 p low (fun _ mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact apart _ (.head _))⟩

private theorem lateWord {c s cm args m store out} {tlsOk tlsWrites}
    (ok : InitLibcOk s cm c tlsOk tlsWrites) (tls : c.AtInitTls s args m)
    (memory : TlsReturnMemory c s cm m store (tlsWrites ⟨args,m,c.phdrs⟩))
    (frame : BytesKeptApart store out (lateWrites c s)) (p : BitVec 64) (mem : p ∈ c.kept s)
    (rd : Readable c.mem p 8) (away : ∀ w ∈ lateWrites c s, Apart c.mem p 8 w.1 w.2) :
    Readable out p 8 ∧ memLoad out p 64 = memLoad m p 64 := by
  have after := memory.read rd
  refine ⟨⟨rd.1,after.2.of_space frame.1⟩,
    (frame.2 p rd.1 fun w hw => memory.apart rd ?_ (away w hw)).trans
      (memory.word rd ((ok.tls _ _ tls).2 p mem))⟩
  apply (ok.written _ ?_).1
  rcases List.mem_cons.mp hw with rfl | other
  · exact List.mem_append_left _ (.head _)
  · exact List.mem_append_right _ other

private theorem comparisonWords {c s cm args m store out} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites)
    (tls : c.AtInitTls s args m)
    (memory : TlsReturnMemory c s cm m store (tlsWrites ⟨args,m,c.phdrs⟩))
    (push : KeptApart store out [(c.frame-8,8)]) :
    ∀ i ∈ ([11,12,13,14,23] : List Nat), Readable out (auxSlot c i) 8 ∧ memLoad out (auxSlot c i) 64 = c.auxWord i := by
  intro i hi
  have inside : i < AUX_CNT := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    change i < 38; omega
  have kept : auxSlot c i ∈ c.kept s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      simp [InitLibcCall.kept,auxSlot,Loader.AT_UID,Loader.AT_EUID,Loader.AT_GID,Loader.AT_EGID,Loader.AT_SECURE]
  obtain ⟨rd,load⟩ := lateWord ok tls memory (widenPush push) _ kept (slotRead ok i inside)
    (fun w h => slotApart (writtenAt ok 1).1.1 inside (lateApart ok 1 (by decide) w h))
  exact ⟨rd,load.trans (by simpa only [auxArray,List.getElem_map,List.getElem_range,InitLibcCall.auxWord] using tls.aux i inside)⟩

private theorem returnWords {c s cm args m store out} {tlsOk tlsWrites} (ok : InitLibcOk s cm c tlsOk tlsWrites)
    (tls : c.AtInitTls s args m)
    (entry : LoadsKept c.mem c.mem m (c.writes s))
    (memory : TlsReturnMemory c s cm m store (tlsWrites ⟨args,m,c.phdrs⟩))
    (frame : BytesKeptApart store out (lateWrites c s)) :
    Readable out c.rsp 8 ∧ memLoad out c.rsp 64 = memLoad c.mem c.rsp 64 ∧
    c.StartGlobals s out := by
  have earlier := entry c.rsp 64 ok.ret.1 (fun w hw => (ok.readsApart w (List.mem_append_left _ hw)).2.2.2)
  have ⟨rd,link⟩ := lateWord ok tls memory frame c.rsp (List.Mem.head _) ok.ret (fun w hw => by
    apply (ok.readsApart w ?_).2.2.2
    rcases List.mem_cons.mp hw with rfl|h
    · exact List.mem_append_left _ (List.Mem.head _)
    exact List.mem_append_right _ h)
  have global (i : Fin 9) (nz : i ≠ 0) (size : (writtenRange c s i).2 = 8)
      (mem : (writtenRange c s i).1 ∈ c.kept s) :=
    (lateWord ok tls memory frame _ mem (size ▸ (writtenAt ok i).1)
      (fun w hw => size ▸ lateApart ok i nz w hw)).2
  have kept (j : Fin 14) := List.getElem_mem (l := c.kept s) (n := j.val) j.isLt
  exact ⟨rd,link.trans earlier,
    (global 2 (by decide) rfl (kept 7)).trans tls.globals.environ,
    (global 3 (by decide) rfl (kept 8)).trans tls.globals.auxv,
    (global 4 (by decide) rfl (kept 9)).trans tls.globals.hwcap,
    (global 5 (by decide) rfl (kept 10)).trans tls.globals.sysinfo,
    (global 6 (by decide) rfl (kept 11)).trans tls.globals.pageSize,
    (global 7 (by decide) rfl (kept 12)).trans tls.globals.prognameFull,
    (global 8 (by decide) rfl (kept 13)).trans tls.globals.progname⟩


private theorem pureAfterSsp {a b : KernelData} {tid : Tid} {task w}
    (found : a.task? tid = some task) (kept : KeptApart a b w) : CallsKeptApart a b tid id w := by
  refine ⟨⟨task,task.phase,a,found,?_,?_⟩,kept.2⟩
  · change TimersExpired (a.setTask tid task) a
    rw [setTask_of_found found]; exact .refl _
  · obtain ⟨_,rfl⟩ := kept.1; rfl

theorem afterTls {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (c : InitLibcCall) {tlsOk tlsWrites} (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites)
    (source : Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint))
    {cap : Nat} (bounded : InitSspBounded img π cap) (stack : List (Frame KernelData)) {K} {L : Lifting img K}
    {tid} (cur : c.mem.current = some tid) {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {mayFault} {S : VM.CallsSpec mayFault} {sc : S.Ctx} {endpointMap : Knows}
    {tlsPost : InitTlsCall → Output Value KernelData Reg.count → List (KernelState × Decision) → Prop}
    (toPost : ∀ o rs, c.Returned (InitLibcSyms.of π) tlsPost o rs → S.post sc o rs)
    {args m o rs} (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    (loads : LoadsKept c.mem c.mem m (c.writes (InitLibcSyms.of π)))
    (post : tlsPost ⟨args,m,c.phdrs⟩ o rs)
    (memory : TlsReturnMemory c (InitLibcSyms.of π) img.code m o.store (tlsWrites ⟨args,m,c.phdrs⟩))
    (rsp : o.values[4] = ⟨64,args[4].get 64 + 8⟩)
    (tlsRegs : RegistersPreserved calleeSavedButFs args o.values)
    (taskAtReturn : ∃ task, o.store.task? tid = some task ∧ task.clearChildTid = (InitTlsSyms.of π).threadListLock)
    (secureTail : LibcSecure c.aux → ∀ v k,
      v[4].get 64 = c.frame → RegistersPreserved calleeSaved o.values v →
      KeptApart o.store k [(c.frame-8,8)] → k.backing.nextPage = o.store.backing.nextPage →
      CallsSegment L tid obs (CallsEnd (K := endpointMap) img S sc stack tid obs acc) 52
        (acc ++ callsObserved obs rs) (atBlock 21 (b21 π) v k stack)) :
    CallsSegment L tid obs (CallsEnd (K := endpointMap) img S sc stack tid obs acc) (2 + (cap + 1 + (9 + 52)))
      (acc ++ callsObserved obs rs) (atBlock 19 (b19 π) o.values o.store stack) := by
  apply throughSspAfterTls hf placed source cap bounded c ok tls o memory rsp tlsRegs stack
  intro v k sp regs push cursor'
  obtain ⟨n,w,bn,walk,kept⟩ := secureBranchAfterTls hf c ok v k stack sp (comparisonWords ok tls memory push)
  have wsp := (congrArg (Value.get 64) (kept.get 4 (by decide) (by decide))).trans sp
  have saved := regs.trans (kept.mono (show calleeSaved ⊆ branchRegs by decide))
  apply (CallsInvariant.steps (t := atBlock 20 (b20 π) v k stack) (b := 52) (fun loc => loc _ _ 20 _ hf rfl)
    walk ?_).mono (by omega)
  by_cases secure : LibcSecure c.aux
  · rw [ite_eq_left secure,ite_eq_left secure]
    exact secureTail secure w k wsp saved push cursor'
  rw [ite_eq_right secure,ite_eq_right secure]
  obtain ⟨rd,link,globals⟩ := returnWords ok tls loads memory (widenPush push)
  apply (libcReturnOf hf c w k stack wsp rd link ok.retLow (rs := rs) toPost ?_).mono (by decide)
  intro out eq rsp final tag
  have comp := saved.trans final
  have original := (tls.saved.mono (show calleeSavedButFs ⊆ calleeSaved by decide)).trans tlsRegs
  obtain ⟨task,found,lock⟩ := taskAtReturn
  have same : k.task? tid = some task := by obtain ⟨_,h⟩ := push.1; rw [h]; exact found
  cases out
  cases eq
  exact ⟨rsp, original.trans (comp.mono (by decide)), tag, globals,
    fun t ht => (Option.some.inj (cur.symm.trans ht)) ▸ ⟨task,same,lock⟩,
    args,m,o,rs,tls,post,comp.get 53 (by decide) (by decide),
    .inl ⟨secure,rfl,tid,pureAfterSsp found push⟩⟩

theorem startupBody {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (env : initLibcEnv.HoldsCalls img π) (c : InitLibcCall) (ok : InitLibcOk (InitLibcSyms.of π) img.code c)
    (source : Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint))
    {cap : Nat} (bounded : InitSspBounded img π cap) (stack : List (Frame KernelData)) {K} {L : Lifting img K}
    {tid} (cur : c.mem.current = some tid) (alone : TaskAlone c.mem tid) {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {limit : Nat} (size : c.ctxSize ≤ limit)
    (secureTail : LibcSecure c.aux → ∀ args m o rs v k,
      c.AtInitTls (InitLibcSyms.of π) args m → (∃ bk, m = {c.mem with backing := bk}) →
      LoadsKept c.mem c.mem m (c.writes (InitLibcSyms.of π)) →
      (initTlsSpec (InitTlsSyms.of π) img.code).post ⟨args,m,c.phdrs⟩ o rs →
      v[4].get 64 = c.frame → RegistersPreserved calleeSaved o.values v →
      KeptApart o.store k [(c.frame-8,8)] → k.backing.nextPage = c.mem.backing.nextPage →
      CallsSegment L tid obs (CallsEnd img (initLibcSpec img (InitLibcSyms.of π)) c stack tid obs acc) 52
        (acc ++ callsObserved obs rs) (atBlock 21 (b21 π) v k stack)) :
    CallsSegment L tid obs (CallsEnd img (initLibcSpec img (InitLibcSyms.of π)) c stack tid obs acc)
      (86 + 9*limit + (1 + callsBudget img "__init_tls" (tlsWithCursor (InitTlsSyms.of π) img.code)
        limit + 1 + (2 + (cap + 1 + (9+52))))) acc (atBlock 0 (b0 π) c.args c.mem stack) := by
  let s := InitLibcSyms.of π
  apply throughInitTls hf placed env c ok stack cur alone size
  intro args m o rs tls back loads post cursor
  have curM : m.current = some tid := by obtain ⟨_,rfl⟩ := back; exact cur
  apply afterTls hf placed c ok source bounded stack cur (fun _ _ h => h) tls loads post
    (builtinReturnMemory tls post) post.2.1 post.2.2.1 ((tlsReturnState post).2 tid curM)
  intro sec w k sp saved push cursor'
  exact secureTail sec args m o rs w k tls back loads post sp saved push (cursor'.trans cursor)

private theorem secureHistory {c : InitLibcCall} {s : InitLibcSyms} {cm args m o rs k tid}
    (back : ∃ bk, m = {c.mem with backing := bk})
    (post : (initTlsSpec s.tls cm).post ⟨args,m,c.phdrs⟩ o rs)
    (push : KeptApart o.store k [(c.frame-8,8)]) (cur : c.mem.current = some tid) :
    ∃ old ph last, c.mem.task? tid = some old ∧
      TimersExpired (c.mem.setTask tid {old with phase := ph, clearChildTid := s.tls.threadListLock}) last ∧
      k = {last with backing := k.backing} := by
  obtain ⟨t,current,⟨⟨old,ph,mid,found,hist,eq⟩,_⟩⟩ := tlsEffects post
  obtain ⟨bk,rfl⟩ := back
  obtain rfl := Option.some.inj (cur.symm.trans current)
  obtain ⟨_,hk⟩ := push.1
  refine ⟨old,ph,{mid with backing := c.mem.backing},found,?_,?_⟩
  · exact hist.mapKernel (fun x => {x with backing := c.mem.backing}) (fun _ => rfl)
      (fun _ _ _ _ tm => ⟨tm,rfl⟩)
  · rw [hk,eq]

theorem secureProcessAfterHistory {base k : KernelData} {s : InitLibcSyms} {tid task proc}
    (cur : base.current = some tid) (alone : StagedKillAlone base tid task proc)
    (group : proc.groupExit = none) (signal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (history : ∃ old ph mid, base.task? tid = some old ∧
      TimersExpired (base.setTask tid {old with phase := ph, clearChildTid := s.tls.threadListLock}) mid ∧
      k = {mid with backing := k.backing}) :
    k.current = some tid ∧ k.currentSpace? = base.currentSpace? ∧
      InitLibcCall.SecureFilesKept base k ∧ ∃ task proc, StagedKillAlone k tid task proc ∧
      task.clearChildTid = s.tls.threadListLock ∧ proc.groupExit = none ∧
      Engine.forcedHandler proc task Signal.SIGSEGV = none := by
  obtain ⟨old,ph,mid,found,hist,eq⟩ := history
  cases Option.some.inj (found.symm.trans alone.found)
  let task' := {task with phase := ph, clearChildTid := s.tls.threadListLock}
  let start := base.setTask tid task'
  have currentStart : start.currentTask? = some task' := by simp [start,KernelData.currentTask?,cur,task?_setTask]
  have currentEntry : base.currentTask? = some task := by simp [KernelData.currentTask?,cur,found]
  have proc₀ : start.currentProcess? = base.currentProcess? := by
    simp only [KernelData.currentProcess?, currentStart, currentEntry, Option.bind_some]; rfl
  have alone' : StagedKillAlone start tid task' proc :=
    ⟨by simp [start,task?_setTask],alone.group,toList_setTask_alone alone.alone,
      alone.robust,alone.outsideInit,alone.children,alone.modeled,alone.external,alone.notifying,alone.zombies.of_processes rfl⟩
  have solo : StagedKillAlone mid tid task' proc := by
    apply ExpiryKeeps.along (P := fun x => StagedKillAlone x tid task' proc) _ hist alone'
    exact fun _ _ _ _ _ _ _ _ _ h => h.expired ..
  have mem := TimersExpired.memory hist
  rw [eq]
  have history := hist.mapKernel (fun x => {x with tasks := base.tasks}) (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm,rfl⟩)
  refine ⟨mem.2.2.1.trans cur,mem.1.trans (currentSpace_setTask _ _ task _ cur found rfl),?_,
    task',proc,⟨solo.found,solo.group,solo.alone,solo.robust,solo.outsideInit,solo.children,
      solo.modeled,solo.external,solo.notifying,solo.zombies.of_processes rfl⟩,rfl,group,signal⟩
  have procKept : ExpiryKeeps (fun x => x.currentProcess? = start.currentProcess? ∧
      x.processes = start.processes ∧ x.fileTables = start.fileTables) :=
    fun _ _ _ _ _ _ _ _ _ h => h
  obtain ⟨hp,hps,ht⟩ := procKept.along hist ⟨rfl,rfl,rfl⟩
  exact ⟨hp.trans proc₀,hps,ht,_,history,rfl⟩

private theorem secureProcess {c s cm args m o rs k tid}
    (ready : SecureStartReady s c) (back : ∃ bk, m = {c.mem with backing := bk})
    (post : (initTlsSpec s.tls cm).post ⟨args,m,c.phdrs⟩ o rs)
    (push : KeptApart o.store k [(c.frame-8,8)]) (cur : c.mem.current = some tid) :
    k.current = some tid ∧ k.currentSpace? = c.mem.currentSpace? ∧
      InitLibcCall.SecureFilesKept c.mem k ∧ ∃ task proc, StagedKillAlone k tid task proc ∧
      task.clearChildTid = s.tls.threadListLock ∧ proc.groupExit = none ∧
      Engine.forcedHandler proc task Signal.SIGSEGV = none := by
  obtain ⟨t,task,proc,ht,alone,group,signal⟩ := ready.alone
  cases Option.some.inj (cur.symm.trans ht)
  exact secureProcessAfterHistory cur alone group signal (secureHistory (s := s) back post push cur)

theorem securePathAfterTls {c s args m store k} {tlsWrites}
    (ready : SecureStartReady s c tlsWrites)
    (tls : c.AtInitTls s args m)
    (loads : LoadsKept c.mem c.mem m (c.writes s))
    (readPath : Readable store s.devNull (devNullPath.length+1))
    {wrote : List Range} (away : ∀ w ∈ wrote, Apart store s.devNull (devNullPath.length+1) w.1 w.2)
    (wordTls : ∀ {a}, Readable c.mem a 8 →
      (∀ w ∈ tlsWrites (⟨args,m,c.phdrs⟩ : InitTlsCall), Apart c.mem a 8 w.1 w.2) →
      memLoad store a 64 = memLoad m a 64)
    (frame : BytesKeptApart store k wrote) : CStringAt k s.devNull devNullPath := by
  have source := ready.devNull
  have low : s.devNull.toNat + 10 ≤ Memory.userLimit := source.1.1
  have word (j : Nat) (hj : j ≤ 2) :
      memLoad k (s.devNull + BitVec.ofNat 64 j) 64 = memLoad c.mem (s.devNull + BitVec.ofNat 64 j) 64 := by
    have bound := toNat_add_ofNat low (i := j) (by omega)
    have separate {w : Range} (away : Apart c.mem s.devNull 10 w.1 w.2) :
        Apart c.mem (s.devNull + BitVec.ofNat 64 j) 8 w.1 w.2 :=
      (away.symm.sub low (by omega) (by omega)).symm
    have hp := frame.2 _ (by omega : (s.devNull+BitVec.ofNat 64 j).toNat + 8 ≤ Memory.userLimit) (fun w hw => by
      exact ((show Apart store s.devNull 10 w.1 w.2 from away w hw).symm.sub low (by omega) (by omega)).symm)
    have rd : Readable c.mem (s.devNull + BitVec.ofNat 64 j) 8 :=
      readableOffset (len := 10) source.1 (by omega)
    exact hp.trans ((wordTls rd fun w hw => separate (ready.pathApartTls args m tls w hw)).trans
      (loads _ 64 (by change _+8 ≤ _; omega) (fun w hw => separate (ready.pathApart w (List.mem_append_left _ hw)))))
  have byte (i : Nat) (hi : i ≤ devNullPath.length) :
      memLoad k (s.devNull+BitVec.ofNat 64 i) 8 = memLoad c.mem (s.devNull+BitVec.ofNat 64 i) 8 := by
    let j := min i 2
    let d := i-j
    have hj : j ≤ 2 := Nat.min_le_right ..
    have delta : j + d = i := by dsimp [d,j]; omega
    have fits : 8*d+8 ≤ 64 := by change i ≤ 9 at hi; dsimp [d,j]; omega
    have off : 8*d/8 = d := by omega
    have addr : s.devNull+BitVec.ofNat 64 j+BitVec.ofNat 64 d = s.devNull+BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add,delta]
    have h := congrArg (fun x : BitVec 64 => x.extractLsb' (8*d) 8) (word j hj)
    simpa only [extractLsb'_memLoad _ _ _ _ (by omega : 8*d%8=0) (by decide : 8%8=0) fits,off,addr] using h
  exact ⟨⟨source.1.1,readPath.2.of_space frame.1⟩,fun i hi => ⟨(source.2.1 i hi).1,
    (byte i (by omega)).trans (source.2.1 i hi).2⟩,(byte _ (Nat.le_refl _)).trans source.2.2⟩

theorem securePath {c s cm args m o rs k} (ready : SecureStartReady s c)
    (tls : c.AtInitTls s args m) (back : ∃ bk, m = {c.mem with backing := bk})
    (loads : LoadsKept c.mem c.mem m (c.writes s))
    (post : (initTlsSpec s.tls cm).post ⟨args,m,c.phdrs⟩ o rs)
    (push : KeptApart o.store k [(c.frame-8,8)]) : CStringAt k s.devNull devNullPath := by
  have memory := builtinReturnMemory tls post
  have base : Memory.space m = Memory.space c.mem := by obtain ⟨_,rfl⟩ := back; rfl
  have view := (tlsReturnState post).1.trans base
  exact securePathAfterTls ready tls loads (memory.read ready.devNull.1)
    (wrote := [(c.frame-8,8)]) (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact (ready.pathApart _ (List.mem_append_left _ (.head _))).of_space view)
    memory.word ⟨push.space,push.2⟩

private theorem crashedAtExpiry {c s rs} :
    ExpiryKeeps (fun k => InitLibcCall.SecureCrashed c s rs (some k)) := by
  rintro k file opened st dl tm hf ht hd ⟨sp,v,kp,opens,eq,poll,input,first,bad⟩
  refine ⟨sp,v,kp,opens,eq,poll,input,first,?_⟩
  rcases bad with ⟨neg,none,files⟩ | ⟨pos,success,last,trace,len,prev,passed,carry,table,calls,⟨w,kf,call,sign,files⟩,modes⟩
  · refine .inl ⟨neg,none,?_⟩
    intro m eq
    cases eq
    exact filesAtExpiry _ _ _ _ _ _ hf ht hd (files k rfl)
  · refine .inr ⟨pos,success,last,trace,len,prev,passed,carry,table,calls,⟨w,kf,call,sign,?_⟩,modes⟩
    intro m eq
    cases eq
    exact filesAtExpiry _ _ _ _ _ _ hf ht hd (files k rfl)

theorem secureStopOf {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    {c : InitLibcCall} (sec : LibcSecure c.aux) {args m o rs}
    (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    {mayFault : Bool} {S : VM.CallsSpec mayFault} {sc : S.Ctx} {endpointMap : Knows}
    {tlsPost : InitTlsCall → Output Value KernelData Reg.count → List (KernelState × Decision) → Prop}
    (post : tlsPost ⟨args,m,c.phdrs⟩ o rs)
    {k : KernelData} {tid task proc} (alone : StagedKillAlone k tid task proc) (group : proc.groupExit = none)
    (signal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (clear : task.clearChildTid = (InitTlsSyms.of π).threadListLock) {calls}
    (toExit : ∀ u rs, c.Crashed img (InitLibcSyms.of π) tlsPost tid u rs → S.exit sc tid u rs)
    (pollFrom : c.SecurePollFrom o.store calls) (crash : c.SecureCrashed (InitLibcSyms.of π) calls (some k))
    (fromOpen : Bool) (v : Values Value Reg.count) (stack : List (Frame KernelData))
    {K} {L : Lifting img K} {α : Type} {obs : KernelState → Decision → List α} {acc : List α} :
    CallsSegment L tid obs (CallsEnd (K := endpointMap) img S sc stack tid obs acc)
      0 ((acc ++ callsObserved obs rs) ++ callsObserved obs calls)
      (atBlock (if fromOpen then 34 else 28) (if fromOpen then b34 π else b28 π) v k stack) := by
  let I := fun (_ : Nat) a u => a = (acc ++ callsObserved obs rs) ++ callsObserved obs calls ∧
    ∃ data, c.SecureCrashed (InitLibcSyms.of π) calls (some data) ∧ StagedKillAlone data tid task proc ∧
      u = atBlock (if fromOpen then 34 else 28) (if fromOpen then b34 π else b28 π) v data stack
  refine ⟨I,?_,?_,rfl,k,crash,alone,rfl⟩
  · rintro _ _ _ ⟨rfl,data,failed,solo,rfl⟩
    have halt := secureHlt entry placed fromOpen v data stack tid task proc solo group signal
      (fun d => ∃ t, d.task? tid = some t ∧ t.clearChildTid = (InitTlsSyms.of π).threadListLock)
      ⟨task,solo.found,clear⟩
    have crashed := toExit _ _ ⟨halt,sec,args,m,o,rs,tls,post,calls,rfl,pollFrom,failed⟩
    have stopped := secureHlt entry placed fromOpen v data stack tid task proc solo group signal (fun _ => True) trivial
    have seen : (acc ++ callsObserved obs rs) ++ callsObserved obs calls = acc ++ callsObserved obs (rs ++ calls) := by
      simp [callsObserved,List.append_assoc]
    left
    cases mayFault
    · exact .inr ⟨.inr stopped,rs ++ calls,crashed,seen⟩
    · exact .inl (.inr ⟨.inr stopped,rs ++ calls,crashed,seen⟩)
  · rintro _ _ _ _ file opened st dl tm ⟨ha,data,failed,solo,rfl⟩ hf ht hd
    exact ⟨ha,_,crashedAtExpiry _ _ _ _ _ _ hf ht hd failed,solo.expired ..,rfl⟩

theorem secureStop {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    {c : InitLibcCall} (sec : LibcSecure c.aux) {args m o rs}
    (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    (post : (initTlsSpec (InitTlsSyms.of π) img.code).post ⟨args,m,c.phdrs⟩ o rs)
    {k : KernelData} {tid task proc} (alone : StagedKillAlone k tid task proc) (group : proc.groupExit = none)
    (signal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (clear : task.clearChildTid = (InitTlsSyms.of π).threadListLock) {calls}
    (pollFrom : c.SecurePollFrom o.store calls) (crash : c.SecureCrashed (InitLibcSyms.of π) calls (some k))
    (fromOpen : Bool) (v : Values Value Reg.count) (stack : List (Frame KernelData))
    {K} {L : Lifting img K} {α : Type} {obs : KernelState → Decision → List α} {acc : List α} :
    CallsSegment L tid obs (CallsEnd img (initLibcSpec img (InitLibcSyms.of π)) c stack tid obs acc)
      0 ((acc ++ callsObserved obs rs) ++ callsObserved obs calls)
      (atBlock (if fromOpen then 34 else 28) (if fromOpen then b34 π else b28 π) v k stack) :=
  secureStopOf entry placed sec tls post alone group signal clear (fun _ _ h => h) pollFrom crash fromOpen v stack

theorem secureReturnOf {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (c : InitLibcCall)
    (low : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit) (sec : LibcSecure c.aux)
    {args m o rs} (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    {mayFault : Bool} {S : VM.CallsSpec mayFault} {sc : S.Ctx} {endpointMap : Knows}
    {tlsPost : InitTlsCall → Output Value KernelData Reg.count → List (KernelState × Decision) → Prop}
    (toPost : ∀ o rs, c.Returned (InitLibcSyms.of π) tlsPost o rs → S.post sc o rs)
    (post : tlsPost ⟨args,m,c.phdrs⟩ o rs)
    (tlsRegs : RegistersPreserved calleeSavedButFs args o.values)
    {k endK v w} (sp : w[4].get 64 = c.frame)
    (saved : RegistersPreserved calleeSaved o.values v) (loop : RegistersPreserved calleeSaved v w)
    (push : KeptApart o.store k [(c.frame-8,8)])
    (writes : BytesKeptApart k endK (c.secureWrites (InitLibcSyms.of π)))
    (words : BytesKeptApart o.store endK ((c.frame-8,8) :: c.secureWrites (InitLibcSyms.of π)) →
      Readable endK c.rsp 8 ∧ memLoad endK c.rsp 64 = memLoad c.mem c.rsp 64 ∧
      c.StartGlobals (InitLibcSyms.of π) endK)
    (flag : memLoad endK ((InitTlsSyms.of π).libc+2) 8 = 1) (fds : StdFdsOpen endK)
    {tid task} (cur : c.mem.current = some tid) (found : endK.task? tid = some task)
    (clear : task.clearChildTid = (InitTlsSyms.of π).threadListLock) {calls}
    (pollFrom : c.SecurePollFrom o.store calls) (done_ : c.SecureDone (InitLibcSyms.of π) calls (some endK))
    (stack : List (Frame KernelData)) {K} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} :
    CallsSegment L tid obs (CallsEnd (K := endpointMap) img S sc stack tid obs acc)
      2 ((acc ++ callsObserved obs rs) ++ callsObserved obs calls) (atBlock 36 (b36 π) w endK stack) := by
  let s := InitLibcSyms.of π
  have frame : BytesKeptApart o.store endK (lateWrites c s) :=
    ⟨writes.1.trans push.space, fun p low away =>
      (writes.2 p low (fun r hr => (away r (List.Mem.tail _ hr)).of_space push.space)).trans
        (push.2 p low (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact away _ (.head _)))⟩
  obtain ⟨rd,link,globals⟩ := words frame
  have regs := saved.trans loop
  have original := (tls.saved.mono (show calleeSavedButFs ⊆ calleeSaved by decide)).trans tlsRegs
  have segment := libcReturnOf (endpointMap := endpointMap) (tid := tid) (L := L) (obs := obs) (acc := acc) hf c w endK stack sp
    rd link low (rs := rs++calls) toPost
  have history : acc ++ callsObserved obs (rs++calls) = ((acc++callsObserved obs rs)++callsObserved obs calls) := by
    simp [callsObserved,List.append_assoc]
  rw [← history]
  apply segment
  intro out eq rsp fin tag
  cases out
  cases eq
  have all := regs.trans fin
  exact ⟨rsp,original.trans (all.mono (by decide)),tag,globals,
    fun t ht => (Option.some.inj (cur.symm.trans ht)) ▸ ⟨task,found,clear⟩,
    args,m,o,rs,tls,post,all.get 53 (by decide) (by decide),
    .inr ⟨sec,flag,frame,fds,calls,rfl,pollFrom,done_⟩⟩

theorem secureReturn {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (c : InitLibcCall)
    (ok : InitLibcOk (InitLibcSyms.of π) img.code c) (sec : LibcSecure c.aux)
    {args m o rs} (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    (back : ∃ bk, m = {c.mem with backing := bk})
    (loads : LoadsKept c.mem c.mem m (c.writes (InitLibcSyms.of π)))
    (post : (initTlsSpec (InitTlsSyms.of π) img.code).post ⟨args,m,c.phdrs⟩ o rs)
    {k endK v w} (sp : w[4].get 64 = c.frame)
    (saved : RegistersPreserved calleeSaved o.values v) (loop : RegistersPreserved calleeSaved v w)
    (push : KeptApart o.store k [(c.frame-8,8)])
    (writes : BytesKeptApart k endK (c.secureWrites (InitLibcSyms.of π)))
    (flag : memLoad endK ((InitTlsSyms.of π).libc+2) 8 = 1) (fds : StdFdsOpen endK)
    {tid task} (cur : c.mem.current = some tid) (found : endK.task? tid = some task)
    (clear : task.clearChildTid = (InitTlsSyms.of π).threadListLock) {calls}
    (pollFrom : c.SecurePollFrom o.store calls) (done_ : c.SecureDone (InitLibcSyms.of π) calls (some endK))
    (stack : List (Frame KernelData)) {K} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} :
    CallsSegment L tid obs (CallsEnd img (initLibcSpec img (InitLibcSyms.of π)) c stack tid obs acc)
      2 ((acc ++ callsObserved obs rs) ++ callsObserved obs calls) (atBlock 36 (b36 π) w endK stack) := by
  obtain ⟨_,rfl⟩ := back
  apply secureReturnOf hf c ok.retLow sec tls (fun _ _ h => h) post post.2.2.1 sp saved loop
    push writes _ flag fds cur found clear pollFrom done_ stack
  intro frame
  exact returnWords ok tls loads (builtinReturnMemory tls post) frame

open LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem secureKernelAfterHistory {c : InitLibcCall} {s : InitLibcSyms} {base k : KernelData} {tid}
    (poll : SecurePollAt c base) (openAt : SecureOpenAt s base)
    (src : CStringAt base s.devNull devNullPath) (callReady : CallsReady base)
    (path : CStringAt k s.devNull devNullPath) (cur : base.current = some tid)
    (cursor : k.backing.nextPage = base.backing.nextPage)
    (history : ∃ old ph mid, base.task? tid = some old ∧
      TimersExpired (base.setTask tid {old with phase := ph, clearChildTid := s.tls.threadListLock}) mid ∧
      k = {mid with backing := k.backing})
    (space : k.currentSpace? = base.currentSpace?) (files : InitLibcCall.SecureFilesKept base k) :
    CallsReady k ∧ SecureOpenAt s k ∧ SecurePollAt c k := by
  obtain ⟨old,ph,mid,found,hist,eq⟩ := history
  let x := {old with phase := ph, clearChildTid := s.tls.threadListLock}
  let start := base.setTask tid x
  have sel : start.currentTask? = some x := by simp [start,KernelData.currentTask?,cur,task?_setTask]
  have sel₀ : base.currentTask? = some old := by simp [KernelData.currentTask?,cur,found]
  have sp : start.currentSpace? = base.currentSpace? := currentSpace_setTask _ _ _ _ cur found rfl
  have proc : start.currentProcess? = base.currentProcess? := by
    simp only [KernelData.currentProcess?,sel,sel₀,Option.bind_some]; rfl
  have tab : start.currentFileTable? = base.currentFileTable? := by
    simp only [KernelData.currentFileTable?,sel,sel₀,Option.bind_some]; rfl
  have fs : start.currentFsContext? = base.currentFsContext? := by
    simp only [KernelData.currentFsContext?,sel,sel₀,Option.bind_some]; rfl
  have access {a addr len} (h : AccessOk base a addr len) : AccessOk start a addr len := by
    intro t ht
    rw [sel] at ht
    cases ht
    exact h old sel₀
  have calls : CallsReady start := by
    have q := callReady.quiet.task cur found
    refine ⟨CurrentQuiet.setTask cur ⟨⟨q.filters, q.signals, q.registration, q.notify⟩, q.noRseq⟩,⟨callReady.kvm.files,callReady.kvm.vms⟩,?_⟩
    intro t p hit
    apply callReady.noHandler t p
    apply (HandlerAt.congr (k := start) (k₀ := base) ?_ rfl).mp hit
    change ((base.setTask tid x).task? t).map Task.process = _
    rw [task?_setTask]
    split
    · rename_i h
      subst t
      rw [found]; rfl
    · rfl
  have opened : SecureOpenAt s start := by
    obtain ⟨⟨t,p,l,space,table,ctx,ft,hp,hl,hs,hf,hfs,lb,gap⟩,pa,_⟩ := openAt
    cases Option.some.inj (sel₀.symm.trans ft)
    refine ⟨⟨x,p,l,space,table,ctx,sel,proc.trans hp,hl,sp.trans hs,tab.trans hf,fs.trans hfs,lb,?_⟩,
      ?_,calls.kvm.allKvmReferenced⟩
    · exact gap_of_openTarget_map gap rfl (fun _ => rfl) (fun z => z.setTask tid x) rfl rfl
    · intro space hs valid modeled
      have h := pa space (sp.symm.trans hs) valid modeled
      dsimp only at h ⊢
      change (match (space.readPrefix base.backing _ _ _).bytes.idxOf? 0 with | none => _ | some _ => _)
      split at h <;> rename_i he <;> rw [he]
      · exact access h
      · exact fun bound => access (h bound)
  obtain ⟨table,rd,ht,tgt,read⟩ := poll.targets
  let totalAt := fun (z : KernelData) => ∀ e ∈ stdPollEntries, ∀ ctx,
    (Poll.readiness z table e).run ctx = .ok (rd e,ctx)
  have pollStable : ExpiryKeeps (fun z => z.currentFileTable? = some table ∧ totalAt z ∧
      PollTargetsOk z table stdPollEntries) :=
    fun _ _ _ _ _ tm hf ht _ ⟨selected,ready',targets⟩ => ⟨selected,pollTable_expiredKernel targets ready' tm hf ht⟩
  obtain ⟨selected,read',targets⟩ := pollStable.along hist
    (show start.currentFileTable? = some table ∧ totalAt start ∧ PollTargetsOk start table stdPollEntries from
     ⟨tab.trans ht,fun e he ctx => (readiness_run_setTask base tid x table e ctx).trans (read e he ctx),tgt⟩)
  have mem := TimersExpired.memory hist
  have srcSpace := mem.1.trans sp
  have midPath : CStringAt mid s.devNull devNullPath := by
    have keep := memLoad_of_memory srcSpace mem.2.1
    refine ⟨⟨src.1.1,src.1.2.of_space (congrArg (fun sp => sp.getD {}) srcSpace)⟩,?_,?_⟩
    · intro i hi
      exact ⟨(src.2.1 i hi).1,(keep _ 8).trans (src.2.1 i hi).2⟩
    · exact (keep _ 8).trans src.2.2
  have next : k.backing.nextPage = mid.backing.nextPage :=
    cursor.trans (congrArg BackingStore.nextPage mem.2.1).symm
  have access' {a addr len} (h : AccessOk base a addr len) : AccessOk k a addr len := by
    have stable : ExpiryKeeps (fun z => AccessOk z a addr len) := fun _ _ _ _ _ _ _ _ _ h => h
    have midAccess := stable.along hist (access h)
    rw [eq]
    exact midAccess.withBacking next
  have r := CallsReady.expiryKeeps.along hist calls
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    exact ⟨r.quiet,⟨r.kvm.files,r.kvm.vms⟩,r.noHandler⟩
  · have opened' := (SecureOpenAt.expiryKeeps s).along hist opened
    rw [eq] at path ⊢
    exact opened'.withBacking next midPath path
  · obtain ⟨sp₀,selSp,absent⟩ := poll.noFile
    obtain ⟨p,l,process,limit⟩ := poll.limit
    refine ⟨poll.readable.of_space space (Nat.le_of_eq cursor.symm),⟨access' poll.access.1,access' poll.access.2⟩,
      ⟨sp₀,space.trans selSp,absent⟩,⟨p,l,files.1.trans process,limit⟩,?_⟩
    rw [eq]
    exact ⟨table,rd,selected,targets,fun e he ctx => (readiness_run_withBacking _ table e ctx).trans (read' e he ctx)⟩

theorem secureKernel_of_history {c : InitLibcCall} {s : InitLibcSyms} {k : KernelData} {tid}
    (ready : SecureStartReady s c) (callReady : CallsReady c.mem)
    (path : CStringAt k s.devNull devNullPath) (cur : c.mem.current = some tid)
    (cursor : k.backing.nextPage = c.mem.backing.nextPage)
    (history : ∃ old ph mid, c.mem.task? tid = some old ∧
      TimersExpired (c.mem.setTask tid {old with phase := ph, clearChildTid := s.tls.threadListLock}) mid ∧
      k = {mid with backing := k.backing})
    (space : k.currentSpace? = c.mem.currentSpace?) (files : InitLibcCall.SecureFilesKept c.mem k) :
    CallsReady k ∧ SecureOpenAt s k ∧ SecurePollAt c k := by
  obtain ⟨table,ht,targets,total⟩ := ready.targets
  obtain ⟨rd,read⟩ := securePoll_readiness total
  exact secureKernelAfterHistory
    ⟨ready.pollReadable,ready.access,ready.noFile,ready.limit,table,rd,ht,targets,read⟩
    ready.openAt ready.devNull callReady path cur cursor history space files

private theorem secureKernel {c s cm args m o rs k tid}
    (ok : InitLibcOk s cm c) (ready : SecureStartReady s c)
    (tls : c.AtInitTls s args m) (back : ∃ bk, m = {c.mem with backing := bk})
    (loads : LoadsKept c.mem c.mem m (c.writes s))
    (post : (initTlsSpec s.tls cm).post ⟨args,m,c.phdrs⟩ o rs)
    (push : KeptApart o.store k [(c.frame-8,8)]) (cur : c.mem.current = some tid)
    (cursor : k.backing.nextPage = c.mem.backing.nextPage) :
    CallsReady k ∧ SecureOpenAt s k ∧ SecurePollAt c k := by
  have path := securePath ready tls back loads post push
  have callReady : CallsReady c.mem := by
    have h := (ok.tls args m tls).1.ready
    obtain ⟨_,rfl⟩ := back
    exact ⟨h.quiet,⟨h.kvm.files,h.kvm.vms⟩,h.noHandler⟩
  obtain ⟨_,space,files,_⟩ := secureProcess ready back post push cur
  exact secureKernel_of_history ready callReady path cur cursor (secureHistory back post push cur) space files

theorem TlsReturnMemory.securePathWords {c s cm args m store k} {tlsOk tlsWrites}
    (memory : TlsReturnMemory c s cm m store (tlsWrites ⟨args,m,c.phdrs⟩))
    (ok : InitLibcOk s cm c tlsOk tlsWrites) (ready : SecureStartReady s c tlsWrites)
    (tls : c.AtInitTls s args m) (loads : LoadsKept c.mem c.mem m (c.writes s))
    {wrote : List Range} (subset : wrote ⊆ c.writes s ++ c.secureWrites s)
    (frame : BytesKeptApart store k wrote) : CStringAt k s.devNull devNullPath :=
  securePathAfterTls ready tls loads (memory.read ready.devNull.1)
    (fun w hw => memory.apart ready.devNull.1 (ok.written w (subset hw)).1 (ready.pathApart w (subset hw)))
    memory.word frame

theorem TlsReturnMemory.securePath {c s cm args m store k} {tlsOk tlsWrites}
    (memory : TlsReturnMemory c s cm m store (tlsWrites ⟨args,m,c.phdrs⟩))
    (ok : InitLibcOk s cm c tlsOk tlsWrites) (ready : SecureStartReady s c tlsWrites)
    (tls : c.AtInitTls s args m) (loads : LoadsKept c.mem c.mem m (c.writes s))
    (push : KeptApart store k [(c.frame-8,8)]) : CStringAt k s.devNull devNullPath :=
  memory.securePathWords ok ready tls loads (wrote := [(c.frame-8,8)])
    (fun _ hw => by obtain rfl := List.mem_singleton.mp hw; exact List.mem_append_left _ (.head _))
    ⟨push.space,push.2⟩

theorem secureAfterTls {img : Image KernelData} {π : Placement} (runSecure : SecureSegment)
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    {c : InitLibcCall} {tlsOk tlsWrites} (ok : InitLibcOk (InitLibcSyms.of π) img.code c tlsOk tlsWrites)
    {args m o rs} (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    (loads : LoadsKept c.mem c.mem m (c.writes (InitLibcSyms.of π)))
    {mayFault} {S : VM.CallsSpec mayFault} {sc : S.Ctx} {endpointMap : Knows}
    {tlsPost : InitTlsCall → Output Value KernelData Reg.count → List (KernelState × Decision) → Prop}
    (toPost : ∀ o rs, c.Returned (InitLibcSyms.of π) tlsPost o rs → S.post sc o rs)
    (toExit : ∀ tid u rs, c.Crashed img (InitLibcSyms.of π) tlsPost tid u rs → S.exit sc tid u rs)
    (post : tlsPost ⟨args,m,c.phdrs⟩ o rs) (tlsRegs : RegistersPreserved calleeSavedButFs args o.values)
    (memory : TlsReturnMemory c (InitLibcSyms.of π) img.code m o.store (tlsWrites ⟨args,m,c.phdrs⟩))
    {v k tid} (sec : LibcSecure c.aux) (sp : v[4].get 64 = c.frame)
    (saved : RegistersPreserved calleeSaved o.values v) (push : KeptApart o.store k [(c.frame-8,8)])
    (cur : c.mem.current = some tid) (curK : k.current = some tid)
    (calls : CallsReady k) (opened : SecureOpenAt (InitLibcSyms.of π) k) (poll : SecurePollAt c k)
    (files : InitLibcCall.SecureFilesKept c.mem k)
    (alone : ∃ task proc, StagedKillAlone k tid task proc ∧ task.clearChildTid = (InitTlsSyms.of π).threadListLock ∧
      proc.groupExit = none ∧ Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (stack : List (Frame KernelData)) {K} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} :
    CallsSegment L tid obs (CallsEnd (K := endpointMap) img S sc stack tid obs acc) 52
      (acc ++ callsObserved obs rs) (atBlock 21 (b21 π) v k stack) := by
  let s := InitLibcSyms.of π
  have ready := ok.secure sec
  have pfd : (c.frame,24) ∈ c.writes s ++ c.secureWrites s := List.mem_append_right _ (.head _)
  have flag : (s.tls.libc+2,1) ∈ c.writes s ++ c.secureWrites s := List.mem_append_right _ (.tail _ (.head _))
  have wr {p n} (r : Readable c.mem p n) (w : Writable img.code c.mem p n) : Writable img.code k p n :=
    let h := memory.write r w
    ⟨h.1,h.2.1.of_space push.space,fun x hx => (h.2.2 x hx).of_space push.space⟩
  obtain ⟨rd,w⟩ := ok.written _ pfd
  have read := memory.read rd
  apply runSecure (π := π) (acc ++ callsObserved obs rs) 2 c v k stack entry placed sp
    (frameAligned ok) ⟨read.1,read.2.of_space push.space⟩ (wr rd w)
    (wr (ok.written _ flag).1 (ok.written _ flag).2) poll opened calls curK
    (memory.securePath ok ready tls loads push) ((memory.apart ready.devNull.1 rd (ready.pathApart _ pfd)).of_space push.space)
    files alone
  · intro w out suffix task rsp regs writes flag fds found lock done_ ⟨sp,rest,eq,poll⟩
    exact secureReturnOf (Image.func_of_entry entry) c ok.retLow sec tls toPost post tlsRegs rsp saved regs push
      writes (returnWords ok tls loads memory) flag fds cur found lock
      ⟨sp,rest,tid,eq,CallsKeptApart.after_kept push poll⟩ done_ stack
  · intro fromOpen w out suffix task proc solo group signal lock crash ⟨sp,rest,eq,poll⟩
    exact (secureStopOf entry placed sec tls post solo group signal lock (toExit tid)
      ⟨sp,rest,tid,eq,CallsKeptApart.after_kept push poll⟩ crash fromOpen w stack).mono (by decide)

theorem contract_of_secureSegment (runSecure : SecureSegment) : InitLibcContract := by
  intro img π entry placed _ env limit
  have hf := Image.func_of_entry entry
  have ⟨⟨_,source,_⟩,cap,bounded⟩ := env
  let s := InitLibcSyms.of π
  refine ⟨86 + 9*limit + (1 + callsBudget img "__init_tls" (tlsWithCursor s.tls img.code) limit +
    1 + (2 + (cap + 1 + (9 + 52)))),?_⟩
  rintro c v m size ⟨rfl,rfl,ok⟩ stack
  refine ⟨atBlock 0 (b0 π) c.args c.mem stack,(Thread.enterFn_of_func hf ..).trans (Thread.enter_of_blocks hf rfl ..),?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  apply startupBody hf placed env c ok source bounded stack taskEntry.current taskEntry.alone size
  intro sec args m o rs v k tls back loads post sp saved push cursor
  have ready := ok.secure sec
  obtain ⟨curK,space,files,alone⟩ := secureProcess ready back post push taskEntry.current
  obtain ⟨calls,opened,poll⟩ := secureKernel ok ready tls back loads post push taskEntry.current cursor
  exact secureAfterTls runSecure entry placed ok tls loads (fun _ _ h => h) (fun _ _ _ h => h)
    post post.2.2.1 (builtinReturnMemory tls post) sec sp saved push taskEntry.current curK calls opened poll
    files alone stack

end LinuxUserProofs.Musl.InitLibc
