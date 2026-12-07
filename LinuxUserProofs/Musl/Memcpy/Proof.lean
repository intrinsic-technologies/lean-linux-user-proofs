import LinuxUserProofs.Musl.Memory
import LinuxUserProofs.Musl.Memcpy.Generated
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.VM.PureCallBound
import X86Proofs.VM.Registry

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser

def memcpySpec (code : CodeMap) : FnSpec KernelData where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ args[22].get 1 = 0 ∧
    Readable m (args[6].get 64) (args[2].get 64).toNat ∧
    Writable code m (args[7].get 64) (args[2].get 64).toNat ∧
    Apart m (args[6].get 64) (args[2].get 64).toNat (args[7].get 64) (args[2].get 64).toNat ∧
    Readable m (args[4].get 64) 8 ∧
    Apart m (args[4].get 64) 8 (args[7].get 64) (args[2].get 64).toNat ∧
    (memLoad m (args[4].get 64) 64).toNat < Memory.userLimit
  post c o := o.values[0] = ⟨64, c.1[7].get 64⟩ ∧ o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    VM.RegistersPreserved calleeSaved c.1 o.values ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    KeptApart c.2 o.store [(c.1[7].get 64, (c.1[2].get 64).toNat)] ∧
    (DestinationInjective c.2 (c.1[7].get 64) (c.1[2].get 64).toNat →
      memLoad o.store (c.1[7].get 64) (8 * (c.1[2].get 64).toNat) =
        memLoad c.2 (c.1[6].get 64) (8 * (c.1[2].get 64).toNat)) ∧
    LoadsKept c.2 c.2 o.store [(c.1[7].get 64, (c.1[2].get 64).toNat)]

namespace Memcpy

open LinuxUserProofs.VM

private structure CopiedPrefix (start m : KernelData) (dst src : BitVec 64) (len copied : Nat) : Prop where
  backing : ∃ b, m = {start with backing := b}
  frame : LoadsKept start start m [(dst, len)]
  bytes : DestinationInjective start dst len → ∀ i < copied,
    memByte m (dst + BitVec.ofNat 64 i) = memByte start (src + BitVec.ofNat 64 i)

private theorem CopiedPrefix.zero (start : KernelData) (dst src : BitVec 64) (len : Nat) :
    CopiedPrefix start start dst src len 0 :=
  ⟨⟨_, rfl⟩, fun _ _ _ _ => rfl, fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

private theorem CopiedPrefix.store {start m : KernelData} {dst src : BitVec 64} {len copied n : Nat}
    {code : CodeMap} (h : CopiedPrefix start m dst src len copied) (read : Readable start src len)
    (write : Writable code start dst len) (apart : Apart start src len dst len)
    (positive : 0 < n) (small : n ≤ 16) (fits : copied + n ≤ len) :
    CopiedPrefix start (memStore m (dst + BitVec.ofNat 64 copied)
      (memLoad m (src + BitVec.ofNat 64 copied) (8 * n))) dst src len (copied + n) := by
  let D := dst + BitVec.ofNat 64 copied
  let S := src + BitVec.ofNat 64 copied
  have d : D.toNat = dst.toNat + copied := toNat_add_ofNat write.1 (by omega)
  have s : S.toNat = src.toNat + copied := toNat_add_ofNat read.1 (by omega)
  have w := write.sub (b := D) (k := n) (by omega) (by omega)
  have addrSpace : Memory.space m = Memory.space start := by
    obtain ⟨backing, rfl⟩ := h.backing
    rfl
  have wm : Writable code m D n :=
    ⟨w.1, Accessible.of_space addrSpace w.2.1, fun x hx => Apart.of_space addrSpace (w.2.2 x hx)⟩
  have width : 8 * n / 8 = n := by omega
  have same : memLoad m S (8 * n) = memLoad start S (8 * n) := by
    apply h.frame
    · have bound := read.1
      rw [width, s]
      omega
    · intro w hw
      obtain rfl := List.mem_singleton.mp hw
      change Apart start S (8 * n / 8) dst len
      rw [width]
      exact (apart.symm.sub read.1 (by omega) (by omega)).symm
  let val := memLoad m S (8 * n)
  have stepFrame := LoadsKept.store addrSpace D val
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h.backing
    obtain ⟨b, hb⟩ := memStore_kernel_eq m D val
    exact ⟨b, hb.trans (by rw [ha])⟩
  · intro a bits low outside
    have separated : Apart start a (bits / 8) dst len := outside (dst, len) (List.mem_singleton_self _)
    exact (stepFrame a bits low (by
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      change Apart start a (bits / 8) D (8 * n / 8)
      rw [width]
      exact separated.sub write.1 (by omega) (by omega))).trans (h.frame a bits low outside)
  · intro inj i hi
    by_cases earlier : i < copied
    · have off := toNat_add_ofNat (a := dst) (i := i) write.1 (by omega)
      have dl := write.1
      have disjoint : Apart start (dst + BitVec.ofNat 64 i) 1 D n :=
        inj.apart (by omega) (by omega) (by intro j hj; rw [off]; constructor <;> omega)
          (by intro j hj; rw [d]; constructor <;> omega) (Or.inl (by omega))
      exact (memByte_memStore_apart_kernel m val (by omega)
        (Apart.of_space addrSpace (width.symm ▸ disjoint))).trans (h.bytes inj i earlier)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt earlier)
      have jlt : j < 8 * n / 8 := by omega
      have atByte := memByte_memStore_kernel code m D val (by omega) (width.symm ▸ wm) j jlt
      have fromSource : storedByte val j = memByte start (S + BitVec.ofNat 64 j) := by
        rw [show val = memLoad start S (8 * n) from same, storedByte_memLoad _ _ _ jlt]
      simpa only [val, D, S, BitVec.ofNat_add, BitVec.add_assoc] using atByte.trans fromSource

private theorem CopiedPrefix.complete {start m : KernelData} {dst src : BitVec 64} {len : Nat}
    (h : CopiedPrefix start m dst src len len) (inj : DestinationInjective start dst len) :
    memLoad m dst (8 * len) = memLoad start src (8 * len) :=
  memLoad_congr fun i hi => h.bytes inj i (by omega)


open Generated.Fn.memcpy in
private theorem CopiedPrefix.returned {img : Image KernelData} {π : Placement}
    (hf : img.func "memcpy" = some (ir π))
    {args w : CFG.Values Value Reg.count} {m₀ m : KernelData}
    (copy : CopiedPrefix m₀ m (args[7].get 64) (args[6].get 64) (args[2].get 64).toNat
      (args[2].get 64).toNat)
    (slot : Readable m₀ (args[4].get 64) 8)
    (sep : Apart m₀ (args[4].get 64) 8 (args[7].get 64) (args[2].get 64).toNat)
    (low : (memLoad m₀ (args[4].get 64) 64).toNat < Memory.userLimit)
    (sp : w[4].get 64 = args[4].get 64) (res : w[0] = ⟨64, args[7].get 64⟩)
    (saved : RegistersPreserved calleeSaved args w) :
    ∃ o, (Thread.mk "memcpy" 7 0 ⟨w,b7 π,m⟩ []).blockStep img = .done o ∧
      (memcpySpec img.code).post (args,m₀) o := by
  have kept : KeptApart m₀ m [(args[7].get 64, (args[2].get 64).toNat)] :=
    ⟨copy.backing, fun a bound disjoint => copy.frame a 64 bound disjoint⟩
  have addr := kept.load slot (fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact sep)
  refine ⟨?o, ?step, ?post⟩
  case step =>
    rw [Thread.blockStep_enter hf, b7_eval]
    simp only [sp, kept.readable slot, addr, low, and_self, ↓reduceIte, Thread.transfer_returned,
      Thread.ret_nil]
    rfl
  case post =>
    refine ⟨res, rfl, saved.trans ?_, rfl, kept, copy.complete, copy.frame⟩
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


open Generated.Fn.memcpy
private abbrev atBlock (n : Nat) (body : Body KernelData) (v : CFG.Values Value Reg.count)
    (m : KernelData) : Thread KernelData := ⟨"memcpy", n, 0, ⟨v,body,m⟩, []⟩

private theorem startBlock {img : Image KernelData} {π : Placement} (hf : img.func "memcpy" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) :
    ∃ w, (atBlock 0 (b0 π) v m).blockStep img =
      .next (if (v[2].get 64).toNat < 8 then atBlock 3 (b3 π) w m else atBlock 1 (b1 π) w m) ∧
      w[0] = ⟨64,v[7].get 64⟩ ∧ VM.RegistersKeptBut [0,16] v w := by
  have cf : (cmpSpec (v[2].get 64) 8).CF = decide ((v[2].get 64).toNat < 8) := rfl
  refine ⟨?w, ?step, ?rax, ?kept⟩
  case step =>
    rw [Thread.blockStep_enter hf, b0_eval]
    simp only [show ((cmpSpec (v[2].get 64) 8).CF = true) = ((v[2].get 64).toNat < 8) by simp only [cf, decide_eq_true_eq]]
    by_cases small : (v[2].get 64).toNat < 8 <;>
      simp only [small, ↓reduceIte,
        Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
        Option.map_some, Thread.Outcome.ofOption_some] <;> rfl
  case rax => rfl
  case kept => program_kept_but

private theorem wordCount {img : Image KernelData} {π : Placement} (hf : img.func "memcpy" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) :
    ∃ w, (atBlock 3 (b3 π) v m).blockStep img = .next (atBlock 4 (b4 π) w m) ∧
      (w[1].get 64).toNat = (v[2].get 64).toNat / 8 ∧ VM.RegistersKeptBut [1] v w := by
  refine ⟨?w, ?step, ?count, ?kept⟩
  case step =>
    rw [Thread.blockStep_enter hf, b3_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
      Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case count =>
    change ((v[2].get 64) >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  case kept => program_kept_but

private theorem tailCount (v : BitVec 64) :
    (v.setWidth 32 &&& 7).toNat = v.toNat % 8 := by
  rw [BitVec.toNat_and]
  change (v.setWidth 32).toNat &&& (2^3 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_setWidth]
  omega

private theorem tailBlock {img : Image KernelData} {π : Placement} (hf : img.func "memcpy" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) :
    ∃ w, (atBlock 5 (b5 π) v m).blockStep img =
      .next (if (v[2].get 64).toNat % 8 = 0 then atBlock 7 (b7 π) w m else atBlock 6 (b6 π) w m) ∧
      (w[2].get 64).toNat = (v[2].get 64).toNat % 8 ∧ VM.RegistersKeptBut [2,19] v w := by
  refine ⟨?w, ?step, ?count, ?kept⟩
  case step =>
    rw [Thread.blockStep_enter hf, b5_eval]
    let x := v[2].get 64
    have z : ((andFlags (x.setWidth 32 &&& 7)).ZF.getD false = true) = (x.toNat % 8 = 0) := by
      change ((x.setWidth 32 &&& 7 == 0) = true) = _
      rw [beq_iff_eq, ← tailCount x]
      exact propext ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    dsimp only [x] at z
    simp only [z]
    by_cases done_ : (v[2].get 64).toNat % 8 = 0 <;>
      simp only [done_, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func hf, ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some] <;> rfl
  case count =>
    change (((v[2].get 64).setWidth 32 &&& 7).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, tailCount]
    omega
  case kept => program_kept_but
private theorem alignBlock {img : Image KernelData} {π : Placement} (hf : img.func "memcpy" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) :
    ∃ w, (atBlock 1 (b1 π) v m).blockStep img =
      .next (if (v[7].get 64).toNat % 8 = 0 then atBlock 3 (b3 π) w m else atBlock 2 (b2 π) w m) ∧
      VM.RegistersKeptBut [19] v w := by
  refine ⟨?w, ?step, ?kept⟩
  case step =>
    rw [Thread.blockStep_enter hf, b1_eval]
    let x := v[7].get 64
    have z : ((testFlags (x.setWidth 32 &&& 7)).ZF.getD false = true) = (x.toNat % 8 = 0) := by
      change ((x.setWidth 32 &&& 7 == 0) = true) = _
      rw [beq_iff_eq, ← tailCount x]
      exact propext ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    dsimp only [x] at z
    simp only [z]
    by_cases done_ : (v[7].get 64).toNat % 8 = 0 <;>
      simp only [done_, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func hf, ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some] <;> rfl
  case kept => program_kept_but
private theorem wordBlockZero {img : Image KernelData} {π : Placement} (hf : img.func "memcpy" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) (hzero : v[1].get 64 = 0) :
    ∃ w, (atBlock 4 (b4 π) v m).blockStep img = .next (atBlock 5 (b5 π) w m) ∧
      w[6].get 64 = v[6].get 64 ∧ w[7].get 64 = v[7].get 64 ∧
      VM.RegistersKeptBut [1,6,7] v w := by
  refine ⟨?w, ?step, ?src, ?dst, ?kept⟩
  case step =>
    rw [Thread.blockStep_enter hf, b4_eval]
    simp only [hzero, true_or, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
      Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
      Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case src => rfl
  case dst => rfl
  case kept => program_kept_but

private theorem wordBlock {img : Image KernelData} {π : Placement} (hf : img.func "memcpy" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) (nonzero : v[1].get 64 ≠ 0)
    (df : v[22].get 1 = 0) (read : Readable m (v[6].get 64) 8)
    (write : Writable img.code m (v[7].get 64) 8) :
    let next := memStore m (v[7].get 64) (memLoad m (v[6].get 64) 64)
    ∃ w, (atBlock 4 (b4 π) v m).blockStep img =
        .next (if v[1].get 64 - 1 ≠ 0 then atBlock 4 (b4 π) w next else atBlock 5 (b5 π) w next) ∧
      w[1].get 64 = v[1].get 64 - 1 ∧ w[6].get 64 = v[6].get 64 + 8 ∧
      w[7].get 64 = v[7].get 64 + 8 ∧ VM.RegistersKeptBut [1,6,7] v w := by
  dsimp only
  refine ⟨?w, ?step, ?cnt, ?src, ?dst, ?kept⟩
  case step =>
    rw [Thread.blockStep_enter hf, b4_eval]
    simp only [nonzero, df, read, write, and_self, or_true, ↓reduceIte, bne_iff_ne]
    by_cases more : v[1].get 64 - 1 ≠ 0
    · rw [ite_eq_left more, ite_eq_left more]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
        Option.map_some, Thread.Outcome.ofOption_some] <;> rfl
    · rw [ite_eq_right more, ite_eq_right more]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
        Option.map_some, Thread.Outcome.ofOption_some] <;> rfl
  case cnt => rfl
  case src => rfl
  case dst => rfl
  case kept => program_kept_but
private theorem alignByte {img : Image KernelData} {π : Placement} (hf : img.func "memcpy" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData)
    (df : v[22].get 1 = 0) (read : Readable m (v[6].get 64) 1)
    (write : Writable img.code m (v[7].get 64) 1) :
    let next := memStore m (v[7].get 64) (memLoad m (v[6].get 64) 8)
    ∃ w, (atBlock 2 (b2 π) v m).blockStep img =
        .next (if (v[7].get 64 + 1).toNat % 8 ≠ 0 then atBlock 2 (b2 π) w next else atBlock 3 (b3 π) w next) ∧
      w[2].get 64 = v[2].get 64 - 1 ∧ w[6].get 64 = v[6].get 64 + 1 ∧
      w[7].get 64 = v[7].get 64 + 1 ∧ VM.RegistersKeptBut [2,6,7,19] v w := by
  dsimp only
  refine ⟨?w, ?step, ?cnt, ?src, ?dst, ?kept⟩
  case step =>
    rw [Thread.blockStep_enter hf, b2_eval]
    simp only [df, read, write, and_self, ↓reduceIte]
    let x := v[7].get 64 + 1
    have z : ((!(testFlags (x.setWidth 32 &&& 7)).ZF.getD false) = true) = (x.toNat % 8 ≠ 0) := by
      change ((!(x.setWidth 32 &&& 7 == 0)) = true) = _
      rw [Bool.not_eq_true', beq_eq_false_iff_ne, ← tailCount x]
      exact propext (not_congr ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩)
    dsimp only [x] at z
    simp only [z]
    by_cases more : (v[7].get 64 + 1).toNat % 8 ≠ 0
    · rw [ite_eq_left more, ite_eq_left more]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
        Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    · rw [ite_eq_right more, ite_eq_right more]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
        Option.map_some, Thread.Outcome.ofOption_some]
  case cnt => rfl
  case src => rfl
  case dst => rfl
  case kept => program_kept_but

private theorem tailByte {img : Image KernelData} {π : Placement} (hf : img.func "memcpy" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData)
    (df : v[22].get 1 = 0) (read : Readable m (v[6].get 64) 1)
    (write : Writable img.code m (v[7].get 64) 1) :
    let next := memStore m (v[7].get 64) (memLoad m (v[6].get 64) 8)
    ∃ w, (atBlock 6 (b6 π) v m).blockStep img =
        .next (if ((v[2].get 64).setWidth 32 - 1) ≠ 0 then atBlock 6 (b6 π) w next else atBlock 7 (b7 π) w next) ∧
      w[2].get 64 = ((v[2].get 64).setWidth 32 - 1).setWidth 64 ∧ w[6].get 64 = v[6].get 64 + 1 ∧
      w[7].get 64 = v[7].get 64 + 1 ∧ VM.RegistersKeptBut [2,6,7,19] v w := by
  dsimp only
  refine ⟨?w, ?step, ?cnt, ?src, ?dst, ?kept⟩
  case step =>
    rw [Thread.blockStep_enter hf, b6_eval]
    simp only [df, read, write, and_self, ↓reduceIte]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    by_cases more : ((v[2].get 64).setWidth 32 - 1) ≠ 0
    · rw [ite_eq_left more, ite_eq_left more]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
        Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    · rw [ite_eq_right more, ite_eq_right more]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func hf, ir, Table.reduceGet?,
        Option.map_some, Thread.Outcome.ofOption_some]
  case cnt => rfl
  case src => rfl
  case dst => rfl
  case kept => program_kept_but
private abbrev Regs := CFG.Values Value Reg.count

private structure CopyAt (a : Regs) (m₀ : KernelData) (i : Nat) (v : Regs) (m : KernelData) : Prop where
  src : v[6].get 64 = a[6].get 64 + BitVec.ofNat 64 i
  dst : v[7].get 64 = a[7].get 64 + BitVec.ofNat 64 i
  result : v[0] = ⟨64, a[7].get 64⟩
  sp : v[4].get 64 = a[4].get 64
  saved : RegistersPreserved calleeSaved a v
  copied : CopiedPrefix m₀ m (a[7].get 64) (a[6].get 64) (a[2].get 64).toNat i

private abbrev Allowed (img : Image KernelData) (a : Regs) (m₀ : KernelData) :=
  (memcpySpec img.code).pre (a,m₀) a m₀

private theorem CopyAt.guards {img : Image KernelData} {a v : Regs} {m₀ m : KernelData} {i n : Nat}
    (pre : Allowed img a m₀) (h : CopyAt a m₀ i v m)
    (pos : 0 < n) (fits : i + n ≤ (a[2].get 64).toNat) :
    v[22].get 1 = 0 ∧ Readable m (v[6].get 64) n ∧ Writable img.code m (v[7].get 64) n := by
  obtain ⟨_, _, dir, rd, wr, _⟩ := pre
  have frame : KeptApart m₀ m [(a[7].get 64, (a[2].get 64).toNat)] :=
    ⟨h.copied.backing, fun x low apart => h.copied.frame x 64 low apart⟩
  rw [h.src, h.dst, h.saved.get 22 (by decide) (by decide)]
  have hs := toNat_add_ofNat rd.1 (show i < _ by omega)
  have hd := toNat_add_ofNat wr.1 (show i < _ by omega)
  exact ⟨dir, frame.readable (rd.sub (by omega) (by omega)), frame.writable (wr.sub (by omega) (by omega))⟩

private theorem CopyAt.advance {img : Image KernelData} {a v w : Regs} {m₀ m : KernelData} {i n : Nat}
    (pre : Allowed img a m₀) (h : CopyAt a m₀ i v m)
    (pos : 0 < n) (small : n ≤ 16) (fits : i + n ≤ (a[2].get 64).toNat)
    (src : w[6].get 64 = v[6].get 64 + BitVec.ofNat 64 n)
    (dst : w[7].get 64 = v[7].get 64 + BitVec.ofNat 64 n)
    (keep : RegistersPreserved (0 :: 4 :: calleeSaved) v w) :
    CopyAt a m₀ (i+n) w (memStore m (v[7].get 64) (memLoad m (v[6].get 64) (8*n))) := by
  obtain ⟨_, _, _, rd, wr, sep, _⟩ := pre
  refine ⟨?_, ?_, (keep.get 0 (by decide) (by decide)).trans h.result, ?_,
    h.saved.trans (keep.mono (by intro r hr; simp [hr])), ?_⟩
  · rw [src, h.src, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [dst, h.dst, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [keep.get 4 (by decide) (by decide), h.sp]
  · rw [h.src, h.dst]
    exact h.copied.store rd wr sep pos small fits

private theorem CopyAt.same {a v w : Regs} {m₀ m : KernelData} {i : Nat}
    (h : CopyAt a m₀ i v m) (keep : RegistersPreserved (6 :: 7 :: 0 :: 4 :: calleeSaved) v w) :
    CopyAt a m₀ i w m := by
  refine ⟨?_, ?_, ?_, ?_, h.saved.trans (keep.mono (by intro r hr; simp [hr])), h.copied⟩
  · rw [keep.get 6 (by decide) (by decide), h.src]
  · rw [keep.get 7 (by decide) (by decide), h.dst]
  · rw [keep.get 0 (by decide) (by decide), h.result]
  · rw [keep.get 4 (by decide) (by decide), h.sp]

private abbrev Finishes (img : Image KernelData) (a : Regs) (m₀ : KernelData) (t : Thread KernelData)
    (budget : Nat) :=
  (∃ o, Thread.Exec img t o ∧ (memcpySpec img.code).post (a,m₀) o) ∧ PrefixBound img t budget

private theorem finishes_next {img : Image KernelData} {a : Regs} {m₀ : KernelData} {t u : Thread KernelData}
    {π : Placement} {budget tailCost : Nat} (hf : img.func t.fn = some (ir π))
    (step : t.blockStep img = .next u) (tail : Finishes img a m₀ u tailCost)
    (short : max 1 (((ir π).counts t.label).length - t.index) ≤ 4 := by exact of_decide_eq_true rfl)
    (room : 4 + tailCost ≤ budget := by omega) : Finishes img a m₀ t budget := by
  obtain ⟨⟨o, exec, post⟩, bound⟩ := tail
  refine ⟨⟨o, .next step exec, post⟩, ?_⟩
  have ht := prefixBound_of_block hf (b := tailCost) fun v hv => by
    cases Thread.Outcome.next.inj (hv.symm.trans step)
    exact bound
  exact fun n v h => Nat.le_trans (ht n v h) (by omega)

section Loops
variable {img : Image KernelData} {π : Placement} {a : Regs} {m₀ : KernelData}
variable (hf : img.func "memcpy" = some (ir π)) (pre : Allowed img a m₀)
include hf pre

private theorem finishReturn {v : Regs} {m : KernelData}
    (h : CopyAt a m₀ (a[2].get 64).toNat v m) : Finishes img a m₀ (atBlock 7 (b7 π) v m) 4 := by
  obtain ⟨_, _, _, _, _, _, slot, sep, low⟩ := pre
  obtain ⟨o, step, post⟩ := h.copied.returned hf slot sep low h.sp h.result h.saved
  refine ⟨⟨o, .done step, post⟩, ?_⟩
  have b := prefixBound_of_block (t := atBlock 7 (b7 π) v m) hf (b := 0) fun u hu => by
    rw [step] at hu
    contradiction
  exact fun n u hn => Nat.le_trans (b n u hn) (by exact of_decide_eq_true rfl)
private theorem finishTail (n : Nat) (small : n < 8) {i : Nat} {v : Regs} {m : KernelData}
    (h : CopyAt a m₀ i v m) (length : i + n = (a[2].get 64).toNat)
    (count : (v[2].get 64).toNat = n) (positive : 0 < n) :
    Finishes img a m₀ (atBlock 6 (b6 π) v m) (4 * ((a[2].get 64).toNat-i) + 4) := by
  induction n generalizing i v m with
  | zero => omega
  | succ n ih =>
    obtain ⟨df, rd, wr⟩ := h.guards pre (n := 1) (by decide) (by omega)
    obtain ⟨w, step, cnt, src, dst, keep⟩ := tailByte hf v m df rd wr
    have hw := h.advance pre (n := 1) (by decide) (by decide) (by omega) src dst
      (keep.preserved (by decide))
    have low : ((v[2].get 64).setWidth 32).toNat = n+1 := by rw [BitVec.toNat_setWidth, count]; omega
    have dec : (((v[2].get 64).setWidth 32) - 1).toNat = n := by rw [BitVec.toNat_sub, low]; change (2^32 - 1 + (n+1)) % 2^32 = n; omega
    have count' : (w[2].get 64).toNat = n := by rw [cnt, BitVec.toNat_setWidth, dec]; omega
    by_cases done_ : n = 0
    · have zero : (v[2].get 64).setWidth 32 - 1 = 0 := BitVec.eq_of_toNat_eq (dec.trans (done_ : n = 0))
      rw [ite_eq_right (not_not_intro zero)] at step
      exact finishes_next hf step (finishReturn hf pre ((show i+1 = (a[2].get 64).toNat by omega) ▸ hw))
    · have more : (v[2].get 64).setWidth 32 - 1 ≠ 0 := by intro hz; rw [hz] at dec; exact done_ dec.symm
      rw [ite_eq_left more] at step
      exact finishes_next hf step (ih (by omega) hw (by omega) count' (by omega))
private theorem finishRemainder {i : Nat} {v : Regs} {m : KernelData} (h : CopyAt a m₀ i v m)
    (length : i + (v[2].get 64).toNat % 8 = (a[2].get 64).toNat) :
    Finishes img a m₀ (atBlock 5 (b5 π) v m) (4 * ((a[2].get 64).toNat-i) + 8) := by
  obtain ⟨w, step, count, keep⟩ := tailBlock hf v m
  have hw := h.same (keep.preserved (by decide))
  by_cases finished : (v[2].get 64).toNat % 8 = 0
  · rw [ite_eq_left finished] at step
    exact finishes_next hf step (finishReturn hf pre ((show i = (a[2].get 64).toNat by omega) ▸ hw))
  · rw [ite_eq_right finished] at step
    exact finishes_next hf step (finishTail hf pre _ (Nat.mod_lt _ (by decide)) hw length count (by omega))

private theorem finishWords (n : Nat) {i : Nat} {v : Regs} {m : KernelData}
    (h : CopyAt a m₀ i v m) (count : (v[1].get 64).toNat = n)
    (length : i + 8*n + (v[2].get 64).toNat % 8 = (a[2].get 64).toNat) :
    Finishes img a m₀ (atBlock 4 (b4 π) v m) (4 * ((a[2].get 64).toNat-i) + 12) := by
  induction n generalizing i v m with
  | zero =>
    obtain ⟨w, step, src, dst, keep⟩ := wordBlockZero hf v m (BitVec.eq_of_toNat_eq count)
    have hw : CopyAt a m₀ i w m :=
      ⟨src.trans h.src, dst.trans h.dst, (keep.get 0 (by decide) (by decide)).trans h.result,
       by rw [keep.get 4 (by decide) (by decide), h.sp], h.saved.trans (keep.preserved (by decide)), h.copied⟩
    apply finishes_next hf step (finishRemainder hf pre hw ?_)
    rw [keep.get 2 (by decide) (by decide)]; omega
  | succ n ih =>
    have nz : v[1].get 64 ≠ 0 := by intro hz; rw [hz] at count; change 0 = n+1 at count; omega
    obtain ⟨df, rd, wr⟩ := h.guards pre (n := 8) (by decide) (by omega)
    obtain ⟨w, step, cnt, src, dst, keep⟩ := wordBlock hf v m nz df rd wr
    have hw := h.advance pre (n := 8) (by decide) (by decide) (by omega) src dst (keep.preserved (by decide))
    have dec : (v[1].get 64 - 1).toNat = n := by
      rw [BitVec.toNat_sub_of_le (x := v[1].get 64) (y := 1) (show (1 : BitVec 64) ≤ v[1].get 64 by change 1 ≤ (v[1].get 64).toNat; omega), count]
      change n+1-1 = n
      omega
    have same := keep.get 2 (by decide) (by decide)
    by_cases finished : n = 0
    · have zero : v[1].get 64 - 1 = 0 := BitVec.eq_of_toNat_eq (dec.trans finished)
      rw [ite_eq_right (not_not_intro zero)] at step
      apply finishes_next hf step (finishRemainder hf pre hw ?_)
      rw [same]; omega
    · have more : v[1].get 64 - 1 ≠ 0 := by intro hz; rw [hz] at dec; exact finished dec.symm
      rw [ite_eq_left more] at step
      apply finishes_next hf step (ih hw (by rw [cnt, dec]) ?_)
      rw [same]; omega

private theorem finishWordCount {i : Nat} {v : Regs} {m : KernelData} (h : CopyAt a m₀ i v m)
    (length : i + (v[2].get 64).toNat = (a[2].get 64).toNat) :
    Finishes img a m₀ (atBlock 3 (b3 π) v m) (4 * ((a[2].get 64).toNat-i) + 16) := by
  obtain ⟨w, step, count, keep⟩ := wordCount hf v m
  apply finishes_next hf step (finishWords hf pre _ (h.same (keep.preserved (by decide))) count ?_)
  rw [keep.get 2 (by decide) (by decide)]; omega

private theorem finishAlignBytes (n : Nat) {i : Nat} {v : Regs} {m : KernelData}
    (h : CopyAt a m₀ i v m) (count : (v[2].get 64).toNat = n)
    (length : i+n = (a[2].get 64).toNat) (mis : (v[7].get 64).toNat % 8 ≠ 0)
    (enough : 8 - (v[7].get 64).toNat % 8 ≤ n) :
    Finishes img a m₀ (atBlock 2 (b2 π) v m) (4*((a[2].get 64).toNat-i) + 20) := by
  induction n generalizing i v m with
  | zero => omega
  | succ n ih =>
    obtain ⟨df, rd, wr⟩ := h.guards pre (n := 1) (by decide) (by omega)
    obtain ⟨w, step, cnt, src, dst, keep⟩ := alignByte hf v m df rd wr
    have hw := h.advance pre (n := 1) (by decide) (by decide) (by omega) src dst (keep.preserved (by decide))
    have count' : (w[2].get 64).toNat = n := by
      rw [cnt, BitVec.toNat_sub_of_le (x := v[2].get 64) (y := 1)
        (show (1 : BitVec 64) ≤ v[2].get 64 by change 1 ≤ (v[2].get 64).toNat; omega), count]
      change n+1-1 = n
      omega
    have addr : (v[7].get 64 + 1).toNat = (v[7].get 64).toNat + 1 := by
      have low := wr.1
      change (v[7].get 64).toNat + 1 ≤ 2^47 at low
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change (v[7].get 64).toNat + 1 < 2^64; omega)
    by_cases more : (v[7].get 64 + 1).toNat % 8 ≠ 0
    · rw [ite_eq_left more] at step
      apply finishes_next hf step (ih hw count' (by omega) (dst ▸ more) ?_)
      rw [dst, addr]; rw [addr] at more; omega
    · rw [ite_eq_right more] at step
      exact finishes_next hf step (finishWordCount hf pre hw (by omega))

private theorem finishAlign {v : Regs} {m : KernelData} (h : CopyAt a m₀ 0 v m)
    (count : (v[2].get 64).toNat = (a[2].get 64).toNat) (large : 8 ≤ (v[2].get 64).toNat) :
    Finishes img a m₀ (atBlock 1 (b1 π) v m) (4*(a[2].get 64).toNat + 24) := by
  obtain ⟨w, step, keep⟩ := alignBlock hf v m
  have hw := h.same (keep.preserved (by decide))
  have cnt := keep.get 2 (by decide) (by decide)
  have dst := keep.get 7 (by decide) (by decide)
  by_cases aligned : (v[7].get 64).toNat % 8 = 0
  · rw [ite_eq_left aligned] at step
    exact finishes_next hf step (finishWordCount hf pre hw (by rw [cnt]; omega))
  · rw [ite_eq_right aligned] at step
    apply finishes_next hf step (finishAlignBytes hf pre _ hw rfl (by rw [cnt]; omega) (by rw [dst]; exact aligned) ?_)
    rw [cnt, dst]; omega

private theorem finishEntry : Finishes img a m₀ (atBlock 0 (b0 π) a m₀) (4*(a[2].get 64).toNat + 28) := by
  obtain ⟨w, step, result, keep⟩ := startBlock hf a m₀
  have h : CopyAt a m₀ 0 w m₀ := by
    refine ⟨?_, ?_, result, ?_, keep.preserved (by decide), CopiedPrefix.zero ..⟩
    · rw [keep.get 6 (by decide) (by decide)]; simp
    · rw [keep.get 7 (by decide) (by decide)]; simp
    · rw [keep.get 4 (by decide) (by decide)]
  have cnt := keep.get 2 (by decide) (by decide)
  by_cases small : (a[2].get 64).toNat < 8
  · rw [ite_eq_left small] at step
    exact finishes_next hf step (finishWordCount hf pre h (by rw [cnt, Nat.zero_add]))
  · rw [ite_eq_right small] at step
    exact finishes_next hf step (finishAlign hf pre h (by rw [cnt]) (by rw [cnt]; omega))
end Loops
end Memcpy

@[vm_spec "memcpy"]
theorem memcpy_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "memcpy" = some ⟨Memcpy.Generated.Fn.memcpy.fn, π⟩) :
    Satisfies img "memcpy" (memcpySpec img.code) := by
  rintro ⟨a, m₀⟩ args m pre
  obtain ⟨ha, hm, rest⟩ := pre
  change args = a at ha
  change m = m₀ at hm
  subst args m
  have hf := Image.func_of_entry entry
  obtain ⟨⟨o, exec, post⟩, _⟩ := Memcpy.finishEntry hf (a := a) (m₀ := m₀) ⟨rfl, rfl, rest⟩
  exact ⟨_, o, (Thread.enterFn_of_func hf a m₀ []).trans (Thread.enter_of_blocks hf rfl a m₀ []),
    exec, post⟩

theorem memcpy_bounded (img : Image KernelData) (π : Placement)
    (entry : img.entry "memcpy" = some ⟨Memcpy.Generated.Fn.memcpy.fn, π⟩) :
    VM.PureCallBound img "memcpy" (memcpySpec img.code) (fun c => 4*(c.1[2].get 64).toNat + 28) := by
  rintro ⟨_, _⟩ a m ⟨rfl, rfl, rest⟩ t he
  have hf := Image.func_of_entry entry
  have ent := (Thread.enterFn_of_func hf a m []).trans (Thread.enter_of_blocks hf rfl a m [])
  rw [ent] at he
  cases he
  exact (Memcpy.finishEntry hf (a := a) (m₀ := m) ⟨rfl, rfl, rest⟩).2

end LinuxUserProofs.Musl
