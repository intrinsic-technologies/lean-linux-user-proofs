import LinuxUserProofs.VM.UserMemory
import LinuxUser.Syscalls.Memory.Mmap

namespace LinuxUserProofs.Musl.Malloc

open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Syscalls

def enframeClamp (slack s1 : BitVec 64) (off0 : BitVec 32) : BitVec 32 :=
  let off64 := BitVec.signExtend 64 off0
  if ¬ (slack < off64) then off0
  else
    let m0 := (s1 >>> 5) ||| slack
    let m1 := m0 ||| (m0 >>> 2)
    let m2 := m1 ||| (m1 >>> 4)
    let off1 := off0 &&& m2.setWidth 32
    if ¬ (slack < BitVec.signExtend 64 off1) then off1
    else off1 - slack.setWidth 32 - 1#32

def enframeOff0 (m : KernelData) (start : BitVec 64) (ctr : BitVec 32) : BitVec 32 :=
  if memLoad m (start - 3#64) 8 = 0#8 then
    BitVec.setWidth 32 (ctr.setWidth 8)
  else
    BitVec.setWidth 32 ((BitVec.setWidth 32 (memLoad m (start - 2#64) 16) + 1#32).setWidth 8)

def enframeOff (m : KernelData) (start stride n : BitVec 64) (ctr : BitVec 32) : BitVec 32 :=
  let s1 := stride - n - 4#64
  enframeClamp (s1 >>> 4) s1 (enframeOff0 m start ctr)

def enframePtr (m : KernelData) (start stride n : BitVec 64) (ctr : BitVec 32) : BitVec 64 :=
  start + BitVec.signExtend 64 (enframeOff m start stride n ctr <<< 4)

def libcMallocLargeMmapRaw (n : BitVec 64) : RawArguments where
  arg1 := 0#64
  arg2 := n + 20#64
  arg3 := 3#64
  arg4 := 34#64
  arg5 := 0xffffffffffffffff#64
  arg6 := 0#64

def libcMallocLargeMapBytes (n : BitVec 64) : BitVec 64 :=
  (n + 0x1013#64) &&& 0xfffffffffffff000#64

def libcMallocLargeFlags (n : BitVec 64) : BitVec 64 :=
  libcMallocLargeMapBytes n ||| 0xfe0#64

private theorem enframeMask_nat_lt_double :
    ∀ sl : Fin 256,
      let m0 := (sl.val / 2) ||| sl.val
      let m1 := m0 ||| (m0 / 4)
      let m2 := m1 ||| (m1 / 16)
      m2 ≤ 2 * sl.val ∧ m2 < 256 := by decide +kernel

private theorem enframeMask_lt_double (sl : Fin 256) :
    let s : BitVec 64 := BitVec.ofNat 64 sl.val
    let m0 := (s >>> 1) ||| s
    let m1 := m0 ||| (m0 >>> 2)
    let m2 := m1 ||| (m1 >>> 4)
    m2.toNat ≤ 2 * sl.val ∧ m2.toNat < 256 := by
  dsimp only
  have hs : (BitVec.ofNat 64 sl.val).toNat = sl.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let m0 : BitVec 64 := (BitVec.ofNat 64 sl.val >>> 1) ||| BitVec.ofNat 64 sl.val
  let m1 : BitVec 64 := m0 ||| (m0 >>> 2)
  let m2 : BitVec 64 := m1 ||| (m1 >>> 4)
  have h0 : m0.toNat = (sl.val / 2) ||| sl.val := by
    change ((BitVec.ofNat 64 sl.val >>> 1) ||| BitVec.ofNat 64 sl.val).toNat = _
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs]
  have h1 : m1.toNat = m0.toNat ||| (m0.toNat / 4) := by
    change (m0 ||| (m0 >>> 2)).toNat = _
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : m2.toNat = m1.toNat ||| (m1.toNat / 16) := by
    change (m1 ||| (m1 >>> 4)).toNat = _
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change m2.toNat ≤ 2 * sl.val ∧ m2.toNat < 256
  rw [h2, h1, h0]
  exact enframeMask_nat_lt_double sl

theorem enframeClamp_bounds {s1 : BitVec 64} {off0 : BitVec 32} (hoff0 : off0.toNat < 256) :
    let slack := s1 >>> 4
    let off := enframeClamp slack s1 off0
    off.toNat ≤ slack.toNat ∧ off.toNat < 256 ∧
    BitVec.signExtend 64 off ≤ slack := by
  dsimp only
  unfold enframeClamp
  dsimp only
  have hse0 : BitVec.signExtend 64 off0 = BitVec.setWidth 64 off0 :=
    BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega))
  have hse0N : (BitVec.signExtend 64 off0).toNat = off0.toNat := by
    rw [hse0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : ¬ (s1 >>> 4 < BitVec.signExtend 64 off0)
  · rw [ite_eq_left h0]
    have hle : BitVec.signExtend 64 off0 ≤ s1 >>> 4 := by
      rw [BitVec.le_def]; have : ¬ (s1 >>> 4).toNat < (BitVec.signExtend 64 off0).toNat := h0; omega
    exact ⟨by rw [← hse0N]; exact hle, hoff0, hle⟩
  · rw [ite_eq_right h0]
    have hslLt : (s1 >>> 4).toNat < 256 := by
      have : (s1 >>> 4).toNat < (BitVec.signExtend 64 off0).toNat := Classical.not_not.mp h0
      omega
    have hshr5 : s1 >>> 5 = (s1 >>> 4) >>> 1 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hslEq : s1 >>> 4 = BitVec.ofNat 64 (s1 >>> 4).toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s1 >>> 4).isLt]
    obtain ⟨hmLe, hmLt⟩ := enframeMask_lt_double ⟨(s1 >>> 4).toNat, hslLt⟩
    dsimp only at hmLe hmLt
    rw [← hslEq, ← hshr5] at hmLe hmLt
    let m2 : BitVec 64 := (s1 >>> 5 ||| s1 >>> 4) ||| (s1 >>> 5 ||| s1 >>> 4) >>> 2 |||
      ((s1 >>> 5 ||| s1 >>> 4) ||| (s1 >>> 5 ||| s1 >>> 4) >>> 2) >>> 4
    have hmLe' : m2.toNat ≤ 2 * (s1 >>> 4).toNat := hmLe
    have hmLt' : m2.toNat < 256 := hmLt
    let off1 : BitVec 32 := off0 &&& m2.setWidth 32
    have hoff1Le : off1.toNat ≤ m2.toNat := by
      change (off0 &&& m2.setWidth 32).toNat ≤ m2.toNat
      rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      exact Nat.and_le_right
    have hoff1Lt : off1.toNat < 256 := by omega
    have hse1N : (BitVec.signExtend 64 off1).toNat = off1.toNat := by
      rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)),
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : ¬ (s1 >>> 4 < BitVec.signExtend 64 off1)
    · rw [ite_eq_left h1]
      have hle : BitVec.signExtend 64 off1 ≤ s1 >>> 4 := by
        rw [BitVec.le_def]; have : ¬ (s1 >>> 4).toNat < (BitVec.signExtend 64 off1).toNat := h1; omega
      exact ⟨by rw [← hse1N]; exact hle, hoff1Lt, hle⟩
    · rw [ite_eq_right h1]
      have hgt : (s1 >>> 4).toNat < off1.toNat := by
        have := Classical.not_not.mp h1; rw [BitVec.lt_def, hse1N] at this; exact this
      have hoff2N : (off1 - (s1 >>> 4).setWidth 32 - 1#32).toNat =
          off1.toNat - (s1 >>> 4).toNat - 1 := by
        have hsw : ((s1 >>> 4).setWidth 32).toNat = (s1 >>> 4).toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_sub, BitVec.toNat_sub, hsw]; simp only [BitVec.toNat_ofNat]; omega
      have hse2N : (BitVec.signExtend 64 (off1 - (s1 >>> 4).setWidth 32 - 1#32)).toNat =
          (off1 - (s1 >>> 4).setWidth 32 - 1#32).toNat := by
        rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)),
          BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      change (off1 - (s1 >>> 4).setWidth 32 - 1#32).toNat ≤ (s1 >>> 4).toNat ∧
        (off1 - (s1 >>> 4).setWidth 32 - 1#32).toNat < 256 ∧
        BitVec.signExtend 64 (off1 - (s1 >>> 4).setWidth 32 - 1#32) ≤ s1 >>> 4
      refine ⟨by omega, by omega, ?_⟩
      rw [BitVec.le_def, hse2N]; omega

private theorem enframeOff0_lt_256 (m : KernelData) (start : BitVec 64) (ctr : BitVec 32) :
    (enframeOff0 m start ctr).toNat < 256 := by
  unfold enframeOff0; split
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have : ctr.toNat % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide); omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have : (BitVec.setWidth 32 (memLoad m (start - 2#64) 16) + 1#32).toNat % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
    omega

private theorem bv_se64_shl4_eq {off : BitVec 32} (hoff : off.toNat < 256) :
    BitVec.signExtend 64 (off <<< 4) = BitVec.ofNat 64 (16 * off.toNat) := by
  have hshl : (off <<< 4).toNat = 16 * off.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hshl, Nat.mod_eq_of_lt (by omega)]

private theorem bv_mask_4096 (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64).toNat = (x.toNat / 4096) * 4096 := by
  have h1 : x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false :=
        (show ∀ k : Fin 12, (0xfffffffffffff000#64 : BitVec 64).getLsbD k.val = false from by decide) ⟨i, h12⟩
      simp [h12, hm]
    · have hlt52 : i - 12 < 52 := by omega
      have hm' := (show ∀ k : Fin 52, (0xfffffffffffff000#64 : BitVec 64).getLsbD (k.val + 12) = true from by decide)
        ⟨i - 12, hlt52⟩
      have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
        rwa [show i - 12 + 12 = i by omega] at hm'
      simp [h12, hm, show 12 + (i - 12) = i by omega]
  rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hlt : x.toNat / 2 ^ 12 * 2 ^ 12 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]

theorem enframePtr_of_units (m : KernelData) (start stride n : BitVec 64) (ctr : BitVec 32) :
    let off := (enframeOff m start stride n ctr).toNat
    off ≤ ((stride - n - 4#64) >>> 4).toNat ∧ off < 256 ∧
      enframePtr m start stride n ctr = start + BitVec.ofNat 64 (16 * off) := by
  have bounds := enframeClamp_bounds (s1 := stride - n - 4#64) (enframeOff0_lt_256 m start ctr)
  exact ⟨bounds.1, bounds.2.1, congrArg (start + ·) (bv_se64_shl4_eq bounds.2.1)⟩

theorem libcMallocLargeMapBytes_eq (n : BitVec 64)
    (size : n.toNat ≤ 0x7fffffffffffeffe) :
    (libcMallocLargeMmapRaw n).arg2.toNat = n.toNat + 20 ∧
      (libcMallocLargeMapBytes n).toNat = ((n.toNat + 20 + 4095) / 4096) * 4096 ∧
      n.toNat + 20 ≤ (libcMallocLargeMapBytes n).toNat ∧
      (libcMallocLargeMapBytes n).toNat ≤ n.toNat + 20 + 4095 := by
  have rounding : (n + 0x1013#64).toNat = n.toNat + 4115 := by
    rw [BitVec.toNat_add, show (0x1013#64 : BitVec 64).toNat = 4115 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have length : (libcMallocLargeMmapRaw n).arg2.toNat = n.toNat + 20 := by
    change (n + 20#64).toNat = _
    rw [BitVec.toNat_add, show (20#64 : BitVec 64).toNat = 20 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have mapBytes : (libcMallocLargeMapBytes n).toNat = ((n.toNat + 20 + 4095) / 4096) * 4096 := by
    unfold libcMallocLargeMapBytes
    rw [bv_mask_4096, rounding]
  refine ⟨length, mapBytes, ?_, ?_⟩ <;> rw [mapBytes] <;> omega

end LinuxUserProofs.Musl.Malloc
