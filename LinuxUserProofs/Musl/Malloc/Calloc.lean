import X86Proofs.Instructions.Mul.Operation

namespace LinuxUserProofs.Musl.Malloc

open X86Proofs

theorem mulResult_snd_ne_zero_iff (x y : BitVec 64) :
    ((mulResult x y).snd != 0) = true ↔ 2 ^ 64 ≤ x.toNat * y.toNat := by
  unfold mulResult
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by
    have hx := x.isLt; have hy := y.isLt
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)
  have htoNat : ((BitVec.ofNat (64 + 64) (x.toNat * y.toNat)).extractLsb' 64 64).toNat =
      x.toNat * y.toNat / 2 ^ 64 := by
    unfold BitVec.extractLsb'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show x.toNat * y.toNat < 2 ^ (64 + 64) from hprod),
      Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 from hprod))]
  constructor
  · intro h
    have hne : (BitVec.ofNat (64 + 64) (x.toNat * y.toNat)).extractLsb' 64 64 ≠ 0#64 := by
      simpa using h
    have hnz : x.toNat * y.toNat / 2 ^ 64 ≠ 0 := by
      intro hz; apply hne; apply BitVec.eq_of_toNat_eq; rw [htoNat, hz]; rfl
    exact Nat.le_of_not_lt (fun hlt => hnz (Nat.div_eq_of_lt hlt))
  · intro hge
    have hnz : x.toNat * y.toNat / 2 ^ 64 ≠ 0 := by
      intro hz
      have hlt : x.toNat * y.toNat < 2 ^ 64 := (Nat.div_eq_zero_iff_lt (by decide)).mp hz
      omega
    have hne : (BitVec.ofNat (64 + 64) (x.toNat * y.toNat)).extractLsb' 64 64 ≠ 0#64 := by
      intro heq; apply hnz; rw [← htoNat, heq]; rfl
    simpa using hne

theorem calloc_product_toNat (count size : BitVec 64)
    (h : count.toNat * size.toNat < 2 ^ 64) :
    (count * size).toNat = count.toNat * size.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

end LinuxUserProofs.Musl.Malloc
