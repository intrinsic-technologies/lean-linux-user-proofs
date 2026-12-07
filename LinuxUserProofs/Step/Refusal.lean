import X86Proofs.Step.PrefixScan
import LinuxUserProofs.Step.MemoryModel

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

theorem attemptFetch_of_codeBytes (s : KernelState) {bytes : List UInt8}
    (hcode : CodeAt s.external s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ Memory.userLimit) (i : Nat) (hi : i < bytes.length) :
    Attempt.fetch s.external (s.RIP.toNat + i) = some bytes[i] := by
  obtain ⟨mapping, mapped, execute, hbyte⟩ := hcode i hi
  have haddr : (BitVec.add s.RIP (BitVec.ofNat 64 i)).toNat = s.RIP.toNat + i := by
    have hlimit : Memory.userLimit = 2 ^ 47 := rfl
    have hadd : (BitVec.add s.RIP (BitVec.ofNat 64 i)).toNat =
        (s.RIP.toNat + (BitVec.ofNat 64 i).toNat) % 2 ^ 64 := BitVec.toNat_add _ _
    rw [hadd, BitVec.toNat_ofNat]
    omega
  rw [haddr] at mapped hbyte
  rw [Memory.fetch_of_mapping s.external _ mapping mapped execute, hbyte]

theorem isPrefix_of_scanPrefix {p : UInt8} (h : ScanPrefix p) : isPrefix p = true := by
  rcases h with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [RexPrefix, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (obtain rfl : p = _ := UInt8.toBitVec_inj.mp h; rfl)
  all_goals rfl

private theorem plain_of_check : ∀ b : BitVec 8, (BitVec.and b 240#8 == 64#8) = false →
    b ∉ ([38,46,54,62,100,101,102,103,240,242,243,98,196,197,213,15] : List (BitVec 8)) →
    isPrefix (UInt8.ofBitVec b) = false ∧ UInt8.ofBitVec b ≠ 0x0f ∧ UInt8.ofBitVec b ≠ 0xc5 ∧
      UInt8.ofBitVec b ≠ 0xc4 ∧ UInt8.ofBitVec b ≠ 0x62 := by
  decide +kernel

theorem plain_of_legacyOpcode {op : UInt8} (h : LegacyOpcode op.toBitVec) :
    isPrefix op = false ∧ op ≠ 0x0f ∧ op ≠ 0xc5 ∧ op ≠ 0xc4 ∧ op ≠ 0x62 :=
  plain_of_check op.toBitVec h.1 fun hmem => by
    have := h.2 _ hmem
    simp at this

theorem skipPrefixes_scan (fetch : Nat → Option UInt8) (pre : List UInt8) (op : UInt8) :
    ∀ (va : Nat) (repz : Bool) (fuel : Nat), pre.length < fuel →
      (∀ p ∈ pre, isPrefix p = true) → isPrefix op = false →
      (∀ i (hi : i < (pre ++ [op]).length), fetch (va + i) = some (pre ++ [op])[i]) →
      ∃ repz', skipPrefixes fetch va repz fuel = some (va + pre.length, repz') := by
  induction pre with
  | nil =>
    intro va repz fuel hfuel _ hop hfetch
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have h0 := hfetch 0 (by simp)
    simp only [Nat.add_zero, List.nil_append, List.getElem_cons_zero] at h0
    exact ⟨repz, by simp [skipPrefixes, h0, hop]⟩
  | cons p pre ih =>
    intro va repz fuel hfuel hpre hop hfetch
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have h0 := hfetch 0 (by simp)
    simp only [Nat.add_zero, List.cons_append, List.getElem_cons_zero] at h0
    obtain ⟨repz', hrec⟩ := ih (va + 1) (repz || p == 0xf3) fuel
      (by simp at hfuel; omega) (fun q hq => hpre q (List.mem_cons_of_mem p hq)) hop
      (fun i hi => by
        have := hfetch (i + 1) (by simp at hi ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    refine ⟨repz', ?_⟩
    simp only [skipPrefixes, h0, hpre p List.mem_cons_self, Option.bind_eq_bind, Option.bind_some,
      ↓reduceIte, hrec, List.length_cons]
    congr 2
    omega

theorem refusal_legacy0 (fetch : Nat → Option UInt8) (rip : BitVec 64) (pre : List UInt8)
    (op : UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hop : LegacyOpcode op.toBitVec)
    (hlen : pre.length < 15)
    (hfetch : ∀ i (hi : i < (pre ++ [op]).length), fetch (rip.toNat + i) = some (pre ++ [op])[i]) :
    refusal fetch rip = none := by
  obtain ⟨hplain, h0f, hc5, hc4, h62⟩ := plain_of_legacyOpcode hop
  obtain ⟨repz, hskip⟩ := skipPrefixes_scan fetch pre op rip.toNat false 15 hlen
    (fun p hp => isPrefix_of_scanPrefix (hpre p hp)) hplain hfetch
  have hopcode := hfetch pre.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    at hopcode
  simp [refusal, opcodeAt, hskip, hopcode, h0f, hc5, hc4, h62, Opcode.refusal]

theorem refusal_of_codeAt_legacy0 (s : KernelState) (pre : List UInt8) (op : UInt8)
    (rest : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hop : LegacyOpcode op.toBitVec)
    (hlen : pre.length < 15) (hcode : CodeAt s.external s.RIP (pre ++ op :: rest))
    (hlow : s.RIP.toNat + (pre ++ op :: rest).length ≤ Memory.userLimit) :
    refusal (Attempt.fetch s.external) s.RIP = none := by
  refine refusal_legacy0 _ _ pre op hpre hop hlen fun i hi => ?_
  have hi' : i < (pre ++ op :: rest).length := by simp at hi ⊢; omega
  rw [attemptFetch_of_codeBytes s hcode hlow i hi']
  by_cases hlt : i < pre.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
  · have : i = pre.length := by simp at hi; omega
    subst this
    simp

def refusalFree (bytes : List UInt8) : Bool :=
  match opcodeAt (fun i => bytes[i]?) 0 with
  | none => false
  | some op => op.refusal.isNone &&
      (op.modrm.isSome || (op.map != 1 || (op.byte != 0x01 && op.byte != 0xc7)))

theorem skipPrefixes_extend {f g : Nat → Option UInt8} {c : Nat}
    (hfg : ∀ i b, g i = some b → f (c + i) = some b) :
    ∀ (fuel va : Nat) (repz : Bool) (r : Nat × Bool), skipPrefixes g va repz fuel = some r →
      skipPrefixes f (c + va) repz fuel = some (c + r.1, r.2) := by
  intro fuel
  induction fuel with
  | zero => intro va repz r h; simp [skipPrefixes] at h
  | succ fuel ih =>
    intro va repz r h
    simp only [skipPrefixes, Option.bind_eq_bind] at h ⊢
    cases hg : g va with
    | none => rw [hg] at h; simp at h
    | some b =>
      rw [hg] at h
      rw [hfg va b hg]
      simp only [Option.bind_some] at h ⊢
      split at h
      · rename_i hb
        simp only [hb]
        have := ih (va + 1) _ r h
        rwa [← Nat.add_assoc] at this
      · rename_i hb
        simp only [hb]
        cases h
        rfl

theorem at_extend {f g : Nat → Option UInt8} {c : Nat}
    (hfg : ∀ i b, g i = some b → f (c + i) = some b) {op : Opcode} {map j j' : Nat} {repz : Bool}
    (hj : j' = c + j)
    (h : ((g j).bind fun x => pure { map, byte := x, modrm := g (j + 1), repz }) = some op) :
    ∃ m, ((f j').bind fun x => pure { map, byte := x, modrm := f (j' + 1), repz }) =
      some { op with modrm := m } ∧ ∀ b, op.modrm = some b → m = some b := by
  subst hj
  cases hg : g j with
  | none => rw [hg] at h; simp at h
  | some x =>
    rw [hg] at h
    rw [hfg j x hg]
    simp only [Option.bind_some, pure, Option.some.injEq] at h ⊢
    subst h
    refine ⟨f (c + j + 1), rfl, fun b hb => ?_⟩
    rw [Nat.add_assoc]
    exact hfg _ b hb

theorem opcodeAt_extend {f g : Nat → Option UInt8} {c : Nat}
    (hfg : ∀ i b, g i = some b → f (c + i) = some b) {op : Opcode}
    (h : opcodeAt g 0 = some op) :
    ∃ m, opcodeAt f c = some { op with modrm := m } ∧ ∀ b, op.modrm = some b → m = some b := by
  unfold opcodeAt at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  cases hs : skipPrefixes g 0 false 15 with
  | none => rw [hs] at h; simp at h
  | some r =>
    obtain ⟨va, repz⟩ := r
    have hf := skipPrefixes_extend hfg 15 0 false (va, repz) hs
    rw [Nat.add_zero] at hf
    rw [hs] at h
    rw [hf]
    simp only [Option.bind_some] at h ⊢
    cases hb : g va with
    | none => rw [hb] at h; simp at h
    | some b =>
      rw [hb] at h
      rw [hfg va b hb]
      simp only [Option.bind_some] at h ⊢
      have hrd : ∀ k x, g (va + k) = some x → f (c + va + k) = some x := fun k x hk => by
        rw [Nat.add_assoc]; exact hfg _ x hk
      by_cases h15 : (b == 15) = true
      · simp only [h15, ↓reduceIte] at h ⊢
        cases hb1 : g (va + 1) with
        | none => rw [hb1] at h; simp at h
        | some b1 =>
          rw [hb1] at h
          rw [hrd 1 b1 hb1]
          simp only [Option.bind_some] at h ⊢
          by_cases h56 : (b1 == 56) = true
          · simp only [h56, ↓reduceIte] at h ⊢
            exact at_extend hfg (Nat.add_assoc _ _ _) h
          · simp only [h56, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases h58 : (b1 == 58) = true
            · simp only [h58, ↓reduceIte] at h ⊢
              exact at_extend hfg (Nat.add_assoc _ _ _) h
            · simp only [h58, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq] at h ⊢
              subst h
              refine ⟨_, rfl, fun x hx => ?_⟩
              rw [show c + va + 1 + 1 = c + (va + 1 + 1) by omega]
              exact hfg _ x hx
      · simp only [h15, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h197 : (b == 197) = true
        · simp only [h197, ↓reduceIte] at h ⊢
          exact at_extend hfg (Nat.add_assoc _ _ _) h
        · simp only [h197, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h196 : (b == 196) = true
          · simp only [h196, ↓reduceIte] at h ⊢
            cases hb1 : g (va + 1) with
            | none => rw [hb1] at h; simp at h
            | some b1 =>
              rw [hb1] at h
              rw [hrd 1 b1 hb1]
              simp only [Option.bind_some] at h ⊢
              exact at_extend hfg (Nat.add_assoc _ _ _) h
          · simp only [h196, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases h98 : (b == 98) = true
            · simp only [h98, ↓reduceIte] at h ⊢
              cases hb1 : g (va + 1) with
              | none => rw [hb1] at h; simp at h
              | some b1 =>
                rw [hb1] at h
                rw [hrd 1 b1 hb1]
                simp only [Option.bind_some] at h ⊢
                exact at_extend hfg (Nat.add_assoc _ _ _) h
            · simp only [h98, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq] at h ⊢
              subst h
              refine ⟨f (c + va + 1), rfl, fun x hx => ?_⟩
              exact hrd 1 x hx

theorem Opcode.refusal_modrm (op : Opcode)
    (h : op.map ≠ 1 ∨ (op.byte ≠ 0x01 ∧ op.byte ≠ 0xc7)) (m : Option UInt8) :
    ({ op with modrm := m } : Opcode).refusal = op.refusal := by
  obtain ⟨map, byte, modrm, repz⟩ := op
  unfold Opcode.refusal
  rcases h with h | ⟨h1, h7⟩
  · simp [h]
  · simp [h1, h7]

theorem refusal_of_refusalFree (fetch : Nat → Option UInt8) (rip : BitVec 64)
    (bytes : List UInt8) (h : refusalFree bytes = true)
    (hfetch : ∀ i (hi : i < bytes.length), fetch (rip.toNat + i) = some bytes[i]) :
    refusal fetch rip = none := by
  unfold refusalFree at h
  split at h
  · cases h
  · rename_i op hop
    simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq]
      at h
    obtain ⟨hnone, hmod⟩ := h
    obtain ⟨m, hm, hmeq⟩ := opcodeAt_extend (f := fetch) (c := rip.toNat)
      (fun i b hi => by
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
        exact hfetch i hlt) hop
    unfold refusal
    rw [hm, Option.bind_some]
    rcases hmod with hmod | hmod
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hmod
      rw [hmeq b hb, ← hb]
      exact hnone
    · rw [Opcode.refusal_modrm op hmod]
      exact hnone

theorem refusal_of_codeAt (s : KernelState) (bytes : List UInt8) (h : refusalFree bytes = true)
    (hcode : CodeAt s.external s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ Memory.userLimit) :
    refusal (Attempt.fetch s.external) s.RIP = none :=
  refusal_of_refusalFree _ _ bytes h fun i hi => attemptFetch_of_codeBytes s hcode hlow i hi

def refusedLegacy1 : List UInt8 := [0x01, 0x03, 0xC7, 0x2B, 0xC3, 0xE7, 0xF7]

theorem refusal_legacy1 (fetch : Nat → Option UInt8) (rip : BitVec 64) (pre : List UInt8)
    (op2 : UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hop2 : op2 ≠ 0x38 ∧ op2 ≠ 0x3A)
    (hok : op2 ∉ refusedLegacy1) (hlen : pre.length < 15)
    (hfetch : ∀ i (hi : i < (pre ++ [0x0F, op2]).length),
      fetch (rip.toNat + i) = some (pre ++ [0x0F, op2])[i]) :
    refusal fetch rip = none := by
  obtain ⟨repz, hskip⟩ := skipPrefixes_scan fetch pre 0x0F rip.toNat false 15 hlen
    (fun p hp => isPrefix_of_scanPrefix (hpre p hp)) (by decide) fun i hi => by
      have := hfetch i (by simp at hi ⊢; omega)
      rw [this]
      by_cases hlt : i < pre.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      · have : i = pre.length := by simp at hi; omega
        subst this
        simp
  have hesc := hfetch pre.length (by simp)
  have hsecond := hfetch (pre.length + 1) (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    at hesc
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem_cons_succ, List.getElem_cons_zero, ← Nat.add_assoc] at hsecond
  simp only [refusedLegacy1, List.mem_cons, List.not_mem_nil, or_false, not_or] at hok
  obtain ⟨h01, h03, hc7, h2b, hc3, he7, hf7⟩ := hok
  simp [refusal, opcodeAt, hskip, hesc, hsecond, hop2.1, hop2.2, Opcode.refusal, h01, h03, hc7,
    h2b, hc3, he7, hf7]

theorem refusal_of_codeAt_legacy1 (s : KernelState) (pre : List UInt8) (op2 : UInt8)
    (rest : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hop2 : op2 ≠ 0x38 ∧ op2 ≠ 0x3A)
    (hok : op2 ∉ refusedLegacy1) (hlen : pre.length < 15)
    (hcode : CodeAt s.external s.RIP (pre ++ 0x0F :: op2 :: rest))
    (hlow : s.RIP.toNat + (pre ++ 0x0F :: op2 :: rest).length ≤ Memory.userLimit) :
    refusal (Attempt.fetch s.external) s.RIP = none := by
  refine refusal_legacy1 _ _ pre op2 hpre hop2 hok hlen fun i hi => ?_
  have hi' : i < (pre ++ 0x0F :: op2 :: rest).length := by simp at hi ⊢; omega
  rw [attemptFetch_of_codeBytes s hcode hlow i hi']
  by_cases hlt : i < pre.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
  · obtain ⟨j, rfl⟩ : ∃ j, i = pre.length + j := ⟨i - pre.length, by omega⟩
    have hj : j < 2 := by simp at hi; omega
    rw [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rcases j with _ | _ | j
    · rfl
    · rfl
    · omega

end LinuxUserProofs
