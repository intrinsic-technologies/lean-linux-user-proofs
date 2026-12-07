import LinuxUserProofs.Generated.Rules
import X86Proofs.Core.Oracle

namespace LinuxUserProofs.Generated

open X86 X86.Runtime

theorem Pair.X86.UNSPECIFIED {σ exception : Type} {size : Int} (E : σ → σ → Prop) :
    SRel E Flags.none Flags.none (@_root_.X86.UNSPECIFIED σ exception size) := by
  intro F a b _ rel
  have ho : a.oracle = b.oracle := congrArg (fun s : _root_.X86.State Unit => s.oracle) rel.view
  have run : ∀ c : _root_.X86.State σ, (@_root_.X86.UNSPECIFIED σ exception size) c =
      if 0 ≤ size then (Except.ok (c.oracle.take size.toNat).1, { c with oracle := (c.oracle.take size.toNat).2 })
      else (Except.error _root_.X86.Runtime.Error.assertionFailed, c) :=
    fun c => X86Proofs.unspecified_run c size
  rw [run a, run b]
  by_cases h : 0 ≤ size
  · simp only [h, ite_true, ho]
    refine ⟨trivial, ?_⟩
    refine ⟨?_, rel.ext, fun n => rel.nip (by simpa [okF, Flags.union, Flags.none] using n),
      fun c => rel.cr2 (by simpa [okF, Flags.union, Flags.none] using c), rel.ce,
      fun u => rel.user (by simpa [okF, Flags.union, Flags.none] using u)⟩
    have := rel.view
    simp only [norm] at this ⊢
    rw [← ho] at *
    simp only [_root_.X86.State.mk.injEq] at this ⊢
    exact ⟨this.1, by simpa using this.2⟩
  · simp only [h, ite_false]
    exact ⟨trivial, rel.mono (Flags.err_le _)⟩

section HandleException

variable {σ β : Type} {E : σ → σ → Prop}

private theorem pget_run {ε γ : Type} (k : X86.State σ → PM ε σ γ) (c : X86.State σ) :
    ((get : PM ε σ (X86.State σ)) >>= k) c = k c c := by
  rw [prun_bind]; rfl

theorem pget_valid_guard {ε : Type} {r t : Flags} {B : Int → PM ε σ β} {Y : PM ε σ β}
    (hB : ∀ n, PRel E r t (B n)) (hY : PRel E r t Y) :
    PRel E r t ((get : PM ε σ (_root_.X86.State σ)) >>= fun s =>
      if s.Concurrent_Exception.valid = true then
        ((get : PM ε σ (_root_.X86.State σ)) >>= fun s' => B s'.Concurrent_Exception.vector) else Y) := by
  intro F a b le rel
  rw [pget_run, pget_run]
  have hv : a.Concurrent_Exception.valid = b.Concurrent_Exception.valid :=
    congrArg (fun s : _root_.X86.State Unit => s.Concurrent_Exception.valid) rel.view
  by_cases h : a.Concurrent_Exception.valid = true
  · have hb : b.Concurrent_Exception.valid = true := hv ▸ h
    simp only [h, hb, ite_true]
    rw [pget_run, pget_run, rel.ce h]
    exact hB _ F a b le rel
  · have hb : ¬ b.Concurrent_Exception.valid = true := hv ▸ h
    simp only [h, hb]
    exact hY F a b le rel

theorem pget_dfassign {r t : Flags} {k : Unit → PM _root_.X86.Exception σ β}
    (hk : ∀ u, PRel E r t (k u)) :
    PRel E r t ((get : PM _root_.X86.Exception σ (_root_.X86.State σ)) >>= fun s =>
      liftTotal (_root_.X86.Double_Fault_Contributory_Exception.assign s.Concurrent_Exception.vector) >>= k) := by
  intro F a b le rel
  rw [pget_run, pget_run, prun_bind, prun_bind]
  exact hk () F _ _ le ⟨rel.view, rel.ext, rel.nip, rel.cr2, rel.ce, rel.user⟩

theorem psetvector_valid {r t : Flags} (v : Int) {k : Unit → PM _root_.X86.Exception σ β}
    (hk : ∀ u, PRel E r t (k u)) :
    PRel E r t (liftTotal (_root_.X86.Concurrent_Exception.setvector v) >>= fun _ =>
      liftTotal (_root_.X86.Concurrent_Exception.setvalid true) >>= k) := by
  intro F a b le rel
  have step : ∀ c : _root_.X86.State σ,
      (liftTotal (_root_.X86.Concurrent_Exception.setvector v) >>= fun _ =>
        liftTotal (_root_.X86.Concurrent_Exception.setvalid true) >>= k : PM _root_.X86.Exception σ β) c =
      k () { c with Concurrent_Exception := { vector := v, valid := true } } := fun _ => rfl
  rw [step, step]
  refine hk () F _ _ le ⟨?_, rel.ext, rel.nip, rel.cr2, fun _ => rfl, rel.user⟩
  exact congrArg (fun p : _root_.X86.State Unit =>
    { p with Concurrent_Exception := { p.Concurrent_Exception with vector := 0, valid := true } }) rel.view

theorem deliverReq_leb_ne {ev : _root_.X86.Helpers.Vectored_Event_Type} {v : Int}
    (h : v ≠ _root_.X86.Helpers.PF_Exception) : Flags.leb (deliverReq ev v) Flags.none = true := by
  cases ev <;> simp [deliverReq, h, Flags.leb, Flags.none]

open Lean.Order in
theorem admissible_rel3 {ε γ1 γ2 γ3 : Type} {r t : Flags} :
    admissible (fun g : γ1 → γ2 → γ3 → PM ε σ β => ∀ x y z, PRel E r t (g x y z)) := by
  apply admissible_pi; intro x
  apply admissible_pi; intro y
  apply admissible_pi; intro z
  apply admissible_pi; intro F
  apply admissible_pi; intro a
  apply admissible_pi; intro b
  apply admissible_pi; intro _
  apply admissible_pi; intro _
  exact admissible_apply (β := fun _ : γ1 => γ2 → γ3 → PM ε σ β)
    (fun _ (h : γ2 → γ3 → PM ε σ β) => POut E (F.union t) F.err (h y z a) (h y z b)) x
    (admissible_apply (β := fun _ : γ2 => γ3 → PM ε σ β)
      (fun _ (h : γ3 → PM ε σ β) => POut E (F.union t) F.err (h z a) (h z b)) y
      (admissible_two (Q := POut E (F.union t) F.err) z a b (fun _ h => h) (fun _ h => h) trivial))

theorem ite_pos_rel {ε α : Type} {c : Prop} [inst : Decidable c] (hc : c) {r t : Flags} {x y : M ε σ α}
    (hx : SRel E r t x) : SRel E r t (if c then x else y) := by
  rw [ite_eq_left hc]; exact hx

theorem ite_neg_rel {ε α : Type} {c : Prop} [inst : Decidable c] (hc : ¬ c) {r t : Flags} {x y : M ε σ α}
    (hy : SRel E r t y) : SRel E r t (if c then x else y) := by
  rw [ite_eq_right hc]; exact hy

theorem pite_pos_rel {ε α : Type} {c : Prop} [inst : Decidable c] (hc : c) {r t : Flags} {x y : PM ε σ α}
    (hx : PRel E r t x) : PRel E r t (if c then x else y) := by
  rw [ite_eq_left hc]; exact hx

theorem pite_neg_rel {ε α : Type} {c : Prop} [inst : Decidable c] (hc : ¬ c) {r t : Flags} {x y : PM ε σ α}
    (hy : PRel E r t y) : PRel E r t (if c then x else y) := by
  rw [ite_eq_right hc]; exact hy

end HandleException

theorem srel_of_user_eq {σ ε α : Type} {E : σ → σ → Prop} {x y : M ε σ α} {r t : Flags}
    (hr : r.user = true) (h : ∀ c : _root_.X86.State σ, c.CPL = 3 → x c = y c)
    (hy : SRel E r t y) : SRel E r t x := by
  intro F a b le rel
  have ua : a.CPL = 3 := (rel.user (le.2.2 hr)).1
  have same : a.CPL = b.CPL := congrArg (fun p : _root_.X86.State Unit => p.CPL) rel.view
  have ub : b.CPL = 3 := same ▸ ua
  rw [h a ua, h b ub]
  exact hy F a b le rel

section MovCR

open scoped _root_.X86.Runtime.Syntax
open _root_.X86 _root_.X86.Helpers

variable {σ : Type} [_root_.X86.CR0_Guest_Host_Mask.Binding σ] [_root_.X86.CR0_Read_Shadow.Binding σ]
  [_root_.X86.CR4_Guest_Host_Mask.Binding σ] [_root_.X86.CR4_Read_Shadow.Binding σ]
  [_root_.X86.Helpers.Unimplemented_Feature.Binding σ] [_root_.X86.Helpers.VM_Exit.Binding σ]
  [_root_.X86.VM_Exec_Controls1.Binding σ]
  [_root_.X86.Accelerate (_root_.X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]

def movCRUser (context : Instruction_Context) (reg : Bits 3) : _root_.X86.Runtime.SpecM _root_.X86.Exception (_root_.X86.State σ) Unit := do
  let cr_index : Int := Unsigned (concatBits (leftSize := 1) (rightSize := 3) context.rex_r3 reg[2:0])
  if (context.rex_r4 == 0b1 or cr_index != 0 and cr_index != 2 and cr_index != 3 and cr_index != 4 and cr_index != 8) then
    liftM (Report_Invalid_Opcode)
  if context.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  liftM (Report_General_Protection_Exception (← Std.Bits.Zero 32))

theorem bv1 (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  obtain ⟨⟨n, h⟩⟩ := x
  match n, h with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl

theorem movcr_user (ip : Bits 64) (ctx : Instruction_Context) (reg rm : Bits 3)
    (c : _root_.X86.State σ) (hc : c.CPL = 3) :
    _root_.X86.Instructions.MOV_CR_GPR64_CR ip ctx reg rm c = movCRUser (σ := σ) ctx reg c := by
  cases c
  subst hc
  obtain ⟨⟨r, hr⟩⟩ := reg
  unfold _root_.X86.Instructions.MOV_CR_GPR64_CR movCRUser
  rcases bv1 ctx.rex_r4 with h4 | h4 <;> rcases bv1 ctx.rex_r3 with h3 | h3 <;>
    cases hl : ctx.lock_prefix_present <;> simp only [h4, h3] <;>
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

end MovCR

end LinuxUserProofs.Generated
