import LinuxUserProofs.VM.BlockTactics
import X86Proofs.VM.GprWidths

namespace LinuxUserProofs.VM.RunSteps

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser

section Steps

variable {img : Image KernelData} {f g : Sym} {b k : Nat} {args : CFG.Values Value Reg.count}
  {body : Body KernelData} {m : KernelData} {stack : List (Frame KernelData)}
  {F : Func KernelData} {R : CFG.Transfer Value KernelData Target Target.sig Reg.count}

theorem stepsN_append {a c u : Thread KernelData} {n p q : Nat} (hac : StepsN img n a c)
    (hcu : StepsN img p c u) (hq : n + p = q) : StepsN img q a u :=
  hq ▸ StepsN.trans hac hcu

theorem enter_next (args : CFG.Values Value Reg.count) (m : KernelData)
    (stack : List (Frame KernelData)) (hF : img.func g = some F) (hb : F.blocks k = some body) :
    Thread.Outcome.ofOption (Thread.enter img g k args m stack) =
      .next ⟨g, k, 0, ⟨args, body, m⟩, stack⟩ := by
  rw [Thread.enter_of_blocks hF hb]
  rfl

theorem enterFn_next (args : CFG.Values Value Reg.count) (m : KernelData)
    (stack : List (Frame KernelData)) (hF : img.func g = some F) (he : F.entry = k)
    (hb : F.blocks k = some body) :
    Thread.Outcome.ofOption (Thread.enterFn img g args m stack) =
      .next ⟨g, k, 0, ⟨args, body, m⟩, stack⟩ := by
  rw [Thread.enterFn_of_func hF, he, Thread.enter_of_blocks hF hb]
  rfl

theorem transfer_ite_pos (img : Image KernelData) (f : Sym) (b : Nat)
    (stack : List (Frame KernelData)) {c : Prop} [Decidable c] (hc : c)
    (A B : CFG.Transfer Value KernelData Target Target.sig Reg.count) :
    Thread.transfer img f b stack (if c then A else B) = Thread.transfer img f b stack A := by
  simp only [hc, ↓reduceIte]

theorem transfer_ite_neg (img : Image KernelData) (f : Sym) (b : Nat)
    (stack : List (Frame KernelData)) {c : Prop} [Decidable c] (hc : ¬c)
    (A B : CFG.Transfer Value KernelData Target Target.sig Reg.count) :
    Thread.transfer img f b stack (if c then A else B) = Thread.transfer img f b stack B := by
  simp only [hc, ↓reduceIte]

theorem condTransferTrue (img : Image KernelData) (f : Sym) (b : Nat)
    (stack : List (Frame KernelData)) (test : Bool)
    (A B : CFG.Transfer Value KernelData Target Target.sig Reg.count)
    (h : test = true) :
    Thread.transfer img f b stack (cond test A B) = Thread.transfer img f b stack A := by
  subst h; rfl

theorem condTransferFalse (img : Image KernelData) (f : Sym) (b : Nat)
    (stack : List (Frame KernelData)) (test : Bool)
    (A B : CFG.Transfer Value KernelData Target Target.sig Reg.count)
    (h : ¬ test = true) :
    Thread.transfer img f b stack (cond test A B) = Thread.transfer img f b stack B := by
  cases test
  · rfl
  · exact absurd rfl h

theorem condTransferFalse_of_eq (img : Image KernelData) (f : Sym) (b : Nat)
    (stack : List (Frame KernelData)) (test : Bool)
    (A B : CFG.Transfer Value KernelData Target Target.sig Reg.count)
    (h : test = false) :
    Thread.transfer img f b stack (cond test A B) = Thread.transfer img f b stack B := by
  subst h; rfl

end Steps

section Leaves

variable {img : Image KernelData} {f g : Sym} {k : Nat} {args A : CFG.Values Value Reg.count}
  {body : Body KernelData} {m M : KernelData} {F G : Func KernelData}

theorem jump_local_next (b : Nat) (stack : List (Frame KernelData))
    (hF : img.func f = some F) (hb : F.blocks k = some body) (hA : args = A) (hM : m = M) :
    Thread.transfer img f b stack (.jump ⟨.local k, args, m⟩) =
      .next ⟨f, k, 0, ⟨A, body, M⟩, stack⟩ := by
  subst hA hM
  exact enter_next args m stack hF hb

theorem jump_fn_next (f : Sym) (b : Nat) (stack : List (Frame KernelData))
    (hG : img.func g = some G) (he : G.entry = k) (hb : G.blocks k = some body) (hA : args = A)
    (hM : m = M) :
    Thread.transfer img f b stack (.jump ⟨.fn g, args, m⟩) =
      .next ⟨g, k, 0, ⟨A, body, M⟩, stack⟩ := by
  subst hA hM
  exact enterFn_next args m stack hG he hb

theorem call_local_next (b : Nat) (stack : List (Frame KernelData)) {j : Nat}
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (hj : fr.target = .local j)
    (hF : img.func f = some F) (hb : F.blocks k = some body) (hA : args = A) (hM : m = M) :
    Thread.transfer img f b stack (.call ⟨.local k, args, m⟩ fr) =
      .next ⟨f, k, 0, ⟨A, body, M⟩, .call f j fr.guard :: stack⟩ := by
  subst hA hM
  cases fr with
  | mk target kept arity guard =>
    subst hj
    exact enter_next args m _ hF hb

theorem call_fn_next (f : Sym) (b : Nat) (stack : List (Frame KernelData)) {j : Nat}
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (hj : fr.target = .local j)
    (hG : img.func g = some G) (he : G.entry = k) (hb : G.blocks k = some body) (hA : args = A)
    (hM : m = M) :
    Thread.transfer img f b stack (.call ⟨.fn g, args, m⟩ fr) =
      .next ⟨g, k, 0, ⟨A, body, M⟩, .call f j fr.guard :: stack⟩ := by
  subst hA hM
  cases fr with
  | mk target kept arity guard =>
    subst hj
    exact enterFn_next args m _ hG he hb

theorem returned_next (f : Sym) (b : Nat) (rest : List (Frame KernelData))
    {guard : Option Value} {o : CFG.Output Value KernelData Reg.count}
    (hacc : Frame.accepts guard o.tag = true)
    (hG : img.func g = some G) (hb : G.blocks k = some body) (hA : o.values = A)
    (hM : o.store = M) :
    Thread.transfer img f b (.call g k guard :: rest) (.returned o) =
      .next ⟨g, k, 0, ⟨A, body, M⟩, rest⟩ := by
  rw [← hA, ← hM]
  exact transfer_return_next img f b g k guard rest o G body hacc hG hb

theorem transfer_trans {b : Nat} {stack : List (Frame KernelData)}
    {R R' : CFG.Transfer Value KernelData Target Target.sig Reg.count}
    {o : Thread.Outcome KernelData}
    (e : Thread.transfer img f b stack R = Thread.transfer img f b stack R')
    (h : Thread.transfer img f b stack R' = o) : Thread.transfer img f b stack R = o :=
  e.trans h

theorem not_of_eq_not {a c : Prop} (h : a = c) (hc : ¬c) : ¬a := h ▸ hc

end Leaves

theorem Value.mk_get_of_width {v : Value} (h : v.width = 64) : (⟨64, v.get 64⟩ : Value) = v := by
  obtain ⟨w, bits⟩ := v
  subst h
  simp only [Value.get, BitVec.setWidth_eq]

theorem width_of_abiShape {v : CFG.Values Value Reg.count} (h : AbiShape v) (i : Nat)
    (hi : i < 16) : (v[i]'(by unfold Reg.count; omega)).width = 64 :=
  h.gpr i hi _

theorem vector_mk_getElem {α : Type} {n : Nat} (xs : Array α) (h : xs.size = n) (i : Nat)
    (hi : i < n) (a : α) (ha : xs[i]? = some a) : (Vector.mk xs h)[i] = a := by
  simp only [Vector.getElem_mk]
  obtain ⟨_, ha⟩ := Array.getElem?_eq_some_iff.mp ha
  exact ha

theorem getElem_of_eq_mk {α : Type} {n : Nat} {w : Vector α n} {xs : Array α} {h : xs.size = n}
    (hw : w = Vector.mk xs h) (i : Nat) (hi : i < n) (a : α) (ha : xs[i]? = some a) :
    w[i] = a := by
  subst hw
  exact vector_mk_getElem xs h i hi a ha

theorem vector_mk_toArray_congr {α : Type} {n : Nat} {l l' : List α} (hl : l = l')
    (h : l.toArray.size = n) (h' : l'.toArray.size = n) :
    Vector.mk l.toArray h = Vector.mk l'.toArray h' := by
  subst hl
  rfl

section Offsets

variable {w : Nat} (x c₁ c₂ c : BitVec w)

theorem add_add_lit (h : c₁ + c₂ = c) : x + c₁ + c₂ = x + c := by
  rw [BitVec.add_assoc, h]

theorem sub_add_lit (h : c₂ - c₁ = c) : x - c₁ + c₂ = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-c₁)]

theorem add_sub_lit (h : c₁ - c₂ = c) : x + c₁ - c₂ = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem sub_sub_lit (h : c₁ + c₂ = c) : x - c₁ - c₂ = x - c := by
  rw [← h, BitVec.sub_sub]

theorem add_lit_neg (h : -c = c₁) : x + c₁ = x - c := by
  rw [← h, BitVec.sub_eq_add_neg]

end Offsets

end LinuxUserProofs.VM.RunSteps
