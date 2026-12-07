import LinuxUserProofs.VM.Engine
import LinuxUserProofs.Lift.Eval

namespace LinuxUserProofs.VM

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser

macro "program_block" functionProof:term "," equation:term : tactic =>
  `(tactic| rw [Thread.blockStep_enter ($functionProof), ($equation)])

macro "program_keep" : tactic => `(tactic| (intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; repeat' (first | rfl | (rcases hi with rfl | hi))))

def RegistersPreserved (registers : List (Fin Reg.count))
    (before after : Values Value Reg.count) : Prop :=
  ∀ i, i ∈ registers → after[i] = before[i]

theorem RegistersPreserved.refl (registers : List (Fin Reg.count))
    (v : Values Value Reg.count) : RegistersPreserved registers v v :=
  fun _ _ => rfl

theorem RegistersPreserved.trans {registers : List (Fin Reg.count)}
    {a b c : Values Value Reg.count}
    (hab : RegistersPreserved registers a b) (hbc : RegistersPreserved registers b c) :
    RegistersPreserved registers a c := fun i hi => (hbc i hi).trans (hab i hi)

theorem RegistersPreserved.mono {registers smaller : List (Fin Reg.count)}
    {a b : Values Value Reg.count} (h : RegistersPreserved registers a b)
    (subset : ∀ i, i ∈ smaller → i ∈ registers) : RegistersPreserved smaller a b :=
  fun i hi => h i (subset i hi)

def RegistersKeptBut (changed : List Nat) (before after : Values Value Reg.count) : Prop :=
  ∀ i : Fin Reg.count, i.val ∉ changed → after[i] = before[i]

theorem RegistersKeptBut.get {changed : List Nat} {before after : Values Value Reg.count}
    (h : RegistersKeptBut changed before after) (i : Nat) (hi : i < Reg.count)
    (hn : i ∉ changed) : after[i] = before[i] :=
  h ⟨i, hi⟩ hn

theorem RegistersPreserved.get {registers : List (Fin Reg.count)}
    {before after : Values Value Reg.count} (h : RegistersPreserved registers before after)
    (i : Nat) (hi : i < Reg.count) (hn : (⟨i, hi⟩ : Fin Reg.count) ∈ registers) :
    after[i] = before[i] :=
  h ⟨i, hi⟩ hn

theorem RegistersKeptBut.preserved {changed : List Nat} {before after : Values Value Reg.count}
    (h : RegistersKeptBut changed before after) {registers : List (Fin Reg.count)}
    (outside : ∀ i, i ∈ registers → i.val ∉ changed) :
    RegistersPreserved registers before after :=
  fun i hi => h i (outside i hi)

macro "program_kept_but" : tactic => `(tactic| (
  rintro ⟨i, hi⟩ hx
  unfold Reg.count at hi
  iterate 55 (rcases i with _ | i; · first | rfl | (simp at hx))
  omega))

theorem ret_call_next {σ : Type} (img : Image σ) (g : Sym) (k : Nat)
    (guard : Option Value) (rest : List (Frame σ))
    (o : Output Value σ Reg.count) (F : Func σ) (body : Body σ)
    (accepts : Frame.accepts guard o.tag = true)
    (function : img.func g = some F) (block : F.blocks k = some body) :
    Thread.ret img (.call g k guard :: rest) o =
      .next ⟨g, k, 0, ⟨o.values, body, o.store⟩, rest⟩ := by
  rewrite [Thread.ret_call_of_accepts accepts, Thread.enter_of_blocks function block]
  rfl

theorem transfer_return_next {σ : Type} (img : Image σ) (f : Sym) (b : Nat)
    (g : Sym) (k : Nat) (guard : Option Value) (rest : List (Frame σ))
    (o : Output Value σ Reg.count) (F : Func σ) (body : Body σ)
    (accepts : Frame.accepts guard o.tag = true)
    (function : img.func g = some F) (block : F.blocks k = some body) :
    Thread.transfer img f b (.call g k guard :: rest) (.returned o) =
      .next ⟨g, k, 0, ⟨o.values, body, o.store⟩, rest⟩ :=
  ret_call_next img g k guard rest o F body accepts function block

macro "program_steps" fp:term "," eqn:term "from" src:term "to" dst:term
    "using" "[" facts:term,* "]" "then" tail:term : tactic =>
  `(tactic| exact StepsN.trans (StepsN.of_blockStep $fp
      (show ($src).blockStep _ = .next ($dst) from by
        program_block $fp, $eqn
        simp only [$[$facts:term],*, LinuxUserProofs.Readable.memStore,
          LinuxUserProofs.Writable.memStore, LinuxUserProofs.Apart.memStore,
          LinuxUserProofs.memLoad_memStore_apart_kernel,
          LinuxUserProofs.memLoad_memStore_kernel]
        all_goals first | assumption | rfl)) $tail)

theorem argsOf_gpr (context : Machine.ThreadContext) (i : Nat) (hi : i < 16) :
    (argsOf context)[i]'(by unfold Reg.count; omega) =
      ⟨64, context.GPR[i]'(by omega)⟩ := by
  rw [argsOf_get]
  simp only [Reg.ofIndex, hi, ↓reduceIte]
  change (⟨64, context.GPR[(BitVec.ofNat 5 i).toNat]⟩ : Value) = _
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 5 by omega)]

theorem argsOf_complete_gpr (entry : SyscallEntry) (value : BitVec 64)
    (i : Nat) (hi : i < 16) :
    (argsOf (entry.complete value))[i]'(by unfold Reg.count; omega) =
      ⟨64, if i = 0 then value else entry.context.GPR[i]'(by omega)⟩ := by
  rw [argsOf_get]
  simp only [Reg.ofIndex, hi, ↓reduceIte]
  change (⟨64, (Vector.set entry.context.GPR 0 value (by decide))[(BitVec.ofNat 5 i).toNat]⟩ : Value) = _
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 5 by omega),
    Vector.getElem_set]
  by_cases h : i = 0
  · subst i; rfl
  · simp only [h, Ne.symm h, ↓reduceIte]

theorem argsOf_complete_preserves_gprs (entry : SyscallEntry) (value : BitVec 64)
    (registers : List (Fin Reg.count))
    (gprs : ∀ i ∈ registers, i.val < 16 ∧ i.val ≠ 0) :
    RegistersPreserved registers (argsOf entry.context) (argsOf (entry.complete value)) := by
  intro i hi
  obtain ⟨bound, nonzero⟩ := gprs i hi
  change (argsOf (entry.complete value))[i.val] = (argsOf entry.context)[i.val]
  rw [argsOf_complete_gpr entry value i.val bound, argsOf_gpr entry.context i.val bound]
  simp only [nonzero, ↓reduceIte]

theorem argsOf_complete_fs (entry : SyscallEntry) (value : BitVec 64) :
    (argsOf (entry.complete value))[53] = (argsOf entry.context)[53] := by
  rw [argsOf_get, argsOf_get]
  rfl

end LinuxUserProofs.VM
