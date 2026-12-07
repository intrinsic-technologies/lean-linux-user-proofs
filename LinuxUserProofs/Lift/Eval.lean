import X86Proofs.Lift.Eval
import X86Proofs.Lift.Rep
import X86Proofs.Lift.Div
import X86Proofs.Lift.Float
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Jmp.Generated.R.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movs.Effect
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Push.Generated.Imm8.Triple
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Program.ReadWrite.String
import LinuxUserProofs.Lift.Exec
import LinuxUserProofs.Step.Models
import LinuxUserProofs.Step.Write
import LinuxUserProofs.Step.Lock
import X86Proofs.Program.ReadWrite.Aligned
import X86Proofs.Instructions.MovSeg.Triple

namespace LinuxUserProofs

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

section Ops

variable {code : CodeMap} {p : BitVec 64} {mem : KernelData}

@[cfg_eval] theorem OpOn.eval_const_kernel (v : Value) (args : Values Value 0) :
    OpOn.eval code (.const v) args mem = some (v, mem) := rfl

@[cfg_eval] theorem OpOn.eval_pure_kernel {n : Nat} (f : Vector Value n → Value)
    (args : Values Value n) : OpOn.eval code (.pure f) args mem = some (f args, mem) := rfl

@[cfg_eval ↓] theorem OpOn.eval_out_kernel (e : KernelState → Effect) (reads : List Reg)
    (o : EffectPart) (args : Values Value reads.length) :
    OpOn.eval code (.out p e reads o) args mem =
      some (o.value (e (Op.state p reads args mem)) (Op.state p reads args mem), mem) := rfl

@[cfg_eval] theorem OpOn.eval_expect_kernel (v : Value) (args : Values Value 1) :
    OpOn.eval code (.expect v) args mem = if args[0] = v then some (⟨1, 0⟩, mem) else none := rfl

@[cfg_eval] theorem OpOn.eval_cut_kernel (args : Values Value 0) :
    OpOn.eval code (.cut p) args mem = none := rfl

@[cfg_eval] theorem dialect_truth_kernel (code : CodeMap) (v : Value) :
    (dialect (σ := KernelData) code).truth v = v.truth := rfl

@[cfg_eval] theorem dialect_accepts_kernel (code : CodeMap) (guard tag : Value) :
    (dialect (σ := KernelData) code).accepts guard tag = decide (guard = tag) := rfl

end Ops

section States

@[cfg_eval] theorem read_stateOf_cons_kernel (r r' : Reg) (v : Value) (es : List (Reg × Value))
    (p : BitVec 64) (mem : KernelData) :
    r.read (stateOf p ((r', v) :: es) mem) =
      if r = r' then r'.read (r'.write v (stateOf p es mem)) else r.read (stateOf p es mem) := by
  simp only [stateOf, List.foldr_cons]
  split
  · subst r'
    rfl
  · exact Reg.read_write_ne ‹_› v _

@[cfg_eval] theorem Reg.read_write_gpr_kernel (r : BitVec 5) (v : Value) (t : KernelState) :
    (Reg.gpr r).read ((Reg.gpr r).write v t) = ⟨64, v.get 64⟩ := by
  simp [Reg.read, Reg.write]

@[cfg_eval] theorem Reg.read_write_flag_kernel (f : StatusFlag) (v : Value) (t : KernelState) :
    (Reg.flag f).read ((Reg.flag f).write v t) = .ofBool v.truth := by
  simp [Reg.read, Reg.write, StatusFlags.ofRFLAGS_store]

@[cfg_eval] theorem Reg.read_write_df_kernel (v : Value) (t : KernelState) :
    Reg.df.read (Reg.df.write v t) = ⟨1, v.get 1⟩ := by
  simp [Reg.read, Reg.write]

@[cfg_eval] theorem Reg.read_write_fsBase_kernel (v : Value) (t : KernelState) :
    Reg.fsBase.read (Reg.fsBase.write v t) = ⟨64, v.get 64⟩ := by
  simp [Reg.read, Reg.write]

@[cfg_eval] theorem Reg.read_write_xmm_kernel (r : BitVec 5) (v : Value) (t : KernelState) :
    (Reg.xmm r).read ((Reg.xmm r).write v t) = ⟨128, v.get 128⟩ := by
  simp [Reg.read, Reg.write]

@[cfg_eval] theorem Reg.read_write_mxcsr_kernel (v : Value) (s : KernelState) :
    Reg.mxcsr.read (Reg.mxcsr.write v s) = ⟨32, v.get 32⟩ := by
  simp [Reg.read, Reg.write]

theorem Op.state_RIP_kernel {p : BitVec 64} (reads : List Reg) {n : Nat} (args : Values Value n)
    (mem : KernelData) : (Op.state p reads args mem).RIP = p :=
  stateOf_RIP _ _ _

theorem Op.state_external_kernel {p : BitVec 64} (reads : List Reg) {n : Nat}
    (args : Values Value n) (mem : KernelData) : (Op.state p reads args mem).external = mem :=
  stateOf_external _ _ _

end States

section Addr

variable (b i : BitVec 4) (sc : BitVec 2) (v8 : BitVec 8) (v : BitVec 32) (t : KernelState)
  (q : BitVec 64)

@[cfg_eval] theorem addr_base_none_kernel :
    (AddrMode.base b .none).addr t q = ((Reg.gpr (b.setWidth 5)).read t).get 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]
  exact BitVec.add_zero _

@[cfg_eval] theorem addr_base_d8_kernel :
    (AddrMode.base b (.d8 v8)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 + v8.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

@[cfg_eval] theorem addr_base_d32_kernel :
    (AddrMode.base b (.d32 v)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 + v.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

@[cfg_eval] theorem addr_sib_none_kernel :
    (AddrMode.sib b none sc .none).addr t q = ((Reg.gpr (b.setWidth 5)).read t).get 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]
  exact BitVec.add_zero _

@[cfg_eval] theorem addr_sib_d8_kernel :
    (AddrMode.sib b none sc (.d8 v8)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 + v8.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

@[cfg_eval] theorem addr_sib_d32_kernel :
    (AddrMode.sib b none sc (.d32 v)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 + v.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

@[cfg_eval] theorem addr_index_none_kernel :
    (AddrMode.sib b (some i) sc .none).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 +
        (((Reg.gpr (i.setWidth 5)).read t).get 64 <<< sc.toNat) := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]
  exact BitVec.add_zero _

@[cfg_eval] theorem addr_index_d8_kernel :
    (AddrMode.sib b (some i) sc (.d8 v8)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 +
        (((Reg.gpr (i.setWidth 5)).read t).get 64 <<< sc.toNat) + v8.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

@[cfg_eval] theorem addr_index_d32_kernel :
    (AddrMode.sib b (some i) sc (.d32 v)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 +
        (((Reg.gpr (i.setWidth 5)).read t).get 64 <<< sc.toNat) + v.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

@[cfg_eval] theorem addr_rip_kernel : (AddrMode.rip v).addr t q = q + v.signExtend 64 := by
  rw [AddrMode.addr]

@[cfg_eval] theorem addr_abs_none_kernel :
    (AddrMode.abs none sc v).addr t q = v.signExtend 64 := by
  rw [AddrMode.addr]

@[cfg_eval] theorem addr_abs_some_kernel :
    (AddrMode.abs (some i) sc v).addr t q =
      (((Reg.gpr (i.setWidth 5)).read t).get 64 <<< sc.toNat) + v.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get]

end Addr

def Readable (mem : KernelData) (a : BitVec 64) (len : Nat) : Prop :=
  a.toNat + len ≤ Memory.userLimit ∧ Accessible .Memory_Read mem a len

def Apart (mem : KernelData) (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Prop :=
  ∀ i < n, ∀ j < m, ∀ cell, Memory.location (Memory.space mem) (a + BitVec.ofNat 64 i).toNat =
    some cell → Memory.location (Memory.space mem) (b + BitVec.ofNat 64 j).toNat ≠ some cell

theorem Apart.symm {mem : KernelData} {a b : BitVec 64} {n m : Nat} (h : Apart mem a n b m) :
    Apart mem b m a n := fun j hj i hi cell hb ha => h i hi j hj cell ha hb

theorem Apart.of_space {m₀ m : KernelData}
    (hs : Memory.space m = Memory.space m₀)
    {a b : BitVec 64} {n k : Nat} (h : Apart m₀ a n b k) : Apart m a n b k := by
  intro i hi j hj cell left right
  rw [hs] at left right
  exact h i hi j hj cell left right

def Writable (code : CodeMap) (mem : KernelData) (a : BitVec 64) (len : Nat) : Prop :=
  a.toNat + len ≤ Memory.userLimit ∧ Accessible .Memory_Write mem a len ∧
    ∀ x ∈ code, Apart mem x.1 1 a len

noncomputable instance (mem : KernelData) (a : BitVec 64) (len : Nat) :
    Decidable (Readable mem a len) :=
  Classical.propDecidable _

noncomputable instance (code : CodeMap) (mem : KernelData) (a : BitVec 64) (len : Nat) :
    Decidable (Writable code mem a len) :=
  Classical.propDecidable _

def Injective (mem : KernelData) (S : Nat → Prop) : Prop :=
  ∀ x y, S x → S y → x ≠ y → ∀ cell, Memory.location (Memory.space mem) x = some cell →
    Memory.location (Memory.space mem) y ≠ some cell

theorem memStore_kernel_eq (mem : KernelData) (a : BitVec 64) {n : Nat} (v : BitVec n) :
    ∃ backing, memStore mem a v = { mem with backing := backing } :=
  memStore_grows mem a v

@[simp] theorem space_memStore (mem : KernelData) (a : BitVec 64) {n : Nat} (v : BitVec n) :
    Memory.space (memStore mem a v) = Memory.space mem := by
  obtain ⟨backing, h⟩ := memStore_kernel_eq mem a v
  rw [h]
  rfl

theorem nextPage_memStore (mem : KernelData) (a : BitVec 64) {n : Nat} (v : BitVec n) :
    (memStore mem a v).backing.nextPage = mem.backing.nextPage := by
  unfold memStore
  generalize List.range (n / 8) = l
  induction l generalizing mem with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    show (Machine.Platform.writeByte mem _ _).backing.nextPage = _
    rw [Memory.writeByte_eq]
    simp only [Memory.writeByte]
    split <;> rfl

theorem Accessible.memStore {access : X86.Helpers.Memory_Access_Type} {mem : KernelData}
    {a : BitVec 64} {len : Nat} (h : Accessible access mem a len) (b : BitVec 64) {n : Nat}
    (v : BitVec n) : Accessible access (_root_.X86Proofs.memStore mem b v) a len := by
  intro i hi
  rw [space_memStore]
  exact h i hi

theorem Readable.memStore {mem : KernelData} {a : BitVec 64} {len : Nat} (h : Readable mem a len)
    (b : BitVec 64) {n : Nat} (v : BitVec n) :
    Readable (_root_.X86Proofs.memStore mem b v) a len :=
  ⟨h.1, h.2.memStore b v⟩

theorem Apart.memStore {mem : KernelData} {a b : BitVec 64} {n m : Nat} (h : Apart mem a n b m)
    (c : BitVec 64) {k : Nat} (v : BitVec k) :
    Apart (_root_.X86Proofs.memStore mem c v) a n b m := by
  unfold Apart
  rw [space_memStore]
  exact h

theorem Writable.memStore {code : CodeMap} {mem : KernelData} {a : BitVec 64} {len : Nat}
    (h : Writable code mem a len) (b : BitVec 64) {n : Nat} (v : BitVec n) :
    Writable code (_root_.X86Proofs.memStore mem b v) a len :=
  ⟨h.1, h.2.1.memStore b v, fun x hx => (h.2.2 x hx).memStore b v⟩

theorem Injective.memStore {mem : KernelData} {S : Nat → Prop} (h : Injective mem S)
    (b : BitVec 64) {n : Nat} (v : BitVec n) :
    Injective (_root_.X86Proofs.memStore mem b v) S := by
  unfold Injective
  rw [space_memStore]
  exact h

theorem Writable.readable {code : CodeMap} {mem : KernelData} {a : BitVec 64} {len : Nat}
    (h : Writable code mem a len) (hr : ∀ i < len, ∀ mapping,
      (Memory.space mem).mappingAt? (a.toNat + i) = some mapping →
        mapping.pagePermissions.allows .read = true) : Readable mem a len := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨mapping, hm, -⟩ := h.2.1 i hi
  exact ⟨mapping, hm, hr i hi mapping hm⟩

theorem toNat_add_ofNat {a : BitVec 64} {i n : Nat} (hlow : a.toNat + n ≤ Memory.userLimit)
    (hi : i < n) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold Memory.userLimit at hlow
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem Readable.sub {mem : KernelData} {a : BitVec 64} {n : Nat} (h : Readable mem a n)
    {b : BitVec 64} {k : Nat} (hb : a.toNat ≤ b.toNat) (hk : b.toNat + k ≤ a.toNat + n) :
    Readable mem b k :=
  ⟨by have := h.1; omega, fun i hi => by
    obtain ⟨mp, hm, ha⟩ := h.2 (b.toNat - a.toNat + i) (by omega)
    exact ⟨mp, by rw [show b.toNat + i = a.toNat + (b.toNat - a.toNat + i) by omega]; exact hm,
      ha⟩⟩

theorem Apart.sub {mem : KernelData} {x a : BitVec 64} {m n : Nat} (h : Apart mem x m a n)
    (hlow : a.toNat + n ≤ Memory.userLimit) {b : BitVec 64} {k : Nat} (hb : a.toNat ≤ b.toNat)
    (hk : b.toNat + k ≤ a.toNat + n) : Apart mem x m b k := by
  intro i hi j hj cell hcell
  have e1 : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := toNat_add_ofNat (by omega) hj
  have e2 : (a + BitVec.ofNat 64 (b.toNat - a.toNat + j)).toNat = b.toNat + j := by
    rw [toNat_add_ofNat hlow (by omega)]; omega
  rw [e1, ← e2]
  exact h i hi _ (by omega) cell hcell

theorem Writable.sub {code : CodeMap} {mem : KernelData} {a : BitVec 64} {n : Nat}
    (h : Writable code mem a n) {b : BitVec 64} {k : Nat} (hb : a.toNat ≤ b.toNat)
    (hk : b.toNat + k ≤ a.toNat + n) : Writable code mem b k :=
  ⟨by have := h.1; omega, fun i hi => by
    obtain ⟨mp, hm, ha⟩ := h.2.1 (b.toNat - a.toNat + i) (by omega)
    exact ⟨mp, by rw [show b.toNat + i = a.toNat + (b.toNat - a.toNat + i) by omega]; exact hm,
      ha⟩, fun x hx => (h.2.2 x hx).sub h.1 hb hk⟩

theorem Injective.apart {mem : KernelData} {S : Nat → Prop} (h : Injective mem S)
    {a b : BitVec 64} {n m : Nat} (hlow : a.toNat + n ≤ Memory.userLimit)
    (hlowb : b.toNat + m ≤ Memory.userLimit) (ha : ∀ i < n, S (a.toNat + i))
    (hb : ∀ j < m, S (b.toNat + j)) (hap : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) :
    Apart mem a n b m := by
  intro i hi j hj cell hcell
  have hai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold Memory.userLimit at hlow
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbj : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold Memory.userLimit at hlowb
    rw [Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hai] at hcell
  rw [hbj]
  exact h _ _ (ha i hi) (hb j hj) (by omega) cell hcell

theorem memByte_kernel (mem : KernelData) (x : BitVec 64) (hx : x.toNat < Memory.userLimit) :
    memByte mem x = Memory.byte (Memory.space mem) mem.backing x.toNat := by
  unfold memByte
  rw [Memory.physicalRead_of_lt _ _ (by unfold Memory.userLimit at hx; exact hx),
    Memory.readByte_eq]
  rfl

theorem memByte_memStore_apart_kernel (mem : KernelData) {a b : BitVec 64} {m : Nat}
    (v : BitVec m) (hb : a.toNat < Memory.userLimit) (hap : Apart mem a 1 b (m / 8)) :
    memByte (_root_.X86Proofs.memStore mem b v) a = memByte mem a := by
  rw [memByte_kernel _ _ hb, memByte_kernel _ _ hb, space_memStore]
  unfold Memory.byte
  cases hloc : Memory.location (Memory.space mem) a.toNat with
  | none => rfl
  | some place =>
    obtain ⟨page, offset⟩ := place
    have hin : offset < BackingStore.pageSize := Memory.location_offset _ _ _ _ hloc
    have hcell := memStore_cellByte mem b v (⟨page, ⟨offset, hin⟩⟩ : BackingStore.PageId ×
      Fin BackingStore.pageSize) (by
        rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
        exact hap 0 (by omega) j hj (page, offset) (by simpa using hloc) hx)
    simp only [MemoryLayout.cellByte, Option.some.injEq] at hcell
    exact hcell

theorem memLoad_memStore_apart_kernel (mem : KernelData) {a b : BitVec 64} {n m : Nat}
    (v : BitVec m) (hlow : a.toNat + n / 8 ≤ Memory.userLimit) (hap : Apart mem a (n / 8) b (m / 8)) :
    memLoad (_root_.X86Proofs.memStore mem b v) a n = memLoad mem a n := by
  apply memLoad_congr
  intro i hi
  have hai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold Memory.userLimit at hlow
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine memByte_memStore_apart_kernel mem v (by rw [hai]; omega) fun i' hi' j hj cell hcell => ?_
  have : i' = 0 := by omega
  subst this
  exact hap i hi j hj cell (by simpa using hcell)

theorem memLoad_memStore_kernel (code : CodeMap) (mem : KernelData) (a : BitVec 64) {n : Nat}
    (hn : n % 8 = 0) (h128 : n ≤ 128) (v : BitVec n) (hw : Writable code mem a (n / 8)) :
    memLoad (_root_.X86Proofs.memStore mem a v) a n = v :=
  letI : Bindings := Profile.bindings 0
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := true)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel 0 true
  letI := dataModel 0 true
  memLoad_memStore_of_accessible mem a hn h128 v hw.2.1 hw.1

section Guards

variable {code : CodeMap} {p : BitVec 64} {mem : KernelData} {e : KernelState → Effect}
  {R : List Reg} {args : Values Value R.length}

theorem writesOk_noMem {cs : List Component} (h : ∀ c ∈ cs, c.isMem = false) :
    WriteGuard.WritesOk code cs mem :=
  WriteGuard.writesOk_of_noMem code cs mem fun c hc x hx => by
    have := h c hc
    cases c <;> simp_all [Component.isMem, Component.Covers]

theorem noMem_of_filter {cs : List Component} (h : cs.filter Component.isMem = []) :
    ∀ c ∈ cs, c.isMem = false := by
  intro c hc
  cases hm : c.isMem
  · rfl
  · have : c ∈ cs.filter Component.isMem := List.mem_filter.mpr ⟨hc, hm⟩
    rw [h] at this
    exact absurd this List.not_mem_nil

theorem external_noMem {t : KernelState} (h : ∀ c ∈ (e t).components, c.isMem = false) :
    (applyWrites t (e t).writes).external = t.external :=
  applyWrites_external_of_noMem _ t fun w hw =>
    h _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩))

@[cfg_eval] theorem exec_rip_kernel (hmem' : ∀ t, (e t).components.filter Component.isMem = []) :
    OpOn.eval code (.exec p (fun s => s.RIP = p) e R) args mem = some (⟨1, 0⟩, mem) := by
  have hmem := fun t => noMem_of_filter (hmem' t)
  have hg : Guard code (fun s => s.RIP = p) e (Op.state p R args mem) mem :=
    ⟨Op.state_RIP_kernel R args mem, writesOk_noMem (hmem _)⟩
  simp only [OpOn.eval, hg, ↓reduceIte, external_noMem (hmem _), Op.state_external_kernel]

theorem forAllInputs_dataLoadPre {addr : KernelState → BitVec 64} {len : Nat} {s : KernelState}
    (hrip : s.RIP = p) :
    ForAllInputs (DataLoadPre p addr len) s ↔ Readable s.external (addr s) len := by
  unfold ForAllInputs
  constructor
  · intro h
    obtain ⟨-, ⟨hlow, hacc⟩⟩ := h 0 true
    exact ⟨hlow, hacc⟩
  · intro h tsc pfp
    exact @DataLoadPre.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) p addr len s hrip
      (@DataReadable.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) s (addr s) len h.1 h.2)

theorem forAllInputs_dataStorePre {addr : KernelState → BitVec 64} {len : Nat} {s : KernelState}
    (hrip : s.RIP = p) :
    ForAllInputs (DataStorePre p addr len) s ↔
      (addr s).toNat + len ≤ Memory.userLimit ∧ Accessible .Memory_Write s.external (addr s) len := by
  unfold ForAllInputs
  constructor
  · intro h
    obtain ⟨-, ⟨hlow, hacc, -⟩⟩ := h 0 true
    exact ⟨hlow, hacc⟩
  · intro h tsc pfp
    exact @DataStorePre.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) p addr len s hrip
      (@DataWritable.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) s (addr s) len h.1 h.2 trivial)

theorem forAllInputs_dataRetPre {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (DataRetPre p) s ↔ Readable s.external (stackPtr s) 8 ∧
      (memLoad s.external (stackPtr s) 64).toNat < Memory.userLimit := by
  unfold ForAllInputs
  constructor
  · intro h
    obtain ⟨⟨-, ⟨hlow, hacc⟩⟩, hlt⟩ := h 0 true
    exact ⟨⟨hlow, hacc⟩, hlt⟩
  · intro h tsc pfp
    exact ⟨@DataLoadPre.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) p stackPtr 8 s hrip
      (@DataReadable.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) s (stackPtr s) 8 h.1.1 h.1.2), h.2⟩

theorem writesOk_store_iff {cs : List Component} {a : BitVec 64} {len : Nat}
    (h : cs.filter Component.isMem = [.mem a len]) :
    WriteGuard.WritesOk code cs mem ↔ ∀ x ∈ code, Apart mem x.1 1 a len := by
  have hin : Component.mem a len ∈ cs := (List.mem_filter.mp (h ▸ List.mem_singleton_self _)).1
  have hc : ∀ c ∈ cs, ∀ x, c.Covers x → c = .mem a len := by
    intro c hc x hx
    have hm : c.isMem = true := by cases c <;> simp_all [Component.isMem, Component.Covers]
    have : c ∈ cs.filter Component.isMem := List.mem_filter.mpr ⟨hc, hm⟩
    rw [h] at this
    exact List.mem_singleton.mp this
  constructor
  · intro hw x hx i hi j hj cell hcell hcell'
    have : i = 0 := by omega
    subst this
    refine hw x hx (cell.1, ⟨cell.2, ?_⟩) ⟨x.1, rfl, by simpa using hcell⟩ _ hin
      ⟨a + BitVec.ofNat 64 j, ⟨j, hj, rfl⟩, hcell'⟩
    exact Memory.location_offset _ _ _ _ hcell
  · rintro hap x hx cell ⟨y, rfl, hy⟩ c hc' ⟨z, hz, hz'⟩
    obtain rfl := hc c hc' z hz
    obtain ⟨j, hj, rfl⟩ := hz
    exact hap x hx 0 (by omega) j hj (cell.1, cell.2.val) (by simpa using hy) hz'

section Exec

@[cfg_eval ↓] theorem exec_load_kernel {addr : KernelState → BitVec 64} {len : Nat}
    (hmem' : ∀ t, (e t).components.filter Component.isMem = []) :
    OpOn.eval code (.exec p (ForAllInputs (DataLoadPre p addr len)) e R) args mem =
      if Readable mem (addr (Op.state p R args mem)) len then some (⟨1, 0⟩, mem) else none := by
  have hmem := fun t => noMem_of_filter (hmem' t)
  have hg : Guard code (ForAllInputs (DataLoadPre p addr len)) e (Op.state p R args mem) mem ↔
      Readable mem (addr (Op.state p R args mem)) len := by
    rw [Guard, forAllInputs_dataLoadPre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel]
    exact and_iff_left (writesOk_noMem (hmem _))
  by_cases h : Readable mem (addr (Op.state p R args mem)) len
  · simp only [OpOn.eval, hg.mpr h, h, ↓reduceIte, external_noMem (hmem _),
      Op.state_external_kernel]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

@[cfg_eval ↓] theorem exec_pop_kernel (hmem : ∀ t, (e t).components.filter Component.isMem = []) :
    OpOn.eval code (.exec p (ForAllInputs (DataPopPre p)) e R) args mem =
      if Readable mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64) 8 then
        some (⟨1, 0⟩, mem)
      else none := by
  rw [exec_load_kernel hmem, stackPtr_get]

@[cfg_eval ↓] theorem exec_ret_kernel (hmem' : ∀ t, (e t).components.filter Component.isMem = []) :
    OpOn.eval code (.exec p (ForAllInputs (DataRetPre p)) e R) args mem =
      if Readable mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64) 8 ∧
          (memLoad mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64) 64).toNat <
            Memory.userLimit then
        some (⟨1, 0⟩, mem)
      else none := by
  rw [← stackPtr_get]
  have hmem := fun t => noMem_of_filter (hmem' t)
  have hg : Guard code (ForAllInputs (DataRetPre p)) e (Op.state p R args mem) mem ↔
      Readable mem (stackPtr (Op.state p R args mem)) 8 ∧
        (memLoad mem (stackPtr (Op.state p R args mem)) 64).toNat < Memory.userLimit := by
    rw [Guard, forAllInputs_dataRetPre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel]
    exact and_iff_left (writesOk_noMem (hmem _))
  by_cases h : Readable mem (stackPtr (Op.state p R args mem)) 8 ∧
      (memLoad mem (stackPtr (Op.state p R args mem)) 64).toNat < Memory.userLimit
  · simp only [OpOn.eval, hg.mpr h, h.1, h.2, and_self, ↓reduceIte, external_noMem (hmem _),
      Op.state_external_kernel]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

@[cfg_eval ↓ low] theorem exec_store_kernel {addr : KernelState → BitVec 64} {len : Nat}
    (hmem : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpOn.eval code (.exec p (ForAllInputs (DataStorePre p addr len)) e R) args mem =
      if Writable code mem (addr (Op.state p R args mem)) len then
        some (⟨1, 0⟩, (applyWrites (Op.state p R args mem)
          (e (Op.state p R args mem)).writes).external)
      else none := by
  have hg : Guard code (ForAllInputs (DataStorePre p addr len)) e (Op.state p R args mem) mem ↔
      Writable code mem (addr (Op.state p R args mem)) len := by
    rw [Guard, forAllInputs_dataStorePre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel, writesOk_store_iff (hmem _), Writable, and_assoc]
  by_cases h : Writable code mem (addr (Op.state p R args mem)) len
  · simp only [OpOn.eval, hg.mpr h, h, ↓reduceIte]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

theorem applyWrites_pushEffect_external_on {σ : Type} [PhysicalMemory σ]
    (rip v : X86.State σ → BitVec 64) (t : X86.State σ) :
    (applyWrites t (pushEffect rip v t).writes).external =
      memStore t.external (pushAddr t) (v t) := by
  simp [pushEffect, applyWrites_cons, applyWrites_nil, Write.apply_mk, Operand.write]

@[cfg_eval ↓] theorem exec_push_kernel {rip v : KernelState → BitVec 64} :
    OpOn.eval code (.exec p (ForAllInputs (DataPushPre p)) (pushEffect rip v) R) args mem =
      if Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8)
          (v (Op.state p R args mem)))
      else none := by
  rw [exec_store_kernel fun t => by simp only [pushEffect_components]; rfl,
    applyWrites_pushEffect_external_on, Op.state_external_kernel, pushAddr, stackPtr_get]

theorem applyWrites_storeEffect_external_on {σ : Type} [PhysicalMemory σ] (p : BitVec 64)
    (len : Nat) {n : Nat} (addr : X86.State σ → BitVec 64) (v : X86.State σ → BitVec n)
    (t : X86.State σ) :
    (applyWrites t (storeEffect p len addr v t).writes).external =
      memStore t.external (addr t) (v t) := by
  simp [storeEffect, applyWrites_cons, applyWrites_nil, Write.apply_mk, Operand.write]

@[cfg_eval ↓] theorem exec_storeEffect_kernel {len : Nat} {n : Nat}
    {addr : KernelState → BitVec 64} {v : KernelState → BitVec n} :
    OpOn.eval code (.exec p (ForAllInputs (DataStorePre p addr (n / 8)))
        (storeEffect p len addr v) R) args mem =
      if Writable code mem (addr (Op.state p R args mem)) (n / 8) then
        some (⟨1, 0⟩, memStore mem (addr (Op.state p R args mem)) (v (Op.state p R args mem)))
      else none := by
  rw [exec_store_kernel fun t => by simp only [storeEffect_components]; rfl,
    applyWrites_storeEffect_external_on, Op.state_external_kernel]

@[cfg_eval ↓] theorem movM8R8Effect_exec_kernel (len : Nat) (src : BitVec 5) (am : AddrMode) :
    OpOn.eval code (.exec p (ForAllInputs (DataStorePre p
        (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1)) (movM8R8Effect p len src am) R) args mem =
      if Writable code mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 len)) 1 then
        some (⟨1, 0⟩, memStore mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 len))
          ((Operand.reg src : Operand 8).read (Op.state p R args mem)))
      else none :=
  exec_storeEffect_kernel (n := 8)

@[cfg_eval ↓] theorem movM8Imm8Effect_exec_kernel (am : AddrMode) (imm : BitVec 8) (L : Nat)
    (hL : 3 + am.tail.length = L) :
    OpOn.eval code (.exec p (ForAllInputs (DataStorePre p
        (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1)) (movM8Imm8Effect p am imm) R) args mem =
      if Writable code mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, memStore mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) imm)
      else none := by
  subst hL
  exact exec_storeEffect_kernel (n := 8)

@[cfg_eval ↓] theorem movM64R64Effect_exec_kernel (src : BitVec 5) (am : AddrMode) (L : Nat)
    (hL : 3 + am.tail.length = L) :
    OpOn.eval code (.exec p (ForAllInputs (DataStorePre p
        (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8)) (movM64R64Effect p src am) R) args mem =
      if Writable code mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, memStore mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L))
          ((Operand.reg src : Operand 64).read (Op.state p R args mem)))
      else none := by
  subst hL
  exact exec_storeEffect_kernel (n := 64)

@[cfg_eval ↓] theorem movM32R32LowEffect_exec_kernel (src : BitVec 5) (am : AddrMode) (L : Nat)
    (hL : 2 + am.tail.length = L) :
    OpOn.eval code (.exec p (ForAllInputs (DataStorePre p
        (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4)) (movM32R32LowEffect p src am) R) args mem =
      if Writable code mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, memStore mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L))
          ((Operand.reg src : Operand 32).read (Op.state p R args mem)))
      else none := by
  subst hL
  exact exec_storeEffect_kernel (n := 32)

@[cfg_eval ↓] theorem pushR64Effect_exec_kernel (len : Nat) (src : BitVec 5) :
    OpOn.eval code (.exec p (ForAllInputs (DataPushPre p)) (pushR64Effect p len src) R) args mem =
      if Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8)
          ((Operand.reg src : Operand 64).read (Op.state p R args mem)))
      else none :=
  exec_push_kernel

@[cfg_eval ↓] theorem pushImm8Effect_exec_kernel (len : Nat) (imm : BitVec 8) :
    OpOn.eval code (.exec p (ForAllInputs (DataPushPre p)) (pushImm8Effect p len imm) R) args mem =
      if Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8)
          (imm.signExtend 64))
      else none :=
  exec_push_kernel

@[cfg_eval ↓] theorem callEffect_exec_kernel (target : KernelState → BitVec 64) (ret : BitVec 64) :
    OpOn.eval code (.exec p (ForAllInputs (DataPushPre p)) (callEffect target ret) R) args mem =
      if Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) ret)
      else none :=
  exec_push_kernel

theorem forAllInputs_rip {s : KernelState} : ForAllInputs (fun s => s.RIP = p) s ↔ s.RIP = p :=
  ⟨fun h => h 0 true, fun h _ _ => h⟩

@[cfg_eval] theorem exec_rip_inputs_kernel
    (hmem' : ∀ t, (e t).components.filter Component.isMem = []) :
    OpOn.eval code (.exec p (ForAllInputs (fun s => s.RIP = p)) e R) args mem =
      some (⟨1, 0⟩, mem) := by
  have hmem := fun t => noMem_of_filter (hmem' t)
  have hg : Guard code (ForAllInputs (fun s => s.RIP = p)) e (Op.state p R args mem) mem :=
    ⟨forAllInputs_rip.mpr (Op.state_RIP_kernel R args mem), writesOk_noMem (hmem _)⟩
  simp only [OpOn.eval, hg, ↓reduceIte, external_noMem (hmem _), Op.state_external_kernel]

theorem forAllInputs_dataJmpRegPre {r : BitVec 5} {s : KernelState} :
    ForAllInputs (DataJmpRegPre p r) s ↔
      s.RIP = p ∧ ((Operand.reg r : Operand 64).read s).toNat < Memory.userLimit :=
  ⟨fun h => h 0 true, fun h _ _ => h⟩

@[cfg_eval] theorem exec_jmpReg_kernel {r : BitVec 5}
    (hmem' : ∀ t, (e t).components.filter Component.isMem = []) :
    OpOn.eval code (.exec p (ForAllInputs (DataJmpRegPre p r)) e R) args mem =
      if ((Operand.reg r : Operand 64).read (Op.state p R args mem)).toNat < Memory.userLimit then
        some (⟨1, 0⟩, mem)
      else none := by
  have hmem := fun t => noMem_of_filter (hmem' t)
  have hg : Guard code (ForAllInputs (DataJmpRegPre p r)) e (Op.state p R args mem) mem ↔
      ((Operand.reg r : Operand 64).read (Op.state p R args mem)).toNat < Memory.userLimit := by
    rw [Guard, forAllInputs_dataJmpRegPre]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨Op.state_RIP_kernel R args mem, h⟩, writesOk_noMem (hmem _)⟩⟩
  by_cases h : ((Operand.reg r : Operand 64).read (Op.state p R args mem)).toNat < Memory.userLimit
  · simp only [OpOn.eval, hg.mpr h, h, ↓reduceIte, external_noMem (hmem _),
      Op.state_external_kernel]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

theorem forAllInputs_dataCallPre {target : KernelState → BitVec 64} {s : KernelState}
    (hrip : s.RIP = p) :
    ForAllInputs (DataCallPre p target) s ↔
      ((pushAddr s).toNat + 8 ≤ Memory.userLimit ∧
        Accessible .Memory_Write s.external (pushAddr s) 8) ∧
      (target s).toNat < Memory.userLimit := by
  constructor
  · intro h
    obtain ⟨⟨-, ⟨hlow, hacc, -⟩⟩, ht⟩ := h 0 true
    exact ⟨⟨hlow, hacc⟩, ht⟩
  · intro h tsc pfp
    exact ⟨(forAllInputs_dataStorePre (addr := pushAddr) (len := 8) hrip).mpr h.1 tsc pfp, h.2⟩

theorem guard_push_iff {pre : KernelState → Prop} {target v : KernelState → BitVec 64}
    {t : KernelState} {q : Prop}
    (hpre : pre t ↔ ((pushAddr t).toNat + 8 ≤ Memory.userLimit ∧
      Accessible .Memory_Write t.external (pushAddr t) 8) ∧ q) :
    Guard code pre (pushEffect target v) t t.external ↔
      Writable code t.external (pushAddr t) 8 ∧ q := by
  rw [Guard, hpre, writesOk_store_iff (by simp only [pushEffect_components]; rfl), Writable]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, h2, h4⟩, h3⟩,
    fun ⟨⟨h1, h2, h4⟩, h3⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

theorem forAllInputs_dataPushMemPre {am : AddrMode} {len : Nat} {s : KernelState}
    (hrip : s.RIP = p) :
    ForAllInputs (DataPushMemPre p len am) s ↔
      ((pushAddr s).toNat + 8 ≤ Memory.userLimit ∧
        Accessible .Memory_Write s.external (pushAddr s) 8) ∧
      Readable s.external (am.addr s (p + BitVec.ofNat 64 len)) 8 := by
  constructor
  · intro h
    obtain ⟨⟨-, ⟨hlow, hacc, -⟩⟩, ⟨hlow', hacc'⟩⟩ := h 0 true
    exact ⟨⟨hlow, hacc⟩, hlow', hacc'⟩
  · intro h tsc pfp
    exact ⟨(forAllInputs_dataStorePre (addr := pushAddr) (len := 8) hrip).mpr h.1 tsc pfp,
      @DataReadable.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) s _ 8 h.2.1 h.2.2⟩

@[cfg_eval ↓] theorem exec_pushMem_kernel (len : Nat) (am : AddrMode) :
    OpOn.eval code (.exec p (ForAllInputs (DataPushMemPre p len am)) (pushM64Effect p len am) R)
        args mem =
      if Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
          Readable mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 len)) 8 then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8)
          (memLoad mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 len)) 64))
      else none := by
  have hg := guard_push_iff (code := code) (target := fun _ => p + BitVec.ofNat 64 len)
    (v := fun s => (Operand.mem (am.addr s (p + BitVec.ofNat 64 len)) : Operand 64).read s)
    (forAllInputs_dataPushMemPre (len := len) (am := am)
      (Op.state_RIP_kernel (p := p) R args (n := R.length) mem))
  rw [Op.state_external_kernel, pushAddr, stackPtr_get] at hg
  simp only [Operand.read_mem_external] at hg
  simp only [pushM64Effect, OpOn.eval, propext hg, applyWrites_pushEffect_external_on,
    Operand.read_mem_external, Op.state_external_kernel, pushAddr, stackPtr_get]

@[cfg_eval] theorem exec_callReg_kernel (target : KernelState → BitVec 64) (ret : BitVec 64) :
    OpOn.eval code (.exec p (ForAllInputs (DataCallPre p target)) (callEffect target ret) R) args
        mem =
      if Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
          (target (Op.state p R args mem)).toNat < Memory.userLimit then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) ret)
      else none := by
  have hg := guard_push_iff (code := code) (target := target) (v := fun _ => ret)
    (forAllInputs_dataCallPre (p := p) (target := target)
      (Op.state_RIP_kernel (p := p) R args (n := R.length) mem))
  rw [Op.state_external_kernel, pushAddr, stackPtr_get] at hg
  by_cases h : Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
      (target (Op.state p R args mem)).toNat < Memory.userLimit
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte, applyWrites_pushEffect_external_on,
      Op.state_external_kernel, pushAddr, stackPtr_get]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

theorem forAllInputs_dataCallMemPre {am : AddrMode} {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (DataCallMemPre p am) s ↔
      (((pushAddr s).toNat + 8 ≤ Memory.userLimit ∧
        Accessible .Memory_Write s.external (pushAddr s) 8) ∧
      (callMemPtr p am s).toNat < Memory.userLimit) ∧
      Readable s.external (am.addr s (p + BitVec.ofNat 64 (callMemLen am))) 8 := by
  constructor
  · intro h
    obtain ⟨⟨⟨-, ⟨hlow, hacc, -⟩⟩, ht⟩, ⟨hlow', hacc'⟩⟩ := h 0 true
    exact ⟨⟨⟨hlow, hacc⟩, ht⟩, hlow', hacc'⟩
  · intro h tsc pfp
    exact ⟨(forAllInputs_dataCallPre hrip).mpr h.1 tsc pfp,
      @DataReadable.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) s _ 8 h.2.1 h.2.2⟩

theorem exec_callMem_kernel_ptr (am : AddrMode) :
    OpOn.eval code (.exec p (ForAllInputs (DataCallMemPre p am))
        (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) R) args mem =
      if (Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
            (callMemPtr p am (Op.state p R args mem)).toNat < Memory.userLimit) ∧
          Readable mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (callMemLen am)))
            8 then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8)
          (p + BitVec.ofNat 64 (callMemLen am)))
      else none := by
  have hr := forAllInputs_dataCallMemPre (p := p) (am := am)
    (Op.state_RIP_kernel (p := p) R args (n := R.length) mem)
  rw [Op.state_external_kernel, pushAddr, stackPtr_get] at hr
  have hg : Guard code (ForAllInputs (DataCallMemPre p am))
      (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am)))
      (Op.state p R args mem) mem ↔
      (Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
            (callMemPtr p am (Op.state p R args mem)).toNat < Memory.userLimit) ∧
          Readable mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (callMemLen am)))
            8 := by
    rw [Guard, hr, writesOk_store_iff (by simp only [pushEffect_components]; rfl),
      pushAddr, stackPtr_get, Writable]
    exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩ => ⟨⟨⟨h1, h2, h4⟩, h3⟩, h5⟩,
      fun ⟨⟨⟨h1, h2, h4⟩, h3⟩, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩⟩
  by_cases h : (Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
            (callMemPtr p am (Op.state p R args mem)).toNat < Memory.userLimit) ∧
          Readable mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (callMemLen am))) 8
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte, applyWrites_pushEffect_external_on,
      Op.state_external_kernel, pushAddr, stackPtr_get]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

@[cfg_eval ↓] theorem exec_callMem_kernel (am : AddrMode) :
    OpOn.eval code (.exec p (ForAllInputs (DataCallMemPre p am))
        (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) R) args mem =
      if (Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
            (memLoad mem (am.addr (Op.state p R args mem)
              (p + BitVec.ofNat 64 (2 + am.tail.length))) 64).toNat < Memory.userLimit) ∧
          Readable mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (2 + am.tail.length)))
            8 then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8)
          (p + BitVec.ofNat 64 (2 + am.tail.length)))
      else none := by
  rw [exec_callMem_kernel_ptr]
  simp only [callMemPtr, callMemLen, Operand.read_mem_external, Op.state_external_kernel]

theorem forAllInputs_dataCallMemRexPre {am : AddrMode} {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (DataCallMemRexPre p am) s ↔
      (((pushAddr s).toNat + 8 ≤ Memory.userLimit ∧
        Accessible .Memory_Write s.external (pushAddr s) 8) ∧
      (callMemRexPtr p am s).toNat < Memory.userLimit) ∧
      Readable s.external (am.addr s (p + BitVec.ofNat 64 (callMemRexLen am))) 8 := by
  constructor
  · intro h
    obtain ⟨⟨⟨-, ⟨hlow, hacc, -⟩⟩, ht⟩, ⟨hlow', hacc'⟩⟩ := h 0 true
    exact ⟨⟨⟨hlow, hacc⟩, ht⟩, hlow', hacc'⟩
  · intro h tsc pfp
    exact ⟨(forAllInputs_dataCallPre hrip).mpr h.1 tsc pfp,
      @DataReadable.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) s _ 8 h.2.1 h.2.2⟩

theorem exec_callMemRex_kernel_ptr (am : AddrMode) :
    OpOn.eval code (.exec p (ForAllInputs (DataCallMemRexPre p am))
        (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am))) R) args mem =
      if (Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
            (callMemRexPtr p am (Op.state p R args mem)).toNat < Memory.userLimit) ∧
          Readable mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (callMemRexLen am)))
            8 then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8)
          (p + BitVec.ofNat 64 (callMemRexLen am)))
      else none := by
  have hr := forAllInputs_dataCallMemRexPre (p := p) (am := am)
    (Op.state_RIP_kernel (p := p) R args (n := R.length) mem)
  rw [Op.state_external_kernel, pushAddr, stackPtr_get] at hr
  have hg : Guard code (ForAllInputs (DataCallMemRexPre p am))
      (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am)))
      (Op.state p R args mem) mem ↔
      (Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
            (callMemRexPtr p am (Op.state p R args mem)).toNat < Memory.userLimit) ∧
          Readable mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (callMemRexLen am)))
            8 := by
    rw [Guard, hr, writesOk_store_iff (by simp only [pushEffect_components]; rfl),
      pushAddr, stackPtr_get, Writable]
    exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩ => ⟨⟨⟨h1, h2, h4⟩, h3⟩, h5⟩,
      fun ⟨⟨⟨h1, h2, h4⟩, h3⟩, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩⟩
  by_cases h : (Writable code mem (((Reg.gpr 4).read (Op.state p R args mem)).get 64 - 8) 8 ∧
            (callMemRexPtr p am (Op.state p R args mem)).toNat < Memory.userLimit) ∧
          Readable mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (callMemRexLen am))) 8
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte, applyWrites_pushEffect_external_on,
      Op.state_external_kernel, pushAddr, stackPtr_get]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

def InLine (a : BitVec 64) (len : Nat) : Prop :=
  a.toNat / 64 = (a.toNat + len - 1) / 64

noncomputable instance (a : BitVec 64) (len : Nat) : Decidable (InLine a len) :=
  Classical.propDecidable _

theorem accessible_rmw (mem : KernelData) (a : BitVec 64) (len : Nat) :
    Accessible .Memory_Read_Modify_Write mem a len = Accessible .Memory_Write mem a len := rfl

theorem forAllInputs_dataRmwPre {addr : KernelState → BitVec 64} {len : Nat} {s : KernelState}
    (hrip : s.RIP = p) :
    ForAllInputs (DataRmwPre p addr len) s ↔
      (addr s).toNat + len ≤ Memory.userLimit ∧
        Accessible .Memory_Write s.external (addr s) len := by
  constructor
  · intro h
    obtain ⟨-, ⟨hlow, hacc, -⟩, -⟩ := h 0 true
    exact ⟨hlow, hacc⟩
  · intro h tsc pfp
    exact @DataRmwPre.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) p addr len s hrip
      (@DataWritable.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) s (addr s) len h.1 h.2 trivial) h.2

theorem inCacheLine_iff (tsc : BitVec 64) (a : BitVec 64) (len : Nat) :
    @InCacheLine (Profile.bindings tsc) a len ↔ InLine a len := by
  unfold InCacheLine InLine
  rw [profile_cacheLineSize]
  constructor
  · intro ⟨_, _, h⟩
    omega
  · intro h
    refine ⟨by decide, by decide, ?_⟩
    omega

theorem InLine.of_aligned {a : BitVec 64} {len : Nat} (hlen : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8)
    (haligned : a.toNat % len = 0) : InLine a len :=
  (inCacheLine_iff 0 a len).mp
    (@LockReady.line KernelData (Profile.bindings 0) default a len
      (lockReady_of_aligned 0 default a len hlen haligned))

theorem forAllInputs_dataLockedRmwPre {addr : KernelState → BitVec 64} {len : Nat}
    {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (DataLockedRmwPre p addr len) s ↔
      ((addr s).toNat + len ≤ Memory.userLimit ∧
        Accessible .Memory_Write s.external (addr s) len) ∧ InLine (addr s) len := by
  constructor
  · intro h
    obtain ⟨⟨-, ⟨hlow, hacc, -⟩, -⟩, hlock⟩ := h 0 true
    exact ⟨⟨hlow, hacc⟩, (inCacheLine_iff 0 (addr s) len).mp
      (@LockReady.line KernelData (Profile.bindings 0) s (addr s) len hlock)⟩
  · intro h tsc pfp
    exact @DataLockedRmwPre.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) p addr len s ((forAllInputs_dataRmwPre hrip).mpr h.1 tsc pfp)
      (@LockReady.mk KernelData (Profile.bindings tsc) s (addr s) len
        ((inCacheLine_iff tsc (addr s) len).mpr h.2) ⟨false, profile_busLock tsc s⟩)

@[cfg_eval ↓] theorem exec_rmw_kernel {addr : KernelState → BitVec 64} {len : Nat}
    (hmem : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpOn.eval code (.exec p (ForAllInputs (DataRmwPre p addr len)) e R) args mem =
      if Writable code mem (addr (Op.state p R args mem)) len then
        some (⟨1, 0⟩, (applyWrites (Op.state p R args mem)
          (e (Op.state p R args mem)).writes).external)
      else none := by
  have hg : Guard code (ForAllInputs (DataRmwPre p addr len)) e (Op.state p R args mem) mem ↔
      Writable code mem (addr (Op.state p R args mem)) len := by
    rw [Guard, forAllInputs_dataRmwPre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel, writesOk_store_iff (hmem _), Writable, and_assoc]
  by_cases h : Writable code mem (addr (Op.state p R args mem)) len
  · simp only [OpOn.eval, hg.mpr h, h, ↓reduceIte]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

@[cfg_eval ↓] theorem exec_lockedRmw_kernel {addr : KernelState → BitVec 64} {len : Nat}
    (hmem : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpOn.eval code (.exec p (ForAllInputs (DataLockedRmwPre p addr len)) e R) args mem =
      if Writable code mem (addr (Op.state p R args mem)) len ∧
          InLine (addr (Op.state p R args mem)) len then
        some (⟨1, 0⟩, (applyWrites (Op.state p R args mem)
          (e (Op.state p R args mem)).writes).external)
      else none := by
  have hg : Guard code (ForAllInputs (DataLockedRmwPre p addr len)) e (Op.state p R args mem)
      mem ↔ Writable code mem (addr (Op.state p R args mem)) len ∧
        InLine (addr (Op.state p R args mem)) len := by
    rw [Guard, forAllInputs_dataLockedRmwPre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel, writesOk_store_iff (hmem _), Writable]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h5⟩, h4⟩ => ⟨⟨h1, h2, h4⟩, h5⟩,
      fun ⟨⟨h1, h2, h4⟩, h5⟩ => ⟨⟨⟨h1, h2⟩, h5⟩, h4⟩⟩
  by_cases h : Writable code mem (addr (Op.state p R args mem)) len ∧
      InLine (addr (Op.state p R args mem)) len
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

theorem forAllInputs_dataAlignedLoadPre {addr : KernelState → BitVec 64} {len align : Nat}
    {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (DataAlignedLoadPre p addr len align) s ↔
      Readable s.external (addr s) len ∧ (addr s).toNat % align = 0 := by
  constructor
  · intro h
    obtain ⟨⟨-, ⟨hlow, hacc⟩⟩, hal⟩ := h 0 true
    exact ⟨⟨hlow, hacc⟩, hal⟩
  · intro h tsc pfp
    exact @DataAlignedLoadPre.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) p addr len align s
      ((forAllInputs_dataLoadPre (addr := addr) (len := len) hrip).mpr h.1 tsc pfp) h.2

theorem forAllInputs_dataAlignedStorePre {addr : KernelState → BitVec 64} {len align : Nat}
    {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (DataAlignedStorePre p addr len align) s ↔
      ((addr s).toNat + len ≤ Memory.userLimit ∧
        Accessible .Memory_Write s.external (addr s) len) ∧ (addr s).toNat % align = 0 := by
  constructor
  · intro h
    obtain ⟨⟨-, ⟨hlow, hacc, -⟩⟩, hal⟩ := h 0 true
    exact ⟨⟨hlow, hacc⟩, hal⟩
  · intro h tsc pfp
    exact @DataAlignedStorePre.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) p addr len align s
      ((forAllInputs_dataStorePre (addr := addr) (len := len) hrip).mpr h.1 tsc pfp) h.2

@[cfg_eval ↓] theorem exec_alignedLoad_kernel {addr : KernelState → BitVec 64} {len align : Nat}
    (hmem' : ∀ t, (e t).components.filter Component.isMem = []) :
    OpOn.eval code (.exec p (ForAllInputs (DataAlignedLoadPre p addr len align)) e R) args mem =
      if Readable mem (addr (Op.state p R args mem)) len ∧
          (addr (Op.state p R args mem)).toNat % align = 0 then some (⟨1, 0⟩, mem)
      else none := by
  have hmem := fun t => noMem_of_filter (hmem' t)
  have hg : Guard code (ForAllInputs (DataAlignedLoadPre p addr len align)) e
      (Op.state p R args mem) mem ↔ Readable mem (addr (Op.state p R args mem)) len ∧
        (addr (Op.state p R args mem)).toNat % align = 0 := by
    rw [Guard, forAllInputs_dataAlignedLoadPre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel]
    exact and_iff_left (writesOk_noMem (hmem _))
  by_cases h : Readable mem (addr (Op.state p R args mem)) len ∧
      (addr (Op.state p R args mem)).toNat % align = 0
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte, external_noMem (hmem _),
      Op.state_external_kernel]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

@[cfg_eval ↓] theorem exec_alignedStore_kernel {addr : KernelState → BitVec 64} {len align : Nat}
    (hmem : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpOn.eval code (.exec p (ForAllInputs (DataAlignedStorePre p addr len align)) e R) args mem =
      if Writable code mem (addr (Op.state p R args mem)) len ∧
          (addr (Op.state p R args mem)).toNat % align = 0 then
        some (⟨1, 0⟩, (applyWrites (Op.state p R args mem)
          (e (Op.state p R args mem)).writes).external)
      else none := by
  have hg : Guard code (ForAllInputs (DataAlignedStorePre p addr len align)) e
      (Op.state p R args mem) mem ↔ Writable code mem (addr (Op.state p R args mem)) len ∧
        (addr (Op.state p R args mem)).toNat % align = 0 := by
    rw [Guard, forAllInputs_dataAlignedStorePre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel, writesOk_store_iff (hmem _), Writable]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, h2, h4⟩, h3⟩,
      fun ⟨⟨h1, h2, h4⟩, h3⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
  by_cases h : Writable code mem (addr (Op.state p R args mem)) len ∧
      (addr (Op.state p R args mem)).toNat % align = 0
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

@[cfg_eval ↓] theorem exec_divPre_kernel {pre ok : KernelState → Prop} [DecidablePred ok] :
    OpOn.eval code (.exec p (DivPre pre ok) e R) args mem =
      if ok (Op.state p R args mem) then OpOn.eval code (.exec p pre e R) args mem
      else none := by
  by_cases h : ok (Op.state p R args mem)
  · have hg : Guard code (DivPre pre ok) e (Op.state p R args mem) mem ↔
        Guard code pre e (Op.state p R args mem) mem :=
      ⟨fun ⟨⟨hp, _⟩, ha⟩ => ⟨hp, ha⟩, fun ⟨hp, ha⟩ => ⟨⟨hp, h⟩, ha⟩⟩
    simp only [h, ↓reduceIte, OpOn.eval]
    by_cases hp : Guard code pre e (Op.state p R args mem) mem
    · simp only [hp, hg.mpr hp, ↓reduceIte]
    · simp only [hp, mt hg.mp hp, ↓reduceIte]
  · have hg : ¬ Guard code (DivPre pre ok) e (Op.state p R args mem) mem := fun hg => h hg.1.2
    simp only [h, ↓reduceIte, OpOn.eval, hg]

attribute [cfg_eval] mxOr_extractLsb'_masks mxcsrControlBits_mxOr

private theorem ite_mask_and {α : Type} (mx : BitVec 32) (p : Prop) [Decidable p] (x y : α) :
    (if mx.extractLsb' 7 6 = 63 ∧ p then x else y) =
      (if mx.extractLsb' 7 6 = 63 then (if p then x else y) else y) := by
  by_cases hm : mx.extractLsb' 7 6 = 63 <;> simp only [hm, true_and, false_and, ↓reduceIte]

open Lean Meta Elab Tactic in
simproc_decl namedMxcsrMasks (BitVec.extractLsb' 7 6 (_ : BitVec 32)) := fun e => do
  let .fvar id := e.appArg! | return .continue
  let some value := (← id.getDecl).value? | return .continue
  let_expr mxOr prev flags := value | return .continue
  return .visit { expr := mkApp e.appFn! prev,
                  proof? := some (mkApp2 (mkConst ``mxOr_extractLsb'_masks) prev flags) }

open Lean Meta Elab Tactic in
elab "lift_fp_guards" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "lift_fp_guards expects an evaluated equation"
  let stx ← `(tactic| simp +contextual only [namedMxcsrMasks, ↓ite_mask_and, ↓reduceIte, true_and])
  let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
  let (out, pf) ← letTelescope lhs (preserveNondepLet := false) fun xs body => do
    let visit (e : Expr) := e.isAppOf ``ite || e.isAppOf ``And || e.isAppOf ``Eq ||
      e.isAppOf ``BitVec.extractLsb'
    let m := Simp.mkDefaultMethodsCore simprocs
    let methods := { m with
      pre := fun e => if visit e then m.pre e else return .done { expr := e }
      dpre := fun e => if visit e then m.dpre e else return .done e }
    let (r, _) ← Simp.main body ctx (methods := methods)
    return (← mkLetFVars xs r.expr, ← mkLetFVars xs (← r.getProof))
  let next ← mkFreshExprSyntheticOpaqueMVar (← mkEq out rhs)
  goal.assign (← mkEqTrans pf next)
  replaceMainGoal [next.mvarId!]

@[cfg_eval ↓] theorem exec_fpMasked_kernel {pre : KernelState → Prop} :
    OpOn.eval code (.exec p (FpMasked pre) e R) args mem =
      if ((Reg.mxcsr.read (Op.state p R args mem)).get 32).extractLsb' 7 6 = 63 then
        OpOn.eval code (.exec p pre e R) args mem else none := by
  letI : DecidablePred (MxcsrPre (σ := KernelData)) := fun s =>
    inferInstanceAs (Decidable (s.MXCSR.extractLsb' 7 6 = 63))
  change OpOn.eval code (.exec p (DivPre pre MxcsrPre) e R) args mem = _
  rw [exec_divPre_kernel]
  simp only [MxcsrPre, mxcsr_get]

theorem forAllInputs_divPre
    {pre : ∀ [Bindings] [X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData]
      [X86.Helpers.Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop}
    {ok : KernelState → Prop} {s : KernelState} :
    ForAllInputs (DivPre pre ok) s ↔ ForAllInputs pre s ∧ ok s :=
  ⟨fun h => ⟨fun tsc pfp => (h tsc pfp).1, (h 0 true).2⟩,
    fun h tsc pfp => ⟨h.1 tsc pfp, h.2⟩⟩

@[cfg_eval ↓] theorem exec_divPre_inputs_kernel
    {pre : ∀ [Bindings] [X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData]
      [X86.Helpers.Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData], KernelState → Prop}
    {ok : KernelState → Prop} [DecidablePred ok] :
    OpOn.eval code (.exec p (ForAllInputs (DivPre pre ok)) e R) args mem =
      if ok (Op.state p R args mem) then OpOn.eval code (.exec p (ForAllInputs pre) e R) args mem
      else none := by
  by_cases h : ok (Op.state p R args mem)
  · have hg : Guard code (ForAllInputs (DivPre pre ok)) e (Op.state p R args mem) mem ↔
        Guard code (ForAllInputs pre) e (Op.state p R args mem) mem :=
      ⟨fun ⟨hp, ha⟩ => ⟨(forAllInputs_divPre.mp hp).1, ha⟩,
        fun ⟨hp, ha⟩ => ⟨forAllInputs_divPre.mpr ⟨hp, h⟩, ha⟩⟩
    simp only [h, ↓reduceIte, OpOn.eval]
    by_cases hp : Guard code (ForAllInputs pre) e (Op.state p R args mem) mem
    · simp only [hp, hg.mpr hp, ↓reduceIte]
    · simp only [hp, mt hg.mp hp, ↓reduceIte]
  · have hg : ¬ Guard code (ForAllInputs (DivPre pre ok)) e (Op.state p R args mem) mem :=
      fun hg => h (forAllInputs_divPre.mp hg.1).2
    simp only [h, ↓reduceIte, OpOn.eval, hg]

end Exec

section String

variable {code : CodeMap} {p : BitVec 64} {mem : KernelData} {R : List Reg}
  {args : Values Value R.length}

@[cfg_eval] theorem_by movsEffect_rsi {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 6)).value (movsEffect n p len t) t' = _ := by
  lift_value [movsEffect]

@[cfg_eval] theorem_by movsEffect_rdi {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 7)).value (movsEffect n p len t) t' = _ := by
  lift_value [movsEffect]

theorem movsEffect_external {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64) (len : Nat)
    (t : X86.State σ) :
    (applyWrites t (movsEffect n p len t).writes).external =
      memStore t.external (rdi.read t) (memLoad t.external (rsi.read t) n) := by
  simp only [movsEffect, applyWrites_cons, applyWrites_nil, Write.apply_mk]
  rfl

theorem dfBit_eq_get (t : KernelState) : dfBit t.RFLAGS = (Reg.df.read t).get 1 :=
  (Operand.read_df t).symm.trans (Operand.read_df_get t)

theorem forAllInputs_dataMovsPre {len : Nat} {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (DataMovsPre p len) s ↔
      (Reg.df.read s).get 1 = 0 ∧ Readable s.external (rsi.read s) len ∧
        ((rdi.read s).toNat + len ≤ Memory.userLimit ∧
          Accessible .Memory_Write s.external (rdi.read s) len) := by
  constructor
  · intro h
    obtain ⟨-, hdf, ⟨hrl, hra⟩, ⟨hwl, hwa, -⟩⟩ := h 0 true
    unfold DirectionFlagClear at hdf
    exact ⟨(dfBit_eq_get s) ▸ hdf, ⟨hrl, hra⟩, hwl, hwa⟩
  · intro h tsc pfp
    exact @DataMovsPre.mk KernelData _ (Profile.bindings tsc)
      ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
      (dataModel tsc pfp) p len s hrip
      (by unfold DirectionFlagClear; rw [dfBit_eq_get]; exact h.1)
      (@DataReadable.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) s (rsi.read s) len h.2.1.1 h.2.1.2)
      (@DataWritable.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) s (rdi.read s) len h.2.2.1 h.2.2.2 trivial)

@[cfg_eval] theorem exec_movs_kernel {n L len : Nat} (hn : n / 8 = len) :
    OpOn.eval code (.exec p (ForAllInputs (DataMovsPre p len)) (movsEffect n p L) R) args mem =
      if (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
          Readable mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) len ∧
          Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (memLoad mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) n))
      else none := by
  have hc : ∀ t : KernelState, (movsEffect n p L t).components.filter Component.isMem =
      [.mem (rdi.read t) len] := fun t => by rw [movsEffect_components, ← hn]; rfl
  have hg : Guard code (ForAllInputs (DataMovsPre p len)) (movsEffect n p L)
      (Op.state p R args mem) mem ↔
      (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
        Readable mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) len ∧
        Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len := by
    rw [Guard, forAllInputs_dataMovsPre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel, writesOk_store_iff (hc _), Writable]
    simp only [rsi, rdi, Operand.read_reg_get]
    exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩
  by_cases h : (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
      Readable mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) len ∧
      Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte, movsEffect_external,
      Op.state_external_kernel, rsi, rdi, Operand.read_reg_get]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

@[cfg_eval] theorem repStosStepEffect_rdi {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 7)).value (repStosStepEffect n p len t) t' =
      ⟨64, if rcx.read t = 0 then rdi.read t else rdi.read t + BitVec.ofNat 64 (n / 8)⟩ := by
  unfold repStosStepEffect repStosIterEffect
  split <;> simp [EffectPart.value, writtenValue, Reg.ofWrite?]

@[cfg_eval] theorem repStosStepEffect_rcx {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (repStosStepEffect n p len t) t' =
      ⟨64, if rcx.read t = 0 then rcx.read t else rcx.read t - 1⟩ := by
  unfold repStosStepEffect repStosIterEffect
  split <;> simp [EffectPart.value, writtenValue, Reg.ofWrite?]

@[cfg_eval] theorem repMovsStepEffect_rsi {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 6)).value (repMovsStepEffect n p len t) t' =
      ⟨64, if rcx.read t = 0 then rsi.read t else rsi.read t + BitVec.ofNat 64 (n / 8)⟩ := by
  unfold repMovsStepEffect repMovsIterEffect
  split <;> simp [EffectPart.value, writtenValue, Reg.ofWrite?]

@[cfg_eval] theorem repMovsStepEffect_rdi {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 7)).value (repMovsStepEffect n p len t) t' =
      ⟨64, if rcx.read t = 0 then rdi.read t else rdi.read t + BitVec.ofNat 64 (n / 8)⟩ := by
  unfold repMovsStepEffect repMovsIterEffect
  split <;> simp [EffectPart.value, writtenValue, Reg.ofWrite?]

@[cfg_eval] theorem repMovsStepEffect_rcx {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (repMovsStepEffect n p len t) t' =
      ⟨64, if rcx.read t = 0 then rcx.read t else rcx.read t - 1⟩ := by
  unfold repMovsStepEffect repMovsIterEffect
  split <;> simp [EffectPart.value, writtenValue, Reg.ofWrite?]

attribute [cfg_eval] truth_nonzeroOp

theorem repStosIterEffect_external {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t : X86.State σ) :
    (applyWrites t (repStosIterEffect n p len t).writes).external =
      memStore t.external (rdi.read t) ((Operand.reg 0 : Operand n).read t) := by
  simp only [repStosIterEffect, applyWrites_cons, applyWrites_nil, Write.apply_mk]
  rfl

theorem forAllInputs_repStosStepPre {len : Nat} {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (RepStosStepPre p len) s ↔
      rcx.read s = 0 ∨ ((Reg.df.read s).get 1 = 0 ∧
        ((rdi.read s).toNat + len ≤ Memory.userLimit ∧
          Accessible .Memory_Write s.external (rdi.read s) len)) := by
  constructor
  · intro h
    rcases h 0 true with ⟨-, hz⟩ | ⟨⟨-, hdf, ⟨hwl, hwa, -⟩⟩, -⟩
    · exact .inl hz
    · unfold DirectionFlagClear at hdf
      exact .inr ⟨(dfBit_eq_get s) ▸ hdf, hwl, hwa⟩
  · intro h tsc pfp
    by_cases hz : rcx.read s = 0
    · exact .inl ⟨hrip, hz⟩
    · obtain ⟨hdf, hwl, hwa⟩ := h.resolve_left hz
      exact .inr (@DataRepStosPre.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) p len s
        (@DataStosPre.mk KernelData _ (Profile.bindings tsc)
          ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
          (dataModel tsc pfp) p len s hrip
          (by unfold DirectionFlagClear; rw [dfBit_eq_get]; exact hdf)
          (@DataWritable.mk KernelData _ (Profile.bindings tsc)
            ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩
            (memoryModel tsc pfp) (dataModel tsc pfp) s (rdi.read s) len hwl hwa trivial)) hz)

@[cfg_eval] theorem exec_repStos_kernel {n L len : Nat} (hn : n / 8 = len) :
    OpOn.eval code (.exec p (ForAllInputs (RepStosStepPre p len)) (repStosStepEffect n p L) R)
        args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
            Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len then
        some (⟨1, 0⟩, if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 then mem
          else memStore mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 0).read (Op.state p R args mem)).get n))
      else none := by
  have hpre := forAllInputs_repStosStepPre (p := p) (len := len)
    (Op.state_RIP_kernel (p := p) R args (n := R.length) mem)
  simp only [rcx, rdi, Operand.read_reg_get, Op.state_external_kernel] at hpre
  by_cases hz : ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0
  · have he : repStosStepEffect n p L (Op.state p R args mem) =
        { rip := p + BitVec.ofNat 64 L,
          writes := [⟨rdi, rdi.read (Op.state p R args mem)⟩,
            ⟨rcx, rcx.read (Op.state p R args mem)⟩] } := by
      rw [repStosStepEffect, ite_eq_left_of_eq_true _ _ (eq_true (by rw [rcx, Operand.read_reg_get]; exact hz))]
    have hmem : ∀ c ∈ (repStosStepEffect n p L (Op.state p R args mem)).components,
        c.isMem = false := by
      rw [he]; simp [Effect.components, Component.isMem, rdi, rcx]
    have hg : Guard code (ForAllInputs (RepStosStepPre p len)) (repStosStepEffect n p L)
        (Op.state p R args mem) mem := ⟨hpre.mpr (.inl hz), writesOk_noMem hmem⟩
    simp only [OpOn.eval, hg, hz, true_or, ↓reduceIte, applyWrites_external_of_noMem _ _
      fun w hw => hmem _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)),
      Op.state_external_kernel]
  · have he : repStosStepEffect n p L (Op.state p R args mem) =
        repStosIterEffect n p L (Op.state p R args mem) := by
      rw [repStosStepEffect,
        ite_eq_right_of_eq_false _ _ (eq_false (by rw [rcx, Operand.read_reg_get]; exact hz))]
    have hc : (repStosStepEffect n p L (Op.state p R args mem)).components.filter
        Component.isMem = [.mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len] := by
      rw [he, repStosIterEffect_components, ← hn, rdi, Operand.read_reg_get]; rfl
    have hg : Guard code (ForAllInputs (RepStosStepPre p len)) (repStosStepEffect n p L)
        (Op.state p R args mem) mem ↔
        (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
          Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len := by
      rw [Guard, hpre, writesOk_store_iff hc, Writable]
      simp only [hz, false_or]
      exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
    have hx : (applyWrites (Op.state p R args mem)
        (repStosStepEffect n p L (Op.state p R args mem)).writes).external =
        memStore mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 0).read (Op.state p R args mem)).get n) := by
      rw [he, repStosIterEffect_external, Op.state_external_kernel, rdi, Operand.read_reg_get,
        Operand.read_reg_get]
    by_cases h : (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
        Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len
    · simp only [OpOn.eval, hg.mpr h, h, hz, and_self, false_or, ↓reduceIte, hx]
    · simp only [OpOn.eval, mt hg.mp h, h, hz, false_or, ↓reduceIte]

theorem repMovsIterEffect_external {σ : Type} [PhysicalMemory σ] (n : Nat) (p : BitVec 64)
    (len : Nat) (t : X86.State σ) :
    (applyWrites t (repMovsIterEffect n p len t).writes).external =
      memStore t.external (rdi.read t) (memLoad t.external (rsi.read t) n) := by
  simp only [repMovsIterEffect, applyWrites_cons, applyWrites_nil, Write.apply_mk]
  rfl

theorem forAllInputs_repMovsStepPre {len : Nat} {s : KernelState} (hrip : s.RIP = p) :
    ForAllInputs (RepMovsStepPre p len) s ↔
      rcx.read s = 0 ∨ ((Reg.df.read s).get 1 = 0 ∧ Readable s.external (rsi.read s) len ∧
        ((rdi.read s).toNat + len ≤ Memory.userLimit ∧
          Accessible .Memory_Write s.external (rdi.read s) len)) := by
  constructor
  · intro h
    rcases h 0 true with ⟨-, hz⟩ | ⟨⟨-, hdf, ⟨hrl, hra⟩, ⟨hwl, hwa, -⟩⟩, -⟩
    · exact .inl hz
    · unfold DirectionFlagClear at hdf
      exact .inr ⟨(dfBit_eq_get s) ▸ hdf, ⟨hrl, hra⟩, hwl, hwa⟩
  · intro h tsc pfp
    by_cases hz : rcx.read s = 0
    · exact .inl ⟨hrip, hz⟩
    · exact .inr (@DataRepMovsPre.mk KernelData _ (Profile.bindings tsc)
        ⟨Platform.translate (pageFaultPresent := pfp)⟩ ⟨Platform.deliver⟩ (memoryModel tsc pfp)
        (dataModel tsc pfp) p len s
        ((forAllInputs_dataMovsPre hrip).mpr (h.resolve_left hz) tsc pfp) hz)

@[cfg_eval] theorem exec_repMovs_kernel {n L len : Nat} (hn : n / 8 = len) :
    OpOn.eval code (.exec p (ForAllInputs (RepMovsStepPre p len)) (repMovsStepEffect n p L) R)
        args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
            Readable mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) len ∧
            Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len then
        some (⟨1, 0⟩, if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 then mem
          else memStore mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (memLoad mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) n))
      else none := by
  have hpre := forAllInputs_repMovsStepPre (p := p) (len := len)
    (Op.state_RIP_kernel (p := p) R args (n := R.length) mem)
  simp only [rcx, rsi, rdi, Operand.read_reg_get, Op.state_external_kernel] at hpre
  by_cases hz : ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0
  · have he : repMovsStepEffect n p L (Op.state p R args mem) =
        { rip := p + BitVec.ofNat 64 L,
          writes := [⟨rsi, rsi.read (Op.state p R args mem)⟩,
            ⟨rdi, rdi.read (Op.state p R args mem)⟩,
            ⟨rcx, rcx.read (Op.state p R args mem)⟩] } := by
      rw [repMovsStepEffect,
        ite_eq_left_of_eq_true _ _ (eq_true (by rw [rcx, Operand.read_reg_get]; exact hz))]
    have hmem : ∀ c ∈ (repMovsStepEffect n p L (Op.state p R args mem)).components,
        c.isMem = false := by
      rw [he]; simp [Effect.components, Component.isMem, rsi, rdi, rcx]
    have hg : Guard code (ForAllInputs (RepMovsStepPre p len)) (repMovsStepEffect n p L)
        (Op.state p R args mem) mem := ⟨hpre.mpr (.inl hz), writesOk_noMem hmem⟩
    simp only [OpOn.eval, hg, hz, true_or, ↓reduceIte, applyWrites_external_of_noMem _ _
      fun w hw => hmem _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)),
      Op.state_external_kernel]
  · have he : repMovsStepEffect n p L (Op.state p R args mem) =
        repMovsIterEffect n p L (Op.state p R args mem) := by
      rw [repMovsStepEffect,
        ite_eq_right_of_eq_false _ _ (eq_false (by rw [rcx, Operand.read_reg_get]; exact hz))]
    have hc : (repMovsStepEffect n p L (Op.state p R args mem)).components.filter
        Component.isMem = [.mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len] := by
      rw [he, repMovsIterEffect_components, ← hn, rdi, Operand.read_reg_get]; rfl
    have hg : Guard code (ForAllInputs (RepMovsStepPre p len)) (repMovsStepEffect n p L)
        (Op.state p R args mem) mem ↔
        (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
          Readable mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) len ∧
          Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len := by
      rw [Guard, hpre, writesOk_store_iff hc, Writable]
      simp only [hz, false_or]
      exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
        fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩
    have hx : (applyWrites (Op.state p R args mem)
        (repMovsStepEffect n p L (Op.state p R args mem)).writes).external =
        memStore mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (memLoad mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) n) := by
      rw [he, repMovsIterEffect_external, Op.state_external_kernel, rsi, rdi, Operand.read_reg_get,
        Operand.read_reg_get]
    by_cases h : (Reg.df.read (Op.state p R args mem)).get 1 = 0 ∧
        Readable mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) len ∧
        Writable code mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64) len
    · simp only [OpOn.eval, hg.mpr h, h, hz, and_self, false_or, ↓reduceIte, hx]
    · simp only [OpOn.eval, mt hg.mp h, h, hz, false_or, ↓reduceIte]

end String

@[cfg_eval] theorem atFlags_components {σ : Type} [PhysicalMemory σ] {α : Type}
    (f : StatusFlags → α) (e : α → X86.State σ → Effect) (t : X86.State σ) :
    (atFlags f e t).components = (e (f (StatusFlags.ofRFLAGS t.RFLAGS)) t).components := rfl

@[cfg_eval] theorem_by movR64SegM64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64)
    (len : Nat) (seg : SegReg) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movR64SegM64Effect p len seg dst am t) t' = _ := by
  lift_value [movR64SegM64Effect]

attribute [cfg_eval] stackPtr_get pushAddr List.filter_cons List.filter_nil Component.isMem
  implies_true Operand.read_reg_get segBase_read_get SegReg.baseReg

end Guards

end LinuxUserProofs
