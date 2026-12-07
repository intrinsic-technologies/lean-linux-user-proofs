import LinuxUserProofs.Musl.LibcExitFini.Spec
import LinuxUserProofs.Musl.HookArray
import LinuxUserProofs.Memory.Location
import X86Proofs.VM.Refine.CallChain

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.Exit.Generated

namespace LibcExitFini

variable {img : Image KernelData} {π : Placement}

abbrev finiAt (b : Nat) (body : Body KernelData) (v : CFG.Values Value Reg.count)
    (m : KernelData) : Thread KernelData :=
  ⟨"__libc_exit_fini", b, 0, ⟨v, body, m⟩, []⟩

theorem pc9 (π : Placement) :
    π.pc Fn.__libc_exit_fini.code 8 + 2 = π.pc Fn.__libc_exit_fini.code 9 := by
  simp only [Placement.pc, BitVec.add_assoc]
  rfl

theorem pc9_low (hplaced : Fn.__libc_exit_fini.code.Placed π img.code)
    (hlow : ∀ x ∈ img.code, x.1.toNat < Memory.userLimit) :
    (π.pc Fn.__libc_exit_fini.code 9).toNat < Memory.userLimit := by
  have := hlow _ (hplaced.instr_bytes (j := 9) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))
  simpa using this

theorem apart_near (m : KernelData) (r : BitVec 64) {a b : Nat} (hab : a + 8 ≤ b) (hb : b + 8 ≤ 4096) :
    Apart m (r - BitVec.ofNat 64 b) 8 (r - BitVec.ofNat 64 a) 8 := by
  intro i hi j hj cell left
  apply Memory.location_ne_of_offset_ne _ _ _ _ cell left
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat =
      (r.toNat + (2 ^ 64 - b) + i) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_add_mod]
    congr 1
    omega
  have e2 : (r - BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat =
      (r.toNat + (2 ^ 64 - a) + j) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_add_mod]
    congr 1
    omega
  rw [e1, e2, show BackingStore.pageSize = 4096 from rfl,
    Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2 ^ 64), Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2 ^ 64)]
  omega

theorem toNat_word {a : BitVec 64} {k n : Nat} (hlow : a.toNat + 8 * n ≤ Memory.userLimit)
    (hk : k ≤ n) : (a + BitVec.ofNat 64 (8 * k)).toNat = a.toNat + 8 * k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold Memory.userLimit at hlow
  rw [Nat.mod_eq_of_lt (a := 8 * k) (by omega), Nat.mod_eq_of_lt (by omega)]

def pushed (c : LibcExitFiniCall) : KernelData :=
  memStore (memStore c.mem (c.rsp - 8) (c.args[5].get 64)) (c.rsp - 16) (c.args[3].get 64)

def loopWrites (c : LibcExitFiniCall) : List Range := (c.rsp - 32, 8) :: c.hookWrites

def loopKept : List (Fin Reg.count) := [12, 13, 14, 15, 22, 39, 50, 51, 53]

structure LoopAt (s : ExitFiniSyms) (c : LibcExitFiniCall) (k : Nat)
    (w : CFG.Values Value Reg.count) (m : KernelData) : Prop where
  le : k ≤ c.entries.length
  rbx : w[3].get 64 = s.start + BitVec.ofNat 64 (8 * k)
  rsp : w[4].get 64 = c.rsp - 24
  rbp : w[5].get 64 = s.start
  kept : VM.RegistersPreserved loopKept c.args w
  mem : KeptApart (pushed c) m (loopWrites c)
  wide : w[3] = ⟨64, w[3].get 64⟩ ∧ w[5] = ⟨64, w[5].get 64⟩

theorem pushed_kept (c : LibcExitFiniCall) :
    KeptApart c.mem (pushed c) [(c.rsp - 8, 8), (c.rsp - 16, 8)] :=
  (KeptApart.store _ _ _).trans (KeptApart.store _ _ _)

section Ok

variable {s : ExitFiniSyms} {c : LibcExitFiniCall} (h : LibcExitFiniOk img img.code s c)
include h

omit h in
theorem kept_all {m : KernelData} (hm : KeptApart (pushed c) m (loopWrites c)) :
    KeptApart c.mem m ([(c.rsp - 8, 8), (c.rsp - 16, 8)] ++ loopWrites c) :=
  (pushed_kept c).trans hm

theorem load_kept {m : KernelData} (hm : KeptApart (pushed c) m (loopWrites c)) {x : BitVec 64}
    (hx : x ∈ [c.rsp] ++ c.arrayWords s ++ c.hook.reads.map Prod.fst) (hr : Readable c.mem x 8) :
    memLoad m x 64 = memLoad c.mem x 64 := by
  refine (kept_all hm).load hr fun w hw => ?_
  have hs : x ∈ c.saved s ++ c.hook.reads.map Prod.fst := by
    simp only [LibcExitFiniCall.saved, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (Or.inr (Or.inr hx)))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  simp only [loopWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((rfl | rfl) | rfl | hw)
  · exact h.pushesApart x hx _ (by simp [LibcExitFiniCall.pushes])
  · exact h.pushesApart x hx _ (by simp [LibcExitFiniCall.pushes])
  · exact h.pushesApart x hx _ (by simp [LibcExitFiniCall.pushes])
  · exact h.hooksApart x hs w hw

theorem word_readable {j : Nat} (hj : j < c.entries.length) :
    Readable c.mem (s.start + BitVec.ofNat 64 (8 * j)) 8 ∧
      s.start + BitVec.ofNat 64 (8 * j) ∈ c.arrayWords s := by
  have hr := h.array.2.1
  refine ⟨hr.sub ?_ ?_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
  · rw [toNat_word hr.1 (Nat.le_of_lt hj)]; omega
  · rw [toNat_word hr.1 (Nat.le_of_lt hj)]; omega

theorem word_load {m : KernelData} (hm : KeptApart (pushed c) m (loopWrites c)) {j : Nat}
    (hj : j < c.entries.length) :
    Readable m (s.start + BitVec.ofNat 64 (8 * j)) 8 ∧
      memLoad m (s.start + BitVec.ofNat 64 (8 * j)) 64 = c.entries[j] := by
  obtain ⟨hr, hw⟩ := word_readable h hj
  refine ⟨(kept_all hm).readable hr, ?_⟩
  rw [load_kept h hm (List.mem_append_left _ (List.mem_append_right _ hw)) hr]
  exact (h.array.2.2 j hj).1

theorem reads_kept {m : KernelData} (hm : KeptApart (pushed c) m (loopWrites c))
    {r : BitVec 64 × BitVec 64} (hr : r ∈ c.hook.reads) :
    Readable m r.1 8 ∧ memLoad m r.1 64 = r.2 := by
  obtain ⟨hrd, hv⟩ := h.hookReads r hr
  refine ⟨(kept_all hm).readable hrd, ?_⟩
  rw [load_kept h hm (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) hrd, hv]

theorem saved_load {m : KernelData} (hm : KeptApart (pushed c) m (loopWrites c)) :
    Readable m (c.rsp - 8) 8 ∧ Readable m (c.rsp - 16) 8 ∧
      memLoad m (c.rsp - 8) 64 = c.args[5].get 64 ∧
      memLoad m (c.rsp - 16) 64 = c.args[3].get 64 := by
  have w8 := h.pushes (c.rsp - 8, 8) (by simp [LibcExitFiniCall.pushes])
  have w16 := h.pushes (c.rsp - 16, 8) (by simp [LibcExitFiniCall.pushes])
  have hk := kept_all hm
  have a816 : Apart c.mem (c.rsp - 8) 8 (c.rsp - 16) 8 :=
    (apart_near c.mem c.rsp (a := 8) (b := 16) (by omega) (by omega)).symm
  have a832 : Apart c.mem (c.rsp - 8) 8 (c.rsp - 32) 8 :=
    (apart_near c.mem c.rsp (a := 8) (b := 32) (by omega) (by omega)).symm
  have a1632 : Apart c.mem (c.rsp - 16) 8 (c.rsp - 32) 8 :=
    (apart_near c.mem c.rsp (a := 16) (b := 32) (by omega) (by omega)).symm
  have sp := (pushed_kept c).space
  have hw (x : BitVec 64) (hx : x ∈ c.saved s) (h32 : Apart c.mem x 8 (c.rsp - 32) 8) :
      ∀ w ∈ loopWrites c, Apart (pushed c) x 8 w.1 w.2 := by
    intro w hw
    refine Apart.of_space sp ?_
    simp only [loopWrites, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact h32
    · exact h.hooksApart x (List.mem_append_left _ hx) w hw
  refine ⟨hk.readable w8.1, hk.readable w16.1, ?_, ?_⟩
  · have e : memLoad (pushed c) (c.rsp - 8) 64 = c.args[5].get 64 := by
      unfold pushed
      rw [memLoad_memStore_apart_kernel _ _ w8.1.1 (a816.memStore _ _)]
      exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ w8.2
    rw [hm.load ((pushed_kept c).readable w8.1)
      (hw _ (by simp [LibcExitFiniCall.saved]) a832), e]
  · have e : memLoad (pushed c) (c.rsp - 16) 64 = c.args[3].get 64 := by
      unfold pushed
      exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _
        (w16.2.memStore _ _)
    rw [hm.load ((pushed_kept c).readable w16.1)
      (hw _ (by simp [LibcExitFiniCall.saved]) a1632), e]

end Ok

section Blocks

variable (hF : img.func "__libc_exit_fini" = some (Fn.__libc_exit_fini.ir π))
include hF

theorem exitFini_entry (hplaced : Fn.__libc_exit_fini.code.Placed π img.code)
    {c : LibcExitFiniCall} (h8 : Writable img.code c.mem (c.rsp - 8) 8)
    (h16 : Writable img.code (memStore c.mem (c.rsp - 8) (c.args[5].get 64)) (c.rsp - 16) 8) :
    ∃ w, (finiAt 0 (Fn.__libc_exit_fini.b0 π) c.args c.mem).blockStep img =
        .next (finiAt 2 (Fn.__libc_exit_fini.b2 π) w (pushed c)) ∧
      w[3].get 64 = π.sym "__fini_array_end" ∧ w[4].get 64 = c.rsp - 24 ∧
      w[5].get 64 = π.sym "__fini_array_start" ∧ VM.RegistersKeptBut [3, 4, 5] c.args w ∧
      w[3].width = 64 ∧ w[5].width = 64 := by
  have e3 := (hplaced.abs32s_eq_sym (r := 0) (rl := ⟨0x9, .abs32s, "__fini_array_end", 0⟩)
    rfl rfl).trans (BitVec.add_zero _)
  have e5 := (hplaced.abs32s_eq_sym (r := 1) (rl := ⟨0x10, .abs32s, "__fini_array_start", 0⟩)
    rfl rfl).trans (BitVec.add_zero _)
  refine ⟨?w, ?step, ?_, ?_, ?_, ?keep, ?w3, ?w5⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__libc_exit_fini.b0_eval]
    simp only [h8, h16, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func hF,
      Fn.__libc_exit_fini.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  · show (⟨64, BitVec.signExtend 64 (π.rel32 Fn.__libc_exit_fini.code 0)⟩ : Value).get 64 = _
    rw [Value.get_mk64, e3]
  · exact Value.get_mk64 _
  · show (⟨64, BitVec.signExtend 64 (π.rel32 Fn.__libc_exit_fini.code 1)⟩ : Value).get 64 = _
    rw [Value.get_mk64, e5]
  case keep => program_kept_but
  case w3 => rfl
  case w5 => rfl

theorem exitFini_test_next {w : CFG.Values Value Reg.count} {m : KernelData}
    (hlt : (w[5].get 64).toNat < (w[3].get 64).toNat) :
    ∃ w', (finiAt 2 (Fn.__libc_exit_fini.b2 π) w m).blockStep img =
      .next (finiAt 1 (Fn.__libc_exit_fini.b1 π) w' m) ∧ VM.RegistersKeptBut [16] w w' := by
  have hc : (cmpSpec (w[5].get 64) (w[3].get 64)).CF = true := by
    show decide _ = true
    exact decide_eq_true hlt
  refine ⟨?w, ?step, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__libc_exit_fini.b2_eval]
    simp only [hc, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func hF,
      Fn.__libc_exit_fini.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case keep => program_kept_but

theorem exitFini_test_exit {w : CFG.Values Value Reg.count} {m : KernelData}
    (hge : ¬(w[5].get 64).toNat < (w[3].get 64).toNat) :
    ∃ w', (finiAt 2 (Fn.__libc_exit_fini.b2 π) w m).blockStep img =
      .next (finiAt 3 (Fn.__libc_exit_fini.b3 π) w' m) ∧ VM.RegistersKeptBut [16] w w' := by
  have hc : (cmpSpec (w[5].get 64) (w[3].get 64)).CF = false := by
    show decide _ = false
    exact decide_eq_false hge
  refine ⟨?w, ?step, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__libc_exit_fini.b2_eval]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local,
      Thread.enter_of_func hF, Fn.__libc_exit_fini.ir, Table.reduceGet?, Option.map_some,
      Thread.Outcome.ofOption_some]
    rfl
  case keep => program_kept_but

theorem exitFini_call {w : CFG.Values Value Reg.count} {m : KernelData} {a : BitVec 64} {g : Sym}
    (hw : Writable img.code m (w[4].get 64 - 8) 8) (hr : Readable m (w[3].get 64 - 8) 8)
    (ha : memLoad m (w[3].get 64 - 8) 64 = a) (hlow : a.toNat < Memory.userLimit)
    (hg : img.fnAt a = some g) :
    ∃ args, (finiAt 1 (Fn.__libc_exit_fini.b1 π) w m).blockStep img =
        .ofOption (Thread.enterFn img g args
          (memStore m (w[4].get 64 - 8) (π.pc Fn.__libc_exit_fini.code 9))
          [.call "__libc_exit_fini" 2 (some ⟨64, π.pc Fn.__libc_exit_fini.code 9⟩)]) ∧
      args[3] = ⟨64, w[3].get 64 - 8⟩ ∧ args[4] = ⟨64, w[4].get 64 - 8⟩ ∧
      VM.RegistersKeptBut [0, 3, 4] w args := by
  subst ha
  refine ⟨?args, ?step, ?a3, ?a4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__libc_exit_fini.b1_eval]
    simp only [hw, hr, hlow, and_self, ↓reduceIte]
    rw [Thread.transfer_call_dyn_of (hk := rfl)]
    rw [show dynAddr _ = memLoad m (w[3].get 64 - 8) 64 from rfl, Thread.enterAt_of_fnAt hg, pc9]
  case a3 => rfl
  case a4 => rfl
  case keep => program_kept_but

omit hF in
theorem exitFini_tail {w : CFG.Values Value Reg.count} {m : KernelData}
    (h8 : Readable m (w[4].get 64 + 8) 8) (h16 : Readable m (w[4].get 64 + 16) 8) :
    ∃ args, (finiAt 3 (Fn.__libc_exit_fini.b3 π) w m).cursor.finish (dialect img.code) =
        .jump ⟨.fn "_fini", args, m⟩ ∧
      args[3] = ⟨64, memLoad m (w[4].get 64 + 8) 64⟩ ∧ args[4] = ⟨64, w[4].get 64 + 24⟩ ∧
      args[5] = ⟨64, memLoad m (w[4].get 64 + 16) 64⟩ ∧ VM.RegistersKeptBut [0, 3, 4, 5] w args := by
  refine ⟨?args, ?fin, ?a3, ?a4, ?a5, ?keep⟩
  case fin =>
    show (Fn.__libc_exit_fini.b3 π).eval (dialect img.code) w m = _
    rw [Fn.__libc_exit_fini.b3_eval]
    simp only [h8, h16, ↓reduceIte]
    rfl
  case a3 => rfl
  case a4 => rfl
  case a5 => rfl
  case keep => program_kept_but

end Blocks

def LoopInv (π : Placement) (s : ExitFiniSyms) (c : LibcExitFiniCall) (l : List (BitVec 64))
    (z : Nat) (t : Thread KernelData) : Prop :=
  ∃ k w m, l = (c.entries.take k).reverse ∧ t = finiAt 2 (Fn.__libc_exit_fini.b2 π) w m ∧
    LoopAt s c k w m ∧ c.effects.observe m = z

section Run

variable (hF : img.func "__libc_exit_fini" = some (Fn.__libc_exit_fini.ir π))
  (hplaced : Fn.__libc_exit_fini.code.Placed π img.code) {c : LibcExitFiniCall}
  (h : LibcExitFiniOk img img.code (ExitFiniSyms.of π) c)
include hF hplaced h

theorem exitFini_iter : ∀ a ∈ c.entries, ∀ rest z t, LoopInv π (ExitFiniSyms.of π) c (a :: rest) z t →
    ∀ g, img.fnAt a = some g →
      ∃ u args m frames, Thread.Reaches img t u ∧
        c.effects.observe m = z ∧ (c.effects.spec a img.code c.hook).pre (args, m) args m ∧
        Thread.enterFn img g args m frames = some u ∧
        ∀ o, (c.effects.spec a img.code c.hook).post (args, m) o →
          ∃ v, Thread.ret img frames o = .next v ∧
            LoopInv π (ExitFiniSyms.of π) c rest (c.effects.observe o.store) v := by
  intro a ha rest z t ⟨k, w, m, hl, ht, hL, hz⟩ g hg
  subst ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => simp at hl
    | succ j => exact ⟨j, rfl⟩
  have hj : j < c.entries.length := hL.le
  have hsplit : (c.entries.take (j + 1)).reverse = c.entries[j] :: (c.entries.take j).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [hsplit] at hl
  obtain ⟨rfl, rfl⟩ := List.cons.inj hl
  have hlow := h.array.2.1.1
  have hbx : w[3].get 64 - 8 = (ExitFiniSyms.of π).start + BitVec.ofNat 64 (8 * j) := by
    rw [hL.rbx]
    bv_omega
  have hlt : (w[5].get 64).toNat < (w[3].get 64).toNat := by
    rw [hL.rbp, hL.rbx, toNat_word hlow hL.le]
    omega
  obtain ⟨w1, s1, k1⟩ := exitFini_test_next hF (m := m) hlt
  have e3 : w1[3] = w[3] := k1.get 3 (by decide) (by decide)
  have e4 : w1[4] = w[4] := k1.get 4 (by decide) (by decide)
  have hk := kept_all hL.mem
  have p32 := h.pushes (c.rsp - 32, 8) (by simp [LibcExitFiniCall.pushes])
  have hr32 : w1[4].get 64 - 8 = c.rsp - 32 := by
    rw [e4, hL.rsp]
    bv_omega
  obtain ⟨wrd, ld⟩ := word_load h hL.mem hj
  obtain ⟨-, hlowa, -⟩ := h.array.2.2 j hj
  obtain ⟨args, s2, a3, a4, k2⟩ := exitFini_call hF (w := w1) (m := m)
    (by rw [hr32]; exact hk.writable p32.2) (by rw [e3, hbx]; exact wrd)
    (by rw [e3, hbx]; exact ld) hlowa hg
  rw [hr32] at s2
  have a4' : args[4].get 64 = c.rsp - 32 := by rw [a4, Value.get_mk64, hr32]
  have hm' : KeptApart (pushed c) (memStore m (c.rsp - 32) (π.pc Fn.__libc_exit_fini.code 9))
      (loopWrites c) :=
    (hL.mem.trans (KeptApart.store _ _ _)).mono fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hx
      · rw [List.mem_singleton.mp hx]; exact List.mem_cons_self ..
  have hk' := kept_all hm'
  have hret : memLoad (memStore m (c.rsp - 32) (π.pc Fn.__libc_exit_fini.code 9)) (c.rsp - 32) 64 =
      π.pc Fn.__libc_exit_fini.code 9 :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ (hk.writable p32.2)
  obtain ⟨g', hg', sat⟩ := h.entriesAct _ ha
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  have pre : (c.effects.spec c.entries[j] img.code c.hook).pre
      (args, memStore m (c.rsp - 32) (π.pc Fn.__libc_exit_fini.code 9)) args
      (memStore m (c.rsp - 32) (π.pc Fn.__libc_exit_fini.code 9)) := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k2.get 22 (by decide) (by decide), k1.get 22 (by decide) (by decide),
        hL.kept.get 22 (by decide) (by decide)]
      exact h.df
    · rw [a4']
      have := h.aligned
      bv_omega
    · rw [a4']; exact hk'.readable p32.1
    · rw [a4', hret]; exact pc9_low hplaced h.codeLow
    · intro x hx
      rw [a4'] at hx
      have := h.hookWrites x (List.mem_append_left _ hx)
      exact ⟨hk'.readable this.1, hk'.writable this.2⟩
    · intro r hr
      exact reads_kept h hm' hr
    · apply RegsWide.calleeSavedNumbers_of_get
      · rw [a3, Value.get_mk64]
      · rw [k2.get 5 (by decide) (by decide), k1.get 5 (by decide) (by decide)]; exact hL.wide.2
      · rw [k2.get 12 (by decide) (by decide), k1.get 12 (by decide) (by decide),
          hL.kept.get 12 (by decide) (by decide)]
        exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
      · rw [k2.get 13 (by decide) (by decide), k1.get 13 (by decide) (by decide),
          hL.kept.get 13 (by decide) (by decide)]
        exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
      · rw [k2.get 14 (by decide) (by decide), k1.get 14 (by decide) (by decide),
          hL.kept.get 14 (by decide) (by decide)]
        exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
      · rw [k2.get 15 (by decide) (by decide), k1.get 15 (by decide) (by decide),
          hL.kept.get 15 (by decide) (by decide)]
        exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [a4']; exact h.hookStack.of_kept hk'
  obtain ⟨-, -, u, -, hent, -, -⟩ := sat.under pre
    [.call "__libc_exit_fini" 2 (some ⟨64, π.pc Fn.__libc_exit_fini.code 9⟩)]
  refine ⟨u, args, _, _, .step s1 (.step (show Thread.blockStep img _ = .next u by rw [s2, hent]; rfl)
    (.refl _)), ?_, pre, hent, ?_⟩
  ·
    rw [← hz]
    exact h.frame m _ hk.space ((KeptApart.store _ _ _).mono fun x hx => by
      rw [List.mem_singleton.mp hx]; simp [LibcExitFiniCall.pushes])
  · rintro o ⟨⟨o4, okept, otag, omem⟩, -⟩
    have acc : Frame.accepts (some ⟨64, π.pc Fn.__libc_exit_fini.code 9⟩) o.tag = true := by
      rw [otag]
      show Frame.accepts _ (some ⟨64, memLoad _ (args[4].get 64) 64⟩) = true
      rw [a4', hret]
      simp
    refine ⟨_, ret_call_next img "__libc_exit_fini" 2 _ [] o _ _ acc hF rfl, j, o.values, o.store,
      rfl, rfl, ⟨Nat.le_of_lt hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [okept.get 3 (by decide) (by decide), a3, Value.get_mk64, e3, hbx]
    · rw [o4, Value.get_mk64, a4']
      bv_omega
    · rw [okept.get 5 (by decide) (by decide), k2.get 5 (by decide) (by decide),
        k1.get 5 (by decide) (by decide)]
      exact hL.rbp
    · intro i hi
      have hc : i ∈ calleeSaved := by revert i; decide
      rw [okept i hc]
      rw [k2 i (by revert i; decide), k1 i (by revert i; decide)]
      exact hL.kept i hi
    · rw [a4'] at omem
      exact (hm'.trans omem).mono fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hx
        · exact List.mem_cons_of_mem _ hx
    · refine ⟨by rw [okept.get 3 (by decide) (by decide), a3, Value.get_mk64], ?_⟩
      rw [okept.get 5 (by decide) (by decide), k2.get 5 (by decide) (by decide),
        k1.get 5 (by decide) (by decide)]
      exact hL.wide.2

theorem exitFini_run :
    ∃ o, Thread.Exec img (finiAt 0 (Fn.__libc_exit_fini.b0 π) c.args c.mem) o ∧
      (libcExitFiniSpec img (ExitFiniSyms.of π)).post c o := by
  have p8 := h.pushes (c.rsp - 8, 8) (by simp [LibcExitFiniCall.pushes])
  have p16 := h.pushes (c.rsp - 16, 8) (by simp [LibcExitFiniCall.pushes])
  obtain ⟨w0, s0, r3, r4, r5, k0, w3w, w5w⟩ := exitFini_entry hF hplaced p8.2 (p16.2.memStore _ _)
  have init : LoopInv π (ExitFiniSyms.of π) c c.entries.reverse (c.effects.observe c.mem)
      (finiAt 2 (Fn.__libc_exit_fini.b2 π) w0 (pushed c)) := by
    refine ⟨c.entries.length, w0, pushed c, by rw [List.take_length], rfl,
      ⟨Nat.le_refl _, ?_, r4, r5, ?_, KeptApart.refl _ _, Value.eq_of_width w3w, Value.eq_of_width w5w⟩, ?_⟩
    · rw [r3]; exact h.array.1
    · exact k0.preserved (by decide)
    · exact h.frame c.mem _ rfl ((pushed_kept c).mono fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [LibcExitFiniCall.pushes])
  obtain ⟨v, reach, k, w, m, hl, rfl, hL, hz⟩ :=
    hookArray_reaches (backwards := true) (E := c.effects) (At := LoopInv π (ExitFiniSyms.of π) c)
      h.array
      (fun a ha g hg _ => by
        obtain ⟨g', hg', sat⟩ := h.entriesAct a ha
        obtain rfl := Option.some.inj (hg.symm.trans hg')
        exact sat)
      (exitFini_iter hF hplaced h) _ _ init
  have hk0 : k = 0 := by
    have hle := hL.le
    rcases List.take_eq_nil_iff.mp (List.reverse_eq_nil_iff.mp hl.symm) with h0 | h0
    · exact h0
    · rw [h0] at hle; simpa using hle
  subst hk0
  have hge : ¬(w[5].get 64).toNat < (w[3].get 64).toNat := by
    rw [hL.rbp, hL.rbx]
    simp
  obtain ⟨w3, s3, k3⟩ := exitFini_test_exit hF (m := m) hge
  have e4 : w3[4] = w[4] := k3.get 4 (by decide) (by decide)
  obtain ⟨r8, r16, l8, l16⟩ := saved_load h hL.mem
  have hk := kept_all hL.mem
  have q16 : w3[4].get 64 + 8 = c.rsp - 16 := by rw [e4, hL.rsp]; bv_omega
  have q8 : w3[4].get 64 + 16 = c.rsp - 8 := by rw [e4, hL.rsp]; bv_omega
  have q0 : w3[4].get 64 + 24 = c.rsp := by rw [e4, hL.rsp]; bv_omega
  obtain ⟨args, fin, a3, a4, a5, kt⟩ :=
    exitFini_tail (img := img) (w := w3) (m := m) (by rw [q16]; exact r16) (by rw [q8]; exact r8)
  have a4' : args[4].get 64 = c.rsp := by rw [a4, Value.get_mk64, q0]
  have lret : memLoad m c.rsp 64 = memLoad c.mem c.rsp 64 :=
    load_kept h hL.mem (by simp) h.ret
  have pre : (c.effects.spec (ExitFiniSyms.of π).fini img.code c.hook).pre (args, m) args m := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kt.get 22 (by decide) (by decide), k3.get 22 (by decide) (by decide),
        hL.kept.get 22 (by decide) (by decide)]
      exact h.df
    · rw [a4']; exact h.aligned
    · rw [a4']; exact hk.readable h.ret
    · rw [a4', lret]; exact h.retLow
    · intro x hx
      rw [a4'] at hx
      have := h.hookWrites x (List.mem_append_right _ hx)
      exact ⟨hk.readable this.1, hk.writable this.2⟩
    · intro r hr
      exact reads_kept h hL.mem hr
    · apply RegsWide.calleeSavedNumbers_of_get
      · rw [a3, Value.get_mk64]
      · rw [a5, Value.get_mk64]
      · rw [kt.get 12 (by decide) (by decide), k3.get 12 (by decide) (by decide),
          hL.kept.get 12 (by decide) (by decide)]
        exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
      · rw [kt.get 13 (by decide) (by decide), k3.get 13 (by decide) (by decide),
          hL.kept.get 13 (by decide) (by decide)]
        exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
      · rw [kt.get 14 (by decide) (by decide), k3.get 14 (by decide) (by decide),
          hL.kept.get 14 (by decide) (by decide)]
        exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
      · rw [kt.get 15 (by decide) (by decide), k3.get 15 (by decide) (by decide),
          hL.kept.get 15 (by decide) (by decide)]
        exact h.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [a4']; exact h.finiStack.of_kept hk
  obtain ⟨o, ⟨⟨o4, okept, otag, omem⟩, oobs⟩, exec⟩ := Satisfies.tail_exec h.finiAct hF fin pre rfl
  have run : Thread.Reaches img (finiAt 0 (Fn.__libc_exit_fini.b0 π) c.args c.mem)
      (finiAt 3 (Fn.__libc_exit_fini.b3 π) w3 m) :=
    .step s0 (reach.trans (.step s3 (.refl _)))
  refine ⟨o, run.exec exec, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o4, a4']
  · have hargs : VM.RegistersPreserved calleeSaved c.args args := by
      intro i hi
      by_cases i3 : i.val = 3
      · obtain ⟨iv, hiv⟩ := i
        simp only at i3
        subst i3
        show args[3] = c.args[3]
        rw [a3, q16, l16]
        exact (h.wide.get (r := 3) (by simp [Activation.calleeSavedNumbers]) (by decide)).symm
      by_cases i5 : i.val = 5
      · obtain ⟨iv, hiv⟩ := i
        simp only at i5
        subst i5
        show args[5] = c.args[5]
        rw [a5, q8, l8]
        exact (h.wide.get (r := 5) (by simp [Activation.calleeSavedNumbers]) (by decide)).symm
      rw [kt i (by revert i; decide), k3 i (by revert i; decide)]
      exact hL.kept i (by revert i; decide)
    exact hargs.trans okept
  · rw [otag, a4', lret]
  · rw [a4'] at omem
    refine ((hk.trans omem).mono fun x hx => ?_)
    simp only [exitFiniWrites, loopWrites, LibcExitFiniCall.hookWrites, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with ((hx | hx) | hx | hx) | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr hx)))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · rw [oobs, hz, FinalizerEffects.result]
    simp [List.foldl_reverse]

end Run

end LibcExitFini

open LibcExitFini in
@[vm_spec "__libc_exit_fini"]
theorem libcExitFini_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn, π⟩)
    (hplaced : Fn.__libc_exit_fini.code.Placed π img.code)
    (_linked : libcExitFiniEnv.Linked π img.code) (_holds : libcExitFiniEnv.Holds img π) :
    Satisfies img "__libc_exit_fini" (libcExitFiniSpec img (ExitFiniSyms.of π)) := by
  have hF := Image.func_of_entry entry
  rintro c _ _ ⟨rfl, rfl, h⟩
  obtain ⟨o, exec, post⟩ := exitFini_run hF hplaced h
  exact ⟨_, o, (Thread.enterFn_of_func hF _ _ _).trans (Thread.enter_of_blocks hF rfl _ _ _),
    exec, post⟩

example : LibcExitFiniContract := libcExitFini_satisfies

end LinuxUserProofs.Musl
