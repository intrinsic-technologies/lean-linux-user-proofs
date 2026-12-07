import LinuxUserProofs.Musl.LibcStartInit.Spec
import LinuxUserProofs.Memory.Location

namespace LinuxUserProofs.Musl.LibcStartInit

private theorem modPage (A : Nat) : A % (2^64) % 4096 = A % 4096 :=
  Nat.mod_mod_of_dvd A ⟨2^52, by decide⟩

private theorem addPage (x y : BitVec 64) : (x + y).toNat % 4096 = (x.toNat + y.toNat) % 4096 := by
  rw [BitVec.toNat_add, modPage]

private theorem subPage (r : BitVec 64) {b : Nat} (hb : b < 4096) :
    (r - BitVec.ofNat 64 b).toNat % 4096 = (r.toNat + (4096 - b)) % 4096 := by
  rw [BitVec.toNat_sub, modPage, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b) (by omega)]
  have e : 2^64 - b + r.toNat = (r.toNat + (4096 - b)) + 4096 * (2^52 - 1) := by omega
  rw [e, Nat.add_mul_mod_self_left]

private theorem wordPage (r : BitVec 64) {b i : Nat} (hb : b < 4096) (hi : i < 8) :
    (r - BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat % 4096 =
      ((r.toNat + (4096 - b)) % 4096 + i) % 4096 := by
  rw [addPage, Nat.add_mod, subPage r hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (a := i) (by omega)]

theorem frame_offsets (r : BitVec 64) :
    r - 32 + 8 = r - 24 ∧ r - 24 - 8 = r - 32 ∧ r - 24 + 8 = r - 16 ∧ r - 24 + 16 = r - 8 ∧
      r - 24 + 24 = r ∧ r - 24 + 32 = r + 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem hook_aligned (r : BitVec 64) (h : (r + 8).toNat % 16 = 0) : (r - 32 + 8).toNat % 16 = 0 := by
  bv_omega

theorem toNat_add_le {a : BitVec 64} {k : Nat} (h : a.toNat + k ≤ LinuxUserProofs.Memory.userLimit) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold LinuxUserProofs.Memory.userLimit at h
  rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cursor_next (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (8 * k) + 8 = a + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
    Nat.mul_succ]

end LinuxUserProofs.Musl.LibcStartInit

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated

namespace LibcStartInit

open Fn.__libc_start_init

theorem apart_near (m : KernelData) (r : BitVec 64) {a b : Nat} (hab : a + 8 ≤ b) (hb : b + 8 ≤ 4096) :
    Apart m (r - BitVec.ofNat 64 b) 8 (r - BitVec.ofNat 64 a) 8 := by
  intro i hi j hj cell left
  refine Memory.location_ne_of_offset_ne _ _ _ ?_ cell left
  rw [show BackingStore.pageSize = 4096 from rfl, wordPage r (by omega) hi, wordPage r (by omega) hj]
  omega

theorem pc8 (π : Placement) : π.pc code 7 + 2 = π.pc code 8 := by
  simp only [Placement.pc, BitVec.add_assoc]
  rfl

variable {img : Image KernelData} {π : Placement}

abbrev initAt (b : Nat) (body : Body KernelData) (v : CFG.Values Value Reg.count)
    (m : KernelData) : Thread KernelData :=
  ⟨"__libc_start_init", b, 0, ⟨v, body, m⟩, []⟩

noncomputable def pushed (c : LibcStartInitCall) (π : Placement) : KernelData :=
  memStore (memStore (memStore c.mem (c.rsp - 8) (c.args[5].get 64)) (c.rsp - 16)
    (c.args[3].get 64)) (c.rsp - 32) (π.pc code 4)

theorem push_writable {code : CodeMap} {s : StartInitSyms} {c : LibcStartInitCall}
    (ok : LibcStartInitOk img code s c) {k : BitVec 64} (hk : k ∈ [8, 16, 32]) :
    Writable code c.mem (c.rsp - k) 8 ∧ Readable c.mem (c.rsp - k) 8 := by
  have := ok.pushes (c.rsp - k, 8) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp [LibcStartInitCall.pushes])
  exact ⟨this.2, this.1⟩

theorem entry_step (hF : img.func "__libc_start_init" = some (ir π)) {s : StartInitSyms}
    {c : LibcStartInitCall} (ok : LibcStartInitOk img img.code s c) :
    ∃ a, (initAt 0 (b0 π) c.args c.mem).blockStep img =
        .ofOption (Thread.enterFn img "_init" a (pushed c π)
          [.call "__libc_start_init" 1 (some ⟨64, π.pc code 4⟩)]) ∧
      a[4] = ⟨64, c.rsp - 32⟩ ∧ RegistersKeptBut [4] c.args a := by
  have w8 := (push_writable ok (k := 8) (by simp)).1
  have w16 := (push_writable ok (k := 16) (by simp)).1
  have w32 := (push_writable ok (k := 32) (by simp)).1
  refine ⟨?a, ?step, ?rsp, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, b0_eval]
    simp only [w8, w16, w32, Writable.memStore, ↓reduceIte]
    rw [Thread.transfer_call_fn_of _ _ _ _ _ _ _ rfl]
    rfl
  case rsp => rfl
  case keep => program_kept_but

theorem bounds (hplaced : code.Placed π img.code) :
    (π.rel32 code 1).signExtend 64 = π.sym "__init_array_start" ∧
      (π.rel32 code 2).signExtend 64 = π.sym "__init_array_end" :=
  ⟨(hplaced.abs32s_eq_sym (r := 1) (rl := ⟨0xe, .abs32s, "__init_array_start", 0⟩) rfl rfl).trans
      (BitVec.add_zero _),
    (hplaced.abs32s_eq_sym (r := 2) (rl := ⟨0x15, .abs32s, "__init_array_end", 0⟩) rfl rfl).trans
      (BitVec.add_zero _)⟩

theorem bounds_step (hF : img.func "__libc_start_init" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) :
    ∃ w, (initAt 1 (b1 π) v m).blockStep img = .next (initAt 4 (b4 π) w m) ∧
      w[3] = ⟨64, (π.rel32 code 1).signExtend 64⟩ ∧ w[5] = ⟨64, (π.rel32 code 2).signExtend 64⟩ ∧
      RegistersKeptBut [3, 5] v w := by
  refine ⟨?w, ?step, ?rbx, ?rbp, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, b1_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func hF, ir, Table.reduceGet?,
      Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case rbx => rfl
  case rbp => rfl
  case keep => program_kept_but

set_option linter.unusedSimpArgs false in
theorem test_step (hF : img.func "__libc_start_init" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) (P : Bool)
    (hP : P = decide ((v[3].get 64).toNat < (v[5].get 64).toNat)) :
    ∃ w, (initAt 4 (b4 π) v m).blockStep img =
        .next (if P then initAt 2 (b2 π) w m else initAt 5 (b5 π) w m) ∧
      RegistersKeptBut [16] v w := by
  have cf : (cmpSpec (v[3].get 64) (v[5].get 64)).CF = P := hP ▸ rfl
  cases P
  · refine ⟨?w0, ?step0, ?keep0⟩
    case step0 =>
      rw [Thread.blockStep_enter hF, b4_eval]
      simp only [cf, Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local,
        Thread.enter_of_func hF, ir, Table.reduceGet?, Option.map_some,
        Thread.Outcome.ofOption_some]
      rfl
    case keep0 => program_kept_but
  · refine ⟨?w1, ?step1, ?keep1⟩
    case step1 =>
      rw [Thread.blockStep_enter hF, b4_eval]
      simp only [cf, Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local,
        Thread.enter_of_func hF, ir, Table.reduceGet?, Option.map_some,
        Thread.Outcome.ofOption_some]
      rfl
    case keep1 => program_kept_but

theorem call_step (hF : img.func "__libc_start_init" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData)
    (hw : Writable img.code m (v[4].get 64 - 8) 8) (hr : Readable m (v[3].get 64) 8)
    (hlow : (memLoad m (v[3].get 64) 64).toNat < Memory.userLimit) :
    ∃ a, (initAt 2 (b2 π) v m).blockStep img =
        .ofOption (Thread.enterAt img (memLoad m (v[3].get 64) 64) a
          (memStore m (v[4].get 64 - 8) (π.pc code 8))
          [.call "__libc_start_init" 3 (some ⟨64, π.pc code 8⟩)]) ∧
      a[4] = ⟨64, v[4].get 64 - 8⟩ ∧ RegistersKeptBut [4] v a := by
  refine ⟨?a, ?step, ?rsp, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, b2_eval]
    simp only [hw, hr, hlow, and_self, ↓reduceIte]
    rw [Thread.transfer_call_dyn_of (hk := rfl), pc8]
    rfl
  case rsp => rfl
  case keep => program_kept_but

theorem next_step (hF : img.func "__libc_start_init" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) :
    ∃ w, (initAt 3 (b3 π) v m).blockStep img = .next (initAt 4 (b4 π) w m) ∧
      w[3] = ⟨64, v[3].get 64 + 8⟩ ∧ RegistersKeptBut [3] v w := by
  refine ⟨?w, ?step, ?rbx, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, b3_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func hF, ir, Table.reduceGet?,
      Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case rbx => rfl
  case keep => program_kept_but

theorem exit_step (hF : img.func "__libc_start_init" = some (ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData)
    (r8 : Readable m (v[4].get 64 + 8) 8) (r16 : Readable m (v[4].get 64 + 16) 8)
    (r24 : Readable m (v[4].get 64 + 24) 8)
    (low : (memLoad m (v[4].get 64 + 24) 64).toNat < Memory.userLimit) :
    ∃ o, (initAt 5 (b5 π) v m).blockStep img = .done o ∧
      o.values[3] = ⟨64, memLoad m (v[4].get 64 + 8) 64⟩ ∧
      o.values[4] = ⟨64, v[4].get 64 + 32⟩ ∧
      o.values[5] = ⟨64, memLoad m (v[4].get 64 + 16) 64⟩ ∧
      RegistersKeptBut [3, 4, 5] v o.values ∧
      o.tag = some ⟨64, memLoad m (v[4].get 64 + 24) 64⟩ ∧ o.store = m := by
  refine ⟨?o, ?step, ?rbx, ?rsp, ?rbp, ?keep, ?tag, ?store⟩
  case step =>
    rw [Thread.blockStep_enter hF, b5_eval]
    simp only [r8, r16, r24, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  case keep => program_kept_but
  all_goals rfl

section Frame

variable {code : CodeMap} {s : StartInitSyms} {c : LibcStartInitCall}

theorem slots_apart (m : KernelData) (r : BitVec 64) :
    Apart m (r - 16) 8 (r - 32) 8 ∧ Apart m (r - 8) 8 (r - 32) 8 ∧ Apart m (r - 8) 8 (r - 16) 8 :=
  ⟨apart_near m r (a := 16) (b := 32) (by omega) (by omega) |>.symm,
    apart_near m r (a := 8) (b := 32) (by omega) (by omega) |>.symm,
    apart_near m r (a := 8) (b := 16) (by omega) (by omega) |>.symm⟩

theorem kept_load (ok : LibcStartInitOk img code s c) {m : KernelData}
    (hm : KeptApart c.mem m (c.pushes ++ c.hookWrites)) {x : BitVec 64}
    (hx : x ∈ [c.rsp] ++ c.arrayWords s ++ c.hook.reads.map Prod.fst) (hr : Readable c.mem x 8) :
    memLoad m x 64 = memLoad c.mem x 64 := by
  refine hm.load hr fun w hw => ?_
  rcases List.mem_append.mp hw with hw | hw
  · exact ok.pushesApart x hx w hw
  · refine ok.hooksApart x ?_ w hw
    simp only [LibcStartInitCall.saved, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · left; left; simp only [List.mem_singleton] at hx; simp [hx]
    · left; right; exact hx
    · right; exact hx

theorem saved_load (ok : LibcStartInitOk img code s c) {m o : KernelData}
    (hm : KeptApart c.mem m (c.pushes ++ c.hookWrites)) {ret : BitVec 64}
    (ho : KeptApart (memStore m (c.rsp - 32) ret) o c.hookWrites) {k : BitVec 64}
    (hk : k = 16 ∨ k = 8) : memLoad o (c.rsp - k) 64 = memLoad m (c.rsp - k) 64 := by
  have r : Readable c.mem (c.rsp - k) 8 :=
    (push_writable ok (k := k) (by rcases hk with rfl | rfl <;> simp)).2
  have hs : KeptApart c.mem (memStore m (c.rsp - 32) ret) (c.pushes ++ c.hookWrites) :=
    (hm.trans (KeptApart.store _ _ _)).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · simp only [List.mem_singleton] at hw
        subst hw
        simp [LibcStartInitCall.pushes]
  have near : Apart m (c.rsp - k) 8 (c.rsp - 32) 8 := by
    rcases hk with rfl | rfl
    · exact (slots_apart m c.rsp).1
    · exact (slots_apart m c.rsp).2.1
  rw [ho.load (hs.readable r) fun w hw => hs.apart (ok.hooksApart _ (by
      rcases hk with rfl | rfl <;> simp [LibcStartInitCall.saved]) w hw)]
  exact memLoad_memStore_apart_kernel m ret r.1 near

theorem hook_call (ok : LibcStartInitOk img code s c) (A : BitVec 64) {m : KernelData}
    (hm : KeptApart c.mem m (c.pushes ++ c.hookWrites)) {a : CFG.Values Value Reg.count}
    (a4 : a[4] = ⟨64, c.rsp - 32⟩) (a22 : a[22].get 1 = 0) (awide : RegsWide Activation.calleeSavedNumbers a)
    {ret : BitVec 64} (hret : ret.toNat < Memory.userLimit) :
    (c.effects.spec A code c.hook).pre (a, memStore m (c.rsp - 32) ret) a
        (memStore m (c.rsp - 32) ret) ∧
      ∀ o, (c.effects.spec A code c.hook).post (a, memStore m (c.rsp - 32) ret) o →
        o.values[4] = ⟨64, c.rsp - 24⟩ ∧ RegistersPreserved calleeSaved a o.values ∧
        o.tag = some ⟨64, ret⟩ ∧ KeptApart c.mem o.store (c.pushes ++ c.hookWrites) ∧
        memLoad o.store (c.rsp - 16) 64 = memLoad m (c.rsp - 16) 64 ∧
        memLoad o.store (c.rsp - 8) 64 = memLoad m (c.rsp - 8) 64 ∧
        c.effects.observe o.store = c.effects.applyHook A (c.effects.observe m) := by
  have a4' : a[4].get 64 = c.rsp - 32 := by rw [a4]; exact Value.get_mk64 _
  obtain ⟨w32, r32⟩ := push_writable ok (k := 32) (by simp)
  have w32m : Writable code m (c.rsp - 32) 8 := hm.writable w32
  have store : KeptApart m (memStore m (c.rsp - 32) ret) c.pushes :=
    (KeptApart.store _ _ _).mono fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw; simp [LibcStartInitCall.pushes]
  have hs : KeptApart c.mem (memStore m (c.rsp - 32) ret) (c.pushes ++ c.hookWrites) :=
    (hm.trans store).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  have back : memLoad (memStore m (c.rsp - 32) ret) (c.rsp - 32) 64 = ret :=
    memLoad_memStore_kernel code m _ (by decide) (by decide) ret w32m
  refine ⟨?pre, ?post⟩
  case pre =>
    refine ⟨rfl, rfl, a22, ?_, ?_, ?_, ?_, ?_, awide, ?_⟩
    · rw [a4']; exact hook_aligned _ ok.aligned
    · rw [a4']; exact hs.readable r32
    · rw [a4', back]; exact hret
    · intro w hw
      rw [a4'] at hw
      have := ok.hookWrites w hw
      exact ⟨hs.readable this.1, hs.writable this.2⟩
    · intro r hr
      have := ok.hookReads r hr
      refine ⟨hs.readable this.1, ?_⟩
      rw [kept_load ok hs (by simp only [List.mem_append, List.mem_map]; exact .inr ⟨r, hr, rfl⟩)
        this.1]
      exact this.2
    · rw [a4']; exact ok.hookStack.of_kept hs
  case post =>
    rintro o ⟨⟨o4, okept, otag, omem⟩, oobs⟩
    have omem' : KeptApart (memStore m (c.rsp - 32) ret) o.store c.hookWrites := by
      have := omem; rw [a4'] at this; exact this
    refine ⟨?_, okept, ?_, ?_, saved_load ok hm omem' (.inl rfl), saved_load ok hm omem' (.inr rfl),
      ?_⟩
    · rw [o4]; show (⟨64, a[4].get 64 + 8⟩ : Value) = _; rw [a4', (frame_offsets _).1]
    · rw [otag]; show some (⟨64, memLoad _ (a[4].get 64) 64⟩ : Value) = _; rw [a4', back]
    · exact (hs.trans omem').mono fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hw
        · exact List.mem_append_right _ hw
    · rw [oobs]
      show c.effects.applyHook A (c.effects.observe (memStore m (c.rsp - 32) ret)) = _
      rw [ok.frame m _ hm.space store]

theorem rets_low (hplaced : Fn.__libc_start_init.code.Placed π img.code)
    (hlow : ∀ x ∈ img.code, x.1.toNat < Memory.userLimit) :
    (π.pc Fn.__libc_start_init.code 4).toNat < Memory.userLimit ∧
      (π.pc Fn.__libc_start_init.code 8).toNat < Memory.userLimit := by
  constructor
  · have := hlow _ (hplaced.instr_bytes (j := 4) (bytes := [0x48]) rfl _
      (mem_codeRange _ [0x48] 0 (by simp)))
    simpa using this
  · have := hlow _ (hplaced.instr_bytes (j := 8) (bytes := [0x48]) rfl _
      (mem_codeRange _ [0x48] 0 (by simp)))
    simpa using this

end Frame

structure LoopAt (s : StartInitSyms) (c : LibcStartInitCall) (done : List (BitVec 64))
    (w : CFG.Values Value Reg.count) (m : KernelData) : Prop where
  rbx : w[3].get 64 = s.start + BitVec.ofNat 64 (8 * done.length)
  rbp : w[5].get 64 = s.stop
  rsp : w[4].get 64 = c.rsp - 24
  kept : RegistersPreserved [12, 13, 14, 15, 22, 39, 50, 51, 53] c.args w
  mem : KeptApart c.mem m (c.pushes ++ c.hookWrites)
  savedRbx : memLoad m (c.rsp - 16) 64 = c.args[3].get 64
  savedRbp : memLoad m (c.rsp - 8) 64 = c.args[5].get 64
  wide : w[3] = ⟨64, w[3].get 64⟩ ∧ w[5] = ⟨64, w[5].get 64⟩
  obs : c.effects.observe m =
    done.foldl (fun st a => c.effects.applyHook a st) (c.effects.applyHook s.init (c.effects.observe c.mem))

section Loop

variable {s : StartInitSyms} {c : LibcStartInitCall}

theorem cursor_toNat (ok : LibcStartInitOk img img.code s c) {i : Nat} (hi : i ≤ c.entries.length) :
    (s.start + BitVec.ofNat 64 (8 * i)).toNat = s.start.toNat + 8 * i :=
  toNat_add_le (by have := ok.array.2.1.1; omega)

theorem loop_step (hF : img.func "__libc_start_init" = some (ir π))
    (hplaced : Fn.__libc_start_init.code.Placed π img.code)
    (ok : LibcStartInitOk img img.code s c) {done rest : List (BitVec 64)} {a : BitVec 64}
    (hsplit : done ++ a :: rest = c.entries) {w : CFG.Values Value Reg.count} {m : KernelData}
    (hl : LoopAt s c done w m) :
    ∃ w' m', Thread.Reaches img (initAt 4 (b4 π) w m) (initAt 4 (b4 π) w' m') ∧
      LoopAt s c (done ++ [a]) w' m' := by
  have hlen : done.length < c.entries.length := by rw [← hsplit]; simp
  have hat : c.entries[done.length] = a := by simp [← hsplit]
  obtain ⟨hstop, hread, harr⟩ := ok.array
  have below : (w[3].get 64).toNat < (w[5].get 64).toNat := by
    rw [hl.rbx, hl.rbp, hstop, cursor_toNat ok (Nat.le_of_lt hlen), cursor_toNat ok (Nat.le_refl _)]
    omega
  obtain ⟨w1, s1, k1⟩ := test_step hF w m true (by simp [below])
  simp only [↓reduceIte] at s1
  have e3 : w1[3] = w[3] := k1.get 3 (by decide) (by decide)
  have e4 : w1[4] = w[4] := k1.get 4 (by decide) (by decide)
  let x := s.start + BitVec.ofNat 64 (8 * done.length)
  have hx : x ∈ c.arrayWords s := by
    simp only [LibcStartInitCall.arrayWords, List.mem_map, List.mem_range]
    exact ⟨done.length, hlen, rfl⟩
  have rx : Readable c.mem x 8 :=
    hread.sub (by rw [cursor_toNat ok (Nat.le_of_lt hlen)]; omega) (by rw [cursor_toNat ok (Nat.le_of_lt hlen)]; omega)
  have lx : memLoad m x 64 = a := by
    rw [kept_load ok hl.mem (by simp [hx]) rx]
    obtain ⟨h, -⟩ := harr done.length hlen
    rw [hat] at h
    exact h
  have alow : a.toNat < Memory.userLimit := by
    have := (harr done.length hlen).2.1; rwa [hat] at this
  obtain ⟨w32, -⟩ := push_writable ok (k := 32) (by simp)
  have r1 : w1[3].get 64 = x := by rw [e3, hl.rbx]
  have r4 : w1[4].get 64 - 8 = c.rsp - 32 := by rw [e4, hl.rsp, (frame_offsets _).2.1]
  obtain ⟨args, s2, a4, ak⟩ := call_step hF w1 m (by rw [r4]; exact hl.mem.writable w32)
    (by rw [r1]; exact hl.mem.readable rx) (by rw [r1, lx]; exact alow)
  rw [r1, lx, r4] at s2
  obtain ⟨g, hg, sat⟩ := ok.entriesAct a (by rw [← hsplit]; simp)
  rw [Thread.enterAt_of_fnAt hg] at s2
  have a4' : args[4] = ⟨64, c.rsp - 32⟩ := by rw [a4, r4]
  have a22 : args[22].get 1 = 0 := by
    rw [ak.get 22 (by decide) (by decide), k1.get 22 (by decide) (by decide),
      hl.kept.get 22 (by decide) (by decide)]
    exact ok.df
  have awide : RegsWide Activation.calleeSavedNumbers args := by
    apply RegsWide.calleeSavedNumbers_of_get
    · rw [ak.get 3 (by decide) (by decide), k1.get 3 (by decide) (by decide)]; exact hl.wide.1
    · rw [ak.get 5 (by decide) (by decide), k1.get 5 (by decide) (by decide)]; exact hl.wide.2
    · rw [ak.get 12 (by decide) (by decide), k1.get 12 (by decide) (by decide),
        hl.kept.get 12 (by decide) (by decide)]
      exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [ak.get 13 (by decide) (by decide), k1.get 13 (by decide) (by decide),
        hl.kept.get 13 (by decide) (by decide)]
      exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [ak.get 14 (by decide) (by decide), k1.get 14 (by decide) (by decide),
        hl.kept.get 14 (by decide) (by decide)]
      exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [ak.get 15 (by decide) (by decide), k1.get 15 (by decide) (by decide),
        hl.kept.get 15 (by decide) (by decide)]
      exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
  obtain ⟨pre, post⟩ := hook_call ok a hl.mem a4' a22 awide (rets_low hplaced ok.codeLow).2
  obtain ⟨o, opost, reach⟩ := sat.call_of_blockStep s2 pre
  obtain ⟨o4, okept, otag, omem, o16, o8, oobs⟩ := post o opost
  have r2 := reach (initAt 3 (b3 π) o.values o.store) (by rw [otag]; simp)
    (Thread.enter_of_blocks hF rfl _ _ _)
  obtain ⟨w2, s3, n3, k3⟩ := next_step hF o.values o.store
  have ok3 : o.values[3] = w[3] := by
    rw [okept.get 3 (by decide) (by decide), ak.get 3 (by decide) (by decide), e3]
  refine ⟨w2, o.store, ((Thread.Reaches.single s1).trans r2).trans (Thread.Reaches.single s3),
    ?_, ?_, ?_, ?_, omem, ?_, ?_, ?_, ?_⟩
  · rw [n3, Value.get_mk64, ok3, hl.rbx, List.length_append, List.length_singleton]
    exact cursor_next _ _
  · rw [k3.get 5 (by decide) (by decide), okept.get 5 (by decide) (by decide),
      ak.get 5 (by decide) (by decide), k1.get 5 (by decide) (by decide)]
    exact hl.rbp
  · rw [k3.get 4 (by decide) (by decide), o4]; exact Value.get_mk64 _
  · intro i hi
    have hi' : i ∈ calleeSaved ∧ i.val ≠ 3 ∧ i.val ≠ 4 ∧ i.val ≠ 16 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [k3 i (by simpa using hi'.2.1), okept i hi'.1, ak i (by simpa using hi'.2.2.1),
      k1 i (by simpa using hi'.2.2.2)]
    exact hl.kept i hi
  · rw [o16]; exact hl.savedRbx
  · rw [o8]; exact hl.savedRbp
  · refine ⟨by rw [n3, Value.get_mk64], ?_⟩
    rw [k3.get 5 (by decide) (by decide), okept.get 5 (by decide) (by decide),
      ak.get 5 (by decide) (by decide), k1.get 5 (by decide) (by decide)]
    exact hl.wide.2
  · rw [oobs, hl.obs, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem loop (hF : img.func "__libc_start_init" = some (ir π))
    (hplaced : Fn.__libc_start_init.code.Placed π img.code)
    (ok : LibcStartInitOk img img.code s c) :
    ∀ (rest done : List (BitVec 64)) (w : CFG.Values Value Reg.count) (m : KernelData),
      done ++ rest = c.entries → LoopAt s c done w m →
      ∃ w' m', Thread.Reaches img (initAt 4 (b4 π) w m) (initAt 4 (b4 π) w' m') ∧
        LoopAt s c c.entries w' m' := by
  intro rest
  induction rest with
  | nil =>
    intro done w m hsplit hl
    rw [List.append_nil] at hsplit
    exact ⟨w, m, Star.refl _, hsplit ▸ hl⟩
  | cons a rest ih =>
    intro done w m hsplit hl
    obtain ⟨w1, m1, r1, hl1⟩ := loop_step hF hplaced ok hsplit hl
    obtain ⟨w2, m2, r2, hl2⟩ := ih (done ++ [a]) w1 m1 (by simpa using hsplit) hl1
    exact ⟨w2, m2, r1.trans r2, hl2⟩

theorem finish (hF : img.func "__libc_start_init" = some (ir π))
    (ok : LibcStartInitOk img img.code s c) {w : CFG.Values Value Reg.count} {m : KernelData}
    (hl : LoopAt s c c.entries w m) :
    ∃ (w' : CFG.Values Value Reg.count) (o : CFG.Output Value KernelData Reg.count),
      Thread.Reaches img (initAt 4 (b4 π) w m) (initAt 5 (b5 π) w' m) ∧
      (initAt 5 (b5 π) w' m).blockStep img = .done o ∧ (libcStartInitSpec img s).post c o := by
  obtain ⟨hstop, hread, -⟩ := ok.array
  have notBelow : ¬(w[3].get 64).toNat < (w[5].get 64).toNat := by
    rw [hl.rbx, hl.rbp, hstop]; omega
  obtain ⟨w1, s1, k1⟩ := test_step hF w m false (by simp [notBelow])
  simp only [Bool.false_eq_true, ↓reduceIte] at s1
  have e4 : w1[4].get 64 = c.rsp - 24 := by rw [k1.get 4 (by decide) (by decide)]; exact hl.rsp
  obtain ⟨-, r8⟩ := push_writable ok (k := 8) (by simp)
  obtain ⟨-, r16⟩ := push_writable ok (k := 16) (by simp)
  obtain ⟨-, -, o8', o16', o0, o32⟩ := frame_offsets c.rsp
  have lret : memLoad m c.rsp 64 = memLoad c.mem c.rsp 64 := kept_load ok hl.mem (by simp) ok.ret
  obtain ⟨o, s5, v3, v4, v5, vk, otag, ostore⟩ := exit_step hF w1 m
    (by rw [e4, o8']; exact hl.mem.readable r16) (by rw [e4, o16']; exact hl.mem.readable r8)
    (by rw [e4, o0]; exact hl.mem.readable ok.ret) (by rw [e4, o0, lret]; exact ok.retLow)
  refine ⟨w1, o, Thread.Reaches.single s1, s5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v4, e4, o32]
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi
    have keep : ∀ j : Fin Reg.count, j ∈ [12, 13, 14, 15, 22, 39, 50, 51, 53] → o.values[j] = c.args[j] :=
      fun j hj => by
        have h' : j.val ∉ [3, 4, 5] ∧ j.val ≠ 16 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [vk j h'.1, k1 j (by simpa using h'.2)]
        exact hl.kept j hj
    rcases hi with rfl | rfl | hi
    · refine v3.trans ?_; rw [e4, o8', hl.savedRbx]
      exact (ok.wide.get (r := 3) (by simp [Activation.calleeSavedNumbers]) (by decide)).symm
    · refine v5.trans ?_; rw [e4, o16', hl.savedRbp]
      exact (ok.wide.get (r := 5) (by simp [Activation.calleeSavedNumbers]) (by decide)).symm
    · exact keep _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hi)
  · rw [otag, e4, o0, lret]
  · rw [ostore]; exact hl.mem
  · rw [ostore, hl.obs]; rfl

end Loop

end LibcStartInit

open LibcStartInit Fn.__libc_start_init in
@[vm_spec "__libc_start_init"]
theorem libcStartInit_satisfies (img : Image KernelData) (π : Placement)
    (h : img.entry "__libc_start_init" = some ⟨Fn.__libc_start_init.fn, π⟩)
    (hplaced : Fn.__libc_start_init.code.Placed π img.code)
    (_hlinked : libcStartInitEnv.Linked π img.code) (_henv : libcStartInitEnv.Holds img π) :
    Satisfies img "__libc_start_init" (libcStartInitSpec img (StartInitSyms.of π)) := by
  have hF := Image.func_of_entry h
  rintro c _ _ ⟨rfl, rfl, ok⟩
  obtain ⟨a, s0, a4, ak⟩ := LibcStartInit.entry_step hF ok
  unfold pushed at s0
  obtain ⟨w8, r8⟩ := LibcStartInit.push_writable ok (k := 8) (by simp)
  obtain ⟨w16, -⟩ := LibcStartInit.push_writable ok (k := 16) (by simp)
  let m0 := memStore (memStore c.mem (c.rsp - 8) (c.args[5].get 64)) (c.rsp - 16) (c.args[3].get 64)
  have pushes0 : KeptApart c.mem m0 c.pushes :=
    ((KeptApart.store _ _ _).trans (KeptApart.store _ _ _)).mono fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [LibcStartInitCall.pushes]
  have hm0 : KeptApart c.mem m0 (c.pushes ++ c.hookWrites) :=
    pushes0.mono fun w hw => List.mem_append_left _ hw
  have s16 : memLoad m0 (c.rsp - 16) 64 = c.args[3].get 64 :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ (w16.memStore _ _)
  have s8 : memLoad m0 (c.rsp - 8) 64 = c.args[5].get 64 := by
    rw [memLoad_memStore_apart_kernel _ _ r8.1 ((slots_apart c.mem c.rsp).2.2.memStore _ _)]
    exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ w8
  have a22 : a[22].get 1 = 0 := by rw [ak.get 22 (by decide) (by decide)]; exact ok.df
  have awide : RegsWide Activation.calleeSavedNumbers a := by
    apply RegsWide.calleeSavedNumbers_of_get
    · rw [ak.get 3 (by decide) (by decide)]; exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [ak.get 5 (by decide) (by decide)]; exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [ak.get 12 (by decide) (by decide)]; exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [ak.get 13 (by decide) (by decide)]; exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [ak.get 14 (by decide) (by decide)]; exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
    · rw [ak.get 15 (by decide) (by decide)]; exact ok.wide.get (by simp [Activation.calleeSavedNumbers]) (by decide)
  obtain ⟨pre, post⟩ := LibcStartInit.hook_call ok (StartInitSyms.of π).init hm0 a4 a22 awide
    (rets_low hplaced ok.codeLow).1
  obtain ⟨o, opost, reach⟩ := ok.init.call_of_blockStep s0 pre
  obtain ⟨o4, okept, otag, omem, o16, o8, oobs⟩ := post o opost
  have r1 := reach (initAt 1 (b1 π) o.values o.store) (by rw [otag]; simp)
    (Thread.enter_of_blocks hF rfl _ _ _)
  obtain ⟨w, s1, w3, w5, wk⟩ := LibcStartInit.bounds_step hF o.values o.store
  obtain ⟨bs, be⟩ := LibcStartInit.bounds hplaced
  have hl : LibcStartInit.LoopAt (StartInitSyms.of π) c [] w o.store := by
    refine ⟨?_, ?_, ?_, ?_, omem, o16.trans s16, o8.trans s8, ⟨by rw [w3, Value.get_mk64],
      by rw [w5, Value.get_mk64]⟩, ?_⟩
    · rw [w3, Value.get_mk64, bs]; simp [StartInitSyms.of]
    · rw [w5, Value.get_mk64, be]; rfl
    · rw [wk.get 4 (by decide) (by decide), o4]; exact Value.get_mk64 _
    · intro i hi
      have hi' : i ∈ calleeSaved ∧ i.val ∉ [3, 5] ∧ i.val ∉ [4] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [wk i hi'.2.1, okept i hi'.1, ak i hi'.2.2]
    · rw [oobs, ok.frame c.mem m0 rfl pushes0, List.foldl_nil]
  obtain ⟨w', m', r2, hl'⟩ := LibcStartInit.loop hF hplaced ok c.entries [] w o.store (by simp) hl
  obtain ⟨w'', o', r3, s5, hpost⟩ := LibcStartInit.finish hF ok hl'
  refine ⟨_, o', (Thread.enterFn_of_func hF c.args c.mem []).trans
    (Thread.enter_of_blocks hF rfl c.args c.mem []), ?_, hpost⟩
  exact Thread.Reaches.exec
    (((r1.trans (Thread.Reaches.single s1)).trans r2).trans r3) (.done s5)

example : LibcStartInitContract := libcStartInit_satisfies

end LinuxUserProofs.Musl
