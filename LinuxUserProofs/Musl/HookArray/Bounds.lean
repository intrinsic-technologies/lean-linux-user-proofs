import LinuxUserProofs.Musl.HookArray
import LinuxUserProofs.Musl.LibcStartInit.Proof
import LinuxUserProofs.Musl.LibcExitFini.Proof
import LinuxUserProofs.Musl.LibcStartMain.Stage2Spec
import LinuxUserProofs.Musl.Exit

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM

def HookBounded (img : Image KernelData) (g : Sym) (n : Nat) : Prop :=
  ∀ h, PureCallBound img g (arrayFnSpec img.code h) (fun _ => n)

def ArrayHooksBounded (img : Image KernelData) (n : Nat) : Prop :=
  ∀ a g h, img.fnAt a = some g → Satisfies img g (arrayFnSpec img.code h) →
    PureCallBound img g (arrayFnSpec img.code h) (fun _ => n)

def HookEntriesBounded (img : Image KernelData) (entries : List (BitVec 64))
    (h : HookFootprint) (n : Nat) : Prop :=
  ∀ a ∈ entries, ∀ g, img.fnAt a = some g → Satisfies img g (arrayFnSpec img.code h) →
    PureCallBound img g (arrayFnSpec img.code h) (fun _ => n)

def InitEntriesBounded (img : Image KernelData) (s : StartInitSyms) (n : Nat) : Prop :=
  ∀ c, LibcStartInitOk img img.code s c → HookEntriesBounded img c.entries c.hook n

def FiniEntriesBounded (img : Image KernelData) (s : ExitFiniSyms) (n : Nat) : Prop :=
  ∀ c, LibcExitFiniOk img img.code s c → HookEntriesBounded img c.entries c.hook n

theorem PureCallBound.effects {img : Image KernelData} {g : Sym} {code : CodeMap}
    {h : HookFootprint} {n : Nat} (E : HookEffects) (a : BitVec 64)
    (hb : PureCallBound img g (arrayFnSpec code h) (fun _ => n)) :
    PureCallBound img g (E.spec a code h) (fun _ => n) := hb

private theorem sum_const (l : List (BitVec 64)) (k : Nat) :
    (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_one_mul]; omega

namespace LibcStartInit

open LinuxUserProofs.Musl.LibcStartMain.Generated Fn.__libc_start_init

variable {img : Image KernelData} {π : Placement}

noncomputable def cnt (b : Nat) : Nat := max 1 (counts b).length

theorem block_steps (hF : img.func "__libc_start_init" = some (ir π)) {b : Nat}
    {body : Body KernelData} {v : CFG.Values Value Reg.count} {m : KernelData}
    {u : Thread KernelData} (hs : (initAt b body v m).blockStep img = .next u) :
    StepsN img (cnt b) (initAt b body v m) u :=
  StepsN.of_blockStep (F := ir π) hF hs

theorem block_bound (hF : img.func "__libc_start_init" = some (ir π)) {b : Nat}
    {body : Body KernelData} {v : CFG.Values Value Reg.count} {m : KernelData} {tail : Nat}
    (next : ∀ u, (initAt b body v m).blockStep img = .next u → PrefixBound img u tail) :
    PrefixBound img (initAt b body v m) (cnt b + tail) :=
  prefixBound_of_block (F := ir π) hF next

def StartAt (π : Placement) (s : StartInitSyms) (c : LibcStartInitCall) (l : List (BitVec 64))
    (t : Thread KernelData) : Prop :=
  ∃ k done w m, k ≤ cnt 3 ∧ StepsN img k t (initAt 4 (b4 π) w m) ∧ done ++ l = c.entries ∧
    LoopAt s c done w m

section Walk

variable {s : StartInitSyms} {c : LibcStartInitCall}

theorem entry_prefix (hF : img.func "__libc_start_init" = some (ir π))
    (hplaced : Fn.__libc_start_init.code.Placed π img.code)
    (ok : LibcStartInitOk img img.code s c) :
    ∀ a ∈ c.entries, ∀ rest t, StartAt (img := img) π s c (a :: rest) t →
      ∀ g, img.fnAt a = some g →
      ∃ n u args m frames, n ≤ cnt 3 + cnt 4 + cnt 2 ∧ StepsN img n t u ∧
        (c.effects.spec a img.code c.hook).pre (args, m) args m ∧
        Thread.enterFn img g args m frames = some u ∧
        ∀ o, (c.effects.spec a img.code c.hook).post (args, m) o → ∀ v,
          Thread.ret img frames o = .next v → StartAt (img := img) π s c rest v := by
  intro a _ rest t ⟨k, done, w, m, hk, path, hsplit, hl⟩ g hg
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
    hread.sub (by rw [cursor_toNat ok (Nat.le_of_lt hlen)]; omega)
      (by rw [cursor_toNat ok (Nat.le_of_lt hlen)]; omega)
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
  rw [r1, lx, r4, Thread.enterAt_of_fnAt hg] at s2
  obtain ⟨g', hg', sat⟩ := ok.entriesAct a (by rw [← hsplit]; simp)
  obtain rfl := Option.some.inj (hg.symm.trans hg')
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
  obtain ⟨-, -, u, -, hent, -, -⟩ :=
    sat.under pre [.call "__libc_start_init" 3 (some ⟨64, π.pc code 8⟩)]
  rw [hent] at s2
  refine ⟨k + cnt 4 + cnt 2, u, args, _, _, by omega,
    (path.trans (block_steps hF s1)).trans (block_steps hF s2), pre, hent, ?_⟩
  intro o opost v hv
  obtain ⟨o4, okept, otag, omem, o16, o8, oobs⟩ := post o opost
  rw [ret_call_next img "__libc_start_init" 3 _ [] o (ir π) (b3 π) (by rw [otag]; simp) hF rfl]
    at hv
  cases hv
  obtain ⟨w2, s3, n3, k3⟩ := next_step hF o.values o.store
  have ok3 : o.values[3] = w[3] := by
    rw [okept.get 3 (by decide) (by decide), ak.get 3 (by decide) (by decide), e3]
  refine ⟨cnt 3, done ++ [a], w2, o.store, Nat.le_refl _, block_steps hF s3,
    by simpa using hsplit, ?_, ?_, ?_, ?_, omem, ?_, ?_, ?_, ?_⟩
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

theorem end_bound (hF : img.func "__libc_start_init" = some (ir π))
    (ok : LibcStartInitOk img img.code s c) :
    ∀ v, StartAt (img := img) π s c [] v → PrefixBound img v (cnt 3 + cnt 4 + cnt 5) := by
  intro v ⟨k, done, w, m, hk, path, hsplit, hl⟩
  rw [List.append_nil] at hsplit
  subst hsplit
  obtain ⟨hstop, -, -⟩ := ok.array
  have notBelow : ¬(w[3].get 64).toNat < (w[5].get 64).toNat := by
    rw [hl.rbx, hl.rbp, hstop]; omega
  obtain ⟨w1, s1, k1⟩ := test_step hF w m false (by simp [notBelow])
  simp only [Bool.false_eq_true, ↓reduceIte] at s1
  have e4 : w1[4].get 64 = c.rsp - 24 := by rw [k1.get 4 (by decide) (by decide)]; exact hl.rsp
  obtain ⟨-, r8⟩ := push_writable ok (k := 8) (by simp)
  obtain ⟨-, r16⟩ := push_writable ok (k := 16) (by simp)
  obtain ⟨-, -, o8', o16', o0, -⟩ := frame_offsets c.rsp
  have lret : memLoad m c.rsp 64 = memLoad c.mem c.rsp 64 := kept_load ok hl.mem (by simp) ok.ret
  obtain ⟨o, s5, -⟩ := exit_step hF w1 m
    (by rw [e4, o8']; exact hl.mem.readable r16) (by rw [e4, o16']; exact hl.mem.readable r8)
    (by rw [e4, o0]; exact hl.mem.readable ok.ret) (by rw [e4, o0, lret]; exact ok.retLow)
  have last : PrefixBound img (initAt 5 (b5 π) w1 m) (cnt 5 + 0) :=
    block_bound hF fun u hu => by rw [s5] at hu; cases hu
  have test : PrefixBound img (initAt 4 (b4 π) w m) (cnt 4 + (cnt 5 + 0)) :=
    block_bound hF fun u hu => by rw [s1] at hu; cases hu; exact last
  exact (PrefixBound.of_steps path test).mono (by omega)

end Walk

noncomputable def bound (ni na len : Nat) : Nat :=
  cnt 0 + (ni + 1 + (cnt 1 + (len * (cnt 3 + cnt 4 + cnt 2 + na + 1) + (cnt 3 + cnt 4 + cnt 5))))

end LibcStartInit

open LibcStartInit LinuxUserProofs.Musl.LibcStartMain.Generated Fn.__libc_start_init in
theorem libcStartInit_bounded_of_entries (img : Image KernelData) (π : Placement)
    (h : img.entry "__libc_start_init" = some ⟨Fn.__libc_start_init.fn, π⟩)
    (hplaced : Fn.__libc_start_init.code.Placed π img.code) {ni na : Nat}
    (init : HookBounded img "_init" ni) (entries : InitEntriesBounded img (StartInitSyms.of π) na) :
    PureCallBound img "__libc_start_init" (libcStartInitSpec img (StartInitSyms.of π))
      (fun c => LibcStartInit.bound ni na c.entries.length) := by
  have hF := Image.func_of_entry h
  rintro c _ _ ⟨rfl, rfl, ok⟩ t ht
  have ht' : t = initAt 0 (b0 π) c.args c.mem := by
    have := (Thread.enterFn_of_func hF c.args c.mem []).trans
      (Thread.enter_of_blocks hF rfl c.args c.mem [])
    exact (Option.some.inj (ht.symm.trans this))
  subst ht'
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
  have walk : ∀ w m, LibcStartInit.LoopAt (StartInitSyms.of π) c [] w m →
      PrefixBound img (initAt 4 (b4 π) w m)
        (c.entries.length * (cnt 3 + cnt 4 + cnt 2 + na + 1) + (cnt 3 + cnt 4 + cnt 5)) := by
    intro w m hl
    have := hookArray_prefixBound (backwards := false) (E := c.effects)
      (setupCost := fun _ => cnt 3 + cnt 4 + cnt 2) (cost := fun _ => na)
      (At := StartAt (img := img) π (StartInitSyms.of π) c) ok.array
      (fun a ha g hg sat₀ => by
        obtain ⟨g', hg', sat⟩ := ok.entriesAct a ha
        obtain rfl := Option.some.inj (hg.symm.trans hg')
        exact ⟨sat, PureCallBound.effects c.effects a (entries c ok a ha g hg sat₀)⟩)
      (entry_prefix hF hplaced ok) (end_bound hF ok) _
      ⟨0, [], w, m, Nat.zero_le _, .zero _, rfl, hl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, sum_const] at this
    exact this.mono (by rw [Nat.mul_add]; omega)
  refine (block_bound hF fun u hu => ?_).mono (Nat.le_refl _)
  rw [s0, Thread.Outcome.ofOption_eq_next] at hu
  refine PureCallBound.call ok.init (PureCallBound.effects c.effects _ (init c.hook)) pre hu ?_
  intro o opost v hv
  obtain ⟨o4, okept, otag, omem, o16, o8, oobs⟩ := post o opost
  rw [ret_call_next img "__libc_start_init" 1 _ [] o (ir π) (b1 π) (by rw [otag]; simp) hF rfl]
    at hv
  cases hv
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
  exact block_bound hF fun u hu => by
    rw [s1] at hu
    cases hu
    exact walk w o.store hl

open LibcStartInit LinuxUserProofs.Musl.LibcStartMain.Generated Fn.__libc_start_init in
theorem libcStartInit_bounded (img : Image KernelData) (π : Placement)
    (h : img.entry "__libc_start_init" = some ⟨Fn.__libc_start_init.fn, π⟩)
    (hplaced : Fn.__libc_start_init.code.Placed π img.code) {ni na : Nat}
    (init : HookBounded img "_init" ni) (entries : ArrayHooksBounded img na) :
    PureCallBound img "__libc_start_init" (libcStartInitSpec img (StartInitSyms.of π))
      (fun c => LibcStartInit.bound ni na c.entries.length) :=
  libcStartInit_bounded_of_entries img π h hplaced init (fun c _ a _ g hg sat => entries a g c.hook hg sat)

open LinuxUserProofs.Musl.LibcStartMain.Generated in
theorem startInitBounded_of_hooks (img : Image KernelData) (π : Placement)
    (h : img.entry "__libc_start_init" = some ⟨Fn.__libc_start_init.fn, π⟩)
    (hplaced : Fn.__libc_start_init.code.Placed π img.code) {ni na : Nat}
    (init : HookBounded img "_init" ni) (entries : ArrayHooksBounded img na) :
    StartInitBounded img π :=
  ⟨LibcStartInit.bound ni na, libcStartInit_bounded img π h hplaced init entries⟩

namespace LibcExitFini

open LinuxUserProofs.Musl.Exit.Generated

variable {img : Image KernelData} {π : Placement}

noncomputable def cnt (b : Nat) : Nat := max 1 (Fn.__libc_exit_fini.counts b).length

theorem block_steps (hF : img.func "__libc_exit_fini" = some (Fn.__libc_exit_fini.ir π))
    {b : Nat} {body : Body KernelData} {v : CFG.Values Value Reg.count} {m : KernelData}
    {u : Thread KernelData} (hs : (finiAt b body v m).blockStep img = .next u) :
    StepsN img (cnt b) (finiAt b body v m) u :=
  StepsN.of_blockStep (F := Fn.__libc_exit_fini.ir π) hF hs

theorem block_bound (hF : img.func "__libc_exit_fini" = some (Fn.__libc_exit_fini.ir π))
    {b : Nat} {body : Body KernelData} {v : CFG.Values Value Reg.count} {m : KernelData}
    {tail : Nat}
    (next : ∀ u, (finiAt b body v m).blockStep img = .next u → PrefixBound img u tail) :
    PrefixBound img (finiAt b body v m) (cnt b + tail) :=
  prefixBound_of_block (F := Fn.__libc_exit_fini.ir π) hF next

section Walk

variable (hF : img.func "__libc_exit_fini" = some (Fn.__libc_exit_fini.ir π))
  (hplaced : Fn.__libc_exit_fini.code.Placed π img.code) {c : LibcExitFiniCall}
  (h : LibcExitFiniOk img img.code (ExitFiniSyms.of π) c)
include hF hplaced h

theorem entry_prefix : ∀ a ∈ c.entries, ∀ rest t,
    (∃ z, LoopInv π (ExitFiniSyms.of π) c (a :: rest) z t) → ∀ g, img.fnAt a = some g →
      ∃ n u args m frames, n ≤ cnt 2 + cnt 1 ∧ StepsN img n t u ∧
        (c.effects.spec a img.code c.hook).pre (args, m) args m ∧
        Thread.enterFn img g args m frames = some u ∧
        ∀ o, (c.effects.spec a img.code c.hook).post (args, m) o → ∀ v,
          Thread.ret img frames o = .next v → ∃ z, LoopInv π (ExitFiniSyms.of π) c rest z v := by
  intro a ha rest t ⟨z, k, w, m, hl, ht, hL, hz⟩ g hg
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
  rw [hent] at s2
  refine ⟨cnt 2 + cnt 1, u, args, _, _, Nat.le_refl _,
    (block_steps hF s1).trans (block_steps hF s2), pre, hent, ?_⟩
  rintro o ⟨⟨o4, okept, otag, omem⟩, -⟩ v hv
  have acc : Frame.accepts (some ⟨64, π.pc Fn.__libc_exit_fini.code 9⟩) o.tag = true := by
    rw [otag]
    show Frame.accepts _ (some ⟨64, memLoad _ (args[4].get 64) 64⟩) = true
    rw [a4', hret]
    simp
  rw [ret_call_next img "__libc_exit_fini" 2 _ [] o _ _ acc hF rfl] at hv
  cases hv
  refine ⟨_, j, o.values, o.store, rfl, rfl, ⟨Nat.le_of_lt hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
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

omit hplaced in
theorem end_bound {nf : Nat} (fini : HookBounded img "_fini" nf) :
    ∀ v, (∃ z, LoopInv π (ExitFiniSyms.of π) c [] z v) → PrefixBound img v (cnt 2 + (cnt 3 + nf)) := by
  rintro v ⟨z, k, w, m, hl, rfl, hL, -⟩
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
  obtain ⟨r8, r16, -, -⟩ := saved_load h hL.mem
  have hk := kept_all hL.mem
  have q16 : w3[4].get 64 + 8 = c.rsp - 16 := by rw [e4, hL.rsp]; bv_omega
  have q8 : w3[4].get 64 + 16 = c.rsp - 8 := by rw [e4, hL.rsp]; bv_omega
  have q0 : w3[4].get 64 + 24 = c.rsp := by rw [e4, hL.rsp]; bv_omega
  obtain ⟨args, fin, a3, a4, a5, kt⟩ :=
    exitFini_tail (img := img) (w := w3) (m := m) (by rw [q16]; exact r16) (by rw [q8]; exact r8)
  have a4' : args[4].get 64 = c.rsp := by rw [a4, Value.get_mk64, q0]
  have lret : memLoad m c.rsp 64 = memLoad c.mem c.rsp 64 :=
    load_kept h hL.mem (by simp) h.ret
  have pre : (arrayFnSpec img.code c.hook).pre (args, m) args m := by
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
  have tailCall : PrefixBound img (finiAt 3 (Fn.__libc_exit_fini.b3 π) w3 m) (cnt 3 + nf) := by
    refine block_bound hF fun u hu => ?_
    rw [Thread.blockStep_of_func hF, fin, Thread.transfer_jump_fn,
      Thread.Outcome.ofOption_eq_next] at hu
    exact fini c.hook _ _ _ pre u hu
  exact block_bound hF fun u hu => by rw [s3] at hu; cases hu; exact tailCall

end Walk

noncomputable def bound (na nf len : Nat) : Nat :=
  cnt 0 + (len * (cnt 2 + cnt 1 + na + 1) + (cnt 2 + (cnt 3 + nf)))

end LibcExitFini

open LibcExitFini LinuxUserProofs.Musl.Exit.Generated in
theorem libcExitFini_bounded_of_entries (img : Image KernelData) (π : Placement)
    (entry : img.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn, π⟩)
    (hplaced : Fn.__libc_exit_fini.code.Placed π img.code) {na nf : Nat}
    (entries : FiniEntriesBounded img (ExitFiniSyms.of π) na) (fini : HookBounded img "_fini" nf) :
    PureCallBound img "__libc_exit_fini" (libcExitFiniSpec img (ExitFiniSyms.of π))
      (fun c => LibcExitFini.bound na nf c.entries.length) := by
  have hF := Image.func_of_entry entry
  rintro c _ _ ⟨rfl, rfl, h⟩ t ht
  have ht' : t = finiAt 0 (Fn.__libc_exit_fini.b0 π) c.args c.mem :=
    Option.some.inj (ht.symm.trans
      ((Thread.enterFn_of_func hF _ _ _).trans (Thread.enter_of_blocks hF rfl _ _ _)))
  subst ht'
  have p8 := h.pushes (c.rsp - 8, 8) (by simp [LibcExitFiniCall.pushes])
  have p16 := h.pushes (c.rsp - 16, 8) (by simp [LibcExitFiniCall.pushes])
  obtain ⟨w0, s0, r3, r4, r5, k0, w3w, w5w⟩ := exitFini_entry hF hplaced p8.2 (p16.2.memStore _ _)
  have init : ∃ z, LoopInv π (ExitFiniSyms.of π) c c.entries.reverse z
      (finiAt 2 (Fn.__libc_exit_fini.b2 π) w0 (pushed c)) :=
    ⟨_, c.entries.length, w0, pushed c, by rw [List.take_length], rfl,
      ⟨Nat.le_refl _, by rw [r3]; exact h.array.1, r4, r5, k0.preserved (by decide),
        KeptApart.refl _ _, Value.eq_of_width w3w, Value.eq_of_width w5w⟩, rfl⟩
  have walk := hookArray_prefixBound (backwards := true) (E := c.effects)
    (setupCost := fun _ => cnt 2 + cnt 1) (cost := fun _ => na)
    (At := fun l t => ∃ z, LoopInv π (ExitFiniSyms.of π) c l z t) h.array
    (fun a ha g hg sat₀ => by
      obtain ⟨g', hg', sat⟩ := h.entriesAct a ha
      obtain rfl := Option.some.inj (hg.symm.trans hg')
      exact ⟨sat, PureCallBound.effects c.effects a (entries c h a ha g hg sat₀)⟩)
    (entry_prefix hF hplaced h) (end_bound hF h fini) _ init
  simp only [↓reduceIte, sum_const, List.length_reverse] at walk
  exact block_bound hF fun u hu => by
    rw [s0] at hu
    cases hu
    exact walk.mono (by rw [Nat.mul_add]; omega)

open LibcExitFini LinuxUserProofs.Musl.Exit.Generated in
theorem libcExitFini_bounded (img : Image KernelData) (π : Placement)
    (entry : img.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn, π⟩)
    (hplaced : Fn.__libc_exit_fini.code.Placed π img.code) {na nf : Nat}
    (entries : ArrayHooksBounded img na) (fini : HookBounded img "_fini" nf) :
    PureCallBound img "__libc_exit_fini" (libcExitFiniSpec img (ExitFiniSyms.of π))
      (fun c => LibcExitFini.bound na nf c.entries.length) :=
  libcExitFini_bounded_of_entries img π entry hplaced (fun c _ a _ g hg sat => entries a g c.hook hg sat) fini

open LinuxUserProofs.Musl.LibcStartMain.Generated in
theorem startInitBounded_of_entries (img : Image KernelData) (π : Placement)
    (entry : img.entry "__libc_start_init" = some ⟨Fn.__libc_start_init.fn, π⟩)
    (placed : Fn.__libc_start_init.code.Placed π img.code) {ni na : Nat}
    (init : HookBounded img "_init" ni) (entries : InitEntriesBounded img (StartInitSyms.of π) na) :
    StartInitBounded img π :=
  ⟨LibcStartInit.bound ni na, libcStartInit_bounded_of_entries img π entry placed init entries⟩

open LinuxUserProofs.Musl.Exit.Generated in
theorem exitBounds_of_entries (img : Image KernelData) (weak π : Placement)
    (hweak : img.entry "__funcs_on_exit" = some ⟨Fn.__funcs_on_exit.fn, weak⟩)
    (entry : img.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn, π⟩)
    (placed : Fn.__libc_exit_fini.code.Placed π img.code) {na nf : Nat}
    (entries : FiniEntriesBounded img (ExitFiniSyms.of π) na) (fini : HookBounded img "_fini" nf) :
    ExitDeployed img π :=
  ⟨⟨1, funcsOnExit_bounded img weak hweak⟩, LibcExitFini.bound na nf,
    libcExitFini_bounded_of_entries img π entry placed entries fini⟩

open LinuxUserProofs.Musl.Exit.Generated in
theorem exitBounds_of_hooks (img : Image KernelData) (π : Placement)
    (hweak : img.entry "__funcs_on_exit" = some ⟨Fn.__funcs_on_exit.fn, π⟩)
    (entry : img.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn, π⟩)
    (hplaced : Fn.__libc_exit_fini.code.Placed π img.code) {na nf : Nat}
    (entries : ArrayHooksBounded img na) (fini : HookBounded img "_fini" nf) :
    ExitDeployed img π :=
  exitBounds_of_entries img π π hweak entry hplaced (fun c _ a _ g hg sat => entries a g c.hook hg sat) fini

open LinuxUserProofs.Musl.LibcStartMain.Generated in
theorem libcStartMainStage2Env_deployed_of_hooks (img : Image KernelData) (π : Placement)
    (h : img.entry "__libc_start_init" = some ⟨Fn.__libc_start_init.fn, π⟩)
    (hplaced : Fn.__libc_start_init.code.Placed π img.code) {ni na : Nat}
    (init : HookBounded img "_init" ni) (entries : ArrayHooksBounded img na) :
    libcStartMainStage2Env.Deployed img π :=
  startInitBounded_of_hooks img π h hplaced init entries

open LinuxUserProofs.Musl.Exit.Generated in
theorem exitEnv_deployed_of_hooks (img : Image KernelData) (π : Placement)
    (hweak : img.entry "__funcs_on_exit" = some ⟨Fn.__funcs_on_exit.fn, π⟩)
    (entry : img.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn, π⟩)
    (hplaced : Fn.__libc_exit_fini.code.Placed π img.code) {na nf : Nat}
    (entries : ArrayHooksBounded img na) (fini : HookBounded img "_fini" nf) :
    exitEnv.Deployed img π :=
  exitBounds_of_hooks img π hweak entry hplaced entries fini

end LinuxUserProofs.Musl
