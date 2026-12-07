import LinuxUserProofs.Musl.InitTls
import X86Proofs.Refine.Lemma.Placed

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open LinuxUserProofs.Musl.InitTls.Generated

namespace InitTls
open Generated.Fn.__init_tls

private abbrev atBlock (label : Nat) (body : Body KernelData) (v : Values Value Reg.count)
    (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__init_tls", label, 0, ⟨v, body, m⟩, stack⟩

private theorem jump {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_tls" = some (ir π)) (label next : Nat)
    (body target : Body KernelData) (hb : (ir π).blocks next = some target)
    (v : Values Value Reg.count) {w : Values Value Reg.count} (m : KernelData) {m' : KernelData}
    (stack : List (Frame KernelData))
    (eval : body.eval (dialect img.code) v m = .jump ⟨.local next, w, m'⟩) :
    StepsN img (max 1 ((ir π).counts label).length) (atBlock label body v m stack) (atBlock next target w m' stack) := by
  have step : (atBlock label body v m stack).blockStep img = .next (atBlock next target w m' stack) := by
    rw [Thread.blockStep_enter hf, eval, Thread.transfer_jump_local, Thread.enter_of_blocks hf hb]
    rfl
  exact StepsN.of_blockStep hf step

private abbrev walkSaved : List (Fin Reg.count) := [3,4,5,7,10,12,13,14,15,22,39,50,51,53]

private structure HeaderValues where
  addr : BitVec 64
  left : BitVec 64
  base : BitVec 64
  tls : BitVec 64
  temp : BitVec 64
  limit : BitVec 64
  aux : BitVec 64
  phdr : BitVec 64
  saved : List Value
  baseRaw : Value

private def headerValues (v : Values Value Reg.count) : HeaderValues :=
  ⟨v[0].get 64, v[1].get 64, v[6].get 64, v[8].get 64, v[2].get 64, v[9].get 64,
    v[7].get 64, v[10].get 64, walkSaved.map (fun i => v[i]), v[6]⟩

private noncomputable abbrev headerAt (π : Placement) (b : Nat) := ((ir π).blocks b).getD (b0 π)

private def HeaderPath (img : Image KernelData) (π : Placement) (stack : List (Frame KernelData))
    (a b n : Nat) (v : Values Value Reg.count) (m m' : KernelData) (after : HeaderValues) : Prop :=
  ∃ w, StepsN img n (atBlock a (headerAt π a) v m stack) (atBlock b (headerAt π b) w m' stack) ∧
    headerValues w = after

private theorem HeaderPath.then {img π stack a b d n k v m₀ m₁ m₂ r s}
    (h : HeaderPath img π stack a b n v m₀ m₁ r)
    (tail : ∀ w, headerValues w = r → HeaderPath img π stack b d k w m₁ m₂ s) :
    HeaderPath img π stack a d (n+k) v m₀ m₂ s := by
  obtain ⟨w, hs, hw⟩ := h
  obtain ⟨u, ht, hu⟩ := tail w hw
  exact ⟨u, hs.trans ht, hu⟩

private def HeaderRun (img : Image KernelData) (π : Placement) (stack : List (Frame KernelData))
    (a b n : Nat) (r : HeaderValues) (m m' : KernelData) (q : HeaderValues) : Prop :=
  ∀ v, headerValues v = r → HeaderPath img π stack a b n v m m' q

private theorem HeaderRun.trans {img π stack a b d n k r q s m₀ m₁ m₂}
    (first : HeaderRun img π stack a b n r m₀ m₁ q)
    (next : HeaderRun img π stack b d k q m₁ m₂ s) : HeaderRun img π stack a d (n+k) r m₀ m₂ s :=
  fun v h => (first v h).then next

section Walk
variable {img : Image KernelData} {π : Placement} (hf : img.func "__init_tls" = some (ir π))
    (r : HeaderValues) (m : KernelData) (stack : List (Frame KernelData))
include hf

private theorem loopTest (b : Nat) (dest : b = if r.left = 0 then 13 else 4) :
    HeaderRun img π stack 3 b 2 r m m r := by
  intro v hv
  subst r
  subst b
  by_cases h : (headerValues v).left = 0
  · rw [ite_eq_left h]
    refine ⟨?_, jump hf 3 13 (b3 π) (b13 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : (testFlags (v[1].get 64)).ZF.getD false = true := beq_iff_eq.mpr h
      rw [b3_eval, BitVec.and_self, ite_eq_left flag]
    · rfl
  · rw [ite_eq_right h]
    refine ⟨?_, jump hf 3 4 (b3 π) (b4 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : (testFlags (v[1].get 64)).ZF.getD false ≠ true := fun x => h (beq_iff_eq.mp x)
      rw [b3_eval, BitVec.and_self, ite_eq_right flag]
    · rfl

private theorem readType (rd : Readable m r.addr 4) (ty : BitVec 32)
    (ht : memLoad m r.addr 32 = ty) :
    HeaderRun img π stack 4 (if ty = 6 then 1 else 5) 3 r m m ({r with temp := ty.setWidth 64}) := by
  intro v hv
  subst r
  change Readable m (v[0].get 64) 4 at rd
  change memLoad m (v[0].get 64) 32 = ty at ht
  by_cases h : ty = 6
  · rw [ite_eq_left h]
    refine ⟨?_, jump hf 4 1 (b4 π) (b1 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : (cmpSpec (memLoad m (v[0].get 64) 32) 6).ZF = true := by rw [ht, cmpSpec_ZF, beq_iff_eq]; exact h
      rw [b4_eval, ite_eq_left rd, ite_eq_left flag]
    · rw [← ht]; rfl
  · rw [ite_eq_right h]
    refine ⟨?_, jump hf 4 5 (b4 π) (b5 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : ¬ (cmpSpec (memLoad m (v[0].get 64) 32) 6).ZF = true := by rw [ht, cmpSpec_ZF, beq_iff_eq]; exact h
      rw [b4_eval, ite_eq_left rd, ite_eq_right flag]
    · rw [← ht]; rfl

private theorem testDynamic :
    HeaderRun img π stack 5 (if r.temp.setWidth 32 = 2 then 6 else 8) 2 r m m r := by
  intro v hv
  subst r
  by_cases h : (headerValues v).temp.setWidth 32 = 2
  · rw [ite_eq_left h]
    refine ⟨?_, jump hf 5 6 (b5 π) (b6 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : ¬ (!(cmpSpec ((v[2].get 64).setWidth 32) 2).ZF) = true := by
        simp only [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]
        first | exact h | exact fun hn => hn h
      rw [b5_eval, ite_eq_right flag]
    · rfl
  · rw [ite_eq_right h]
    refine ⟨?_, jump hf 5 8 (b5 π) (b8 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : (!(cmpSpec ((v[2].get 64).setWidth 32) 2).ZF) = true := by
        simp only [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]
        first | exact h | exact fun hn => hn h
      rw [b5_eval, ite_eq_left flag]
    · rfl

private theorem testTls :
    HeaderRun img π stack 8 (if r.temp.setWidth 32 = 7 then 9 else 10) 2 r m m r := by
  intro v hv
  subst r
  by_cases h : (headerValues v).temp.setWidth 32 = 7
  · rw [ite_eq_left h]
    refine ⟨?_, jump hf 8 9 (b8 π) (b9 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : ¬ (!(cmpSpec ((v[2].get 64).setWidth 32) 7).ZF) = true := by
        simp only [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]
        first | exact h | exact fun hn => hn h
      rw [b8_eval, ite_eq_right flag]
    · rfl
  · rw [ite_eq_right h]
    refine ⟨?_, jump hf 8 10 (b8 π) (b10 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : (!(cmpSpec ((v[2].get 64).setWidth 32) 7).ZF) = true := by
        simp only [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]
        first | exact h | exact fun hn => hn h
      rw [b8_eval, ite_eq_left flag]
    · rfl

private theorem testStackType :
    HeaderRun img π stack 10 (if r.temp.setWidth 32 = 1685382481 then 11 else 2) 2 r m m r := by
  intro v hv
  subst r
  by_cases h : (headerValues v).temp.setWidth 32 = 1685382481
  · rw [ite_eq_left h]
    refine ⟨?_, jump hf 10 11 (b10 π) (b11 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : ¬ (!(cmpSpec ((v[2].get 64).setWidth 32) 1685382481).ZF) = true := by
        simp only [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]
        first | exact h | exact fun hn => hn h
      rw [b10_eval, ite_eq_right flag]
    · rfl
  · rw [ite_eq_right h]
    refine ⟨?_, jump hf 10 2 (b10 π) (b2 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : (!(cmpSpec ((v[2].get 64).setWidth 32) 1685382481).ZF) = true := by
        simp only [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]
        first | exact h | exact fun hn => hn h
      rw [b10_eval, ite_eq_left flag]
    · rfl

private theorem loadPhdrBase (rd : Readable m (r.addr + 16) 8) :
    HeaderRun img π stack 1 2 2 r m m ({r with base := r.phdr - memLoad m (r.addr + 16) 64, baseRaw := ⟨64, r.phdr - memLoad m (r.addr + 16) 64⟩}) := by
  intro v hv
  subst r
  refine ⟨?_, jump hf 1 2 (b1 π) (b2 π) rfl v m stack ?move, ?_⟩
  case move =>
    change Readable m (v[0].get 64 + 16) 8 at rd
    rw [b1_eval, ite_eq_left rd]
  · rfl

private theorem loadDynamicBase (rd : Readable m (r.addr + 16) 8) :
    HeaderRun img π stack 7 2 3 r m m ({r with base := r.temp - memLoad m (r.addr + 16) 64, baseRaw := ⟨64, r.temp - memLoad m (r.addr + 16) 64⟩}) := by
  intro v hv
  subst r
  refine ⟨?_, jump hf 7 2 (b7 π) (b2 π) rfl v m stack ?move, ?_⟩
  case move =>
    change Readable m (v[0].get 64 + 16) 8 at rd
    rw [b7_eval, ite_eq_left rd]
  · rfl

private theorem saveTls :
    HeaderRun img π stack 9 2 2 r m m ({r with tls := r.addr}) := by
  intro v hv
  subst r
  refine ⟨?_, jump hf 9 2 (b9 π) (b2 π) rfl v m stack ?move, ?_⟩
  case move =>
    exact b9_eval _ _ _ _
  · rfl

private theorem advanceHeader (rd : Readable m (r.aux + 32) 8) :
    HeaderRun img π stack 2 3 2 r m m ({r with
      addr := r.addr + memLoad m (r.aux + 32) 64, left := r.left - 1}) := by
  intro v hv
  subst r
  refine ⟨?_, jump hf 2 3 (b2 π) (b3 π) rfl v m stack ?move, ?_⟩
  case move =>
    change Readable m (v[7].get 64 + 32) 8 at rd
    rw [b2_eval, ite_eq_left rd]
  · rfl

private theorem dynamicSymbol (placed : Fn.__init_tls.code.Placed π img.code) :
    HeaderRun img π stack 6 (if π.sym "_DYNAMIC" = 0 then 2 else 7) 3 r m m ({r with temp := π.sym "_DYNAMIC"}) := by
  intro v hv
  subst r
  have absolute : (π.rel32 Fn.__init_tls.code 0).signExtend 64 = π.sym "_DYNAMIC" :=
    (placed.abs32s_eq_sym (r := 0) (rl := ⟨0x43, .abs32s, "_DYNAMIC", 0⟩) rfl rfl).trans (BitVec.add_zero _)
  by_cases h : π.sym "_DYNAMIC" = 0
  · rw [ite_eq_left h]
    refine ⟨?_, jump hf 6 2 (b6 π) (b2 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : (testFlags ((π.rel32 Fn.__init_tls.code 0).signExtend 64)).ZF.getD false = true := by
        change (((π.rel32 Fn.__init_tls.code 0).signExtend 64 == 0) = true)
        rwa [beq_iff_eq, absolute]
      rw [b6_eval, BitVec.and_self, ite_eq_left flag]
    · rw [← absolute]; rfl
  · rw [ite_eq_right h]
    refine ⟨?_, jump hf 6 7 (b6 π) (b7 π) rfl v m stack ?move, ?_⟩
    case move =>
      have flag : ¬ (testFlags ((π.rel32 Fn.__init_tls.code 0).signExtend 64)).ZF.getD false = true := by
        change ¬ (((π.rel32 Fn.__init_tls.code 0).signExtend 64 == 0) = true)
        rwa [beq_iff_eq, absolute]
      rw [b6_eval, BitVec.and_self, ite_eq_right flag]
    · rw [← absolute]; rfl

private theorem stackHeader (placed : Fn.__init_tls.code.Placed π img.code)
    (rd : Readable m (r.addr + 40) 8) (rs : Readable m (π.sym "__default_stacksize") 4) :
    let size := memLoad m (r.addr + 40) 64
    let old := (memLoad m (π.sym "__default_stacksize") 32).setWidth 64
    HeaderRun img π stack 11 (if old < size then 12 else 2) 4 r m m
      {r with temp := size, limit := old} := by
  dsimp only
  intro v hv
  subst r
  have reloc := placed.pcrel_eq_sym (r := 1) (rl := ⟨0x6e, .pc32, "__default_stacksize", -4⟩)
    rfl (.inl rfl) (j := 32) (len := 7) (by decide +kernel)
  change π.pc Fn.__init_tls.code 32 + 7 + (π.rel32 Fn.__init_tls.code 1).signExtend 64 = π.sym "__default_stacksize" at reloc
  change Readable m (v[0].get 64 + 40) 8 at rd
  have cf : (cmpSpec ((memLoad m (π.sym "__default_stacksize") 32).setWidth 64)
      (memLoad m (v[0].get 64 + 40) 64)).CF =
      decide ((memLoad m (π.sym "__default_stacksize") 32).setWidth 64 <
        memLoad m ((headerValues v).addr + 40) 64) := rfl
  by_cases h : (memLoad m (π.sym "__default_stacksize") 32).setWidth 64 < memLoad m ((headerValues v).addr + 40) 64
  · rw [ite_eq_left h]
    refine ⟨?_, jump hf 11 12 (b11 π) (b12 π) rfl v m stack ?move, ?_⟩
    case move =>
      rw [b11_eval, reloc, ite_eq_left rd, ite_eq_left rs, ite_eq_right (show
        ¬ (!(cmpSpec ((memLoad m (π.sym "__default_stacksize") 32).setWidth 64)
          (memLoad m (v[0].get 64 + 40) 64)).CF) = true by
            rw [cf, decide_eq_true h]; decide)]
    · rfl
  · rw [ite_eq_right h]
    refine ⟨?_, jump hf 11 2 (b11 π) (b2 π) rfl v m stack ?move, ?_⟩
    case move =>
      rw [b11_eval, reloc, ite_eq_left rd, ite_eq_left rs, ite_eq_left (show
        (!(cmpSpec ((memLoad m (π.sym "__default_stacksize") 32).setWidth 64)
          (memLoad m (v[0].get 64 + 40) 64)).CF) = true by
            rw [cf, decide_eq_false h]; decide)]
    · rfl

private theorem storeStackSize (placed : Fn.__init_tls.code.Placed π img.code)
    (wr : Writable img.code m (π.sym "__default_stacksize") 4) :
    let capped := if DEFAULT_STACK_MAX < r.temp then DEFAULT_STACK_MAX else r.temp
    HeaderRun img π stack 12 2 5 r m (memStore m (π.sym "__default_stacksize") (capped.setWidth 32))
      {r with temp := capped, limit := DEFAULT_STACK_MAX} := by
  dsimp only
  intro v hv
  subst r
  have reloc := placed.pcrel_eq_sym (r := 2) (rl := ⟨0x86, .pc32, "__default_stacksize", -4⟩)
    rfl (.inl rfl) (j := 38) (len := 6) (by decide +kernel)
  change π.pc Fn.__init_tls.code 38 + 6 + (π.rel32 Fn.__init_tls.code 2).signExtend 64 = π.sym "__default_stacksize" at reloc
  have cond : (!((cmpSpec (v[2].get 64) 8388608).CF || (cmpSpec (v[2].get 64) 8388608).ZF)) = true ↔
      DEFAULT_STACK_MAX < (headerValues v).temp := by
    change ((!((decide ((v[2].get 64).toNat < 8388608)) || _)) = true) ↔ _
    rw [cmpSpec_ZF]; simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    change (¬ _ ∧ _) ↔ (8388608 : Nat) < (v[2].get 64).toNat
    bv_omega
  refine ⟨?_, jump hf 12 2 (b12 π) (b2 π) rfl v m stack ?move, ?_⟩
  case move =>
    simp only [b12_eval, reloc, ite_eq_left wr, cond]
    rfl
  · rfl

private noncomputable def headerStore (m : KernelData) (a : BitVec 64) (p : Phdr) :=
  if p.type = 0x6474e551 ∧ (memLoad m a 32).setWidth 64 < p.memsz then
    memStore m a ((if DEFAULT_STACK_MAX < p.memsz then DEFAULT_STACK_MAX else p.memsz).setWidth 32)
  else m

private def tlsPtr (p : Option Phdr) : BitVec 64 := (p.map (·.addr)).getD 0

private theorem walkHeader (placed : Fn.__init_tls.code.Placed π img.code) (p : Phdr)
    (prev : Option Phdr) (htls : r.tls = tlsPtr prev) (ha : r.addr = p.addr) (nonzero : r.left ≠ 0)
    (rt : Readable m r.addr 4) (ty : memLoad m r.addr 32 = p.type)
    (rv : Readable m (r.addr + 16) 8) (va : memLoad m (r.addr + 16) 64 = p.vaddr)
    (rm : Readable m (r.addr + 40) 8) (ms : memLoad m (r.addr + 40) 64 = p.memsz)
    (rs : Readable m (π.sym "__default_stacksize") 4) (ws : Writable img.code m (π.sym "__default_stacksize") 4)
    (stride : Readable m (r.aux + 32) 8) :
    let m' := headerStore m (π.sym "__default_stacksize") p
    let acc := scanPhdr r.phdr (π.sym "_DYNAMIC") (r.base, prev, memLoad m (π.sym "__default_stacksize") 32) p
    ∃ n temp limit baseRaw, n ≤ 24 ∧ HeaderRun img π stack 3 3 n r m m'
      {r with addr := r.addr + memLoad m' (r.aux + 32) 64, left := r.left - 1, base := acc.1, tls := tlsPtr acc.2.1, temp, limit, baseRaw} := by
  dsimp only
  let a := π.sym "__default_stacksize"
  let acc := scanPhdr r.phdr (π.sym "_DYNAMIC") (r.base, prev, memLoad m a 32) p
  have finish {k q m'} (path : HeaderRun img π stack 3 2 k r m m' q)
      (bound : k + 2 ≤ 24) (store : m' = headerStore m a p)
      (shape : q = {r with base := acc.1, tls := tlsPtr acc.2.1, temp := q.temp, limit := q.limit, baseRaw := q.baseRaw}) :
      ∃ n temp limit baseRaw, n ≤ 24 ∧ HeaderRun img π stack 3 3 n r m (headerStore m a p)
        {r with addr := r.addr + memLoad (headerStore m a p) (r.aux + 32) 64, left := r.left - 1, base := acc.1, tls := tlsPtr acc.2.1, temp, limit, baseRaw} := by
    subst m'
    have aux := congrArg HeaderValues.aux shape
    change q.aux = r.aux at aux
    have rd : Readable (headerStore m a p) (q.aux + 32) 8 := by
      rw [aux, headerStore]; split
      · exact stride.memStore _ _
      · exact stride
    have path' := path.trans (advanceHeader hf q _ stack rd)
    refine ⟨_, q.temp, q.limit, q.baseRaw, bound, ?_⟩
    have hEnd := congrArg (fun (u : HeaderValues) =>
      {u with addr := u.addr + memLoad (headerStore m a p) (u.aux + 32) 64, left := u.left - 1}) shape
    exact hEnd ▸ path'
  have first := loopTest hf r m stack 4 (by rw [ite_eq_right (show r.left ≠ 0 from nonzero)])
  let t := {r with temp := p.type.setWidth 64}
  have read := readType hf r m stack rt p.type ty
  have bits : t.temp.setWidth 32 = p.type := by change (p.type.setWidth 64).setWidth 32 = _; bv_omega
  by_cases hp : p.type = 6
  · rw [ite_eq_left hp] at read
    apply finish ((first.trans read).trans (loadPhdrBase hf t m stack rv)) (by decide)
    · simp [headerStore, hp]
    · simp [acc, scanPhdr, PT_PHDR, hp, t, htls]; exact va
  rw [ite_eq_right hp] at read
  have p5 := testDynamic hf t m stack
  rw [bits] at p5
  by_cases hd : p.type = 2
  · rw [ite_eq_left hd] at p5
    have dyn := dynamicSymbol hf t m stack placed
    by_cases zero : π.sym "_DYNAMIC" = 0
    · rw [ite_eq_left zero] at dyn
      apply finish (((first.trans read).trans p5).trans dyn) (by decide)
      · simp [headerStore, hd]
      · simp [acc, scanPhdr, PT_PHDR, Elf.PT_DYNAMIC, hd, t, zero, htls]
    · rw [ite_eq_right zero] at dyn
      apply finish ((((first.trans read).trans p5).trans dyn).trans (loadDynamicBase hf _ m stack rv)) (by decide)
      · simp [headerStore, hd]
      · simp [acc, scanPhdr, PT_PHDR, Elf.PT_DYNAMIC, hd, t, htls] <;> simp at zero va <;> simp [zero, va]
  rw [ite_eq_right hd] at p5
  have p8 := testTls hf t m stack
  rw [bits] at p8
  by_cases tls : p.type = 7
  · rw [ite_eq_left tls] at p8
    apply finish ((((first.trans read).trans p5).trans p8).trans (saveTls hf t m stack)) (by decide)
    · simp [headerStore, tls]
    · by_cases nz : p.addr = 0 <;> simp [acc, scanPhdr, PT_PHDR, Elf.PT_DYNAMIC, Elf.PT_TLS, tls, ha, t, tlsPtr, nz] <;> simp at nz <;> simp [nz]
  rw [ite_eq_right tls] at p8
  have p10 := testStackType hf t m stack
  rw [bits] at p10
  by_cases gs : p.type = 0x6474e551
  · rw [ite_eq_left gs] at p10
    have check := stackHeader hf t m stack placed rm rs
    by_cases grow : (memLoad m (π.sym "__default_stacksize") 32).setWidth 64 < p.memsz
    · have jump12 := storeStackSize hf {t with temp := p.memsz, limit := (memLoad m a 32).setWidth 64} m stack placed ws
      simp only [show t.addr = r.addr from rfl, ms, ite_eq_left grow] at check
      apply finish ((((((first.trans read).trans p5).trans p8).trans p10).trans check).trans jump12) (by decide)
      · simp [headerStore, gs, grow, a]
      · simp [acc, scanPhdr, PT_PHDR, Elf.PT_DYNAMIC, Elf.PT_TLS, Elf.PT_GNU_STACK, gs, t, htls, a, grow]
    · simp only [show t.addr = r.addr from rfl, ms, ite_eq_right grow] at check
      apply finish (((((first.trans read).trans p5).trans p8).trans p10).trans check) (by decide)
      · simp [headerStore, gs, grow, a]
      · simp [acc, scanPhdr, PT_PHDR, Elf.PT_DYNAMIC, Elf.PT_TLS, Elf.PT_GNU_STACK, gs, t, htls, a, grow]
  · rw [ite_eq_right gs] at p10
    apply finish ((((first.trans read).trans p5).trans p8).trans p10) (by decide)
    · rw [headerStore, ite_eq_right (fun h => gs h.1)]
    · simp [acc, scanPhdr, PT_PHDR, Elf.PT_DYNAMIC, Elf.PT_TLS, Elf.PT_GNU_STACK, t, htls] <;> simp at hp hd tls gs <;> simp [hp, hd, tls, gs]

omit hf

private theorem headerStore_effect (a : BitVec 64) (p : Phdr) (prev : Option Phdr)
    (wr : Writable img.code m a 4) :
    let acc := scanPhdr r.phdr (π.sym "_DYNAMIC") (r.base, prev, memLoad m a 32) p
    StoreFrame m (headerStore m a p) [(a, 4)] ∧ memLoad (headerStore m a p) a 32 = acc.2.2 := by
  dsimp only
  rw [headerStore]
  split
  next h =>
    refine ⟨StoreFrame.store _ _ _, ?_⟩
    rw [memLoad_memStore_kernel img.code m a (by decide) (by decide) _ wr]
    simp [scanPhdr, h.1, PT_PHDR, Elf.PT_DYNAMIC, Elf.PT_TLS, Elf.PT_GNU_STACK, h.2]
  next h =>
    refine ⟨.refl _ _, ?_⟩
    unfold scanPhdr
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    split <;> first | contradiction | rfl

private theorem headerField {m m' : KernelData} {a b : BitVec 64} {len : Nat} (h : StoreFrame m m' [(a, len)])
    {n : Nat} (read : Readable m b n) (apart : Apart m b n a len) (i bits : Nat)
    (inside : i < n) (fits : i + bits / 8 ≤ n) :
    memLoad m' (b + BitVec.ofNat 64 i) bits = memLoad m (b + BitVec.ofNat 64 i) bits := by
  have addr := toNat_add_ofNat read.1 inside
  apply h.loads _ bits (by have := read.1; omega)
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  exact (apart.symm.sub read.1 (by omega) (by omega)).symm

private theorem phdrs_kept {m m' : KernelData} {ps : List Phdr} {b stride a : BitVec 64} {len : Nat}
    (table : PhdrsAt m b stride ps) (h : StoreFrame m m' [(a, len)])
    (apart : ∀ q ∈ ps, Apart m q.addr 56 a len) : PhdrsAt m' b stride ps := by
  intro i hi
  obtain ⟨addr, rd, ty, va, fs, ms, al⟩ := table i hi
  have sep := apart ps[i] (List.getElem_mem hi)
  refine ⟨addr, h.keptApart.readable rd, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by simpa using headerField h rd sep 0 32 (by decide) (by decide) : memLoad m' ps[i].addr 32 = _).trans ty
  · exact (headerField h rd sep 16 64 (by decide) (by decide)).trans va
  · exact (headerField h rd sep 32 64 (by decide) (by decide)).trans fs
  · exact (headerField h rd sep 40 64 (by decide) (by decide)).trans ms
  · exact (headerField h rd sep 48 64 (by decide) (by decide)).trans al

private theorem phdrs_tail {m m' : KernelData} {p : Phdr} {ps : List Phdr} {b stride a : BitVec 64}
    (table : PhdrsAt m b stride (p :: ps)) (h : StoreFrame m m' [(a, 4)])
    (apart : ∀ q ∈ ps, Apart m q.addr 56 a 4) : PhdrsAt m' (b + stride) stride ps := by
  apply phdrs_kept _ h apart
  intro i hi
  obtain ⟨addr, fields⟩ := table (i+1) (by simpa using hi)
  exact ⟨addr.trans (by rw [BitVec.ofNat_add, BitVec.add_mul]; bv_omega), fields⟩

include hf

private theorem walkHeaders (placed : Fn.__init_tls.code.Placed π img.code) (ps : List Phdr)
    (prev : Option Phdr) (stride : BitVec 64) (htls : r.tls = tlsPtr prev)
    (count : r.left.toNat = ps.length) (table : PhdrsAt m r.addr stride ps)
    (dataApart : ∀ p ∈ ps, Apart m p.addr 56 (π.sym "__default_stacksize") 4)
    (auxApart : Apart m (r.aux + 32) 8 (π.sym "__default_stacksize") 4)
    (auxRead : Readable m (r.aux + 32) 8) (auxVal : memLoad m (r.aux + 32) 64 = stride)
    (rs : Readable m (π.sym "__default_stacksize") 4) (ws : Writable img.code m (π.sym "__default_stacksize") 4) :
    let result := ps.foldl (scanPhdr r.phdr (π.sym "_DYNAMIC"))
      (r.base, prev, memLoad m (π.sym "__default_stacksize") 32)
    ∃ n q m', n ≤ 24 * ps.length + 2 ∧ HeaderRun img π stack 3 13 n r m m' q ∧
      StoreFrame m m' [(π.sym "__default_stacksize", 4)] ∧ q.base = result.1 ∧ q.tls = tlsPtr result.2.1 ∧
      memLoad m' (π.sym "__default_stacksize") 32 = result.2.2 ∧ q.saved = r.saved ∧ q.aux = r.aux ∧ q.phdr = r.phdr := by
  induction ps generalizing r m prev with
  | nil =>
    have zero : r.left = 0 := BitVec.eq_of_toNat_eq count
    exact ⟨2, r, m, by decide, loopTest hf r m stack 13 (by rw [ite_eq_left zero]),
      .refl _ _, rfl, htls, rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨addr, rd, ty, va, _, ms, _⟩ := table 0 (by simp)
    simp only [List.getElem_cons_zero] at rd ty va ms
    have addr : p.addr = r.addr := addr.trans (by bv_omega)
    have nonzero : r.left ≠ 0 := by intro z; rw [z] at count; simp at count
    have rdField (i bits : Nat) (hi : i < 56) (hb : i + bits ≤ 56) : Readable m (p.addr + BitVec.ofNat 64 i) bits := by
      have v := toNat_add_ofNat rd.1 hi
      exact rd.sub (by omega) (by omega)
    rw [addr] at ty va ms
    have one := walkHeader hf r m stack placed p prev htls addr.symm nonzero
      (addr ▸ rd.sub (Nat.le_refl _) (show p.addr.toNat + 4 ≤ p.addr.toNat + 56 by omega)) ty
      (addr ▸ rdField 16 8 (by decide) (by decide)) va (addr ▸ rdField 40 8 (by decide) (by decide)) ms rs ws auxRead
    obtain ⟨n, temp, limit, baseRaw, bound, step⟩ := one
    let a := π.sym "__default_stacksize"
    let acc := scanPhdr r.phdr (π.sym "_DYNAMIC") (r.base, prev, memLoad m a 32) p
    let m' := headerStore m a p
    obtain ⟨frame, size⟩ := headerStore_effect (π := π) r m a p prev ws
    have stride' : memLoad m' (r.aux + 32) 64 = stride := (frame.loads _ 64 auxRead.1
      (fun w hw => List.mem_singleton.mp hw ▸ auxApart)).trans auxVal
    let r' := {r with addr := r.addr + stride, left := r.left - 1, base := acc.1, tls := tlsPtr acc.2.1, temp, limit, baseRaw}
    have oneStep : HeaderRun img π stack 3 3 n r m m' r' := by
      dsimp only [r']
      rw [← stride']
      exact step
    have count' : r'.left.toNat = ps.length := by
      change (r.left - 1).toNat = ps.length
      simp only [List.length_cons] at count
      rw [BitVec.toNat_sub_of_le (show (1 : BitVec 64) ≤ r.left by change 1 ≤ r.left.toNat; omega)]
      change r.left.toNat - 1 = _
      omega
    have tail := ih r' m' acc.2.1 rfl count' (phdrs_tail table frame (fun q hq => dataApart q (.tail _ hq)))
      (fun q hq => frame.keptApart.apart (dataApart q (.tail _ hq))) (frame.keptApart.apart auxApart) (frame.keptApart.readable auxRead)
      stride' (frame.keptApart.readable rs) (frame.keptApart.writable ws)
    obtain ⟨k, q, m'', kbound, path, old, base, tls, stackSize, saved, aux, phdr⟩ := tail
    have kept := (frame.trans old).mono (fun w hw => (List.mem_append.mp hw).elim id id)
    refine ⟨n+k, q, m'', ?_, oneStep.trans path, kept, ?_, ?_, ?_, saved, aux, phdr⟩
    · simp only [List.length_cons, Nat.mul_succ]; omega
    all_goals
      let fold := ps.foldl (scanPhdr r.phdr (π.sym "_DYNAMIC"))
      have eq : fold (r'.base, acc.2.1, memLoad m' a 32) = fold acc :=
        congrArg fold (show (r'.base, acc.2.1, memLoad m' a 32) = acc by rw [show memLoad m' a 32 = acc.2.2 from size])
      first
      | exact base.trans (congrArg Prod.fst eq)
      | exact tls.trans (congrArg (fun x => tlsPtr x.2.1) eq)
      | exact stackSize.trans (congrArg (fun x => x.2.2) eq)

omit hf

theorem walkTls {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_tls" = some (ir π)) (v : Values Value Reg.count)
    (m : KernelData) (stack : List (Frame KernelData))
    (nonzero : v[1].get 64 ≠ 0) (readable : Readable m (v[0].get 64) 4)
    (tls : memLoad m (v[0].get 64) 32 = 7) (stride : Readable m (v[7].get 64 + 32) 8) :
    ∃ w, StepsN img 13 (atBlock 3 (b3 π) v m stack) (atBlock 3 (b3 π) w m stack) ∧
      w[0].get 64 = v[0].get 64 + memLoad m (v[7].get 64 + 32) 64 ∧
      w[1].get 64 = v[1].get 64 - 1 ∧ w[8].get 64 = v[0].get 64 ∧
      RegistersPreserved [3,4,5,6,7,10,12,13,14,15,22,39,50,51,53] v w := by
  let r := headerValues v
  let t := {r with temp := (7 : BitVec 32).setWidth 64}
  have a := loopTest hf r m stack 4 (by rw [ite_eq_right (show r.left ≠ 0 from nonzero)])
  have b := readType hf r m stack readable 7 tls
  have d := testDynamic hf t m stack
  have e := testTls hf t m stack
  have f := saveTls hf t m stack
  have g := advanceHeader hf {t with tls := t.addr} m stack stride
  have src := (((((a.trans b).trans d).trans e).trans f).trans g) v rfl
  obtain ⟨w, steps, values⟩ := src
  refine ⟨w, steps, congrArg HeaderValues.addr values, congrArg HeaderValues.left values,
    congrArg HeaderValues.tls values, ?_⟩
  have saved : RegistersPreserved walkSaved v w := List.map_inj_left.mp (congrArg HeaderValues.saved values)
  intro i hi
  by_cases eq : i = 6
  · subst i
    exact congrArg HeaderValues.baseRaw values
  · exact saved i (by revert eq; revert hi; decide +revert)

private theorem writtenApart {m : KernelData} {ws : List Range} {x y : Range}
    (apart : ws.Pairwise (fun w w' => Apart m w.1 w.2 w'.1 w'.2)) (hx : x ∈ ws) (hy : y ∈ ws)
    (hne : x ≠ y) : Apart m x.1 x.2 y.1 y.2 := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp apart
    obtain rfl | hxt := List.mem_cons.mp hx
    · obtain rfl | hy := List.mem_cons.mp hy
      · exact (hne rfl).elim
      · exact head _ hy
    · obtain rfl | hy := List.mem_cons.mp hy
      · exact (head _ hxt).symm
      · exact ih tail hxt hy

private theorem headerScanNextPage {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (placed : Fn.__init_tls.code.Placed π img.code) (c : InitTlsCall)
    {layout : Prop} {writes : List Range} (ok : InitTlsOk (InitTlsSyms.of π) img.code c layout writes)
    (stackFrame : (c.rsp - 80, 80) ∈ writes) (global : (π.sym "__default_stacksize", 4) ∈ writes)
    (stack : List (Frame KernelData)) :
    let s := InitTlsSyms.of π
    ∃ n v m, n ≤ 10 + 24 * c.phdrs.length ∧
      StepsN img n (atBlock 0 (b0 π) c.args c.mem stack) (atBlock 13 (b13 π) v m stack) ∧
      v[6].get 64 = (c.scan s).1 ∧ v[8].get 64 = ((c.tls s).map (·.addr)).getD 0 ∧
      v[4].get 64 = c.rsp - 24 ∧ RegistersPreserved calleeSaved c.args v ∧
      memLoad m (c.rsp - 8) 64 = c.args[3].get 64 ∧
      memLoad m s.defaultStacksize 32 = c.stackSize s ∧
      (∃ backing, m = {c.mem with backing}) ∧
      m.backing.nextPage = c.mem.backing.nextPage ∧ LoadsKept c.mem c.mem m [(c.rsp - 8, 8), (s.defaultStacksize, 4)] := by
  let s := InitTlsSyms.of π
  let a := s.defaultStacksize
  let slot := c.rsp - 8
  let m₁ := memStore c.mem slot (c.args[3].get 64)
  have hf := Image.func_of_entry entry
  have frameRead : Readable c.mem (c.rsp - 80) 80 := (ok.written _ stackFrame).1
  have lo := frameRead.1
  have slotLo : (c.rsp - 80).toNat ≤ slot.toNat ∧ slot.toNat + 8 ≤ (c.rsp - 80).toNat + 80 := by
    dsimp only [slot]; unfold Memory.userLimit at lo; bv_omega
  have push : Writable img.code c.mem slot 8 := (ok.written _ stackFrame).2.1.sub slotLo.1 slotLo.2
  have pushed : StoreFrame c.mem m₁ [(slot, 8)] :=
    StoreFrame.store _ _ _
  have subSlot {b n} (ha : Apart c.mem b n (c.rsp - 80) 80) : Apart c.mem b n slot 8 :=
    ha.sub lo slotLo.1 slotLo.2
  have apartAux (w) (hw : w ∈ writes) : Apart c.mem (c.aux + 24) 24 w.1 w.2 :=
    ok.readsApart (c.aux + 24, 24) (by simp [InitTlsCall.reads]) _ hw
  have apartPh (p) (hp : p ∈ c.phdrs) (w) (hw : w ∈ writes) : Apart c.mem p.addr 56 w.1 w.2 :=
    ok.readsApart (p.addr, 56) (by simp only [InitTlsCall.reads, List.mem_append, List.mem_map]; exact Or.inl (.inr ⟨p, hp, rfl⟩)) _ hw
  have ss : Apart c.mem a 4 slot 8 := subSlot (writtenApart ok.writesApart global stackFrame (by
    intro h; exact (by decide : (4 : Nat) ≠ 80) (congrArg Prod.snd h)))
  have ra (i : Nat) (hi : i ≤ 16) : Readable c.mem (c.aux + BitVec.ofNat 64 (24+i)) 8 := by
    have base : c.aux + BitVec.ofNat 64 (24+i) = (c.aux + 24) + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [base]
    have ei := toNat_add_ofNat ok.aux.1 (i := i) (by omega)
    exact ok.aux.sub (by omega) (by omega)
  have loadAux (i : Nat) (hi : i ≤ 16) :
      memLoad m₁ (c.aux + BitVec.ofNat 64 (24+i)) 64 = memLoad c.mem (c.aux + BitVec.ofNat 64 (24+i)) 64 := by
    have eq : c.aux + BitVec.ofNat 64 (24+i) = (c.aux + 24) + BitVec.ofNat 64 i := by rw [BitVec.ofNat_add]; bv_omega
    rw [eq]; exact headerField pushed ok.aux (subSlot (apartAux _ stackFrame)) i 64 (by omega) (by omega)
  have start : ∃ v, StepsN img 8 (atBlock 0 (b0 π) c.args c.mem stack) (atBlock 3 (b3 π) v m₁ stack) ∧
      v[6].get 64 = 0 ∧ v[8].get 64 = 0 ∧ v[10].get 64 = c.auxPhdr ∧ v[0].get 64 = c.auxPhdr ∧
      v[1].get 64 = c.auxPhnum ∧ v[7].get 64 = c.aux ∧ v[4].get 64 = c.rsp - 24 ∧ RegistersPreserved calleeSaved c.args v := by
    refine ⟨?_, jump hf 0 3 (b0 π) (b3 π) rfl c.args c.mem stack ?move, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case move =>
      have rd24 : Readable (memStore c.mem (c.args[4].get 64 - 8) (c.args[3].get 64)) (c.args[7].get 64 + 24) 8 :=
        pushed.keptApart.readable (ra 0 (by decide))
      have rd40 : Readable (memStore c.mem (c.args[4].get 64 - 8) (c.args[3].get 64)) (c.args[7].get 64 + 40) 8 :=
        pushed.keptApart.readable (ra 16 (by decide))
      rw [b0_eval, ite_eq_left push, ite_eq_left rd24, ite_eq_left rd40]
    · rfl
    · rfl
    · exact loadAux 0 (by decide)
    · exact loadAux 0 (by decide)
    · exact loadAux 16 (by decide)
    · rfl
    · rfl
    · change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  obtain ⟨v, path, base, tls, phdr, addr, left, aux, rsp, saved⟩ := start
  let r := headerValues v
  have auxEq : r.aux = c.aux := aux
  have raddr : r.addr = c.auxPhdr := addr
  have rphdr : r.phdr = c.auxPhdr := phdr
  have rbase : r.base = 0 := base
  have table := phdrs_kept ok.phdrs pushed fun p h => subSlot (apartPh p h _ stackFrame)
  have strideApart : Apart c.mem (c.aux + 32) 8 a 4 := by
    have eq : (c.aux + 32).toNat = (c.aux + 24).toNat + 8 := by
      have av := toNat_add_ofNat ok.aux.1 (i := 8) (by decide)
      exact (congrArg BitVec.toNat (show c.aux + 32 = c.aux + 24 + BitVec.ofNat 64 8 by bv_omega)).trans av
    exact ((apartAux _ global).symm.sub ok.aux.1 (by omega) (by omega)).symm
  have st : memLoad m₁ a 32 = memLoad c.mem a 32 :=
    pushed.loads _ 32 (ok.written _ global).1.1 (fun w hw => List.mem_singleton.mp hw ▸ ss)
  have hcount : r.left.toNat = c.phdrs.length := (congrArg BitVec.toNat left).trans ok.phnum.symm
  have run := walkHeaders hf r m₁ stack placed c.phdrs none c.auxPhent tls hcount (raddr ▸ table)
    (fun p hp => pushed.keptApart.apart (apartPh p hp _ global)) (auxEq ▸ pushed.keptApart.apart strideApart)
    (auxEq ▸ pushed.keptApart.readable (ra 8 (by decide))) (auxEq ▸ loadAux 8 (by decide))
    (pushed.keptApart.readable (ok.written _ global).1) (pushed.keptApart.writable (ok.written _ global).2.1)
  obtain ⟨n, q, m, bound, loop, frame, hb, ht, hs, hk, _, _⟩ := run
  obtain ⟨w, steps, values⟩ := loop v rfl
  have summary : c.phdrs.foldl (scanPhdr r.phdr (π.sym "_DYNAMIC")) (r.base, none, memLoad m₁ a 32) = c.scan s := by
    rw [rphdr, rbase, st]; rfl
  have kept : RegistersPreserved walkSaved v w := List.map_inj_left.mp ((congrArg HeaderValues.saved values).trans hk)
  have pad : Readable c.mem slot 8 := frameRead.sub slotLo.1 slotLo.2
  refine ⟨8+n, w, m, by omega, path.trans steps, (congrArg HeaderValues.base values).trans (hb.trans (congrArg Prod.fst summary)),
    (congrArg HeaderValues.tls values).trans (ht.trans (congrArg (fun x => tlsPtr x.2.1) summary)),
    (congrArg (Value.get 64) (kept.get 4 (by decide) (by decide))).trans rsp, saved.trans (kept.mono (by decide)), ?_,
    hs.trans (congrArg (fun x => x.2.2) summary), ?_, frame.nextPage.trans pushed.nextPage, ?_⟩
  · exact (frame.keptApart.load (pushed.keptApart.readable pad) (fun w hw => List.mem_singleton.mp hw ▸ pushed.keptApart.apart ss.symm)).trans
      (memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ push)
  · obtain ⟨b, eq⟩ := frame.backing
    obtain ⟨b', e'⟩ := pushed.backing
    exact ⟨b, eq.trans (congrArg (fun k : KernelData => {k with backing := b}) e')⟩
  · exact pushed.loads.trans (fun x bits low disjoint => frame.loads x bits low
      (fun w hw => pushed.keptApart.apart (disjoint w hw)))

theorem headerScan {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (placed : Fn.__init_tls.code.Placed π img.code) (c : InitTlsCall)
    {layout : Prop} {writes : List Range} (ok : InitTlsOk (InitTlsSyms.of π) img.code c layout writes)
    (stackFrame : (c.rsp - 80, 80) ∈ writes) (global : (π.sym "__default_stacksize", 4) ∈ writes)
    (stack : List (Frame KernelData)) :
    let s := InitTlsSyms.of π
    ∃ n v m, n ≤ 10 + 24 * c.phdrs.length ∧
      StepsN img n (atBlock 0 (b0 π) c.args c.mem stack) (atBlock 13 (b13 π) v m stack) ∧
      v[6].get 64 = (c.scan s).1 ∧ v[8].get 64 = ((c.tls s).map (·.addr)).getD 0 ∧
      v[4].get 64 = c.rsp - 24 ∧ RegistersPreserved calleeSaved c.args v ∧
      memLoad m (c.rsp - 8) 64 = c.args[3].get 64 ∧
      memLoad m s.defaultStacksize 32 = c.stackSize s ∧
      (∃ backing, m = {c.mem with backing}) ∧
      LoadsKept c.mem c.mem m [(c.rsp - 8, 8), (s.defaultStacksize, 4)] := by
  obtain ⟨n,v,m,b,p,a,t,sp,save,rbx,ss,back,_,loads⟩ := headerScanNextPage entry placed c ok stackFrame global stack
  exact ⟨n,v,m,b,p,a,t,sp,save,rbx,ss,back,loads⟩

end Walk

private abbrev setupSaved : List (Fin Reg.count) := [4,5,12,13,14,15,22,39,50,51,53]

def storeWords (m : KernelData) (pairs : List (BitVec 64 × BitVec 64)) : KernelData :=
  pairs.foldl (fun k av => memStore k av.1 av.2) m

private theorem storeWords_kept (m : KernelData) (pairs : List (BitVec 64 × BitVec 64)) :
    let final := storeWords m pairs
    let writes := pairs.map (fun av => (av.1, 8))
    (∃ b, final = {m with backing := b}) ∧ LoadsKept m m final writes := by
  induction pairs generalizing m with
  | nil => exact ⟨⟨m.backing,rfl⟩, fun _ _ _ _ => rfl⟩
  | cons av pairs ih =>
    obtain ⟨⟨b,e⟩, frame⟩ := ih (memStore m av.1 av.2)
    obtain ⟨b₀,e₀⟩ := memStore_kernel_eq m av.1 av.2
    refine ⟨⟨b, e.trans (congrArg (fun k : KernelData => {k with backing := b}) e₀)⟩, ?_⟩
    exact (LoadsKept.store rfl _ _).trans (fun x bits low away => frame x bits low
      (fun w hw => (away w hw).memStore _ _))

private theorem word_read {m : KernelData} {n : Nat} {a : BitVec 64} (rd : Readable m a n)
    (i : Nat) (inside : i+8 ≤ n) : Readable m (a + BitVec.ofNat 64 i) 8 := by
  have eq := toNat_add_ofNat rd.1 (i := i) (by omega)
  exact rd.sub (by omega) (by omega)

private theorem word_write {code : CodeMap} {m : KernelData} {n : Nat} {a : BitVec 64} (wr : Writable code m a n)
    (i : Nat) (inside : i+8 ≤ n) : Writable code m (a + BitVec.ofNat 64 i) 8 := by
  have eq := toNat_add_ofNat wr.1 (i := i) (by omega)
  exact wr.sub (by omega) (by omega)

private theorem word_apart {m : KernelData} {a b : BitVec 64} {n k : Nat} (h : Apart m a n b k)
    (la : a.toNat+n ≤ Memory.userLimit) (lb : b.toNat+k ≤ Memory.userLimit)
    (i j : Nat) (hi : i+8 ≤ n) (hj : j+8 ≤ k) :
    Apart m (a + BitVec.ofNat 64 i) 8 (b + BitVec.ofNat 64 j) 8 := by
  have ei := toNat_add_ofNat la (i := i) (by omega)
  have ej := toNat_add_ofNat lb (i := j) (by omega)
  exact ((h.symm.sub la (by omega) (by omega)).symm).sub lb (by omega) (by omega)

private theorem chosenHeader (c : InitTlsCall) (s : InitTlsSyms) {p : Phdr} (h : c.tls s = some p) :
    p ∈ c.phdrs ∧ p.addr ≠ 0 := by
  have fold (ps : List Phdr) (start : BitVec 64 × Option Phdr × BitVec 32)
      (last : (ps.foldl (scanPhdr c.auxPhdr s.dynamic) start).2.1 = some p) :
      start.2.1 = some p ∨ (p ∈ ps ∧ p.addr ≠ 0) := by
    induction ps generalizing start with
    | nil => exact .inl last
    | cons q ps ih =>
      obtain early | ⟨mem, nz⟩ := ih _ last
      · unfold scanPhdr at early
        split at early <;> first | exact .inl early | skip
        split at early <;> first | exact .inl early | skip
        split at early
        · dsimp only at early
          split at early <;> first | contradiction | skip
          obtain rfl := Option.some.inj early
          exact .inr ⟨.head _, by assumption⟩
        · split at early <;> exact .inl early
      · exact .inr ⟨.tail _ mem, nz⟩
  exact (fold c.phdrs (0, none, memLoad c.mem s.defaultStacksize 32) h).resolve_left (by intro h; cases h)

section Setup
variable {img : Image KernelData} {π : Placement} (hf : img.func "__init_tls" = some (ir π))
    (placed : code.Placed π img.code) (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))

include hf

private theorem selectModule (p : Option Phdr) (ptr : v[8].get 64 = tlsPtr p)
    (valid : ∀ q ∈ p, q.addr ≠ 0) :
    let b := if p.isSome then 14 else 29
    ∃ w, StepsN img 2 (atBlock 13 (b13 π) v m stack) (atBlock b (headerAt π b) w m stack) ∧
      RegistersPreserved [0,2,3,4,5,6,7,8,12,13,14,15,22,39,50,51,53] v w := by
  cases p with
  | none =>
    have yes : (testFlags (v[8].get 64)).ZF.getD false = true := beq_iff_eq.mpr ptr
    refine ⟨?_, jump hf 13 29 (b13 π) (b29 π) rfl v m stack ?move, ?_⟩
    case move => rw [b13_eval, BitVec.and_self, ite_eq_left yes]
    · program_keep <;> subst_vars <;> rfl
  | some p =>
    have no : (testFlags (v[8].get 64)).ZF.getD false ≠ true :=
      fun h => valid p rfl (ptr.symm.trans (beq_iff_eq.mp h))
    refine ⟨?_, jump hf 13 14 (b13 π) (b14 π) rfl v m stack ?move, ?_⟩
    case move => rw [b13_eval, BitVec.and_self, ite_eq_right no]
    · program_keep <;> subst_vars <;> rfl

include placed

private theorem absentModule (rd : Readable m (π.sym "main_tls") 48) :
    ∃ w, StepsN img 4 (atBlock 29 (b29 π) v m stack) (atBlock 15 (b15 π) w m stack) ∧
      w[0].get 64 = memLoad m (π.sym "main_tls" + 32) 64 ∧ w[2].get 64 = memLoad m (π.sym "main_tls" + 24) 64 ∧
      w[6].get 64 = memLoad m (π.sym "main_tls" + 8) 64 ∧ RegistersPreserved (3 :: setupSaved) v w := by
  have sizeAddr : π.pc code 108 + 7 + (π.rel32 code 21).signExtend 64 = π.sym "main_tls" + 24 :=
    placed.pcrel_eq_sym_add (r := 21) (rl := ⟨0x1d7, .pc32, "main_tls", 20⟩) rfl (.inl rfl) (by decide +kernel)
  have imageAddr : π.pc code 109 + 7 + (π.rel32 code 22).signExtend 64 = π.sym "main_tls" + 8 :=
    placed.pcrel_eq_sym_add (r := 22) (rl := ⟨0x1de, .pc32, "main_tls", 4⟩) rfl (.inl rfl) (by decide +kernel)
  have alignAddr : π.pc code 110 + 7 + (π.rel32 code 23).signExtend 64 = π.sym "main_tls" + 32 :=
    placed.pcrel_eq_sym_add (r := 23) (rl := ⟨0x1e5, .pc32, "main_tls", 28⟩) rfl (.inl rfl) (by decide +kernel)
  have rd24 : Readable m (π.sym "main_tls" + 24) 8 := word_read rd 24 (by decide)
  have rd8 : Readable m (π.sym "main_tls" + 8) 8 := word_read rd 8 (by decide)
  have rd32 : Readable m (π.sym "main_tls" + 32) 8 := word_read rd 32 (by decide)
  refine ⟨?_, jump hf 29 15 _ _ rfl v m stack ?move, ?_, ?_, ?_, ?_⟩
  case move =>
    rw [b29_eval, sizeAddr, imageAddr, alignAddr, ite_eq_left rd24, ite_eq_left rd8, ite_eq_left rd32]
  · rfl
  · rfl
  · rfl
  · change RegistersPreserved [3,4,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl

private def moduleWords (s : InitTlsSyms) (image len align : BitVec 64) : List (BitVec 64 × BitVec 64) :=
  [(s.mainTls + 8, image), (s.mainTls + 16, len), (s.libc + 40, 1), (s.mainTls + 32, align), (s.libc + 16, s.mainTls)]

set_option maxRecDepth 2500 in
private theorem presentModule (rd : Readable m (v[8].get 64) 56)
    (main : Writable img.code m (π.sym "main_tls") 48) (libc : Writable img.code m (π.sym "__libc" + 16) 32)
    (sep : Apart m (v[8].get 64) 56 (π.sym "main_tls") 48) :
    let p := v[8].get 64
    let image := v[6].get 64 + memLoad m (p+16) 64
    let align := memLoad m (p+48) 64
    let stores := moduleWords (InitTlsSyms.of π) image (memLoad m (p+32) 64) align
    ∃ w, StepsN img 10 (atBlock 14 (b14 π) v m stack) (atBlock 15 (b15 π) w (storeWords m stores) stack) ∧
      w[0].get 64 = align ∧ w[2].get 64 = memLoad m (p+40) 64 ∧ w[6].get 64 = image ∧
      w[3] = ⟨64,π.sym "main_tls"⟩ ∧ RegistersPreserved setupSaved v w := by
  have mainAddr : π.pc code 44 + 7 + (π.rel32 code 3).signExtend 64 = π.sym "main_tls" :=
    placed.pcrel_eq_sym (r := 3) (rl := ⟨0xa0, .pc32, "main_tls", -4⟩) rfl (.inl rfl) (by decide +kernel)
  have imageAddr : π.pc code 46 + 7 + (π.rel32 code 4).signExtend 64 = π.sym "main_tls" + 8 :=
    placed.pcrel_eq_sym_add (r := 4) (rl := ⟨0xab, .pc32, "main_tls", 4⟩) rfl (.inl rfl) (by decide +kernel)
  have lenAddr : π.pc code 47 + 7 + (π.rel32 code 5).signExtend 64 = π.sym "main_tls" + 16 :=
    placed.pcrel_eq_sym_add (r := 5) (rl := ⟨0xb2, .pc32, "main_tls", 12⟩) rfl (.inl rfl) (by decide +kernel)
  have countAddr : π.pc code 49 + 11 + (π.rel32 code 6).signExtend 64 = π.sym "__libc" + 40 :=
    placed.pcrel_eq_sym_add (r := 6) (rl := ⟨0xbd, .pc32, "__libc", 32⟩) rfl (.inl rfl) (by decide +kernel)
  have alignAddr : π.pc code 50 + 7 + (π.rel32 code 7).signExtend 64 = π.sym "main_tls" + 32 :=
    placed.pcrel_eq_sym_add (r := 7) (rl := ⟨0xc8, .pc32, "main_tls", 28⟩) rfl (.inl rfl) (by decide +kernel)
  have headAddr : π.pc code 51 + 7 + (π.rel32 code 8).signExtend 64 = π.sym "__libc" + 16 :=
    placed.pcrel_eq_sym_add (r := 8) (rl := ⟨0xcf, .pc32, "__libc", 12⟩) rfl (.inl rfl) (by decide +kernel)
  let h := v[8].get 64
  let base := π.sym "main_tls"
  let image := v[6].get 64 + memLoad m (h+16) 64
  let bytes := memLoad m (h+32) 64
  let m₁ := memStore m (base+8) image
  let m₂ := memStore m₁ (base+16) bytes
  have readAlign : memLoad m₂ (h+48) 64 = memLoad m (h+48) 64 := by
    have sep8 := word_apart sep rd.1 main.1 48 8 (by decide) (by decide)
    have sep16 := word_apart sep rd.1 main.1 48 16 (by decide) (by decide)
    have low := (word_read rd 48 (by decide)).1
    exact (memLoad_memStore_apart_kernel m₁ bytes low (sep16.memStore _ _)).trans
      (memLoad_memStore_apart_kernel m image low sep8)
  have w40 : Writable img.code m (π.sym "__libc" + 40) 8 := by
    have eq : π.sym "__libc" + 40 = (π.sym "__libc" + 16) + BitVec.ofNat 64 24 := by bv_omega
    exact eq ▸ word_write libc 24 (by decide)
  have w16 : Writable img.code m (π.sym "__libc" + 16) 8 := libc.sub (Nat.le_refl _) (by omega)
  have rd16 : Readable m (v[8].get 64 + 16) 8 := word_read rd 16 (by decide)
  have rd32 : Readable m (v[8].get 64 + 32) 8 := word_read rd 32 (by decide)
  have rd40 : Readable m (v[8].get 64 + 40) 8 := word_read rd 40 (by decide)
  have rd48 : Readable m (v[8].get 64 + 48) 8 := word_read rd 48 (by decide)
  have wr8 : Writable img.code m (π.sym "main_tls" + 8) 8 := word_write main 8 (by decide)
  have wr16 : Writable img.code m (π.sym "main_tls" + 16) 8 := word_write main 16 (by decide)
  have wr32 : Writable img.code m (π.sym "main_tls" + 32) 8 := word_write main 32 (by decide)
  suffices raw : ∃ w, StepsN img 10 (atBlock 14 (b14 π) v m stack)
      (atBlock 15 (b15 π) w (storeWords m (moduleWords (InitTlsSyms.of π) image bytes (memLoad m₂ (h+48) 64))) stack) ∧
      w[0].get 64 = memLoad m₂ (h+48) 64 ∧ w[2].get 64 = memLoad m (h+40) 64 ∧ w[6].get 64 = image ∧
      w[3] = ⟨64,base⟩ ∧ RegistersPreserved setupSaved v w by
    simpa only [readAlign] using raw
  refine ⟨?_, jump hf 14 15 _ _ rfl v m stack ?move, ?_, ?_, ?_, ?_, ?_⟩
  case move =>
    simp only [b14_eval, mainAddr, imageAddr, lenAddr, countAddr, alignAddr, headAddr]
    rw [ite_eq_left rd32, ite_eq_left rd16, ite_eq_left rd40, ite_eq_left wr8,
      ite_eq_left (wr16.memStore _ _), ite_eq_left ((rd48.memStore _ _).memStore _ _),
      ite_eq_left ((w40.memStore _ _).memStore _ _), ite_eq_left (((wr32.memStore _ _).memStore _ _).memStore _ _),
      ite_eq_left ((((w16.memStore _ _).memStore _ _).memStore _ _).memStore _ _)]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change RegistersPreserved [4,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl

private def roundedWords (s : InitTlsSyms) (rounded : BitVec 64) : List (BitVec 64 × BitVec 64) :=
  [(s.mainTls + 24, rounded), (s.mainTls + 40, rounded)]

set_option maxRecDepth 2500 in
private theorem roundModule (wr : Writable img.code m (π.sym "main_tls") 48) :
    let align := v[0].get 64
    let size := tlsRound (v[6].get 64) (v[2].get 64) align
    let b := if align < 8 then 16 else 17
    ∃ w, StepsN img 10 (atBlock 15 (b15 π) v m stack)
      (atBlock b (headerAt π b) w (storeWords m (roundedWords (InitTlsSyms.of π) size)) stack) ∧
      w[0].get 64 = align ∧ w[2].get 64 = align + 223 ∧ w[6].get 64 = size ∧ RegistersPreserved (3 :: setupSaved) v w := by
  have sizeAddr : π.pc code 58 + 7 + (π.rel32 code 9).signExtend 64 = π.sym "main_tls" + 24 :=
    placed.pcrel_eq_sym_add (r := 9) (rl := ⟨0xed, .pc32, "main_tls", 20⟩) rfl (.inl rfl) (by decide +kernel)
  have offsetAddr : π.pc code 59 + 7 + (π.rel32 code 10).signExtend 64 = π.sym "main_tls" + 40 :=
    placed.pcrel_eq_sym_add (r := 10) (rl := ⟨0xf4, .pc32, "main_tls", 36⟩) rfl (.inl rfl) (by decide +kernel)
  have wr24 : Writable img.code m (π.sym "main_tls" + 24) 8 := word_write wr 24 (by decide)
  have wr40 : Writable img.code m (π.sym "main_tls" + 40) 8 := word_write wr 40 (by decide)
  have flag : (!((cmpSpec (v[0].get 64) 7).CF || (cmpSpec (v[0].get 64) 7).ZF)) = true ↔ ¬ v[0].get 64 < 8 := by
    change (!((decide ((v[0].get 64).toNat < 7)) || _)) = true ↔ _
    rw [cmpSpec_ZF]
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    bv_omega
  have roundEq : (-(v[6].get 64 + v[2].get 64) &&& (v[0].get 64 - 1)) + v[2].get 64 =
      tlsRound (v[6].get 64) (v[2].get 64) (v[0].get 64) := by
    unfold tlsRound
    rw [show -(v[6].get 64 + v[2].get 64) = -v[2].get 64 - v[6].get 64 by bv_omega, BitVec.add_comm]
    congr 3 <;> decide
  dsimp only
  rw [← roundEq]
  by_cases small : v[0].get 64 < 8
  · rw [ite_eq_left small]
    refine ⟨?_, jump hf 15 16 _ _ rfl v m stack ?move, ?_, ?_, ?_, ?_⟩
    case move =>
      simp only [b15_eval, sizeAddr, offsetAddr, ite_eq_left wr24, ite_eq_left (wr40.memStore _ _), flag, small,
        not_true_eq_false, ite_false]
      rfl
    · rfl
    · rfl
    · rfl
    · change RegistersPreserved [3,4,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  · rw [ite_eq_right small]
    refine ⟨?_, jump hf 15 17 _ _ rfl v m stack ?move, ?_, ?_, ?_, ?_⟩
    case move =>
      simp only [b15_eval, sizeAddr, offsetAddr, ite_eq_left wr24, ite_eq_left (wr40.memStore _ _), flag, small,
        not_false_eq_true, ite_true]
      rfl
    · rfl
    · rfl
    · rfl
    · change RegistersPreserved [3,4,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl

private theorem minimumAlignment (wr : Writable img.code m (π.sym "main_tls") 48) :
    ∃ w, StepsN img 3 (atBlock 16 (b16 π) v m stack)
      (atBlock 17 (b17 π) w (memStore m (π.sym "main_tls" + 32) (8 : BitVec 64)) stack) ∧
      w[0].get 64 = 8 ∧ w[2].get 64 = 231 ∧ w[6].get 64 = v[6].get 64 ∧ RegistersPreserved (3 :: setupSaved) v w := by
  have alignAddr : π.pc code 62 + 11 + (π.rel32 code 11).signExtend 64 = π.sym "main_tls" + 32 :=
    placed.pcrel_eq_sym_add (r := 11) (rl := ⟨0x101, .pc32, "main_tls", 24⟩) rfl (.inl rfl) (by decide +kernel)
  have wr32 : Writable img.code m (π.sym "main_tls" + 32) 8 := word_write wr 32 (by decide)
  refine ⟨?_, jump hf 16 17 _ _ rfl v m stack ?move, ?_, ?_, ?_, ?_⟩
  case move => rw [b16_eval, alignAddr, ite_eq_left wr32]
  · rfl
  · rfl
  · rfl
  · change RegistersPreserved [3,4,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl

omit hf placed in
private theorem allocationSize (x y z : BitVec 64) (h : z = y + 223) :
    x + z &&& (18446744073709551608 : BitVec 64) = tlsSizeOf x y := by
  rw [h]; unfold tlsSizeOf
  rw [show x + (y+223) = 216 + x + y + 7 by bv_omega]
  exact congrArg (fun mask : BitVec 64 => (216 + x + y + 7) &&& mask)
      (by decide +kernel : (18446744073709551608 : BitVec 64) = -8)

omit hf placed in
private theorem unsignedLeFlag (x y : BitVec 64) :
    ((cmpSpec x y).CF || (cmpSpec x y).ZF) = true ↔ x.toNat ≤ y.toNat := by
  change ((decide (x.toNat < y.toNat)) || _) = true ↔ _
  rw [cmpSpec_ZF]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  bv_omega

private theorem allocationBranch (wr : Writable img.code m (π.sym "__libc" + 16) 32)
    (pad : v[2].get 64 = v[0].get 64 + 223) :
    let s := InitTlsSyms.of π
    let align := v[0].get 64
    let bytes := tlsSizeOf (v[6].get 64) align
    let b := if bytes.toNat ≤ builtinTlsSize then 21 else 18
    ∃ w, StepsN img 7 (atBlock 17 (b17 π) v m stack)
      (atBlock b (headerAt π b) w (storeWords m [(s.libc + 32, align), (s.libc + 24, bytes)]) stack) ∧
      w[6].get 64 = bytes ∧ w[7].get 64 = s.builtinTls ∧ RegistersPreserved (3 :: setupSaved) v w := by
  have alignAddr : π.pc code 66 + 7 + (π.rel32 code 12).signExtend 64 = π.sym "__libc" + 32 :=
    placed.pcrel_eq_sym_add (r := 12) (rl := ⟨0x119, .pc32, "__libc", 28⟩) rfl (.inl rfl) (by decide +kernel)
  have builtinAddr : π.pc code 67 + 7 + (π.rel32 code 13).signExtend 64 = π.sym "builtin_tls" :=
    placed.pcrel_eq_sym (r := 13) (rl := ⟨0x120, .pc32, "builtin_tls", -4⟩) rfl (.inl rfl) (by decide +kernel)
  have sizeAddr : π.pc code 69 + 7 + (π.rel32 code 14).signExtend 64 = π.sym "__libc" + 24 :=
    placed.pcrel_eq_sym_add (r := 14) (rl := ⟨0x12b, .pc32, "__libc", 20⟩) rfl (.inl rfl) (by decide +kernel)
  have wrAt (i : Nat) (hi : 16 ≤ i) (bound : i + 8 ≤ 48) : Writable img.code m (π.sym "__libc" + BitVec.ofNat 64 i) 8 := by
    have eq : π.sym "__libc" + BitVec.ofNat 64 i = (π.sym "__libc" + 16) + BitVec.ofNat 64 (i-16) := by
      rw [BitVec.add_assoc, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 2; omega
    exact eq ▸ word_write wr (i-16) (by omega)
  have wr32 : Writable img.code m (π.sym "__libc" + 32) 8 := wrAt 32 (by decide) (by decide)
  have wr24 : Writable img.code m (π.sym "__libc" + 24) 8 := wrAt 24 (by decide) (by decide)
  let bytes := tlsSizeOf (v[6].get 64) (v[0].get 64)
  have bytesEq := allocationSize (v[6].get 64) (v[0].get 64) (v[2].get 64) pad
  let raw := (v[6].get 64 + v[2].get 64) &&& (18446744073709551608 : BitVec 64)
  have flag : ((cmpSpec raw 336).CF || (cmpSpec raw 336).ZF) = true ↔ raw.toNat ≤ builtinTlsSize :=
    unsignedLeFlag raw 336
  dsimp only
  change raw = _ at bytesEq
  have e : raw = tlsSizeOf (v[6].get 64) (v[0].get 64) := bytesEq
  rw [← e]
  by_cases fits : raw.toNat ≤ builtinTlsSize
  · rw [ite_eq_left fits]
    refine ⟨?_, jump hf 17 21 _ _ rfl v m stack ?move, ?_, ?_, ?_⟩
    case move =>
      simp only [b17_eval, alignAddr, sizeAddr, builtinAddr, ite_eq_left wr32, ite_eq_left (wr24.memStore _ _)]
      rw [ite_eq_left (flag.mpr fits)]
      rfl
    · rfl
    · rfl
    · change RegistersPreserved [3,4,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  · rw [ite_eq_right fits]
    refine ⟨?_, jump hf 17 18 _ _ rfl v m stack ?move, ?_, ?_, ?_⟩
    case move =>
      simp only [b17_eval, alignAddr, sizeAddr, builtinAddr, ite_eq_left wr32, ite_eq_left (wr24.memStore _ _)]
      rw [ite_eq_right (fun h => fits (flag.mp h))]
      rfl
    · rfl
    · rfl
    · change RegistersPreserved [3,4,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl

private noncomputable def selectedWords (c : InitTlsCall) (s : InitTlsSyms) : List (BitVec 64 × BitVec 64) :=
  if (c.tls s).isSome then moduleWords s (c.image s) (c.len s) (c.alignIn s) else []

noncomputable def preparationWords (c : InitTlsCall) (s : InitTlsSyms) : List (BitVec 64 × BitVec 64) :=
  selectedWords c s ++ roundedWords s (c.size s) ++
    (if c.alignIn s < 8 then [(s.mainTls + 32, 8)] else []) ++ [(s.libc+32, c.align s), (s.libc+24, c.tlsSize s)]

omit hf placed

private theorem storeWords_append (m : KernelData) (xs ys : List (BitVec 64 × BitVec 64)) :
    storeWords m (xs ++ ys) = storeWords (storeWords m xs) ys :=
  List.foldl_append ..

private theorem storeWords_frame (m : KernelData) (xs : List (BitVec 64 × BitVec 64)) :
    KeptApart m (storeWords m xs) (xs.map (fun av => (av.1,8))) := by
  obtain ⟨backing, kept⟩ := storeWords_kept m xs
  exact ⟨backing, fun x => kept x 64⟩

private theorem tableEntry {m : KernelData} {base stride : BitVec 64} {ps : List Phdr} {p : Phdr}
    (h : PhdrsAt m base stride ps) (mem : p ∈ ps) :
    Readable m p.addr 56 ∧ memLoad m (p.addr+16) 64 = p.vaddr ∧ memLoad m (p.addr+32) 64 = p.filesz ∧
    memLoad m (p.addr+40) 64 = p.memsz ∧ memLoad m (p.addr+48) 64 = p.align := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_, rd, _, vals⟩ := h i hi
  exact ⟨rd, vals⟩

include hf placed

private theorem setupModule (c : InitTlsCall)
    (table : PhdrsAt m c.auxPhdr c.auxPhent c.phdrs)
    (base : v[6].get 64 = (c.scan (InitTlsSyms.of π)).1) (ptr : v[8].get 64 = tlsPtr (c.tls (InitTlsSyms.of π)))
    (wide : v[3] = ⟨64,v[3].get 64⟩)
    (rd : Readable m (π.sym "main_tls") 48) (wr : Writable img.code m (π.sym "main_tls") 48)
    (libc : Writable img.code m (π.sym "__libc" + 16) 32) (sep : ∀ p ∈ c.phdrs, Apart m p.addr 56 (π.sym "main_tls") 48)
    (old : ∀ i ∈ ([8,24,32] : List (BitVec 64)),
      memLoad m (π.sym "main_tls" + i) 64 = memLoad c.mem (π.sym "main_tls" + i) 64) :
    let s := InitTlsSyms.of π
    ∃ n w, n ≤ 12 ∧ StepsN img n (atBlock 13 (b13 π) v m stack)
      (atBlock 15 (b15 π) w (storeWords m (selectedWords c s)) stack) ∧
      w[0].get 64 = c.alignIn s ∧ w[2].get 64 = c.memsz s ∧ w[6].get 64 = c.image s ∧
      w[3] = ⟨64,w[3].get 64⟩ ∧ RegistersPreserved setupSaved v w := by
  let s := InitTlsSyms.of π
  have valid : ∀ p ∈ c.tls s, p.addr ≠ 0 := fun p hp => (chosenHeader c s hp).2
  obtain ⟨u, test, keeps⟩ := selectModule hf v m stack (c.tls s) ptr valid
  have same := keeps.mono (smaller := setupSaved) (by decide)
  dsimp only
  cases eq : c.tls s with
  | none =>
    obtain ⟨w, path, align, size, image, keep⟩ := absentModule hf placed u m stack rd
    rw [eq] at test
    have rb := (keep.get 3 (by decide) (by decide)).trans (keeps.get 3 (by decide) (by decide))
    refine ⟨6,w, by decide, ?_, ?_, ?_, ?_, rb ▸ wide, same.trans (keep.mono (by decide))⟩
    · change StepsN img _ _ (atBlock 15 _ w (storeWords m (selectedWords c s)) stack)
      simpa only [selectedWords, eq, Option.isSome_none, Bool.false_eq_true, ite_false, storeWords, List.foldl_nil] using test.trans path
    · exact (align.trans (old 32 (by decide))).trans (by change _ = c.alignIn s; rw [InitTlsCall.alignIn, eq]; rfl)
    · exact (size.trans (old 24 (by decide))).trans (by change _ = c.memsz s; rw [InitTlsCall.memsz, eq]; rfl)
    · exact (image.trans (old 8 (by decide))).trans (by change _ = c.image s; rw [InitTlsCall.image, eq]; rfl)
  | some p =>
    have mem := (chosenHeader c s eq).1
    obtain ⟨phRead, h16, h32, h40, h48⟩ := tableEntry table mem
    have atP : u[8].get 64 = p.addr := ((congrArg (Value.get 64) (keeps.get 8 (by decide) (by decide))).trans ptr).trans
      (congrArg tlsPtr eq)
    have atBase := (congrArg (Value.get 64) (keeps.get 6 (by decide) (by decide))).trans base
    obtain ⟨w, path, align, size, image, rbx, keep⟩ := presentModule hf placed u m stack
      (atP ▸ phRead) wr libc (atP ▸ sep p mem)
    rw [eq] at test
    have eImage : c.image s = (c.scan s).1+p.vaddr := by simp only [InitTlsCall.image, eq]
    have eLen : c.len s = p.filesz := by simp only [InitTlsCall.len, eq]
    have eMem : c.memsz s = p.memsz := by simp only [InitTlsCall.memsz, eq]
    have eAlign : c.alignIn s = p.align := by simp only [InitTlsCall.alignIn, eq]
    change _ = (c.scan s).1 at atBase
    simp only [atP, atBase, h16, h32, h40, h48] at path align size image
    refine ⟨12,w, by decide, ?_, align.trans eAlign.symm, size.trans eMem.symm, image.trans eImage.symm, ?_, same.trans keep⟩
    · change StepsN img _ _ (atBlock 15 _ w (storeWords m (selectedWords c s)) stack)
      simpa only [selectedWords, eq, Option.isSome_some, ite_true, eImage, eLen, eAlign] using test.trans path
    · rw [rbx]; rfl

private def alignedWords (s : InitTlsSyms) (align : BitVec 64) : List (BitVec 64 × BitVec 64) :=
  if align < 8 then [(s.mainTls + 32, 8)] else []

private theorem alignModule (wr : Writable img.code m (π.sym "main_tls") 48) :
    let s := InitTlsSyms.of π
    let align := v[0].get 64
    let size := tlsRound (v[6].get 64) (v[2].get 64) align
    let m₁ := storeWords m (roundedWords s size)
    ∃ n w, n ≤ 13 ∧ StepsN img n (atBlock 15 (b15 π) v m stack)
      (atBlock 17 (b17 π) w (storeWords m₁ (alignedWords s align)) stack) ∧
      w[0].get 64 = tlsAlign align ∧ w[2].get 64 = tlsAlign align + 223 ∧
      w[6].get 64 = size ∧ RegistersPreserved (3 :: setupSaved) v w := by
  let s := InitTlsSyms.of π
  let a := v[0].get 64
  let size := tlsRound (v[6].get 64) (v[2].get 64) a
  let m₁ := storeWords m (roundedWords s size)
  obtain ⟨u, path, u0, u2, u6, keep⟩ := roundModule hf placed v m stack wr
  dsimp only
  by_cases h : a < 8
  · rw [ite_eq_left (show v[0].get 64 < 8 from h)] at path
    obtain ⟨w, tail, w0, w2, w6, wk⟩ := minimumAlignment hf placed u m₁ stack ((storeWords_frame m _).writable wr)
    have aEq : tlsAlign (v[0].get 64) = 8 := ite_eq_left h
    exact ⟨13,w,by decide, (show storeWords m₁ (alignedWords s a) = memStore m₁ (s.mainTls+32) (8 : BitVec 64)
      by simp only [alignedWords, ite_eq_left h]; rfl) ▸ path.trans tail, w0.trans aEq.symm,
      w2.trans (by rw [aEq]; decide), w6.trans u6, keep.trans wk⟩
  · rw [ite_eq_right (show ¬ v[0].get 64 < 8 from h)] at path
    have aEq : tlsAlign (v[0].get 64) = a := ite_eq_right h
    exact ⟨10, u, by decide, (show storeWords m₁ (alignedWords s a) = m₁ by simp only [alignedWords, ite_eq_right h]; rfl) ▸ path,
      u0.trans aEq.symm, u2.trans (congrArg (· + 223) aEq.symm), u6, keep⟩

private theorem allocationSetup (c : InitTlsCall)
    (a0 : v[0].get 64 = c.alignIn (InitTlsSyms.of π)) (a2 : v[2].get 64 = c.memsz (InitTlsSyms.of π))
    (a6 : v[6].get 64 = c.image (InitTlsSyms.of π)) (wr : Writable img.code m (π.sym "main_tls") 48)
    (lw : Writable img.code m (π.sym "__libc" + 16) 32) :
    let s := InitTlsSyms.of π
    let b := if (c.tlsSize s).toNat ≤ builtinTlsSize then 21 else 18
    let m₁ := storeWords m (roundedWords s (c.size s) ++ alignedWords s (c.alignIn s) ++ [(s.libc+32, c.align s), (s.libc+24, c.tlsSize s)])
    ∃ n w, n ≤ 20 ∧ StepsN img n (atBlock 15 (b15 π) v m stack) (atBlock b (headerAt π b) w m₁ stack) ∧
      w[6].get 64 = c.tlsSize s ∧ w[7].get 64 = s.builtinTls ∧ RegistersPreserved (3 :: setupSaved) v w := by
  let s := InitTlsSyms.of π
  obtain ⟨n,u,hn,path,al,pad,sz,keep⟩ := alignModule hf placed v m stack wr
  simp only [a0, a2, a6] at path al pad sz
  let m₁ := storeWords (storeWords m (roundedWords s (c.size s))) (alignedWords s (c.alignIn s))
  have afterWr : Writable img.code m₁ (π.sym "__libc" + 16) 32 :=
    (storeWords_frame _ _).writable ((storeWords_frame _ _).writable lw)
  change u[0].get 64 = c.align s at al
  change u[2].get 64 = c.align s + 223 at pad
  change u[6].get 64 = c.size s at sz
  obtain ⟨w, endPath, bytes, builtin, endSaved⟩ := allocationBranch hf placed u m₁ stack afterWr (al ▸ pad)
  simp only [al, sz] at endPath bytes
  refine ⟨n+7, w, by omega, ?_, bytes, builtin, keep.trans endSaved⟩
  simp only [storeWords_append]
  exact path.trans endPath

omit hf placed in
private theorem loadSlice {before after : KernelData} {ws : List Range} {a : BitVec 64} {n : Nat}
    (loads : LoadsKept before before after ws) (rd : Readable before a n)
    (away : ∀ w ∈ ws, Apart before a n w.1 w.2) (i bits : Nat) (hi : i < n) (fit : i + bits/8 ≤ n) :
    memLoad after (a + BitVec.ofNat 64 i) bits = memLoad before (a + BitVec.ofNat 64 i) bits := by
  have addr := toNat_add_ofNat rd.1 hi
  exact loads _ bits (by have := rd.1; omega) (fun w hw =>
    ((away w hw).symm.sub rd.1 (by omega) (by omega)).symm)

omit hf placed in
private theorem tablePreserved {m m' : KernelData} {a stride : BitVec 64} {ps : List Phdr} {ws : List Range}
    (kept : KeptApart m m' ws) (loads : LoadsKept m m m' ws) (table : PhdrsAt m a stride ps)
    (sep : ∀ p ∈ ps, ∀ w ∈ ws, Apart m p.addr 56 w.1 w.2) : PhdrsAt m' a stride ps := by
  intro i hi
  obtain ⟨ad,rd,ty,va,fs,ms,al⟩ := table i hi
  have load := loadSlice loads rd (sep _ (List.getElem_mem hi))
  refine ⟨ad, kept.readable rd, ?_, (load 16 64 (by decide) (by decide)).trans va,
    (load 32 64 (by decide) (by decide)).trans fs, (load 40 64 (by decide) (by decide)).trans ms,
    (load 48 64 (by decide) (by decide)).trans al⟩
  exact (by simpa using load 0 32 (by decide) (by decide) : memLoad m' ps[i].addr 32 = _).trans ty

omit hf in
theorem prepareStorageNextPage (entry : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩) (c : InitTlsCall)
    {layout : Prop} {writes : List Range} (ok : InitTlsOk (InitTlsSyms.of π) img.code c layout writes)
    (stk : (c.rsp - 80, 80) ∈ writes) (global : (π.sym "__default_stacksize", 4) ∈ writes)
    (libc : (π.sym "__libc" + 16, 32) ∈ writes) (main : (π.sym "main_tls", 48) ∈ writes) :
    let s := InitTlsSyms.of π
    let b := if (c.tlsSize s).toNat ≤ builtinTlsSize then 21 else 18
    ∃ n w m₀, n ≤ 42 + 24 * c.phdrs.length ∧ StepsN img n (atBlock 0 (b0 π) c.args c.mem stack)
      (atBlock b (headerAt π b) w (storeWords m₀ (preparationWords c s)) stack) ∧
      w[6].get 64 = c.tlsSize s ∧ w[7].get 64 = s.builtinTls ∧ w[4].get 64 = c.rsp - 24 ∧
      w[3] = ⟨64,w[3].get 64⟩ ∧ RegistersPreserved [5,12,13,14,15,22,39,50,51,53] c.args w ∧
      memLoad m₀ (c.rsp - 8) 64 = c.args[3].get 64 ∧ memLoad m₀ s.defaultStacksize 32 = c.stackSize s ∧
      (∃ backing, m₀ = {c.mem with backing}) ∧ m₀.backing.nextPage = c.mem.backing.nextPage ∧ LoadsKept c.mem c.mem m₀ [(c.rsp - 8,8), (s.defaultStacksize,4)] := by
  let s := InitTlsSyms.of π
  have hf : img.func "__init_tls" = some (ir π) := Image.func_of_entry entry
  obtain ⟨n,v,m₀,hn,scan,base,ptr,rsp,keep,rbx,ss,back,nextPage,loads⟩ := headerScanNextPage entry placed c ok stk global stack
  let ws : List Range := [(c.rsp-8,8), (s.defaultStacksize,4)]
  have frame : KeptApart c.mem m₀ ws := ⟨back, fun x => loads x 64⟩
  have slotBound := (ok.written _ stk).1.1
  change (c.rsp-80).toNat + 80 ≤ Memory.userLimit at slotBound
  have subSlot {b k} (a : Apart c.mem b k (c.rsp - 80) 80) : Apart c.mem b k (c.rsp - 8) 8 := by
    apply a.sub slotBound <;> unfold Memory.userLimit at slotBound <;> bv_omega
  have avoid {b k} (pad : Apart c.mem b k (c.rsp - 80) 80) (size : Apart c.mem b k s.defaultStacksize 4) :
      ∀ w ∈ ws, Apart c.mem b k w.1 w.2 := by
    intro w hw
    obtain rfl | h := List.mem_cons.mp hw
    · exact subSlot pad
    · obtain rfl := List.mem_singleton.mp h; exact size
  have sep (p) (hp : p ∈ c.phdrs) (w) (hw : w ∈ writes) : Apart c.mem p.addr 56 w.1 w.2 :=
    ok.readsApart (p.addr,56) (by simp only [InitTlsCall.reads, List.mem_append, List.mem_map]; exact Or.inl (.inr ⟨p,hp,rfl⟩)) w hw
  have table := tablePreserved frame loads ok.phdrs (fun p hp => avoid (sep p hp _ stk) (sep p hp _ global))
  have mainAway := avoid (b := π.sym "main_tls") (k := 48)
    (writtenApart ok.writesApart main stk (fun h => (by decide : (48:Nat) ≠ 80) (congrArg Prod.snd h)))
    (writtenApart ok.writesApart main global (fun h => (by decide : (48:Nat) ≠ 4) (congrArg Prod.snd h)))
  have old (i : BitVec 64) (hi : i ∈ [8,24,32]) : memLoad m₀ (π.sym "main_tls"+i) 64 = memLoad c.mem (π.sym "main_tls"+i) 64 := by
    have load := loadSlice (a := π.sym "main_tls") (n := 48) loads (ok.written _ main).1 mainAway
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact load 8 64 (by decide) (by decide)
    · exact load 24 64 (by decide) (by decide)
    · exact load 32 64 (by decide) (by decide)
  have w3 : v[3] = ⟨64,v[3].get 64⟩ := by rw [keep.get 3 (by decide) (by decide)]; exact ok.wide 3 (by decide)
  have mainWrite := frame.writable (ok.written _ main).2.1
  have libcWrite := frame.writable (ok.written _ libc).2.1
  obtain ⟨k,u,hk,modu,u0,u2,u6,wide,keepU⟩ := setupModule hf placed v m₀ stack c table base ptr w3 (frame.readable (ok.written _ main).1)
    mainWrite libcWrite (fun p hp => frame.apart (sep p hp _ main)) old
  have wrote := storeWords_frame m₀ (selectedWords c s)
  obtain ⟨l,w,hl,rest,bytes,block,keepW⟩ := allocationSetup hf placed u _ stack c u0 u2 u6 (wrote.writable mainWrite) (wrote.writable libcWrite)
  have restKeep := keepU.trans (keepW.mono (by decide))
  have savedRegs : RegistersPreserved [5,12,13,14,15,22,39,50,51,53] c.args w := (keep.mono (by decide)).trans (restKeep.mono (by decide))
  refine ⟨n+k+l,w,m₀,by omega,?_,bytes,block,(congrArg (Value.get 64) (restKeep.get 4 (by decide) (by decide))).trans rsp,
    ?_,savedRegs,rbx,ss,back,nextPage,loads⟩
  · simpa only [preparationWords, storeWords_append, alignedWords] using (scan.trans modu).trans rest
  · rw [keepW.get 3 (by decide) (by decide)]; exact wide


omit hf in
theorem prepareStorage (entry : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩) (c : InitTlsCall)
    {layout : Prop} {writes : List Range} (ok : InitTlsOk (InitTlsSyms.of π) img.code c layout writes)
    (stk : (c.rsp - 80, 80) ∈ writes) (global : (π.sym "__default_stacksize", 4) ∈ writes)
    (libc : (π.sym "__libc" + 16, 32) ∈ writes) (main : (π.sym "main_tls", 48) ∈ writes) :
    let s := InitTlsSyms.of π
    let b := if (c.tlsSize s).toNat ≤ builtinTlsSize then 21 else 18
    ∃ n w m₀, n ≤ 42 + 24 * c.phdrs.length ∧ StepsN img n (atBlock 0 (b0 π) c.args c.mem stack)
      (atBlock b (headerAt π b) w (storeWords m₀ (preparationWords c s)) stack) ∧
      w[6].get 64 = c.tlsSize s ∧ w[7].get 64 = s.builtinTls ∧ w[4].get 64 = c.rsp - 24 ∧
      w[3] = ⟨64,w[3].get 64⟩ ∧ RegistersPreserved [5,12,13,14,15,22,39,50,51,53] c.args w ∧
      memLoad m₀ (c.rsp - 8) 64 = c.args[3].get 64 ∧ memLoad m₀ s.defaultStacksize 32 = c.stackSize s ∧
      (∃ backing, m₀ = {c.mem with backing}) ∧ LoadsKept c.mem c.mem m₀ [(c.rsp - 8,8), (s.defaultStacksize,4)] := by
  obtain ⟨n,v,m,b,p,a,t,sp,wide,save,rbx,ss,back,_,loads⟩ := prepareStorageNextPage placed stack entry c ok stk global libc main
  exact ⟨n,v,m,b,p,a,t,sp,wide,save,rbx,ss,back,loads⟩

end Setup

private abbrev Field := Sum (Fin 6) (Fin 4)

private def Field.isModule : Field → Bool
  | .inl _ => true
  | .inr _ => false

private def Field.index : Field → Nat
  | .inl i => i.val
  | .inr i => i.val

private def fieldRegion (s : InitTlsSyms) (isModule : Bool) : Range :=
  if isModule then (s.mainTls, 48) else (s.libc+16, 32)

private def Field.addr (s : InitTlsSyms) (f : Field) : BitVec 64 :=
  (fieldRegion s f.isModule).1 + BitVec.ofNat 64 (8*f.index)

private noncomputable def fieldWrites (c : InitTlsCall) (s : InitTlsSyms) : List (Field × BitVec 64) :=
  (if (c.tls s).isSome then
    [(.inl 1, c.image s), (.inl 2, c.len s), (.inr 3, 1), (.inl 4, c.alignIn s), (.inr 0, s.mainTls)]
   else []) ++ [(.inl 3, c.size s), (.inl 5, c.size s)] ++
    (if c.alignIn s < 8 then [(.inl 4, 8)] else []) ++ [(.inr 2, c.align s), (.inr 1, c.tlsSize s)]

private theorem preparationWords_fields (c : InitTlsCall) (s : InitTlsSyms) :
    preparationWords c s = (fieldWrites c s).map (fun av => (Field.addr s av.1, av.2)) := by
  cases h : (c.tls s).isSome <;> by_cases k : c.alignIn s < 8 <;>
    simp only [preparationWords, selectedWords, moduleWords, roundedWords, fieldWrites, h, k, Bool.false_eq_true,
      ite_false, ite_true, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Field.addr, Field.isModule,
      Field.index, fieldRegion, BitVec.add_assoc] <;> rfl

private theorem field_inside (s : InitTlsSyms) (f : Field) : 8*f.index+8 ≤ (fieldRegion s f.isModule).2 := by
  cases f with
  | inl i => change 8*i.val+8 ≤ 48; omega
  | inr i => change 8*i.val+8 ≤ 32; omega

private theorem disjointOffsets (f g : Field) (regions : f.isModule = g.isModule) (hne : f ≠ g) :
    8*f.index + 8 ≤ 8*g.index ∨ 8*g.index + 8 ≤ 8*f.index := by
  cases f with
  | inl i =>
    cases g with
    | inl j =>
      have ne : i.val ≠ j.val := fun h => hne (congrArg Sum.inl (Fin.ext h))
      change 8*i.val+8 ≤ 8*j.val ∨ 8*j.val+8 ≤ 8*i.val; omega
    | inr _ => contradiction
  | inr i =>
    cases g with
    | inr j =>
      have ne : i.val ≠ j.val := fun h => hne (congrArg Sum.inr (Fin.ext h))
      change 8*i.val+8 ≤ 8*j.val ∨ 8*j.val+8 ≤ 8*i.val; omega
    | inl _ => contradiction

private theorem field_access {code : CodeMap} {m : KernelData} {s : InitTlsSyms}
    (ready : ∀ b, let r := fieldRegion s b
        Readable m r.1 r.2 ∧ Writable code m r.1 r.2 ∧ DestinationInjective m r.1 r.2)
    (sep : Apart m s.mainTls 48 (s.libc+16) 32) :
    (∀ f, Readable m (Field.addr s f) 8 ∧ Writable code m (Field.addr s f) 8) ∧
    ∀ f g, f ≠ g → Apart m (Field.addr s f) 8 (Field.addr s g) 8 := by
  have access (f : Field) := ready f.isModule
  have rd (f : Field) : Readable m (Field.addr s f) 8 := word_read (access f).1 _ (field_inside s f)
  refine ⟨fun f => ⟨rd f, word_write (access f).2.1 _ (field_inside s f)⟩, ?_⟩
  intro f g ne
  have inside (x : Field) := field_inside s x
  have loc (x : Field) : (Field.addr s x).toNat = (fieldRegion s x.isModule).1.toNat + 8*x.index :=
    toNat_add_ofNat (access x).1.1 (by have := inside x; omega)
  by_cases same : f.isModule = g.isModule
  · have dis := disjointOffsets f g same ne
    have gIn := inside g
    rw [← same] at gIn
    have gLoc := loc g
    rw [← same] at gLoc
    apply (access f).2.2.apart (rd f).1 (rd g).1
    · intro i hi; rw [loc]; have := inside f; constructor <;> omega
    · intro i hi; rw [gLoc]; constructor <;> omega
    · rw [loc, gLoc]; omega
  · have apart : Apart m (fieldRegion s f.isModule).1 (fieldRegion s f.isModule).2
          (fieldRegion s g.isModule).1 (fieldRegion s g.isModule).2 := by
      cases h : f.isModule <;> cases k : g.isModule <;>
        first | exact sep | exact sep.symm | exact (same (h.trans k.symm)).elim
    exact word_apart apart (access f).1.1 (access g).1.1 _ _ (inside f) (inside g)

private def lastValue (f : Field) (initial : BitVec 64) (writes : List (Field × BitVec 64)) : BitVec 64 :=
  writes.foldl (fun old av => if f = av.1 then av.2 else old) initial

private theorem field_load {code : CodeMap} {m : KernelData} {s : InitTlsSyms} (f : Field)
    (access : ∀ g, Readable m (Field.addr s g) 8 ∧ Writable code m (Field.addr s g) 8)
    (sep : ∀ g h, g ≠ h → Apart m (Field.addr s g) 8 (Field.addr s h) 8)
    (writes : List (Field × BitVec 64)) :
    memLoad (storeWords m (writes.map fun av => (Field.addr s av.1,av.2))) (Field.addr s f) 64 =
      lastValue f (memLoad m (Field.addr s f) 64) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons av tail ih =>
    let m' := memStore m (Field.addr s av.1) av.2
    have tailRun := ih (m := m') (fun g => ⟨(access g).1.memStore _ _, (access g).2.memStore _ _⟩)
      (fun g h ne => (sep g h ne).memStore _ _)
    have head : memLoad m' (Field.addr s f) 64 = if f = av.1 then av.2 else memLoad m (Field.addr s f) 64 := by
      by_cases eq : f = av.1
      · rw [ite_eq_left eq, eq]; exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ (access _).2
      · rw [ite_eq_right eq]; exact memLoad_memStore_apart_kernel m av.2 (access f).1.1 (sep f av.1 eq)
    exact tailRun.trans (congrArg (fun old => lastValue f old tail) head)


private def Field.address (s : InitTlsSyms) : Field → BitVec 64
  | .inl i => (#v[s.mainTls,s.mainTls+8,s.mainTls+16,s.mainTls+24,s.mainTls+32,s.mainTls+40])[i]
  | .inr i => (#v[s.libc+16,s.libc+24,s.libc+32,s.libc+40])[i]

private noncomputable def Field.value (c : InitTlsCall) (s : InitTlsSyms) : Field → BitVec 64
  | .inl i => (#v[memLoad c.mem s.mainTls 64,c.image s,c.len s,c.size s,c.align s,c.size s])[i]
  | .inr i => (#v[c.tlsHead s,c.tlsSize s,c.align s,c.tlsCnt s])[i]

private theorem fieldAddress (s : InitTlsSyms) (f : Field) : Field.addr s f = Field.address s f := by
  cases f with
  | inl i =>
    obtain ⟨i, hi⟩ := i
    have opts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases opts with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact BitVec.add_zero _
  | inr i =>
    obtain ⟨i, hi⟩ := i
    have opts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases opts with rfl | rfl | rfl | rfl <;> change s.libc + 16 + _ = s.libc + _ <;> rw [BitVec.add_assoc] <;> rfl

private def PreparedFields (c : InitTlsCall) (s : InitTlsSyms) (m : KernelData) : Prop :=
  ∀ f, memLoad m (Field.address s f) 64 = Field.value c s f

private theorem field_result (c : InitTlsCall) (s : InitTlsSyms) (f : Field) :
    lastValue f (memLoad c.mem (Field.address s f) 64) (fieldWrites c s) = Field.value c s f := by
  have opts : f = .inl 0 ∨ f = .inl 1 ∨ f = .inl 2 ∨ f = .inl 3 ∨ f = .inl 4 ∨ f = .inl 5 ∨ f = .inr 0 ∨ f = .inr 1 ∨ f = .inr 2 ∨ f = .inr 3 := by
    cases f <;> rename_i i <;> revert i <;> decide
  have align : c.align s = if c.alignIn s < 8 then 8 else c.alignIn s := rfl
  cases tls : c.tls s <;> by_cases small : c.alignIn s < 8 <;>
    rcases opts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Field.value, Field.address, lastValue, fieldWrites, tls, Option.isSome_some, Option.isSome_none,
      Bool.false_eq_true, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, align,
      small]
    first | rfl | skip
  all_goals
    simp only [InitTlsCall.image, InitTlsCall.len, InitTlsCall.tlsHead, InitTlsCall.tlsCnt, InitTlsCall.alignIn, tls,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false, ite_true]
    rfl

private theorem staticFieldsPrepared {code : CodeMap} (c : InitTlsCall) (s : InitTlsSyms) (m : KernelData)
    (access : ∀ f, Readable m (Field.addr s f) 8 ∧ Writable code m (Field.addr s f) 8)
    (sep : ∀ f g, f ≠ g → Apart m (Field.addr s f) 8 (Field.addr s g) 8)
    (old : ∀ f, memLoad m (Field.address s f) 64 = memLoad c.mem (Field.address s f) 64) :
    PreparedFields c s (storeWords m (preparationWords c s)) := by
  intro f
  rw [preparationWords_fields, ← fieldAddress s f, field_load f access sep, fieldAddress, old]
  exact field_result c s f

private abbrev Inside (part whole : Range) : Prop :=
  whole.1.toNat ≤ part.1.toNat ∧ part.1.toNat + part.2 ≤ whole.1.toNat + whole.2

private theorem regionWritten (c : InitTlsCall) (s : InitTlsSyms) (b : Bool) :
    fieldRegion s b ∈ c.writes s := by cases b <;> simp [fieldRegion, InitTlsCall.writes]

private theorem stackWritten (c : InitTlsCall) (s : InitTlsSyms) : (c.rsp-80,80) ∈ c.writes s :=
  List.mem_cons_self ..

private theorem defaultWritten (c : InitTlsCall) (s : InitTlsSyms) : (s.defaultStacksize,4) ∈ c.writes s := by
  simp [InitTlsCall.writes]

private theorem builtinWritten (c : InitTlsCall) (s : InitTlsSyms) : (s.builtinTls,builtinTlsSize) ∈ c.writes s := by
  simp [InitTlsCall.writes]

private theorem fieldIn {c s code layout ws} (ok : InitTlsOk s code c layout ws) (f : Field)
    (region : fieldRegion s f.isModule ∈ ws := by exact regionWritten _ _ _) :
    Inside (Field.addr s f,8) (fieldRegion s f.isModule) := by
  have fit := field_inside s f
  have low := (ok.written _ region).1.1
  have loc := toNat_add_ofNat low (i := 8*f.index) (by omega)
  change _ ≤ (_ + BitVec.ofNat 64 (8*f.index)).toNat ∧ (_ + BitVec.ofNat 64 (8*f.index)).toNat + 8 ≤ _
  rw [loc]; omega

private theorem stackParts {c s code layout ws} (ok : InitTlsOk s code c layout ws)
    (stack : (c.rsp-80,80) ∈ ws := by exact stackWritten _ _) :
    Inside (c.rsp-8,8) (c.rsp-80,80) ∧ Inside (c.rsp-32,8) (c.rsp-80,80) ∧
    Inside (c.rsp-80,48) (c.rsp-80,80) ∧ (c.rsp-32).toNat+8 ≤ (c.rsp-8).toNat ∧
    (c.rsp-80).toNat+48 ≤ (c.rsp-8).toNat := by
  have low := (ok.written _ stack).1.1
  change (c.rsp-80).toNat + 80 ≤ Memory.userLimit at low
  unfold Memory.userLimit at low
  dsimp only [Inside, Prod.fst, Prod.snd]
  repeat' constructor <;> bv_omega

private theorem insideApart {m : KernelData} {x y p q : Range}
    (apart : Apart m p.1 p.2 q.1 q.2) (lp : p.1.toNat+p.2 ≤ Memory.userLimit)
    (lq : q.1.toNat+q.2 ≤ Memory.userLimit) (hx : Inside x p) (hy : Inside y q) :
    Apart m x.1 x.2 y.1 y.2 :=
  ((apart.sub lq hy.1 hy.2).symm.sub lp hx.1 hx.2).symm

private theorem partsApart {c s code layout ws} (ok : InitTlsOk s code c layout ws) {x y p q : Range}
    (hp : p ∈ ws) (hq : q ∈ ws) (ne : p.2 ≠ q.2)
    (hx : Inside x p) (hy : Inside y q) : Apart c.mem x.1 x.2 y.1 y.2 :=
  insideApart (writtenApart ok.writesApart hp hq (fun e => ne (congrArg Prod.snd e)))
    (ok.written _ hp).1.1 (ok.written _ hq).1.1 hx hy

private theorem partsApartOfLe {c s code layout ws} (ok : InitTlsOk s code c layout ws) {x y p : Range}
    (hp : p ∈ ws) (hx : Inside x p) (hy : Inside y p) (before : x.1.toNat+x.2 ≤ y.1.toNat) :
    Apart c.mem x.1 x.2 y.1 y.2 := by
  obtain ⟨lx,ux⟩ := hx
  obtain ⟨ly,uy⟩ := hy
  have low := (ok.written _ hp).1.1
  apply (ok.written _ hp).2.2.apart (by omega) (by omega) _ _ (.inl before) <;>
    intro i hi <;> constructor <;> omega

private theorem fieldRanges (c : InitTlsCall) (s : InitTlsSyms) {w : Range}
    (mem : w ∈ (preparationWords c s).map (fun av => (av.1,8))) : ∃ f, w = (Field.addr s f,8) := by
  rw [preparationWords_fields, List.map_map] at mem
  obtain ⟨av, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨av.1,rfl⟩

structure PreparedMemory (c : InitTlsCall) (s : InitTlsSyms) (m : KernelData)
    (ws : List Range := c.writes s) : Prop where
  backing : ∃ b, m = {c.mem with backing := b}
  loads : LoadsKept c.mem c.mem m ws
  fields : PreparedFields c s m
  rbx : memLoad m (c.rsp-8) 64 = c.args[3].get 64
  stackSize : memLoad m s.defaultStacksize 32 = c.stackSize s

private theorem preparationMemory {c s code layout ws} (ok : InitTlsOk s code c layout ws)
    (stk : (c.rsp-80,80) ∈ ws) (deflt : (s.defaultStacksize,4) ∈ ws)
    (regions : ∀ b, fieldRegion s b ∈ ws) (m₀ : KernelData)
    (rbx : memLoad m₀ (c.rsp-8) 64 = c.args[3].get 64)
    (size : memLoad m₀ s.defaultStacksize 32 = c.stackSize s)
    (back : ∃ b, m₀ = {c.mem with backing := b})
    (walk : LoadsKept c.mem c.mem m₀ [(c.rsp-8,8),(s.defaultStacksize,4)]) :
    PreparedMemory c s (storeWords m₀ (preparationWords c s)) ws := by
  let data := storeWords m₀ (preparationWords c s)
  let wr := (preparationWords c s).map (fun av => (av.1,8))
  have start : KeptApart c.mem m₀ [(c.rsp-8,8),(s.defaultStacksize,4)] := ⟨back, fun a => walk a 64⟩
  obtain ⟨backData, stores⟩ := storeWords_kept m₀ (preparationWords c s)
  have mid : KeptApart m₀ data wr := ⟨backData, fun a => stores a 64⟩
  have allData := start.trans mid
  obtain ⟨savedIn,pushIn,_,pushSaved,_⟩ := stackParts ok stk
  have stackRd := (ok.written _ stk).1.sub savedIn.1 savedIn.2
  have defRd := (ok.written _ deflt).1
  have region f := regions (Field.isModule f)
  have fs (f : Field) {x : Range} (hx : Inside x (c.rsp-80,80)) :
      Apart c.mem (Field.addr s f) 8 x.1 x.2 :=
    partsApart ok (region f) stk (by cases f <;> simp [fieldRegion, Field.isModule]) (fieldIn ok f (region f)) hx
  have fd (f : Field) : Apart c.mem (Field.addr s f) 8 s.defaultStacksize 4 :=
    partsApart ok (region f) deflt (by cases f <;> simp [fieldRegion, Field.isModule]) (fieldIn ok f (region f)) ⟨Nat.le_refl _,Nat.le_refl _⟩
  have fieldAccess := field_access (s := s) (m := m₀) (code := code)
    (fun b => by obtain ⟨_,rfl⟩ := back; exact ok.written _ (regions b))
    (start.apart (writtenApart ok.writesApart (regions true) (regions false)
      (fun h => (by decide : (48:Nat) ≠ 32) (congrArg Prod.snd h))))
  have old (f : Field) : memLoad m₀ (Field.address s f) 64 = memLoad c.mem (Field.address s f) 64 := by
    rw [← fieldAddress]
    apply walk _ 64 (fieldAccess.1 f).1.1
    intro w hw
    obtain rfl | hw := List.mem_cons.mp hw
    · exact fs f savedIn
    · obtain rfl := List.mem_singleton.mp hw; exact fd f
  have fields := staticFieldsPrepared c s m₀ fieldAccess.1 fieldAccess.2 old
  have keep {a : BitVec 64} {bits : Nat} (low : a.toNat + bits/8 ≤ Memory.userLimit)
      (away : ∀ f : Field, Apart c.mem a (bits/8) (Field.addr s f) 8) :
      memLoad data a bits = memLoad m₀ a bits :=
    stores a bits low fun w hw => by obtain ⟨f,rfl⟩ := fieldRanges c s hw; exact start.apart (away f)
  refine ⟨allData.1,?_,fields,(keep stackRd.1 fun f => (fs f savedIn).symm).trans rbx,
    (keep defRd.1 fun f => (fd f).symm).trans size⟩
  intro a bits low away
  refine (keep low fun f => (away _ (region f)).sub (ok.written _ (region f)).1.1
    (fieldIn ok f (region f)).1 (fieldIn ok f (region f)).2).trans (walk _ _ low ?_)
  intro w hw
  obtain rfl | hw := List.mem_cons.mp hw
  · exact (away _ stk).sub (ok.written _ stk).1.1 savedIn.1 savedIn.2
  · obtain rfl := List.mem_singleton.mp hw; exact away _ deflt

theorem mappedPreparationMemory {c s code} (ok : InitTlsOk s code c (TlsNeedsMapping s code c) (c.staticWrites s))
    (m₀ : KernelData) (rbx : memLoad m₀ (c.rsp-8) 64 = c.args[3].get 64)
    (size : memLoad m₀ s.defaultStacksize 32 = c.stackSize s)
    (back : ∃ b, m₀ = {c.mem with backing := b})
    (walk : LoadsKept c.mem c.mem m₀ [(c.rsp-8,8),(s.defaultStacksize,4)]) :
    PreparedMemory c s (storeWords m₀ (preparationWords c s)) (c.staticWrites s) := by
  apply preparationMemory ok (List.mem_cons_self ..) _ _ m₀ rbx size back walk
  · simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast]
  · intro b; cases b <;> simp [fieldRegion,InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast]

theorem storeWords_nextPage (m : KernelData) (words : List (BitVec 64 × BitVec 64)) :
    (storeWords m words).backing.nextPage = m.backing.nextPage := by
  induction words generalizing m with
  | nil => rfl
  | cons av xs ih => exact (ih (memStore m av.1 av.2)).trans (nextPage_memStore ..)

private theorem prepareCopyMemory {c s code} (ok : InitTlsOk s code c) (m₀ : KernelData) (pc : BitVec 64)
    (rbx : memLoad m₀ (c.rsp-8) 64 = c.args[3].get 64)
    (size : memLoad m₀ s.defaultStacksize 32 = c.stackSize s)
    (back : ∃ b, m₀ = {c.mem with backing := b})
    (walk : LoadsKept c.mem c.mem m₀ [(c.rsp-8,8),(s.defaultStacksize,4)]) :
    let data := storeWords m₀ (preparationWords c s)
    let m := memStore data (c.rsp-32) pc
    PreparedMemory c s m ∧ memLoad m (c.rsp-32) 64 = pc ∧ Writable code data (c.rsp-32) 8 := by
  let data := storeWords m₀ (preparationWords c s)
  have stk := stackWritten c s
  have deflt := defaultWritten c s
  have pre := preparationMemory ok stk deflt (regionWritten c s) m₀ rbx size back walk
  have frame : KeptApart c.mem data (c.writes s) := ⟨pre.backing,fun a => pre.loads a 64⟩
  obtain ⟨savedIn,pushIn,_,pushSaved,_⟩ := stackParts ok stk
  have pushWr := frame.writable ((ok.written _ stk).2.1.sub pushIn.1 pushIn.2)
  have keep {a : BitVec 64} {bits : Nat} (low : a.toNat + bits/8 ≤ Memory.userLimit)
      (away : Apart c.mem a (bits/8) (c.rsp-32) 8) :
      memLoad (memStore data (c.rsp-32) pc) a bits = memLoad data a bits :=
    memLoad_memStore_apart_kernel _ _ low (frame.apart away)
  refine ⟨⟨(frame.trans (KeptApart.store data (c.rsp-32) pc)).1,?_,?_,?_,?_⟩,
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ pushWr,pushWr⟩
  · intro a bits low away
    exact (keep low ((away _ stk).sub (ok.written _ stk).1.1 pushIn.1 pushIn.2)).trans (pre.loads _ _ low away)
  · intro f; refine Eq.trans ?_ (pre.fields f); rw [← fieldAddress]
    have reg := regionWritten c s f.isModule
    have h := fieldIn ok f reg
    exact keep ((ok.written _ reg).1.sub h.1 h.2).1 (partsApart ok reg stk (by cases f <;> simp [fieldRegion,Field.isModule]) h pushIn)
  · exact (keep ((ok.written _ stk).1.sub savedIn.1 savedIn.2).1
      (partsApartOfLe ok stk pushIn savedIn pushSaved).symm).trans pre.rbx
  · exact (keep (ok.written _ deflt).1.1
      (partsApart ok deflt stk (by decide : (4:Nat) ≠ 80) ⟨Nat.le_refl _,Nat.le_refl _⟩ pushIn)).trans pre.stackSize

private theorem afterCopy {c s code} (ok : InitTlsOk s code c) (cc : CopyTlsCall)
    (mem : PreparedMemory c s cc.mem) (sp : cc.rsp = c.rsp-32) (block : cc.block = s.builtinTls)
    (td : cc.td s.libc = c.td s) (mods : cc.mods = c.mods s)
    (saved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args cc.args)
    (apart : cc.CopiesApart s.libc) (writes : ∀ w ∈ cc.pushes ++ cc.loop s.libc ++ cc.final s.libc,
      Inside w (c.rsp-80,48) ∨ Inside w (s.builtinTls,builtinTlsSize))
    (o : Output Value KernelData Reg.count) (post : (copyTlsSpec s.libc code).post cc o) :
    InitTlsAfterCopy c s o.values o.store := by
  obtain ⟨rax,rsp,regs,_,cnt,link,copyFrame⟩ := post.1
  have initFrame : KeptApart c.mem cc.mem (c.writes s) := ⟨mem.backing, fun a => mem.loads a 64⟩
  have frame := initFrame.trans copyFrame
  have stk := stackWritten c s
  have buf := builtinWritten c s
  have deflt := defaultWritten c s
  obtain ⟨savedIn,_,innerIn,_,before⟩ := stackParts ok
  have lowInner := ((ok.written _ stk).1.sub innerIn.1 innerIn.2).1
  have lowBuf := (ok.written _ buf).1.1
  have outside {a : BitVec 64} {bits : Nat} (low : a.toNat+bits/8 ≤ Memory.userLimit)
      (stack : Apart c.mem a (bits/8) (c.rsp-80) 48) (buffer : Apart c.mem a (bits/8) s.builtinTls builtinTlsSize) :
      memLoad o.store a bits = memLoad cc.mem a bits := by
    apply post.2.2 _ _ low
    intro w hw
    apply initFrame.apart
    obtain h | h := writes w hw
    · exact stack.sub lowInner h.1 h.2
    · exact buffer.sub lowBuf h.1 h.2
  have finalLoads : LoadsKept c.mem c.mem o.store (c.writes s) := by
    intro a bits low away
    exact (outside low ((away _ stk).sub (ok.written _ stk).1.1 innerIn.1 innerIn.2) (away _ buf)).trans
      (mem.loads a bits low away)
  have finalFrame : KeptApart c.mem o.store (c.writes s) := ⟨frame.1,fun a => finalLoads a 64⟩
  have fields : PreparedFields c s o.store := by
    intro f
    refine Eq.trans ?_ (mem.fields f)
    rw [← fieldAddress]
    have reg := regionWritten c s f.isModule
    have h := fieldIn ok f
    exact outside ((ok.written _ reg).1.sub h.1 h.2).1
      (partsApart ok reg stk (by cases f <;> simp [Field.isModule, fieldRegion]) h innerIn)
      (partsApart ok reg buf (by cases f <;> simp [Field.isModule, fieldRegion, builtinTlsSize]) h ⟨Nat.le_refl _,Nat.le_refl _⟩)
  have rbx := outside (bits := 64) ((ok.written _ stk).1.sub savedIn.1 savedIn.2).1
    (partsApartOfLe ok stk innerIn savedIn before).symm
    (partsApart ok stk buf (by decide : 80 ≠ builtinTlsSize) savedIn ⟨Nat.le_refl _,Nat.le_refl _⟩)
  have defaultSize := outside (bits := 32) (ok.written _ deflt).1.1
    (partsApart ok deflt stk (by decide : (4:Nat) ≠ 80) ⟨Nat.le_refl _,Nat.le_refl _⟩ innerIn)
    (writtenApart ok.writesApart deflt buf (fun e => (by decide : 4 ≠ builtinTlsSize) (congrArg Prod.snd e)))
  rw [td] at rax link
  rw [sp] at rsp
  rw [block] at cnt link
  refine ⟨finalFrame.afterTimers,?_,?_,saved.trans (regs.mono (by decide)),rbx.trans mem.rbx,
    finalLoads _ 64 ok.ret.1 (ok.readsApart (c.rsp,8) (by simp [InitTlsCall.reads])),
    finalLoads _ 64 ok.sysinfo.1 (ok.readsApart (s.sysinfo,8) (by simp [InitTlsCall.reads])),
    link, cnt.trans (mem.fields (.inr 3)), fields (.inr 0), fields (.inr 1), fields (.inr 2),
    fields (.inr 3), fields (.inl 1), fields (.inl 2), fields (.inl 3), fields (.inl 4),
    fields (.inl 5),defaultSize.trans mem.stackSize,?_⟩
  · rw [rax,Value.get_mk64]
  · rw [rsp,Value.get_mk64]; bv_omega
  · intro present
    have copied := post.2.1 apart
    rw [td,block,mods,InitTlsCall.mods,ite_eq_left present] at copied
    obtain ⟨slot,bytes,_⟩ := copied
    refine ⟨slot, fun i hi => (bytes i hi).trans ?_⟩
    apply loadSlice mem.loads (ok.image present) _ i 8 hi (by omega)
    apply ok.readsApart (c.image s, (c.len s).toNat)
    simp [InitTlsCall.reads,present]
private theorem copyCall {img : Image KernelData} {π : Placement} (hf : img.func "__init_tls" = some (ir π))
    (w : Values Value Reg.count) (data : KernelData) (stack : List (Frame KernelData))
    (slot : BitVec 64) (whereSp : w[4].get 64 - 8 = slot) (pushWr : Writable img.code data slot 8) :
    ∃ args, (atBlock 21 (b21 π) w data stack).blockStep img =
      .ofOption (Thread.enterFn img "__copy_tls" args (memStore data slot (π.pc code 81))
        (Frame.call "__init_tls" 22 (some ⟨64,π.pc code 81⟩) :: stack)) ∧
      args[7].get 64 = w[7].get 64 ∧ args[4].get 64 = slot ∧ RegistersPreserved calleeSaved w args := by
    refine ⟨?_, ?move, ?_, ?_, ?_⟩
    case move =>
      rw [Thread.blockStep_enter hf,b21_eval,whereSp,ite_eq_left pushWr,
        Thread.transfer_call_fn_of (k := 22) img "__init_tls" 21 stack _ _ _ (fr := _) rfl]
    · rfl
    · exact Value.get_mk64 _
    · unfold calleeSaved
      program_keep <;> subst_vars <;> rfl


private theorem copySegment (layout : BuiltinCopyLayout) (segment : InitTlsThreadPointerSegment)
    {img : Image KernelData} {π : Placement} (entry : img.entry "__init_tls" = some ⟨fn,π⟩)
    (placed : code.Placed π img.code) (env : initTlsEnv.HoldsCalls img π)
    {B : Nat → Nat} (bounded : CopyTlsBounded img π B) (mono : ∀ a b, a ≤ b → B a ≤ B b)
    (source : Satisfies img "__copy_tls" (copyTlsSpec (π.sym "__libc") img.code))
    (c : InitTlsCall) (ok : InitTlsOk (InitTlsSyms.of π) img.code c)
    (w : Values Value Reg.count) (m₀ : KernelData) (stack : List (Frame KernelData))
    (arg : w[7].get 64 = π.sym "builtin_tls") (sp : w[4].get 64 = c.rsp-24) (rbxWide : w[3] = ⟨64,w[3].get 64⟩)
    (saved : RegistersPreserved [5,12,13,14,15,22,39,50,51,53] c.args w)
    (rbx : memLoad m₀ (c.rsp-8) 64 = c.args[3].get 64)
    (size : memLoad m₀ (π.sym "__default_stacksize") 32 = c.stackSize (InitTlsSyms.of π))
    (back : ∃ b, m₀ = {c.mem with backing := b})
    (walk : LoadsKept c.mem c.mem m₀ [(c.rsp-8,8),(π.sym "__default_stacksize",4)])
    {K : Knows} (L : Lifting img K) (tid : Tid) (cur : c.mem.current = some tid)
    (alone : TaskAlone c.mem tid)
    (α : Type) (obs : KernelState → Decision → List α) (acc : List α) :
    let s := InitTlsSyms.of π
    CallsSegment L tid obs (CallsEnd img (initTlsSpec s img.code) c stack tid obs acc)
      (1 + (B (1+builtinTlsSize) + 1 + initTlsThreadPointerBudget img)) acc
      (atBlock 21 (b21 π) w (storeWords m₀ (preparationWords c s)) stack) := by
  let s := InitTlsSyms.of π
  let pc := π.pc code 81
  let data := storeWords m₀ (preparationWords c s)
  let m := memStore data (c.rsp-32) pc
  let start := atBlock 21 (b21 π) w data stack
  let frames := Frame.call "__init_tls" 22 (some ⟨64,pc⟩) :: stack
  have hf : img.func "__init_tls" = some (ir π) := Image.func_of_entry entry
  obtain ⟨mem,pushed,pushWr⟩ := prepareCopyMemory ok m₀ pc rbx size back walk
  have whereSp : w[4].get 64 - 8 = c.rsp - 32 := by rw [sp]; bv_omega
  obtain ⟨args,step,arg',sp',kept⟩ := copyCall hf w data stack _ whereSp pushWr
  have block : args[7].get 64 = s.builtinTls := arg'.trans arg
  let cc : CopyTlsCall := ⟨args,m,c.mods s⟩
  have sz : memLoad m (s.libc+24) 64 = c.tlsSize s := mem.fields (.inr 1)
  have al : memLoad m (s.libc+32) 64 = c.align s := mem.fields (.inr 2)
  have td : cc.td s.libc = c.td s := by
    change -memLoad m (s.libc+32) 64 &&& (args[7].get 64 + memLoad m (s.libc+24) 64 - 200) = _
    rw [sz,al,block]; rfl
  have df : args[22].get 1 = 0 := by
    rw [kept.get 22 (by decide) (by decide),saved.get 22 (by decide) (by decide)]
    exact ok.df
  have wide (i : Fin Reg.count) (hi : i ∈ [3,5,12,13]) : args[i] = ⟨64,args[i].get 64⟩ := by
    rw [kept i (by revert i; decide)]
    by_cases eq : i = 3
    · subst i; exact rbxWide
    · have memi : i ∈ [5,12,13,14,15,22,39,50,51,53] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h | h | h <;> subst i <;> first | contradiction | decide
      rw [saved i memi]; exact ok.wide i hi
  have retPC : memLoad m cc.rsp 64 = pc := by
    change memLoad m (args[4].get 64) 64 = pc
    rw [sp']; exact pushed
  obtain ⟨byte,inCode⟩ := placed.byte_mem (i := code.offsets.get 81) (by decide +kernel)
  have pcLow : pc.toNat < Memory.userLimit := ok.codeLow _ inCode
  have space : Memory.space m = Memory.space c.mem := (show KeptApart c.mem m (c.writes s) from ⟨mem.backing, fun a => mem.loads a 64⟩).space
  obtain ⟨ready,apart,writes⟩ := layout ok args m space df wide sp' block td (show (memLoad m cc.rsp 64).toNat < Memory.userLimit by rw [retPC]; exact pcLow)
    (mem.fields (.inr 0)) (mem.fields (.inl 0)) (mem.fields (.inl 1)) (mem.fields (.inl 2)) (mem.fields (.inl 5))
  have pre : (copyTlsSpec s.libc img.code).pre cc args m := ⟨rfl,rfl,ready⟩
  obtain ⟨e,_,ent,_⟩ := source _ _ _ pre
  change Thread.enterFn img "__copy_tls" args m [] = some e at ent
  have enters : Thread.enterFn img "__copy_tls" args m frames = some (e.withStack frames) := by
    rw [Thread.enterFn_stack (stack := []) frames,ent]; rfl
  have moved : start.blockStep img = .next (e.withStack frames) := by
    change start.blockStep img = .ofOption (Thread.enterFn img "__copy_tls" args m frames) at step
    rw [step,enters]; rfl
  have path : StepsN img 1 start (e.withStack frames) := StepsN.of_blockStep (F := ir π) hf moved
  dsimp only
  apply CallsInvariant.steps (fun loc => loc _ _ 21 _ hf rfl) path
  have bnd : B cc.ctxSize ≤ B (1+builtinTlsSize) := mono _ _ (c.copySize_le s ok.fits args m)
  apply (CallsSegment.mono (n := B cc.ctxSize + 1 + initTlsThreadPointerBudget img) · (by omega))
  apply CallsInvariant.of_satisfies source bounded pre enters
  intro o post
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by
    rw [post.1.2.2.2.1, retPC]; simp [Frame.accepts]
  have keeps := (saved.mono (smaller := [5,12,13,14,15,22,39,50,51]) (by decide)).trans (kept.mono (by decide))
  have after := afterCopy ok cc mem sp' block td rfl keeps apart writes o post
  exact ⟨_,ret_call_next img _ _ _ _ _ _ _ accept hf (show (ir π).blocks 22 = _ from rfl),
    segment entry placed env c tid cur alone ok o.values o.store after stack L α obs acc⟩

theorem builtinInitTlsOfSegments (layout : BuiltinCopyLayout) (segment : InitTlsThreadPointerSegment) :
    InitTlsContract := by
  intro img π entry placed _ env
  have ⟨⟨source,_,_⟩,B,mono,bounded⟩ := env
  have hf : img.func "__init_tls" = some (ir π) := Image.func_of_entry entry
  let tail := 1 + (B (1+builtinTlsSize) + 1 + initTlsThreadPointerBudget img)
  intro limit
  refine ⟨(42+24*limit)+tail,?_⟩
  intro c v m limitOk pre stack
  obtain ⟨rfl,rfl,ok⟩ := pre
  let start := atBlock 0 (b0 π) c.args c.mem stack
  have entered : Thread.enterFn img "__init_tls" c.args c.mem stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start,entered,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let s := InitTlsSyms.of π
  obtain ⟨n,w,m₀,hn,path,_,arg,sp,wide,kept,rbx,size,back,loads⟩ :=
    prepareStorage placed stack entry c ok (stackWritten c s) (defaultWritten c s)
      (regionWritten c s false) (regionWritten c s true)
  have fits : (c.tlsSize s).toNat ≤ builtinTlsSize := ok.fits.1
  rw [ite_eq_left fits] at path
  change StepsN img n start (atBlock 21 (b21 π) w (storeWords m₀ (preparationWords c s)) stack) at path
  change c.phdrs.length ≤ limit at limitOk
  apply (CallsSegment.mono (n := n+tail) · (Nat.add_le_add_right (by omega) _))
  apply CallsInvariant.steps (fun loc => loc _ _ 0 _ hf rfl) path
  exact copySegment layout segment entry placed env
    bounded mono source c ok w m₀ stack arg sp wide kept rbx size back loads L tid taskEntry.current taskEntry.alone α obs acc
end InitTls
end LinuxUserProofs.Musl
