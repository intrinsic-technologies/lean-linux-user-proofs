import LinuxUserProofs.Musl.InitTls
import LinuxUserProofs.Musl.WrapperCompose
import LinuxUserProofs.VM.CallCompose
import LinuxUserProofs.VM.UserMemory
import X86Proofs.Refine.Lemma.Placed

namespace LinuxUserProofs.Musl.InitTls.ThreadPointer

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open LinuxUserProofs.Musl.InitTls.Generated.Fn.__init_tls

section Layout

inductive Area where
  | stack | builtin | libcFlag | libcFields | mainTls | defaultStack
  deriving DecidableEq

def Area.region (g : Area) (c : InitTlsCall) (s : InitTlsSyms) : Range :=
  match g with
  | .stack => (c.rsp-80, 80)
  | .builtin => (s.builtinTls, builtinTlsSize)
  | .libcFlag => (s.libc, 1)
  | .libcFields => (s.libc+16, 32)
  | .mainTls => (s.mainTls, 48)
  | .defaultStack => (s.defaultStacksize, 4)

theorem Area.mem (g : Area) (c : InitTlsCall) (s : InitTlsSyms) : g.region c s ∈ c.writes s := by
  cases g <;> simp [Area.region, InitTlsCall.writes]

variable {c : InitTlsCall} {s : InitTlsSyms} {code : CodeMap} {m : KernelData}

structure Slice (c : InitTlsCall) (s : InitTlsSyms) (g : Area)
    (a : BitVec 64) (n offset : Nat) : Prop where
  loc : a.toNat = (g.region c s).1.toNat + offset
  fit : offset + n ≤ (g.region c s).2

private theorem within {g a n off} (x : Slice c s g a n off) :
    (g.region c s).1.toNat ≤ a.toNat ∧ a.toNat + n ≤ (g.region c s).1.toNat + (g.region c s).2 := by
  rw [x.loc]; have := x.fit; omega

theorem Slice.read {g a n off} (x : Slice c s g a n off) (ok : InitTlsOk s code c) :
    Readable c.mem a n := (ok.written _ (g.mem c s)).1.sub (within x).1 (within x).2

theorem Slice.write {g a n off} (x : Slice c s g a n off) (ok : InitTlsOk s code c) :
    Writable code c.mem a n := (ok.written _ (g.mem c s)).2.1.sub (within x).1 (within x).2

theorem Slice.injective {g a n off} (x : Slice c s g a n off) (ok : InitTlsOk s code c) :
    DestinationInjective c.mem a n := by
  have h := (ok.written _ (g.mem c s)).2.2
  obtain ⟨l,r⟩ := within x
  intro i j hi hj ne
  exact h i j ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ne

private theorem regionsApart {g h : Area} (ok : InitTlsOk s code c) (ne : g ≠ h) :
    Apart c.mem (g.region c s).1 (g.region c s).2 (h.region c s).1 (h.region c s).2 := by
  have go {ws : List Range} {x y : Range}
      (hp : ws.Pairwise (fun p q => Apart c.mem p.1 p.2 q.1 q.2))
      (hx : x ∈ ws) (hy : y ∈ ws) (hn : x ≠ y) : Apart c.mem x.1 x.2 y.1 y.2 := by
    induction ws with
    | nil => contradiction
    | cons z zs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hp
      obtain rfl | hxt := List.mem_cons.mp hx
      · obtain rfl | hy := List.mem_cons.mp hy
        · exact (hn rfl).elim
        · exact head _ hy
      · obtain rfl | hy := List.mem_cons.mp hy
        · exact (head _ hxt).symm
        · exact ih tail hxt hy
  apply go ok.writesApart (g.mem c s) (h.mem c s)
  intro eq
  have lengths := congrArg Prod.snd eq
  cases g <;> cases h <;> first | exact ne rfl | (simp [Area.region,builtinTlsSize] at lengths)

theorem Slice.apart {g h a b n k off off'} (x : Slice c s g a n off) (y : Slice c s h b k off')
    (ok : InitTlsOk s code c) (apart : g ≠ h ∨ off+n ≤ off' ∨ off'+k ≤ off) : Apart c.mem a n b k := by
  by_cases same : g = h
  · subst h
    apply (ok.written _ (g.mem c s)).2.2.apart (x.read ok).1 (y.read ok).1
    · obtain ⟨l,r⟩ := within x
      intro i hi; exact ⟨by omega, by omega⟩
    · obtain ⟨l,r⟩ := within y
      intro i hi; exact ⟨by omega, by omega⟩
    · rw [x.loc,y.loc]; rcases apart with ne | hn | hn <;> first | exact (ne rfl).elim | omega
  · have sep := regionsApart ok same
    obtain ⟨l,r⟩ := within x
    obtain ⟨l',r'⟩ := within y
    exact ((sep.sub (ok.written _ (h.mem c s)).1.1 l' r').symm.sub
      (ok.written _ (g.mem c s)).1.1 l r).symm

theorem Slice.awayRead {g a n off} (x : Slice c s g a n off) (ok : InitTlsOk s code c)
    {r : Range} (hr : r ∈ c.reads s) : Apart c.mem r.1 r.2 a n :=
  (ok.readsApart r hr _ (g.mem c s)).sub (ok.written _ (g.mem c s)).1.1 (within x).1 (within x).2

theorem baseSlice (ok : InitTlsOk s code c) (g : Area) (off bytes : Nat)
    (fit : off+bytes ≤ (g.region c s).2) :
    Slice c s g ((g.region c s).1 + BitVec.ofNat 64 off) bytes off := by
  have low := (ok.written _ (g.mem c s)).1.1
  refine ⟨?_,fit⟩
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  change _ + _ ≤ 2^47 at low
  rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem stackSlice (ok : InitTlsOk s code c) (back bytes : Nat) (hb : back ≤ 80)
    (hw : bytes ≤ back) : Slice c s .stack (c.rsp - BitVec.ofNat 64 back) bytes (80-back) := by
  have low := (ok.written _ (Area.stack.mem c s)).1.1
  change (c.rsp-80).toNat + 80 ≤ Memory.userLimit at low
  have room : 80 ≤ c.rsp.toNat := by
    have : Memory.userLimit < 2^64 := by decide
    bv_omega
  refine ⟨?_,by change 80-back+bytes ≤ 80; omega⟩
  change _ = (c.rsp-80).toNat + (80-back)
  rw [BitVec.toNat_sub_of_le, BitVec.toNat_sub_of_le]
  all_goals try simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show back < 2^64 by omega)]
  · change c.rsp.toNat-back = c.rsp.toNat-80+(80-back)
    omega
  · exact room
  · change (BitVec.ofNat 64 back).toNat ≤ c.rsp.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem tdSlice (ok : InitTlsOk s code c) (off bytes : Nat) (fit : off+bytes ≤ 0xb0) :
    Slice c s .builtin (c.td s + BitVec.ofNat 64 off) bytes
      ((c.td s).toNat - s.builtinTls.toNat + off) := by
  obtain ⟨_,low,leading,ending,_⟩ := ok.fits
  change s.builtinTls.toNat + 16 + _ ≤ (c.td s).toNat at leading
  change (c.td s).toNat + 176 ≤ s.builtinTls.toNat + builtinTlsSize at ending
  have small := (ok.written _ (Area.builtin.mem c s)).1.1
  change s.builtinTls.toNat + builtinTlsSize ≤ Memory.userLimit at small
  constructor
  · change _ = s.builtinTls.toNat + _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : Memory.userLimit < 2^64 := by decide
    rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · change _ ≤ builtinTlsSize; omega

theorem copiedSlice (ok : InitTlsOk s code c) (i : Nat) (hi : i < (c.len s).toNat) :
    Slice c s .builtin (c.td s - c.size s + BitVec.ofNat 64 i) 1
      ((c.td s).toNat - (c.size s).toNat - s.builtinTls.toNat + i) := by
  obtain ⟨_, low, leading, ending, length⟩ := ok.fits
  change s.builtinTls.toNat + 16 + (c.size s).toNat ≤ (c.td s).toNat at leading
  change (c.td s).toNat + 176 ≤ s.builtinTls.toNat + builtinTlsSize at ending
  have small := (ok.written _ (Area.builtin.mem c s)).1.1
  change s.builtinTls.toNat + builtinTlsSize ≤ Memory.userLimit at small
  have diff : (c.td s - c.size s).toNat = (c.td s).toNat - (c.size s).toNat :=
    BitVec.toNat_sub_of_le (by change (c.size s).toNat ≤ (c.td s).toNat; omega)
  constructor
  · change _ = s.builtinTls.toNat + _
    rw [toNat_add_ofNat (n := (c.size s).toNat) (by rw [diff];omega) (by omega),diff]; omega
  · change _ ≤ builtinTlsSize; omega

end Layout

section Blocks

abbrev tpBlock (label : Nat) (body : Body KernelData) (v : Values Value Reg.count)
    (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__init_tls", label, 0, ⟨v, body, m⟩, stack⟩

theorem duplicateTd (td : BitVec 64) :
    punpcklSpec 64 (movdSpec 64 128 td) (movdSpec 64 128 td) = td ++ td := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (ofLanes 128 64 _).getLsbD i = _
  rw [getLsbD_ofLanes _ i hi, ite_eq_left (by omega)]
  have laneZero : i / 64 / 2 = 0 := by omega
  simp only [laneZero, ite_self]
  simp only [lane, movdSpec, BitVec.extractLsb'_eq_self]
  have append := BitVec.getLsbD_append (x := td) (y := td) (i := i)
  refine Eq.trans ?_ append.symm
  have small : i % 64 < 64 := by omega
  simp only [Nat.zero_mul, BitVec.getLsbD_extractLsb', small, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_setWidth, show i % 64 < 128 by omega]
  split <;> rename_i h
  · rw [Nat.mod_eq_of_lt h]
  · rw [show i % 64 = i - 64 by omega]

noncomputable abbrev tpCallStore (m : KernelData) (td sp pc : BitVec 64) : KernelData :=
  memStore (memStore (memStore m td td) sp (td ++ td)) (sp - 8) pc

variable {img : Image KernelData} {π : Placement}

theorem areaCallBlock (hf : img.func "__init_tls" = some (ir π))
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData)) (td sp : BitVec 64)
    (rax : v[0].get 64 = td) (rsp : v[4].get 64 = sp)
    (self : Writable img.code m td 8) (vector : Writable img.code (memStore m td td) sp 16)
    (alignment : sp.toNat % 16 = 0)
    (push : Writable img.code (memStore (memStore m td td) sp (td ++ td)) (sp-8) 8) :
    ∃ a, (tpBlock 22 (b22 π) v m stack).blockStep img = .ofOption
        (Thread.enterFn img "__set_thread_area" a (tpCallStore m td sp (π.pc code 88))
          (.call "__init_tls" 23 (some ⟨64, π.pc code 88⟩) :: stack)) ∧
      a[3] = ⟨64,td⟩ ∧ a[7] = ⟨64,td⟩ ∧ a[4] = ⟨64,sp-8⟩ ∧
      RegistersPreserved [5,12,13,14,15,22,39,50,51,53] v a := by
  refine ⟨?_, ?step, ?_, ?_, ?_, ?_⟩
  case step =>
    rw [Thread.blockStep_enter hf, b22_eval, rax, rsp, duplicateTd, ite_eq_left self,
      ite_eq_left ⟨vector,alignment⟩, ite_eq_left push,
      Thread.transfer_call_fn_of (k := 23) img "__init_tls" 22 stack _ _ _ (fr := _) rfl]
  all_goals first | rfl | program_keep <;> subst_vars <;> rfl



private theorem tpJump (hf : img.func "__init_tls" = some (ir π))
    {b b' : Nat} {body body' : Body KernelData} {v w m next stack}
    (block : (ir π).blocks b' = some body')
    (eval : body.eval (dialect img.code) v m = .jump ⟨.local b',w,next⟩) :
    StepsN img (max 1 ((ir π).counts b).length) (tpBlock b body v m stack)
      (tpBlock b' body' w next stack) := by
  apply StepsN.of_blockStep (t := tpBlock b body v m stack) (F := ir π) hf
  rw [Thread.blockStep_enter hf, eval, Thread.transfer_jump_local, Thread.enter_of_blocks hf block]
  rfl

theorem tidSetupPath (hf : img.func "__init_tls" = some (ir π)) (placed : code.Placed π img.code)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData)) (td : BitVec 64)
    (rax : v[0] = ⟨64,0⟩) (rbx : v[3].get 64 = td)
    (flag : Writable img.code m (π.sym "__libc") 1)
    (detach : Writable img.code (memStore m (π.sym "__libc") (1 : BitVec 8)) (td+56) 4) :
    ∃ w, StepsN img 7 (tpBlock 23 (b23 π) v m stack) (tpBlock 27 (b27 π) w
      (memStore (memStore m (π.sym "__libc") (1 : BitVec 8)) (td+56) (2 : BitVec 32)) stack) ∧
      callNumber w = SetTidAddress.number ∧ (callArguments w).arg1 = π.sym "__thread_list_lock" ∧
      RegistersPreserved (4 :: calleeSaved) v w := by
  have libc : π.pc code 91 + 7 + (π.rel32 code 17).signExtend 64 = π.sym "__libc" :=
    placed.pcrel_eq_sym (r := 17) (rl := ⟨0x181,.pc32,"__libc",-5⟩) rfl (.inl rfl) (by decide)
  have lock : π.pc code 94 + 7 + (π.rel32 code 18).signExtend 64 = π.sym "__thread_list_lock" :=
    placed.pcrel_eq_sym (r := 18) (rl := ⟨0x195,.pc32,"__thread_list_lock",-4⟩) rfl (.inl rfl) (by decide)
  let enabled := memStore m (π.sym "__libc") (1 : BitVec 8)
  obtain ⟨a,p23,zf,ka⟩ : ∃ a, StepsN img 2 (tpBlock 23 (b23 π) v m stack) (tpBlock 24 (b24 π) a m stack) ∧
      a[19].truth = true ∧ RegistersPreserved (4 :: calleeSaved) v a := by
    refine ⟨?_, ?path, ?_, ?_⟩
    case path =>
      apply tpJump (b := 23) (b' := 24) (body := b23 π) (body' := b24 π) hf rfl
      rw [b23_eval,rax]
      rfl
    · rfl
    · change RegistersPreserved [4,3,5,12,13,14,15,22,39,50,51,53] _ _
      program_keep <;> subst_vars <;> rfl
  obtain ⟨b,p24,kb⟩ : ∃ b, StepsN img 1 (tpBlock 24 (b24 π) a m stack) (tpBlock 25 (b25 π) b m stack) ∧
      RegistersPreserved (4 :: calleeSaved) a b := by
    refine ⟨?_, ?path, ?_⟩
    case path =>
      apply tpJump (b := 24) (b' := 25) (body := b24 π) (body' := b25 π) hf rfl
      rw [b24_eval,zf]
      rfl
    change RegistersPreserved [4,3,5,12,13,14,15,22,39,50,51,53] _ _
    program_keep <;> subst_vars <;> rfl
  obtain ⟨d,p25,kd⟩ : ∃ d, StepsN img 1 (tpBlock 25 (b25 π) b m stack) (tpBlock 26 (b26 π) d enabled stack) ∧
      RegistersPreserved (4 :: calleeSaved) b d := by
    refine ⟨?_, ?path, ?_⟩
    case path =>
      apply tpJump (b := 25) (b' := 26) (body := b25 π) (body' := b26 π) hf rfl
      rw [b25_eval,libc,ite_eq_left flag]
    change RegistersPreserved [4,3,5,12,13,14,15,22,39,50,51,53] _ _
    program_keep <;> subst_vars <;> rfl
  have keep := (ka.trans kb).trans kd
  have base : d[3].get 64 = td := (congrArg (Value.get 64) (keep 3 (by decide))).trans rbx
  obtain ⟨w,p26,nr,arg,kw⟩ : ∃ w, StepsN img 3 (tpBlock 26 (b26 π) d enabled stack)
      (tpBlock 27 (b27 π) w (memStore enabled (td+56) (2 : BitVec 32)) stack) ∧
      callNumber w = SetTidAddress.number ∧ (callArguments w).arg1 = π.sym "__thread_list_lock" ∧
      RegistersPreserved (4 :: calleeSaved) d w := by
    refine ⟨?_, ?path, ?_, ?_, ?_⟩
    case path =>
      apply tpJump (b := 26) (b' := 27) (body := b26 π) (body' := b27 π) hf rfl
      rw [b26_eval,base,lock,ite_eq_left detach]
    · change (⟨64, 218⟩ : Value).get 64 &&& 0xffffffff = _
      decide +kernel
    · rfl
    · change RegistersPreserved [4,3,5,12,13,14,15,22,39,50,51,53] _ _
      program_keep <;> subst_vars <;> rfl
  exact ⟨w, ((p23.trans p24).trans p25).trans p26, nr, arg, keep.trans kw⟩

end Blocks

section Readback

def SameUserLoads (a b : KernelData) : Prop :=
  ∀ p n, p.toNat + n / 8 ≤ Memory.userLimit → memLoad b p n = memLoad a p n

noncomputable abbrev tpPrepare (c : InitTlsCall) (s : InitTlsSyms) (area : KernelData) : KernelData :=
  memStore (memStore area s.libc (1 : BitVec 8)) (c.td s + 56) (2 : BitVec 32)

noncomputable abbrev tpFinish (c : InitTlsCall) (s : InitTlsSyms) (tid : Tid) (m : KernelData) : KernelData :=
  let td := c.td s
  let a := memStore m (td+48) (BitVec.ofNat 32 tid.val)
  let b := memStore a (td+168) (s.libc+56)
  let d := memStore b (td+136) (td+136)
  let e := memStore d (td+16) (memLoad a (c.rsp-24) 128)
  memStore e (td+32) (memLoad d s.sysinfo 64)

structure TpStores (c : InitTlsCall) (s : InitTlsSyms) (start after : KernelData)
    (link : BitVec 64) (tid : Tid) where
  area : KernelData
  tidReturn : KernelData
  areaSpace : Memory.space area = Memory.space c.mem
  tidSpace : Memory.space tidReturn = Memory.space c.mem
  areaLoads : SameUserLoads (tpCallStore start (c.td s) (c.rsp-24) link) area
  tidLoads : SameUserLoads (tpPrepare c s area) tidReturn
  finish : after = tpFinish c s tid tidReturn

variable {c : InitTlsCall} {s : InitTlsSyms} {cm : CodeMap}

private inductive Slot where
  | self | spill | push | flag | detach | tid | locale | robust | links | sysval | rbx
  | ret | sysinfo | link | count | dtv | head | libcSize | libcAlign | libcCount
  | image | len | size | align | offset | defaultStack | copied (i : Nat)
  deriving DecidableEq

private noncomputable def Slot.addr (c : InitTlsCall) (s : InitTlsSyms) : Slot → BitVec 64
  | .self => (c.td s)
  | .spill => c.rsp-24
  | .push => c.rsp-32
  | .flag => s.libc
  | .detach => (c.td s)+56
  | .tid => (c.td s)+48
  | .locale => (c.td s)+168
  | .robust => (c.td s)+136
  | .links => (c.td s)+16
  | .sysval => (c.td s)+32
  | .rbx => c.rsp-8
  | .ret => c.rsp
  | .sysinfo => s.sysinfo
  | .link => (c.td s)+8
  | .count => s.builtinTls
  | .dtv => s.builtinTls+8
  | .head => (s.libc+16)
  | .libcSize => (s.libc+16)+8
  | .libcAlign => (s.libc+16)+16
  | .libcCount => (s.libc+16)+24
  | .image => s.mainTls+8
  | .len => s.mainTls+16
  | .size => s.mainTls+24
  | .align => s.mainTls+32
  | .offset => s.mainTls+40
  | .defaultStack => s.defaultStacksize
  | .copied i => c.td s - c.size s + BitVec.ofNat 64 i

private def Slot.bits : Slot → Nat
  | .spill | .links => 128
  | .flag | .copied _ => 8
  | .detach | .tid | .defaultStack => 32
  | _ => 64

private def Slot.area : Slot → Area
  | .spill | .push | .rbx | .ret | .sysinfo => .stack
  | .flag => .libcFlag
  | .head | .libcSize | .libcAlign | .libcCount => .libcFields
  | .image | .len | .size | .align | .offset => .mainTls
  | .defaultStack => .defaultStack
  | _ => .builtin

private noncomputable def Slot.off (c : InitTlsCall) (s : InitTlsSyms) : Slot → Nat
  | .self => (c.td s).toNat - s.builtinTls.toNat + 0
  | .spill => 56
  | .push => 48
  | .flag => 0
  | .detach => (c.td s).toNat - s.builtinTls.toNat + 56
  | .tid => (c.td s).toNat - s.builtinTls.toNat + 48
  | .locale => (c.td s).toNat - s.builtinTls.toNat + 168
  | .robust => (c.td s).toNat - s.builtinTls.toNat + 136
  | .links => (c.td s).toNat - s.builtinTls.toNat + 16
  | .sysval => (c.td s).toNat - s.builtinTls.toNat + 32
  | .rbx => 72
  | .ret => 0
  | .sysinfo => 0
  | .link => (c.td s).toNat - s.builtinTls.toNat + 8
  | .count => 0
  | .dtv => 8
  | .head => 0
  | .libcSize => 8
  | .libcAlign => 16
  | .libcCount => 24
  | .image => 8
  | .len => 16
  | .size => 24
  | .align => 32
  | .offset => 40
  | .defaultStack => 0
  | .copied i => (c.td s).toNat - (c.size s).toNat - s.builtinTls.toNat + i

private def Slot.Valid (c : InitTlsCall) (s : InitTlsSyms) : Slot → Prop
  | .copied i => i < (c.len s).toNat
  | _ => True

private def Slot.written : Slot → Bool
  | .self | .spill | .push | .flag | .detach | .tid | .locale | .robust | .links | .sysval => true
  | _ => false

private theorem Slot.slice (r : Slot) (ok : InitTlsOk s cm c) (hv : r.Valid c s)
    (nr : r ≠ .ret) (ns : r ≠ .sysinfo) :
    Slice c s r.area (r.addr c s) (r.bits/8) (r.off c s) := by
  cases r with
  | self =>
    simpa only [Slot.area, Slot.addr, Slot.bits, Slot.off, Area.region, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using tdSlice ok 0 8 (by decide)
  | spill => exact stackSlice ok 24 16 (by decide) (by decide)
  | push => exact stackSlice ok 32 8 (by decide) (by decide)
  | flag =>
    simpa only [Slot.area, Slot.addr, Slot.bits, Slot.off, Area.region, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using baseSlice ok .libcFlag 0 1 (by simp [Area.region])
  | detach => exact tdSlice ok 56 4 (by decide)
  | tid => exact tdSlice ok 48 4 (by decide)
  | locale => exact tdSlice ok 168 8 (by decide)
  | robust => exact tdSlice ok 136 8 (by decide)
  | links => exact tdSlice ok 16 16 (by decide)
  | sysval => exact tdSlice ok 32 8 (by decide)
  | rbx => exact stackSlice ok 8 8 (by decide) (by decide)
  | ret => contradiction
  | sysinfo => contradiction
  | link => exact tdSlice ok 8 8 (by decide)
  | count =>
    simpa only [Slot.area, Slot.addr, Slot.bits, Slot.off, Area.region, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using baseSlice ok .builtin 0 8 (by simp [Area.region,builtinTlsSize])
  | dtv => exact baseSlice ok .builtin 8 8 (by simp [Area.region,builtinTlsSize])
  | head =>
    simpa only [Slot.area, Slot.addr, Slot.bits, Slot.off, Area.region, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using baseSlice ok .libcFields 0 8 (by simp [Area.region])
  | libcSize => exact baseSlice ok .libcFields 8 8 (by simp [Area.region])
  | libcAlign => exact baseSlice ok .libcFields 16 8 (by simp [Area.region])
  | libcCount => exact baseSlice ok .libcFields 24 8 (by simp [Area.region])
  | image => exact baseSlice ok .mainTls 8 8 (by simp [Area.region])
  | len => exact baseSlice ok .mainTls 16 8 (by simp [Area.region])
  | size => exact baseSlice ok .mainTls 24 8 (by simp [Area.region])
  | align => exact baseSlice ok .mainTls 32 8 (by simp [Area.region])
  | offset => exact baseSlice ok .mainTls 40 8 (by simp [Area.region])
  | defaultStack =>
    simpa only [Slot.area, Slot.addr, Slot.bits, Slot.off, Area.region, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using baseSlice ok .defaultStack 0 4 (by simp [Area.region])
  | copied i => simpa only [Slot.area, Slot.addr, Slot.bits, Slot.off] using copiedSlice ok i hv

private theorem Slot.rd (r : Slot) (ok : InitTlsOk s cm c) (hv : r.Valid c s) :
    Readable c.mem (r.addr c s) (r.bits/8) := by
  by_cases re : r = .ret
  · subst r; exact ok.ret
  by_cases sy : r = .sysinfo
  · subst r; exact ok.sysinfo
  exact (r.slice ok hv re sy).read ok

private theorem Slot.wr (r : Slot) (ok : InitTlsOk s cm c) (hw : r.written = true) :
    Writable cm c.mem (r.addr c s) (r.bits/8) := by
  apply (r.slice ok ?_ ?_ ?_).write ok
  · cases r <;> first | trivial | contradiction
  · rintro rfl; contradiction
  · rintro rfl; contradiction

private theorem Slot.disjoint (r w : Slot) (ok : InitTlsOk s cm c) (hv : r.Valid c s)
    (hw : w.written = true) (ne : r ≠ w) :
    Apart c.mem (r.addr c s) (r.bits/8) (w.addr c s) (w.bits/8) := by
  have vw : w.Valid c s := by cases w <;> first | trivial | contradiction
  have x := w.slice ok vw (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  by_cases re : r = .ret
  · subst r
    exact x.awayRead ok (r := (c.rsp,8)) (by simp [InitTlsCall.reads])
  by_cases sy : r = .sysinfo
  · subst r
    exact x.awayRead ok (r := (s.sysinfo,8)) (by simp [InitTlsCall.reads])
  apply (r.slice ok hv re sy).apart x ok
  obtain ⟨_,_,left,_,len⟩ := ok.fits
  change _ + 16 + (c.size s).toNat ≤ (c.td s).toNat at left
  cases w <;> first | contradiction | skip
  all_goals cases r <;> first | contradiction | (apply Or.inl; simp [Slot.area]; done) | skip
  all_goals simp only [Slot.off,Slot.bits,Slot.Valid] at * <;> omega

private noncomputable abbrev Slot.load (r : Slot) (c : InitTlsCall) (s : InitTlsSyms)
    (m : KernelData) := memLoad m (r.addr c s) r.bits

private theorem Slot.loadStore (r w : Slot) (ok : InitTlsOk s cm c) (hv : r.Valid c s)
    (hw : w.written = true) (m : KernelData) (space : Memory.space m = Memory.space c.mem)
    (val : BitVec w.bits) :
    r.load c s (memStore m (w.addr c s) val) =
      if r = w then val.setWidth r.bits else r.load c s m := by
  by_cases eq : r = w
  · subst r
    rw [ite_eq_left rfl,BitVec.setWidth_eq]
    apply memLoad_memStore_kernel cm _ _ _ _ _ _
    · cases w <;> simp [Slot.bits]
    · cases w <;> simp [Slot.bits]
    · have writable := w.wr ok hw
      exact ⟨writable.1, Accessible.of_space space writable.2.1,
        fun x hx => Apart.of_space space (writable.2.2 x hx)⟩
  · rw [ite_eq_right eq]
    exact memLoad_memStore_apart_kernel m val (r.rd ok hv).1 (Apart.of_space space (r.disjoint w ok hv hw eq))

private abbrev SlotValues := (r : Slot) → BitVec r.bits

private def updateSlot (vs : SlotValues) (w : Slot) (v : BitVec w.bits) : SlotValues :=
  fun r => if r = w then v.setWidth r.bits else vs r

private structure View (c : InitTlsCall) (s : InitTlsSyms) (m : KernelData) (vs : SlotValues) : Prop where
  space : Memory.space m = Memory.space c.mem
  read : ∀ r, r.Valid c s → r.load c s m = vs r

private theorem View.store {m vs} (h : View c s m vs) (ok : InitTlsOk s cm c) (w : Slot)
    (v : BitVec w.bits) (hw : w.written = true) :
    View c s (memStore m (w.addr c s) v) (updateSlot vs w v) := by
  refine ⟨?_,fun r hv => ?_⟩
  · obtain ⟨_,back⟩ := memStore_kernel_eq m (w.addr c s) v
    rw [back]; exact h.space
  · rw [r.loadStore w ok hv hw m h.space v,h.read r hv]; rfl

private theorem View.kept {a b vs} (h : View c s a vs) (ok : InitTlsOk s cm c)
    (space : Memory.space b = Memory.space c.mem) (eq : SameUserLoads a b) : View c s b vs :=
  ⟨space, fun r hr => (eq _ _ (r.rd ok hr).1).trans (h.read r hr)⟩

structure TpReadback (c : InitTlsCall) (s : InitTlsSyms) (after : KernelData) (tid : Tid) : Prop where
  rbx : memLoad after (c.rsp-8) 64 = c.args[3].get 64
  ret : memLoad after c.rsp 64 = memLoad c.mem c.rsp 64
  tidWord : memLoad after (c.td s+48) 32 = BitVec.ofNat 32 tid.val
  returned : ∀ {o : Output Value KernelData Reg.count} {effects : Prop}, o.store = after →
    o.values[53] = ⟨64,c.td s⟩ → o.values[4] = ⟨64,c.rsp+8⟩ →
    RegistersPreserved calleeSavedButFs c.args o.values →
    o.tag = some ⟨64,memLoad c.mem c.rsp 64⟩ → effects →
    c.ReturnedAt s s.builtinTls o effects

set_option maxHeartbeats 1400000 in
theorem tpReadback {start after v link tid} (ok : InitTlsOk s cm c)
    (ready : InitTlsAfterCopy c s v start) (chain : TpStores c s start after link tid) :
    TpReadback c s after tid := by
  let td := c.td s
  have init : View c s start (fun r => r.load c s start) :=
    ⟨ready.frame.bytes.1,fun _ _ => rfl⟩
  have v₁ := init.store ok .self td rfl
  have v₂ := v₁.store ok .spill (td ++ td) rfl
  have v₃ := v₂.store ok .push link rfl
  have push : c.rsp-24-8 = c.rsp-32 := by bv_omega
  have areaLoads := chain.areaLoads
  simp only [tpCallStore,push] at areaLoads
  have v₄ := v₃.kept ok chain.areaSpace areaLoads
  have v₅ := v₄.store ok .flag 1 rfl
  have v₆ := v₅.store ok .detach 2 rfl
  have v₇ := v₆.kept ok chain.tidSpace chain.tidLoads
  have v₈ := v₇.store ok .tid (BitVec.ofNat 32 tid.val) rfl
  have v₉ := v₈.store ok .locale (show BitVec 64 from s.libc+56) rfl
  have v₁₀ := v₉.store ok .robust (show BitVec 64 from td+136) rfl
  let a := memStore chain.tidReturn (td+48) (BitVec.ofNat 32 tid.val)
  let d := memStore (memStore a (td+168) (s.libc+56)) (td+136) (td+136)
  have vector : memLoad a (c.rsp-24) 128 = td ++ td := v₈.read .spill trivial
  have sysinfo : memLoad d s.sysinfo 64 = memLoad start s.sysinfo 64 := v₁₀.read .sysinfo trivial
  have v₁₁ := v₁₀.store ok .links (memLoad a (c.rsp-24) 128) rfl
  have v₁₂ := v₁₁.store ok .sysval (memLoad d s.sysinfo 64) rfl
  rw [chain.finish]
  have both : memLoad (tpFinish c s tid chain.tidReturn) (td+16) 128 = td ++ td :=
    (v₁₂.read .links trivial).trans vector
  have each (i : Nat) (hi : i = 0 ∨ i = 64) :
      memLoad (tpFinish c s tid chain.tidReturn) (td + 16 + BitVec.ofNat 64 (i/8)) 64 = td := by
    rcases hi with rfl | rfl <;>
      rw [← extractLsb'_memLoad (n := 128) _ _ _ _ (by decide) (by decide) (by decide), both] <;>
      first | exact BitVec.extractLsb'_append_eq_right | exact BitVec.extractLsb'_append_eq_left
  refine ⟨(v₁₂.read .rbx trivial).trans ready.rbx, (v₁₂.read .ret trivial).trans ready.ret,
    v₁₂.read .tid trivial, ?_⟩
  intro o effects store fs sp saves tag post
  refine ⟨fs,sp,saves,tag,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,post⟩
  all_goals rw [store]
  · exact v₁₂.read .self trivial
  · exact (v₁₂.read .link trivial).trans ready.link
  · change memLoad _ (td+16) 64 = td
    have first := each 0 (.inl rfl)
    change memLoad _ ((td+16)+(0 : BitVec 64)) 64 = td at first
    rw [show (td+16)+(0 : BitVec 64) = td+16 by bv_omega] at first
    exact first
  · change memLoad _ (td+24) 64 = td
    simpa only [show (BitVec.ofNat 64 (64/8)) = 8 from rfl, BitVec.add_assoc,
      show (16:BitVec 64)+8=24 from rfl] using each 64 (.inr rfl)
  · exact (v₁₂.read .sysval trivial).trans (sysinfo.trans ready.sysinfo)
  · exact v₁₂.read .detach trivial
  · exact v₁₂.read .robust trivial
  · exact v₁₂.read .locale trivial
  · exact (v₁₂.read .count trivial).trans ready.count
  · exact v₁₂.read .flag trivial
  · exact (v₁₂.read .head trivial).trans ready.head
  · have h := v₁₂.read .libcSize trivial
    change memLoad _ ((s.libc+16)+8) 64 = memLoad start ((s.libc+16)+8) 64 at h
    rw [BitVec.add_assoc] at h; exact h.trans ready.libcSize
  · have h := v₁₂.read .libcAlign trivial
    change memLoad _ ((s.libc+16)+16) 64 = memLoad start ((s.libc+16)+16) 64 at h
    rw [BitVec.add_assoc] at h; exact h.trans ready.libcAlign
  · have h := v₁₂.read .libcCount trivial
    change memLoad _ ((s.libc+16)+24) 64 = memLoad start ((s.libc+16)+24) 64 at h
    rw [BitVec.add_assoc] at h; exact h.trans ready.libcCount
  · exact (v₁₂.read .image trivial).trans ready.image
  · exact (v₁₂.read .len trivial).trans ready.len
  · exact (v₁₂.read .size trivial).trans ready.size
  · exact (v₁₂.read .align trivial).trans ready.align
  · exact (v₁₂.read .offset trivial).trans ready.offset
  · exact (v₁₂.read .defaultStack trivial).trans ready.defaultStack
  · intro mod
    obtain ⟨dtv,bytes⟩ := ready.copied mod
    exact ⟨(v₁₂.read .dtv trivial).trans dtv, fun i hi => (v₁₂.read (.copied i) hi).trans (bytes i hi)⟩

end Readback

section Spatial

private theorem areaLoads {m k : KernelData} {tid} (h : CallsKeptApart m k tid id [])
    (p : BitVec 64) (n : Nat) (low : p.toNat + n/8 ≤ Memory.userLimit) :
    memLoad k p n = memLoad m p n := by
  apply memLoad_congr
  intro i hi
  let a := p.toNat+i
  let q := a/8*8
  have bound : a < 2^47 := by change p.toNat+n/8 ≤ 2^47 at low; dsimp [a]; omega
  have small : q + 8 ≤ 2^47 := by dsimp [q]; omega
  have qlow : (BitVec.ofNat 64 q).toNat + 8 ≤ Memory.userLimit := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact small
  have w := h.2 _ qlow (by simp)
  have addr : BitVec.ofNat 64 q + BitVec.ofNat 64 (a%8) = p + BitVec.ofNat 64 i := by
    rw [← BitVec.ofNat_add, show q+a%8 = a by dsimp [q]; omega]
    simp only [a, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← addr]
  exact memByte_of_memLoad_eq w (a%8) (by change a%8 < 8; omega)

variable {c : InitTlsCall} {s : InitTlsSyms} {cm : CodeMap}

private theorem narrowedApart {g p n off} (sl : Slice c s g p n off) (ok : InitTlsOk s cm c)
    {a : BitVec 64} (h : ∀ w ∈ c.writes s, Apart c.mem a 8 w.1 w.2) : Apart c.mem a 8 p n := by
  exact (h _ (g.mem c s)).sub (ok.written _ (g.mem c s)).1.1
    (by rw [sl.loc]; omega) (by rw [sl.loc]; have := sl.fit; omega)

private theorem pureStore {g p n off m} (val : BitVec n) (sl : Slice c s g p (n/8) off)
    (ok : InitTlsOk s cm c) (frame : KeptApart.AfterTimers c.mem m (c.writes s)) :
    KeptApart.AfterTimers c.mem (memStore m p val) (c.writes s) := by
  obtain ⟨b, frame, times⟩ := frame
  refine ⟨memStore b p val, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨back,eq⟩ := memStore_kernel_eq b p val
    obtain ⟨bback,beq⟩ := frame.1
    exact ⟨back, by rw [eq, beq]⟩
  · intro a low apart
    rw [memLoad_memStore_apart_kernel b val low (Apart.of_space frame.space (narrowedApart sl ok apart))]
    exact frame.2 a low apart
  · apply times.mapKernel (fun k => memStore k p val)
    · intro k; obtain ⟨_,eq⟩ := memStore_kernel_eq k p val; rw [eq]
    · intro k f st dl tm; exact ⟨tm, memStore_expiredKernel ..⟩

private theorem callStore {g p n off m tid update} (val : BitVec n) (sl : Slice c s g p (n/8) off)
    (ok : InitTlsOk s cm c) (view : Memory.space m = Memory.space c.mem)
    (frame : CallsKeptApart c.mem m tid update (c.writes s)) :
    CallsKeptApart c.mem (memStore m p val) tid update (c.writes s) := by
  obtain ⟨⟨task, phase, k, found, hist, eq⟩, bytes⟩ := frame
  refine ⟨⟨task, phase, k, found, hist, ?_⟩, fun a low apart =>
    (memLoad_memStore_apart_kernel m val low (Apart.of_space view (narrowedApart sl ok apart))).trans
      (bytes a low apart)⟩
  obtain ⟨back, writes⟩ := memStore_kernel_eq m p val
  rw [writes,eq]

end Spatial

section Finish

private theorem readView {a b : KernelData} {p n} (view : Memory.space b = Memory.space a)
    (r : Readable a p n) : Readable b p n := ⟨r.1, Accessible.of_space view r.2⟩

private theorem writeView {a b : KernelData} {cm p n} (view : Memory.space b = Memory.space a)
    (r : Writable cm a p n) : Writable cm b p n :=
  ⟨r.1, Accessible.of_space view r.2.1, fun x hx => Apart.of_space view (r.2.2 x hx)⟩

private theorem alignedSp {s cm c} (ok : InitTlsOk s cm c) :
    (c.rsp-24).toNat % 16 = 0 := by
  have bound := ((stackSlice ok 80 80 (by decide) (by decide)).read ok).1
  have aligned := ok.aligned
  have low := ok.ret.1
  change (c.rsp-80).toNat + 80 ≤ 2^47 at bound
  change c.rsp.toNat + 8 ≤ 2^47 at low
  bv_omega

set_option maxRecDepth 2048 in
private theorem finishEval {img : Image KernelData} {π : Placement} {c : InitTlsCall}
    (placed : code.Placed π img.code) (ok : InitTlsOk (InitTlsSyms.of π) img.code c)
    {v : Values Value Reg.count} {m : KernelData} {tid : Tid}
    (view : Memory.space m = Memory.space c.mem)
    (rax : v[0] = ⟨64, BitVec.ofNat 64 tid.val⟩)
    (rbx : v[3].get 64 = c.td (InitTlsSyms.of π))
    (rsp : v[4].get 64 = c.rsp-24)
    (fs : v[53] = ⟨64,c.td (InitTlsSyms.of π)⟩)
    (saved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args v)
    (bx : memLoad (tpFinish c (InitTlsSyms.of π) tid m) (c.rsp-8) 64 = c.args[3].get 64)
    (tag : memLoad (tpFinish c (InitTlsSyms.of π) tid m) c.rsp 64 = memLoad c.mem c.rsp 64) :
    ∃ o, (b28 π).eval (dialect img.code) v m = .returned o ∧
      o.store = tpFinish c (InitTlsSyms.of π) tid m ∧ o.values[53] = ⟨64,c.td (InitTlsSyms.of π)⟩ ∧
      o.values[4] = ⟨64,c.rsp+8⟩ ∧ RegistersPreserved calleeSavedButFs c.args o.values ∧
      o.tag = some ⟨64,memLoad c.mem c.rsp 64⟩ := by
  let s := InitTlsSyms.of π
  have locale : π.pc code 97 + 7 + (π.rel32 code 19).signExtend 64 = s.libc + 56 :=
    placed.pcrel_eq_sym_add (r := 19) (rl := ⟨0x1a1,.pc32,"__libc",52⟩) rfl (.inl rfl) (by decide +kernel)
  have si : π.pc code 102 + 7 + (π.rel32 code 20).signExtend 64 = s.sysinfo :=
    placed.pcrel_eq_sym (r := 20) (rl := ⟨0x1c2,.pc32,"__sysinfo",-4⟩) rfl (.inl rfl) (by decide +kernel)
  have r16 : c.rsp-24+16 = c.rsp-8 := by bv_omega
  have r24 : c.rsp-24+24 = c.rsp := by bv_omega
  have r32 : c.rsp-24+32 = c.rsp+8 := by bv_omega
  have trunc : (v[0].get 64).setWidth 32 = BitVec.ofNat 32 tid.val := by
    rw [rax]; simp
  rw [b28_eval, locale, si, rbx, rsp, trunc]
  dsimp only
  rw [r16,r24,r32]
  have W (off n : Nat) (h : off+n ≤ 176) {m' : KernelData} (vv : Memory.space m' = Memory.space c.mem) :
      Writable img.code m' (c.td s + BitVec.ofNat 64 off) n := writeView vv ((tdSlice ok off n h).write ok)
  have low : (memLoad (tpFinish c s tid m) c.rsp 64).toNat < Memory.userLimit := by
    rw [tag]; exact ok.retLow
  refine ⟨?_, ?eval, ?rest⟩
  case eval =>
    iterate 9 apply Eq.trans (ite_eq_left ?_)
    all_goals try rfl
    all_goals first
      | exact W 48 4 (by decide) view
      | exact W 168 8 (by decide) (by simpa only [space_memStore] using view)
      | exact W 136 8 (by decide) (by simpa only [space_memStore] using view)
      | exact W 16 16 (by decide) (by simpa only [space_memStore] using view)
      | exact W 32 8 (by decide) (by simpa only [space_memStore] using view)
      | exact readView (by simpa only [space_memStore] using view) ok.sysinfo
      | exact readView (by simpa only [space_memStore] using view)
          ((stackSlice ok 8 8 (by decide) (by decide)).read ok)
      | exact ⟨readView (by simpa only [space_memStore] using view) ok.ret, low⟩
      | exact ⟨readView (by simpa only [space_memStore] using view)
          ((stackSlice ok 24 16 (by decide) (by decide)).read ok), alignedSp ok⟩
  refine ⟨rfl, fs, rfl, ?_, congrArg (fun x : BitVec 64 => some (⟨64,x⟩ : Value)) tag⟩
  intro i hi
  rcases List.mem_cons.mp (show i ∈ 3 :: [5,12,13,14,15,22,39,50,51] from hi) with rfl | hi
  · change (⟨64, memLoad (tpFinish c s tid m) (c.rsp-8) 64⟩ : Value) = _
    rw [bx]; exact (ok.wide 3 (by decide)).symm
  · refine Eq.trans ?_ (saved i hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h|h|h|h|h|h|h|h|h <;> subst i <;> rfl

end Finish

section Kernel

variable {img : Image KernelData} {π : Placement} {K : Knows} {L : Lifting img K}
  {tid : Tid} {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
  {Q : List α → Thread KernelData → Prop} {stack : List (Frame KernelData)} {b : Nat}

theorem tidSegment (entry : img.entry "__init_tls" = some ⟨fn, π⟩)
    {m : KernelData} {v : Values Value Reg.count} {lock : BitVec 64}
    (ready : CallsReady m) (tidBound : tid.val ≤ pidMaxLimit)
    (num : callNumber v = SetTidAddress.number)
    (arg : (callArguments v).arg1 = lock)
    (tail : ∀ (pending : KernelState) (before set last : KernelData) (scope : Values Value Reg.count),
      VM.TimersExpired m before → PhaseChanged before pending.external tid →
      ClearChildTidSet pending.external set tid lock → PhaseChanged set last tid →
      MadeCall pending SetTidAddress.number (fun a => a.arg1 = lock) →
      scope[0] = ⟨64, BitVec.ofNat 64 tid.val⟩ → RegistersPreserved (4 :: calleeSaved) v scope →
      CallsSegment L tid obs Q b (acc ++ obs pending (.reply []))
        ⟨"__init_tls", 28, 0, ⟨scope, b28 π, last⟩, stack⟩) :
    CallsSegment L tid obs Q (b + 2) acc ⟨"__init_tls", 27, 0, ⟨v, b27 π, m⟩, stack⟩ := by
  have hf := Image.func_of_entry entry
  have site : SysCall img "__init_tls" (ir π) 27 28 := by
    refine ⟨hf, ⟨rfl, _, rfl, rfl⟩, _, Image.blockAddr_of_entry entry 27, ?_⟩
    rw [Image.blockAddr_of_entry entry 28]
    change some (π.base + 0x19b) = some ((π.base + 0x199) + 2)
    rw [BitVec.add_assoc]
    rfl
  let Raw := fun raw => callNumber raw = SetTidAddress.number ∧ (callArguments raw).arg1 = lock ∧
    RegistersPreserved (4 :: calleeSaved) v raw
  apply CallsInvariant.inlineSyscall site Raw
  · intro k _
    refine ⟨?_, ?shape, ?step⟩
    case step =>
      change (⟨"__init_tls", 27, 0, ⟨v, b27 π, k⟩, stack⟩ : Thread KernelData).step img = _
      rw [Thread.step_last (t := (⟨"__init_tls", 27, 0, ⟨v, b27 π, k⟩, stack⟩ : Thread KernelData))
        hf (by change ¬ 1 < 1; decide)]
      change Thread.transfer img _ _ _ ((b27 π).eval _ v k) = _
      rw [b27_eval]
      rfl
    case shape =>
      refine ⟨num, arg, ?_⟩
      change RegistersPreserved [4,3,5,12,13,14,15,22,39,50,51,53] v _
      program_keep <;> subst_vars <;> rfl
  · rintro raw ⟨number, argument, saved⟩ y regs k atCall
    have hn := atCall.number.trans number
    have ha : (callArguments regs).arg1 = lock :=
      (congrArg (Value.get 64) (atCall.live 7 (by decide) (by change Live (live 27) 7; decide))).trans argument
    have hr := CallsReady.expiryKeeps.along atCall.ready ready
    have hq := atCall.phase.currentQuiet hr.quiet
    have hk := atCall.phase.noKvm hr.kvm
    have handler (p) : ¬HandlerAt y.machine.external tid p :=
      fun h => hr.noHandler tid p (atCall.phase.handlerAt.mp h)
    have every := atCall.pending.reply_setTidAddress_every atCall.agrees hq hn hk tidBound hf
      (body := b28 π) rfl (Image.blockAddr_of_entry entry 28) (handler _)
    obtain ⟨set, scope, z, changeTid, abi, ret⟩ :=
      atCall.pending.reply_setTidAddress atCall.agrees hq hn hk.allKvmReferenced tidBound hf
        (body := b28 π) rfl (Image.blockAddr_of_entry entry 28) (handler _)
    have reject (ans) (hne : ans ≠ []) : (linuxUserVM img K).step y (.reply ans) = .reject :=
      (every ans).resolve_right fun h => hne h.1
    refine ⟨⟨⟨[], z, ret.step⟩, ?_⟩, ?_⟩
    · intro ans
      by_cases h : ans = []
      · subst ans
        have alone : OnlyTask {y.machine with external := set} tid := changeTid.onlyTask atCall.alone
        have count := congrArg armedCount changeTid.eq_tasks
        have processes := congrArg KernelData.processes changeTid.eq_tasks
        refine .inr ⟨_, _, ret.step, ret.running, ret.store.onlyTask alone,
          Nat.le_of_eq (ret.store.armedCount.trans count), ?_⟩
        exact ret.store.processes.trans processes
      · exact .inl (reject ans h)
    · intro ans z' u hstep hrun
      obtain rfl : ans = [] := by
        by_cases eq : ans = []
        · exact eq
        · rw [reject ans eq] at hstep
          contradiction
      rw [ret.step] at hstep
      cases hstep
      rw [← ret.running.thread_eq hrun]
      rw [ha] at changeTid
      refine tail y.machine k set z.machine.external scope atCall.ready atCall.phase changeTid ret.store
        ?_ abi.1 ?_
      · obtain ⟨t, ref, found, nr, args⟩ := atCall.pending.madeCall
        exact ⟨t, ref, found, nr.trans hn, by rw [args]; exact ha⟩
      · intro i hi
        have facts : ∀ i : Fin Reg.count, i ∈ 4 :: calleeSaved →
            Live (live 27) i.val ∧ i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 11 := by decide +kernel
        obtain ⟨hlive, h0, h1, h11⟩ := facts i hi
        exact (abi.2 _ i.isLt h0 h1 h11).trans ((atCall.live _ i.isLt hlive).trans (saved i hi))

end Kernel

section History

private theorem timersTrans {a b c} (h : VM.TimersExpired a b) (h' : VM.TimersExpired b c) :
    VM.TimersExpired a c := by
  induction h with
  | refl => exact h'
  | expire tm found target armed rest ih => exact .expire tm found target armed (ih h')

private theorem timersOver {a b : KernelData} (h : VM.TimersExpired a b) (d : KernelData) :
    VM.TimersExpired {a with tasks := d.tasks, backing := d.backing}
      {b with tasks := d.tasks, backing := d.backing} :=
  h.mapKernel (fun k => {k with tasks := d.tasks, backing := d.backing}) (fun _ => rfl)
    (fun _ _ _ _ tm => ⟨tm, rfl⟩)

private def TimesApart (a b : KernelData) : Prop :=
  VM.TimersExpired a {b with tasks := a.tasks, backing := a.backing}

private theorem TimesApart.trans {a b c : KernelData} (ab : TimesApart a b)
    (bc : TimesApart b c) : TimesApart a c :=
  timersTrans ab (timersOver bc a)

private theorem callsTimes {a b : KernelData} {tid update w}
    (h : CallsKeptApart a b tid update w) : TimesApart a b := by
  obtain ⟨⟨task, ph, k, _, times, back⟩, _⟩ := h
  change VM.TimersExpired a {b with tasks := a.tasks, backing := a.backing}
  rw [back]
  exact timersOver times a

private theorem callsOfTimes {a b : KernelData} {tid : Tid} {update : Task → Task}
    {task : Task} {ph : Task.Phase} {w : List Range}
    (before : a.task? tid = some task) (times : TimesApart a b)
    (after : b.tasks = (a.setTask tid {update task with phase := ph}).tasks)
    (loads : ∀ p : BitVec 64, p.toNat + 8 ≤ Memory.userLimit →
      (∀ r ∈ w, Apart a p 8 r.1 r.2) → memLoad b p 64 = memLoad a p 64) :
    CallsKeptApart a b tid update w := by
  let start := a.setTask tid {update task with phase := ph}
  refine ⟨⟨task, ph, _, before, timersOver times start, ?_⟩, loads⟩
  change b = {b with tasks := start.tasks}
  rw [← after]

theorem afterArea {a b c : KernelData} {w tid}
    (frame : KeptApart.AfterTimers a b w) (area : CallsKeptApart b c tid id []) :
    CallsKeptApart a c tid id w := by
  have bytes := frame.bytes
  obtain ⟨mid, ⟨⟨bk, rfl⟩, _⟩, times⟩ := frame
  have same := (TimersExpired.memory times).2.2.2
  have history : TimesApart a b := timersOver times a
  have joined := history.trans (callsTimes area)
  obtain ⟨⟨task, ph, k, found, late, back⟩, loads⟩ := area
  have actual : a.task? tid = some task :=
    (congrArg (fun tbl => tbl.get? tid) same).symm.trans found
  apply callsOfTimes (ph := ph) actual joined
  · have eq := (congrArg KernelData.tasks back).trans (TimersExpired.memory late).2.2.2
    exact eq.trans (congrArg (fun tbl => tbl.insert tid {task with phase := ph}) same)
  · exact fun p low apart => (loads p low (by simp)).trans (bytes.2 p low apart)

theorem afterAreaReady {a c : KernelData} {w tid} (frame : CallsKeptApart a c tid id w)
    (ready : CallsReady a) (cur : a.current = some tid) :
    CallsReady c ∧ c.current = some tid ∧ Memory.space c = Memory.space a := by
  obtain ⟨⟨task, ph, k, found, times, back⟩, _⟩ := frame
  let start := a.setTask tid {task with phase := ph}
  have r : CallsReady start := by
    refine ⟨CurrentQuiet.setTask cur ((ready.quiet.task cur found).withPhase ph),
      ⟨ready.kvm.files, ready.kvm.vms⟩, ?_⟩
    intro t p
    intro h
    apply ready.noHandler t p
    refine (HandlerAt.congr (k := start) (k₀ := a) ?_ rfl).mp h
    change ((a.setTask tid {task with phase := ph}).task? t).map Task.process = _
    rw [task?_setTask]
    split
    · rename_i eq
      subst t
      rw [found]
      rfl
    · rfl
  have r' := CallsReady.expiryKeeps.along times r
  have eq := TimersExpired.memory times
  rw [back]
  exact ⟨r'.withBacking, eq.2.2.1.trans cur,
    congrArg (fun z => z.getD {}) (eq.1.trans (currentSpace_setTask a tid task _ cur found rfl))⟩

private theorem tidUpdate {before pending set last : KernelData} {tid address}
    (call : PhaseChanged before pending tid) (reg : ClearChildTidSet pending set tid address)
    (resume : PhaseChanged set last tid) :
    ∃ task ph, before.task? tid = some task ∧
      last = before.setTask tid {task with phase := ph, clearChildTid := address} := by
  obtain ⟨task, ph, found, _, _, rfl⟩ := call
  obtain ⟨task', atPending, rfl⟩ := reg
  rw [task?_setTask, ite_eq_left rfl] at atPending
  cases atPending
  obtain ⟨task', ph', atResume, _, _, rfl⟩ := resume
  rw [task?_setTask, ite_eq_left rfl] at atResume
  cases atResume
  exact ⟨task, ph', found, by rw [setTask_setTask_of_present found, setTask_setTask_of_present found]⟩

theorem afterTid {a m before pending set last : KernelData} {tid w address}
    (frame : CallsKeptApart a m tid id w) (cur : m.current = some tid)
    (times : VM.TimersExpired m before) (call : PhaseChanged before pending tid)
    (reg : ClearChildTidSet pending set tid address) (resume : PhaseChanged set last tid) :
    CallsKeptApart a last tid (fun task => {task with clearChildTid := address}) w ∧
      Memory.space last = Memory.space m ∧ ∀ p n, memLoad last p n = memLoad m p n := by
  obtain ⟨currentTask, ph, found, rfl⟩ := tidUpdate call reg resume
  have timed := TimersExpired.memory times
  let final := {currentTask with phase := ph, clearChildTid := address}
  have sp := (currentSpace_setTask before tid currentTask final (timed.2.2.1.trans cur) found rfl).trans timed.1
  have loads (p : BitVec 64) (n : Nat) :
      memLoad (before.setTask tid final) p n = memLoad m p n :=
    memLoad_of_memory sp timed.2.1 p n
  refine ⟨?_, congrArg (fun q => q.getD {}) sp, loads⟩
  have joined := (callsTimes frame).trans (c := before) (timersOver times m)
  obtain ⟨⟨orig, prev, k, origFound, firstTimes, back⟩, kept⟩ := frame
  have tasks : before.tasks = (a.setTask tid {orig with phase := prev}).tasks :=
    timed.2.2.2.trans ((congrArg KernelData.tasks back).trans (TimersExpired.memory firstTimes).2.2.2)
  have sameTask := (congrArg (fun tbl => tbl.get? tid) tasks).symm.trans found
  change (a.setTask tid {orig with phase := prev}).task? tid = some currentTask at sameTask
  rw [task?_setTask, ite_eq_left rfl] at sameTask
  cases sameTask
  apply callsOfTimes (ph := ph) origFound
  · exact joined
  · change before.tasks.insert tid _ = _
    rw [tasks]
    exact congrArg KernelData.tasks (setTask_setTask_of_present origFound _ _)
  · exact fun p low sep => (loads p 64).trans (kept p low sep)

end History

section Area

private structure AreaPre (img : Image KernelData) (π : Placement) (s : InitTlsSyms) (c : InitTlsCall)
    (m : KernelData) (tid : Tid) : Prop where
  self : Writable img.code m (c.td s) 8
  vector : Writable img.code (memStore m (c.td s) (c.td s)) (c.rsp-24) 16
  alignment : (c.rsp-24).toNat % 16 = 0
  push : Writable img.code (memStore (memStore m (c.td s) (c.td s)) (c.rsp-24) (c.td s ++ c.td s))
    (c.rsp-24-8) 8
  ready : CallsReady (tpCallStore m (c.td s) (c.rsp-24) (π.pc code 88))
  current : (tpCallStore m (c.td s) (c.rsp-24) (π.pc code 88)).current = some tid
  read : Readable (tpCallStore m (c.td s) (c.rsp-24) (π.pc code 88)) (c.rsp-24-8) 8
  word : memLoad (tpCallStore m (c.td s) (c.rsp-24) (π.pc code 88)) (c.rsp-24-8) 64 = π.pc code 88
  low : (π.pc code 88).toNat < Memory.userLimit
  frame : KeptApart.AfterTimers c.mem (tpCallStore m (c.td s) (c.rsp-24) (π.pc code 88)) (c.writes s)

private theorem preArea {img : Image KernelData} {π : Placement} {s c v m tid}
    (placed : code.Placed π img.code) (ok : InitTlsOk s img.code c)
    (after : InitTlsAfterCopy c s v m) (cur : c.mem.current = some tid) : AreaPre img π s c m tid := by
  have td := tdSlice ok 0 8 (by decide)
  simp only [BitVec.add_zero] at td
  have sp := stackSlice ok 24 16 (by decide) (by decide)
  have call := stackSlice ok 32 8 (by decide) (by decide)
  have shift : c.rsp - 24 - 8 = c.rsp - 32 := by rw [BitVec.sub_sub]; rfl
  change Slice c s .stack (c.rsp-32) 8 48 at call
  rw [← shift] at call
  have f1 := pureStore (c.td s) td ok after.frame
  have f2 := pureStore (c.td s ++ c.td s) sp ok f1
  have f3 := pureStore (π.pc code 88) call ok f2
  have pushed := writeView f2.bytes.1 (call.write ok)
  obtain ⟨byte, inCode⟩ := placed.byte_mem (i := code.offsets.get 88) (by decide +kernel)
  refine ⟨writeView after.frame.bytes.1 (td.write ok), writeView f1.bytes.1 (sp.write ok),
    alignedSp ok, pushed, f3.ready ok.ready, ?_, readView f3.bytes.1 (call.read ok),
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ pushed, ok.codeLow _ inCode, f3⟩
  obtain ⟨_, ⟨⟨_, rfl⟩, _⟩, times⟩ := f3
  exact (TimersExpired.memory times).2.2.1.trans cur

end Area

section Post

private theorem prepareFrame {c : InitTlsCall} {s : InitTlsSyms} {cm m tid}
    (ok : InitTlsOk s cm c) (view : Memory.space m = Memory.space c.mem)
    (fr : CallsKeptApart c.mem m tid id (c.writes s)) :
    CallsKeptApart c.mem (tpPrepare c s m) tid id (c.writes s) := by
  have x := baseSlice ok .libcFlag 0 1 (by change 0+1 ≤ 1; decide)
  change Slice c s .libcFlag (s.libc + 0) 1 0 at x
  rw [show s.libc + 0 = s.libc from BitVec.add_zero _] at x
  exact callStore _ (tdSlice ok 56 4 (by decide)) ok (by simpa only [space_memStore] using view)
    (callStore (1 : BitVec 8) x ok view fr)

private theorem finishFrame {c : InitTlsCall} {s : InitTlsSyms} {cm m tid update}
    (ok : InitTlsOk s cm c) (view : Memory.space m = Memory.space c.mem)
    (fr : CallsKeptApart c.mem m tid update (c.writes s)) :
    CallsKeptApart c.mem (tpFinish c s tid m) tid update (c.writes s) := by
  apply callStore _ (tdSlice ok 32 8 (by decide)) ok (by simpa only [space_memStore] using view)
  apply callStore _ (tdSlice ok 16 16 (by decide)) ok (by simpa only [space_memStore] using view)
  apply callStore _ (tdSlice ok 136 8 (by decide)) ok (by simpa only [space_memStore] using view)
  apply callStore _ (tdSlice ok 168 8 (by decide)) ok (by simpa only [space_memStore] using view)
  exact callStore _ (tdSlice ok 48 4 (by decide)) ok view fr

private theorem postKept {s cm c rs} (o : Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (initTlsSpec s cm).post c {o with store := k} rs) := by
  rintro k file opened st dl tm hf ht hd ⟨fs,sp,regs,tag,self,link,prev,next,sys,detach,
    robust,locale,count,flag,head,size,align,cnt,im,len,ms,ma,off,stk,copied,⟨tid,cur,fr,word⟩,calls⟩
  exact ⟨fs,sp,regs,tag,self,link,prev,next,sys,detach,robust,locale,count,flag,head,size,align,
    cnt,im,len,ms,ma,off,stk,copied,⟨tid,cur,CallsKeptApart.expiredKernel fr _ _ _ _ _ hf ht hd,word⟩,calls⟩

private theorem returnSegment {img : Image KernelData} {π : Placement} {K : Knows} {L : Lifting img K}
    {s : InitTlsSyms} {c : InitTlsCall} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {rs v m stack} {o : Output Value KernelData Reg.count}
    (hf : img.func "__init_tls" = some (ir π)) (eval : (b28 π).eval (dialect img.code) v m = .returned o)
    (post : (initTlsSpec s img.code).post c o rs) :
    CallsSegment L tid obs (CallsEnd img (initTlsSpec s img.code) c stack tid obs acc) 32
      (acc ++ callsObserved obs rs) (tpBlock 28 (b28 π) v m stack) := by
  let base := tpBlock 28 (b28 π) v m []
  have block : base.blockStep img = .done o := by
    rw [Thread.blockStep_enter hf, eval]; rfl
  obtain ⟨n,u,bound,path,name,stackEq,done⟩ := before_transfer base hf
  have h := done.trans block
  have found : img.func u.fn = some (ir π) := name ▸ hf
  have last : ¬u.index+1 < ((ir π).counts u.label).length := by
    intro inside
    rw [Thread.step_inside found inside] at h
    split at h <;> contradiction
  rw [Thread.step_last found last] at h
  have hout := (Thread.transfer_eq_done h).2
  have loc (hi : ExpiryLocalImage img) : ExpiryLocal img.code base.cursor.body := hi _ _ 28 _ hf rfl
  have tail := segment_returned (L := L) (tid := tid) (s := stack) (S := initTlsSpec s img.code)
    (c := c) (obs := obs) (acc := acc) (u := u.withStack (u.stack ++ stack)) found last
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by simp only [Thread.withStack_stack,stackEq,base,List.nil_append]) hout post postKept
  change n ≤ 12 at bound
  exact (CallsInvariant.steps (t := base.withStack (base.stack ++ stack)) loc (path.append stack) tail).mono (by omega)

end Post

section Tail

private theorem finishSegment {img : Image KernelData} {π : Placement} {K : Knows} {L : Lifting img K}
    {tid : Tid} {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {c : InitTlsCall} {v m heap before set last scope stack} {arch pending : KernelState}
    (hf : img.func "__init_tls" = some (ir π)) (placed : code.Placed π img.code)
    (cur : c.mem.current = some tid) (ok : InitTlsOk (InitTlsSyms.of π) img.code c)
    (copied : InitTlsAfterCopy c (InitTlsSyms.of π) v m)
    (area : CallsKeptApart (tpCallStore m (c.td (InitTlsSyms.of π)) (c.rsp-24) (π.pc code 88))
      heap tid id [])
    (times : VM.TimersExpired (tpPrepare c (InitTlsSyms.of π) heap) before)
    (call : PhaseChanged before pending.external tid)
    (reg : ClearChildTidSet pending.external set tid (π.sym "__thread_list_lock"))
    (resume : PhaseChanged set last tid)
    (madeArea : MadeCall arch ArchPrctl.number (fun a => a.arg1 = 0x1002 ∧ a.arg2 = c.td (InitTlsSyms.of π)))
    (madeTid : MadeCall pending SetTidAddress.number (fun a => a.arg1 = π.sym "__thread_list_lock"))
    (rax : scope[0] = ⟨64, BitVec.ofNat 64 tid.val⟩) (rbx : scope[3].get 64 = c.td (InitTlsSyms.of π))
    (rsp : scope[4].get 64 = c.rsp-24) (fs : scope[53] = ⟨64,c.td (InitTlsSyms.of π)⟩)
    (saved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args scope) :
    CallsSegment L tid obs (CallsEnd img (initTlsSpec (InitTlsSyms.of π) img.code) c stack tid obs acc)
      32 ((acc ++ obs arch (.reply [])) ++ obs pending (.reply [])) (tpBlock 28 (b28 π) scope last stack) := by
  let s := InitTlsSyms.of π
  let final := tpFinish c s tid last
  have areaFrame := afterArea (preArea placed ok copied cur).frame area
  obtain ⟨_, _, view⟩ := afterAreaReady areaFrame ok.ready cur
  have prepared := prepareFrame ok view areaFrame
  obtain ⟨_, prepCur, prepView⟩ := afterAreaReady prepared ok.ready cur
  obtain ⟨clearFrame, space, loads⟩ := afterTid prepared prepCur times call reg resume
  have lastSpace := space.trans prepView
  have chain : TpStores c s m final (π.pc code 88) tid :=
    ⟨heap, last, view, lastSpace, areaLoads area, fun p n _ => loads p n, rfl⟩
  have rd := tpReadback ok copied chain
  obtain ⟨o, eval, eq, ofs, osp, keep, tag⟩ := finishEval placed ok lastSpace rax rbx rsp fs saved rd.rbx rd.ret
  let rs : List (KernelState × Decision) := [(arch,.reply []),(pending,.reply [])]
  have post : (initTlsSpec s img.code).post c o rs := by
    apply rd.returned eq ofs osp keep tag
    refine ⟨⟨tid,cur,?_,?_⟩, arch,pending,rfl,madeArea,madeTid⟩
    · rw [eq]; exact finishFrame ok lastSpace clearFrame
    · rw [eq]; exact rd.tidWord
  simpa only [rs,callsObserved,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    using returnSegment (tid := tid) (obs := obs) (acc := acc) (L := L) hf eval post

end Tail

end LinuxUserProofs.Musl.InitTls.ThreadPointer

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open LinuxUserProofs.Musl.InitTls.Generated.Fn.__init_tls
open InitTls.ThreadPointer

theorem initTls_threadPointer_segment : InitTlsThreadPointerSegment := by
  intro img π entry placed env c tid cur alone ok v m copied stack K L α obs acc
  let s := InitTlsSyms.of π
  let td := c.td s
  let sp := c.rsp - 24
  let pc := π.pc code 88
  let pushed := tpCallStore m td sp pc
  let Q := CallsEnd img (initTlsSpec s img.code) c stack tid obs acc
  let start := tpBlock 22 (b22 π) v m stack
  have hf := Image.func_of_entry entry
  have ⟨⟨_, area, _⟩, _⟩ := env
  change SatisfiesCalls img "__set_thread_area" setThreadAreaSpec at area
  have lowTd : td.toNat < Memory.Range.taskSize := by
    obtain ⟨_, high, _, top, _⟩ := ok.fits
    change td.toNat + 0xb0 ≤ s.builtinTls.toNat + builtinTlsSize at top
    change s.builtinTls.toNat + builtinTlsSize ≤ Memory.Range.taskSize at high
    omega
  have prepared := preArea placed ok copied cur
  obtain ⟨args, block, base, arg, rsp, keep⟩ := areaCallBlock hf v m stack td sp copied.td copied.rsp
    prepared.self prepared.vector prepared.alignment prepared.push
  obtain ⟨j, u, jBound, path, name, sameStack, transfer⟩ := before_transfer (F := ir π) start hf
  change j ≤ 7 at jBound
  change u.fn = "__init_tls" at name
  change u.stack = stack at sameStack
  have atStart (loc : ExpiryLocalImage img) : ExpiryLocal img.code start.cursor.body :=
    loc _ _ 22 _ hf rfl
  have atCall (loc : ExpiryLocalImage img) : ExpiryLocal img.code u.cursor.body :=
    (stepsN_expiredKernel loc (atStart loc) path 0 {} ⟨.monotonic,0⟩ default).2.1
  have move : u.step img = .ofOption (Thread.enterFn img "__set_thread_area" args pushed
      (.call u.fn 23 (some ⟨64,pc⟩) :: u.stack)) := by
    rw [name,sameStack]; exact transfer.trans block
  have argVal : args[7].get 64 = td := by rw [arg,Value.get_mk64]
  have argSp : args[4].get 64 = sp-8 := by rw [rsp,Value.get_mk64]
  have pre : setThreadAreaSpec.pre (args,pushed) args pushed := by
    refine ⟨rfl,rfl,prepared.ready,?_,?_⟩
    · rw [argSp]; exact prepared.read
    · rw [argSp,prepared.word]; exact prepared.low
  have pushedAlone : TaskAlone pushed tid := by
    obtain ⟨_, ⟨⟨_, rfl⟩, _⟩, times⟩ := prepared.frame
    exact alone.of_tasks (TimersExpired.memory times).2.2.2
  refine (CallsInvariant.steps (b := 1 + callsBudget img "__set_thread_area" setThreadAreaSpec 0 + 1 + 41)
    atStart path ?_).mono (by change j + _ ≤ 64 + callsBudget img "__set_thread_area" setThreadAreaSpec 0; omega)
  apply SatisfiesCalls.call_cont (Q := Q) (b := 41) area (c := (args,pushed)) (by exact Nat.zero_le _)
    pre prepared.current pushedAlone atCall move
  · intro o rs post
    obtain ⟨fs, oSp, saved, tag, ⟨t, ht, areaFrame⟩, ⟨arch, rfl, made⟩⟩ := post
    have eq : t = tid := Option.some.inj (ht.symm.trans prepared.current)
    subst t
    have madeArea : MadeCall arch ArchPrctl.number (fun a => a.arg1 = 0x1002 ∧ a.arg2 = td) := by
      simpa only [argVal] using made
    change SetFsReturned args o.values at fs
    rw [SetFsReturned, argVal, ite_eq_left lowTd] at fs
    have retPC : o.tag = some ⟨64,pc⟩ := by rw [tag,argSp,prepared.word]
    rw [name,sameStack]
    refine ⟨tpBlock 23 (b23 π) o.values o.store stack,
      ret_call_next img _ _ _ _ _ _ _ (by rw [retPC]; simp [Frame.accepts]) hf
        (show (ir π).blocks 23 = _ from rfl), ?_⟩
    let heap := o.store
    let enabled := memStore heap s.libc (1 : BitVec 8)
    have areaKept := afterArea prepared.frame areaFrame
    have areaState := afterAreaReady areaKept ok.ready cur
    have prepKept := prepareFrame ok areaState.2.2 areaKept
    have prepState := afterAreaReady prepKept ok.ready cur
    have flag : Writable img.code heap s.libc 1 :=
      writeView areaState.2.2 (ok.written _ (Area.libcFlag.mem c s)).2.1
    have detach : Writable img.code enabled (td+56) 4 :=
      writeView (by simpa only [enabled,space_memStore] using areaState.2.2)
        ((tdSlice ok 56 4 (by decide)).write ok)
    have oBase : o.values[3].get 64 = td := (congrArg (Value.get 64) ((saved 3 (by decide)).trans base)).trans (Value.get_mk64 td)
    have oRsp : o.values[4].get 64 = sp := by rw [oSp,argSp,Value.get_mk64]; bv_omega
    obtain ⟨w, prep, nr, lock, later⟩ := tidSetupPath hf placed o.values heap stack td fs.1 oBase
      flag detach
    let history := acc ++ obs arch (.reply [])
    change CallsSegment L tid obs Q 41 (acc ++ callsObserved obs [(arch, .reply [])]) _
    have seen : acc ++ callsObserved obs [(arch, .reply [])] = history := by simp [callsObserved, history]
    rw [seen]
    apply CallsInvariant.steps (b := 34) (fun loc => loc _ _ 23 _ hf rfl) prep
    apply tidSegment (b := 32) entry prepState.1 (ok.tidBound tid cur) nr lock
    intro pending before set last scope timers call updated resumed madeTid result registered
    have kept := later.trans registered
    have r3 : scope[3].get 64 = td := (congrArg (Value.get 64) (kept 3 (by decide))).trans oBase
    have r4 : scope[4].get 64 = sp := (congrArg (Value.get 64) (kept 4 (by decide))).trans oRsp
    have r53 : scope[53] = ⟨64,td⟩ := (kept 53 (by decide)).trans fs.2
    have preserved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args scope :=
      ((copied.saved.trans (keep.mono (by decide))).trans (saved.mono (by decide))).trans (kept.mono (by decide))
    exact finishSegment hf placed cur ok copied areaFrame timers call updated resumed
      madeArea madeTid result r3 r4 r53 preserved
  · intro _ _ _ noExit
    exact False.elim noExit

end LinuxUserProofs.Musl
