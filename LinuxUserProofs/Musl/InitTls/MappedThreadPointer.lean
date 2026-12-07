import LinuxUserProofs.Musl.InitTls.ThreadPointer

namespace LinuxUserProofs.Musl.InitTls.MappedThreadPointer

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open LinuxUserProofs.Musl.InitTls.Generated.Fn.__init_tls
open LinuxUserProofs.Musl.InitTls.ThreadPointer (tpBlock tpCallStore areaCallBlock tidSetupPath
  SameUserLoads tidSegment afterAreaReady afterTid)

section Layout

noncomputable def mappedWrites (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) : List Range :=
  c.staticWrites s ++ [(block, (c.tlsSize s).toNat)]

noncomputable abbrev mappedTd (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) : BitVec 64 :=
  tlsTd block (c.tlsSize s) (c.align s)

abbrev MappedOk (c : InitTlsCall) (s : InitTlsSyms) (code : CodeMap) : Prop :=
  InitTlsOk s code c (TlsNeedsMapping s code c) (c.staticWrites s)

structure MappedTpOk (c : InitTlsCall) (s : InitTlsSyms) (code : CodeMap) (base : KernelData)
    (block : BitVec 64) : Prop where
  written : ∀ w ∈ mappedWrites c s block, Readable base w.1 w.2 ∧ Writable code base w.1 w.2 ∧
    DestinationInjective base w.1 w.2
  writesApart : (mappedWrites c s block).Pairwise fun w w' => Apart base w.1 w.2 w'.1 w'.2
  ret : Readable base c.rsp 8
  sysinfo : Readable base s.sysinfo 8
  readsApart : ∀ r ∈ [(c.rsp, 8), (s.sysinfo, 8)], ∀ w ∈ mappedWrites c s block,
    Apart base r.1 r.2 w.1 w.2
  page : block.toNat % BackingStore.pageSize = 0
  top : block.toNat + (c.tlsSize s).toNat ≤ Syscalls.Memory.Range.taskSize
  ready : CallsReady base

inductive Region where
  | stack | block | libcFlag | libcFields | mainTls | defaultStack
  deriving DecidableEq

noncomputable def Region.range (g : Region) (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) : Range :=
  match g with
  | .stack => (c.rsp-80, 80)
  | .block => (block, (c.tlsSize s).toNat)
  | .libcFlag => (s.libc, 1)
  | .libcFields => (s.libc+16, 32)
  | .mainTls => (s.mainTls, 48)
  | .defaultStack => (s.defaultStacksize, 4)

theorem Region.mem (g : Region) (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) :
    g.range c s block ∈ mappedWrites c s block := by
  cases g <;> simp [Region.range, mappedWrites, InitTlsCall.staticWrites, InitTlsCall.writes,
    List.dropLast]

variable {c : InitTlsCall} {s : InitTlsSyms} {cm : CodeMap} {base : KernelData} {block : BitVec 64}

structure Slice (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) (g : Region)
    (a : BitVec 64) (n offset : Nat) : Prop where
  loc : a.toNat = (g.range c s block).1.toNat + offset
  fit : offset + n ≤ (g.range c s block).2

private theorem within {g a n off} (x : Slice c s block g a n off) :
    (g.range c s block).1.toNat ≤ a.toNat ∧
      a.toNat + n ≤ (g.range c s block).1.toNat + (g.range c s block).2 := by
  rw [x.loc]; have := x.fit; omega

theorem Slice.read {g a n off} (x : Slice c s block g a n off) (geo : MappedTpOk c s cm base block) :
    Readable base a n := (geo.written _ (g.mem c s block)).1.sub (within x).1 (within x).2

theorem Slice.write {g a n off} (x : Slice c s block g a n off) (geo : MappedTpOk c s cm base block) :
    Writable cm base a n := (geo.written _ (g.mem c s block)).2.1.sub (within x).1 (within x).2

private theorem regionsApart {g h : Region} (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (ne : g ≠ h) :
    Apart base (g.range c s block).1 (g.range c s block).2 (h.range c s block).1 (h.range c s block).2 := by
  have go {ws : List Range} {x y : Range}
      (hp : ws.Pairwise (fun p q => Apart base p.1 p.2 q.1 q.2))
      (hx : x ∈ ws) (hy : y ∈ ws) (hn : x ≠ y) : Apart base x.1 x.2 y.1 y.2 := by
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
  apply go geo.writesApart (g.mem c s block) (h.mem c s block)
  intro eq
  have lengths := congrArg Prod.snd eq
  have large := ok.fits.large
  unfold builtinTlsSize at large
  cases g <;> cases h <;> first | exact ne rfl | (simp only [Region.range] at lengths; omega)

theorem Slice.apart {g h a b n k off off'} (x : Slice c s block g a n off) (y : Slice c s block h b k off')
    (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (apart : g ≠ h ∨ off+n ≤ off' ∨ off'+k ≤ off) : Apart base a n b k := by
  by_cases same : g = h
  · subst h
    apply (geo.written _ (g.mem c s block)).2.2.apart (x.read geo).1 (y.read geo).1
    · obtain ⟨l,r⟩ := within x
      intro i hi; exact ⟨by omega, by omega⟩
    · obtain ⟨l,r⟩ := within y
      intro i hi; exact ⟨by omega, by omega⟩
    · rw [x.loc,y.loc]; rcases apart with ne | hn | hn <;> first | exact (ne rfl).elim | omega
  · have sep := regionsApart ok geo same
    obtain ⟨l,r⟩ := within x
    obtain ⟨l',r'⟩ := within y
    exact ((sep.sub (geo.written _ (h.mem c s block)).1.1 l' r').symm.sub
      (geo.written _ (g.mem c s block)).1.1 l r).symm

theorem Slice.awayRead {g a n off} (x : Slice c s block g a n off) (geo : MappedTpOk c s cm base block)
    {r : Range} (hr : r ∈ [(c.rsp, 8), (s.sysinfo, 8)]) : Apart base r.1 r.2 a n :=
  (geo.readsApart r hr _ (g.mem c s block)).sub (geo.written _ (g.mem c s block)).1.1
    (within x).1 (within x).2

theorem baseSlice (geo : MappedTpOk c s cm base block) (g : Region) (off bytes : Nat)
    (fit : off+bytes ≤ (g.range c s block).2) :
    Slice c s block g ((g.range c s block).1 + BitVec.ofNat 64 off) bytes off := by
  have low := (geo.written _ (g.mem c s block)).1.1
  refine ⟨?_,fit⟩
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  change _ + _ ≤ 2^47 at low
  rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem stackSlice (geo : MappedTpOk c s cm base block) (back bytes : Nat) (hb : back ≤ 80)
    (hw : bytes ≤ back) : Slice c s block .stack (c.rsp - BitVec.ofNat 64 back) bytes (80-back) := by
  have low := (geo.written _ (Region.stack.mem c s block)).1.1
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

theorem tdFits (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block) :
    block.toNat + 16 + (c.size s).toNat ≤ (mappedTd c s block).toNat ∧
      (mappedTd c s block).toNat + 0xb0 ≤ block.toNat + (c.tlsSize s).toNat :=
  ok.fits.fits block geo.page geo.top

theorem tdSlice (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block) (off bytes : Nat)
    (fit : off+bytes ≤ 0xb0) :
    Slice c s block .block (mappedTd c s block + BitVec.ofNat 64 off) bytes
      ((mappedTd c s block).toNat - block.toNat + off) := by
  obtain ⟨leading, ending⟩ := tdFits ok geo
  have small := (geo.written _ (Region.block.mem c s block)).1.1
  change block.toNat + (c.tlsSize s).toNat ≤ Memory.userLimit at small
  constructor
  · change _ = block.toNat + _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : Memory.userLimit < 2^64 := by decide
    rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · change _ ≤ (c.tlsSize s).toNat; omega

theorem copiedSlice (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block) (i : Nat)
    (hi : i < (c.len s).toNat) :
    Slice c s block .block (mappedTd c s block - c.size s + BitVec.ofNat 64 i) 1
      ((mappedTd c s block).toNat - (c.size s).toNat - block.toNat + i) := by
  obtain ⟨leading, ending⟩ := tdFits ok geo
  have length := ok.fits.length
  have small := (geo.written _ (Region.block.mem c s block)).1.1
  change block.toNat + (c.tlsSize s).toNat ≤ Memory.userLimit at small
  have diff : (mappedTd c s block - c.size s).toNat = (mappedTd c s block).toNat - (c.size s).toNat :=
    BitVec.toNat_sub_of_le (by change (c.size s).toNat ≤ (mappedTd c s block).toNat; omega)
  constructor
  · change _ = block.toNat + _
    rw [toNat_add_ofNat (n := (c.size s).toNat) (by rw [diff];omega) (by omega),diff]; omega
  · change _ ≤ (c.tlsSize s).toNat; omega

end Layout

structure MappedAfterCopy (c : InitTlsCall) (s : InitTlsSyms) (base : KernelData) (block : BitVec 64)
    (tid : Tid) (v : Values Value Reg.count) (m : KernelData) : Prop where
  frame : CallsKeptApart base m tid id (mappedWrites c s block)
  td : v[0].get 64 = mappedTd c s block
  rsp : v[4].get 64 = c.rsp - 24
  saved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args v
  rbx : memLoad m (c.rsp - 8) 64 = c.args[3].get 64
  ret : memLoad m c.rsp 64 = memLoad c.mem c.rsp 64
  sysinfo : memLoad m s.sysinfo 64 = memLoad c.mem s.sysinfo 64
  link : memLoad m (mappedTd c s block + 8) 64 = block
  count : memLoad m block 64 = c.tlsCnt s
  head : memLoad m (s.libc + 16) 64 = c.tlsHead s
  libcSize : memLoad m (s.libc + 24) 64 = c.tlsSize s
  libcAlign : memLoad m (s.libc + 32) 64 = c.align s
  libcCount : memLoad m (s.libc + 40) 64 = c.tlsCnt s
  image : memLoad m (s.mainTls + 8) 64 = c.image s
  len : memLoad m (s.mainTls + 16) 64 = c.len s
  size : memLoad m (s.mainTls + 24) 64 = c.size s
  align : memLoad m (s.mainTls + 32) 64 = c.align s
  offset : memLoad m (s.mainTls + 40) 64 = c.size s
  defaultStack : memLoad m s.defaultStacksize 32 = c.stackSize s
  dtv : memLoad m (block + 8) 64 = mappedTd c s block - c.size s
  copied : ∀ i < (c.len s).toNat, memLoad m (mappedTd c s block - c.size s + BitVec.ofNat 64 i) 8 =
    memLoad c.mem (c.image s + BitVec.ofNat 64 i) 8

section Readback

variable {c : InitTlsCall} {s : InitTlsSyms} {cm : CodeMap} {base : KernelData} {block : BitVec 64}

noncomputable abbrev mPrepare (s : InitTlsSyms) (td : BitVec 64) (area : KernelData) : KernelData :=
  memStore (memStore area s.libc (1 : BitVec 8)) (td + 56) (2 : BitVec 32)

noncomputable abbrev mFinish (c : InitTlsCall) (s : InitTlsSyms) (td : BitVec 64) (tid : Tid)
    (m : KernelData) : KernelData :=
  let a := memStore m (td+48) (BitVec.ofNat 32 tid.val)
  let b := memStore a (td+168) (s.libc+56)
  let d := memStore b (td+136) (td+136)
  let e := memStore d (td+16) (memLoad a (c.rsp-24) 128)
  memStore e (td+32) (memLoad d s.sysinfo 64)

structure TpStores (c : InitTlsCall) (s : InitTlsSyms) (base : KernelData) (block : BitVec 64)
    (start after : KernelData) (link : BitVec 64) (tid : Tid) where
  area : KernelData
  tidReturn : KernelData
  areaSpace : Memory.space area = Memory.space base
  tidSpace : Memory.space tidReturn = Memory.space base
  areaLoads : SameUserLoads (tpCallStore start (mappedTd c s block) (c.rsp-24) link) area
  tidLoads : SameUserLoads (mPrepare s (mappedTd c s block) area) tidReturn
  finish : after = mFinish c s (mappedTd c s block) tid tidReturn

private inductive Slot where
  | self | spill | push | flag | detach | tid | locale | robust | links | sysval | rbx
  | ret | sysinfo | link | count | dtv | head | libcSize | libcAlign | libcCount
  | image | len | size | align | offset | defaultStack | copied (i : Nat)
  deriving DecidableEq

private noncomputable def Slot.addr (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) :
    Slot → BitVec 64
  | .self => mappedTd c s block
  | .spill => c.rsp-24
  | .push => c.rsp-32
  | .flag => s.libc
  | .detach => mappedTd c s block+56
  | .tid => mappedTd c s block+48
  | .locale => mappedTd c s block+168
  | .robust => mappedTd c s block+136
  | .links => mappedTd c s block+16
  | .sysval => mappedTd c s block+32
  | .rbx => c.rsp-8
  | .ret => c.rsp
  | .sysinfo => s.sysinfo
  | .link => mappedTd c s block+8
  | .count => block
  | .dtv => block+8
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
  | .copied i => mappedTd c s block - c.size s + BitVec.ofNat 64 i

private def Slot.bits : Slot → Nat
  | .spill | .links => 128
  | .flag | .copied _ => 8
  | .detach | .tid | .defaultStack => 32
  | _ => 64

private def Slot.region : Slot → Region
  | .spill | .push | .rbx | .ret | .sysinfo => .stack
  | .flag => .libcFlag
  | .head | .libcSize | .libcAlign | .libcCount => .libcFields
  | .image | .len | .size | .align | .offset => .mainTls
  | .defaultStack => .defaultStack
  | _ => .block

private noncomputable def Slot.off (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) :
    Slot → Nat
  | .self => (mappedTd c s block).toNat - block.toNat + 0
  | .spill => 56
  | .push => 48
  | .flag => 0
  | .detach => (mappedTd c s block).toNat - block.toNat + 56
  | .tid => (mappedTd c s block).toNat - block.toNat + 48
  | .locale => (mappedTd c s block).toNat - block.toNat + 168
  | .robust => (mappedTd c s block).toNat - block.toNat + 136
  | .links => (mappedTd c s block).toNat - block.toNat + 16
  | .sysval => (mappedTd c s block).toNat - block.toNat + 32
  | .rbx => 72
  | .ret => 0
  | .sysinfo => 0
  | .link => (mappedTd c s block).toNat - block.toNat + 8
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
  | .copied i => (mappedTd c s block).toNat - (c.size s).toNat - block.toNat + i

private def Slot.Valid (c : InitTlsCall) (s : InitTlsSyms) : Slot → Prop
  | .copied i => i < (c.len s).toNat
  | _ => True

private def Slot.written : Slot → Bool
  | .self | .spill | .push | .flag | .detach | .tid | .locale | .robust | .links | .sysval => true
  | _ => false

private theorem blockRoom (ok : MappedOk c s cm) : 16 ≤ (c.tlsSize s).toNat := by
  have large := ok.fits.large
  unfold builtinTlsSize at large
  omega

private theorem Slot.slice (r : Slot) (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (hv : r.Valid c s) (nr : r ≠ .ret) (ns : r ≠ .sysinfo) :
    Slice c s block r.region (r.addr c s block) (r.bits/8) (r.off c s block) := by
  cases r with
  | self =>
    simpa only [Slot.region, Slot.addr, Slot.bits, Slot.off, Region.range, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using tdSlice ok geo 0 8 (by decide)
  | spill => exact stackSlice geo 24 16 (by decide) (by decide)
  | push => exact stackSlice geo 32 8 (by decide) (by decide)
  | flag =>
    simpa only [Slot.region, Slot.addr, Slot.bits, Slot.off, Region.range, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using baseSlice geo .libcFlag 0 1 (by simp [Region.range])
  | detach => exact tdSlice ok geo 56 4 (by decide)
  | tid => exact tdSlice ok geo 48 4 (by decide)
  | locale => exact tdSlice ok geo 168 8 (by decide)
  | robust => exact tdSlice ok geo 136 8 (by decide)
  | links => exact tdSlice ok geo 16 16 (by decide)
  | sysval => exact tdSlice ok geo 32 8 (by decide)
  | rbx => exact stackSlice geo 8 8 (by decide) (by decide)
  | ret => contradiction
  | sysinfo => contradiction
  | link => exact tdSlice ok geo 8 8 (by decide)
  | count =>
    simpa only [Slot.region, Slot.addr, Slot.bits, Slot.off, Region.range, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using baseSlice geo .block 0 8
        (by simp only [Region.range]; have := blockRoom ok; omega)
  | dtv => exact baseSlice geo .block 8 8 (by simp only [Region.range]; have := blockRoom ok; omega)
  | head =>
    simpa only [Slot.region, Slot.addr, Slot.bits, Slot.off, Region.range, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using baseSlice geo .libcFields 0 8 (by simp [Region.range])
  | libcSize => exact baseSlice geo .libcFields 8 8 (by simp [Region.range])
  | libcAlign => exact baseSlice geo .libcFields 16 8 (by simp [Region.range])
  | libcCount => exact baseSlice geo .libcFields 24 8 (by simp [Region.range])
  | image => exact baseSlice geo .mainTls 8 8 (by simp [Region.range])
  | len => exact baseSlice geo .mainTls 16 8 (by simp [Region.range])
  | size => exact baseSlice geo .mainTls 24 8 (by simp [Region.range])
  | align => exact baseSlice geo .mainTls 32 8 (by simp [Region.range])
  | offset => exact baseSlice geo .mainTls 40 8 (by simp [Region.range])
  | defaultStack =>
    simpa only [Slot.region, Slot.addr, Slot.bits, Slot.off, Region.range, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using baseSlice geo .defaultStack 0 4 (by simp [Region.range])
  | copied i => simpa only [Slot.region, Slot.addr, Slot.bits, Slot.off] using copiedSlice ok geo i hv

private theorem Slot.rd (r : Slot) (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (hv : r.Valid c s) : Readable base (r.addr c s block) (r.bits/8) := by
  by_cases re : r = .ret
  · subst r; exact geo.ret
  by_cases sy : r = .sysinfo
  · subst r; exact geo.sysinfo
  exact (r.slice ok geo hv re sy).read geo

private theorem Slot.wr (r : Slot) (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (hw : r.written = true) : Writable cm base (r.addr c s block) (r.bits/8) := by
  apply (r.slice ok geo ?_ ?_ ?_).write geo
  · cases r <;> first | trivial | contradiction
  · rintro rfl; contradiction
  · rintro rfl; contradiction

private theorem Slot.disjoint (r w : Slot) (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (hv : r.Valid c s) (hw : w.written = true) (ne : r ≠ w) :
    Apart base (r.addr c s block) (r.bits/8) (w.addr c s block) (w.bits/8) := by
  have vw : w.Valid c s := by cases w <;> first | trivial | contradiction
  have x := w.slice ok geo vw (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  by_cases re : r = .ret
  · subst r
    exact x.awayRead geo (r := (c.rsp,8)) (by simp)
  by_cases sy : r = .sysinfo
  · subst r
    exact x.awayRead geo (r := (s.sysinfo,8)) (by simp)
  apply (r.slice ok geo hv re sy).apart x ok geo
  obtain ⟨left,_⟩ := tdFits ok geo
  have len := ok.fits.length
  cases w <;> first | contradiction | skip
  all_goals cases r <;> first | contradiction | (apply Or.inl; simp [Slot.region]; done) | skip
  all_goals simp only [Slot.off,Slot.bits,Slot.Valid] at * <;> omega

private noncomputable abbrev Slot.load (r : Slot) (c : InitTlsCall) (s : InitTlsSyms)
    (block : BitVec 64) (m : KernelData) := memLoad m (r.addr c s block) r.bits

private theorem Slot.loadStore (r w : Slot) (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (hv : r.Valid c s) (hw : w.written = true) (m : KernelData)
    (space : Memory.space m = Memory.space base) (val : BitVec w.bits) :
    r.load c s block (memStore m (w.addr c s block) val) =
      if r = w then val.setWidth r.bits else r.load c s block m := by
  by_cases eq : r = w
  · subst r
    rw [ite_eq_left rfl,BitVec.setWidth_eq]
    apply memLoad_memStore_kernel cm _ _ _ _ _ _
    · cases w <;> simp [Slot.bits]
    · cases w <;> simp [Slot.bits]
    · have writable := w.wr ok geo hw
      exact ⟨writable.1, Accessible.of_space space writable.2.1,
        fun x hx => Apart.of_space space (writable.2.2 x hx)⟩
  · rw [ite_eq_right eq]
    exact memLoad_memStore_apart_kernel m val (r.rd ok geo hv).1
      (Apart.of_space space (r.disjoint w ok geo hv hw eq))

private abbrev SlotValues := (r : Slot) → BitVec r.bits

private def updateSlot (vs : SlotValues) (w : Slot) (v : BitVec w.bits) : SlotValues :=
  fun r => if r = w then v.setWidth r.bits else vs r

private structure View (c : InitTlsCall) (s : InitTlsSyms) (base : KernelData) (block : BitVec 64)
    (m : KernelData) (vs : SlotValues) : Prop where
  space : Memory.space m = Memory.space base
  read : ∀ r, r.Valid c s → r.load c s block m = vs r

private theorem View.store {m vs} (h : View c s base block m vs) (ok : MappedOk c s cm)
    (geo : MappedTpOk c s cm base block) (w : Slot) (v : BitVec w.bits) (hw : w.written = true) :
    View c s base block (memStore m (w.addr c s block) v) (updateSlot vs w v) := by
  refine ⟨?_,fun r hv => ?_⟩
  · obtain ⟨_,back⟩ := memStore_kernel_eq m (w.addr c s block) v
    rw [back]; exact h.space
  · rw [r.loadStore w ok geo hv hw m h.space v,h.read r hv]; rfl

private theorem View.kept {a b vs} (h : View c s base block a vs) (ok : MappedOk c s cm)
    (geo : MappedTpOk c s cm base block) (space : Memory.space b = Memory.space base)
    (eq : SameUserLoads a b) : View c s base block b vs :=
  ⟨space, fun r hr => (eq _ _ (r.rd ok geo hr).1).trans (h.read r hr)⟩

structure TpReadback (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64) (after : KernelData)
    (tid : Tid) : Prop where
  rbx : memLoad after (c.rsp-8) 64 = c.args[3].get 64
  ret : memLoad after c.rsp 64 = memLoad c.mem c.rsp 64
  tidWord : memLoad after (mappedTd c s block+48) 32 = BitVec.ofNat 32 tid.val
  returned : ∀ {o : Output Value KernelData Reg.count} {effects : Prop}, o.store = after →
    o.values[53] = ⟨64,mappedTd c s block⟩ → o.values[4] = ⟨64,c.rsp+8⟩ →
    RegistersPreserved calleeSavedButFs c.args o.values →
    o.tag = some ⟨64,memLoad c.mem c.rsp 64⟩ → effects →
    c.ReturnedAt s block o effects

set_option maxHeartbeats 1400000 in
theorem tpReadback {start after v link tid tid'} (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (ready : MappedAfterCopy c s base block tid' v start)
    (space : Memory.space start = Memory.space base)
    (chain : TpStores c s base block start after link tid) :
    TpReadback c s block after tid := by
  let td := mappedTd c s block
  have init : View c s base block start (fun r => r.load c s block start) :=
    ⟨space,fun _ _ => rfl⟩
  have v₁ := init.store ok geo .self td rfl
  have v₂ := v₁.store ok geo .spill (td ++ td) rfl
  have v₃ := v₂.store ok geo .push link rfl
  have push : c.rsp-24-8 = c.rsp-32 := by bv_omega
  have areaLoads := chain.areaLoads
  simp only [tpCallStore,push] at areaLoads
  have v₄ := v₃.kept ok geo chain.areaSpace areaLoads
  have v₅ := v₄.store ok geo .flag 1 rfl
  have v₆ := v₅.store ok geo .detach 2 rfl
  have v₇ := v₆.kept ok geo chain.tidSpace chain.tidLoads
  have v₈ := v₇.store ok geo .tid (BitVec.ofNat 32 tid.val) rfl
  have v₉ := v₈.store ok geo .locale (show BitVec 64 from s.libc+56) rfl
  have v₁₀ := v₉.store ok geo .robust (show BitVec 64 from td+136) rfl
  let a := memStore chain.tidReturn (td+48) (BitVec.ofNat 32 tid.val)
  let d := memStore (memStore a (td+168) (s.libc+56)) (td+136) (td+136)
  have vector : memLoad a (c.rsp-24) 128 = td ++ td := v₈.read .spill trivial
  have sysinfo : memLoad d s.sysinfo 64 = memLoad start s.sysinfo 64 := v₁₀.read .sysinfo trivial
  have v₁₁ := v₁₀.store ok geo .links (memLoad a (c.rsp-24) 128) rfl
  have v₁₂ := v₁₁.store ok geo .sysval (memLoad d s.sysinfo 64) rfl
  rw [chain.finish]
  have both : memLoad (mFinish c s td tid chain.tidReturn) (td+16) 128 = td ++ td :=
    (v₁₂.read .links trivial).trans vector
  have each (i : Nat) (hi : i = 0 ∨ i = 64) :
      memLoad (mFinish c s td tid chain.tidReturn) (td + 16 + BitVec.ofNat 64 (i/8)) 64 = td := by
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
  · intro _
    exact ⟨(v₁₂.read .dtv trivial).trans ready.dtv,
      fun i hi => (v₁₂.read (.copied i) hi).trans (ready.copied i hi)⟩

end Readback

section Spatial

variable {c : InitTlsCall} {s : InitTlsSyms} {cm : CodeMap} {base : KernelData} {block : BitVec 64}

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

private theorem narrowedApart {g p n off} (sl : Slice c s block g p n off)
    (geo : MappedTpOk c s cm base block) {a : BitVec 64}
    (h : ∀ w ∈ mappedWrites c s block, Apart base a 8 w.1 w.2) : Apart base a 8 p n :=
  (h _ (g.mem c s block)).sub (geo.written _ (g.mem c s block)).1.1
    (by rw [sl.loc]; omega) (by rw [sl.loc]; have := sl.fit; omega)

private theorem callStore {g p n off m tid update} (val : BitVec n) (sl : Slice c s block g p (n/8) off)
    (geo : MappedTpOk c s cm base block) (view : Memory.space m = Memory.space base)
    (frame : CallsKeptApart base m tid update (mappedWrites c s block)) :
    CallsKeptApart base (memStore m p val) tid update (mappedWrites c s block) := by
  obtain ⟨⟨task, phase, k, found, hist, eq⟩, bytes⟩ := frame
  refine ⟨⟨task, phase, k, found, hist, ?_⟩, fun a low apart =>
    (memLoad_memStore_apart_kernel m val low (Apart.of_space view (narrowedApart sl geo apart))).trans
      (bytes a low apart)⟩
  obtain ⟨back, writes⟩ := memStore_kernel_eq m p val
  rw [writes,eq]

end Spatial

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

theorem callsKeptApart_join {a b c : KernelData} {w tid}
    (frame : CallsKeptApart a b tid id w) (callee : CallsKeptApart b c tid id []) :
    CallsKeptApart a c tid id w := by
  have joined := (callsTimes frame).trans (callsTimes callee)
  obtain ⟨⟨orig, prev, k, origFound, firstTimes, back⟩, kept⟩ := frame
  obtain ⟨⟨task, ph, k', found, late, back'⟩, loads⟩ := callee
  have tasks : b.tasks = (a.setTask tid {orig with phase := prev}).tasks :=
    (congrArg KernelData.tasks back).trans (TimersExpired.memory firstTimes).2.2.2
  have sameTask := (congrArg (fun tbl => tbl.get? tid) tasks).symm.trans found
  change (a.setTask tid {orig with phase := prev}).task? tid = some task at sameTask
  rw [task?_setTask, ite_eq_left rfl] at sameTask
  cases sameTask
  apply callsOfTimes (ph := ph) origFound joined
  · have eq := (congrArg KernelData.tasks back').trans (TimersExpired.memory late).2.2.2
    rw [eq]
    change b.tasks.insert tid _ = _
    rw [tasks]
    exact congrArg KernelData.tasks (setTask_setTask_of_present origFound _ _)
  · exact fun p low apart => (loads p low (by simp)).trans (kept p low apart)

end History

section Finish

variable {c : InitTlsCall} {s : InitTlsSyms} {cm : CodeMap} {base : KernelData} {block : BitVec 64}

private theorem readView {a b : KernelData} {p n} (view : Memory.space b = Memory.space a)
    (r : Readable a p n) : Readable b p n := ⟨r.1, Accessible.of_space view r.2⟩

private theorem writeView {a b : KernelData} {cm p n} (view : Memory.space b = Memory.space a)
    (r : Writable cm a p n) : Writable cm b p n :=
  ⟨r.1, Accessible.of_space view r.2.1, fun x hx => Apart.of_space view (r.2.2 x hx)⟩

private theorem alignedSp (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block) :
    (c.rsp-24).toNat % 16 = 0 := by
  have bound := ((stackSlice geo 80 80 (by decide) (by decide)).read geo).1
  have aligned := ok.aligned
  have low := geo.ret.1
  change (c.rsp-80).toNat + 80 ≤ 2^47 at bound
  change c.rsp.toNat + 8 ≤ 2^47 at low
  bv_omega

set_option maxRecDepth 2048 in
private theorem finishEval {img : Image KernelData} {π : Placement}
    (placed : code.Placed π img.code) (ok : MappedOk c (InitTlsSyms.of π) img.code)
    (geo : MappedTpOk c (InitTlsSyms.of π) img.code base block)
    {v : Values Value Reg.count} {m : KernelData} {tid : Tid}
    (view : Memory.space m = Memory.space base)
    (rax : v[0] = ⟨64, BitVec.ofNat 64 tid.val⟩)
    (rbx : v[3].get 64 = mappedTd c (InitTlsSyms.of π) block)
    (rsp : v[4].get 64 = c.rsp-24)
    (fs : v[53] = ⟨64,mappedTd c (InitTlsSyms.of π) block⟩)
    (saved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args v)
    (bx : memLoad (mFinish c (InitTlsSyms.of π) (mappedTd c (InitTlsSyms.of π) block) tid m)
      (c.rsp-8) 64 = c.args[3].get 64)
    (tag : memLoad (mFinish c (InitTlsSyms.of π) (mappedTd c (InitTlsSyms.of π) block) tid m)
      c.rsp 64 = memLoad c.mem c.rsp 64) :
    ∃ o, (b28 π).eval (dialect img.code) v m = .returned o ∧
      o.store = mFinish c (InitTlsSyms.of π) (mappedTd c (InitTlsSyms.of π) block) tid m ∧
      o.values[53] = ⟨64,mappedTd c (InitTlsSyms.of π) block⟩ ∧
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
  have W (off n : Nat) (h : off+n ≤ 176) {m' : KernelData} (vv : Memory.space m' = Memory.space base) :
      Writable img.code m' (mappedTd c s block + BitVec.ofNat 64 off) n :=
    writeView vv ((tdSlice ok geo off n h).write geo)
  have low : (memLoad (mFinish c s (mappedTd c s block) tid m) c.rsp 64).toNat < Memory.userLimit := by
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
      | exact readView (by simpa only [space_memStore] using view) geo.sysinfo
      | exact readView (by simpa only [space_memStore] using view)
          ((stackSlice geo 8 8 (by decide) (by decide)).read geo)
      | exact ⟨readView (by simpa only [space_memStore] using view) geo.ret, low⟩
      | exact ⟨readView (by simpa only [space_memStore] using view)
          ((stackSlice geo 24 16 (by decide) (by decide)).read geo), alignedSp ok geo⟩
  refine ⟨rfl, fs, rfl, ?_, congrArg (fun x : BitVec 64 => some (⟨64,x⟩ : Value)) tag⟩
  intro i hi
  rcases List.mem_cons.mp (show i ∈ 3 :: [5,12,13,14,15,22,39,50,51] from hi) with rfl | hi
  · change (⟨64, memLoad (mFinish c s (mappedTd c s block) tid m) (c.rsp-8) 64⟩ : Value) = _
    rw [bx]; exact (ok.wide 3 (by decide)).symm
  · refine Eq.trans ?_ (saved i hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h|h|h|h|h|h|h|h|h <;> subst i <;> rfl

end Finish

section Area

variable {c : InitTlsCall} {s : InitTlsSyms} {base : KernelData} {block : BitVec 64}

private structure AreaPre (img : Image KernelData) (π : Placement) (s : InitTlsSyms) (c : InitTlsCall)
    (base : KernelData) (block : BitVec 64) (m : KernelData) (tid : Tid) : Prop where
  self : Writable img.code m (mappedTd c s block) 8
  vector : Writable img.code (memStore m (mappedTd c s block) (mappedTd c s block)) (c.rsp-24) 16
  alignment : (c.rsp-24).toNat % 16 = 0
  push : Writable img.code (memStore (memStore m (mappedTd c s block) (mappedTd c s block)) (c.rsp-24)
    (mappedTd c s block ++ mappedTd c s block)) (c.rsp-24-8) 8
  ready : CallsReady (tpCallStore m (mappedTd c s block) (c.rsp-24) (π.pc code 88))
  current : (tpCallStore m (mappedTd c s block) (c.rsp-24) (π.pc code 88)).current = some tid
  read : Readable (tpCallStore m (mappedTd c s block) (c.rsp-24) (π.pc code 88)) (c.rsp-24-8) 8
  word : memLoad (tpCallStore m (mappedTd c s block) (c.rsp-24) (π.pc code 88)) (c.rsp-24-8) 64 =
    π.pc code 88
  low : (π.pc code 88).toNat < Memory.userLimit
  frame : CallsKeptApart base (tpCallStore m (mappedTd c s block) (c.rsp-24) (π.pc code 88)) tid id
    (mappedWrites c s block)

private theorem preArea {img : Image KernelData} {π : Placement} {v m tid}
    (placed : code.Placed π img.code) (ok : MappedOk c s img.code)
    (geo : MappedTpOk c s img.code base block) (bcur : base.current = some tid)
    (after : MappedAfterCopy c s base block tid v m) : AreaPre img π s c base block m tid := by
  have td := tdSlice ok geo 0 8 (by decide)
  simp only [BitVec.add_zero] at td
  have sp := stackSlice geo 24 16 (by decide) (by decide)
  have call := stackSlice geo 32 8 (by decide) (by decide)
  have shift : c.rsp - 24 - 8 = c.rsp - 32 := by rw [BitVec.sub_sub]; rfl
  change Slice c s block .stack (c.rsp-32) 8 48 at call
  rw [← shift] at call
  have v0 := (afterAreaReady after.frame geo.ready bcur).2.2
  have f1 := callStore (mappedTd c s block) td geo v0 after.frame
  have v1 := (afterAreaReady f1 geo.ready bcur).2.2
  have f2 := callStore (mappedTd c s block ++ mappedTd c s block) sp geo v1 f1
  have v2 := (afterAreaReady f2 geo.ready bcur).2.2
  have f3 := callStore (π.pc code 88) call geo v2 f2
  obtain ⟨r3, c3, v3⟩ := afterAreaReady f3 geo.ready bcur
  have pushed := writeView v2 (call.write geo)
  obtain ⟨byte, inCode⟩ := placed.byte_mem (i := code.offsets.get 88) (by decide +kernel)
  exact ⟨writeView v0 (td.write geo), writeView v1 (sp.write geo), alignedSp ok geo, pushed, r3, c3,
    readView v3 (call.read geo), memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ pushed,
    ok.codeLow _ inCode, f3⟩

end Area

section Post

variable {c : InitTlsCall} {s : InitTlsSyms} {cm : CodeMap} {base : KernelData} {block : BitVec 64}

private theorem prepareFrame {m tid} (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (view : Memory.space m = Memory.space base)
    (fr : CallsKeptApart base m tid id (mappedWrites c s block)) :
    CallsKeptApart base (mPrepare s (mappedTd c s block) m) tid id (mappedWrites c s block) := by
  have x := baseSlice geo .libcFlag 0 1 (by change 0+1 ≤ 1; decide)
  change Slice c s block .libcFlag (s.libc + 0) 1 0 at x
  rw [show s.libc + 0 = s.libc from BitVec.add_zero _] at x
  exact callStore _ (tdSlice ok geo 56 4 (by decide)) geo (by simpa only [space_memStore] using view)
    (callStore (1 : BitVec 8) x geo view fr)

private theorem finishFrame {m tid update} (ok : MappedOk c s cm) (geo : MappedTpOk c s cm base block)
    (view : Memory.space m = Memory.space base)
    (fr : CallsKeptApart base m tid update (mappedWrites c s block)) :
    CallsKeptApart base (mFinish c s (mappedTd c s block) tid m) tid update (mappedWrites c s block) := by
  apply callStore _ (tdSlice ok geo 32 8 (by decide)) geo (by simpa only [space_memStore] using view)
  apply callStore _ (tdSlice ok geo 16 16 (by decide)) geo (by simpa only [space_memStore] using view)
  apply callStore _ (tdSlice ok geo 136 8 (by decide)) geo (by simpa only [space_memStore] using view)
  apply callStore _ (tdSlice ok geo 168 8 (by decide)) geo (by simpa only [space_memStore] using view)
  exact callStore _ (tdSlice ok geo 48 4 (by decide)) geo view fr

private theorem postKept {img : Image KernelData} {rs} (o : Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (initTlsMappedSpec img s).post c {o with store := k} rs) := by
  rintro k file opened st dl tm hf ht hd ⟨addr,mapped,y,arch,pending,alloc,hrs,madeArea,madeTid,
    fs,sp,regs,tag,self,link,prev,next,sys,detach,robust,locale,count,flag,head,size,align,cnt,im,len,
    ms,ma,off,stk,copied,⟨tid,cur,fr,word⟩⟩
  exact ⟨addr,mapped,y,arch,pending,alloc,hrs,madeArea,madeTid,fs,sp,regs,tag,self,link,prev,next,sys,
    detach,robust,locale,count,flag,head,size,align,cnt,im,len,ms,ma,off,stk,copied,
    ⟨tid,cur,CallsKeptApart.expiredKernel fr _ _ _ _ _ hf ht hd,word⟩⟩

private theorem finish_returned_expiredKernel {code : X86.UserProcess.CodeMap} {n}
    {body : X86Proofs.VM.Body KernelData n} (hl : ExpiryLocal code body)
    {args : Values Value n} {m : KernelData} {o : Output Value KernelData Reg.count}
    (h : body.eval (dialect code) args m = .returned o) (file state deadline time) :
    body.eval (dialect code) args (expiredKernel m file state deadline time) =
      .returned {o with store := expiredKernel o.store file state deadline time} ∧
    o.store = {m with backing := o.store.backing} := by
  induction body generalizing m with
  | terminate term =>
    cases term with
    | br => contradiction
    | call => contradiction
    | condBr =>
      simp only [Block.eval, Terminator.eval] at h
      split at h <;> contradiction
    | switchBr | switchCall =>
      simp only [Block.eval, Terminator.eval] at h
      split at h <;> contradiction
    | ret =>
      cases h
      exact ⟨rfl, rfl⟩
  | letOp op operands next ih =>
    obtain ⟨comm, kept, localNext⟩ := hl
    simp only [Block.eval, dialect] at h ⊢
    cases he : op.eval code (args.select operands) m with
    | none => rw [he] at h; contradiction
    | some result =>
      obtain ⟨val, m'⟩ := result
      simp only [he] at h
      rw [comm, he]
      obtain ⟨shift, eq⟩ := ih localNext h
      exact ⟨shift, eq.trans (by rw [kept _ _ _ _ he])⟩

private theorem segment_returnedOut {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {mayFault : Bool} {S : CallsSpec mayFault} {c : S.Ctx} {s : List (Frame KernelData)} {tid : Tid}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} {rs}
    {u : Thread KernelData} {F : Func KernelData} {o : Output Value KernelData Reg.count}
    (hf : img.func u.fn = some F) (last : ¬u.index + 1 < (F.counts u.label).length)
    (loc : ExpiryLocalImage img → ExpiryLocal img.code u.cursor.body) (hs : u.stack = s)
    (hout : u.cursor.finish (dialect img.code) = .returned o) (post : S.post c o rs)
    (kept : ∀ out : Output Value KernelData Reg.count,
      ExpiryKeeps (fun k => S.post c {out with store := k} rs)) :
    CallsSegment L tid obs (fun acc' v => CallsEnd (K := K) img S c s tid obs acc acc' v ∧
        ∃ out, v.cursor.finish (dialect img.code) = .returned out) 0
      (acc ++ callsObserved obs rs) u := by
  let I := fun (_ : Nat) (a : List α) (v : Thread KernelData) =>
    img.func v.fn = some F ∧ ¬v.index + 1 < (F.counts v.label).length ∧ v.stack = s ∧
    (ExpiryLocalImage img → ExpiryLocal img.code v.cursor.body) ∧
    a = acc ++ callsObserved obs rs ∧ ∃ out, v.cursor.finish (dialect img.code) = .returned out ∧
      S.post c out rs
  refine ⟨I, ?_, ?_, hf, last, hs, loc, rfl, o, hout, post⟩
  · rintro n a v ⟨hF, hlast, hstack, _, ha, out, hret, hp⟩
    exact .inl ⟨CallsEnd.of_returnThread ⟨F, hF, hlast, hstack, hret⟩ hp ha, out, hret⟩
  · rintro hi n a v file opened state deadline time ⟨hF, hlast, hstack, hl, ha, out, hret, hp⟩ hfile ht hd
    obtain ⟨shift, backing⟩ := finish_returned_expiredKernel (hl hi) hret file state deadline time
    refine ⟨hF, hlast, hstack, hl, ha, _, shift, kept out _ _ _ _ _ _ ?_ ht hd hp⟩
    exact (congrArg (fun k : KernelData => k.openFiles.openFiles.get? file) backing).trans hfile

private theorem returnSegment {img : Image KernelData} {π : Placement} {K : Knows} {L : Lifting img K}
    {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} {rs v m stack} {o : Output Value KernelData Reg.count}
    (hf : img.func "__init_tls" = some (ir π)) (eval : (b28 π).eval (dialect img.code) v m = .returned o)
    (post : (initTlsMappedSpec img s).post c o rs) :
    CallsSegment L tid obs (fun acc' u => CallsEnd (K := K) img (initTlsMappedSpec img s) c stack tid obs acc acc' u ∧
        ∃ out, u.cursor.finish (dialect img.code) = .returned out) 32
      (acc ++ callsObserved obs rs) (tpBlock 28 (b28 π) v m stack) := by
  let start := tpBlock 28 (b28 π) v m []
  have block : start.blockStep img = .done o := by
    rw [Thread.blockStep_enter hf, eval]; rfl
  obtain ⟨n,u,bound,path,name,stackEq,done⟩ := before_transfer start hf
  have h := done.trans block
  have found : img.func u.fn = some (ir π) := name ▸ hf
  have last : ¬u.index+1 < ((ir π).counts u.label).length := by
    intro inside
    rw [Thread.step_inside found inside] at h
    split at h <;> contradiction
  rw [Thread.step_last found last] at h
  have hout := (Thread.transfer_eq_done h).2
  have loc (hi : ExpiryLocalImage img) : ExpiryLocal img.code start.cursor.body := hi _ _ 28 _ hf rfl
  have tail := segment_returnedOut (L := L) (tid := tid) (s := stack) (S := initTlsMappedSpec img s)
    (c := c) (obs := obs) (acc := acc) (u := u.withStack (u.stack ++ stack)) found last
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by simp only [Thread.withStack_stack,stackEq,start,List.nil_append]) hout post postKept
  change n ≤ 12 at bound
  exact (CallsInvariant.steps (t := start.withStack (start.stack ++ stack)) loc (path.append stack)
    tail).mono (by omega)

end Post

section Tail

private theorem finishSegment {img : Image KernelData} {π : Placement} {K : Knows} {L : Lifting img K}
    {tid : Tid} {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {c : InitTlsCall} {y : KernelState} {addr : Nat} {base : KernelData}
    {v m heap before set last scope stack} {arch pending : KernelState}
    (hf : img.func "__init_tls" = some (ir π)) (placed : code.Placed π img.code)
    (ok : MappedOk c (InitTlsSyms.of π) img.code)
    (alloc : c.Allocated (InitTlsSyms.of π) y addr base)
    (cur : c.mem.current = some tid) (bcur : base.current = some tid)
    (geo : MappedTpOk c (InitTlsSyms.of π) img.code base (BitVec.ofNat 64 addr))
    (copied : MappedAfterCopy c (InitTlsSyms.of π) base (BitVec.ofNat 64 addr) tid v m)
    (area : CallsKeptApart (tpCallStore m (mappedTd c (InitTlsSyms.of π) (BitVec.ofNat 64 addr))
      (c.rsp-24) (π.pc code 88)) heap tid id [])
    (times : VM.TimersExpired (mPrepare (InitTlsSyms.of π)
      (mappedTd c (InitTlsSyms.of π) (BitVec.ofNat 64 addr)) heap) before)
    (call : PhaseChanged before pending.external tid)
    (reg : ClearChildTidSet pending.external set tid (π.sym "__thread_list_lock"))
    (resume : PhaseChanged set last tid)
    (madeArea : MadeCall arch ArchPrctl.number
      (fun a => a.arg1 = 0x1002 ∧ a.arg2 = mappedTd c (InitTlsSyms.of π) (BitVec.ofNat 64 addr)))
    (madeTid : MadeCall pending SetTidAddress.number (fun a => a.arg1 = π.sym "__thread_list_lock"))
    (rax : scope[0] = ⟨64, BitVec.ofNat 64 tid.val⟩)
    (rbx : scope[3].get 64 = mappedTd c (InitTlsSyms.of π) (BitVec.ofNat 64 addr))
    (rsp : scope[4].get 64 = c.rsp-24)
    (fs : scope[53] = ⟨64,mappedTd c (InitTlsSyms.of π) (BitVec.ofNat 64 addr)⟩)
    (saved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args scope) :
    CallsSegment L tid obs (fun acc' u =>
        CallsEnd (K := K) img (initTlsMappedSpec img (InitTlsSyms.of π)) c stack tid obs acc acc' u ∧
          ∃ out, u.cursor.finish (dialect img.code) = .returned out)
      32 (((acc ++ obs y (.reply [.value addr])) ++ obs arch (.reply [])) ++ obs pending (.reply []))
      (tpBlock 28 (b28 π) scope last stack) := by
  let s := InitTlsSyms.of π
  let block := BitVec.ofNat 64 addr
  let td := mappedTd c s block
  let final := mFinish c s td tid last
  have pre := preArea placed ok geo bcur copied
  have areaFrame := callsKeptApart_join pre.frame area
  obtain ⟨_, _, view⟩ := afterAreaReady areaFrame geo.ready bcur
  have prepared := prepareFrame ok geo view areaFrame
  obtain ⟨_, prepCur, prepView⟩ := afterAreaReady prepared geo.ready bcur
  obtain ⟨clearFrame, space, loads⟩ := afterTid prepared prepCur times call reg resume
  have lastSpace := space.trans prepView
  have startSpace := (afterAreaReady copied.frame geo.ready bcur).2.2
  have chain : TpStores c s base block m final (π.pc code 88) tid :=
    ⟨heap, last, view, lastSpace, areaLoads area, fun p n _ => loads p n, rfl⟩
  have rd := tpReadback ok geo copied startSpace chain
  obtain ⟨o, eval, eq, ofs, osp, keep, tag⟩ :=
    finishEval placed ok geo lastSpace rax rbx rsp fs saved rd.rbx rd.ret
  let rs : List (KernelState × Decision) :=
    [(y, .reply [.value addr]), (arch,.reply []), (pending,.reply [])]
  have post : (initTlsMappedSpec img s).post c o rs := by
    refine ⟨addr, base, y, arch, pending, alloc, rfl, madeArea, madeTid, ?_⟩
    apply rd.returned eq ofs osp keep tag
    refine ⟨tid, cur, ?_, ?_⟩
    · rw [eq]; exact finishFrame ok geo lastSpace clearFrame
    · rw [eq]; exact rd.tidWord
  simpa only [rs,callsObserved,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    using returnSegment (tid := tid) (obs := obs) (acc := acc) (L := L) (stack := stack) hf eval post

end Tail

theorem mappedThreadPointer_segment {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn, π⟩) (placed : code.Placed π img.code)
    (env : initTlsEnv.HoldsCalls img π) (c : InitTlsCall) (ok : MappedOk c (InitTlsSyms.of π) img.code)
    {y : KernelState} {addr : Nat} {base : KernelData}
    (alloc : c.Allocated (InitTlsSyms.of π) y addr base)
    (tid : Tid) (cur : c.mem.current = some tid) (bcur : base.current = some tid)
    (balone : TaskAlone base tid)
    (geo : MappedTpOk c (InitTlsSyms.of π) img.code base (BitVec.ofNat 64 addr))
    (v : Values Value Reg.count) (m : KernelData)
    (after : MappedAfterCopy c (InitTlsSyms.of π) base (BitVec.ofNat 64 addr) tid v m)
    (stack : List (Frame KernelData)) {K : Knows} (L : Lifting img K) (α : Type)
    (obs : KernelState → Decision → List α) (acc : List α) :
    CallsSegment L tid obs (fun acc' u =>
        CallsEnd (K := K) img (initTlsMappedSpec img (InitTlsSyms.of π)) c stack tid obs acc acc' u ∧
          ∃ out, u.cursor.finish (dialect img.code) = .returned out)
      (initTlsThreadPointerBudget img) (acc ++ obs y (.reply [.value addr]))
      ⟨"__init_tls", 22, 0, ⟨v, b22 π, m⟩, stack⟩ := by
  let s := InitTlsSyms.of π
  let block := BitVec.ofNat 64 addr
  let td := mappedTd c s block
  let sp := c.rsp - 24
  let pc := π.pc code 88
  let pushed := tpCallStore m td sp pc
  let acc₀ := acc ++ obs y (.reply [.value addr])
  let Q := fun acc' u =>
    CallsEnd (K := K) img (initTlsMappedSpec img s) c stack tid obs acc acc' u ∧
      ∃ out, u.cursor.finish (dialect img.code) = .returned out
  let start := tpBlock 22 (b22 π) v m stack
  have hf := Image.func_of_entry entry
  have ⟨⟨_, area, _⟩, _⟩ := env
  change SatisfiesCalls img "__set_thread_area" setThreadAreaSpec at area
  have lowTd : td.toNat < Memory.Range.taskSize := by
    obtain ⟨_, top⟩ := tdFits ok geo
    have := geo.top
    change td.toNat + 0xb0 ≤ block.toNat + (c.tlsSize s).toNat at top
    change block.toNat + (c.tlsSize s).toNat ≤ Memory.Range.taskSize at this
    omega
  have prepared := preArea placed ok geo bcur after
  obtain ⟨args, blockStep, rbxArg, arg, rsp, keep⟩ := areaCallBlock hf v m stack td sp after.td
    after.rsp prepared.self prepared.vector prepared.alignment prepared.push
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
    rw [name,sameStack]; exact transfer.trans blockStep
  have argVal : args[7].get 64 = td := by rw [arg,Value.get_mk64]
  have argSp : args[4].get 64 = sp-8 := by rw [rsp,Value.get_mk64]
  have pre : setThreadAreaSpec.pre (args,pushed) args pushed := by
    refine ⟨rfl,rfl,prepared.ready,?_,?_⟩
    · rw [argSp]; exact prepared.read
    · rw [argSp,prepared.word]; exact prepared.low
  refine (CallsInvariant.steps (b := 1 + callsBudget img "__set_thread_area" setThreadAreaSpec 0 + 1 + 41)
    atStart path ?_).mono (by change j + _ ≤ 64 + callsBudget img "__set_thread_area" setThreadAreaSpec 0; omega)
  apply SatisfiesCalls.call_cont (Q := Q) (b := 41) area (c := (args,pushed)) (by exact Nat.zero_le _)
    pre prepared.current (prepared.frame.taskAlone balone) atCall move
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
    have areaKept := callsKeptApart_join prepared.frame areaFrame
    have areaState := afterAreaReady areaKept geo.ready bcur
    have prepKept := prepareFrame ok geo areaState.2.2 areaKept
    have prepState := afterAreaReady prepKept geo.ready bcur
    have flag : Writable img.code heap s.libc 1 :=
      writeView areaState.2.2 (geo.written _ (Region.libcFlag.mem c s block)).2.1
    have detach : Writable img.code enabled (td+56) 4 :=
      writeView (by simpa only [enabled,space_memStore] using areaState.2.2)
        ((tdSlice ok geo 56 4 (by decide)).write geo)
    have oBase : o.values[3].get 64 = td :=
      (congrArg (Value.get 64) ((saved 3 (by decide)).trans rbxArg)).trans (Value.get_mk64 td)
    have oRsp : o.values[4].get 64 = sp := by rw [oSp,argSp,Value.get_mk64]; bv_omega
    obtain ⟨w, prep, nr, lock, later⟩ := tidSetupPath hf placed o.values heap stack td fs.1 oBase
      flag detach
    let history := acc₀ ++ obs arch (.reply [])
    change CallsSegment L tid obs Q 41 (acc₀ ++ callsObserved obs [(arch, .reply [])]) _
    have seen : acc₀ ++ callsObserved obs [(arch, .reply [])] = history := by
      simp [callsObserved, history]
    rw [seen]
    apply CallsInvariant.steps (b := 34) (fun loc => loc _ _ 23 _ hf rfl) prep
    apply tidSegment (b := 32) entry prepState.1 (ok.tidBound tid cur) nr lock
    intro pending before set last scope timers call updated resumed madeTid result registered
    have kept := later.trans registered
    have r3 : scope[3].get 64 = td := (congrArg (Value.get 64) (kept 3 (by decide))).trans oBase
    have r4 : scope[4].get 64 = sp := (congrArg (Value.get 64) (kept 4 (by decide))).trans oRsp
    have r53 : scope[53] = ⟨64,td⟩ := (kept 53 (by decide)).trans fs.2
    have preserved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args scope :=
      ((after.saved.trans (keep.mono (by decide))).trans (saved.mono (by decide))).trans
        (kept.mono (by decide))
    exact finishSegment hf placed ok alloc cur bcur geo after areaFrame timers call updated resumed
      madeArea madeTid result r3 r4 r53 preserved
  · intro _ _ _ noExit
    exact False.elim noExit

end LinuxUserProofs.Musl.InitTls.MappedThreadPointer
