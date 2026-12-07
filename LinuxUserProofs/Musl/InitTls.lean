import Elf.Basic
import Elf.Gnu
import Elf.Layout
import LinuxUserProofs.Musl.SetThreadArea
import LinuxUserProofs.VM.LastExitReady
import LinuxUserProofs.VM.CallCompose
import LinuxUserProofs.VM.RunPrefix
import LinuxUserProofs.VM.StoreRepair
import LinuxUserProofs.Step.Growth.PushFault

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open LinuxUserProofs.Musl.InitTls.Generated

structure InitTlsSyms where
  libc : BitVec 64
  mainTls : BitVec 64
  builtinTls : BitVec 64
  threadListLock : BitVec 64
  sysinfo : BitVec 64
  defaultStacksize : BitVec 64
  dynamic : BitVec 64

def InitTlsSyms.of (π : Placement) : InitTlsSyms where
  libc := π.sym "__libc"
  mainTls := π.sym "main_tls"
  builtinTls := π.sym "builtin_tls"
  threadListLock := π.sym "__thread_list_lock"
  sysinfo := π.sym "__sysinfo"
  defaultStacksize := π.sym "__default_stacksize"
  dynamic := π.sym "_DYNAMIC"

structure Phdr where
  addr : BitVec 64
  type : BitVec 32
  vaddr : BitVec 64
  filesz : BitVec 64
  memsz : BitVec 64
  align : BitVec 64
  deriving DecidableEq

noncomputable abbrev loadField (m : KernelData) (a : BitVec 64) (f : Elf.Field) : BitVec (8 * f.width) :=
  memLoad m (a + BitVec.ofNat 64 f.offset) (8 * f.width)

def PhdrsAt (m : KernelData) (phdr stride : BitVec 64) (ps : List Phdr) : Prop :=
  ∀ i (hi : i < ps.length), ps[i].addr = phdr + BitVec.ofNat 64 i * stride ∧
    Readable m ps[i].addr 56 ∧ memLoad m ps[i].addr 32 = ps[i].type ∧
    loadField m ps[i].addr Elf.p_vaddr = ps[i].vaddr ∧ loadField m ps[i].addr Elf.p_filesz = ps[i].filesz ∧
    loadField m ps[i].addr Elf.p_memsz = ps[i].memsz ∧ loadField m ps[i].addr Elf.p_align = ps[i].align

theorem phdrsAt_layout :
    Elf.programHeaderSize = 56 ∧ Elf.p_type.offset = 0 ∧ 8 * Elf.p_type.width = 32 := by decide

def PT_PHDR : Nat := 6

def DEFAULT_STACK_MAX : BitVec 64 := 0x800000

def scanPhdr (phdrAux dynamic : BitVec 64) (acc : BitVec 64 × Option Phdr × BitVec 32) (p : Phdr) :
    BitVec 64 × Option Phdr × BitVec 32 :=
  if p.type = BitVec.ofNat 32 PT_PHDR then (phdrAux - p.vaddr, acc.2)
  else if p.type = BitVec.ofNat 32 Elf.PT_DYNAMIC then
    (if dynamic ≠ 0 then dynamic - p.vaddr else acc.1, acc.2)
  else if p.type = BitVec.ofNat 32 Elf.PT_TLS then
    (acc.1, if p.addr = 0 then none else some p, acc.2.2)
  else if p.type = BitVec.ofNat 32 Elf.PT_GNU_STACK ∧ acc.2.2.setWidth 64 < p.memsz then
    (acc.1, acc.2.1, (if DEFAULT_STACK_MAX < p.memsz then DEFAULT_STACK_MAX else p.memsz).setWidth 32)
  else acc

def scanPhdrs (phdrAux dynamic : BitVec 64) (stack : BitVec 32) (ps : List Phdr) :
    BitVec 64 × Option Phdr × BitVec 32 :=
  ps.foldl (scanPhdr phdrAux dynamic) (0, none, stack)

def tlsRound (image size align : BitVec 64) : BitVec 64 :=
  size + ((-size - image) &&& (align - 1))

def tlsAlign (align : BitVec 64) : BitVec 64 :=
  if align < 8 then 8 else align

def tlsSizeOf (size align : BitVec 64) : BitVec 64 :=
  (216 + size + align + 7) &&& -8

def builtinTlsSize : Nat := 336

def TlsFitsBuiltin (builtin size align len : BitVec 64) : Prop :=
  (tlsSizeOf size align).toNat ≤ builtinTlsSize ∧
    builtin.toNat + builtinTlsSize ≤ Syscalls.Memory.Range.taskSize ∧
    builtin.toNat + 16 + size.toNat ≤ (tlsTd builtin (tlsSizeOf size align) align).toNat ∧
    (tlsTd builtin (tlsSizeOf size align) align).toNat + 0xb0 ≤ builtin.toNat + builtinTlsSize ∧
    len.toNat ≤ size.toNat

instance (builtin size align len : BitVec 64) : Decidable (TlsFitsBuiltin builtin size align len) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure InitTlsCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  phdrs : List Phdr

namespace InitTlsCall

variable (c : InitTlsCall) (s : InitTlsSyms)

abbrev rsp : BitVec 64 := c.args[4].get 64

abbrev aux : BitVec 64 := c.args[7].get 64

noncomputable abbrev auxPhdr : BitVec 64 := memLoad c.mem (c.aux + 24) 64

noncomputable abbrev auxPhent : BitVec 64 := memLoad c.mem (c.aux + 32) 64

noncomputable abbrev auxPhnum : BitVec 64 := memLoad c.mem (c.aux + 40) 64

noncomputable def scan : BitVec 64 × Option Phdr × BitVec 32 :=
  scanPhdrs c.auxPhdr s.dynamic (memLoad c.mem s.defaultStacksize 32) c.phdrs

noncomputable def tls : Option Phdr := (c.scan s).2.1

noncomputable def stackSize : BitVec 32 := (c.scan s).2.2

noncomputable def image : BitVec 64 :=
  match c.tls s with
  | some p => (c.scan s).1 + p.vaddr
  | none => memLoad c.mem (s.mainTls + 8) 64

noncomputable def len : BitVec 64 :=
  match c.tls s with
  | some p => p.filesz
  | none => memLoad c.mem (s.mainTls + 16) 64

noncomputable def memsz : BitVec 64 :=
  match c.tls s with
  | some p => p.memsz
  | none => memLoad c.mem (s.mainTls + 24) 64

noncomputable def alignIn : BitVec 64 :=
  match c.tls s with
  | some p => p.align
  | none => memLoad c.mem (s.mainTls + 32) 64

noncomputable def size : BitVec 64 := tlsRound (c.image s) (c.memsz s) (c.alignIn s)

noncomputable def align : BitVec 64 := tlsAlign (c.alignIn s)

noncomputable def tlsSize : BitVec 64 := tlsSizeOf (c.size s) (c.align s)

noncomputable def td : BitVec 64 := tlsTd s.builtinTls (c.tlsSize s) (c.align s)

noncomputable def tlsCnt : BitVec 64 :=
  if (c.tls s).isSome then 1 else memLoad c.mem (s.libc + 40) 64

noncomputable def tlsHead : BitVec 64 :=
  if (c.tls s).isSome then s.mainTls else memLoad c.mem (s.libc + 16) 64

noncomputable def mods : List TlsModule :=
  if (c.tls s).isSome then [⟨s.mainTls, c.image s, c.len s, c.size s⟩] else []

def writes : List Range :=
  [(c.rsp - 80, 80), (s.libc, 1), (s.libc + 0x10, 0x20), (s.mainTls, 48), (s.defaultStacksize, 4),
    (s.builtinTls, builtinTlsSize)]

noncomputable def reads : List Range :=
  [(c.rsp, 8), (c.aux + 24, 24), (s.sysinfo, 8)] ++ c.phdrs.map (fun p => (p.addr, Elf.programHeaderSize)) ++
    (if (c.tls s).isSome then [(c.image s, (c.len s).toNat)] else [])

end InitTlsCall

def InitTlsCall.ctxSize (c : InitTlsCall) : Nat := c.phdrs.length

theorem InitTlsCall.copySize_le (c : InitTlsCall) (s : InitTlsSyms)
    (h : TlsFitsBuiltin s.builtinTls (c.size s) (c.align s) (c.len s))
    (args : CFG.Values Value Reg.count) (m : KernelData) :
    CopyTlsCall.ctxSize ⟨args, m, c.mods s⟩ ≤ 1 + builtinTlsSize := by
  obtain ⟨_, _, h3, h4, h5⟩ := h
  unfold CopyTlsCall.ctxSize InitTlsCall.mods
  split
  · simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    unfold builtinTlsSize at *
    omega
  · simp

noncomputable def InitTlsCall.mappedSize (c : InitTlsCall) (s : InitTlsSyms) : Nat :=
  c.phdrs.length + CopyTlsCall.ctxSize ⟨c.args, c.mem, c.mods s⟩

theorem InitTlsCall.copySize_le_mappedSize (c : InitTlsCall) (s : InitTlsSyms)
    (v : CFG.Values Value Reg.count) (m : KernelData) :
    CopyTlsCall.ctxSize ⟨v, m, c.mods s⟩ ≤ c.mappedSize s :=
  Nat.le_add_left _ _

def InitTlsCall.staticWrites (c : InitTlsCall) (s : InitTlsSyms) : List Range :=
  (c.writes s).dropLast

structure TlsNeedsMapping (s : InitTlsSyms) (code : CodeMap) (c : InitTlsCall) : Prop where
  large : builtinTlsSize < (c.tlsSize s).toNat
  request : Syscalls.Memory.Range.byteLength (c.tlsSize s) ≤ Syscalls.Memory.Range.taskSize
  module : (c.tls s).isSome
  length : (c.len s).toNat ≤ (c.size s).toNat
  space : c.mem.currentSpace?.isSome
  zeroPage : (Memory.space c.mem).mapping? 0 = none
  execReset : ∃ task, c.mem.currentTask? = some task ∧ task.robustHead = 0 ∧ task.clearChildTid = 0
  codeMapped : ∀ x ∈ code, (Memory.location (Memory.space c.mem) x.1.toNat).isSome
  fresh : ∀ a cell, Memory.location (Memory.space c.mem) a = some cell →
    cell.1 < c.mem.backing.nextPage
  fits : ∀ (block : BitVec 64), block.toNat % BackingStore.pageSize = 0 →
    block.toNat + (c.tlsSize s).toNat ≤ Syscalls.Memory.Range.taskSize →
    let td := tlsTd block (c.tlsSize s) (c.align s)
    block.toNat + 16 + (c.size s).toNat ≤ td.toNat ∧
      td.toNat + 0xb0 ≤ block.toNat + (c.tlsSize s).toNat

structure InitTlsOk (s : InitTlsSyms) (code : CodeMap) (c : InitTlsCall)
    (layout : Prop := TlsFitsBuiltin s.builtinTls (c.size s) (c.align s) (c.len s))
    (writes : List Range := c.writes s) : Prop where
  df : c.args[22].get 1 = 0
  wide : ∀ i : Fin Reg.count, i ∈ [3, 5, 12, 13] → c.args[i] = ⟨64, c.args[i].get 64⟩
  aligned : (c.rsp + 8).toNat % 16 = 0
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  ret : Readable c.mem c.rsp 8
  retLow : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit
  aux : Readable c.mem (c.aux + 24) 24
  phdrs : PhdrsAt c.mem c.auxPhdr c.auxPhent c.phdrs
  phnum : c.phdrs.length = c.auxPhnum.toNat
  sysinfo : Readable c.mem s.sysinfo 8
  image : (c.tls s).isSome → Readable c.mem (c.image s) (c.len s).toNat
  written : ∀ w ∈ writes, Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2 ∧
    DestinationInjective c.mem w.1 w.2
  writesApart : writes.Pairwise fun w w' => Apart c.mem w.1 w.2 w'.1 w'.2
  readsApart : ∀ r ∈ c.reads s, ∀ w ∈ writes, Apart c.mem r.1 r.2 w.1 w.2
  mainTls : s.mainTls ≠ 0
  chain : if (c.tls s).isSome then memLoad c.mem s.mainTls 64 = 0
    else memLoad c.mem (s.libc + 16) 64 = 0
  fits : layout
  ready : CallsReady c.mem
  tidBound : ∀ t, c.mem.current = some t → t.val ≤ pidMaxLimit

def InitTlsCall.ReturnedAt (c : InitTlsCall) (s : InitTlsSyms) (block : BitVec 64)
    (o : CFG.Output Value KernelData Reg.count) (effects : Prop) : Prop :=
  let td := tlsTd block (c.tlsSize s) (c.align s)
  o.values[53] = ⟨64, td⟩ ∧ o.values[4] = ⟨64, c.rsp + 8⟩ ∧
    VM.RegistersPreserved calleeSavedButFs c.args o.values ∧
    o.tag = some ⟨64, memLoad c.mem c.rsp 64⟩ ∧
    memLoad o.store (td) 64 = td ∧ memLoad o.store (td + 8) 64 = block ∧
    memLoad o.store (td + 0x10) 64 = td ∧ memLoad o.store (td + 0x18) 64 = td ∧
    memLoad o.store (td + 0x20) 64 = memLoad c.mem s.sysinfo 64 ∧
    memLoad o.store (td + 0x38) 32 = 2 ∧
    memLoad o.store (td + 0x88) 64 = td + 0x88 ∧
    memLoad o.store (td + 0xa8) 64 = s.libc + 0x38 ∧
    memLoad o.store block 64 = c.tlsCnt s ∧
    memLoad o.store s.libc 8 = 1 ∧ memLoad o.store (s.libc + 0x10) 64 = c.tlsHead s ∧
    memLoad o.store (s.libc + 0x18) 64 = c.tlsSize s ∧
    memLoad o.store (s.libc + 0x20) 64 = c.align s ∧
    memLoad o.store (s.libc + 0x28) 64 = c.tlsCnt s ∧
    memLoad o.store (s.mainTls + 8) 64 = c.image s ∧
    memLoad o.store (s.mainTls + 0x10) 64 = c.len s ∧
    memLoad o.store (s.mainTls + 0x18) 64 = c.size s ∧
    memLoad o.store (s.mainTls + 0x20) 64 = c.align s ∧
    memLoad o.store (s.mainTls + 0x28) 64 = c.size s ∧
    memLoad o.store s.defaultStacksize 32 = c.stackSize s ∧
    ((c.tls s).isSome → memLoad o.store (block + 8) 64 = td - c.size s ∧
      ∀ i < (c.len s).toNat, memLoad o.store (td - c.size s + BitVec.ofNat 64 i) 8 =
        memLoad c.mem (c.image s + BitVec.ofNat 64 i) 8) ∧
    effects

def initTlsSpec (s : InitTlsSyms) (code : CodeMap) : VM.CallsSpec where
  Ctx := InitTlsCall
  pre c args m := args = c.args ∧ m = c.mem ∧ InitTlsOk s code c
  size c := c.ctxSize
  post c o rs := c.ReturnedAt s s.builtinTls o (
    (∃ t, c.mem.current = some t ∧ CallsKeptApart c.mem o.store t (fun task => { task with clearChildTid := s.threadListLock })
        (c.writes s) ∧
      memLoad o.store (c.td s + 0x30) 32 = BitVec.ofNat 32 t.val) ∧
    ∃ s₁ s₂, rs = [(s₁, .reply []), (s₂, .reply [])] ∧
      MadeCall s₁ ArchPrctl.number (fun a => a.arg1 = 0x1002 ∧ a.arg2 = c.td s) ∧
      MadeCall s₂ SetTidAddress.number (fun a => a.arg1 = s.threadListLock))

def tlsMmapArgs (len : BitVec 64) : RawArguments := ⟨0, len, 3, 0x22, -1, 0⟩

def TlsMmapReturned (c : InitTlsCall) (s : InitTlsSyms) (y : KernelState) (answers : List Answer)
    (word : BitVec 64) (kernel : KernelData) : Prop :=
  MadeCall y Syscalls.Memory.Mmap.number (· = tlsMmapArgs (c.tlsSize s)) ∧
  Syscalls.execute y.external Syscalls.Memory.Mmap.number (tlsMmapArgs (c.tlsSize s)) answers
    profileCpu = .ok ⟨.returns word, kernel, []⟩

def InitTlsCall.Allocated (c : InitTlsCall) (s : InitTlsSyms) (y : KernelState)
    (addr : Nat) (mapped : KernelData) : Prop :=
  let block := BitVec.ofNat 64 addr
  let args := Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs (c.tlsSize s))
  TlsMmapReturned c s y [.value addr] block mapped ∧
    args.Candidate (Memory.space y.external) y.external.placementFloor addr ∧
    Syscalls.Memory.Mmap.validate (Memory.space y.external) y.external.capMmapFloor args addr = none ∧
    mapped = y.external.mapFreshPages ((y.external.currentTask?.map (·.space)).getD default) (addr / BackingStore.pageSize)
      (Syscalls.Memory.Range.pageCount (c.tlsSize s)) args.permissions .privateAnonymous false ∧
    ∃ t, c.mem.current = some t ∧ CallsKeptApart c.mem y.external t id (c.staticWrites s)

theorem InitTlsCall.Allocated.noExternalZombie {c : InitTlsCall} {s : InitTlsSyms}
    {y : KernelState} {addr : Nat} {mapped returned : KernelData} {tid : Tid}
    (allocated : c.Allocated s y addr mapped) (phase : PhaseChanged mapped returned tid)
    (hz : NoExternalZombie y.external) : NoExternalZombie returned := by
  obtain ⟨_, _, _, rfl, _⟩ := allocated
  exact hz.of_processes phase.processes

def TlsMmapLowFault (K : Knows) (img : Image KernelData) (c : InitTlsCall) (s : InitTlsSyms)
    (tid : Tid) (u : Thread KernelData) (rs : List (KernelState × Decision)) : Prop :=
  ∃ (y : KernelState) (e : Errno) (ρ : Placement) (h : StoreFaultThread K img tid u),
    rs = [(y, .reply [.error e])] ∧ TlsMmapReturned c s y [.error e] e.result y.external ∧
    (e.result + 8).toNat + 8 ≤ BackingStore.pageSize ∧
    img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩ ∧
    u.fn = "__copy_tls" ∧ u.label = 1 ∧ u.index = 4 ∧
    h.pc = ρ.base + 0x44 ∧ h.form = .dtv (e.result + 16) ∧ h.task.clearChildTid = 0

noncomputable def initTlsMappedSpec (img : Image KernelData) (s : InitTlsSyms) : VM.CallsSpec true where
  Ctx := InitTlsCall
  pre c args m := args = c.args ∧ m = c.mem ∧
    InitTlsOk s img.code c (TlsNeedsMapping s img.code c) (c.staticWrites s)
  fault K c tid u rs := TlsMmapLowFault K img c s tid u rs
  size c := c.mappedSize s
  post c o rs := ∃ addr mapped y fs tid,
    let block := BitVec.ofNat 64 addr
    let td := tlsTd block (c.tlsSize s) (c.align s)
    c.Allocated s y addr mapped ∧
      rs = [(y, .reply [.value addr]), (fs, .reply []), (tid, .reply [])] ∧
      MadeCall fs ArchPrctl.number (fun a => a.arg1 = 0x1002 ∧ a.arg2 = td) ∧
      MadeCall tid SetTidAddress.number (fun a => a.arg1 = s.threadListLock) ∧
      c.ReturnedAt s block o (∃ t, c.mem.current = some t ∧
        CallsKeptApart mapped o.store t (fun task => { task with clearChildTid := s.threadListLock })
          (c.staticWrites s ++ [(block, (c.tlsSize s).toNat)]) ∧
        memLoad o.store (td + 0x30) 32 = BitVec.ofNat 32 t.val)
  exit c tid u rs := ∃ addr mapped y fs k,
    let td := tlsTd (BitVec.ofNat 64 addr) (c.tlsSize s) (c.align s)
    c.Allocated s y addr mapped ∧ rs = [(y, .reply [.value addr]), (fs, .reply [])] ∧
      (∃ a, MadeCall fs ArchPrctl.number (· = a) ∧ a.arg1 = 0x1002 ∧ a.arg2 = td ∧
        Syscalls.execute fs.external ArchPrctl.number a [] profileCpu =
          .ok ⟨.returns Errno.EPERM.result, k, []⟩) ∧
      u.fn = "__init_tls" ∧ u.label = 30 ∧ HltThread img tid (fun _ => True) u

abbrev TlsMmapMayFail (len : BitVec 64) (e : Errno) : Prop :=
  (Syscalls.Memory.Mmap.Form.ofAnonymous (.decode (tlsMmapArgs len))).mayFailWith
    (.decode (tlsMmapArgs len)) e = true

theorem tlsMmap_form (len : BitVec 64) :
    Syscalls.Memory.Mmap.Form.ofAnonymous (.decode (tlsMmapArgs len)) = .anonymousPrivate ∧
      (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs len)).offset.toNat %
        BackingStore.pageSize = 0 := by
  refine ⟨?_, rfl⟩
  change (if (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).mappingType ==
    Syscalls.Memory.Mmap.Arguments.MAP_PRIVATE then _ else _) = _
  rw [ite_eq_left (by decide +kernel)]

abbrev TlsMmapErrno (e : Errno) : Prop :=
  e ∈ [Errno.ENOMEM, Errno.EINVAL, Errno.EPERM, Errno.EACCES]

theorem tlsMmapMayFail_iff {len : BitVec 64} {e : Errno} :
    TlsMmapMayFail len e ↔ TlsMmapErrno e := by
  obtain ⟨form, off⟩ := tlsMmap_form len
  unfold TlsMmapMayFail Syscalls.Memory.Mmap.Form.mayFailWith
  rw [form, off]
  simp only [Syscalls.Memory.Mmap.Form.admitsRestart, Bool.true_and,
    Syscalls.Memory.Mmap.listedOrNotYet, Syscalls.Memory.Mmap.Form.failureErrnos?,
    bne_self_eq_false, Bool.or_false, List.contains_eq_mem, decide_eq_true_eq]

theorem TlsMmapMayFail.restart {len : BitVec 64} {e : Errno} (h : TlsMmapMayFail len e) :
    Errno.restartCode? e.result = none := by
  have h := tlsMmapMayFail_iff.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem tlsMmap_error_effect (k : KernelData) (space : AddressSpace) (id : AddressSpaceId)
    (len : BitVec 64) (e : Errno) (allowed : TlsMmapMayFail len e) :
    Syscalls.Memory.Mmap.effect k id space (.decode (tlsMmapArgs len)) (.failed e allowed) =
      .returning e.result k := by
  let args := Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs len)
  have hr : args.replaces = false := by
    change (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).replaces = false
    decide +kernel
  have hz : args.offset.toNat % BackingStore.pageSize = 0 := rfl
  change Syscalls.Memory.Mmap.effect k id space args _ = _
  simp only [Syscalls.Memory.Mmap.effect, hz, show ((0 : Nat) != 0) = false from rfl, ↓reduceIte,
    Syscalls.Memory.Mmap.Choice.resolve, hr, Bool.false_and, Bool.false_eq_true]

theorem tlsMmap_execute_error (k : KernelData) (task : Task) (space : AddressSpace)
    (len : BitVec 64) (e : Errno) (allowed : TlsMmapMayFail len e) (cpu : CpuInfo)
    (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some space) (hk : k.allKvmReferenced = true) :
    Syscalls.execute k Syscalls.Memory.Mmap.number (tlsMmapArgs len) [.error e] cpu =
      .ok ⟨.returns e.result, k, []⟩ := by
  let a := Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs len)
  have flags : a.replaces = false ∧ a.hasFlag Syscalls.Memory.Mmap.Arguments.MAP_ANONYMOUS = true ∧
      Syscalls.Memory.Mmap.supported a = true := by
    change (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).replaces = false ∧
      (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).hasFlag
        Syscalls.Memory.Mmap.Arguments.MAP_ANONYMOUS = true ∧
      Syscalls.Memory.Mmap.supported (.decode (tlsMmapArgs 0)) = true
    decide +kernel
  change runOutcome k [.error e] (withDriverReleaseOnReturn
    (Outcome.returns <$> Syscalls.Memory.Mmap.execute a)) cpu = _
  refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_ hk (by simp [ht])
  have body : (Syscalls.Memory.Mmap.execute a).run ⟨k, [.error e], [], none, cpu⟩ =
      .ok (e.result, ⟨k, [], [], none, cpu⟩) := by
    have effect := tlsMmap_error_effect k space task.space len e allowed
    change Syscalls.Memory.Mmap.effect k task.space space a (.failed e allowed) = _ at effect
    simp [Syscalls.Memory.Mmap.execute, flags.1, flags.2.1, flags.2.2, getCurrentTask,
      getAddressSpace, Syscalls.Memory.Mmap.Choice.read, readAnswer, applyEffect, setKernel,
      ht, hs, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, set, MonadStateOf.set,
      StateT.set, StateT.modifyGet, Except.bind, Except.pure, effect, Effect.returning,
      show (Syscalls.Memory.Mmap.Form.ofAnonymous a).mayFailWith a e = true from allowed]
  simp only [StateT.run_map, body]
  rfl

theorem tlsMmap_execute_allocated (k : KernelData) (task : Task) (sp : AddressSpace)
    (len : BitVec 64) (addr : Nat) (cpu : CpuInfo) (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (candidate :
      (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs len)).Candidate sp k.placementFloor addr)
    (valid : Syscalls.Memory.Mmap.validate sp k.capMmapFloor (.decode (tlsMmapArgs len)) addr = none) :
    Syscalls.execute k Syscalls.Memory.Mmap.number (tlsMmapArgs len) [.value addr] cpu =
      .ok ⟨.returns (BitVec.ofNat 64 addr), k.mapFreshPages task.space (addr / BackingStore.pageSize)
        (Syscalls.Memory.Range.pageCount len) ⟨true, true, false⟩ .privateAnonymous false, []⟩ := by
  let a := Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs len)
  let mapped := k.mapFreshPages task.space (addr / BackingStore.pageSize)
    (Syscalls.Memory.Range.pageCount len) ⟨true, true, false⟩ .privateAnonymous false
  have flags : a.hasFlag Syscalls.Memory.Mmap.Arguments.MAP_ANONYMOUS = true ∧
      Syscalls.Memory.Mmap.supported a = true := by
    change (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).hasFlag
      Syscalls.Memory.Mmap.Arguments.MAP_ANONYMOUS = true ∧
      Syscalls.Memory.Mmap.supported (.decode (tlsMmapArgs 0)) = true
    decide +kernel
  have effect : Syscalls.Memory.Mmap.effect k task.space sp a (.allocated ⟨addr, candidate⟩) =
      .returning (BitVec.ofNat 64 addr) mapped := by
    change (match Syscalls.Memory.Mmap.validate sp k.capMmapFloor a addr with
      | some e => Effect.returning e.result k
      | none => Syscalls.Memory.Mmap.install k task.space a addr) = _
    rw [valid]
    have perms : a.permissions = ⟨true, true, false⟩ := by
      change (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).permissions = _
      decide +kernel
    have privateMap : (a.mappingType == Syscalls.Memory.Mmap.Arguments.MAP_SHARED) = false := by
      change ((Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).mappingType == _) = _
      decide +kernel
    have growth : a.hasFlag Syscalls.Memory.Mmap.Arguments.MAP_GROWSDOWN = false := by
      change (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).hasFlag _ = _
      decide +kernel
    simp only [Syscalls.Memory.Mmap.install, perms, privateMap, growth, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  change runOutcome k [.value addr] (withDriverReleaseOnReturn
    (Outcome.returns <$> Syscalls.Memory.Mmap.execute a)) cpu = _
  have noKvm : NoKvm mapped := ⟨hk.files, hk.vms⟩
  refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_
    noKvm.allKvmReferenced (show k.currentTask?.isSome from by simp [ht])
  have body : (Syscalls.Memory.Mmap.execute a).run ⟨k, [.value addr], [], none, cpu⟩ =
      .ok (BitVec.ofNat 64 addr, ⟨mapped, [], [], none, cpu⟩) := by
    have replaces : a.replaces = false := by
      change (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).replaces = false
      decide +kernel
    change a.Candidate sp k.placementFloor addr at candidate
    simp [Syscalls.Memory.Mmap.execute, replaces, flags.1, flags.2, getCurrentTask, getAddressSpace,
      Syscalls.Memory.Mmap.Choice.read, readAnswer, applyEffect, setKernel, ht, hs, candidate,
      StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, set, MonadStateOf.set,
      StateT.set, StateT.modifyGet, Except.bind, Except.pure, effect, Effect.returning]
  simp only [StateT.run_map, body]
  rfl

theorem tlsMmap_copy_argument (code : CodeMap) (π : Placement)
    (v : CFG.Values Value Reg.count) (m : KernelData)
    (stack : Writable code m (v[4].get 64 - 8) 8) :
    ∃ w args m' fr, (Fn.__init_tls.b20 π).eval (dialect code) v m = .jump ⟨.local 21, w, m⟩ ∧
      (Fn.__init_tls.b21 π).eval (dialect code) w m = .call ⟨.fn "__copy_tls", args, m'⟩ fr ∧
      args[7].get 64 = v[0].get 64 := by
  refine ⟨_, ?args, ?mem, ?fr, Fn.__init_tls.b20_eval _ _ _ _, ?call, ?arg⟩
  case call =>
    rw [Fn.__init_tls.b21_eval]
    exact ite_eq_left stack
  case arg => exact Value.get_mk64 _

theorem initTls_eperm_hlt (code : CodeMap) (π : Placement) (v : CFG.Values Value Reg.count)
    (m : KernelData) (ep : v[0].get 64 = Errno.EPERM.result) :
    ∃ w args fr, (Fn.__init_tls.b23 π).eval (dialect code) v m = .jump ⟨.local 30, w, m⟩ ∧
      (Fn.__init_tls.b30 π).eval (dialect code) w m = .call ⟨.trap, args, m⟩ fr := by
  obtain ⟨w, hw⟩ : ∃ w, (Fn.__init_tls.b23 π).eval (dialect code) v m = .jump ⟨.local 30, w, m⟩ := by
    rw [Fn.__init_tls.b23_eval, ep]
    exact ⟨_, ite_eq_left (by decide +kernel)⟩
  exact ⟨w, _, _, hw, Fn.__init_tls.b30_eval _ _ _ _⟩

theorem copyTls_enomem_stuck (code : CodeMap) (m : KernelData) (π : Placement)
    (v : CFG.Values Value Reg.count) (slot : v[5].get 64 = Errno.ENOMEM.result + 8) :
    (Fn.__copy_tls.b1 π).eval (dialect code) v m = .stuck := by
  have nw : ¬ Writable code m (v[5].get 64) 8 := by
    intro w
    have hh := w.1
    rw [slot] at hh
    exact (by decide +kernel : ¬ ((Errno.ENOMEM.result + 8).toNat + 8 ≤ Memory.userLimit)) hh
  rw [Fn.__copy_tls.b1_eval]
  simp only [nw, ↓reduceIte, ite_self]

theorem copyTls_enomem_no_callSteps {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {tid : Tid} {α : Type} {obs : KernelState → Decision → List α} {S : VM.CallsSpec} {c : S.Ctx}
    {s stack : List (Frame KernelData)} {base acc : List α} {n} {π : Placement}
    (v : CFG.Values Value Reg.count) (m : KernelData) (slot : v[5].get 64 = Errno.ENOMEM.result + 8) :
    ¬CallSteps L tid obs ExpiryKeeps (CallsEnd img S c s tid obs base) n acc
      ⟨"__copy_tls", 1, 0, ⟨v, Fn.__copy_tls.b1 π, m⟩, stack⟩ :=
  CallsEnd.not_callSteps_of_stuck (copyTls_enomem_stuck img.code m π v slot)

private theorem copyTls_raw_entry (code : CodeMap) (π : Placement)
    (v : CFG.Values Value Reg.count) (m : KernelData) :
    (Fn.__copy_tls.b0 π).eval (dialect code) v m = .stuck ∨
    ∃ w m', (Fn.__copy_tls.b0 π).eval (dialect code) v m = .jump ⟨.local 3, w, m'⟩ ∧
      w[5].get 64 = v[7].get 64 + 8 ∧ w[13].get 64 = v[7].get 64 := by
  let P (tr : CFG.Transfer Value KernelData Target Target.sig Reg.count) :=
    tr = .stuck ∨ ∃ w m', tr = .jump ⟨.local 3, w, m'⟩ ∧
      w[5].get 64 = v[7].get 64 + 8 ∧ w[13].get 64 = v[7].get 64
  change P _
  rw [Fn.__copy_tls.b0_eval]
  dsimp only
  repeat' split
  all_goals first | exact Or.inl rfl | skip
  refine .inr ⟨?_, ?_, ?eval, ?slot, ?ptr⟩
  case eval => rfl
  case slot => exact Value.get_mk64 _
  case ptr => exact Value.get_mk64 _

theorem copyTls_enomem_entry {img : Image KernelData} {π : Placement}
    (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    (v : CFG.Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (raw : v[7].get 64 = Errno.ENOMEM.result) :
    ∃ t, Thread.enterFn img "__copy_tls" v m stack = some t ∧ ∃ u, Thread.Reaches img t u ∧
      u.cursor.finish (dialect img.code) = .stuck := by
  refine ⟨_, (Thread.enterFn_of_func hF v m stack).trans
    (Thread.enter_of_blocks hF (b := 0) rfl v m stack), ?_⟩
  rcases copyTls_raw_entry img.code π v m with he | ⟨w, m', he, slot, ptr⟩
  · exact ⟨_, .refl _, he⟩
  have start : ((copyAt 0 (Fn.__copy_tls.b0 π) v m).withStack stack).blockStep img =
      .next ((copyAt 3 (Fn.__copy_tls.b3 π) w m').withStack stack) := by
    change (⟨_, 0, 0, ⟨_, Fn.__copy_tls.b0 π, _⟩, stack⟩ : Thread KernelData).blockStep img = _
    rw [Thread.blockStep_enter hF, he, Thread.transfer_jump_local, Thread.enter_of_blocks hF
      (b := 3) rfl, Thread.Outcome.ofOption_some]
    rfl
  by_cases head : w[3].get 64 = 0
  · obtain ⟨u, hs, kept⟩ := copy_test_exit hF (m := m') head
    refine ⟨_, .step start (.step (Thread.blockStep_append_next hs stack) (.refl _)), ?_⟩
    change (Fn.__copy_tls.b4 π).eval (dialect img.code) u m' = .stuck
    have nw : ¬ Writable img.code m' (u[13].get 64) 8 := by
      intro h
      have lim := h.1
      rw [kept.get 13 (by decide) (by decide), ptr, raw] at lim
      exact (by decide +kernel : ¬(Errno.ENOMEM.result.toNat + 8 ≤ Memory.userLimit)) lim
    rw [Fn.__copy_tls.b4_eval]
    simp only [nw, ↓reduceIte, ite_self]
  · obtain ⟨u, hs, kept⟩ := copy_test_next hF (m := m') head
    refine ⟨_, .step start (.step (Thread.blockStep_append_next hs stack) (.refl _)), ?_⟩
    apply copyTls_enomem_stuck
    change u[5].get 64 = _
    rw [kept.get 5 (by decide) (by decide), slot, raw]

theorem tlsMmap_enomem_translation (m : KernelState) (hmode : Machine.Platform.supported m = true)
    (linear : X86.Helpers.Address_Translation) (pf : Bool)
    (user : linear.translation_cpl = 3) (supervisor : linear.is_implicit_supervisor_mode_access = false)
    (shadow : linear.is_shadow_stack_access = false) (width : linear.num_bytes = 8)
    (addr : linear.linear_address.toNat = (Errno.ENOMEM.result + 8).toNat) :
    (Machine.Platform.translate linear .Memory_Write pf).run m =
      (.error (.externalFailure "linux-user: address outside the lower canonical range"), m) := by
  exact LinuxUserProofs.Platform.Translation.translate_write_neg_four m hmode linear pf user
    supervisor shadow width addr

theorem tlsMmap_low_translation (m : KernelState) (sp : AddressSpace)
    (linear : X86.Helpers.Address_Translation) (pf : Bool)
    (hmode : Machine.Platform.supported m = true)
    (user : linear.translation_cpl = 3) (supervisor : linear.is_implicit_supervisor_mode_access = false)
    (shadow : linear.is_shadow_stack_access = false) (width : linear.num_bytes = 8)
    (low : linear.linear_address.toNat + 8 ≤ BackingStore.pageSize)
    (space : m.external.currentSpace? = some sp) (zero : sp.mapping? 0 = none) :
    (Machine.Platform.translate linear .Memory_Write pf).run m =
      (.error (.raised (.Exception_Info (writePageFault linear.linear_address))), m) := by
  have lt : linear.linear_address.toNat < BackingStore.pageSize := by omega
  apply translate_write_unmapped m linear pf sp hmode user supervisor shadow
  · rw [width]; decide
  · rw [width, Nat.mod_eq_of_lt lt]
    change 8 ≤ _
    omega
  · rw [width]
    change linear.linear_address.toNat + 8 ≤ 2 ^ 47
    change linear.linear_address.toNat + 8 ≤ 4096 at low
    omega
  · exact space
  · change sp.mapping? (linear.linear_address.toNat / BackingStore.pageSize) = none
    rwa [Nat.div_eq_of_lt lt]

def TlsDtvWrite (img : Image KernelData) (u : Thread KernelData) (π : Placement)
    (addr : BitVec 64) : Prop :=
  ∃ value : BitVec 64, u.cursor.scope[57]? = some ⟨64, value⟩ ∧
    (∀ k, ¬ Writable img.code k addr 8 → (u.withStore k).step img = .stuck) ∧
    ∀ k, Writable img.code k addr 8 → ∃ next,
      (u.withStore k).step img = .next next ∧ next.fn = "__copy_tls" ∧
      next.label = 1 ∧ next.index = 5 ∧ next.stack = u.stack ∧
      Thread.pc img next = some (π.base + 0x48) ∧ next.cursor.store = memStore k addr value

def TlsDtvContinued {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (z : State img) (tid : Tid) (u : Thread KernelData) (ρ : Placement) (addr : BitVec 64)
    (i : StepInputs) : Prop :=
  ∃ value k next y, u.cursor.scope[57]? = some ⟨64,value⟩ ∧
    (growthStore? z.machine i = some k ∨ retryStore? z.machine i = some k) ∧
    Writable img.code k addr 8 ∧ (u.withStore k).step img = .next next ∧
    step img G.knows z (.run i) = .next y [] ∧ Running y tid next ∧ Agrees G.lifting y ∧
    next.fn = "__copy_tls" ∧ next.label = 1 ∧ next.index = 5 ∧ next.stack = u.stack ∧
    Thread.pc img next = some (ρ.base + 0x48) ∧ y.machine.external = memStore k addr value

theorem TlsDtvWrite.continued {img : Image KernelData} {G : Image.Instrs engineMachine img} {z tid u ρ addr i} (write : TlsDtvWrite img u ρ addr)
    (run : StoreContinued G.lifting z tid u addr i) : TlsDtvContinued G z tid u ρ addr i := by
  obtain ⟨value,source,_,writes⟩ := write
  obtain ⟨k,next,y,repair,writable,moved,advance,running,store,agree⟩ := run
  obtain ⟨next',moved',fnAt,block,index,stack,pc,bytes⟩ := writes k writable
  rw [moved] at moved'
  cases moved'
  exact ⟨value,k,next,y,source,repair,writable,moved,advance,running,agree,fnAt,block,index,stack,pc,store.trans bytes⟩

theorem TlsDtvWrite.withStore {img u π addr} (h : TlsDtvWrite img u π addr) (k : KernelData) :
    TlsDtvWrite img (u.withStore k) π addr := h

set_option maxRecDepth 2048 in
theorem copyTls_loop_to_dtv {img : Image KernelData} {π : Placement}
    (entry : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, π⟩)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (offset : Readable m (v[3].get 64 + 40) 8)
    (denied : ¬ Writable img.code m (v[5].get 64) 8) :
    ∃ u, StepsN img 4 ((copyAt 1 (Fn.__copy_tls.b1 π) v m).withStack stack) u ∧
      u.fn = "__copy_tls" ∧ u.label = 1 ∧ u.index = 4 ∧ u.stack = stack ∧
      Thread.pc img u = some (π.base + 0x44) ∧ u.cursor.store = m ∧
      u.cursor.scope[61]? = some ⟨64, v[5].get 64 + 8⟩ ∧ u.step img = .stuck ∧
        TlsDtvWrite img u π (v[5].get 64) := by
  have hf := Image.func_of_entry entry
  have counts : (Fn.__copy_tls.ir π).counts 1 = [2, 2, 2, 2, 1, 2, 2, 2, 3] := rfl
  refine ⟨?_, StepsN.succ (b := ?_) ?s1
    (StepsN.succ (b := ?_) ?s2 (StepsN.succ (b := ?_) ?s3 (.succ ?s4 (.zero _)))),
    ?fn, ?lbl, ?idx, ?stk, ?pc, ?mem, ?base, ?stuck, ?retry⟩
  case s1 =>
    rw [Thread.step_inside (F := Fn.__copy_tls.ir π) hf (by change 1 < 9; decide)]
    dsimp only [Thread.withStack, copyAt, Cursor.advance]
    simp only [counts, List.getElem_cons_zero, Fn.__copy_tls.b1, Block.advance, dialect_eval, OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case s2 =>
    rw [Thread.step_inside (F := Fn.__copy_tls.ir π) hf (by change 2 < 9; decide)]
    simp only [counts, List.getElem_cons_succ, List.getElem_cons_zero, Cursor.advance,
      Block.advance, dialect_eval, OpOn.eval_out_kernel]
    erw [exec_load_kernel (by intro t; rfl)]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, dite_eq_right,
        Reg.count, Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend, BitVec.reduceSetWidth, ↓reduceIte]
      exact offset)]
  case s3 =>
    rw [Thread.step_inside (F := Fn.__copy_tls.ir π) hf (by change 3 < 9; decide)]
    simp only [counts, List.getElem_cons_succ, List.getElem_cons_zero, Cursor.advance,
      Block.advance, dialect_eval, OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case s4 =>
    rw [Thread.step_inside (F := Fn.__copy_tls.ir π) hf (by change 4 < 9; decide)]
    simp only [counts, List.getElem_cons_succ, List.getElem_cons_zero, Cursor.advance,
      Block.advance, dialect_eval, OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; rfl)]
  case pc =>
    change (img.entry "__copy_tls").map _ = _
    rw [entry]
    change some (π.pc Fn.__copy_tls.code 18) = _
    rfl
  all_goals try rfl
  case base =>
    simp (disch := decide) only [Vector.getElem?_eq_getElem, Vector.getElem_push, Nat.reduceLT, ↓reduceDIte, Fin.getElem_fin, dite_eq_left, dite_eq_right,
        Reg.count, Nat.reduceAdd, BitVec.reduceEq, cfg_eval, ↓reduceIte, BitVec.reduceSignExtend, BitVec.reduceSetWidth]
    rfl
  case stuck =>
    rw [Thread.step_inside (F := Fn.__copy_tls.ir π) hf (by change 5 < 9; decide)]
    simp only [counts, List.getElem_cons_succ, List.getElem_cons_zero, Cursor.advance,
      Block.advance, dialect_eval]
    erw [movM64R64Effect_exec_kernel _ _ _ rfl]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, dite_eq_right,
        Reg.count, Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, ↓reduceIte]
      exact denied)]

  case retry =>
    refine ⟨v[12].get 64 - memLoad m (v[3].get 64 + 40) 64, ?_, ?_, ?_⟩
    · simp (disch := decide) only [Vector.getElem?_eq_getElem, Vector.getElem_push,
        Nat.reduceLT, ↓reduceDIte, Fin.getElem_fin, dite_eq_left, dite_eq_right, Reg.count,
        Nat.reduceAdd, cfg_eval, ↓reduceIte]
      rfl
    · intro k denied
      rw [Thread.step_inside (F := Fn.__copy_tls.ir π) hf (by change 5 < 9; decide)]
      simp only [counts, Thread.withStore, List.getElem_cons_succ, List.getElem_cons_zero,
        Cursor.advance, Block.advance, dialect_eval]
      erw [movM64R64Effect_exec_kernel _ _ _ rfl]
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, dite_eq_right,
        Reg.count, Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend,
        BitVec.reduceSetWidth, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, ↓reduceIte]
      erw [ite_eq_right denied]
    · intro k writable
      refine ⟨?_, ?move, ?_, ?_, ?_, ?_, ?pc, ?_⟩
      case move =>
        rw [Thread.step_inside (F := Fn.__copy_tls.ir π) hf (by change 5 < 9; decide)]
        simp only [counts, Thread.withStore, List.getElem_cons_succ, List.getElem_cons_zero,
          Cursor.advance, Block.advance, dialect_eval]
        erw [movM64R64Effect_exec_kernel _ _ _ rfl]
        simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, dite_eq_right,
          Reg.count, Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend,
          BitVec.reduceSetWidth, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, ↓reduceIte]
        erw [ite_eq_left writable]
      case pc =>
        change (img.entry "__copy_tls").map _ = _
        rw [entry]
        change some (π.pc Fn.__copy_tls.code 19) = _
        rfl
      all_goals rfl

structure CopyTlsDtvReady (libc : BitVec 64) (code : CodeMap) (c : CopyTlsCall) : Prop where
  pushes : ∀ w ∈ c.pushes, Writable code c.mem w.1 8
  libcFields : ∀ k ∈ [16, 24, 32], Readable c.mem (libc + k) 8
  module : memLoad c.pushed (libc + 16) 64 ≠ 0
  offset : Readable c.pushed (memLoad c.pushed (libc + 16) 64 + 40) 8

theorem copyTls_entry_to_dtv {img : Image KernelData} {π : Placement}
    (entry : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, π⟩)
    (placed : Fn.__copy_tls.code.Placed π img.code) {c : CopyTlsCall}
    (h : CopyTlsDtvReady (π.sym "__libc") img.code c)
    (stack : List (Frame KernelData))
    (denied : ¬Writable img.code c.pushed (c.block + 8) 8) :
    ∃ t u, Thread.enterFn img "__copy_tls" c.args c.mem stack = some t ∧
      StepsN img 20 t u ∧ u.fn = "__copy_tls" ∧ u.label = 1 ∧ u.index = 4 ∧ u.stack = stack ∧
      Thread.pc img u = some (π.base + 0x44) ∧ u.cursor.store = c.pushed ∧
      u.cursor.scope[61]? = some ⟨64, c.block + 16⟩ ∧ u.step img = .stuck ∧
        TlsDtvWrite img u π (c.block + 8) := by
  have hf : img.func "__copy_tls" = some (Fn.__copy_tls.ir π) := Image.func_of_entry entry
  obtain ⟨a7, a8, a9, _⟩ := libc_addrs (img := img) placed
  have w8 := h.pushes (c.rsp - 8, 8) (by simp [CopyTlsCall.pushes])
  have w16 := h.pushes (c.rsp - 16, 8) (by simp [CopyTlsCall.pushes])
  have w24 := h.pushes (c.rsp - 24, 8) (by simp [CopyTlsCall.pushes])
  have w32 := h.pushes (c.rsp - 32, 8) (by simp [CopyTlsCall.pushes])
  have r16 := h.libcFields 16 (by simp)
  have r24 := h.libcFields 24 (by simp)
  have r32 := h.libcFields 32 (by simp)
  obtain ⟨w, first, head, slot⟩ : ∃ w, (copyAt 0 (Fn.__copy_tls.b0 π) c.args c.mem).blockStep img =
      .next (copyAt 3 (Fn.__copy_tls.b3 π) w c.pushed) ∧
      w[3].get 64 = memLoad c.pushed (π.sym "__libc" + 16) 64 ∧ w[5].get 64 = c.block + 8 := by
    refine ⟨?_, ?step, ?head, ?slot⟩
    case step =>
      rw [Thread.blockStep_enter hf, Fn.__copy_tls.b0_eval]
      simp (maxDischargeDepth := 6) only [a7, a8, a9, w8, w16, w24, w32, r16, r24, r32,
        Writable.memStore, Readable.memStore, ↓reduceIte, Thread.transfer_jump_local,
        Thread.enter_of_blocks hf (b := 3) (body := Fn.__copy_tls.b3 π) rfl, Thread.Outcome.ofOption_some]
      rfl
    case head => exact Value.get_mk64 _
    case slot => exact Value.get_mk64 _
  obtain ⟨v, test, kept⟩ := copy_test_next hf (m := c.pushed) (head ▸ h.module : w[3].get 64 ≠ 0)
  have hv3 : v[3].get 64 = _ := (congrArg (Value.get 64) (kept.get 3 (by decide) (by decide))).trans head
  have hv5 : v[5].get 64 = _ := (congrArg (Value.get 64) (kept.get 5 (by decide) (by decide))).trans slot
  obtain ⟨u, last, fn, lbl, idx, stk, pc, store, base, stuck, retry⟩ :=
    copyTls_loop_to_dtv entry v c.pushed stack (hv3 ▸ h.offset) (hv5 ▸ denied)
  refine ⟨_, u, (Thread.enterFn_of_func hf _ _ _).trans
    (Thread.enter_of_blocks hf (b := 0) rfl _ _ _), ?_, fn, lbl, idx, stk, pc, store, ?_, stuck, hv5 ▸ retry⟩
  · exact (stepsN_of_blockStep_append hf first stack).trans
      ((stepsN_of_blockStep_append hf test stack).trans last)
  · rw [base, hv5, BitVec.add_assoc]
    rfl

theorem tlsMmap_to_copy_calleeSaved {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (push : Writable img.code m (v[4].get 64 - 8) 8) :
    ∃ (args : Values Value Reg.count) (t : Thread KernelData),
      let saved := memStore m (v[4].get 64 - 8) (π.pc Fn.__init_tls.code 81)
      let frames := Frame.call "__init_tls" 22 (some ⟨64, π.pc Fn.__init_tls.code 81⟩) :: stack
      StepsN img 2 ⟨"__init_tls", 20, 0, ⟨v, Fn.__init_tls.b20 π, m⟩, stack⟩ t ∧
      Thread.enterFn img "__copy_tls" args saved frames = some t ∧
      args[7].get 64 = v[0].get 64 ∧ args[4].get 64 = v[4].get 64 - 8 ∧
      RegistersPreserved calleeSaved v args := by
  have hi : img.func "__init_tls" = some (Fn.__init_tls.ir π) := Image.func_of_entry init
  have hc : img.func "__copy_tls" = some (Fn.__copy_tls.ir ρ) := Image.func_of_entry copy
  let start : Thread KernelData := ⟨"__init_tls", 20, 0, ⟨v, Fn.__init_tls.b20 π, m⟩, stack⟩
  obtain ⟨w, jump, arg, sp, kept⟩ : ∃ w, start.blockStep img =
      .next ⟨"__init_tls", 21, 0, ⟨w, Fn.__init_tls.b21 π, m⟩, stack⟩ ∧
      w[7].get 64 = v[0].get 64 ∧ w[4] = v[4] ∧ RegistersPreserved calleeSaved v w := by
    refine ⟨?_, ?step, ?_, ?_, ?_⟩
    case step =>
      rw [Thread.blockStep_enter hi, Fn.__init_tls.b20_eval, Thread.transfer_jump_local,
        Thread.enter_of_blocks hi (b := 21) (body := Fn.__init_tls.b21 π) rfl]
      rfl
    · exact Value.get_mk64 _
    · rfl
    · unfold calleeSaved
      program_keep <;> subst_vars <;> rfl
  let saved := memStore m (v[4].get 64 - 8) (π.pc Fn.__init_tls.code 81)
  let frames : List (Frame KernelData) := .call "__init_tls" 22 (some ⟨64, π.pc Fn.__init_tls.code 81⟩) :: stack
  let mid : Thread KernelData := ⟨"__init_tls", 21, 0, ⟨w, Fn.__init_tls.b21 π, m⟩, stack⟩
  obtain ⟨args, call, raw, rsp, keep⟩ : ∃ args,
      mid.blockStep img = .next ((copyAt 0 (Fn.__copy_tls.b0 ρ) args saved).withStack frames) ∧
      args[7] = w[7] ∧ args[4].get 64 = v[4].get 64 - 8 ∧
      RegistersPreserved calleeSaved w args := by
    refine ⟨?_, ?move, ?_, ?_, ?_⟩
    case move =>
      rw [Thread.blockStep_enter hi, Fn.__init_tls.b21_eval, sp, ite_eq_left push,
        Thread.transfer_call_fn_of (k := 22) img "__init_tls" 21 stack _ _ _ (fr := _) rfl,
        Thread.enterFn_of_func hc]
      erw [Thread.enter_of_blocks hc (b := 0) (body := Fn.__copy_tls.b0 ρ) rfl]
      rfl
    · rfl
    · exact Value.get_mk64 _
    · unfold calleeSaved
      program_keep <;> subst_vars <;> rfl
  exact ⟨args, _, (StepsN.of_blockStep (F := Fn.__init_tls.ir π) hi jump).trans
    (StepsN.of_blockStep (F := Fn.__init_tls.ir π) hi call),
    (Thread.enterFn_of_func hc _ _ _).trans (Thread.enter_of_blocks hc (b := 0) rfl _ _ _),
    (congrArg (Value.get 64) raw).trans arg, rsp, fun i hi => (keep i hi).trans (kept i hi)⟩

theorem tlsMmap_to_copy {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (push : Writable img.code m (v[4].get 64 - 8) 8) :
    ∃ (args : Values Value Reg.count) (t : Thread KernelData),
      let saved := memStore m (v[4].get 64 - 8) (π.pc Fn.__init_tls.code 81)
      let frames := Frame.call "__init_tls" 22 (some ⟨64, π.pc Fn.__init_tls.code 81⟩) :: stack
      StepsN img 2 ⟨"__init_tls", 20, 0, ⟨v, Fn.__init_tls.b20 π, m⟩, stack⟩ t ∧
      Thread.enterFn img "__copy_tls" args saved frames = some t ∧
      args[7].get 64 = v[0].get 64 ∧ args[4].get 64 = v[4].get 64 - 8 ∧
      RegistersPreserved [3, 5, 12, 13] v args := by
  obtain ⟨args, t, steps, entry, arg, rsp, kept⟩ := tlsMmap_to_copy_calleeSaved init copy v m stack push
  exact ⟨args, t, steps, entry, arg, rsp, kept.mono (by decide)⟩

noncomputable def tlsMmapCopyCall (π : Placement) (v : Values Value Reg.count)
    (m : KernelData) : CopyTlsCall :=
  let sp := v[4].get 64 - 8
  ⟨(v.set 4 ⟨64, sp⟩).set 7 ⟨64, v[0].get 64⟩, memStore m sp (π.pc Fn.__init_tls.code 81), []⟩

theorem tlsMmap_to_dtv {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (placed : Fn.__copy_tls.code.Placed ρ img.code)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (push : Writable img.code m (v[4].get 64 - 8) 8)
    (ready : CopyTlsDtvReady (ρ.sym "__libc") img.code (tlsMmapCopyCall π v m))
    (denied : ¬Writable img.code (tlsMmapCopyCall π v m).pushed (v[0].get 64 + 8) 8) :
    ∃ u, StepsN img 22 ⟨"__init_tls", 20, 0, ⟨v, Fn.__init_tls.b20 π, m⟩, stack⟩ u ∧
      u.fn = "__copy_tls" ∧ u.label = 1 ∧ u.index = 4 ∧
      u.stack = .call "__init_tls" 22 (some ⟨64, π.pc Fn.__init_tls.code 81⟩) :: stack ∧
      Thread.pc img u = some (ρ.base + 0x44) ∧ u.cursor.store = (tlsMmapCopyCall π v m).pushed ∧
      u.cursor.scope[61]? = some ⟨64, v[0].get 64 + 16⟩ ∧ u.step img = .stuck ∧
        TlsDtvWrite img u ρ (v[0].get 64 + 8) := by
  let model := tlsMmapCopyCall π v m
  obtain ⟨args, t, before, enter, raw, rsp, kept⟩ := tlsMmap_to_copy init copy v m stack push
  let c : CopyTlsCall := ⟨args, model.mem, []⟩
  have sp : c.rsp = model.rsp := by
    change args[4].get 64 = ((v.set 4 _).set 7 _)[4].get 64
    simpa only [Vector.getElem_set_ne (by decide : 7 < Reg.count) (by decide : 4 < Reg.count) (by decide : 7 ≠ 4),
      Vector.getElem_set_self, Value.get_mk64] using rsp
  have same (i : Fin Reg.count) (hi : i ∈ [3, 5, 12, 13]) : c.args[i] = model.args[i] := by
    change args[i] = ((v.set 4 _).set 7 _)[i]
    rw [kept i hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) [Fin.getElem_fin, Vector.getElem_set_ne]
  have pushed : c.pushed = model.pushed := by
    have h3 : c.args[3] = model.args[3] := same 3 (by decide)
    have h5 : c.args[5] = model.args[5] := same 5 (by decide)
    have h12 : c.args[12] = model.args[12] := same 12 (by decide)
    have h13 : c.args[13] = model.args[13] := same 13 (by decide)
    simp only [CopyTlsCall.pushed, sp, h3, h5, h12, h13]
    rfl
  have ready' : CopyTlsDtvReady (ρ.sym "__libc") img.code c := by
    refine ⟨?_, ready.libcFields, ?_, ?_⟩
    rotate_left
    · rw [pushed]; exact ready.module
    · rw [pushed]; exact ready.offset
    intro w hw
    apply ready.pushes w
    simpa only [CopyTlsCall.pushes, sp] using hw
  obtain ⟨t', u, enter', steps, fn, lbl, idx, frames, pc, store, base, stuck, retry⟩ :=
    copyTls_entry_to_dtv copy placed ready' (.call "__init_tls" 22 (some ⟨64, π.pc Fn.__init_tls.code 81⟩) :: stack) (by
      rw [pushed]; change ¬ Writable _ _ (args[7].get 64 + 8) 8; rwa [raw])
  obtain rfl := Option.some.inj (enter.symm.trans enter')
  exact ⟨u, before.trans steps, fn, lbl, idx, frames, pc, store.trans pushed,
    (by change _ = some (⟨64, args[7].get 64 + 16⟩ : Value) at base; rwa [raw] at base), stuck, by change TlsDtvWrite img u ρ (args[7].get 64 + 8) at retry; rwa [raw] at retry⟩

theorem tlsMmap_reply_error {img : Image KernelData} {π : Placement} {K : Knows}
    {L : Lifting img K} {x : State img} {tid stack regs}
    (entry : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (ha : Agrees L x) (hp : PendingCall x tid "__init_tls" 19 20 stack regs)
    (ready : CallsReady x.machine.external) (space : x.machine.external.currentSpace?.isSome)
    {task : Task} {sc : SyscallEntry} (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall sc)
    (c : InitTlsCall) (s : InitTlsSyms) (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (args : callArguments regs = tlsMmapArgs (c.tlsSize s)) (e : Errno)
    (allowed : TlsMmapMayFail (c.tlsSize s) e) :
    let k := x.machine.external.setTask tid {task with phase := .user}
    let v := argsOf (sc.complete e.result)
    TlsMmapReturned c s x.machine [.error e] e.result x.machine.external ∧
      ReturnedRegs regs e.result v ∧ ∃ z, step img K x (.reply [.error e]) = .next z [] ∧
        Running z tid ⟨"__init_tls", 20, 0, ⟨v, Fn.__init_tls.b20 π, k⟩, stack⟩ ∧ Agrees L z := by
  obtain ⟨other, sc', ht, hp', number, arguments, cont⟩ := hp.entry
  obtain rfl := Option.some.inj (ht.symm.trans found)
  obtain rfl := Task.Phase.syscall.inj (hp'.symm.trans phase)
  obtain ⟨sp, mapped⟩ := Option.isSome_iff_exists.mp space
  have run := tlsMmap_execute_error x.machine.external other sp (c.tlsSize s) e allowed profileCpu
    (by simp [KernelData.currentTask?, hp.current, ht]) mapped ready.kvm.allKvmReferenced
  obtain ⟨addr, canRun, saved⟩ := cont e.result
  have quiet := ready.quiet.task hp.current ht
  have ret := ha.reply_kept hp.current hp.position ht hp' quiet.filters quiet.signals
    (by rw [number, arguments, num, args]; exact run) rfl rfl rfl rfl rfl rfl addr canRun
    (Image.func_of_entry entry) (show (Fn.__init_tls.ir π).blocks 20 = _ from rfl)
    (ready.noHandler _ _) allowed.restart quiet.notify
  refine ⟨⟨num ▸ args ▸ hp.madeCall, run⟩, saved, _, ret.1, ?_, ret.2⟩
  refine ⟨hp.current, setPosition_same _ _ _, {other with phase := .user}, ?_, rfl⟩
  change (x.machine.external.setTask tid _).task? tid = _
  rw [task?_setTask, ite_eq_left rfl]

theorem tlsMmap_reply_error_noExternalZombie {img : Image KernelData} {K : Knows}
    {L : Lifting img K} {z : State img} {tid : Tid} {k : KernelData} {task : Task}
    {π : Placement} {v stack} (hz : NoExternalZombie k) (ha : Agrees L z)
    (run : Running z tid ⟨"__init_tls", 20, 0,
      ⟨v, Fn.__init_tls.b20 π, k.setTask tid {task with phase := .user}⟩, stack⟩) :
    NoExternalZombie z.machine.external := by
  obtain ⟨live, found, user⟩ := run.user
  have eq := ((ha.tasks tid _ run.position).user found user).2.2.2.2.2
  rw [← eq]
  exact hz.of_processes rfl

def TlsDtvRegisters {img : Image KernelData} (G : Image.Instrs engineMachine img) : Prop :=
  ∀ u, u.fn = "__copy_tls" → u.label = 1 → u.index = 4 → (5, 61) ∈ G.knows u

theorem tlsMmap_run_to_dtv {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (placed : Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (reg : TlsDtvRegisters G)
    {x : State img} (ha : Agrees G.lifting x) {tid v m stack}
    (hr : Running x tid ⟨"__init_tls", 20, 0, ⟨v, Fn.__init_tls.b20 π, m⟩, stack⟩)
    (push : Writable img.code m (v[4].get 64 - 8) 8)
    (ready : CopyTlsDtvReady (ρ.sym "__libc") img.code (tlsMmapCopyCall π v m))
    (denied : ¬Writable img.code (tlsMmapCopyCall π v m).pushed (v[0].get 64 + 8) 8)
    (inputs : List StepInputs) (hlen : inputs.length = 22) :
    ∃ z u, (linuxUserVM img G.knows).run x (inputs.map .run) = ⟨z, [], .exhausted⟩ ∧
      Running z tid u ∧ Agrees G.lifting z ∧ u.fn = "__copy_tls" ∧ u.label = 1 ∧ u.index = 4 ∧
      Thread.pc img u = some (ρ.base + 0x44) ∧ u.cursor.store = (tlsMmapCopyCall π v m).pushed ∧
      Thread.RegIs G.knows u 5 ⟨64, v[0].get 64 + 16⟩ ∧ u.step img = .stuck := by
  obtain ⟨u, path, fn, lbl, idx, _, pc, store, base, stuck, _⟩ :=
    tlsMmap_to_dtv init copy placed v m stack push ready denied
  obtain ⟨z, run, running, agree⟩ := G.run_steps path ha hr inputs hlen
  exact ⟨z, u, run, running, agree, fn, lbl, idx, pc, store, ⟨61, reg _ fn lbl idx, base⟩, stuck⟩

structure TlsMmapFatal (k : KernelData) (tid : Tid) (task : Task) (proc : LinuxUser.Process)
    (addr : BitVec 64) : Prop where
  alone : StagedKillAlone k tid task proc
  uncommitted : proc.groupExit = none
  fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none
  unmapped : k.mappingAt? task.space addr.toNat = none
  noGrowth : ∀ inputs, StoreGrowthRefused k task addr inputs

theorem tlsMmap_low_end {img : Image KernelData} {ρ : Placement}
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (placed : Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) {x : State img} {tid u} (ha : Agrees G.lifting x)
    (hr : Running x tid u) (c : InitTlsCall) (s : InitTlsSyms) (y : KernelState) (e : Errno)
    (reply : TlsMmapReturned c s y [.error e] e.result y.external)
    (low : (e.result + 8).toNat + 8 ≤ BackingStore.pageSize)
    (fn : u.fn = "__copy_tls") (lbl : u.label = 1) (idx : u.index = 4)
    (pc : Thread.pc img u = some (ρ.base + 0x44))
    (base : Thread.RegIs G.knows u 5 ⟨64, e.result + 16⟩) (stuck : u.step img = .stuck)
    {task proc} (fresh : TlsMmapFatal u.cursor.store tid task proc (e.result + 8))
    (clear : task.clearChildTid = 0) (stack : List (Frame KernelData)) {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (inputs : StepInputs) :
    CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid obs acc (acc ++ obs y (.reply [.error e])) u ∧
    ∃ z, step img G.knows x (.run inputs) = .next z
        [.trap tid (pushTrapAt (e.result + 8)), .exit task.process (.killed Signal.SIGSEGV true)] ∧
      (∀ t, z.positions t = none) ∧ (∀ t, z.machine.external.task? t = none) ∧ Agrees G.lifting z := by
  have ea : e.result + 16 - 8 = e.result + 8 := by bv_omega
  have bound : (e.result + 8).toNat + 8 ≤ Memory.userLimit := Nat.le_trans low (by decide +kernel)
  have page : 8 ≤ BackingStore.pageSize - (e.result + 8).toNat % BackingStore.pageSize := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have dest : (StoreForm.dtv (e.result + 16)).addr = e.result + 8 := ea
  let site : StoreFaultSite.dtv G.knows img tid u (ρ.base + 0x44) (e.result + 16) task :=
    StoreFaultSite.mkDtv pc (placed.instr_bytes (j := 18) rfl) base fresh.alone.found stuck
      (ea ▸ bound) (ea ▸ page) (ea ▸ fresh.unmapped)
  let h : StoreFaultThread G.knows img tid u := ⟨ _, _, _, _, site, fresh.alone, fresh.uncommitted,
    fresh.fatal, fun i => dest ▸ fresh.noGrowth i⟩
  refine ⟨CallsEnd.of_storeFault (rs := [(y, .reply [.error e])]) h ?_ ?_, ?_⟩
  · exact ⟨y, e, ρ, h, rfl, reply, low, copy, fn, lbl, idx, rfl, rfl, clear⟩
  · simp [callsObserved]
  · simpa only [h, StoreForm.dtv, ea] using h.retired ha hr clear inputs

def TlsMmapErrorStack (code : CodeMap) (π ρ : Placement) (k : KernelData) (tid : Tid)
    (task : Task) (sc : SyscallEntry) (e : Errno) : Prop :=
  let v := argsOf (sc.complete e.result)
  let m := k.setTask tid {task with phase := .user}
  Writable code m (v[4].get 64 - 8) 8 ∧ CopyTlsDtvReady (ρ.sym "__libc") code (tlsMmapCopyCall π v m)

theorem tlsMmap_errorStack_iff (code : CodeMap) (π ρ : Placement) (k : KernelData) (tid : Tid)
    (task : Task) (sc : SyscallEntry) (e e' : Errno) :
    TlsMmapErrorStack code π ρ k tid task sc e ↔ TlsMmapErrorStack code π ρ k tid task sc e' := by
  have fields (libc : BitVec 64) (c : CopyTlsCall) : CopyTlsDtvReady libc code c ↔
      (∀ w ∈ c.pushes, Writable code c.mem w.1 8) ∧
      (∀ k ∈ [16, 24, 32], Readable c.mem (libc + k) 8) ∧
      memLoad c.pushed (libc + 16) 64 ≠ 0 ∧ Readable c.pushed (memLoad c.pushed (libc + 16) 64 + 40) 8 :=
    ⟨fun h => ⟨h.pushes, h.libcFields, h.module, h.offset⟩,
     fun ⟨p, r, h, o⟩ => ⟨p, r, h, o⟩⟩
  simp (disch := decide) only [TlsMmapErrorStack, fields, tlsMmapCopyCall, CopyTlsCall.pushes,
    CopyTlsCall.pushed, CopyTlsCall.rsp, Vector.getElem_set, Nat.reduceEqDiff,
    argsOf_complete_gpr, ↓reduceIte, Value.get_mk64, iff_self]

structure TlsMmapDtvReached {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (x z : State img) (tid : Tid) (u : Thread KernelData) (ρ : Placement) (e : Errno)
    (inputs : List StepInputs) (m : KernelData) : Prop where
  trace : (linuxUserVM img G.knows).run x (.reply [.error e] :: inputs.map .run) = ⟨z, [], .exhausted⟩
  running : Running z tid u
  agrees : Agrees G.lifting z
  fn : u.fn = "__copy_tls"
  label : u.label = 1
  index : u.index = 4
  pc : Thread.pc img u = some (ρ.base + 0x44)
  store : u.cursor.store = m
  base : Thread.RegIs G.knows u 5 ⟨64, e.result + 16⟩
  stuck : u.step img = .stuck

theorem tlsMmap_error_reaches_dtv {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (placed : Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (reg : TlsDtvRegisters G)
    {x : State img} {tid stack regs} (ha : Agrees G.lifting x)
    (hp : PendingCall x tid "__init_tls" 19 20 stack regs)
    (ready : CallsReady x.machine.external) (space : x.machine.external.currentSpace?.isSome)
    {task : Task} {sc : SyscallEntry} (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall sc) (c : InitTlsCall) (s : InitTlsSyms)
    (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (args : callArguments regs = tlsMmapArgs (c.tlsSize s)) (e : Errno)
    (allowed : TlsMmapMayFail (c.tlsSize s) e)
    (layout : TlsMmapErrorStack img.code π ρ x.machine.external tid task sc e)
    (denied : ¬Writable img.code x.machine.external (e.result + 8) 8)
    (inputs : List StepInputs) (hlen : inputs.length = 22) :
    let m := x.machine.external.setTask tid {task with phase := .user}
    let data := (tlsMmapCopyCall π (argsOf (sc.complete e.result)) m).pushed
    TlsMmapReturned c s x.machine [.error e] e.result x.machine.external ∧
      ∃ z u, TlsMmapDtvReached G x z tid u ρ e inputs data := by
  let v := argsOf (sc.complete e.result)
  let m := x.machine.external.setTask tid {task with phase := .user}
  obtain ⟨replied, saved, y, step, running, agree⟩ :=
    tlsMmap_reply_error init ha hp ready space found phase c s num args e allowed
  have raw : v[0].get 64 = e.result := (congrArg (Value.get 64) saved.1).trans (Value.get_mk64 _)
  have denied' : ¬Writable img.code (tlsMmapCopyCall π v m).pushed (v[0].get 64 + 8) 8 := by
    intro w
    apply denied
    rw [← raw]
    have kept := (tlsMmapCopyCall π v m).pushed_kept
    have sameSpace : m.currentSpace? = x.machine.external.currentSpace? :=
      currentSpace_setTask _ _ _ _ hp.current found rfl
    have memEq : Memory.space (tlsMmapCopyCall π v m).pushed = Memory.space x.machine.external := by
      rw [kept.space, show (tlsMmapCopyCall π v m).mem = memStore m (v[4].get 64 - 8) (π.pc Fn.__init_tls.code 81) from rfl, space_memStore]
      exact congrArg (fun o : Option AddressSpace => o.getD {}) sameSpace
    exact ⟨w.1, Accessible.of_space memEq.symm w.2.1,
      fun x hx => Apart.of_space memEq.symm (w.2.2 x hx)⟩
  obtain ⟨z, u, path, run, agrees, fn, lbl, idx, pc, store, base, stuck⟩ :=
    tlsMmap_run_to_dtv init copy placed G reg agree running layout.1 layout.2 denied' inputs hlen
  refine ⟨replied, z, u, ⟨?_, run, agrees, fn, lbl, idx, pc, store, raw ▸ base, stuck⟩⟩
  change (linuxUserVM img G.knows).step x _ = .next y [] at step
  rw [DecisionSemantics.run_cons_next step, path]
  rfl

theorem TlsMmapFatal.setPhaseBacking {k : KernelData} {tid task proc addr}
    (fresh : TlsMmapFatal k tid task proc addr) (phase : Task.Phase) (backing : BackingStore) :
    TlsMmapFatal {k.setTask tid {task with phase} with backing} tid {task with phase} proc addr := by
  have h := fresh.alone
  refine ⟨⟨?_, h.group, toList_setTask_alone h.alone, h.robust, h.outsideInit, h.children,
    h.modeled, h.external, h.notifying, h.zombies.of_processes rfl⟩, fresh.uncommitted,
    fresh.fatal, fresh.unmapped, fresh.noGrowth⟩
  change (k.setTask tid _).task? tid = _
  rw [task?_setTask, ite_eq_left rfl]

theorem TlsMmapFatal.copyStack {k : KernelData} {tid task proc addr}
    (fresh : TlsMmapFatal k tid task proc addr) (π : Placement) (v : Values Value Reg.count) :
    TlsMmapFatal (tlsMmapCopyCall π v (k.setTask tid {task with phase := .user})).pushed
      tid {task with phase := .user} proc addr := by
  let m := k.setTask tid {task with phase := .user}
  let c := tlsMmapCopyCall π v m
  have kept := (KeptApart.store m (v[4].get 64 - 8) (π.pc Fn.__init_tls.code 81)).trans c.pushed_kept
  obtain ⟨backing, store⟩ := kept.1
  change TlsMmapFatal c.pushed _ _ _ _
  rw [store]
  exact fresh.setPhaseBacking .user backing

section MappedReply
variable {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (placed : Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (reg : TlsDtvRegisters G)
    {x : State img} {tid stack regs} (ha : Agrees G.lifting x)
    (hp : PendingCall x tid "__init_tls" 19 20 stack regs)
    (ready : CallsReady x.machine.external) (space : x.machine.external.currentSpace?.isSome)
    {task : Task} {sc : SyscallEntry} (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall sc) (c : InitTlsCall) (s : InitTlsSyms)
    (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (args : callArguments regs = tlsMmapArgs (c.tlsSize s))
    (inputs : List StepInputs) (hlen : inputs.length = 22) (attempt : StepInputs)

include init copy placed reg ha hp ready space found phase num args hlen in
theorem tlsMmap_enomem_run
    (layout : TlsMmapErrorStack img.code π ρ x.machine.external tid task sc .ENOMEM) :
    ∃ z u, (linuxUserVM img G.knows).run x (.reply [.error .ENOMEM] :: inputs.map .run) = ⟨z, [], .exhausted⟩ ∧
      Running z tid u ∧ Agrees G.lifting z ∧ Thread.pc img u = some (ρ.base + 0x44) ∧ Thread.RegIs G.knows u 5 ⟨64, 4⟩ ∧
      Engine.step Machine.Profile.platform z.machine (.run attempt) =
        .gap (.step "linux-user: address outside the lower canonical range") ∧
      (linuxUserVM img G.knows).run x
        ((.reply [.error .ENOMEM] :: inputs.map .run) ++ [.run attempt]) = ⟨z, [], .stuck⟩ := by
  have denied : ¬Writable img.code x.machine.external (Errno.ENOMEM.result + 8) 8 :=
    fun w => (by decide +kernel : ¬((Errno.ENOMEM.result + 8).toNat + 8 ≤ Memory.userLimit)) w.1
  obtain ⟨_, z, u, h⟩ := tlsMmap_error_reaches_dtv init copy placed G reg ha hp ready space
    found phase c s num args .ENOMEM (tlsMmapMayFail_iff.mpr (by decide)) layout denied inputs hlen
  have rbp : Thread.RegIs G.knows u 5 ⟨64, 4⟩ := h.base
  have gap := h.agrees.run_store_rbp4_externalFailure h.running h.pc
    (placed.instr_bytes (j := 18) rfl) rbp attempt
  have stop : (linuxUserVM img G.knows).step z (.run attempt) = .stuck := by
    change step img G.knows z (.run attempt) = .stuck
    cases eq : step img G.knows z (.run attempt) with
    | reject => exact nomatch gap.symm.trans (step_reject.mp eq)
    | next next events => exact nomatch gap.symm.trans (step_next eq).1
    | stuck => rfl
  refine ⟨z, u, h.trace, h.running, h.agrees, h.pc, rbp, gap, ?_⟩
  rw [DecisionSemantics.run_append h.trace, DecisionSemantics.run_cons_stuck stop]
  rfl

include init copy placed reg ha hp ready space found phase num args hlen in
theorem tlsMmap_low_run (e : Errno) (allowed : TlsMmapMayFail (c.tlsSize s) e)
    (layout : TlsMmapErrorStack img.code π ρ x.machine.external tid task sc e)
    (low : (e.result + 8).toNat + 8 ≤ BackingStore.pageSize) {proc : LinuxUser.Process}
    (fresh : TlsMmapFatal x.machine.external tid task proc (e.result + 8)) (clear : task.clearChildTid = 0)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α) :
    ∃ z u final, (linuxUserVM img G.knows).run x (.reply [.error e] :: inputs.map .run) =
        ⟨z, [], .exhausted⟩ ∧ Running z tid u ∧ Agrees G.lifting z ∧ Thread.pc img u = some (ρ.base + 0x44) ∧
      Thread.RegIs G.knows u 5 ⟨64, e.result + 16⟩ ∧
      CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid obs acc (acc ++ obs x.machine (.reply [.error e])) u ∧
      step img G.knows z (.run attempt) = .next final
        [.trap tid (pushTrapAt (e.result + 8)), .exit task.process (.killed Signal.SIGSEGV true)] ∧
      (linuxUserVM img G.knows).run x ((.reply [.error e] :: inputs.map .run) ++ [.run attempt]) =
        ⟨final, [.trap tid (pushTrapAt (e.result + 8)), .exit task.process (.killed Signal.SIGSEGV true)], .exhausted⟩ ∧
      (∀ t, final.positions t = none) ∧ (∀ t, final.machine.external.task? t = none) ∧ Agrees G.lifting final := by
  have noSlot : ¬Writable img.code x.machine.external (e.result + 8) 8 := by
    intro w
    obtain ⟨sp, hs⟩ := Option.isSome_iff_exists.mp space
    have cur : x.machine.external.currentTask? = some task := by simp [KernelData.currentTask?, hp.current, found]
    have sel : x.machine.external.space? task.space = some sp := by simpa only [KernelData.currentSpace?, cur, Option.bind_some] using hs
    have noneAt := fresh.unmapped
    simp only [KernelData.mappingAt?, sel, Option.bind_some] at noneAt
    obtain ⟨mapping, hm, _⟩ := w.2.1 0 (by decide)
    simp only [Memory.space, hs, Option.getD_some, Nat.add_zero] at hm
    exact nomatch noneAt.symm.trans hm
  obtain ⟨replied, z, u, h⟩ := tlsMmap_error_reaches_dtv init copy placed G reg ha hp ready space
    found phase c s num args e allowed layout noSlot inputs hlen
  obtain ⟨endpoint, final, step, gone, tasks, agree⟩ := tlsMmap_low_end (task := {task with phase := .user}) copy placed G h.agrees h.running
    c s x.machine e replied low h.fn h.label h.index h.pc h.base h.stuck
    (h.store ▸ fresh.copyStack π (argsOf (sc.complete e.result))) clear stack obs acc attempt
  refine ⟨z, u, final, h.trace, h.running, h.agrees, h.pc, h.base, endpoint, step, ?_, gone, tasks, agree⟩
  change (linuxUserVM img G.knows).step z (.run attempt) = _ at step
  rw [DecisionSemantics.run_append h.trace, DecisionSemantics.run_cons_next step]
  rfl
end MappedReply

structure TlsMmapCode (code : CodeMap) (k : KernelData) (space : AddressSpace) : Prop where
  owners : ∀ x ∈ code, ∃ f r, Owns space f r ∧ f ≤ x.1.toNat / BackingStore.pageSize ∧
    x.1.toNat / BackingStore.pageSize < f + r.pageCount
  allocated : ∀ sid sp, k.space? sid = some sp → ∀ x ∈ code, ∀ cell,
    Memory.location sp x.1.toNat = some cell → cell.1 < k.backing.nextPage

def InitTlsMappedOk (s : InitTlsSyms) (code : CodeMap) (t : InitTlsCall) : Prop :=
  InitTlsOk s code t (TlsNeedsMapping s code t) (t.staticWrites s) ∧
    TlsMmapCode code t.mem (Memory.space t.mem)

private theorem tlsMmap_map_code {img : Image KernelData} {k : KernelData} {id : AddressSpaceId}
    {sp : AddressSpace} (selected : k.space? id = some sp) {start count : Nat}
    (empty : sp.Unmapped start count) (h : TlsMmapCode img.code k sp) {sid : AddressSpaceId}
    (held : CodeInSpace img k sid) :
    CodeInSpace img (k.mapFreshPages id start count ⟨true, true, false⟩ .privateAnonymous false) sid := by
  have cmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
    cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]
  letI : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) := {
    eq_swap := by intro a b; rw [cmp, cmp]; exact Std.OrientedCmp.eq_swap
    isLE_trans := by intro a b c; rw [cmp, cmp, cmp]; exact Std.TransCmp.isLE_trans }
  let m := k.mapFreshPages id start count ⟨true, true, false⟩ .privateAnonymous false
  let backed := ({k.backing with nextPage := k.backing.nextPage + count} : BackingStore)
  have backing : m.backing = backed.clearPages k.backing.nextPage count := rfl
  let mapped := sp.mapPages start k.backing.nextPage count ⟨true, true, false⟩ .privateAnonymous false
  have mappedPages {x : BitVec 64 × UInt8} (hx : x ∈ img.code) : mapped.mappingAt? x.1.toNat = sp.mappingAt? x.1.toNat := by
    obtain ⟨f, r, owns, lo, hi⟩ := h.owners _ hx
    let P := x.1.toNat / BackingStore.pageSize
    by_cases zero : count = 0
    · change (sp.mapRegion start _ _).mapping? P = sp.mapping? P
      rw [mapRegion_zero _ _ _ _ zero]
    have apart : f + r.pageCount ≤ start ∨ start + count ≤ f := by
      have test := List.all_eq_true.mp empty (f, r) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr owns.1)
      simpa only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, zero, false_or] using test
    have owners := owns_mapRegion_apart owns start
      ({pageCount := count, permissions := ⟨true,true,false⟩} : AddressSpace.Region)
      (fun i => {backing := some (k.backing.nextPage + i)}) apart.symm
    have pages : mapped.pages[P]? = sp.pages[P]? := by
      change (sp.mapRegion start _ _).pages[P]? = _
      rw [mapRegion_pages _ _ _ _ zero, ite_eq_right]
      change ¬(start ≤ x.1.toNat / BackingStore.pageSize ∧ x.1.toNat / BackingStore.pageSize < start + count)
      omega
    change mapped.mapping? P = sp.mapping? P
    simp only [AddressSpace.mapping?, Std.TreeMap.get?_eq_getElem?, pages,
      region?_of_owns (P := P) (show Owns mapped f r from owners) lo hi, region?_of_owns (P := P) owns lo hi]
  obtain ⟨old, ho, bytes⟩ := held
  obtain ⟨newSpace, hn, hm⟩ : ∃ newSpace, m.space? sid = some newSpace ∧
      ∀ x ∈ img.code, newSpace.mappingAt? x.1.toNat = old.mappingAt? x.1.toNat := by
    change ∃ newSpace, (k.spaces.modify id _).get? sid = some newSpace ∧ _
    simp only [Std.TreeMap.get?_eq_getElem?]
    by_cases same : id = sid
    · subst sid
      obtain rfl := Option.some.inj (ho.symm.trans selected)
      refine ⟨mapped, ?_, fun _ hx => mappedPages hx⟩
      have oldAt : k.spaces[id]? = some old := selected
      rw [Std.TreeMap.getElem?_modify_self, oldAt]
      rfl
    · refine ⟨old, ?_, fun _ _ => rfl⟩
      rw [Std.TreeMap.getElem?_modify]
      have different : compare id sid ≠ .eq := by
        rw [cmp]
        intro eq
        exact same (by cases id; cases sid; congr; exact Nat.compare_eq_eq.mp eq)
      rw [ite_eq_right different]
      exact ho
  refine ⟨newSpace, hn, fun x hx => ?_⟩
  obtain ⟨lim, mapping, found, execute, value⟩ := bytes x hx
  have mappingEq := hm x hx
  refine ⟨lim, mapping, mappingEq.trans found, execute, ?_⟩
  have loc : Memory.location newSpace x.1.toNat = Memory.location old x.1.toNat := by
    simp only [Memory.location, AddressSpace.resolve, mappingEq]
  rw [Memory.byte, loc, backing]
  cases cell : Memory.location old x.1.toNat with
  | none => simpa only [Memory.byte, cell] using value
  | some pair =>
    have lt := h.allocated sid old ho x hx pair cell
    change (backed.clearPages k.backing.nextPage count).read pair.1 pair.2 = x.2
    rw [read_clearPages_outside backed k.backing.nextPage count pair.1 pair.2 (Memory.location_offset _ _ _ _ cell) (fun bad => (Nat.not_le_of_lt lt) bad.1)]
    change k.backing.read pair.1 pair.2 = _
    simpa only [Memory.byte, cell] using value

theorem tlsMmap_reply_allocated {img : Image KernelData} {π : Placement} {K : Knows}
    {L : Lifting img K} {x : State img} {tid stack regs}
    (entry : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (ha : Agrees L x) (hp : PendingCall x tid "__init_tls" 19 20 stack regs)
    (ready : CallsReady x.machine.external) {space : AddressSpace}
    (selected : x.machine.external.currentSpace? = some space)
    (code : TlsMmapCode img.code x.machine.external space) (c : InitTlsCall) (s : InitTlsSyms)
    (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (raw : callArguments regs = tlsMmapArgs (c.tlsSize s))
    (frame : CallsKeptApart c.mem x.machine.external tid id (c.staticWrites s))
    (current : c.mem.current = some tid) (addr : Nat)
    (candidate : (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs (c.tlsSize s))).Candidate space
      x.machine.external.placementFloor addr)
    (valid : Syscalls.Memory.Mmap.validate space x.machine.external.capMmapFloor
      (.decode (tlsMmapArgs (c.tlsSize s))) addr = none) :
    ∃ mapped v z, c.Allocated s x.machine addr mapped ∧ ReturnedRegs regs (BitVec.ofNat 64 addr) v ∧
      CallReturns L x [.value addr] tid "__init_tls" 20 stack (Fn.__init_tls.b20 π) mapped v z := by
  let k := x.machine.external
  let len := c.tlsSize s
  let a := Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs len)
  obtain ⟨task, sc, ht, phase, number, arguments, cont⟩ := hp.entry
  have taskAt : k.currentTask? = some task := by simp [k, KernelData.currentTask?, hp.current, ht]
  have spaceAt : k.space? task.space = some space := by
    simpa only [KernelData.currentSpace?, taskAt, Option.bind_some] using (show k.currentSpace? = some space from selected)
  let m := k.mapFreshPages task.space (addr / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len)
    ⟨true, true, false⟩ .privateAnonymous false
  have run := tlsMmap_execute_allocated k task space len addr profileCpu taskAt selected ready.kvm candidate valid
  obtain ⟨pc, threadReady, saved⟩ := cont (BitVec.ofNat 64 addr)
  have quiet := ready.quiet.task hp.current ht
  have emptyFit : space.Unmapped (addr / BackingStore.pageSize)
      (Syscalls.Memory.Range.pageCount len) ∧ addr ≤ a.addressLimit := by
    have nonzero : len ≠ 0 := by
      rintro eq
      change Syscalls.Memory.Mmap.validate space k.capMmapFloor (.decode (tlsMmapArgs len)) addr = none
        at valid
      rw [eq] at valid
      exact nomatch valid
    have fit : Syscalls.Memory.Range.byteLength len ≤ a.addressLimit := by
      apply Classical.byContradiction
      intro bad
      have rejected :
          Syscalls.Memory.Mmap.validatePlacement space k.capMmapFloor a addr = some Errno.ENOMEM := by
        simp only [Syscalls.Memory.Mmap.validatePlacement, show a.length = len from rfl,
          beq_iff_eq, nonzero, ↓reduceIte, Nat.lt_of_not_ge bad]
      change Syscalls.Memory.Mmap.validate space k.capMmapFloor a addr = none at valid
      simp [Syscalls.Memory.Mmap.validate, rejected] at valid
    have positive : 0 < Syscalls.Memory.Range.byteLength len := by
      have n : 0 < len.toNat := by
        apply Classical.byContradiction
        intro bad
        exact nonzero (BitVec.toNat_inj.mp (by change len.toNat = 0; omega))
      change 0 < ((len.toNat + 4095) / 4096) * 4096
      omega
    have h := candidate
    change a.Candidate space k.placementFloor addr at h
    have notFixed : ¬a.fixed = true := (by decide +kernel : ¬(Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).fixed = true)
    rw [Syscalls.Memory.Mmap.Arguments.Candidate, ite_eq_right notFixed,
      ite_eq_left (show 0 < Syscalls.Memory.Range.byteLength a.length ∧ Syscalls.Memory.Range.byteLength a.length ≤ a.addressLimit from ⟨positive, fit⟩)] at h
    exact ⟨h.2.2.2, by have := h.2.2.1; omega⟩
  have empty := emptyFit.1
  have restart : Errno.restartCode? (BitVec.ofNat 64 addr) = none := by
    have low := emptyFit.2
    have limit : a.addressLimit ≤ 2 ^ 48 := by
      unfold Syscalls.Memory.Mmap.Arguments.addressLimit Syscalls.Memory.Range.taskSize
        AddressSpace.userAddressLimit
      split <;> omega
    apply restartCode?_eq_none_of_lt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have effect : ReturnsToCaller img k m tid (BitVec.ofNat 64 addr) (sc.complete (BitVec.ofNat 64 addr)).RIP := by
    refine ⟨hp.current, ?_, ?_, (quiet.noRseq.of_tasks (k' := m) rfl).areasKept, fun _ _ => rfl,
      fun _ h => tlsMmap_map_code spaceAt empty code h, ready.noHandler _ _, ?_, restart⟩
    · intro t found
      obtain rfl := Option.some.inj (found.symm.trans ht)
      exact ⟨t, sc, ht, phase, rfl, rfl, threadReady, quiet.signals⟩
    · intro t found
      obtain rfl := Option.some.inj (found.symm.trans ht)
      exact quiet.notify
    · exact fun hit => ready.noHandler _ _ ((HandlerAt.congr (k₀ := k) (k := m) rfl rfl).mp hit)
  obtain ⟨t', sc', found, phase', ret⟩ := ha.reply_syscall hp.current hp.position ht phase quiet.filters
    (by rw [number, arguments, num, raw]; exact run) rfl effect pc (Image.func_of_entry entry)
    (show (Fn.__init_tls.ir π).blocks 20 = _ from rfl)
  obtain rfl : t' = task := Option.some.inj (found.symm.trans ht)
  obtain rfl : sc' = sc := Task.Phase.syscall.inj (phase'.symm.trans phase)
  obtain ⟨z, returns⟩ := ReplyReturns.callReturns (L := L) (k' := m) ret hp.current ht phase
  have spEq : Memory.space x.machine.external = space := congrArg (fun choice => choice.getD {}) selected
  refine ⟨m, _, z, ⟨⟨num ▸ raw ▸ hp.madeCall, run⟩, spEq ▸ candidate, spEq ▸ valid, ?_, tid, current, frame⟩, saved, returns⟩
  change m = k.mapFreshPages ((k.currentTask?.map (·.space)).getD default) _ _ _ _ _
  have perms : a.permissions = ⟨true, true, false⟩ := (by decide +kernel :
    (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).permissions = ⟨true, true, false⟩)
  change m = k.mapFreshPages _ _ _ a.permissions _ _
  rw [taskAt, perms]
  rfl

def InitTlsSetThreadArea (img : Image KernelData) (_π : Placement) : Prop :=
  SatisfiesCalls img "__set_thread_area" setThreadAreaSpec

def callsOnlySpec : FnSpec KernelData where
  Ctx := Unit
  pre _ _ _ := False
  post _ _ := False

def CopyTlsBounded (img : Image KernelData) (π : Placement) (B : Nat → Nat) : Prop :=
  VM.PureCallBound img "__copy_tls" (copyTlsSpec (π.sym "__libc") img.code) fun c => B c.ctxSize

def InitTlsDeployed (img : Image KernelData) (π : Placement) : Prop :=
  ∃ B : Nat → Nat, (∀ a b, a ≤ b → B a ≤ B b) ∧ CopyTlsBounded img π B

@[vm_env "__init_tls"]
def initTlsEnv : VmEnvironmentFragment KernelData where
  callees := [
    { name := "__copy_tls", sig := FnSig.abi,
      spec := fun img π => copyTlsSpec (π.sym "__libc") img.code, source := ``copyTls_satisfies },
    { name := "__set_thread_area", sig := FnSig.abi, spec := fun _ _ => callsOnlySpec,
      calls := some InitTlsSetThreadArea, source := ``setThreadArea_satisfies }]
  deployment := some InitTlsDeployed

def InitTlsContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩ →
    Fn.__init_tls.code.Placed π img.code →
    initTlsEnv.Linked π img.code → initTlsEnv.HoldsCalls img π →
    SatisfiesCalls img "__init_tls" (initTlsSpec (InitTlsSyms.of π) img.code)

namespace InitTls

def BuiltinCopyLayout : Prop :=
  ∀ {c : InitTlsCall} {s : InitTlsSyms} {code : CodeMap} (ok : InitTlsOk s code c)
    (v : Values Value Reg.count) (m : KernelData),
    let cc : CopyTlsCall := ⟨v,m,c.mods s⟩
    Memory.space m = Memory.space c.mem →
    v[22].get 1 = 0 → (∀ i : Fin Reg.count, i ∈ [3,5,12,13] → v[i] = ⟨64,v[i].get 64⟩) →
    cc.rsp = c.rsp - 32 → cc.block = s.builtinTls → cc.td s.libc = c.td s →
    (memLoad m cc.rsp 64).toNat < Memory.userLimit →
    memLoad m (s.libc+16) 64 = c.tlsHead s → memLoad m s.mainTls 64 = memLoad c.mem s.mainTls 64 →
    memLoad m (s.mainTls+8) 64 = c.image s → memLoad m (s.mainTls+16) 64 = c.len s →
    memLoad m (s.mainTls+40) 64 = c.size s →
    CopyTlsOk s.libc code cc ∧ cc.CopiesApart s.libc ∧
    ∀ w ∈ cc.pushes ++ cc.loop s.libc ++ cc.final s.libc,
      ((c.rsp-80).toNat ≤ w.1.toNat ∧ w.1.toNat+w.2 ≤ (c.rsp-80).toNat+48) ∨
      (s.builtinTls.toNat ≤ w.1.toNat ∧ w.1.toNat+w.2 ≤ s.builtinTls.toNat+builtinTlsSize)

end InitTls

structure InitTlsAfterCopy (c : InitTlsCall) (s : InitTlsSyms) (v : Values Value Reg.count)
    (m : KernelData) : Prop where
  frame : KeptApart.AfterTimers c.mem m (c.writes s)
  td : v[0].get 64 = c.td s
  rsp : v[4].get 64 = c.rsp - 24
  saved : RegistersPreserved [5,12,13,14,15,22,39,50,51] c.args v
  rbx : memLoad m (c.rsp - 8) 64 = c.args[3].get 64
  ret : memLoad m c.rsp 64 = memLoad c.mem c.rsp 64
  sysinfo : memLoad m s.sysinfo 64 = memLoad c.mem s.sysinfo 64
  link : memLoad m (c.td s + 8) 64 = s.builtinTls
  count : memLoad m s.builtinTls 64 = c.tlsCnt s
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
  copied : (c.tls s).isSome → memLoad m (s.builtinTls + 8) 64 = c.td s - c.size s ∧
    ∀ i < (c.len s).toNat, memLoad m (c.td s - c.size s + BitVec.ofNat 64 i) 8 =
      memLoad c.mem (c.image s + BitVec.ofNat 64 i) 8

noncomputable def initTlsThreadPointerBudget (img : Image KernelData) : Nat :=
  64 + callsBudget img "__set_thread_area" setThreadAreaSpec 0

def InitTlsThreadPointerSegment : Prop :=
  ∀ {img : Image KernelData} {π : Placement}, img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩ →
    Fn.__init_tls.code.Placed π img.code → initTlsEnv.HoldsCalls img π →
    ∀ (c : InitTlsCall) (tid : Tid), c.mem.current = some tid → TaskAlone c.mem tid →
      InitTlsOk (InitTlsSyms.of π) img.code c →
      ∀ v m, InitTlsAfterCopy c (InitTlsSyms.of π) v m →
      ∀ stack {K : Knows} (L : Lifting img K) (α : Type) (obs : KernelState → Decision → List α) acc,
        CallsSegment L tid obs (CallsEnd img (initTlsSpec (InitTlsSyms.of π) img.code) c stack tid obs acc)
          (initTlsThreadPointerBudget img) acc ⟨"__init_tls", 22, 0, ⟨v, Fn.__init_tls.b22 π, m⟩, stack⟩

theorem tlsMmap_copy_segment {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    {B : Nat → Nat} (bounded : CopyTlsBounded img π B) (mono : ∀ a b, a ≤ b → B a ≤ B b)
    (source : Satisfies img "__copy_tls" (copyTlsSpec (π.sym "__libc") img.code))
    (c : InitTlsCall) (s : InitTlsSyms) (v : Values Value Reg.count) (m : KernelData)
    (stack : List (Frame KernelData)) (push : Writable img.code m (v[4].get 64 - 8) 8)
    {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {b : Nat} {acc : List α}
    (resume : ∀ args : Values Value Reg.count,
      args[7].get 64 = v[0].get 64 → args[4].get 64 = v[4].get 64 - 8 →
      RegistersPreserved calleeSaved v args →
      let cc : CopyTlsCall := ⟨args, memStore m (v[4].get 64 - 8) (π.pc Fn.__init_tls.code 81), c.mods s⟩
      CopyTlsOk (π.sym "__libc") img.code cc ∧
        ∀ o, (copyTlsSpec (π.sym "__libc") img.code).post cc o →
          CallsSegment L tid obs Q b acc ⟨"__init_tls", 22, 0, ⟨o.values, Fn.__init_tls.b22 π, o.store⟩, stack⟩) :
    CallsSegment L tid obs Q (2 + (B (c.mappedSize s) + 1 + b)) acc
      ⟨"__init_tls", 20, 0, ⟨v, Fn.__init_tls.b20 π, m⟩, stack⟩ := by
  obtain ⟨args, t, before, enter, raw, sp, kept⟩ := tlsMmap_to_copy_calleeSaved init copy v m stack push
  let pc := π.pc Fn.__init_tls.code 81
  let saved := memStore m (v[4].get 64 - 8) pc
  let cc : CopyTlsCall := ⟨args, saved, c.mods s⟩
  obtain ⟨data, tail⟩ := resume args raw sp kept
  have pre : (copyTlsSpec (π.sym "__libc") img.code).pre cc args saved := ⟨rfl, rfl, data⟩
  have fn := Image.func_of_entry init
  apply CallsInvariant.steps (fun loc => loc _ _ 20 _ fn rfl) before
  have after : CallsSegment L tid obs Q (B cc.ctxSize + 1 + b) acc t := by
    apply CallsInvariant.of_satisfies source bounded pre enter
    intro o post
    refine ⟨_, ret_call_next img _ _ _ _ _ _ _ ?_ fn (show (Fn.__init_tls.ir π).blocks 22 = _ from rfl), tail o post⟩
    have tag := post.1.2.2.2.1
    change o.tag = some ⟨64, memLoad saved (args[4].get 64) 64⟩ at tag
    rw [sp, show memLoad saved (v[4].get 64 - 8) 64 = pc from
      memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ push] at tag
    rw [tag]
    simp [Frame.accepts, pc]
  exact after.mono (Nat.add_le_add_right (Nat.add_le_add_right
    (mono _ _ (c.copySize_le_mappedSize s args saved)) 1) b)

def InitTlsMappedSuccess {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (c : InitTlsCall) (s : InitTlsSyms) (π : Placement) (tid : Tid) (stack : List (Frame KernelData))
    (y : State img) (regs : Values Value Reg.count) (budget : Nat) : Prop :=
  ∀ addr,
    let a := Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs (c.tlsSize s))
    let space := Memory.space y.machine.external
    a.Candidate space y.machine.external.placementFloor addr →
      Syscalls.Memory.Mmap.validate space y.machine.external.capMmapFloor a addr = none →
    ∃ mapped v z, c.Allocated s y.machine addr mapped ∧ ReturnedRegs regs (BitVec.ofNat 64 addr) v ∧
      CallReturns G.lifting y [.value addr] tid "__init_tls" 20 stack (Fn.__init_tls.b20 π) mapped v z ∧
      ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
        ∃ Inv, CallsProgress G.lifting tid obs (fun acc' u =>
          CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid obs acc acc' u ∧
            ∃ o, u.cursor.finish (dialect img.code) = .returned o) Inv ∧
          (ExpiryLocalImage img → CallsExpiryKept Inv) ∧
          Inv budget (acc ++ obs y.machine (.reply [.value addr]))
            ⟨"__init_tls", 20, 0, ⟨v, Fn.__init_tls.b20 π, z.machine.external⟩, stack⟩

theorem tlsMmap_mappedSuccess_of_bound {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (G : Image.Instrs engineMachine img) {y : State img} {tid stack regs}
    (ha : Agrees G.lifting y) (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (ready : CallsReady y.machine.external) {space : AddressSpace}
    (hspace : y.machine.external.currentSpace? = some space)
    (code : TlsMmapCode img.code y.machine.external space) (c : InitTlsCall) (s : InitTlsSyms)
    (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (raw : callArguments regs = tlsMmapArgs (c.tlsSize s))
    (frame : CallsKeptApart c.mem y.machine.external tid id (c.staticWrites s))
    (current : c.mem.current = some tid)
    (source : Satisfies img "__copy_tls" (copyTlsSpec (π.sym "__libc") img.code))
    (B : Nat → Nat) (mono : ∀ i j, i ≤ j → B i ≤ B j) (bounded : CopyTlsBounded img π B) :
    ∀ b : Nat,
      (∀ addr mapped v z, c.Allocated s y.machine addr mapped →
        ReturnedRegs regs (BitVec.ofNat 64 addr) v →
        CallReturns G.lifting y [.value addr] tid "__init_tls" 20 stack (Fn.__init_tls.b20 π) mapped v z →
        Writable img.code z.machine.external (v[4].get 64 - 8) 8 ∧
        ∀ args : Values Value Reg.count, args[7].get 64 = BitVec.ofNat 64 addr →
          args[4].get 64 = v[4].get 64 - 8 → RegistersPreserved calleeSaved v args →
          let cc : CopyTlsCall := ⟨args, memStore z.machine.external (v[4].get 64 - 8) (π.pc Fn.__init_tls.code 81), c.mods s⟩
          CopyTlsOk (π.sym "__libc") img.code cc ∧
            ∀ o, (copyTlsSpec (π.sym "__libc") img.code).post cc o →
              ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
                CallsSegment G.lifting tid obs (fun acc' u =>
                  CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid obs acc acc' u ∧
                    ∃ out, u.cursor.finish (dialect img.code) = .returned out)
                  b (acc ++ obs y.machine (.reply [.value addr]))
                  ⟨"__init_tls", 22, 0, ⟨o.values, Fn.__init_tls.b22 π, o.store⟩, stack⟩) →
      InitTlsMappedSuccess G c s π tid stack y regs (2 + (B (c.mappedSize s) + 1 + b)) := by
  intro b resume addr
  dsimp only
  intro candidate valid
  have sp : Memory.space y.machine.external = space := by simp only [Memory.space, hspace, Option.getD_some]
  obtain ⟨mapped, v, z, allocation, ret, accepted⟩ := tlsMmap_reply_allocated init ha hp ready hspace
    code c s num raw frame current addr (sp ▸ candidate) (sp ▸ valid)
  obtain ⟨push, data⟩ := resume addr mapped v z allocation ret accepted
  refine ⟨mapped, v, z, allocation, ret, accepted, ?_⟩
  intro α obs acc
  apply tlsMmap_copy_segment init copy bounded mono source c s v z.machine.external stack push
  intro args block rsp kept
  obtain ⟨ok, tail⟩ := data args (by rw [block, ret.1, Value.get_mk64]) rsp kept
  exact ⟨ok, fun o post => tail o post α obs acc⟩

theorem tlsMmap_mappedSuccess {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (G : Image.Instrs engineMachine img) {y : State img} {tid stack regs}
    (ha : Agrees G.lifting y) (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (ready : CallsReady y.machine.external) {space : AddressSpace}
    (hspace : y.machine.external.currentSpace? = some space)
    (code : TlsMmapCode img.code y.machine.external space) (c : InitTlsCall) (s : InitTlsSyms)
    (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (raw : callArguments regs = tlsMmapArgs (c.tlsSize s))
    (frame : CallsKeptApart c.mem y.machine.external tid id (c.staticWrites s))
    (current : c.mem.current = some tid) (env : initTlsEnv.HoldsCalls img π) :
    ∃ B : Nat → Nat, (∀ i j, i ≤ j → B i ≤ B j) ∧ CopyTlsBounded img π B ∧
      ∀ b : Nat,
      (∀ addr mapped v z, c.Allocated s y.machine addr mapped →
        ReturnedRegs regs (BitVec.ofNat 64 addr) v →
        CallReturns G.lifting y [.value addr] tid "__init_tls" 20 stack (Fn.__init_tls.b20 π) mapped v z →
        Writable img.code z.machine.external (v[4].get 64 - 8) 8 ∧
        ∀ args : Values Value Reg.count, args[7].get 64 = BitVec.ofNat 64 addr →
          args[4].get 64 = v[4].get 64 - 8 → RegistersPreserved calleeSaved v args →
          let cc : CopyTlsCall := ⟨args, memStore z.machine.external (v[4].get 64 - 8) (π.pc Fn.__init_tls.code 81), c.mods s⟩
          CopyTlsOk (π.sym "__libc") img.code cc ∧
            ∀ o, (copyTlsSpec (π.sym "__libc") img.code).post cc o →
              ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
                CallsSegment G.lifting tid obs (fun acc' u =>
                  CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid obs acc acc' u ∧
                    ∃ out, u.cursor.finish (dialect img.code) = .returned out)
                  b (acc ++ obs y.machine (.reply [.value addr]))
                  ⟨"__init_tls", 22, 0, ⟨o.values, Fn.__init_tls.b22 π, o.store⟩, stack⟩) →
      InitTlsMappedSuccess G c s π tid stack y regs (2 + (B (c.mappedSize s) + 1 + b)) := by
  obtain ⟨⟨source, _, _⟩, B, mono, bounded⟩ := env
  exact ⟨B, mono, bounded, tlsMmap_mappedSuccess_of_bound init copy G ha hp ready hspace code
    c s num raw frame current source B mono bounded⟩

def InitTlsMappedLow {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (c : InitTlsCall) (s : InitTlsSyms) (ρ : Placement) (tid : Tid) (stack : List (Frame KernelData))
    (y : State img) : Prop :=
  ∀ e : Errno, TlsMmapErrno e → (e.result + 8).toNat + 8 ≤ BackingStore.pageSize →
    ∀ task proc, TlsMmapFatal c.mem tid task proc (e.result + 8) →
    ∀ (inputs : List StepInputs), inputs.length = 22 → ∀ attempt : StepInputs,
    ∃ z u final, (linuxUserVM img G.knows).run y (.reply [.error e] :: inputs.map .run) =
        ⟨z, [], .exhausted⟩ ∧ Running z tid u ∧ Agrees G.lifting z ∧
      Thread.pc img u = some (ρ.base + 0x44) ∧ Thread.RegIs G.knows u 5 ⟨64, e.result + 16⟩ ∧
      CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid (fun st d => [(st, d)]) []
        [(y.machine, .reply [.error e])] u ∧
      step img G.knows z (.run attempt) = .next final [.trap tid (pushTrapAt (e.result + 8)),
        .exit task.process (.killed Signal.SIGSEGV true)] ∧
      (∀ t, final.positions t = none) ∧ (∀ t, final.machine.external.task? t = none) ∧
      Agrees G.lifting final

theorem tlsMmap_mappedLow {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (placed : Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (reg : TlsDtvRegisters G)
    {x : State img} {tid stack regs} (ha : Agrees G.lifting x)
    (hp : PendingCall x tid "__init_tls" 19 20 stack regs)
    (ready : CallsReady x.machine.external) (space : x.machine.external.currentSpace?.isSome)
    (c : InitTlsCall) (s : InitTlsSyms) (mapping : TlsNeedsMapping s img.code c)
    (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (args : callArguments regs = tlsMmapArgs (c.tlsSize s))
    {written : KernelData} (frame : KeptApart c.mem written (c.staticWrites s))
    (changed : PhaseChanged written x.machine.external tid)
    (layout : ∀ task sc, x.machine.external.task? tid = some task → task.phase = .syscall sc →
      ∀ e : Errno, (e.result + 8).toNat + 8 ≤ BackingStore.pageSize →
        TlsMmapErrorStack img.code π ρ x.machine.external tid task sc e) :
    InitTlsMappedLow G c s ρ tid stack x := by
  intro e allowed low task proc fresh inputs hlen attempt
  obtain ⟨backing, hw⟩ := frame.1
  obtain ⟨old, phase, hold, _, _, hg⟩ := changed
  have cf : c.mem.task? tid = some old := by rw [hw] at hold; exact hold
  have eq : old = task := Option.some.inj (cf.symm.trans fresh.alone.found)
  subst old
  have cur : c.mem.current = some tid := by
    have current := hp.current
    rw [hg, hw] at current
    exact current
  obtain ⟨start, hs, _, hc⟩ := mapping.execReset
  simp only [KernelData.currentTask?, cur, Option.bind_some, cf, Option.some.injEq] at hs
  subst start
  have pending : TlsMmapFatal x.machine.external tid {task with phase} proc (e.result + 8) := by
    rw [hg, hw]
    exact fresh.setPhaseBacking phase backing
  obtain ⟨atCall, sc, found, callPhase, _⟩ := hp.entry
  obtain rfl : atCall = {task with phase} := Option.some.inj (found.symm.trans pending.alone.found)
  obtain ⟨z, u, final, path, hr, agree, pc, base, endpoint, step, _, gone, tasks, agree'⟩ :=
    tlsMmap_low_run (task := {task with phase}) init copy placed G reg ha hp ready space found callPhase c s num args inputs hlen
      attempt e (tlsMmapMayFail_iff.mpr allowed) (layout _ _ found callPhase e low) low pending hc
      (fun st d => [(st, d)]) []
  exact ⟨z, u, final, path, hr, agree, pc, base, endpoint, step, gone, tasks, agree'⟩

def InitTlsMappedEnomem {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (ρ : Placement) (tid : Tid) (y : State img) : Prop :=
  ∀ inputs : List StepInputs, inputs.length = 22 → ∀ attempt : StepInputs,
    ∃ z u, (linuxUserVM img G.knows).run y (.reply [.error .ENOMEM] :: inputs.map .run) = ⟨z, [], .exhausted⟩ ∧
      Running z tid u ∧ Agrees G.lifting z ∧ Thread.pc img u = some (ρ.base + 0x44) ∧
      Thread.RegIs G.knows u 5 ⟨64, 4⟩ ∧
      Engine.step Machine.Profile.platform z.machine (.run attempt) =
        .gap (.step "linux-user: address outside the lower canonical range") ∧
      (linuxUserVM img G.knows).run y ((.reply [.error .ENOMEM] :: inputs.map .run) ++ [.run attempt]) =
        ⟨z, [], .stuck⟩

theorem tlsMmap_error_branches {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩)
    (placed : Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (reg : TlsDtvRegisters G)
    {x : State img} {tid stack regs} (ha : Agrees G.lifting x)
    (hp : PendingCall x tid "__init_tls" 19 20 stack regs)
    (ready : CallsReady x.machine.external) (space : x.machine.external.currentSpace?.isSome)
    (c : InitTlsCall) (s : InitTlsSyms) (mapping : TlsNeedsMapping s img.code c)
    (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (args : callArguments regs = tlsMmapArgs (c.tlsSize s))
    {written : KernelData} (frame : KeptApart c.mem written (c.staticWrites s))
    (changed : PhaseChanged written x.machine.external tid)
    {task : Task} {sc : SyscallEntry} (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall sc)
    (layout : TlsMmapErrorStack img.code π ρ x.machine.external tid task sc .ENOMEM) :
    InitTlsMappedLow G c s ρ tid stack x ∧ InitTlsMappedEnomem G ρ tid x := by
  refine ⟨tlsMmap_mappedLow init copy placed G reg ha hp ready space c s mapping num args frame changed ?_, ?_⟩
  · intro other call ht hs e _
    obtain rfl := Option.some.inj (ht.symm.trans found)
    obtain rfl := Task.Phase.syscall.inj (hs.symm.trans phase)
    exact (tlsMmap_errorStack_iff _ _ _ _ _ _ _ .ENOMEM e).mp layout
  · intro inputs hlen attempt
    exact tlsMmap_enomem_run init copy placed G reg ha hp ready space found phase c s num args inputs hlen attempt layout

def TlsMmapErrorPrefix {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (tid : Tid) (y : State img) (e : Errno) (Q : State img → Prop) : Prop :=
  ∃ z, (linuxUserVM img G.knows).step y (.reply [.error e]) = .next z [] ∧
    armedCount z.machine.external ≤ armedCount y.machine.external ∧ RunPrefix G tid Q 22 z

theorem tlsMmap_error_high (e : Errno) (high : ¬ ((e.result + 8).toNat + 8 ≤ BackingStore.pageSize)) :
    0xfffffffffffff000#64 ≤ e.result + 16 - 8 := by
  have bounds := e.property
  change ¬ (e.result + 8).toNat + 8 ≤ 4096 at high
  have neg : e.result = -BitVec.ofNat 64 e.val := by simp [Errno.result, BitVec.ofInt_neg]
  rw [neg] at high ⊢
  have small : BitVec.ofNat 64 e.val ≤ 4095#64 := by
    change e.val % 2^64 ≤ 4095
    omega
  have highBV : ¬ (-BitVec.ofNat 64 e.val + 8 ≤ 4088#64) := by
    change ¬ ((-BitVec.ofNat 64 e.val + 8).toNat ≤ 4088)
    omega
  bv_omega

def TlsMmapHighReplies {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (tid : Tid) (y : State img) (ρ : Placement) : Prop :=
  ∀ e : Errno, TlsMmapErrno e → ¬ ((e.result + 8).toNat + 8 ≤ BackingStore.pageSize) →
    TlsMmapErrorPrefix G tid y e fun z => ∃ u, Running z tid u ∧
      Thread.pc img u = some (ρ.base + 0x44) ∧ Thread.RegIs G.knows u 5 ⟨64, e.result + 16⟩ ∧
      ∀ attempt, Engine.step Machine.Profile.platform z.machine (.run attempt) =
        .gap (.step "linux-user: address outside the lower canonical range") ∧
        (linuxUserVM img G.knows).run z [.run attempt] = ⟨z, [], .stuck⟩

structure TlsDtvTrap {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (z : State img) (task : Task) (addr : BitVec 64) : Prop where
  missing : z.machine.external.process? task.process = none → ∀ i,
    StoreGrowthRefused z.machine.external task addr i →
    Engine.step Machine.Profile.platform z.machine (.run i) = .reject ∧
      step img G.knows z (.run i) = .reject
  globalInit : ∀ proc, z.machine.external.process? task.process = some proc →
    task.process.requireNotGlobalInit z.machine.external.hostFacts.nestedPidNamespace = .error .exitInitNamespace → ∀ i,
    StoreGrowthRefused z.machine.external task addr i →
    Engine.step Machine.Profile.platform z.machine (.run i) =
        .gap (.feature "exiting PID 1 without a known nested PID namespace") ∧
      step img G.knows z (.run i) = .stuck

  missingParent : ∀ tid, z.machine.external.current = some tid →
    ∀ proc, z.machine.external.process? task.process = some proc →
    (lastExitParent task.process tid z.machine.external.namespaceReaper proc.parentThread).isSome = true →
    task.process.requireNotGlobalInit z.machine.external.hostFacts.nestedPidNamespace = .ok () →
    (task.process = .namespaceInit → tid = z.machine.external.namespaceReaper → ∀ other child,
      z.machine.external.process? other = some child → other ≠ task.process →
        child.exitStatus.isSome = true ∧ child.parentThread = some tid) → ∀ i,
    StoreGrowthRefused z.machine.external task addr i →
    Engine.step Machine.Profile.platform z.machine (.run i) =
        .gap (.feature "missing parent thread of an exiting process") ∧
      step img G.knows z (.run i) = .stuck
  namespaceShutdown : ∀ tid, z.machine.external.current = some tid →
    ∀ proc, z.machine.external.process? task.process = some proc →
    task.process = .namespaceInit → tid = z.machine.external.namespaceReaper →
    task.process.requireNotGlobalInit z.machine.external.hostFacts.nestedPidNamespace = .ok () →
    ∀ other child, other ≠ task.process → z.machine.external.process? other = some child →
      ¬(child.exitStatus.isSome = true ∧ child.parentThread = some tid) → ∀ i,
    StoreGrowthRefused z.machine.external task addr i →
    Engine.step Machine.Profile.platform z.machine (.run i) =
        .gap (.feature "PID namespace shutdown with remaining processes") ∧
      step img G.knows z (.run i) = .stuck
  exits : ∀ tid, z.machine.external.current = some tid →
    ∀ proc, z.machine.external.process? task.process = some proc →
    lastExitParent task.process tid z.machine.external.namespaceReaper proc.parentThread = none →
    task.process.requireNotGlobalInit z.machine.external.hostFacts.nestedPidNamespace = .ok () →
    (task.process = .namespaceInit → tid = z.machine.external.namespaceReaper → ∀ other child,
      z.machine.external.process? other = some child → other ≠ task.process →
      child.exitStatus.isSome = true ∧ child.parentThread = some tid) → ∀ i,
    StoreGrowthRefused z.machine.external task addr i → ∃ final,
      step img G.knows z (.run i) = .next final
        [.trap tid (pushTrapAt addr), .exit task.process (proc.groupExit.getD (.killed Signal.SIGSEGV true))] ∧
      (∀ t, final.positions t = none) ∧ (∀ t, final.machine.external.task? t = none) ∧ Agrees G.lifting final

  ordinary : ∀ tid, z.machine.external.current = some tid → LastExitReady z.machine.external tid task.process →
    ∀ proc, z.machine.external.process? task.process = some proc → ∀ i,
    StoreGrowthRefused z.machine.external task addr i → ∃ final,
      step img G.knows z (.run i) = .next final
        [.trap tid (pushTrapAt addr), .exit task.process (proc.groupExit.getD (.killed Signal.SIGSEGV true))] ∧
      (∀ t, final.positions t = none) ∧ (∀ t, final.machine.external.task? t = none) ∧ Agrees G.lifting final

theorem TlsDtvTrap.refused {img G z tid th task addr i} (h : @TlsDtvTrap img G z task addr)
    (current : z.machine.external.current = some tid)
    (denied : StoreGrowthRefused z.machine.external task addr i) : LowStoreOutcome G.lifting z tid th task addr i := by
  classical
  cases found : z.machine.external.process? task.process with
  | none => exact .rejected found (h.missing found i denied).1 (h.missing found i denied).2
  | some proc =>
    rcases requireNotGlobalInit_cases task.process z.machine.external.hostFacts.nestedPidNamespace with global | global
    ·
      obtain ⟨machine,vm⟩ := h.globalInit proc found global i denied
      exact .globalInit global machine vm
    ·
      by_cases children : task.process = .namespaceInit → tid = z.machine.external.namespaceReaper →
          ∀ pid child, z.machine.external.process? pid = some child → pid ≠ task.process →
            child.exitStatus.isSome = true ∧ child.parentThread = some tid
      · cases parent : (lastExitParent task.process tid z.machine.external.namespaceReaper proc.parentThread) with
        | none =>
          obtain ⟨final,vm,positions,tasks,agrees⟩ := h.exits tid current proc found parent global children i denied
          exact .exited proc found ⟨false,final,vm,positions,tasks,agrees⟩
        | some owner =>
          obtain ⟨machine,vm⟩ := h.missingParent tid current proc found (by simp [parent]) global children i denied
          have hasParent : proc.parentThread.isSome = true := by
            cases hp : proc.parentThread with
            | none => simp [lastExitParent,hp] at parent
            | some _ => rfl
          exact .missingParent proc found hasParent machine vm
      · have init : task.process = .namespaceInit := Classical.byContradiction fun ne => children (fun eq => (ne eq).elim)
        have leader : tid = z.machine.external.namespaceReaper := Classical.byContradiction fun ne =>
          children (fun _ eq => (ne eq).elim)
        have bad : ∃ pid child, z.machine.external.process? pid = some child ∧ pid ≠ task.process ∧
            ¬(child.exitStatus.isSome = true ∧ child.parentThread = some tid) := by
          apply Classical.byContradiction
          intro none
          exact children fun _ _ pid child entry different => Classical.byContradiction fun rest =>
            none ⟨pid,child,entry,different,rest⟩
        obtain ⟨pid,child,entry,ne,bad⟩ := bad
        obtain ⟨machine,vm⟩ := h.namespaceShutdown tid current proc found init leader global pid child ne entry bad i denied
        exact .namespaceShutdown pid child init leader ne entry bad machine vm

def TlsMmapLowStore {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (tid : Tid) (y : State img) (ρ : Placement) (initial : KernelData) : Prop :=
  ∀ e : Errno, TlsMmapErrno e → (e.result + 8).toNat + 8 ≤ BackingStore.pageSize →
    TlsMmapErrorPrefix G tid y e fun z => ∃ u task,
      Running z tid u ∧ StoreFaultSite.dtv G.knows img tid u (ρ.base + 0x44) (e.result + 16) task ∧
        TlsDtvWrite img u ρ (e.result + 8) ∧ TlsDtvTrap G z task (e.result + 8) ∧
        (LastExitReady initial tid task.process → LastExitReady z.machine.external tid task.process) ∧
        (∃ first, initial.task? tid = some first ∧ first.process = task.process) ∧
        ∀ i, LowStoreOutcome G.lifting z tid u task (e.result + 8) i

def InitTlsMappedReplies {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (c : InitTlsCall) (s : InitTlsSyms) (π ρ : Placement) (tid : Tid)
    (stack : List (Frame KernelData)) (remaining : Nat) (y : State img) : Prop :=
  ∃ regs, PendingCall y tid "__init_tls" 19 20 stack regs ∧
    callNumber regs = Syscalls.Memory.Mmap.number ∧ callArguments regs = tlsMmapArgs (c.tlsSize s) ∧
    InitTlsMappedSuccess G c s π tid stack y regs remaining ∧
    (∀ e : Errno, TlsMmapErrno e → (e.result + 8).toNat + 8 ≤ BackingStore.pageSize →
      ∀ task proc, TlsMmapFatal c.mem tid task proc (e.result + 8) →
      TlsMmapErrorPrefix G tid y e fun z => ∃ u, Running z tid u ∧
        Thread.pc img u = some (ρ.base + 0x44) ∧ Thread.RegIs G.knows u 5 ⟨64, e.result + 16⟩ ∧
        CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid (fun st d => [(st, d)]) []
          [(y.machine, .reply [.error e])] u ∧
        ∀ attempt, ∃ final, step img G.knows z (.run attempt) =
          .next final [.trap tid (pushTrapAt (e.result + 8)), .exit task.process (.killed Signal.SIGSEGV true)] ∧
          (∀ t, final.positions t = none) ∧ (∀ t, final.machine.external.task? t = none) ∧ Agrees G.lifting final) ∧
    TlsMmapHighReplies G tid y ρ ∧ TlsMmapLowStore G tid y ρ c.mem

def InitTlsMappedContract : Prop :=
  ∀ (img : Image KernelData) (π ρ : Placement),
    img.entry "__init_tls" = some ⟨Fn.__init_tls.fn, π⟩ → Fn.__init_tls.code.Placed π img.code →
    img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, ρ⟩ → Fn.__copy_tls.code.Placed ρ img.code →
    π.sym "__copy_tls" = ρ.base → π.sym "__libc" = ρ.sym "__libc" →
    initTlsEnv.Linked π img.code → initTlsEnv.HoldsCalls img π →
    ∀ (G : Image.Instrs engineMachine img), TlsDtvRegisters G →
    ∀ limit, ∃ budget : Nat, ∀ (c : InitTlsCall),
      let s := InitTlsSyms.of π
      c.mappedSize s ≤ limit → (initTlsMappedSpec img s).pre c c.args c.mem →
      TlsMmapCode img.code c.mem (Memory.space c.mem) →
      ∀ stack, ∃ t, Thread.enterFn img "__init_tls" c.args c.mem stack = some t ∧
        ∀ (tid : Tid) (x : State img), Running x tid t → Agrees G.lifting x → OnlyTask x.machine tid →
          NoExternalZombie x.machine.external →
          ∃ n remaining, n + 1 + remaining ≤ budget ∧ n + 24 ≤ budget ∧
            RunPrefix G tid (InitTlsMappedReplies G c s π ρ tid stack remaining) n x

example (p q : Phdr) (hp : p.type = 7) (hq : q.type = 7) (hn : p.addr ≠ 0) (hz : q.addr = 0) :
    (scanPhdrs 0 0 0 [p]).2.1 = some p ∧ (scanPhdrs 0 0 0 [p, q]).2.1 = none := by
  simp [scanPhdrs, scanPhdr, hp, hq, hz, PT_PHDR, Elf.PT_DYNAMIC, Elf.PT_TLS] <;> exact hn

example : (Fn.__init_tls.code.relocs.filter (·.kind == .plt32)).map (·.sym) =
    ["__copy_tls", "__set_thread_area"] := by decide

example : (Fn.__init_tls.code.relocs.filter (·.kind == .pc32)).map (fun r => (r.sym, r.addend)) =
    [("__default_stacksize", -4), ("__default_stacksize", -4), ("main_tls", -4), ("main_tls", 4),
      ("main_tls", 12), ("__libc", 32), ("main_tls", 28), ("__libc", 12), ("main_tls", 20),
      ("main_tls", 36), ("main_tls", 24), ("__libc", 28), ("builtin_tls", -4), ("__libc", 20),
      ("__libc", -5), ("__thread_list_lock", -4), ("__libc", 52), ("__sysinfo", -4),
      ("main_tls", 20), ("main_tls", 4), ("main_tls", 28)] := by decide

example : ¬TlsFitsBuiltin 0x7fffffffeff0 (tlsRound 0 0 0) (tlsAlign 0) 0 := by decide

example : tlsSizeOf (tlsRound 0 0 0) (tlsAlign 0) = 224 ∧
    tlsTd 0x405000 224 (tlsAlign 0) = 0x405018 ∧
    TlsFitsBuiltin 0x405000 (tlsRound 0 0 0) (tlsAlign 0) 0 := by decide

example : ¬TlsFitsBuiltin 0x405000 (tlsRound 0x403000 0x1000 16) (tlsAlign 16) 0x10 := by decide

example : tlsRound 0x403008 16 16 = 24 ∧ tlsSizeOf 24 16 = 256 ∧
    tlsTd 0x405000 256 16 = 0x405030 ∧ TlsFitsBuiltin 0x405000 24 16 16 := by decide

example :
    scanPhdrs 0x400040 0 0x20000 [⟨0x400040, 6, 0x400040, 0x1c0, 0x1c0, 8⟩,
        ⟨0x400118, 7, 0x403008, 16, 16, 16⟩, ⟨0x400150, 0x6474e551, 0, 0, 0, 16⟩] =
      (0, some ⟨0x400118, 7, 0x403008, 16, 16, 16⟩, 0x20000) ∧
    scanPhdrs 0x400040 0 0x20000 [⟨0x400040, 6, 0x400040, 0x1c0, 0x1c0, 8⟩,
        ⟨0x400150, 0x6474e551, 0, 0, 0x40000, 16⟩] = (0, none, 0x40000) ∧
    scanPhdrs 0x400040 0 0x20000 [⟨0x400150, 0x6474e551, 0, 0, 0x1000000, 16⟩] =
      (0, none, 0x800000) := by decide

end LinuxUserProofs.Musl
