import LinuxUserProofs.Musl.InitTls.Builtin
import LinuxUserProofs.Musl.Program
import LinuxUserProofs.Musl.LibcStartMain.Generated
import LinuxUserProofs.VM.PureCallBound
import LinuxUserProofs.VM.Open
import LinuxUserProofs.VM.Poll
import LinuxUserProofs.Musl.Open

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Loader LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated

structure InitLibcSyms where
  environ : BitVec 64
  hwcap : BitVec 64
  progname : BitVec 64
  prognameFull : BitVec 64
  empty : BitVec 64
  devNull : BitVec 64
  tls : InitTlsSyms

@[simp] def InitLibcSyms.auxv (s : InitLibcSyms) : BitVec 64 := s.tls.libc + 8

@[simp] def InitLibcSyms.pageSize (s : InitLibcSyms) : BitVec 64 := s.tls.libc + 0x30

@[simp] def InitLibcSyms.globals (s : InitLibcSyms) : List (BitVec 64) :=
  [s.environ, s.auxv, s.hwcap, s.tls.sysinfo, s.pageSize, s.prognameFull, s.progname]

def InitLibcSyms.of (π : Placement) : InitLibcSyms where
  environ := π.sym "__environ"
  hwcap := π.sym "__hwcap"
  progname := π.sym "__progname"
  prognameFull := π.sym "__progname_full"
  empty := π.sym ".LC0"
  devNull := π.sym ".LC1"
  tls := InitTlsSyms.of π

def devNullPath : List UInt8 := [0x2f, 0x64, 0x65, 0x76, 0x2f, 0x6e, 0x75, 0x6c, 0x6c]

def afterLastSlash (name : List UInt8) : Nat :=
  (((List.range name.length).filter fun i => name[i]? = some 47).getLast?.map (· + 1)).getD 0

def devNullFlags : BitVec 64 := 0x8002

example : BitVec.signExtend 64 ((2 : BitVec 32) ||| 0x8000) = devNullFlags := by decide

theorem devNull_noTruncate (path mode : BitVec 64) (device : Bool) :
    (Open.Arguments.toRequest ⟨path,devNullFlags,mode⟩).truncates device = false := by
  change (Open.Arguments.toRequest ⟨0,devNullFlags,0⟩).truncates device = false
  cases device <;> decide +kernel

def stdPollBytes : List UInt8 :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]

def stdPollEntries : List Poll.Entry := pollEntryList stdPollBytes 3

theorem OpenPathAccess.devNull_mode {k : KernelData} {space : AddressSpace} {path mode : BitVec 64}
    (h : OpenPathAccess k space (Open.Arguments.toRequest ⟨path, devNullFlags, mode⟩))
    (mode' : BitVec 64) :
    OpenPathAccess k space (Open.Arguments.toRequest ⟨path, devNullFlags, mode'⟩) := h

def DevNullOpenReady (k : KernelData) (path mode : BitVec 64) : Prop :=
  ∃ task process limit space table fs, k.currentTask? = some task ∧
    k.currentProcess? = some process ∧ (Open.nofileLimit process).toOption = some limit ∧
    k.currentSpace? = some space ∧ k.currentFileTable? = some table ∧
    k.currentFsContext? = some fs ∧ limit ≤ 2 ^ 31 ∧
    OpenNoGap k ⟨space, table, fs, task.credentials, task.fileTable, limit, k.descriptorCeilingNat⟩
      (Open.Arguments.toRequest ⟨path, devNullFlags, mode⟩)

theorem OpenNoGap.devNull_mode_table {k : KernelData} {r : Open.Resources} {path mode : BitVec 64}
    (h : OpenNoGap k r (Open.Arguments.toRequest ⟨path, devNullFlags, mode⟩))
    (mode' : BitVec 64) (table : FileTable) :
    OpenNoGap k { r with fileTable := table } (Open.Arguments.toRequest ⟨path, devNullFlags, mode'⟩) :=
  h

theorem DevNullOpenReady.mode {k : KernelData} {path mode : BitVec 64}
    (h : DevNullOpenReady k path mode) (mode' : BitVec 64) : DevNullOpenReady k path mode' := by
  obtain ⟨task, proc, limit, space, table, fs, ht, hp, hl, hs, hf, hfs, lb, ready⟩ := h
  exact ⟨task, proc, limit, space, table, fs, ht, hp, hl, hs, hf, hfs, lb,
    ready.devNull_mode_table mode' table⟩

def DevNullOpenArgs (s : InitLibcSyms) (a : RawArguments) : Prop :=
  a.arg1 = s.devNull ∧ a.arg2 = devNullFlags

def StdFdsOpen (k : KernelData) : Prop :=
  ∃ table, k.currentFileTable? = some table ∧ ∀ fd < 3, ∃ e, table.descriptors.get? fd = some e

structure InitLibcCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  envs : List (BitVec 64)
  aux : List (Nat × Nat)
  name : List UInt8
  phdrs : List Phdr

namespace InitLibcCall

variable (c : InitLibcCall) (s : InitLibcSyms)

abbrev rsp : BitVec 64 := c.args[4].get 64

abbrev envp : BitVec 64 := c.args[7].get 64

abbrev pn : BitVec 64 := c.args[6].get 64

def frame : BitVec 64 := c.rsp - 0x158

def auxBase : BitVec 64 := c.frame + 0x20

def auxv : BitVec 64 := c.envp + BitVec.ofNat 64 (8 * (c.envs.length + 1))

def auxWord (key : Nat) : BitVec 64 := BitVec.ofNat 64 (auxValue c.aux key)

def prognameFull : BitVec 64 :=
  if c.pn ≠ 0 then c.pn else if c.auxWord AT_EXECFN ≠ 0 then c.auxWord AT_EXECFN else s.empty

def progname : BitVec 64 := c.prognameFull s + BitVec.ofNat 64 (afterLastSlash c.name)

noncomputable def sysinfo : BitVec 64 :=
  if c.auxWord AT_SYSINFO ≠ 0 then c.auxWord AT_SYSINFO else memLoad c.mem s.tls.sysinfo 64

def writes : List Range :=
  [(c.frame - 8, 8), (c.auxBase, 8 * AUX_CNT)] ++ s.globals.map fun a => (a, 8)

def kept : List (BitVec 64) :=
  [c.rsp, c.auxBase + BitVec.ofNat 64 (8 * AT_UID), c.auxBase + BitVec.ofNat 64 (8 * AT_EUID),
    c.auxBase + BitVec.ofNat 64 (8 * AT_GID), c.auxBase + BitVec.ofNat 64 (8 * AT_EGID),
    c.auxBase + BitVec.ofNat 64 (8 * AT_SECURE), c.auxBase + BitVec.ofNat 64 (8 * AT_RANDOM)] ++
    s.globals

structure StartGlobals (m : KernelData) : Prop where
  environ : memLoad m s.environ 64 = c.envp
  auxv : memLoad m s.auxv 64 = c.auxv
  hwcap : memLoad m s.hwcap 64 = c.auxWord AT_HWCAP
  sysinfo : memLoad m s.tls.sysinfo 64 = c.sysinfo s
  pageSize : memLoad m s.pageSize 64 = c.auxWord AT_PAGESZ
  prognameFull : memLoad m s.prognameFull 64 = c.prognameFull s
  progname : memLoad m s.progname 64 = c.progname s

variable {c s} in
theorem StartGlobals.carry {m m' : KernelData} (h : c.StartGlobals s m)
    (words : ∀ a ∈ s.globals, memLoad m' a 64 = memLoad m a 64) : c.StartGlobals s m' where
  environ := (words _ (by simp [InitLibcSyms.globals])).trans h.environ
  auxv := (words _ (by simp [InitLibcSyms.globals])).trans h.auxv
  hwcap := (words _ (by simp [InitLibcSyms.globals])).trans h.hwcap
  sysinfo := (words _ (by simp [InitLibcSyms.globals])).trans h.sysinfo
  pageSize := (words _ (by simp [InitLibcSyms.globals])).trans h.pageSize
  prognameFull := (words _ (by simp [InitLibcSyms.globals])).trans h.prognameFull
  progname := (words _ (by simp [InitLibcSyms.globals])).trans h.progname

variable {c s} in
theorem StartGlobals.keptApart {m m' : KernelData} {ws : List Range} (h : c.StartGlobals s m)
    (frame : KeptApart m m' ws)
    (apart : ∀ a ∈ s.globals, a.toNat + 8 ≤ Memory.userLimit ∧ ∀ w ∈ ws, Apart m a 8 w.1 w.2) :
    c.StartGlobals s m' :=
  h.carry fun a ha => frame.2 a (apart a ha).1 (apart a ha).2

def secureWrites : List Range := [(c.frame, 24), (s.tls.libc + 2, 1)]

structure AtInitTls (args' : CFG.Values Value Reg.count) (m' : KernelData) : Prop where
  rsp : args'[4].get 64 = c.frame - 8
  rdi : args'[7].get 64 = c.auxBase
  df : args'[22].get 1 = 0
  saved : VM.RegistersPreserved calleeSaved c.args args'
  ret : Readable m' (c.frame - 8) 8
  retLow : (memLoad m' (c.frame - 8) 64).toNat < Memory.userLimit
  aux : ∀ k (hk : k < AUX_CNT),
    memLoad m' (c.auxBase + BitVec.ofNat 64 (8 * k)) 64 = (auxArray c.aux)[k]'(by simp [auxArray, hk])
  globals : c.StartGlobals s m'
  kept : KeptApart.AfterTimers c.mem m' (c.writes s)
  nextPage : m'.backing.nextPage = c.mem.backing.nextPage

structure CallerFrame (words : List (BitVec 64))
    (tlsWrites : InitTlsCall → List Range := fun t => t.writes s.tls) : Prop where
  prefixWrites : ApartAll c.mem words (c.writes s)
  tlsWrites : ∀ args m, c.AtInitTls s args m → ApartAll m words (tlsWrites ⟨args, m, c.phdrs⟩)
  secure : LibcSecure c.aux → ApartAll c.mem words (c.secureWrites s)

theorem AtInitTls.expired {args m} (h : c.AtInitTls s args m)
    {file : OpenFileId} {opened : OpenFile} {st : Timerfd.State} {dl : Deadline} (tm : TimeState)
    (found : m.openFiles.openFiles.get? file = some opened) (target : opened.target = .timerfd st)
    (armed : st.timer = .armed dl) :
    c.AtInitTls s args (expiredKernel m file st dl tm) := by
  obtain ⟨k, frame, times⟩ := h.kept
  exact { h with
    globals := h.globals.carry fun _ _ => rfl
    kept := ⟨k, frame, times.appendExpiry tm found target armed⟩ }

def PollArgs (a : RawArguments) : Prop := a.arg1 = c.frame ∧ a.arg2 = 3 ∧ a.arg3 = 0

def Nval (k : KernelData) (i : Nat) : Prop :=
  memLoad k (c.frame + BitVec.ofNat 64 (8 * i + 6)) 8 &&& 0x20 ≠ 0

instance (k : KernelData) (i : Nat) : Decidable (c.Nval k i) :=
  inferInstanceAs (Decidable (_ ≠ _))

noncomputable def nvalSlots (k : KernelData) : List Nat := (List.range 3).filter fun i => c.Nval k i

noncomputable def nvalCount (k : KernelData) : Nat := (c.nvalSlots k).length

def OpenModes (k : KernelData) (opens : List (KernelState × Decision)) : Prop :=
  ∀ (i : Nat) (r : KernelState × Decision), opens[i]? = some r → ∃ slot, (c.nvalSlots k)[i]? = some slot ∧
    MadeCall r.1 Open.number (fun a => a.arg3 = c.frame + BitVec.ofNat 64 (8 * slot))

def StdPollInput (k : KernelData) : Prop :=
  ∃ space, k.currentSpace? = some space ∧ pollEntries? k space c.frame.toNat 3 = some stdPollBytes

def SecureFilesKept (before after : KernelData) : Prop :=
  after.currentProcess? = before.currentProcess? ∧ after.processes = before.processes ∧
    after.fileTables = before.fileTables ∧
    ∃ k, TimersExpired before k ∧ after.openFiles = k.openFiles

theorem SecureFilesKept.refl (k : KernelData) : SecureFilesKept k k :=
  ⟨rfl, rfl, rfl, k, .refl _, rfl⟩

theorem SecureFilesKept.openFile {before after : KernelData} (h : SecureFilesKept before after)
    (id : OpenFileId) : (after.openFiles.openFiles.get? id).isSome =
      (before.openFiles.openFiles.get? id).isSome := by
  obtain ⟨_, _, _, k, times, files⟩ := h
  rw [files]
  suffices ∀ {a b : KernelData}, TimersExpired a b →
      (b.openFiles.openFiles.get? id).isSome = (a.openFiles.openFiles.get? id).isSome from this times
  intro a b history
  induction history with
  | refl => rfl
  | expire tm hf ht hs rest ih => exact ih.trans (expiredKernel_openFile_isSome ..)

def SecureOpens (s : InitLibcSyms) (before : KernelData) :
    List (KernelState × Decision) → KernelData → Prop
  | [], last => last = before
  | r :: rest, last => ∃ table proc limit value k,
      before.currentFileTable? = some table ∧ r.1.external.currentFileTable? = some table ∧
      r.1.external.currentProcess? = some proc ∧ (Open.nofileLimit proc).toOption = some limit ∧
      CallReplied r.1 r.2 Open.number (DevNullOpenArgs s) value k ∧ value.msb = false ∧
      FileTable.LowestFree table limit 0 value.toNat ∧
      (∃ table', k.currentFileTable? = some table' ∧
        ((table'.descriptors.get? value.toNat).bind fun d =>
          k.openFiles.openFiles.get? d.openFileId).isSome) ∧
      SecureFilesKept before r.1.external ∧ (∃ t, CallsKeptApart before r.1.external t id []) ∧
      SecureOpens s k rest last

def SecurePollFrom (start : KernelData) (rs : List (KernelState × Decision)) : Prop :=
  ∃ sp rest t, rs = sp :: rest ∧
    CallsKeptApart start sp.1.external t id [(c.frame - 8, 8), (c.frame, 24)]

def SecureDone (rs : List (KernelState × Decision)) (out : Option KernelData := none) : Prop :=
  ∃ sp vp kp opens, rs = sp :: opens ∧ CallReplied sp.1 sp.2 Poll.number c.PollArgs vp kp ∧
    (vp.setWidth 32).msb = false ∧ opens.length = c.nvalCount kp ∧
    ∃ last, SecureOpens s kp opens last ∧
      (∀ m ∈ out, m.currentFileTable? = last.currentFileTable? ∧ SecureFilesKept last m ∧
        ∃ t, CallsKeptApart last m t id [(s.tls.libc + 2, 1)]) ∧ c.OpenModes kp opens ∧
      c.StdPollInput sp.1.external ∧ SecureFilesKept c.mem sp.1.external

def SecureCrashed (rs : List (KernelState × Decision)) (out : Option KernelData := none) : Prop :=
  ∃ sp vp kp opens, rs = sp :: opens ∧ CallReplied sp.1 sp.2 Poll.number c.PollArgs vp kp ∧
    c.StdPollInput sp.1.external ∧ SecureFilesKept c.mem sp.1.external ∧
    (((vp.setWidth 32).msb = true ∧ opens = [] ∧ (∀ m ∈ out, SecureFilesKept kp m)) ∨
      ((vp.setWidth 32).msb = false ∧ ∃ ok last, opens = ok ++ [last] ∧
        opens.length ≤ c.nvalCount kp ∧
        ∃ prev, SecureOpens s kp ok prev ∧
          SecureFilesKept prev last.1.external ∧ last.1.external.currentFileTable? = prev.currentFileTable? ∧
          (∃ t, CallsKeptApart prev last.1.external t id []) ∧
          (∃ v k, CallReplied last.1 last.2 Open.number (DevNullOpenArgs s) v k ∧ v.msb = true ∧
            ∀ m ∈ out, SecureFilesKept k m) ∧
          c.OpenModes kp opens))

end InitLibcCall

def SecurePollReadable (m : KernelData) (frame : BitVec 64) : Prop :=
  AddressSpace.UserRange frame.toNat 24 ∧ ∃ space, m.currentSpace? = some space ∧
    ∀ i < 24, ∃ mapping page, space.mappingAt? (frame.toNat + i) = some mapping ∧
      mapping.pagePermissions.allows .read = true ∧ mapping.backing = some page ∧
      page < m.backing.nextPage

theorem SecurePollReadable.of_pages {m : KernelData} {frame : BitVec 64} {space : AddressSpace}
    (range : AddressSpace.UserRange frame.toNat 24) (current : m.currentSpace? = some space)
    (pages : ∀ p, frame.toNat / BackingStore.pageSize ≤ p →
      p ≤ (frame.toNat + 23) / BackingStore.pageSize →
      ∃ mapping page, space.mapping? p = some mapping ∧ mapping.pagePermissions.allows .read = true ∧
        mapping.backing = some page ∧ page < m.backing.nextPage) : SecurePollReadable m frame := by
  refine ⟨range, space, current, fun i hi => pages _ ?_ ?_⟩
  · exact Nat.div_le_div_right (by omega)
  · exact Nat.div_le_div_right (by omega)

theorem SecurePollReadable.of_space {a b : KernelData} {frame : BitVec 64}
    (h : SecurePollReadable a frame) (space : b.currentSpace? = a.currentSpace?)
    (pages : a.backing.nextPage ≤ b.backing.nextPage) : SecurePollReadable b frame := by
  obtain ⟨range, sp, current, mapped⟩ := h
  refine ⟨range, sp, space.trans current, fun i hi => ?_⟩
  obtain ⟨mapping, page, found, read, backing, allocated⟩ := mapped i hi
  exact ⟨mapping, page, found, read, backing, Nat.lt_of_lt_of_le allocated pages⟩

theorem SecurePollReadable.memStore {m : KernelData} {frame : BitVec 64}
    (h : SecurePollReadable m frame) (p : BitVec 64) {n} (v : BitVec n) :
    SecurePollReadable (X86Proofs.memStore m p v) frame := by
  apply h.of_space
  · obtain ⟨b, eq⟩ := memStore_kernel_eq m p v
    rw [eq]
    rfl
  · rw [nextPage_memStore]
    exact Nat.le_refl _

theorem SecurePollReadable.expiredKernel {m : KernelData} {frame : BitVec 64}
    (h : SecurePollReadable m frame) (file state deadline time) :
    SecurePollReadable (VM.expiredKernel m file state deadline time) frame :=
  h.of_space rfl (Nat.le_refl _)

def InitLibcCall.ctxSize (c : InitLibcCall) : Nat :=
  c.envs.length + c.aux.length + c.name.length + c.phdrs.length

theorem InitLibcCall.tlsSize_le (c : InitLibcCall) (args' : CFG.Values Value Reg.count)
    (m' : KernelData) : InitTlsCall.ctxSize ⟨args', m', c.phdrs⟩ ≤ c.ctxSize := by
  show c.phdrs.length ≤ _
  unfold InitLibcCall.ctxSize
  omega

structure SecureStartReady (s : InitLibcSyms) (c : InitLibcCall)
    (tlsWrites : InitTlsCall → List Range := fun t => t.writes s.tls) : Prop where
  devNull : CStringAt c.mem s.devNull devNullPath
  noFile : ∃ space, c.mem.currentSpace? = some space ∧ NoFilePages space c.frame.toNat 24
  access : AccessOk c.mem .read c.frame.toNat 24 ∧ AccessOk c.mem .write c.frame.toNat 24
  pollReadable : SecurePollReadable c.mem c.frame
  limit : ∃ process limit, c.mem.currentProcess? = some process ∧
    process.limits.get? RLIMIT_NOFILE = some limit
  targets : ∃ table, c.mem.currentFileTable? = some table ∧
    PollTargetsOk c.mem table stdPollEntries ∧
    ∀ e ∈ stdPollEntries, ∀ ctx, ∃ r, (Poll.readiness c.mem table e).run ctx = .ok (r, ctx)
  kvm : c.mem.allKvmReferenced = true
  opens : DevNullOpenReady c.mem s.devNull c.frame
  pathAccess : ∀ space, c.mem.currentSpace? = some space →
    OpenPathAccess c.mem space (Open.Arguments.toRequest ⟨s.devNull, devNullFlags, c.frame⟩)
  pathApart : ∀ w ∈ c.writes s ++ c.secureWrites s,
    Apart c.mem s.devNull (devNullPath.length + 1) w.1 w.2
  pathApartTls : ∀ args m, c.AtInitTls s args m → ∀ w ∈ tlsWrites ⟨args, m, c.phdrs⟩,
      Apart c.mem s.devNull (devNullPath.length + 1) w.1 w.2
  alone : ∃ t task proc, c.mem.current = some t ∧ StagedKillAlone c.mem t task proc ∧
    proc.groupExit = none ∧ Engine.forcedHandler proc task Signal.SIGSEGV = none
  lock : s.tls.threadListLock ≠ 0

def PollReadyKept : Prop :=
  ∀ args space limit bytes rd, ExpiryKeeps fun k => PollReady k args space limit bytes rd

theorem pollReadyKept : PollReadyKept :=
  fun _ _ _ _ _ _ _ _ _ _ tm found target armed h => h.expiredKernel tm found target armed

structure InitLibcOk (s : InitLibcSyms) (code : CodeMap) (c : InitLibcCall)
    (tlsOk : InitTlsCall → Prop := fun t => InitTlsOk s.tls code t)
    (tlsWrites : InitTlsCall → List Range := fun t => t.writes s.tls) : Prop where
  df : c.args[22].get 1 = 0
  wide : ∀ i : Fin Reg.count, i ∈ [3, 5, 12, 13, 14, 15] → c.args[i] = ⟨64, c.args[i].get 64⟩
  aligned : (c.rsp + 8).toNat % 16 = 0
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  ret : Readable c.mem c.rsp 8
  retLow : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit
  envp : PointersAt c.mem c.envp c.envs
  auxv : AuxvAt c.mem c.auxv c.aux
  name : CStringAt c.mem (c.prognameFull s) c.name
  emptyName : c.pn = 0 → c.auxWord AT_EXECFN = 0 → c.name = []
  written : ∀ w ∈ c.writes s ++ c.secureWrites s, Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2
  writesApart : (c.writes s ++ c.secureWrites s).Pairwise fun w w' => Apart c.mem w.1 w.2 w'.1 w'.2
  readsApart : ∀ w ∈ c.writes s ++ c.secureWrites s,
    Apart c.mem c.envp (8 * (c.envs.length + 1)) w.1 w.2 ∧
    Apart c.mem c.auxv (16 * c.aux.length + 8) w.1 w.2 ∧
    Apart c.mem (c.prognameFull s) (c.name.length + 1) w.1 w.2 ∧ Apart c.mem c.rsp 8 w.1 w.2
  tls : ∀ args' m', c.AtInitTls s args' m' →
    tlsOk ⟨args', m', c.phdrs⟩ ∧ ApartAll c.mem (c.kept s) (tlsWrites ⟨args', m', c.phdrs⟩)
  secure : LibcSecure c.aux → SecureStartReady s c tlsWrites

def InitLibcCall.Returned (c : InitLibcCall) (s : InitLibcSyms)
    (tlsPost : InitTlsCall → CFG.Output Value KernelData Reg.count →
      List (KernelState × Decision) → Prop)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop :=
  o.values[4] = ⟨64, c.rsp + 8⟩ ∧
    VM.RegistersPreserved calleeSavedButFs c.args o.values ∧
    o.tag = some ⟨64, memLoad c.mem c.rsp 64⟩ ∧ c.StartGlobals s o.store ∧
    (∀ t, c.mem.current = some t → ∃ task, o.store.task? t = some task ∧
      task.clearChildTid = s.tls.threadListLock) ∧
    ∃ args' m' o₁ rs₁, c.AtInitTls s args' m' ∧ tlsPost ⟨args', m', c.phdrs⟩ o₁ rs₁ ∧
      o.values[53] = o₁.values[53] ∧
      ((¬LibcSecure c.aux ∧ rs = rs₁ ∧ ∃ t, CallsKeptApart o₁.store o.store t id [(c.frame - 8, 8)]) ∨
        (LibcSecure c.aux ∧ memLoad o.store (s.tls.libc + 2) 8 = 1 ∧
          BytesKeptApart o₁.store o.store ((c.frame - 8, 8) :: c.secureWrites s) ∧
          StdFdsOpen o.store ∧ ∃ rs₂, rs = rs₁ ++ rs₂ ∧ c.SecurePollFrom o₁.store rs₂ ∧
          c.SecureDone s rs₂ (some o.store)))

def InitLibcCall.Crashed (img : Image KernelData) (c : InitLibcCall) (s : InitLibcSyms)
    (tlsPost : InitTlsCall → CFG.Output Value KernelData Reg.count →
      List (KernelState × Decision) → Prop)
    (tid : Tid) (u : Thread KernelData) (rs : List (KernelState × Decision)) : Prop :=
  HltThread img tid (fun k => ∃ task, k.task? tid = some task ∧
      task.clearChildTid = s.tls.threadListLock) u ∧ LibcSecure c.aux ∧
    ∃ args' m' o₁ rs₁, c.AtInitTls s args' m' ∧ tlsPost ⟨args', m', c.phdrs⟩ o₁ rs₁ ∧
      ∃ rs₂, rs = rs₁ ++ rs₂ ∧ c.SecurePollFrom o₁.store rs₂ ∧
        c.SecureCrashed s rs₂ (some u.cursor.store)

def initLibcSpec (img : Image KernelData) (s : InitLibcSyms) : VM.CallsSpec where
  Ctx := InitLibcCall
  pre c args m := args = c.args ∧ m = c.mem ∧ InitLibcOk s img.code c
  size c := c.ctxSize
  post c o rs := c.Returned s (initTlsSpec s.tls img.code).post o rs
  exit c tid u rs := c.Crashed img s (initTlsSpec s.tls img.code).post tid u rs

private theorem tlsFrame {s cm c o rs} (post : (initTlsSpec s cm).post c o rs) :
    ∃ tid, CallsKeptApart c.mem o.store tid
        (fun task => {task with clearChildTid := s.threadListLock}) (c.writes s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨tid,_,frame,_⟩,_⟩ := post
  exact ⟨tid, frame⟩

theorem InitLibcCall.CallerFrame.preserved {img : Image KernelData} {c : InitLibcCall}
    {s : InitLibcSyms} {words o rs} (h : c.CallerFrame s words)
    (post : (initLibcSpec img s).post c o rs) :
    Memory.space o.store = Memory.space c.mem ∧
      ∀ a ∈ words, a.toNat + 8 ≤ Memory.userLimit → memLoad o.store a 64 = memLoad c.mem a 64 := by
  obtain ⟨-, -, -, -, -, args', m', o₁, rs₁, atTls, tlsPost, -, branch⟩ := post
  obtain ⟨b, kb, tb⟩ := atTls.kept
  have tm := TimersExpired.memory tb
  have spaceA : Memory.space m' = Memory.space c.mem := (congrArg (fun x => x.getD {}) tm.1).trans kb.space
  have loadA : ∀ a ∈ words, a.toNat + 8 ≤ Memory.userLimit →
      memLoad m' a 64 = memLoad c.mem a 64 := fun a ha low =>
    (memLoad_of_memory tm.1 tm.2.1 a 64).trans
      (kb.2 a low (h.prefixWrites a ha))
  obtain ⟨t₁, frame₁⟩ := tlsFrame tlsPost
  have spaceB : Memory.space o₁.store = Memory.space c.mem :=
    (CallsKeptApart.space frame₁ (fun _ => rfl)).trans spaceA
  have loadB : ∀ a ∈ words, a.toNat + 8 ≤ Memory.userLimit →
      memLoad o₁.store a 64 = memLoad c.mem a 64 := fun a ha low =>
    (frame₁.2 a low (h.tlsWrites args' m' atTls a ha)).trans (loadA a ha low)
  have slot (a) (ha : a ∈ words) : Apart o₁.store a 8 (c.frame - 8) 8 :=
    Apart.of_space spaceB (h.prefixWrites a ha (c.frame - 8, 8) (by simp [InitLibcCall.writes]))
  rcases branch with ⟨-, -, t₂, frame₂⟩ | ⟨secure, -, bytes, -⟩
  · refine ⟨(CallsKeptApart.space frame₂ (fun _ => rfl)).trans spaceB, fun a ha low => ?_⟩
    refine (frame₂.2 a low fun w hw => ?_).trans (loadB a ha low)
    simp only [List.mem_singleton] at hw
    subst hw
    exact slot a ha
  · refine ⟨bytes.1.trans spaceB, fun a ha low => ?_⟩
    refine (bytes.2 a low fun w hw => ?_).trans (loadB a ha low)
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact slot a ha
    · exact Apart.of_space spaceB (h.secure secure a ha _ hw)

def emptyFootprint : HookFootprint := ⟨0, [], []⟩

theorem retHook_satisfies (img : Image KernelData) (f : Sym) (π : Placement) (h : HookFootprint)
    (hf : img.func f = some (Fn.__init_ssp.ir π)) : Satisfies img f (arrayFnSpec img.code h) := by
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, _, _, hr, hl, _, _⟩
  refine ⟨_, ?o, (Thread.enterFn_of_func hf args mem []).trans
    (Thread.enter_of_blocks hf rfl args mem []), .done ?step, ?post⟩
  case step =>
    rw [Thread.blockStep_enter hf, Fn.__init_ssp.b0_eval]
    simp only [hr, hl, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  case post =>
    refine ⟨rfl, ?_, rfl, KeptApart.refl _ _⟩
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

@[vm_spec "__init_ssp"]
theorem initSsp_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "__init_ssp" = some ⟨Fn.__init_ssp.fn, π⟩) :
    Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint) :=
  retHook_satisfies img _ π _ (Image.func_of_entry entry)

def InitSspBounded (img : Image KernelData) (_π : Placement) (K : Nat) : Prop :=
  VM.PureCallBound img "__init_ssp" (arrayFnSpec img.code emptyFootprint) fun _ => K

theorem retHook_bounded (img : Image KernelData) (f : Sym) (π : Placement) (h : HookFootprint)
    (hf : img.func f = some (Fn.__init_ssp.ir π)) :
    VM.PureCallBound img f (arrayFnSpec img.code h) (fun _ => 1) := by
  apply PureCallBound.of_terminal_block hf
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, _, _, hr, hl, _, _⟩ t he v
  rw [Thread.enterFn_of_func hf, Thread.enter_of_blocks hf rfl] at he
  cases he
  rw [Thread.blockStep_enter hf, Fn.__init_ssp.b0_eval]
  simp only [hr, hl, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
  exact fun h => nomatch h

theorem initSsp_bounded (img : Image KernelData) (π : Placement)
    (entry : img.entry "__init_ssp" = some ⟨Fn.__init_ssp.fn, π⟩) : InitSspBounded img π 1 :=
  retHook_bounded img _ π _ (Image.func_of_entry entry)

def InitLibcDeployed (img : Image KernelData) (π : Placement) : Prop :=
  ∃ K, InitSspBounded img π K

@[vm_env "__init_libc"]
def initLibcEnv : VmEnvironmentFragment KernelData where
  callees := [
    { name := "__init_tls", sig := FnSig.abi, spec := fun _ _ => callsOnlySpec,
      calls := some fun img π => SatisfiesCalls img "__init_tls"
        (initTlsSpec (InitTlsSyms.of π) img.code), source := ``initTls_satisfies },
    { name := "__init_ssp", sig := FnSig.abi,
      spec := fun img _ => arrayFnSpec img.code emptyFootprint, source := ``initSsp_satisfies }]
  deployment := some InitLibcDeployed

def InitLibcContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "__init_libc" = some ⟨Fn.__init_libc.fn, π⟩ →
    Fn.__init_libc.code.Placed π img.code →
    initLibcEnv.Linked π img.code → initLibcEnv.HoldsCalls img π →
    SatisfiesCalls img "__init_libc" (initLibcSpec img (InitLibcSyms.of π))

def StartupTlsBuiltin (s : InitLibcSyms) (c : InitLibcCall) : Prop :=
  ∀ args m, c.AtInitTls s args m →
    let t : InitTlsCall := ⟨args, m, c.phdrs⟩
    TlsFitsBuiltin s.tls.builtinTls (t.size s.tls) (t.align s.tls) (t.len s.tls)

theorem InitLibcOk.tlsBuiltin {s : InitLibcSyms} {code : CodeMap} {c : InitLibcCall}
    (ok : InitLibcOk s code c) : StartupTlsBuiltin s c :=
  fun args m h => (ok.tls args m h).1.fits

def StartupTlsMapped (s : InitLibcSyms) (code : CodeMap) (c : InitLibcCall) : Prop :=
  ∀ args m, c.AtInitTls s args m → TlsNeedsMapping s.tls code ⟨args, m, c.phdrs⟩

abbrev InitLibcMappedOk (s : InitLibcSyms) (code : CodeMap) (c : InitLibcCall) : Prop :=
  InitLibcOk s code c (InitTlsMappedOk s.tls code) (fun t => t.staticWrites s.tls)

theorem InitLibcMappedOk.tlsMapped {s : InitLibcSyms} {code : CodeMap} {c : InitLibcCall}
    (ok : InitLibcMappedOk s code c) : StartupTlsMapped s code c :=
  fun args m h => (ok.tls args m h).1.1.fits

theorem StartupTlsMapped.not_builtin {s : InitLibcSyms} {code : CodeMap} {c : InitLibcCall}
    (h : StartupTlsMapped s code c) {args m} (reached : c.AtInitTls s args m) :
    ¬StartupTlsBuiltin s c := fun builtin =>
  Nat.not_le.mpr (h args m reached).large (builtin args m reached).1

noncomputable def initLibcMappedSpec (img : Image KernelData) (s : InitLibcSyms) :
    VM.CallsSpec true where
  Ctx := InitLibcCall
  pre c args m := args = c.args ∧ m = c.mem ∧ InitLibcMappedOk s img.code c
  size c := c.ctxSize
  post c o rs := c.Returned s (initTlsMappedSpec img s.tls).post o rs
  exit c tid u rs := c.Crashed img s (initTlsMappedSpec img s.tls).post tid u rs ∨
    ∃ args' m', c.AtInitTls s args' m' ∧
      (initTlsMappedSpec img s.tls).exit ⟨args', m', c.phdrs⟩ tid u rs
  fault K c tid u rs := ∃ args' m', c.AtInitTls s args' m' ∧
    (initTlsMappedSpec img s.tls).fault K ⟨args', m', c.phdrs⟩ tid u rs

def MappedTlsHandoff {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (S : VM.CallsSpec true) (sc : S.Ctx) (stack : List (Frame KernelData)) (tc : InitTlsCall)
    (s : InitTlsSyms) (π ρ : Placement) (tid : Tid) (inner : List (Frame KernelData))
    (remaining : Nat) (y : State img) : Prop :=
  ∃ regs, PendingCall y tid "__init_tls" 19 20 inner regs ∧
    callNumber regs = Syscalls.Memory.Mmap.number ∧ callArguments regs = tlsMmapArgs (tc.tlsSize s) ∧
    (∀ addr,
      let a := Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs (tc.tlsSize s))
      let space := Memory.space y.machine.external
      a.Candidate space y.machine.external.placementFloor addr →
        Syscalls.Memory.Mmap.validate space y.machine.external.capMmapFloor a addr = none →
      ∃ mapped v z, tc.Allocated s y.machine addr mapped ∧
        ReturnedRegs regs (BitVec.ofNat 64 addr) v ∧
        CallReturns G.lifting y [.value addr] tid "__init_tls" 20 inner
          (InitTls.Generated.Fn.__init_tls.b20 π) mapped v z ∧
        ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
          ∃ Inv, CallsProgress G.lifting tid obs (CallsEnd (K := G.knows) img S sc stack tid obs acc) Inv ∧
            (ExpiryLocalImage img → CallsExpiryKept Inv) ∧
            Inv remaining (acc ++ obs y.machine (.reply [.value addr]))
              ⟨"__init_tls", 20, 0, ⟨v, InitTls.Generated.Fn.__init_tls.b20 π, z.machine.external⟩,
                inner⟩) ∧
    (∀ e : Errno, TlsMmapErrno e → (e.result + 8).toNat + 8 ≤ BackingStore.pageSize →
      ∀ task proc, TlsMmapFatal tc.mem tid task proc (e.result + 8) →
      TlsMmapErrorPrefix G tid y e fun z => ∃ u, Running z tid u ∧
        Thread.pc img u = some (ρ.base + 0x44) ∧ Thread.RegIs G.knows u 5 ⟨64, e.result + 16⟩ ∧
        CallsEnd (K := G.knows) img S sc stack tid (fun st d => [(st, d)]) [] [(y.machine, .reply [.error e])] u ∧
        ∀ attempt, ∃ final, step img G.knows z (.run attempt) =
          .next final [.trap tid (pushTrapAt (e.result + 8)),
            .exit task.process (.killed Signal.SIGSEGV true)] ∧
          (∀ t, final.positions t = none) ∧ (∀ t, final.machine.external.task? t = none) ∧
          Agrees G.lifting final) ∧
    TlsMmapHighReplies G tid y ρ ∧ TlsMmapLowStore G tid y ρ tc.mem

structure MappedTlsPlaced (img : Image KernelData) (π πt ρ : Placement) : Prop where
  entry : img.entry "__init_tls" = some ⟨InitTls.Generated.Fn.__init_tls.fn, πt⟩
  placed : InitTls.Generated.Fn.__init_tls.code.Placed πt img.code
  copyEntry : img.entry "__copy_tls" = some ⟨InitTls.Generated.Fn.__copy_tls.fn, ρ⟩
  copyPlaced : InitTls.Generated.Fn.__copy_tls.code.Placed ρ img.code
  copyAt : πt.sym "__copy_tls" = ρ.base
  libc : πt.sym "__libc" = ρ.sym "__libc"
  syms : InitTlsSyms.of πt = InitTlsSyms.of π
  linked : initTlsEnv.Linked πt img.code
  env : initTlsEnv.HoldsCalls img πt

def InitLibcMappedContract : Prop :=
  ∀ (img : Image KernelData) (π πt ρ : Placement),
    img.entry "__init_libc" = some ⟨Fn.__init_libc.fn, π⟩ →
    Fn.__init_libc.code.Placed π img.code → initLibcEnv.Linked π img.code →
    Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint) → InitLibcDeployed img π →
    MappedTlsPlaced img π πt ρ →
    ∀ (G : Image.Instrs engineMachine img), TlsDtvRegisters G →
    ∀ limit, ∃ budget : Nat, ∀ (c : InitLibcCall),
      let s := InitLibcSyms.of π
      c.ctxSize ≤ limit →
      (∀ args m, c.AtInitTls s args m → (InitTlsCall.mk args m c.phdrs).mappedSize s.tls ≤ limit) →
      (initLibcMappedSpec img s).pre c c.args c.mem →
      ∀ stack, ∃ t, Thread.enterFn img "__init_libc" c.args c.mem stack = some t ∧
        ∀ (tid : Tid) (x : State img), Running x tid t → Agrees G.lifting x →
          OnlyTask x.machine tid → NoExternalZombie x.machine.external →
          ∃ n remaining, n + 1 + remaining ≤ budget ∧ n + 24 ≤ budget ∧
            RunPrefix G tid (fun y => ∃ args' m' f, c.AtInitTls s args' m' ∧
              MappedTlsHandoff G (initLibcMappedSpec img s) c stack ⟨args', m', c.phdrs⟩ s.tls πt ρ
                tid (f :: stack) remaining y) n x

example : (Fn.__init_libc.code.relocs.map (·.sym)).eraseDups =
    ["__environ", "__libc", "__hwcap", "__sysinfo", "__progname_full", "__progname", ".LC0",
      "__init_tls", "__init_ssp", ".LC1"] := by decide

example : afterLastSlash [0x2f, 0x62, 0x69, 0x6e, 0x2f, 0x73, 0x36] = 5 ∧
    afterLastSlash [0x73, 0x36] = 0 := by decide

example : stdPollEntries.map (·.descriptor) = [0, 1, 2] ∧
    stdPollEntries.map (·.events) = [0, 0, 0] := by decide

end LinuxUserProofs.Musl
