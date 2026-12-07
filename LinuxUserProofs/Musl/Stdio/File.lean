import LinuxUserProofs.Musl.Memory
import LinuxUserProofs.VM.CallContract
import LinuxUserProofs.VM.UserMemory
import X86Proofs.Lift.Generated.Values.Punpcklqdq

namespace LinuxUserProofs.Musl.Stdio

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.VM

namespace FileOff

def size : Nat := 0xe8
def unget : Nat := 8
def bufsiz : Nat := 0x400

def flags       : BitVec 64 := 0x00
def rpos        : BitVec 64 := 0x08
def rend        : BitVec 64 := 0x10
def close       : BitVec 64 := 0x18
def wend        : BitVec 64 := 0x20
def wpos        : BitVec 64 := 0x28
def mustbezero1 : BitVec 64 := 0x30
def wbase       : BitVec 64 := 0x38
def read        : BitVec 64 := 0x40
def write       : BitVec 64 := 0x48
def seek        : BitVec 64 := 0x50
def buf         : BitVec 64 := 0x58
def bufSize     : BitVec 64 := 0x60
def prev        : BitVec 64 := 0x68
def next        : BitVec 64 := 0x70
def fd          : BitVec 64 := 0x78
def pipePid     : BitVec 64 := 0x7c
def lockcount   : BitVec 64 := 0x80
def mode        : BitVec 64 := 0x88
def lock        : BitVec 64 := 0x8c
def lbf         : BitVec 64 := 0x90
def cookie      : BitVec 64 := 0x98
def off         : BitVec 64 := 0xa0
def getlnBuf    : BitVec 64 := 0xa8
def mustbezero2 : BitVec 64 := 0xb0
def shend       : BitVec 64 := 0xb8
def shlim       : BitVec 64 := 0xc0
def shcnt       : BitVec 64 := 0xc8
def prevLocked  : BitVec 64 := 0xd0
def nextLocked  : BitVec 64 := 0xd8
def locale      : BitVec 64 := 0xe0

end FileOff

namespace FileFlags

def F_PERM : BitVec 32 := 0x01
def F_NORD : BitVec 32 := 0x04
def F_NOWR : BitVec 32 := 0x08
def F_EOF  : BitVec 32 := 0x10
def F_ERR  : BitVec 32 := 0x20
def F_SVB  : BitVec 32 := 0x40
def F_APP  : BitVec 32 := 0x80

end FileFlags

structure FileView where
  flags   : BitVec 32
  rpos    : BitVec 64
  rend    : BitVec 64
  closeFn : BitVec 64
  wend    : BitVec 64
  wpos    : BitVec 64
  wbase   : BitVec 64
  readFn  : BitVec 64
  writeFn : BitVec 64
  seekFn  : BitVec 64
  buf     : BitVec 64
  bufSize : BitVec 64
  prev    : BitVec 64
  next    : BitVec 64
  fd      : BitVec 32
  mode    : BitVec 32
  lock    : BitVec 32
  lbf     : BitVec 32
  deriving DecidableEq, Repr

noncomputable def FileView.read (m : KernelData) (f : BitVec 64) : FileView where
  flags   := memLoad m f 32
  rpos    := memLoad m (f + FileOff.rpos) 64
  rend    := memLoad m (f + FileOff.rend) 64
  closeFn := memLoad m (f + FileOff.close) 64
  wend    := memLoad m (f + FileOff.wend) 64
  wpos    := memLoad m (f + FileOff.wpos) 64
  wbase   := memLoad m (f + FileOff.wbase) 64
  readFn  := memLoad m (f + FileOff.read) 64
  writeFn := memLoad m (f + FileOff.write) 64
  seekFn  := memLoad m (f + FileOff.seek) 64
  buf     := memLoad m (f + FileOff.buf) 64
  bufSize := memLoad m (f + FileOff.bufSize) 64
  prev    := memLoad m (f + FileOff.prev) 64
  next    := memLoad m (f + FileOff.next) 64
  fd      := memLoad m (f + FileOff.fd) 32
  mode    := memLoad m (f + FileOff.mode) 32
  lock    := memLoad m (f + FileOff.lock) 32
  lbf     := memLoad m (f + FileOff.lbf) 32

namespace FileView

def unlocked (v : FileView) : Prop := v.lock.msb = true

def writeInactive (v : FileView) : Prop :=
  v.wbase = 0 ∧ v.wpos = 0 ∧ v.wend = 0

def readInactive (v : FileView) : Prop :=
  v.rpos = 0 ∧ v.rend = 0

def writeBufValid (v : FileView) : Prop :=
  v.writeInactive ∨
    (v.wbase = v.buf ∧ v.wend = v.buf + v.bufSize ∧
     v.buf.toNat + v.bufSize.toNat ≤ Memory.userLimit ∧
     v.wbase.toNat ≤ v.wpos.toNat ∧ v.wpos.toNat ≤ v.wend.toNat ∧ v.wend ≠ 0)

def readBufValid (v : FileView) : Prop :=
  v.readInactive ∨
    (v.buf.toNat + v.bufSize.toNat ≤ Memory.userLimit ∧
     v.buf.toNat ≤ v.rpos.toNat ∧ v.rpos.toNat ≤ v.rend.toNat ∧
     v.rend.toNat ≤ v.buf.toNat + v.bufSize.toNat)

def writeBuffered (v : FileView) : Nat := (v.wpos - v.wbase).toNat

def writeRoom (v : FileView) : Nat := (v.wend - v.wpos).toNat

def readAvail (v : FileView) : Nat := (v.rend - v.rpos).toNat

def isNoRead (v : FileView) : Bool := (v.flags &&& FileFlags.F_NORD) != 0

def isNoWrite (v : FileView) : Bool := (v.flags &&& FileFlags.F_NOWR) != 0

def isEof (v : FileView) : Bool := (v.flags &&& FileFlags.F_EOF) != 0

def isErr (v : FileView) : Bool := (v.flags &&& FileFlags.F_ERR) != 0

def isSvb (v : FileView) : Bool := (v.flags &&& FileFlags.F_SVB) != 0

def isLineBuffered (v : FileView) : Bool := !v.lbf.msb

def orientByte (mode : BitVec 32) : BitVec 32 := mode ||| (mode - 1)

def afterTowrite (v : FileView) : FileView :=
  { v with
    mode := orientByte v.mode
    rpos := 0
    rend := 0
    wbase := v.buf
    wpos := v.buf
    wend := v.buf + v.bufSize }

def afterTowriteErr (v : FileView) : FileView :=
  { v with
    mode := orientByte v.mode
    flags := v.flags ||| FileFlags.F_ERR }

def afterToread (v : FileView) : FileView :=
  { v with
    mode := orientByte v.mode
    wbase := 0
    wpos := 0
    wend := 0
    rpos := v.buf + v.bufSize
    rend := v.buf + v.bufSize }

def afterToreadErr (v : FileView) : FileView :=
  { v with
    mode := orientByte v.mode
    wbase := 0
    wpos := 0
    wend := 0
    flags := v.flags ||| FileFlags.F_ERR }

def afterWriteOk (v : FileView) : FileView :=
  { v with
    wbase := v.buf
    wpos := v.buf
    wend := v.buf + v.bufSize }

def afterWriteErr (v : FileView) : FileView :=
  { v with
    flags := v.flags ||| FileFlags.F_ERR
    wbase := 0
    wpos := 0
    wend := 0 }

def afterClearerr (v : FileView) : FileView :=
  { v with flags := v.flags &&& ~~~(FileFlags.F_EOF ||| FileFlags.F_ERR) }

def afterFlushOk (v : FileView) : FileView :=
  { v with
    rpos := 0
    rend := 0
    wbase := 0
    wpos := 0
    wend := 0 }

end FileView

def stdoutFileInit (closeFn writeFn seekFn buf : BitVec 64) : FileView where
  flags   := FileFlags.F_PERM ||| FileFlags.F_NORD
  rpos    := 0
  rend    := 0
  closeFn := closeFn
  wend    := 0
  wpos    := 0
  wbase   := 0
  readFn  := 0
  writeFn := writeFn
  seekFn  := seekFn
  buf     := buf
  bufSize := BitVec.ofNat 64 FileOff.bufsiz
  prev    := 0
  next    := 0
  fd      := 1
  mode    := 0
  lock    := 0xffffffff
  lbf     := 0x0a

def stdinFileInit (closeFn readFn seekFn buf : BitVec 64) : FileView where
  flags   := FileFlags.F_PERM ||| FileFlags.F_NOWR
  rpos    := 0
  rend    := 0
  closeFn := closeFn
  wend    := 0
  wpos    := 0
  wbase   := 0
  readFn  := readFn
  writeFn := 0
  seekFn  := seekFn
  buf     := buf
  bufSize := BitVec.ofNat 64 FileOff.bufsiz
  prev    := 0
  next    := 0
  fd      := 0
  mode    := 0
  lock    := 0xffffffff
  lbf     := 0

def stderrFileInit (closeFn writeFn seekFn buf : BitVec 64) : FileView where
  flags   := FileFlags.F_PERM ||| FileFlags.F_NORD
  rpos    := 0
  rend    := 0
  closeFn := closeFn
  wend    := 0
  wpos    := 0
  wbase   := 0
  readFn  := 0
  writeFn := writeFn
  seekFn  := seekFn
  buf     := buf
  bufSize := 0
  prev    := 0
  next    := 0
  fd      := 2
  mode    := 0
  lock    := 0xffffffff
  lbf     := 0xffffffff

theorem stdoutFileInit_unlocked (c w s b : BitVec 64) :
    (stdoutFileInit c w s b).unlocked := by
  dsimp [FileView.unlocked, stdoutFileInit]; decide

theorem stdinFileInit_unlocked (c r s b : BitVec 64) :
    (stdinFileInit c r s b).unlocked := by
  dsimp [FileView.unlocked, stdinFileInit]; decide

theorem stderrFileInit_unlocked (c w s b : BitVec 64) :
    (stderrFileInit c w s b).unlocked := by
  dsimp [FileView.unlocked, stderrFileInit]; decide

theorem stdoutFileInit_valid (c w s b : BitVec 64) :
    (stdoutFileInit c w s b).writeBufValid ∧ (stdoutFileInit c w s b).readBufValid :=
  ⟨.inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

theorem stdinFileInit_valid (c r s b : BitVec 64) :
    (stdinFileInit c r s b).writeBufValid ∧ (stdinFileInit c r s b).readBufValid :=
  ⟨.inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

theorem stderrFileInit_valid (c w s b : BitVec 64) :
    (stderrFileInit c w s b).writeBufValid ∧ (stderrFileInit c w s b).readBufValid :=
  ⟨.inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

structure FileAt (code : CodeMap) (m : KernelData) (f : BitVec 64) (v : FileView) : Prop where
  readable : Readable m f FileOff.size
  writable : Writable code m f FileOff.size
  inj      : DestinationInjective m f FileOff.size
  view     : FileView.read m f = v

structure StdioFile (code : CodeMap) (m : KernelData) (f : BitVec 64) (v : FileView) : Prop where
  file         : FileAt code m f v
  unlocked     : v.unlocked
  bufReadable  : Readable m v.buf v.bufSize.toNat
  bufWritable  : Writable code m v.buf v.bufSize.toNat
  bufInj       : DestinationInjective m v.buf v.bufSize.toNat
  fileBufApart : Apart m f FileOff.size v.buf v.bufSize.toNat
  writeValid   : v.writeBufValid
  readValid    : v.readBufValid

def StdoutFile (code : CodeMap) (m : KernelData) (f closeFn writeFn seekFn buf : BitVec 64) : Prop :=
  StdioFile code m f (stdoutFileInit closeFn writeFn seekFn buf)

def StdinFile (code : CodeMap) (m : KernelData) (f closeFn readFn seekFn buf : BitVec 64) : Prop :=
  StdioFile code m f (stdinFileInit closeFn readFn seekFn buf)

def StderrFile (code : CodeMap) (m : KernelData) (f closeFn writeFn seekFn buf : BitVec 64) : Prop :=
  StdioFile code m f (stderrFileInit closeFn writeFn seekFn buf)

namespace FileAt

variable {code : CodeMap} {m : KernelData} {f : BitVec 64} {v : FileView}

theorem add_toNat (h : FileAt code m f v) {off : BitVec 64} (hoff : off.toNat ≤ FileOff.size) :
    (f + off).toNat = f.toNat + off.toNat := by
  have hlow : f.toNat + FileOff.size ≤ Memory.userLimit := h.readable.1
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
  unfold Memory.userLimit at hlow
  omega

theorem fieldReadable (h : FileAt code m f v) {off : BitVec 64} {n : Nat}
    (hbound : off.toNat + n ≤ FileOff.size) : Readable m (f + off) n := by
  have ha := h.add_toNat (show off.toNat ≤ FileOff.size by omega)
  exact h.readable.sub (by omega) (by omega)

theorem fieldWritable (h : FileAt code m f v) {off : BitVec 64} {n : Nat}
    (hbound : off.toNat + n ≤ FileOff.size) : Writable code m (f + off) n := by
  have ha := h.add_toNat (show off.toNat ≤ FileOff.size by omega)
  exact h.writable.sub (by omega) (by omega)

theorem fieldApart (h : FileAt code m f v) {off₁ off₂ : BitVec 64} {n₁ n₂ : Nat}
    (hb₁ : off₁.toNat + n₁ ≤ FileOff.size) (hb₂ : off₂.toNat + n₂ ≤ FileOff.size)
    (hdis : off₁.toNat + n₁ ≤ off₂.toNat ∨ off₂.toNat + n₂ ≤ off₁.toNat) :
    Apart m (f + off₁) n₁ (f + off₂) n₂ := by
  have ha₁ := h.add_toNat (show off₁.toNat ≤ FileOff.size by omega)
  have ha₂ := h.add_toNat (show off₂.toNat ≤ FileOff.size by omega)
  have hlow : f.toNat + FileOff.size ≤ Memory.userLimit := h.readable.1
  exact h.inj.apart (by omega) (by omega)
    (fun x hx => ⟨by omega, by omega⟩) (fun x hx => ⟨by omega, by omega⟩) (by omega)

theorem apart_sub (h : FileAt code m f v) {p : BitVec 64} {k : Nat}
    (hap : Apart m f FileOff.size p k) {off : BitVec 64} {n : Nat}
    (hb : off.toNat + n ≤ FileOff.size) : Apart m (f + off) n p k := by
  have ha := h.add_toNat (show off.toNat ≤ FileOff.size by omega)
  exact (hap.symm.sub h.readable.1 (by omega) (by omega)).symm

theorem of_loadsKept (h : FileAt code m f v) {m' : KernelData} {foot : List Range}
    (space : Memory.space m' = Memory.space m) (loads : LoadsKept m m m' foot)
    (hap : ∀ r ∈ foot, Apart m f FileOff.size r.1 r.2) :
    FileAt code m' f v := by
  have hld : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      memLoad m' (f + off) bits = memLoad m (f + off) bits := by
    intro off bits hb
    have hr := h.fieldReadable hb
    exact loads (f + off) bits hr.1 (fun r hr' => h.apart_sub (hap r hr') hb)
  refine ⟨⟨h.readable.1, Accessible.of_space space h.readable.2⟩,
    ⟨h.writable.1, Accessible.of_space space h.writable.2.1,
      fun x hx => Apart.of_space space (h.writable.2.2 x hx)⟩,
    fun a b ha hb hne cell hloc => by
      rw [space] at hloc ⊢
      exact h.inj a b ha hb hne cell hloc, ?_⟩
  rw [← h.view]
  unfold FileView.read
  have h0 : memLoad m' f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hld 0 32 (by decide)
  simp only [h0,
    hld FileOff.rpos 64 (by decide), hld FileOff.rend 64 (by decide),
    hld FileOff.close 64 (by decide), hld FileOff.wend 64 (by decide),
    hld FileOff.wpos 64 (by decide), hld FileOff.wbase 64 (by decide),
    hld FileOff.read 64 (by decide), hld FileOff.write 64 (by decide),
    hld FileOff.seek 64 (by decide), hld FileOff.buf 64 (by decide),
    hld FileOff.bufSize 64 (by decide), hld FileOff.prev 64 (by decide),
    hld FileOff.next 64 (by decide), hld FileOff.fd 32 (by decide),
    hld FileOff.mode 32 (by decide), hld FileOff.lock 32 (by decide),
    hld FileOff.lbf 32 (by decide)]

theorem of_keptApart (h : FileAt code m f v) {m' : KernelData} {ws : List Range}
    (hk : KeptApart m m' ws) (hl : LoadsKept m m m' ws)
    (hap : ∀ r ∈ ws, Apart m f FileOff.size r.1 r.2) : FileAt code m' f v :=
  h.of_loadsKept hk.space hl hap

theorem of_memStore_apart (h : FileAt code m f v) {a : BitVec 64} {w : Nat} (val : BitVec w)
    (hap : Apart m f FileOff.size a (w / 8)) :
    FileAt code (memStore m a val) f v :=
  h.of_loadsKept (space_memStore m a val) (LoadsKept.store rfl a val)
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hap)

theorem of_timersExpired (h : FileAt code m f v) {m' : KernelData}
    (ht : VM.TimersExpired m m') : FileAt code m' f v := by
  induction ht with
  | refl => exact h
  | expire tm hf htar harm _ ih =>
    apply ih
    refine ⟨⟨h.readable.1, Accessible.of_space rfl h.readable.2⟩,
      ⟨h.writable.1, Accessible.of_space rfl h.writable.2.1,
        fun x hx => Apart.of_space rfl (h.writable.2.2 x hx)⟩,
      h.inj, ?_⟩
    rw [← h.view]
    unfold FileView.read
    simp only [memLoad_expiredKernel]

theorem load_flags (h : FileAt code m f v) : memLoad m f 32 = v.flags := by rw [← h.view]; rfl
theorem load_rpos (h : FileAt code m f v) : memLoad m (f + FileOff.rpos) 64 = v.rpos := by rw [← h.view]; rfl
theorem load_rend (h : FileAt code m f v) : memLoad m (f + FileOff.rend) 64 = v.rend := by rw [← h.view]; rfl
theorem load_close (h : FileAt code m f v) : memLoad m (f + FileOff.close) 64 = v.closeFn := by rw [← h.view]; rfl
theorem load_wend (h : FileAt code m f v) : memLoad m (f + FileOff.wend) 64 = v.wend := by rw [← h.view]; rfl
theorem load_wpos (h : FileAt code m f v) : memLoad m (f + FileOff.wpos) 64 = v.wpos := by rw [← h.view]; rfl
theorem load_wbase (h : FileAt code m f v) : memLoad m (f + FileOff.wbase) 64 = v.wbase := by rw [← h.view]; rfl
theorem load_read (h : FileAt code m f v) : memLoad m (f + FileOff.read) 64 = v.readFn := by rw [← h.view]; rfl
theorem load_write (h : FileAt code m f v) : memLoad m (f + FileOff.write) 64 = v.writeFn := by rw [← h.view]; rfl
theorem load_seek (h : FileAt code m f v) : memLoad m (f + FileOff.seek) 64 = v.seekFn := by rw [← h.view]; rfl
theorem load_buf (h : FileAt code m f v) : memLoad m (f + FileOff.buf) 64 = v.buf := by rw [← h.view]; rfl
theorem load_bufSize (h : FileAt code m f v) : memLoad m (f + FileOff.bufSize) 64 = v.bufSize := by rw [← h.view]; rfl
theorem load_prev (h : FileAt code m f v) : memLoad m (f + FileOff.prev) 64 = v.prev := by rw [← h.view]; rfl
theorem load_next (h : FileAt code m f v) : memLoad m (f + FileOff.next) 64 = v.next := by rw [← h.view]; rfl
theorem load_fd (h : FileAt code m f v) : memLoad m (f + FileOff.fd) 32 = v.fd := by rw [← h.view]; rfl
theorem load_mode (h : FileAt code m f v) : memLoad m (f + FileOff.mode) 32 = v.mode := by rw [← h.view]; rfl
theorem load_lock (h : FileAt code m f v) : memLoad m (f + FileOff.lock) 32 = v.lock := by rw [← h.view]; rfl
theorem load_lbf (h : FileAt code m f v) : memLoad m (f + FileOff.lbf) 32 = v.lbf := by rw [← h.view]; rfl

end FileAt

theorem memLoad64_memStore128_lo {code : CodeMap} {m : KernelData} {a : BitVec 64} (x : BitVec 128)
    (hw : Writable code m a 16) :
    memLoad (memStore m a x) a 64 = x.setWidth 64 := by
  have h128 : memLoad (memStore m a x) a 128 = x :=
    memLoad_memStore_kernel code m a (by decide) (by decide) x hw
  calc memLoad (memStore m a x) a 64
      = (memLoad (memStore m a x) a 128).extractLsb' 0 64 := by
          rw [extractLsb'_memLoad _ _ 0 64 (by decide) (by decide) (by decide : 0 + 64 ≤ 128)]
          simp only [Nat.zero_div, BitVec.add_zero]
    _ = x.extractLsb' 0 64 := by rw [h128]
    _ = x.setWidth 64 := by ext i hi; simp

theorem memLoad64_memStore128_hi {code : CodeMap} {m : KernelData} {a : BitVec 64} (x : BitVec 128)
    (hw : Writable code m a 16) :
    memLoad (memStore m a x) (a + 8) 64 = (x >>> 64).setWidth 64 := by
  have h128 : memLoad (memStore m a x) a 128 = x :=
    memLoad_memStore_kernel code m a (by decide) (by decide) x hw
  calc memLoad (memStore m a x) (a + 8) 64
      = (memLoad (memStore m a x) a 128).extractLsb' 64 64 := by
          rw [extractLsb'_memLoad _ _ 64 64 (by decide) (by decide) (by decide : 64 + 64 ≤ 128)]
          rfl
    _ = x.extractLsb' 64 64 := by rw [h128]
    _ = (x >>> 64).setWidth 64 := by
          ext i hi
          simp only [BitVec.getElem_extractLsb', BitVec.getElem_setWidth,
            BitVec.getLsbD_ushiftRight, Nat.add_comm]

theorem punpcklSpec64_lanes (a b : BitVec 128) :
    (punpcklSpec 64 a b).setWidth 64 = a.setWidth 64 ∧
    ((punpcklSpec 64 a b) >>> 64).setWidth 64 = b.setWidth 64 := by
  have h0 : lane 64 (punpcklSpec 64 a b) 0 = lane 64 a 0 := by
    unfold punpcklSpec
    rw [lane_ofLanes (n := 128) (w := 64) _ 0 (by decide)]
    rfl
  have h1 : lane 64 (punpcklSpec 64 a b) 1 = lane 64 b 0 := by
    unfold punpcklSpec
    rw [lane_ofLanes (n := 128) (w := 64) _ 1 (by decide)]
    rfl
  have hl (x : BitVec 128) : x.setWidth 64 = lane 64 x 0 := by
    unfold lane; ext i hi; simp
  have hr (x : BitVec 128) : (x >>> 64).setWidth 64 = lane 64 x 1 := by
    unfold lane; ext i hi
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getElem_extractLsb',
      Nat.one_mul, Nat.add_comm]
  exact ⟨by rw [hl, hl, h0], by rw [hr, hl, h1]⟩

namespace FileAt

variable {code : CodeMap} {m : KernelData} {f : BitVec 64} {v : FileView}

theorem memStore_struct (h : FileAt code m f v) {off : BitVec 64} {w : Nat} (val : BitVec w) :
    Readable (memStore m (f + off) val) f FileOff.size ∧
    Writable code (memStore m (f + off) val) f FileOff.size ∧
    DestinationInjective (memStore m (f + off) val) f FileOff.size := by
  have hs : Memory.space (memStore m (f + off) val) = Memory.space m := space_memStore m _ val
  exact ⟨⟨h.readable.1, Accessible.of_space hs h.readable.2⟩,
    ⟨h.writable.1, Accessible.of_space hs h.writable.2.1,
      fun x hx => Apart.of_space hs (h.writable.2.2 x hx)⟩,
    fun a b ha hb hne cell hloc => by
      rw [hs] at hloc ⊢
      exact h.inj a b ha hb hne cell hloc⟩

private theorem load_other_of_store (h : FileAt code m f v)
    {off₁ off₂ : BitVec 64} {w₁ w₂ : Nat} (val : BitVec w₁)
    (hb₁ : off₁.toNat + w₁ / 8 ≤ FileOff.size) (hb₂ : off₂.toNat + w₂ / 8 ≤ FileOff.size)
    (hdis : off₁.toNat + w₁ / 8 ≤ off₂.toNat ∨ off₂.toNat + w₂ / 8 ≤ off₁.toNat) :
    memLoad (memStore m (f + off₁) val) (f + off₂) w₂ = memLoad m (f + off₂) w₂ :=
  memLoad_memStore_apart_kernel m val (h.fieldReadable hb₂).1
    (h.fieldApart hb₂ hb₁ (Or.symm hdis))

theorem store_flags (h : FileAt code m f v) (val : BitVec 32) :
    FileAt code (memStore m f val) f { v with flags := val } := by
  have hst := by simpa [BitVec.add_zero] using h.memStore_struct (off := 0) val
  have hself : memLoad (memStore m f val) f 32 = val :=
    memLoad_memStore_kernel code m f (by decide) (by decide) val
      (by simpa [BitVec.add_zero] using h.fieldWritable (off := 0) (n := 4) (by decide))
  have hoth : ∀ (off : BitVec 64) (bits : Nat), 4 ≤ off.toNat →
      off.toNat + bits / 8 ≤ FileOff.size →
      memLoad (memStore m f val) (f + off) bits = memLoad m (f + off) bits := fun off bits hge hb => by
    have hdis : (0 : BitVec 64).toNat + 32 / 8 ≤ off.toNat ∨
        off.toNat + bits / 8 ≤ (0 : BitVec 64).toNat :=
      .inl (by change 0 + 4 ≤ off.toNat; exact hge)
    have hlo := h.load_other_of_store (off₁ := 0) (off₂ := off) (w₂ := bits) val (by decide) hb hdis
    rwa [show f + (0 : BitVec 64) = f from BitVec.add_zero f] at hlo
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  simp only [hself,
    hoth FileOff.rpos 64 (by decide) (by decide), hoth FileOff.rend 64 (by decide) (by decide),
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wend 64 (by decide) (by decide),
    hoth FileOff.wpos 64 (by decide) (by decide), hoth FileOff.wbase 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide), hoth FileOff.write 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.mode 32 (by decide) (by decide), hoth FileOff.lock 32 (by decide) (by decide),
    hoth FileOff.lbf 32 (by decide) (by decide)]

theorem store_mode (h : FileAt code m f v) (val : BitVec 32) :
    FileAt code (memStore m (f + FileOff.mode) val) f { v with mode := val } := by
  have hst := h.memStore_struct (off := FileOff.mode) val
  have hself : memLoad (memStore m (f + FileOff.mode) val) (f + FileOff.mode) 32 = val :=
    memLoad_memStore_kernel code m (f + FileOff.mode) (by decide) (by decide) val
      (h.fieldWritable (off := FileOff.mode) (n := 4) (by decide))
  have hoth : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      (FileOff.mode.toNat + 4 ≤ off.toNat ∨ off.toNat + bits / 8 ≤ FileOff.mode.toNat) →
      memLoad (memStore m (f + FileOff.mode) val) (f + off) bits = memLoad m (f + off) bits :=
    fun off bits hb hdis => h.load_other_of_store val (by decide) hb hdis
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  have h0 : memLoad (memStore m (f + FileOff.mode) val) f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hoth 0 32 (by decide) (by decide)
  simp only [h0, hself,
    hoth FileOff.rpos 64 (by decide) (by decide), hoth FileOff.rend 64 (by decide) (by decide),
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wend 64 (by decide) (by decide),
    hoth FileOff.wpos 64 (by decide) (by decide), hoth FileOff.wbase 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide), hoth FileOff.write 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.lock 32 (by decide) (by decide), hoth FileOff.lbf 32 (by decide) (by decide)]

theorem store_lbf (h : FileAt code m f v) (val : BitVec 32) :
    FileAt code (memStore m (f + FileOff.lbf) val) f { v with lbf := val } := by
  have hst := h.memStore_struct (off := FileOff.lbf) val
  have hself : memLoad (memStore m (f + FileOff.lbf) val) (f + FileOff.lbf) 32 = val :=
    memLoad_memStore_kernel code m (f + FileOff.lbf) (by decide) (by decide) val
      (h.fieldWritable (off := FileOff.lbf) (n := 4) (by decide))
  have hoth : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      (FileOff.lbf.toNat + 4 ≤ off.toNat ∨ off.toNat + bits / 8 ≤ FileOff.lbf.toNat) →
      memLoad (memStore m (f + FileOff.lbf) val) (f + off) bits = memLoad m (f + off) bits :=
    fun off bits hb hdis => h.load_other_of_store val (by decide) hb hdis
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  have h0 : memLoad (memStore m (f + FileOff.lbf) val) f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hoth 0 32 (by decide) (by decide)
  simp only [h0, hself,
    hoth FileOff.rpos 64 (by decide) (by decide), hoth FileOff.rend 64 (by decide) (by decide),
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wend 64 (by decide) (by decide),
    hoth FileOff.wpos 64 (by decide) (by decide), hoth FileOff.wbase 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide), hoth FileOff.write 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.mode 32 (by decide) (by decide), hoth FileOff.lock 32 (by decide) (by decide)]

theorem store_rpos (h : FileAt code m f v) (val : BitVec 64) :
    FileAt code (memStore m (f + FileOff.rpos) val) f { v with rpos := val } := by
  have hst := h.memStore_struct (off := FileOff.rpos) val
  have hself : memLoad (memStore m (f + FileOff.rpos) val) (f + FileOff.rpos) 64 = val :=
    memLoad_memStore_kernel code m (f + FileOff.rpos) (by decide) (by decide) val
      (h.fieldWritable (off := FileOff.rpos) (n := 8) (by decide))
  have hoth : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      (FileOff.rpos.toNat + 8 ≤ off.toNat ∨ off.toNat + bits / 8 ≤ FileOff.rpos.toNat) →
      memLoad (memStore m (f + FileOff.rpos) val) (f + off) bits = memLoad m (f + off) bits :=
    fun off bits hb hdis => h.load_other_of_store val (by decide) hb hdis
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  have h0 : memLoad (memStore m (f + FileOff.rpos) val) f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hoth 0 32 (by decide) (by decide)
  simp only [h0, hself,
    hoth FileOff.rend 64 (by decide) (by decide),
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wend 64 (by decide) (by decide),
    hoth FileOff.wpos 64 (by decide) (by decide), hoth FileOff.wbase 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide), hoth FileOff.write 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.mode 32 (by decide) (by decide), hoth FileOff.lock 32 (by decide) (by decide),
    hoth FileOff.lbf 32 (by decide) (by decide)]

theorem store_wpos (h : FileAt code m f v) (val : BitVec 64) :
    FileAt code (memStore m (f + FileOff.wpos) val) f { v with wpos := val } := by
  have hst := h.memStore_struct (off := FileOff.wpos) val
  have hself : memLoad (memStore m (f + FileOff.wpos) val) (f + FileOff.wpos) 64 = val :=
    memLoad_memStore_kernel code m (f + FileOff.wpos) (by decide) (by decide) val
      (h.fieldWritable (off := FileOff.wpos) (n := 8) (by decide))
  have hoth : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      (FileOff.wpos.toNat + 8 ≤ off.toNat ∨ off.toNat + bits / 8 ≤ FileOff.wpos.toNat) →
      memLoad (memStore m (f + FileOff.wpos) val) (f + off) bits = memLoad m (f + off) bits :=
    fun off bits hb hdis => h.load_other_of_store val (by decide) hb hdis
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  have h0 : memLoad (memStore m (f + FileOff.wpos) val) f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hoth 0 32 (by decide) (by decide)
  simp only [h0, hself,
    hoth FileOff.rpos 64 (by decide) (by decide), hoth FileOff.rend 64 (by decide) (by decide),
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wend 64 (by decide) (by decide),
    hoth FileOff.wbase 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide), hoth FileOff.write 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.mode 32 (by decide) (by decide), hoth FileOff.lock 32 (by decide) (by decide),
    hoth FileOff.lbf 32 (by decide) (by decide)]

theorem store_wbase (h : FileAt code m f v) (val : BitVec 64) :
    FileAt code (memStore m (f + FileOff.wbase) val) f { v with wbase := val } := by
  have hst := h.memStore_struct (off := FileOff.wbase) val
  have hself : memLoad (memStore m (f + FileOff.wbase) val) (f + FileOff.wbase) 64 = val :=
    memLoad_memStore_kernel code m (f + FileOff.wbase) (by decide) (by decide) val
      (h.fieldWritable (off := FileOff.wbase) (n := 8) (by decide))
  have hoth : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      (FileOff.wbase.toNat + 8 ≤ off.toNat ∨ off.toNat + bits / 8 ≤ FileOff.wbase.toNat) →
      memLoad (memStore m (f + FileOff.wbase) val) (f + off) bits = memLoad m (f + off) bits :=
    fun off bits hb hdis => h.load_other_of_store val (by decide) hb hdis
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  have h0 : memLoad (memStore m (f + FileOff.wbase) val) f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hoth 0 32 (by decide) (by decide)
  simp only [h0, hself,
    hoth FileOff.rpos 64 (by decide) (by decide), hoth FileOff.rend 64 (by decide) (by decide),
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wend 64 (by decide) (by decide),
    hoth FileOff.wpos 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide), hoth FileOff.write 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.mode 32 (by decide) (by decide), hoth FileOff.lock 32 (by decide) (by decide),
    hoth FileOff.lbf 32 (by decide) (by decide)]

theorem store_writeFn (h : FileAt code m f v) (val : BitVec 64) :
    FileAt code (memStore m (f + FileOff.write) val) f { v with writeFn := val } := by
  have hst := h.memStore_struct (off := FileOff.write) val
  have hself : memLoad (memStore m (f + FileOff.write) val) (f + FileOff.write) 64 = val :=
    memLoad_memStore_kernel code m (f + FileOff.write) (by decide) (by decide) val
      (h.fieldWritable (off := FileOff.write) (n := 8) (by decide))
  have hoth : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      (FileOff.write.toNat + 8 ≤ off.toNat ∨ off.toNat + bits / 8 ≤ FileOff.write.toNat) →
      memLoad (memStore m (f + FileOff.write) val) (f + off) bits = memLoad m (f + off) bits :=
    fun off bits hb hdis => h.load_other_of_store val (by decide) hb hdis
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  have h0 : memLoad (memStore m (f + FileOff.write) val) f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hoth 0 32 (by decide) (by decide)
  simp only [h0, hself,
    hoth FileOff.rpos 64 (by decide) (by decide), hoth FileOff.rend 64 (by decide) (by decide),
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wend 64 (by decide) (by decide),
    hoth FileOff.wpos 64 (by decide) (by decide), hoth FileOff.wbase 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.mode 32 (by decide) (by decide), hoth FileOff.lock 32 (by decide) (by decide),
    hoth FileOff.lbf 32 (by decide) (by decide)]

theorem store_rpos_rend (h : FileAt code m f v) (val : BitVec 128) :
    FileAt code (memStore m (f + FileOff.rpos) val) f
      { v with rpos := val.setWidth 64, rend := (val >>> 64).setWidth 64 } := by
  have hst := h.memStore_struct (off := FileOff.rpos) val
  have hw := h.fieldWritable (off := FileOff.rpos) (n := 16) (by decide)
  have hlo := memLoad64_memStore128_lo val hw
  have hhi : memLoad (memStore m (f + FileOff.rpos) val) (f + FileOff.rend) 64 =
      (val >>> 64).setWidth 64 := by
    have hadd : f + FileOff.rend = (f + FileOff.rpos) + 8 := by rw [BitVec.add_assoc]; rfl
    rw [hadd]
    exact memLoad64_memStore128_hi val hw
  have hoth : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      (FileOff.rpos.toNat + 16 ≤ off.toNat ∨ off.toNat + bits / 8 ≤ FileOff.rpos.toNat) →
      memLoad (memStore m (f + FileOff.rpos) val) (f + off) bits = memLoad m (f + off) bits :=
    fun off bits hb hdis => h.load_other_of_store val (by decide) hb hdis
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  have h0 : memLoad (memStore m (f + FileOff.rpos) val) f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hoth 0 32 (by decide) (by decide)
  simp only [h0, hlo, hhi,
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wend 64 (by decide) (by decide),
    hoth FileOff.wpos 64 (by decide) (by decide), hoth FileOff.wbase 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide), hoth FileOff.write 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.mode 32 (by decide) (by decide), hoth FileOff.lock 32 (by decide) (by decide),
    hoth FileOff.lbf 32 (by decide) (by decide)]

theorem store_wend_wpos (h : FileAt code m f v) (val : BitVec 128) :
    FileAt code (memStore m (f + FileOff.wend) val) f
      { v with wend := val.setWidth 64, wpos := (val >>> 64).setWidth 64 } := by
  have hst := h.memStore_struct (off := FileOff.wend) val
  have hw := h.fieldWritable (off := FileOff.wend) (n := 16) (by decide)
  have hlo := memLoad64_memStore128_lo val hw
  have hhi : memLoad (memStore m (f + FileOff.wend) val) (f + FileOff.wpos) 64 =
      (val >>> 64).setWidth 64 := by
    have hadd : f + FileOff.wpos = (f + FileOff.wend) + 8 := by rw [BitVec.add_assoc]; rfl
    rw [hadd]
    exact memLoad64_memStore128_hi val hw
  have hoth : ∀ (off : BitVec 64) (bits : Nat), off.toNat + bits / 8 ≤ FileOff.size →
      (FileOff.wend.toNat + 16 ≤ off.toNat ∨ off.toNat + bits / 8 ≤ FileOff.wend.toNat) →
      memLoad (memStore m (f + FileOff.wend) val) (f + off) bits = memLoad m (f + off) bits :=
    fun off bits hb hdis => h.load_other_of_store val (by decide) hb hdis
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  have hv := h.view
  unfold FileView.read at hv ⊢
  rw [← hv]
  have h0 : memLoad (memStore m (f + FileOff.wend) val) f 32 = memLoad m f 32 := by
    simpa [BitVec.add_zero] using hoth 0 32 (by decide) (by decide)
  simp only [h0, hlo, hhi,
    hoth FileOff.rpos 64 (by decide) (by decide), hoth FileOff.rend 64 (by decide) (by decide),
    hoth FileOff.close 64 (by decide) (by decide), hoth FileOff.wbase 64 (by decide) (by decide),
    hoth FileOff.read 64 (by decide) (by decide), hoth FileOff.write 64 (by decide) (by decide),
    hoth FileOff.seek 64 (by decide) (by decide), hoth FileOff.buf 64 (by decide) (by decide),
    hoth FileOff.bufSize 64 (by decide) (by decide), hoth FileOff.prev 64 (by decide) (by decide),
    hoth FileOff.next 64 (by decide) (by decide), hoth FileOff.fd 32 (by decide) (by decide),
    hoth FileOff.mode 32 (by decide) (by decide), hoth FileOff.lock 32 (by decide) (by decide),
    hoth FileOff.lbf 32 (by decide) (by decide)]

theorem keptApart_store (h : FileAt code m f v) {off : BitVec 64} {w : Nat} (val : BitVec w)
    (hb : off.toNat + w / 8 ≤ FileOff.size) :
    KeptApart m (memStore m (f + off) val) [(f, FileOff.size)] := by
  refine ⟨memStore_kernel_eq m (f + off) val, fun a hlow hap => ?_⟩
  exact memLoad_memStore_apart_kernel m val hlow
    ((h.apart_sub (hap (f, FileOff.size) (List.mem_singleton_self _)).symm hb).symm)

theorem loadsKept_store (h : FileAt code m f v) {base : KernelData}
    (hs : Memory.space m = Memory.space base) {off : BitVec 64} {w : Nat} (val : BitVec w)
    (hb : off.toNat + w / 8 ≤ FileOff.size) :
    LoadsKept base m (memStore m (f + off) val) [(f, FileOff.size)] := by
  intro a bits hlow hap
  have hapM : Apart m a (bits / 8) f FileOff.size :=
    Apart.of_space hs (hap (f, FileOff.size) (List.mem_singleton_self _))
  exact memLoad_memStore_apart_kernel m val hlow (h.apart_sub hapM.symm hb).symm

end FileAt

structure CallbackContract where
  pre  : CFG.Values Value Reg.count → KernelData → Prop
  post : CFG.Values Value Reg.count → KernelData →
           CFG.Output Value KernelData Reg.count → List (KernelState × Decision) → Prop
  exit : CFG.Values Value Reg.count → KernelData →
           Tid → Thread KernelData → List (KernelState × Decision) → Prop := fun _ _ _ _ _ => False
  size : CFG.Values Value Reg.count → KernelData → Nat := fun _ _ => 0

def CallbackContract.toCallsSpec (cb : CallbackContract) : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ cb.pre args m
  post c o rs := cb.post c.1 c.2 o rs
  exit c tid u rs := cb.exit c.1 c.2 tid u rs
  size c := cb.size c.1 c.2

def CallbackContract.ofCallsSpecFor (S : VM.CallsSpec) (c : S.Ctx) : CallbackContract where
  pre args m := S.pre c args m
  post _ _ o rs := S.post c o rs
  exit _ _ tid u rs := S.exit c tid u rs
  size _ _ := S.size c

theorem CallbackContract.satisfies_ofCallsSpecFor {img : Image KernelData} {g : Sym}
    {S : VM.CallsSpec} (hs : SatisfiesCalls img g S) (c : S.Ctx) :
    SatisfiesCalls img g (CallbackContract.ofCallsSpecFor S c).toCallsSpec := by
  intro N
  obtain ⟨B, hB⟩ := hs N
  refine ⟨B, ?_⟩
  rintro ⟨_, _⟩ args m hle ⟨rfl, rfl, hpre⟩ s
  obtain ⟨t, hentry, hruns⟩ := hB c args m hle hpre s
  exact ⟨t, hentry, fun K L tid hcur halone α obs acc => hruns K L tid hcur halone α obs acc⟩

theorem pc32_rip_addr {fc : FuncCode} {π : Placement} {code : CodeMap}
    (hplaced : fc.Placed π code) {r j instrLen : Nat} {rl : Reloc}
    (hr : fc.relocs.getD r default = rl) (hmem : rl ∈ fc.relocs) (hkind : rl.kind = .pc32) :
    (π.pc fc j + BitVec.ofNat 64 instrLen) + BitVec.signExtend 64 (π.rel32 fc r) =
      π.sym rl.sym + (BitVec.ofNat 64 (fc.offsets.get j) + BitVec.ofNat 64 instrLen +
        BitVec.ofInt 64 rl.addend - BitVec.ofNat 64 rl.offset) := by
  have hfit := hplaced.2.1 rl hmem
  rw [hkind] at hfit
  have hse : BitVec.signExtend 64 (π.rel32 fc r) = π.relocValue rl := by
    unfold Placement.rel32
    rw [hr]
    exact of_decide_eq_true hfit
  rw [hse]
  unfold Placement.pc Placement.relocValue
  rw [hkind]
  have hcancel : ∀ (base a b s c d : BitVec 64),
      ((base + a) + b) + ((s + c) - (base + d)) = s + (((a + b) + c) - d) := by
    intro base a b s c d
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
    have h1 : ((base + a) + b) + ((s + c) + (-base + -d)) =
        (base + -base) + (s + (((a + b) + c) + -d)) := by ac_rfl
    rw [h1, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]
  exact hcancel _ _ _ _ _ _

theorem memLoad8_eq_setWidth_memLoad32 (m : KernelData) (a : BitVec 64) :
    memLoad m a 8 = (memLoad m a 32).setWidth 8 := by
  have hlo : (memLoad m a 32).setWidth 8 = (memLoad m a 32).extractLsb' 0 8 := by
    ext i hi; simp
  rw [hlo, extractLsb'_memLoad m a 0 8 (by decide) (by decide) (by decide : 0 + 8 ≤ 32)]
  simp only [Nat.zero_div, BitVec.add_zero]

theorem loadsKept_mono {base before after : KernelData} {ws ws' : List Range}
    (h : LoadsKept base before after ws) (hsub : ∀ w ∈ ws, w ∈ ws') :
    LoadsKept base before after ws' :=
  fun a bits hlow hap => h a bits hlow fun w hw => hap w (hsub w hw)

theorem loadsKept_refl (base m : KernelData) (ws : List Range) : LoadsKept base m m ws :=
  fun _ _ _ _ => rfl

end LinuxUserProofs.Musl.Stdio
