import LinuxUserProofs.VM.CallContract
import LinuxUserProofs.VM.WriteEvery
import LinuxUserProofs.Musl.CopyTls
import LinuxUserProofs.Musl.SetThreadArea
import LinuxUserProofs.Musl.SyscallCp
import LinuxUserProofs.Musl.SyscallRet
import LinuxUserProofs.Musl.InitTls
import LinuxUserProofs.Musl.Write.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

def wrapperFrame (args : CFG.Values Value Reg.count) (depth : Nat) : Range :=
  (args[4].get 64 - BitVec.ofNat 64 depth, depth)

noncomputable def errnoSlotOf (args : CFG.Values Value Reg.count) (m : KernelData) : BitVec 64 :=
  errnoSlot m (args[53].get 64)

def errnoWrites (r slot : BitVec 64) : List Range :=
  if ErrorResult r then [(slot, 4)] else []

structure WrapperEntry (code : CodeMap) (args : CFG.Values Value Reg.count) (m : KernelData)
    (depth : Nat) : Prop where
  ready : CallsReady m
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  ret : Readable m (args[4].get 64) 8
  retLow : (memLoad m (args[4].get 64) 64).toNat < Memory.userLimit
  frame : Writable code m (wrapperFrame args depth).1 depth ∧
    Readable m (wrapperFrame args depth).1 depth
  stack : Injective m fun a => (wrapperFrame args depth).1.toNat ≤ a ∧
    a < (wrapperFrame args depth).1.toNat + depth + 8
  fs : Readable m (args[53].get 64) 8
  fsApart : Apart m (args[53].get 64) 8 (wrapperFrame args depth).1 (depth + 8)
  errno : Writable code m (errnoSlotOf args m) 4
  errnoApart : Apart m (errnoSlotOf args m) 4 (wrapperFrame args depth).1 (depth + 8)
  fsSlotApart : ErrnoSlotApart m (args[53].get 64)

theorem WrapperEntry.offset {cm v m depth} (w : WrapperEntry cm v m depth) (i : Nat)
    (hi : i ≤ depth) :
    (v[4].get 64 - BitVec.ofNat 64 i).toNat = (wrapperFrame v depth).1.toNat + (depth - i) := by
  let p := v[4].get 64
  let base := (wrapperFrame v depth).1
  have low : base.toNat + depth ≤ 2^47 := w.frame.1.1
  have sum : BitVec.ofNat 64 depth = BitVec.ofNat 64 i + BitVec.ofNat 64 (depth-i) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le hi]
  have addr : p - BitVec.ofNat 64 i = base + BitVec.ofNat 64 (depth-i) := by
    change _ = (p - BitVec.ofNat 64 depth) + _
    rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  change (p - _).toNat = base.toNat + (depth-i)
  rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem WrapperEntry.slot {cm v m depth} (w : WrapperEntry cm v m depth) {i n}
    (size : n ≤ i) (inside : i ≤ depth) :
    Writable cm m (v[4].get 64 - BitVec.ofNat 64 i) n ∧
      Readable m (v[4].get 64 - BitVec.ofNat 64 i) n := by
  have offset := w.offset i inside
  exact ⟨w.frame.1.sub (by omega) (by omega), w.frame.2.sub (by omega) (by omega)⟩

theorem WrapperEntry.stackApart {cm v m depth} (w : WrapperEntry cm v m depth) {i j n l}
    (hi : i ≤ depth) (hj : j ≤ depth) (ni : n ≤ i+8) (lj : l ≤ j+8)
    (sep : i+l ≤ j ∨ j+n ≤ i) :
    Apart m (v[4].get 64 - BitVec.ofNat 64 i) n (v[4].get 64 - BitVec.ofNat 64 j) l := by
  have a := w.offset i hi
  have b := w.offset j hj
  have z := w.offset 0 (Nat.zero_le _)
  change (v[4].get 64 - 0).toNat = (wrapperFrame v depth).1.toNat + (depth-0) at z
  have endAt : (v[4].get 64).toNat = (wrapperFrame v depth).1.toNat + depth :=
    (congrArg BitVec.toNat (BitVec.sub_zero (v[4].get 64))).symm.trans z
  have low := w.ret.1
  apply w.stack.apart (by omega) (by omega)
  · intro x hx; constructor <;> omega
  · intro x hx; constructor <;> omega
  · omega

theorem WrapperEntry.apartSlot {cm v m depth} (w : WrapperEntry cm v m depth)
    {i n a l} (hi : i ≤ depth) (len : n ≤ i+8)
    (apart : Apart m a l (wrapperFrame v depth).1 (depth+8)) :
    Apart m a l (v[4].get 64 - BitVec.ofNat 64 i) n := by
  have offset := w.offset i hi
  have z := w.offset 0 (Nat.zero_le _)
  change (v[4].get 64 - 0).toNat = (wrapperFrame v depth).1.toNat + (depth-0) at z
  have endAt : (v[4].get 64).toNat = (wrapperFrame v depth).1.toNat + depth :=
    (congrArg BitVec.toNat (BitVec.sub_zero (v[4].get 64))).symm.trans z
  have low := w.ret.1
  exact apart.sub (by omega) (by omega) (by omega)

theorem WrapperEntry.retErrorOk {cm v m depth k} {a : Values Value Reg.count} (w : WrapperEntry cm v m depth)
    (i : Nat) (hi : i+32 ≤ depth) (sp : a[4].get 64 = v[4].get 64 - BitVec.ofNat 64 i)
    (fs : a[53].get 64 = v[53].get 64) (hs : Memory.space k = Memory.space m)
    (slot : errnoSlot k (v[53].get 64) = errnoSlotOf v m) : SyscallRetErrorOk cm (a,k) := by
  let addr := fun j => v[4].get 64 - BitVec.ofNat 64 j
  have saved : a[4].get 64 - 16 = addr (i+16) := by simp only [sp, addr, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  have link : a[4].get 64 - 32 = addr (i+32) := by simp only [sp, addr, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  have W {a n} (h : Writable cm m a n) : Writable cm k a n :=
    ⟨h.1, Accessible.of_space hs h.2.1, fun x hx => Apart.of_space hs (h.2.2 x hx)⟩
  have R {a n} (h : Readable m a n) : Readable k a n := ⟨h.1, Accessible.of_space hs h.2⟩
  have A (j j' : Nat) (hj : j ≤ depth) (hj' : j' ≤ depth) (sep : j+8 ≤ j' ∨ j'+8 ≤ j) :
      Apart k (addr j) 8 (addr j') 8 :=
    Apart.of_space hs (w.stackApart hj hj' (by omega) (by omega) sep)
  have F (j) (hj : j ≤ depth) : Apart k (v[53].get 64) 8 (addr j) 8 :=
    Apart.of_space hs (w.apartSlot hj (by omega) w.fsApart)
  refine ⟨w.codeLow, ?_, ?_, fs ▸ R w.fs, ?_, ?_, ?_, ?_⟩
  · change Writable cm k _ 8 ∧ Readable k _ 8
    rw [saved]
    exact ⟨W (w.slot (i := i+16) (by omega) (by omega)).1,
      R (w.slot (i := i+16) (by omega) (by omega)).2⟩
  · change Writable cm k _ 8 ∧ Readable k _ 8
    rw [link]
    exact ⟨W (w.slot (i := i+32) (by omega) hi).1, R (w.slot (i := i+32) (by omega) hi).2⟩
  · dsimp only; rw [fs,slot]; exact W w.errno
  · dsimp only; rw [fs,saved,sp]
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_cons.mp hx with rfl | h
    · exact F _ (by omega)
    · obtain rfl := List.mem_singleton.mp h
      exact A i (i+16) (by omega) (by omega) (by omega)
  · dsimp only; rw [fs,link,saved,sp]
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact F _ hi
    · exact A (i+16) (i+32) (by omega) hi (by omega)
    · exact A i (i+32) (by omega) hi (by omega)
  · dsimp only; rw [fs,slot,sp]
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hx
    obtain rfl := List.mem_singleton.mp hy
    exact (Apart.of_space hs (w.apartSlot (i := i) (by omega) (by omega) w.errnoApart)).symm

theorem WrapperEntry.of_le {code args m depth n} (w : WrapperEntry code args m depth)
    (hn : n ≤ depth) : WrapperEntry code args m n := by
  let base := (wrapperFrame args depth).1
  have offset (j : Nat) (hj : j ≤ depth) :
      (wrapperFrame args j).1.toNat = base.toNat + (depth - j) := w.offset j hj
  have endAt := offset 0 (Nat.zero_le _)
  rw [show (wrapperFrame args 0).1 = args[4].get 64 from BitVec.sub_zero _, Nat.sub_zero] at endAt
  have retLow := w.ret.1
  have src : base.toNat + (depth + 8) ≤ Memory.userLimit := by omega
  have first := offset n hn
  have lo : base.toNat ≤ (wrapperFrame args n).1.toNat := by omega
  have hi : (wrapperFrame args n).1.toNat + n ≤ base.toNat + depth := by omega
  have ends : (wrapperFrame args n).1.toNat + (n + 8) ≤ base.toNat + (depth + 8) := by omega
  refine ⟨w.ready, w.codeLow, w.ret, w.retLow, ⟨w.frame.1.sub lo hi, w.frame.2.sub lo hi⟩,
    ?_, w.fs, w.fsApart.sub src lo ends, w.errno, w.errnoApart.sub src lo ends, w.fsSlotApart⟩
  rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
  apply w.stack
  · change base.toNat ≤ x ∧ x < base.toNat + depth + 8
    exact ⟨by omega, by omega⟩
  · change base.toNat ≤ y ∧ y < base.toNat + depth + 8
    exact ⟨by omega, by omega⟩

def ReadyKeptApart (P : KernelData → Prop) (m : KernelData) (writes : List Range) : Prop :=
  ∀ k, KeptApart m k writes → P k

def WrapperReturned (args : CFG.Values Value Reg.count) (m : KernelData) (depth : Nat)
    (r : BitVec 64) (k' : KernelData) (t : Tid) (o : CFG.Output Value KernelData Reg.count) :
    Prop :=
  (if ErrorResult r then
      o.values[0] = ⟨64, -1⟩ ∧ memLoad o.store (errnoSlotOf args m) 32 = (-r).setWidth 32
    else o.values[0] = ⟨64, r⟩) ∧
    o.values[4] = ⟨64, args[4].get 64 + 8⟩ ∧
    VM.RegistersPreserved calleeSaved args o.values ∧
    o.tag = some ⟨64, memLoad m (args[4].get 64) 64⟩ ∧
    CallsKeptApart k' o.store t id (wrapperFrame args depth :: errnoWrites r (errnoSlotOf args m))

def WrapperCallBacking (entry pending : KernelData) (rsp : BitVec 64) : Prop :=
  ∃ link : BitVec 64, pending.backing =
    (memStore (memStore entry (rsp - 24) (0 : BitVec 64)) (rsp - 32) link).backing

def WrapperReturnBacking (k : KernelData) (rsp raw slot : BitVec 64) (backing : BackingStore) : Prop :=
  if ErrorResult raw then ∃ base : KernelData, base.currentSpace? = k.currentSpace? ∧
    base.backing = k.backing ∧ SyscallErrorBacking base rsp raw slot backing
  else backing = k.backing

def IovecsAt (m : KernelData) (p : BitVec 64) (iov : List Iovec) : Prop :=
  Readable m p (16 * iov.length) ∧ ∀ i (h : i < iov.length),
    (memLoad m (p + BitVec.ofNat 64 (16 * i)) 64).toNat = iov[i].address ∧
    (memLoad m (p + BitVec.ofNat 64 (16 * i + 8)) 64).toNat = iov[i].length

def WrapperSyscallCp (img : Image KernelData) (_π : Placement) : Prop :=
  SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code)

def syscallCpCallee : Callee KernelData :=
  { name := "__syscall_cp", sig := FnSig.abi, spec := fun _ _ => callsOnlySpec,
    calls := some WrapperSyscallCp, source := ``syscallCp_satisfies }

def syscallRetCallee : Callee KernelData :=
  { name := "__syscall_ret", sig := FnSig.abi, spec := fun img _ => syscallRetSpec img.code,
    source := ``syscallRet_satisfies }

def WrapperDeployed (img : Image KernelData) : Prop :=
  ∃ n, PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => n)

open LinuxUserProofs.Musl.Write.Generated

def writeDepth : Nat := 32

def writeArguments (args : CFG.Values Value Reg.count) : RawArguments :=
  ⟨BitVec.signExtend 64 ((args[7].get 64).setWidth 32), args[6].get 64, args[2].get 64, 0, 0, 0⟩

def writeSpec (code : CodeMap) : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ WrapperEntry code args m writeDepth ∧
    ReadyKeptApart (fun k => WriteReady k (writeArguments args)) m [wrapperFrame args writeDepth]
  post c o rs := ∃ t s d value k', c.2.current = some t ∧ rs = [(s, d)] ∧
    CallsKeptApart c.2 s.external t id [wrapperFrame c.1 writeDepth] ∧
    WrapperCallBacking c.2 s.external (c.1[4].get 64) ∧
    CallReplied s d Syscalls.Files.Write.number (· = writeArguments c.1) value k' ∧
    WriteOutcome s.external (writeArguments c.1) value k' ∧
    WrapperReturnBacking k' (c.1[4].get 64) value (errnoSlotOf c.1 c.2) o.store.backing ∧
    WrapperReturned c.1 c.2 writeDepth value k' t o

@[vm_env "write"]
def writeEnv : VmEnvironmentFragment KernelData where
  deployment := some fun img _ => WrapperDeployed img
  callees := [syscallCpCallee, syscallRetCallee]

def WriteContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "write" = some ⟨Fn.write.fn, π⟩ →
    Fn.write.code.Placed π img.code →
    writeEnv.Linked π img.code → writeEnv.HoldsCalls img π →
    SatisfiesCalls img "write" (writeSpec img.code)

def WriteReadyKept : Prop :=
  ∀ a, ExpiryKeeps fun k => WriteReady k a

theorem writeReadyKept : WriteReadyKept := by
  intro a k file timer state deadline time found target _ h
  obtain ⟨table, ht, hr⟩ := h.table
  exact ⟨⟨table, ht, writeTable_expiredKernel deadline time found target hr⟩, h.space,
    fun space hs range => accessOk_expiredKernel (h.access space hs range) _ _ _ _,
    allKvmReferenced_expiredKernel deadline time found target h.kvm⟩

example : Fn.write.code.relocs.map (·.sym) = ["__syscall_cp", "__syscall_ret"] := by decide

example : ErrorResult (-9) ∧ ErrorResult (-4095) ∧ ¬ErrorResult (-4096) ∧ ¬ErrorResult 0 ∧
    ¬ErrorResult 5 := by
  decide

example (slot : BitVec 64) : ((-(-9 : BitVec 64)).setWidth 32 = 9) ∧
    errnoWrites (-9) slot = [(slot, 4)] ∧ errnoWrites 5 slot = [] := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [errnoWrites] <;> decide

example : BitVec.signExtend 64 ((0xffffffffffffffff : BitVec 64).setWidth 32) = -1 ∧
    BitVec.signExtend 64 ((0x100000001 : BitVec 64).setWidth 32) = 1 := by decide

example (args : CFG.Values Value Reg.count) (m k' : KernelData) (depth : Nat) (t : Tid)
    (o : CFG.Output Value KernelData Reg.count)
    (h : memLoad o.store (errnoSlotOf args m) 32 ≠ 9) :
    ¬WrapperReturned args m depth (-9) k' t o := by
  rintro ⟨hr, -⟩
  simp only [show ErrorResult (-9 : BitVec 64) by decide, ↓reduceIte] at hr
  exact h (hr.2.trans (by decide))

example (args : CFG.Values Value Reg.count) (m k' : KernelData) (depth : Nat) (t : Tid)
    (o : CFG.Output Value KernelData Reg.count) (h : o.values[0] ≠ ⟨64, 5⟩) :
    ¬WrapperReturned args m depth 5 k' t o := by
  rintro ⟨hr, -⟩
  simp only [show ¬ErrorResult (5 : BitVec 64) by decide, ↓reduceIte] at hr
  exact h hr

example (code : CodeMap) (c : CFG.Values Value Reg.count × KernelData)
    (o : CFG.Output Value KernelData Reg.count) (s : KernelState) (d : Decision) :
    ¬(writeSpec code).post c o [] ∧ ¬(writeSpec code).post c o [(s, d), (s, d)] := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨t, s', d', value, k', -, h, -⟩ <;> simp at h

namespace Sanity

open LinuxUserProofs.VM.Sanity

def armedIoMap (page : Nat) : AddressSpace.Mapping :=
  { backing := some page, permissions := { read := true, write := true } }

def armedIoSpace : AddressSpace where
  regions := ((∅ : Std.TreeMap Nat AddressSpace.Region).insert 16
    { pageCount := 1, permissions := (armedIoMap 0).permissions }).insert 17
    { pageCount := 1, permissions := (armedIoMap 1).permissions }
  pages := ((∅ : Std.TreeMap Nat AddressSpace.Page).insert 16 { backing := some 0 }).insert 17
    { backing := some 1 }

def armedIoTable : FileTable :=
  { descriptors := (((∅ : Std.TreeMap Nat DescriptorEntry).insert 3 ⟨0, false⟩).insert 4
      ⟨1, false⟩).insert 5 ⟨2, false⟩,
    highWaterMark := 6 }

def armedIoFile : OpenFile := ⟨.file 1, 0, 0⟩

def armedIoTty : OpenFile := ⟨.tty 0, 0, 2⟩

def armedIoMeta (kind : FileKind) : FileMetadata :=
  { kind, fileSystemType := some .ext4, mode := 0o777, owner := 0, group := 0 }

def armedIoFiles : FileSystem where
  nextFile := 2
  metadata := .ofList [(0, armedIoMeta .directory), (1, armedIoMeta .regular)]
  contents := (∅ : Std.TreeMap FileId FileContents).insert 1 (.known 1 {})
  directories := (∅ : Std.TreeMap FileId Directory).insert 0
    { parent := 0, entries := (∅ : Std.TreeMap (List UInt8) DirectoryEntry).insert [97] (.known 1) }

def armedIoPage : BackingStore.PageBytes :=
  ((((BackingStore.PageBytes.zeros.set ⟨2, by decide⟩ 1).set ⟨0x201, by decide⟩ 0x10).set
    ⟨0x202, by decide⟩ 1).set ⟨0x208, by decide⟩ 1 |>.set ⟨0x301, by decide⟩ 0x10 |>.set
    ⟨0x302, by decide⟩ 0x40 |>.set ⟨0xff8, by decide⟩ 97)

def armedIoMem : KernelData where
  current := some ⟨2⟩
  tasks := (∅ : Std.TreeMap Tid Task compare).insert ⟨2⟩ { process := ⟨2⟩, phase := .user }
  processes := (∅ : Std.TreeMap ProcessId LinuxUser.Process compare).insert ⟨2⟩
    { limits := (∅ : ResourceLimits).insert 7 ⟨16, 16⟩ }
  fileTables := (∅ : Std.TreeMap FileTableId FileTable compare).insert ⟨0⟩ armedIoTable
  fsContexts := (∅ : Std.TreeMap FsContextId FsContext compare).insert ⟨0⟩ .empty
  spaces := (∅ : Std.TreeMap AddressSpaceId AddressSpace compare).insert ⟨0⟩ armedIoSpace
  fileSystem := armedIoFiles
  openFiles := { openFiles := (((∅ : Std.TreeMap OpenFileId OpenFile compare).insert 0
    armedTimer).insert 1 armedIoFile).insert 2 armedIoTty, nextOpenFile := 3 }
  ttys := (∅ : Std.TreeMap TtyId Tty compare).insert 0 {}
  hostFacts := { fileIdentitiesMapped := .known true, descriptorCeiling := .known 16 }
  backing := { nextPage := 2, pages := .ofList [(0, armedIoPage), (1, BackingStore.PageBytes.zeros)] }

def armedIoArgs (rdi rsi rdx : BitVec 64) : CFG.Values Value Reg.count := Vector.ofFn fun i =>
  ⟨64, match i.val with
  | 2 => rdx | 4 => 0x10300 | 6 => rsi | 7 => rdi | 53 => 0x10000 | _ => 0⟩

abbrev armedIoStore (store : BackingStore) : KernelData := { armedIoMem with backing := store }

theorem armedIo_noArmed : ¬NoArmedTimer armedIoMem :=
  fun h => h 0 armedTimer armedState armedDeadline (by decide +kernel) rfl rfl

theorem armedIo_callsReady : CallsReady armedIoMem where
  quiet := by
    intro u h
    refine ⟨?_, fun t task found => ?_⟩
    · have ht : armedIoMem.currentTask? = some { process := ⟨2⟩, phase := .user } := by
        decide +kernel
      obtain rfl := Option.some.inj (ht.symm.trans h)
      exact ⟨rfl, rfl, rfl, rfl⟩
    · change ((∅ : Std.TreeMap Tid Task compare).insert ⟨2⟩
        { process := ⟨2⟩, phase := .user }).get? t = some task at found
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found; rfl
      · simp at found
  kvm := ⟨fun id file h o => by
    change ((((∅ : Std.TreeMap OpenFileId OpenFile compare).insert 0 armedTimer).insert 1
      armedIoFile).insert 2 armedIoTty).get? id = some file at h
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at h
    split at h
    · cases h; intro e; cases e
    · split at h
      · cases h; intro e; cases e
      · split at h
        · cases h; simp [armedTimer]
        · simp at h, rfl⟩
  noHandler t a := by
    rintro ⟨u, p, sig, _, hp, hn, _⟩
    simp only [KernelData.process?, armedIoMem, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at hp
    split at hp
    · cases hp
      exact hn rfl
    · simp at hp

theorem armedIo_mapped {n : Nat} (lo : 65536 ≤ n) (hn : n < 69632) :
    (Memory.space armedIoMem).mappingAt? n = some (armedIoMap 0) := by
  change armedIoSpace.mapping? (n / 4096) = some (armedIoMap 0)
  rw [show n / 4096 = 16 by omega]
  decide +kernel

theorem armedIo_accessible {a : BitVec 64} {n : Nat} (lo : 65536 ≤ a.toNat)
    (h : a.toNat + n ≤ 69632) (mode : X86.Helpers.Memory_Access_Type)
    (ok : (armedIoMap 0).pagePermissions.allows (LinuxUser.Machine.Platform.access mode) = true) :
    Accessible mode armedIoMem a n :=
  fun _ _ => ⟨_, armedIo_mapped (by omega) (by omega), ok⟩

theorem armedIo_apart {a b : BitVec 64} {n k : Nat}
    (alo : 65536 ≤ a.toNat) (ha : a.toNat + n ≤ 69632)
    (blo : 65536 ≤ b.toNat) (hb : b.toNat + k ≤ 69632)
    (dis : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) : Apart armedIoMem a n b k := by
  intro i hi j hj c hc hd
  have h1 : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have x := Memory.location_offset_eq _ _ _ hc
  have y := Memory.location_offset_eq _ _ _ hd
  rw [h1] at x
  rw [h2] at y
  change c.2 = (a.toNat + i) % 4096 at x
  change c.2 = (b.toNat + j) % 4096 at y
  omega

def ArmedIoCode (code : CodeMap) : Prop :=
  ∀ x ∈ code, x.1.toNat < Memory.userLimit ∧ Memory.location armedIoSpace x.1.toNat = none

theorem armedIo_entry (code : CodeMap) (hcode : ArmedIoCode code) (rdi rsi rdx : BitVec 64)
    {depth : Nat} (hd : depth ≤ 0x80) : WrapperEntry code (armedIoArgs rdi rsi rdx) armedIoMem depth := by
  refine WrapperEntry.of_le ?_ hd
  have sp : (armedIoArgs rdi rsi rdx)[4].get 64 = 0x10300 := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  have fs : (armedIoArgs rdi rsi rdx)[53].get 64 = 0x10000 := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  have frame : wrapperFrame (armedIoArgs rdi rsi rdx) 0x80 = (0x10280, 0x80) := by
    simp only [wrapperFrame, sp]; rfl
  have herrno : errnoSlotOf (armedIoArgs rdi rsi rdx) armedIoMem = 0x10034 := by
    unfold errnoSlotOf; rw [fs]; decide +kernel
  have guard (a : BitVec 64) (n : Nat) : ∀ x ∈ code, Apart armedIoMem x.1 1 a n := by
    intro x hx i hi j hj c hloc
    obtain rfl : i = 0 := by omega
    change Memory.location armedIoSpace (x.1 + BitVec.ofNat 64 0).toNat = some c at hloc
    rw [show x.1 + BitVec.ofNat 64 0 = x.1 from BitVec.add_zero _, (hcode x hx).2] at hloc
    cases hloc
  refine ⟨armedIo_callsReady, fun x hx => (hcode x hx).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp]; exact ⟨by decide, armedIo_accessible (by decide) (by decide) _ rfl⟩
  · rw [sp]; decide +kernel
  · rw [frame]
    exact ⟨⟨by decide, armedIo_accessible (by decide) (by decide) _ rfl, guard _ _⟩,
      ⟨by decide, armedIo_accessible (by decide) (by decide) _ rfl⟩⟩
  · rw [frame]
    change Injective armedIoMem (fun a => 66176 ≤ a ∧ a < 66176 + 128 + 8)
    intro x y hx hy ne c hcx hcy
    have h1 := Memory.location_offset_eq _ _ _ hcx
    have h2 := Memory.location_offset_eq _ _ _ hcy
    change c.2 = x % 4096 at h1
    change c.2 = y % 4096 at h2
    omega
  · rw [fs]; exact ⟨by decide, armedIo_accessible (by decide) (by decide) _ rfl⟩
  · rw [fs, frame]; exact armedIo_apart (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  · rw [herrno]
    exact ⟨by decide, armedIo_accessible (by decide) (by decide) _ rfl, guard _ _⟩
  · rw [herrno, frame]
    exact armedIo_apart (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  · change Apart armedIoMem ((armedIoArgs rdi rsi rdx)[53].get 64) 8 (errnoSlotOf (armedIoArgs rdi rsi rdx) armedIoMem) 4
    rw [fs, herrno]
    exact armedIo_apart (by decide) (by decide) (by decide) (by decide) (.inl (by decide))

set_option maxRecDepth 65536 in
theorem armedIo_accessOk (store : BackingStore) (access : AddressSpace.Access) {a n p : Nat}
    (hn : 0 < n) (span : BackingStore.pagesSpanned a n = 1)
    (hm : armedIoSpace.mapping? (a / BackingStore.pageSize) = some (armedIoMap p))
    (hma : armedIoSpace.mappingAt? a = some (armedIoMap p))
    (hc : armedIoSpace.mappings.contains (a / BackingStore.pageSize) = true)
    (hp : (a / BackingStore.pageSize + 1) * BackingStore.pageSize ≥ a + n) :
    AccessOk (armedIoStore store) access a n := by
  by_cases full : armedIoSpace.accessiblePrefix store access a n = n
  · exact AccessOk.of_full (space := armedIoSpace) rfl full
  have reach : armedIoSpace.accessiblePrefix store access a n = 0 := by
    revert full
    unfold AddressSpace.accessiblePrefix
    simp only [show ¬(n = 0) by omega, ↓reduceIte, span, AddressSpace.accessiblePrefix.go, hm]
    split <;> omega
  intro t ht
  change some { process := ⟨2⟩, phase := .user } = some t at ht
  cases ht
  have hs : (armedIoStore store).space? ⟨0⟩ = some armedIoSpace := rfl
  refine ⟨?_, fun _ _ => .inr fun _ _ _ _ h => ?_⟩
  · unfold KernelData.pastEndStop?
    change _ = none
    simp [hs, reach, hma,
      KernelData.pastEndMayBeMapped, armedIoMap, AddressSpace.Mapping.pastEnd]
    intro _ _ _ h
    cases h
  · unfold StackGrowth.accessOutcome at h
    simp only [hs, reach] at h
    unfold StackGrowth.outcome at h
    simp only [hs, Nat.add_zero, hn, ↓reduceIte, hc] at h
    cases h

end Sanity

end LinuxUserProofs.Musl
