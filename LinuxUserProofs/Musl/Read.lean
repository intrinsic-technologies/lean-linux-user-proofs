import LinuxUserProofs.VM.Read
import LinuxUserProofs.VM.ReadFile
import LinuxUserProofs.Musl.Write
import LinuxUserProofs.Musl.Read.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.Read.Generated

def readDepth : Nat := 32

def readArguments (args : CFG.Values Value Reg.count) : RawArguments :=
  ⟨BitVec.signExtend 64 ((args[7].get 64).setWidth 32), args[6].get 64, args[2].get 64, 0, 0, 0⟩

def ReadCallReady (code : CodeMap) (k : KernelData) (a : RawArguments) : Prop :=
  ReadReady k a ∧ ∃ space, k.currentSpace? = some space ∧
    CodeApart k code space a.arg2.toNat a.arg3.toNat

def ReadPrefixAllocated (k : KernelData) (p n : Nat) : Prop :=
  ∀ space, k.currentSpace? = some space → ∀ store : BackingStore,
    store.nextPage = k.backing.nextPage → ∀ count ≤ (space.readPrefix store .write p n).bytes.length,
      space.accessiblePrefix store .write p count = count

theorem ReadPrefixAllocated.writable_of_le {k : KernelData} {p n l : Nat}
    (h : ReadPrefixAllocated k p n) (le : l ≤ n) : WritablePrefixAllocated k p l := by
  intro space found m _ within
  apply h space found k.backing rfl m
  rw [readPrefix_take space k.backing .write l n p le, List.length_take] at within
  exact Nat.le_trans within (Nat.min_le_right _ _)

theorem ReadPrefixAllocated.writable {k : KernelData} {p n : Nat} (h : ReadPrefixAllocated k p n) :
    WritablePrefixAllocated k p n :=
  h.writable_of_le (Nat.le_refl n)

theorem ReadPrefixAllocated.memStore {k : KernelData} {p n} (h : ReadPrefixAllocated k p n)
    (addr : BitVec 64) {width} (value : BitVec width) :
    ReadPrefixAllocated (memStore k addr value) p n := by
  intro space hs store same
  have next := nextPage_memStore k addr value
  obtain ⟨b, eq⟩ := memStore_kernel_eq k addr value
  rw [eq] at hs
  exact h space hs store (same.trans next)

theorem ReadPrefixAllocated.expiredKernel {k : KernelData} {p n} (h : ReadPrefixAllocated k p n)
    (file state deadline time) : ReadPrefixAllocated (expiredKernel k file state deadline time) p n :=
  fun space hs store same => h space hs store same

theorem readPrefixAllocated_zero (k : KernelData) (p : Nat) : ReadPrefixAllocated k p 0 := by
  intro space hs store same count le
  change count ≤ 0 at le
  obtain rfl : count = 0 := by omega
  rfl

structure ZeroReadReady (k : KernelData) (a : RawArguments) : Prop where
  zero : a.arg3 = 0
  table : ∃ table, k.currentFileTable? = some table ∧
    ∀ entry, table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry →
      ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧
        (file.readable?.isSome = true → ∃ tty terminal, file.target = .tty tty ∧
          k.tty? tty = some terminal ∧ TtyReadMode terminal false)
  space : ∃ sp, k.currentSpace? = some sp
  kvm : k.allKvmReferenced = true

theorem ZeroReadReady.expiryKeeps (a : RawArguments) : ExpiryKeeps (ZeroReadReady · a) := by
  intro k file timer state deadline time found target _ h
  obtain ⟨table, ht, entries⟩ := h.table
  refine ⟨h.zero, ⟨table, ht, ?_⟩, h.space, allKvmReferenced_expiredKernel deadline time found target h.kvm⟩
  intro entry he
  apply expiredKernel_openFile_ready deadline time found target _ _ (entries entry he)
  · intro f g eq hg
    exact (openFile_access_of_status eq).1.trans hg
  · rintro f ⟨tty, _, ht, _⟩
    exact Or.inr (Or.inl ⟨tty, ht⟩)

structure EmptyReadReady (k : KernelData) (a : RawArguments) : Prop where
  positive : a.arg3.toNat ≠ 0
  selected : ∃ file tty terminal, ReadTtyFile k a file tty ∧ k.tty? tty = some terminal ∧
    terminal.availableInput? = none ∧ TtyReadMode terminal true ∧ file.hasFlag OpenFlags.O_NONBLOCK = true
  space : ∃ sp, k.currentSpace? = some sp
  kvm : k.allKvmReferenced = true

theorem EmptyReadReady.expiryKeeps (a : RawArguments) : ExpiryKeeps (EmptyReadReady · a) := by
  intro k file timer state deadline time found target _ h
  obtain ⟨f, tty, term, ⟨tb, ent, selected, entry, opened, isTty, read⟩, present, empty, mode, flags⟩ :=
    h.selected
  have kept := expiredKernel_openFile_ready deadline time found target (id := ent.openFileId)
    (permit := fun _ => True) (P := fun g => g = f) (fun _ _ => trivial)
    (fun _ eq => .inr (.inl ⟨tty, eq ▸ isTty⟩)) ⟨f, opened, fun _ => rfl⟩
  obtain ⟨g, lookup, eq⟩ := kept
  obtain rfl := eq trivial
  exact ⟨h.positive, ⟨_, tty, term, ⟨tb, ent, selected, entry, lookup, isTty, read⟩,
    present, empty, mode, flags⟩, h.space, allKvmReferenced_expiredKernel deadline time found target h.kvm⟩

def ReadSourceSeparate (k : KernelData) (file : FileId) (position : Nat) (a : RawArguments) :
    Prop :=
  ∀ space, k.currentSpace? = some space →
    ∀ regular : ReadRegularContext k ⟨space, file, .regular, a.arg2.toNat, a.arg3.toNat, position⟩,
      regular.destinationFollowsSource = false

theorem ReadSourceSeparate.expiredKernel {k file position a} (h : ReadSourceSeparate k file position a)
    (timer state deadline time) :
    ReadSourceSeparate (expiredKernel k timer state deadline time) file position a := by
  intro sp hs regular
  exact h sp hs ⟨regular.size, regular.pages, rfl, regular.contentsPresent, _, rfl⟩

theorem ReadSourceSeparate.memStore {k file position a} (h : ReadSourceSeparate k file position a)
    (addr : BitVec 64) {width} (value : BitVec width) :
    ReadSourceSeparate (memStore k addr value) file position a := by
  obtain ⟨b, eq⟩ := memStore_kernel_eq k addr value
  rw [eq]
  intro sp hs regular
  exact h sp hs ⟨regular.size, regular.pages, rfl, regular.contentsPresent, _, rfl⟩

structure ReadFileReady (code : CodeMap) (k : KernelData) (a : RawArguments) : Prop where
  table : ∃ table, k.currentFileTable? = some table ∧
    ∀ entry, table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry →
      ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧
        (file.readable?.isSome = true → ∃ id metadata, file.target = .file id ∧
          k.fileSystem.metadata.get? id = some metadata ∧
          (metadata.kind = .directory ∨ (metadata.kind = .regular ∧
            reachesDevtmpfsFile metadata = false ∧ file.hasFlag OpenFlags.O_DIRECT = false ∧
            ∃ size pages,
              k.fileSystem.contents.get? id = some (.known size pages) ∧
              ReadSourceSeparate k id file.offset a)))
  space : ∃ space, k.currentSpace? = some space ∧
    NoFilePages space a.arg2.toNat a.arg3.toNat ∧ CodeApart k code space a.arg2.toNat a.arg3.toNat
  buffer : AddressSpace.isUserRange a.arg2.toNat a.arg3.toNat = true →
    AccessOk k .write a.arg2.toNat a.arg3.toNat
  kvm : NoKvm k

inductive ReadFileOutcome (k : KernelData) (a : RawArguments) : BitVec 64 → KernelData → Prop where
  | refused {table : FileTable} {entry : DescriptorEntry} {file : OpenFile} {id : FileId}
      {value : BitVec 64}
      (selected : k.currentFileTable? = some table)
      (entryFound : table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry)
      (fileFound : k.openFiles.openFiles.get? entry.openFileId = some file)
      (target : file.target = .file id) (readable : file.readable?.isSome = true)
      (errno : value = Errno.EFAULT.result ∨ value = Errno.EINVAL.result ∨
        value = Errno.EISDIR.result) :
      ReadFileOutcome k a value k
  | regular {table : FileTable} {value : BitVec 64} {k' : KernelData}
      (c : Read.FileTarget.Context k table) (regular : ReadRegularContext k c.toTransfer)
      (selected : k.currentFileTable? = some table) (spaceFound : k.currentSpace? = some c.space)
      (descriptor : c.descriptor = (a.arg1.setWidth 32).toNat)
      (buffer : c.buffer = a.arg2.toNat) (request : c.request = a.arg3.toNat)
      (choice : Read.FileTarget.Choice k c)
      (finished : (Read.effect k (.file c) choice).run ⟨k, [], [], some [], profileCpu⟩ =
        .ok (value, ⟨k', [], [], some [], profileCpu⟩)) :
      ReadFileOutcome k a value k'

theorem ReadFileOutcome.restart {k : KernelData} {a : RawArguments} {value : BitVec 64}
    {k' : KernelData} (h : ReadFileOutcome k a value k') : Errno.restartCode? value = none := by
  cases h with
  | refused _ _ _ _ _ errno => rcases errno with rfl | rfl | rfl <;> decide
  | regular c _ _ _ _ _ _ choice finished => exact read_regular_effect_restart k c choice finished

theorem ReadFileReady.expiryKeeps (code : CodeMap) (a : RawArguments) :
    ExpiryKeeps fun k => ReadFileReady code k a := by
  intro k file timer state deadline time found target _ h
  obtain ⟨table, ht, entries⟩ := h.table
  refine ⟨⟨table, ht, ?_⟩, h.space,
    fun range => accessOk_expiredKernel (h.buffer range) _ _ _ _,
    noKvm_expiredKernel h.kvm _ _ _ _⟩
  intro entry he
  obtain ⟨f, hf, ok⟩ := entries entry he
  apply expiredKernel_openFile_ready deadline time found target _ _ ⟨f, hf, ?_⟩
  · intro f g eq hg
    exact (openFile_access_of_status eq).1.trans hg
  · rintro f ⟨id, _, ht, _⟩
    exact Or.inl ⟨id, ht⟩
  · intro readable
    obtain ⟨id, md, targetFile, hmd, kind⟩ := ok readable
    refine ⟨id, md, targetFile, hmd, kind.imp_right ?_⟩
    rintro ⟨regular, fs, direct, size, pages, contents, sep⟩
    exact ⟨regular, fs, direct, size, pages, contents, sep.expiredKernel file state deadline time⟩

abbrev ReadSyscallReady (code : CodeMap) (k : KernelData) (a : RawArguments) : Prop :=
  ReadCallReady code k a ∨ (ZeroReadReady k a ∨ EmptyReadReady k a) ∨ ReadFileReady code k a

def readSpec (code : CodeMap) : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ WrapperEntry code args m readDepth ∧
    ReadyKeptApart (fun k => ReadSyscallReady code k (readArguments args)) m
      [wrapperFrame args readDepth] ∧
    Apart m (args[6].get 64) (args[2].get 64).toNat (wrapperFrame args readDepth).1
      (readDepth + 8) ∧
    Apart m (args[6].get 64) (args[2].get 64).toNat (args[53].get 64) 8 ∧
    ReadPrefixAllocated m (args[6].get 64).toNat (args[2].get 64).toNat
  post c o rs := ∃ t s d value k', c.2.current = some t ∧ rs = [(s, d)] ∧
    CallsKeptApart c.2 s.external t id [wrapperFrame c.1 readDepth] ∧
    WrapperCallBacking c.2 s.external (c.1[4].get 64) ∧
    CallReplied s d Syscalls.Files.Read.number (· = readArguments c.1) value k' ∧
    (ReadOutcome s.external (readArguments c.1) value k' ∨
      ReadFileOutcome s.external (readArguments c.1) value k') ∧
    WrapperReturnBacking k' (c.1[4].get 64) value (errnoSlotOf c.1 c.2) o.store.backing ∧
    WrapperReturned c.1 c.2 readDepth value k' t o

@[vm_env "read"]
def readEnv : VmEnvironmentFragment KernelData where
  deployment := some fun img _ => WrapperDeployed img
  callees := [syscallCpCallee, syscallRetCallee]

def ReadContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "read" = some ⟨Fn.read.fn, π⟩ →
    Fn.read.code.Placed π img.code →
    readEnv.Linked π img.code → readEnv.HoldsCalls img π →
    SatisfiesCalls img "read" (readSpec img.code)

def ReadCallReadyKept : Prop :=
  ∀ code a, ExpiryKeeps fun k => ReadCallReady code k a

theorem readCallReadyKept : ReadCallReadyKept := by
  intro code a k file timer state deadline time found target _ h
  obtain ⟨r, space, hs, apart⟩ := h
  obtain ⟨table, ht, entries⟩ := r.table
  refine ⟨⟨⟨table, ht, ?_⟩, r.space, r.count,
    allKvmReferenced_expiredKernel deadline time found target r.kvm⟩, space, hs, apart⟩
  intro entry he
  apply expiredKernel_openFile_ready deadline time found target _ _ (entries entry he)
  · intro f g eq hg
    exact (openFile_access_of_status eq).1.trans hg
  · rintro f ⟨tty, _, _, ht, _⟩
    exact Or.inr (Or.inl ⟨tty, ht⟩)

def ReadSyscallReadyKept : Prop :=
  ∀ code a, ExpiryKeeps fun k =>
    ReadSyscallReady code k a ∧ ReadPrefixAllocated k a.arg2.toNat a.arg3.toNat

theorem readSyscallReadyKept : ReadSyscallReadyKept := by
  intro code a k file timer state deadline time found target due h
  obtain ⟨ready, allocated⟩ := h
  refine ⟨?_, allocated.expiredKernel file state deadline time⟩
  rcases ready with r | (r | r) | r
  · exact .inl (readCallReadyKept code a k file timer state deadline time found target due r)
  · exact .inr (.inl (.inl (ZeroReadReady.expiryKeeps a k file timer state deadline time found target
      due r)))
  · exact .inr (.inl (.inr (EmptyReadReady.expiryKeeps a k file timer state deadline time found target due r)))
  · exact .inr (.inr (ReadFileReady.expiryKeeps code a k file timer state deadline time found target due r))

example : Fn.read.code.relocs.map (·.sym) = ["__syscall_cp", "__syscall_ret"] := by decide

example : Syscalls.Files.Read.number = 0 := rfl

end LinuxUserProofs.Musl
