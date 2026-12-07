import X86Proofs.VM.CallSite
import LinuxUserProofs.Musl.Write
import LinuxUserProofs.Musl.Fcntl
import LinuxUserProofs.VM.OpenFresh
import LinuxUserProofs.Musl.Open.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.Open.Generated

def openFlags (args : CFG.Values Value Reg.count) : BitVec 32 := (args[6].get 64).setWidth 32

def openMode (flags : BitVec 32) (rdx : BitVec 64) : BitVec 64 :=
  if flags &&& 0x40 ≠ 0 ∨ flags &&& 0x410000 = 0x410000 then (rdx.setWidth 32).setWidth 64
  else 0

theorem openMode_eq (flags : BitVec 32) (rdx : BitVec 64) :
    openMode flags rdx =
      if flags &&& OpenFlags.O_CREAT ≠ 0 ∨
          flags &&& (OpenFlags.__O_TMPFILE ||| OpenFlags.O_DIRECTORY) =
            OpenFlags.__O_TMPFILE ||| OpenFlags.O_DIRECTORY then
        (rdx.setWidth 32).setWidth 64
      else 0 := rfl

def openArguments (args : CFG.Values Value Reg.count) : RawArguments :=
  ⟨args[7].get 64, BitVec.signExtend 64 (openFlags args ||| OpenFlags.O_LARGEFILE),
    openMode (openFlags args) (args[2].get 64), 0, 0, 0⟩

def openResult (value : BitVec 64) : BitVec 64 := BitVec.signExtend 64 (value.setWidth 32)

def OpenSetsCloexec (flags : BitVec 32) (value : BitVec 64) : Prop :=
  flags &&& OpenFlags.O_CLOEXEC ≠ 0 ∧ (value.setWidth 32).msb = false

instance (flags : BitVec 32) (value : BitVec 64) : Decidable (OpenSetsCloexec flags value) :=
  inferInstanceAs (Decidable (_ ∧ _))

def SetCloexecArguments (value : BitVec 64) (a : RawArguments) : Prop :=
  a.arg1 = openResult value ∧ a.arg2 = Fcntl.Arguments.F_SETFD.setWidth 64 ∧
    a.arg3 = Fcntl.Arguments.FD_CLOEXEC.setWidth 64

def openDepth : Nat := 0x80

def OpenNoGap (k : KernelData) (resources : Open.Resources) (request : Open.Request) : Prop :=
  (∀ reason, Open.prepare k resources request ≠ .gap reason) ∧
    (∀ path, Open.prepare k resources request = .ready path →
      ∀ reason, Open.lookup k resources request path ≠ .gap reason) ∧
    (∀ path, Open.prepare k resources request = .ready path → ∀ file metadata,
      Open.lookup k resources request path = .existing file metadata →
      ∀ reason, Open.openTarget k request file metadata ≠ .error reason) ∧
    OpenTruncationNoGap k resources request ∧ OpenInterpreterNoGap k request

def OpenPathAccess (k : KernelData) (space : AddressSpace) (request : Open.Request) : Prop :=
  request.flagsValid = true → request.hasUnmodeledFlags = false →
    let address := request.pathAddress
    let bytes := (space.readPrefix k.backing .read address pathMax).bytes
    match bytes.idxOf? 0 with
    | none => AccessOk k .read address (min pathMax (bytes.length + 1))
    | some nul =>
      let word := 8 * (nul / 8 + 1)
      word ≤ pathMax → AccessOk k .read address word

theorem OpenPathAccess.of_full_word {k : KernelData} {space : AddressSpace} {req : Open.Request}
    {n : Nat} (selected : k.currentSpace? = some space)
    (nul : (space.readPrefix k.backing .read req.pathAddress pathMax).bytes.idxOf? 0 = some n)
    (full : space.accessiblePrefix k.backing .read req.pathAddress (8 * (n / 8 + 1)) =
      8 * (n / 8 + 1)) : OpenPathAccess k space req := by
  intro _ _
  dsimp only
  rw [nul]
  exact fun _ => AccessOk.of_full selected full

def OpenNoKvm (k : KernelData) (resources : Open.Resources) (request : Open.Request) : Prop :=
  ∀ path, Open.prepare k resources request = .ready path → ∀ file metadata,
    Open.lookup k resources request path = .existing file metadata → ∀ target k',
      Open.openTarget k request file metadata = .ok (target, k') → ∀ o, target ≠ .driver (.kvm o)

def OpenAllocationReady (k : KernelData) (resources : Open.Resources) (request : Open.Request) :
    Prop :=
  ∀ path, Open.prepare k resources request = .ready path →
    ∀ parent name metadata, Open.lookup k resources request path = .creatable parent name metadata →
      k.fileSystem.fileIdInUse k.fileSystem.nextFile = false

def OpenCloexecDescriptor (_flags : BitVec 32) (table : FileTable) (limit : Nat) : Prop :=
  ∀ r : DescriptorReservation table limit 0, r.descriptor < 2 ^ 31

theorem OpenCloexecDescriptor.of_limit {flags : BitVec 32} (resources : Open.Resources)
    (bound : resources.descriptorLimit ≤ 2 ^ 31) :
    OpenCloexecDescriptor flags resources.fileTable resources.descriptorLimit :=
  fun reservation => VM.open_descriptor_bound resources _ rfl bound reservation

def OpenReady (k : KernelData) (a : RawArguments) : Prop :=
  ∃ task process limit space table fs, k.currentTask? = some task ∧
    k.currentProcess? = some process ∧ (Open.nofileLimit process).toOption = some limit ∧
    k.currentSpace? = some space ∧ k.currentFileTable? = some table ∧
    k.currentFsContext? = some fs ∧ OpenCloexecDescriptor (a.arg2.setWidth 32) table limit ∧
    (let resources : Open.Resources :=
       ⟨space, table, fs, task.credentials, task.fileTable, limit, k.descriptorCeilingNat⟩
     let request := Open.Arguments.toRequest (Open.Arguments.decode a)
     OpenPathAccess k space request ∧ OpenAllocationReady k resources request ∧
       OpenNoGap k resources request ∧
       OpenTruncateTargets k resources request (fun f _ => TruncateKeepsSpaces k f) ∧ OpenNoKvm k resources request)

def openLegacySpec (code : CodeMap) : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ RegsWide [3] args ∧ WrapperEntry code args m openDepth ∧
    ReadyKeptApart (fun k => OpenReady k (openArguments args)) m [wrapperFrame args openDepth]
  post c o rs := ∃ t s d value k', c.2.current = some t ∧
    CallsKeptApart c.2 s.external t id [wrapperFrame c.1 openDepth] ∧
    CallReplied s d Syscalls.Files.Open.number (· = openArguments c.1) value k' ∧
    ((OpenSetsCloexec (openFlags c.1) value ∧ ∃ s₂ d₂ value₂ k₂, rs = [(s, d), (s₂, d₂)] ∧
        CallsKeptApart k' s₂.external t id [] ∧
        CallReplied s₂ d₂ Syscalls.Files.Fcntl.number (SetCloexecArguments value) value₂ k₂ ∧
        WrapperReturned c.1 c.2 openDepth (openResult value) k₂ t o) ∨
      (¬OpenSetsCloexec (openFlags c.1) value ∧ rs = [(s, d)] ∧
        WrapperReturned c.1 c.2 openDepth (openResult value) k' t o))

def openSpec (code : CodeMap) : VM.CallsSpec :=
  (openLegacySpec code).withReturnStore fun c k => UnmappedKept c.2 k

@[vm_env "open"]
def openEnv : VmEnvironmentFragment KernelData where
  deployment := some fun img _ => WrapperDeployed img
  callees := [syscallCpCallee, syscallRetCallee]

def OpenContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "open" = some ⟨Fn.open_.fn, π⟩ →
    Fn.open_.code.Placed π img.code →
    openEnv.Linked π img.code → openEnv.HoldsCalls img π →
    SatisfiesCalls img "open" (openSpec img.code)

def OpenReadyKept : Prop :=
  ∀ a, ExpiryKeeps fun k => OpenReady k a

theorem openTarget_kept {k k' : KernelData} {file : FileId} {md : FileMetadata}
    {request : Open.Request} {opened : OpenTarget} (h : Open.openTarget k request file md = .ok (opened,k')) :
    k' = k ∧ ∀ offset status, isArmed ⟨opened,offset,status⟩ = false := by
  cases path : request.pathOnly
  case true => simp only [Open.openTarget, path, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨rfl, fun _ _ => rfl⟩
  cases hm : md.kind <;> simp only [Open.openTarget, path, Bool.false_eq_true, ↓reduceIte, hm] at h <;> try (cases h; exact ⟨rfl, fun _ _ => rfl⟩)
  rename_i device
  cases device with
  | unknown => cases h
  | known kind n =>
    simp only [KernelData.openDevice] at h
    cases hd : Driver.registered? k.hostFacts.nsmMinor (.known kind n) with
    | none => rw [hd] at h; cases h
    | some dr =>
      rw [hd] at h
      cases dr with
      | null | nsm => cases h; exact ⟨rfl, fun _ _ => rfl⟩
      | kvm =>
        simp only [Driver.open] at h
        split at h <;> cases h
        exact ⟨rfl, fun _ _ => rfl⟩

theorem openTarget_mapKernel (k : KernelData) (update : KernelData → KernelData)
    (host : (update k).hostFacts.kvm = k.hostFacts.kvm)
    (minor : (update k).hostFacts.nsmMinor = k.hostFacts.nsmMinor)
    (request : Open.Request) (id : FileId) (metadata : FileMetadata) :
    Open.openTarget (update k) request id metadata =
      (Open.openTarget k request id metadata).map (fun (target, k') => (target, update k')) := by
  cases path : request.pathOnly
  case true => simp only [Open.openTarget, path, ↓reduceIte]; rfl
  cases hm : metadata.kind <;> simp only [Open.openTarget, path, Bool.false_eq_true, ↓reduceIte, hm] <;> try rfl
  rename_i device
  cases device with
  | unknown => rfl
  | known kind number =>
    simp only [KernelData.openDevice, minor]
    cases driver : Driver.registered? k.hostFacts.nsmMinor (.known kind number) with
    | none => rfl
    | some d =>
      cases d with
      | null | nsm => rfl
      | kvm =>
        simp only [Driver.open, host]
        split <;> rfl

theorem openTarget_setTask (k : KernelData) (t : Tid) (task : Task)
    (request : Open.Request) (id : FileId) (metadata : FileMetadata) :
    Open.openTarget (k.setTask t task) request id metadata =
      (Open.openTarget k request id metadata).map (fun (target, k') =>
        (target, k'.setTask t task)) :=
  openTarget_mapKernel k (·.setTask t task) rfl rfl request id metadata

private theorem openTarget_expiredKernel (k : KernelData) (file state deadline time)
    (request : Open.Request) (id : FileId) (metadata : FileMetadata) :
    Open.openTarget (expiredKernel k file state deadline time) request id metadata =
      (Open.openTarget k request id metadata).map (fun (target, k') =>
        (target, expiredKernel k' file state deadline time)) :=
  openTarget_mapKernel k (expiredKernel · file state deadline time) rfl rfl request id metadata

theorem openReadyKept : OpenReadyKept := by
  intro a k file timer state deadline time _ _ _ h
  let u := expiredKernel k file state deadline time
  obtain ⟨task, proc, lim, space, table, fs, ht, hp, hl, hs, htab, hfs, fdBound, path, alloc, gap, frame, nokvm⟩ := h
  refine ⟨task, proc, lim, space, table, fs, ht, hp, hl, hs, htab, hfs, fdBound, ?_, ?_, ?_, frame, ?_⟩
  · intro valid modeled
    specialize path valid modeled
    dsimp only at path ⊢
    split at path <;> rename_i he <;> rw [show u.backing = k.backing from rfl] <;>
      simp only [he] <;> exact path
  · exact alloc
  · refine ⟨gap.1, gap.2.1, ?_, gap.2.2.2⟩
    intro p prep id metadata lookup reason
    rw [openTarget_expiredKernel]
    have ok := gap.2.2.1 p prep id metadata lookup
    cases ho : Open.openTarget k (Open.Arguments.decode a).toRequest id metadata with
    | ok => simp [Except.map]
    | error e => exact (ok e ho).elim
  · intro p prep id metadata lookup target k' opened o
    rw [openTarget_expiredKernel] at opened
    cases ho : Open.openTarget k (Open.Arguments.decode a).toRequest id metadata with
    | error => simp [ho, Except.map] at opened
    | ok pair =>
      obtain ⟨target₀, k₀⟩ := pair
      simp only [ho, Except.map, Except.ok.injEq, Prod.mk.injEq] at opened
      exact opened.1 ▸ nokvm p prep id metadata lookup target₀ k₀ ho o

example : Fn.open_.code.relocs.map (·.sym) = ["__syscall_cp", "__syscall_ret"] := by decide

example : OpenFlags.O_CREAT = 0x40 ∧ OpenFlags.O_LARGEFILE = 0x8000 ∧
    OpenFlags.O_CLOEXEC = 0x80000 ∧ OpenFlags.__O_TMPFILE ||| OpenFlags.O_DIRECTORY = 0x410000 ∧
    Fcntl.Arguments.F_SETFD = 2 ∧ Fcntl.Arguments.FD_CLOEXEC = 1 := by decide

example (a : RawArguments) :
    SetCloexecArguments 3 a ↔ a.arg1 = 3 ∧ a.arg2 = 2 ∧ a.arg3 = 1 := by
  simp only [SetCloexecArguments, show openResult 3 = 3 by decide,
    show Fcntl.Arguments.F_SETFD.setWidth 64 = (2 : BitVec 64) by decide,
    show Fcntl.Arguments.FD_CLOEXEC.setWidth 64 = (1 : BitVec 64) by decide]

example : openMode 0 0x1a4 = 0 ∧ openMode 0x41 0xffffffff000001a4 = 0x1a4 ∧
    openMode 0x410000 0x180 = 0x180 ∧ openMode 0x10000 0x180 = 0 := by decide

example : OpenSetsCloexec 0x80000 3 ∧ ¬OpenSetsCloexec 0x80000 (-2) ∧ ¬OpenSetsCloexec 0 3 := by
  decide

example : openResult 3 = 3 ∧ ErrorResult (openResult (-2)) := by decide

example (code : CodeMap) (c : CFG.Values Value Reg.count × KernelData)
    (o : CFG.Output Value KernelData Reg.count) (s : KernelState) (d : Decision)
    (hset : ∀ value k', CallReplied s d Syscalls.Files.Open.number (· = openArguments c.1) value k' →
      OpenSetsCloexec (openFlags c.1) value) :
    ¬(openSpec code).post c o [(s, d)] := by
  rintro ⟨⟨t, s', d', value, k', -, -, hcall, ⟨-, s₂, d₂, v₂, k₂, hrs, -⟩ | ⟨hn, hrs, -⟩⟩, -⟩
  · simp at hrs
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hrs
    obtain ⟨rfl, rfl⟩ := hrs
    exact hn (hset value k' hcall)

namespace Sanity

open LinuxUserProofs.VM.Sanity

def armedIoOpenArgs : CFG.Values Value Reg.count := armedIoArgs 0x10ff8 0 0o600

private def armedIoResources : Open.Resources :=
  ⟨armedIoSpace, armedIoTable, .empty, ({ process := ⟨2⟩, phase := .user } : Task).credentials, ⟨0⟩,
    16, some 16⟩

private def armedIoOpenRegs (truncate : Bool) :=
  armedIoArgs 0x10ff8 (if truncate then (OpenFlags.O_RDWR ||| OpenFlags.O_TRUNC).setWidth 64 else 0) 0o600

private def armedIoRequest (truncate : Bool) :=
  (Open.Arguments.decode (openArguments (armedIoOpenRegs truncate))).toRequest

set_option maxRecDepth 8192 in
private theorem armedIo_lookup (truncate : Bool) (store : BackingStore) :
    Open.lookup (armedIoStore store) armedIoResources (armedIoRequest truncate) [97] =
      .existing 1 (armedIoMeta .regular) := by
  change Open.lookup armedIoMem armedIoResources (armedIoRequest truncate) [97] = _
  have start : PathInit.lookupStart armedIoMem armedIoTable .empty (armedIoRequest truncate).dirfd [97] =
      .directory 0 := by cases truncate <;> rfl
  have resolved : armedIoFiles.resolveFrom 0 armedIoResources.credentials [97]
      (armedIoRequest truncate).finalComponentPolicy = .found 1 (armedIoMeta .regular) := by
    cases truncate <;> change armedIoFiles.resolveFrom 0 _ [97] .follow = _
    all_goals cbv
  simp only [Open.lookup, show armedIoResources.fileTable = armedIoTable from rfl,
    show armedIoResources.fsContext = .empty from rfl, start,
    show armedIoMem.hostFacts.fileIdentitiesMapped = .known true from rfl,
    show armedIoMem.fileSystem = armedIoFiles from rfl, resolved]
  cases truncate <;> rfl

private theorem copiesPath_of (space : AddressSpace) (store : BackingStore)
    (h₀ : space.readByte? store .read 69624 = some 97)
    (h₁ : space.readByte? store .read 69625 = some 0) :
    copyString space store 69624 pathMax = .copied [97] := by
  unfold copyString
  conv => lhs; whnf
  rw [show 69624 + 0 = 69624 from rfl, h₀]
  conv => lhs; whnf
  rw [show 69624 + (0 + 1) = 69625 from rfl, h₁]
  rfl

private theorem armedIo_copiesPath (store : BackingStore) (h₀ : store.read 0 4088 = 97)
    (h₁ : store.read 0 4089 = 0) :
    copyString armedIoSpace store 69624 pathMax = .copied [97] := by
  refine copiesPath_of _ _ ?_ ?_
  · change some (store.read 0 4088) = _
    rw [h₀]
  · change some (store.read 0 4089) = _
    rw [h₁]

set_option maxRecDepth 8192 in
private theorem armedIo_copied (truncate : Bool) (store : BackingStore) (h₀ : store.read 0 4088 = 97)
    (h₁ : store.read 0 4089 = 0) :
    Open.prepare (armedIoStore store) armedIoResources (armedIoRequest truncate) = .ready [97] := by
  have c := armedIo_copiesPath store h₀ h₁
  have addr : (armedIoRequest truncate).pathAddress = 69624 := by cases truncate <;> rfl
  unfold Open.prepare copyPath
  rw [show armedIoResources.space = armedIoSpace from rfl, addr,
    show (armedIoStore store).backing = store from rfl, c]
  cases truncate <;> rfl

private theorem armedIo_pathPrefix (pages : Std.TreeMap BackingStore.PageId BackingStore.PageBytes)
    (n : Nat) : armedIoSpace.accessiblePrefix ⟨pages, n⟩ .read 69624 8 = if n = 0 then 0 else 8 := by
  have hm : armedIoSpace.mapping? 16 = some (armedIoMap 0) := by decide +kernel
  have hp : BackingStore.pagesSpanned 69624 8 = 1 := rfl
  unfold AddressSpace.accessiblePrefix
  rw [hp]
  cases n <;>
    simp [AddressSpace.accessiblePrefix.go, hm, BackingStore.allocated, armedIoMap,
      AddressSpace.Mapping.kernelAllows, BackingStore.pageSize, AddressSpace.Mapping.present,
      AddressSpace.Permissions.allows]

private theorem armedIo_pathWord (store : BackingStore) :
    AccessOk (armedIoStore store) .read 69624 8 := by
  obtain ⟨pages, n⟩ := store
  have reach := armedIo_pathPrefix pages n
  cases n with
  | zero =>
    exact armedIo_accessOk ⟨pages, 0⟩ .read (p := 0) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | succ n =>
    exact AccessOk.of_full (space := armedIoSpace) rfl (by simpa using reach)

private theorem armedIo_openReady (truncate : Bool) (store : BackingStore) (h₀ : store.read 0 4088 = 97)
    (h₁ : store.read 0 4089 = 0) : OpenReady (armedIoStore store) (openArguments (armedIoOpenRegs truncate)) := by
  refine ⟨{ process := ⟨2⟩, phase := .user }, { limits := (∅ : ResourceLimits).insert 7 ⟨16, 16⟩ },
    16, armedIoSpace, armedIoTable, .empty, rfl, rfl, rfl, rfl, rfl, rfl,
    OpenCloexecDescriptor.of_limit armedIoResources (by decide), ?_⟩
  intro r q
  have er : r = armedIoResources := rfl
  have eq : q = armedIoRequest truncate := rfl
  rw [er, eq]
  have prep := armedIo_copied truncate store h₀ h₁
  have found := armedIo_lookup truncate store
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    have addr : (armedIoRequest truncate).pathAddress = 69624 := by cases truncate <;> rfl
    have nul : (armedIoSpace.readPrefix store .read 69624 pathMax).bytes.idxOf? 0 = some 1 := by
      change (store.read 0 4088 :: store.read 0 4089 :: _).idxOf? 0 = some 1
      rw [h₀, h₁]; rfl
    simp only [addr, nul]
    exact fun _ => armedIo_pathWord store
  · intro p hp parent name metadata created
    rw [prep] at hp
    cases hp
    rw [found] at created
    contradiction
  · refine ⟨fun reason h => ?_, fun path hp reason h => ?_, fun path hp id md he reason h => ?_, ?_⟩
    · rw [prep] at h; contradiction
    · rw [prep] at hp; cases hp
      rw [found] at h; contradiction
    · rw [prep] at hp; cases hp
      rw [found] at he; cases he
      cases truncate <;> cases h
    · refine ⟨fun path hp id md he _ _ _ => ?_, fun file => ?_⟩
      · rw [prep] at hp; cases hp
        rw [found] at he; cases he
        rfl
      · have unmapped : ∀ f, armedIoMem.interpreterMapped f = false := by
          intro f
          rfl
        exact OpenInterpreterNoGap.of_none unmapped file
  · intro path hp id md he _ _
    rw [prep] at hp; cases hp
    rw [found] at he; cases he
    apply truncateKeepsSpaces_of_unmapped
    change NoResidentFileMapping armedIoMem 1
    unfold NoResidentFileMapping
    decide +kernel
  · intro path hp id md he tg k ho obj
    rw [prep] at hp; cases hp
    rw [found] at he; cases he
    cases truncate <;> cases ho <;> intro h <;> cases h

private theorem open_pre_fixture (truncate : Bool) (code : CodeMap) (hcode : ArmedIoCode code) :
    (openSpec code).pre (armedIoOpenRegs truncate, armedIoMem) (armedIoOpenRegs truncate) armedIoMem := by
  have sp : (armedIoOpenRegs truncate)[4].get 64 = 0x10300 := by
    simp only [armedIoOpenRegs, armedIoArgs, Vector.getElem_ofFn]; rfl
  have frame : wrapperFrame (armedIoOpenRegs truncate) openDepth = (0x10280, 0x80) := by
    simp only [wrapperFrame, sp, openDepth]; rfl
  refine ⟨rfl, rfl, ?_, armedIo_entry code hcode _ _ _ (by decide), fun k hk => ?_⟩
  · cases truncate <;> unfold RegsWide <;> decide
  obtain ⟨⟨store, rfl⟩, words⟩ := hk
  have w := words 0x10ff8 (by decide) (by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    rw [frame]
    exact armedIo_apart (by decide) (by decide) (by decide) (by decide) (.inr (by decide)))
  have byte (i : Nat) (hi : i < 8) := memByte_of_memLoad_eq w i (by omega)
  refine armedIo_openReady truncate store ?_ ?_
  · have e := byte 0 (by decide)
    rw [memByte_kernel _ _ (by decide), memByte_kernel _ _ (by decide)] at e
    exact e.trans (by decide +kernel)
  · have e := byte 1 (by decide)
    rw [memByte_kernel _ _ (by decide), memByte_kernel _ _ (by decide)] at e
    exact e.trans (by decide +kernel)

theorem open_pre_armed (code : CodeMap) (hcode : ArmedIoCode code) :
    (openSpec code).pre (armedIoOpenArgs, armedIoMem) armedIoOpenArgs armedIoMem ∧
      ¬NoArmedTimer armedIoMem :=
  ⟨open_pre_fixture false code hcode, armedIo_noArmed⟩

theorem open_pre_armed_truncate (code : CodeMap) (hcode : ArmedIoCode code) :
    let args := armedIoArgs 0x10ff8 ((OpenFlags.O_RDWR ||| OpenFlags.O_TRUNC).setWidth 64) 0o600
    (openSpec code).pre (args, armedIoMem) args armedIoMem :=
  open_pre_fixture true code hcode

def armedIoNoFsContext : KernelData := { armedIoMem with fsContexts := ∅ }

theorem open_pre_rejects_no_fs_context (code : CodeMap) :
    ¬(openSpec code).pre (armedIoOpenArgs, armedIoNoFsContext) armedIoOpenArgs armedIoNoFsContext := by
  rintro ⟨-, -, -, -, ready⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfs, _⟩ := ready _ (KeptApart.refl _ _)
  change (none : Option FsContext) = _ at hfs
  cases hfs

end Sanity

end LinuxUserProofs.Musl
