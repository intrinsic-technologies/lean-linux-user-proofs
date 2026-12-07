import LinuxUserProofs.VM.Write
import LinuxUserProofs.VM.SyscallCommon

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM
open X86.UserProcess (CodeMap)
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs.Syscall

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}
  {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

def ttyWriteBytes (k : KernelData) (space : AddressSpace) (buffer request : Nat) : List UInt8 :=
  (space.readPrefix k.backing .read buffer
    (ttyWriteCount request (space.readPrefix k.backing .read buffer request).bytes.length)).bytes

def ttyWriteWindow (k : KernelData) (space : AddressSpace) (buffer request : Nat) : Nat :=
  min (min request maxRwCount) ((space.readPrefix k.backing .read buffer request).bytes.length + 1)

def ttyWriteBound (k : KernelData) (space : AddressSpace) (buffer request : Nat) : Nat :=
  ttyWriteCount request (space.readPrefix k.backing .read buffer request).bytes.length

inductive TtyWriteOutcome (k : KernelData) (space : AddressSpace) (args : RawArguments)
    (tty : TtyId) : BitVec 64 → KernelData → Prop where
  | outside (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = false) :
      TtyWriteOutcome k space args tty Errno.EFAULT.result k
  | noMemory (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
      (nonempty : args.arg3.toNat ≠ 0) :
      TtyWriteOutcome k space args tty Errno.ENOMEM.result k
  | unreadable (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
      (nonempty : args.arg3.toNat ≠ 0)
      (none : ttyWriteBound k space args.arg2.toNat args.arg3.toNat = 0) :
      TtyWriteOutcome k space args tty Errno.EFAULT.result k
  | written (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
      (some : ¬(args.arg3.toNat ≠ 0 ∧ ttyWriteBound k space args.arg2.toNat args.arg3.toNat = 0)) :
      TtyWriteOutcome k space args tty
        (BitVec.ofNat 64 (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat).length)
        (writeKernel k tty (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat)
          (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat).length)

def WritableDescriptor (k : KernelData) (args : RawArguments) : Prop :=
  ∃ table entry file, k.currentFileTable? = some table ∧
    table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.writable?.isSome = true

inductive WriteOutcome (k : KernelData) (args : RawArguments) : BitVec 64 → KernelData → Prop where
  | badf (h : ¬WritableDescriptor k args) : WriteOutcome k args Errno.EBADF.result k
  | tty {tty : TtyId} {space : AddressSpace} {value : BitVec 64} {k' : KernelData}
      (file : ∃ table entry file, k.currentFileTable? = some table ∧
        table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
        k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.target = .tty tty ∧
        file.writable?.isSome = true)
      (selected : k.currentSpace? = some space) (h : TtyWriteOutcome k space args tty value k') :
      WriteOutcome k args value k'

theorem ttyWriteBytes_of_full {k : KernelData} {space : AddressSpace} {buffer : Nat}
    {bytes : List UInt8} (full : (space.readPrefix k.backing .read buffer bytes.length).bytes = bytes)
    (cap : bytes.length ≤ maxRwCount) :
    ttyWriteBound k space buffer bytes.length = bytes.length ∧
      ttyWriteBytes k space buffer bytes.length = bytes := by
  have hcount : ttyWriteCount bytes.length bytes.length = bytes.length := by
    simp [ttyWriteCount, Nat.min_eq_left cap]
  have hbound : ttyWriteBound k space buffer bytes.length = bytes.length := by
    unfold ttyWriteBound; rw [full, hcount]
  refine ⟨hbound, ?_⟩
  unfold ttyWriteBytes
  rw [full, hcount, full]

theorem TtyWriteOutcome.of_full {k : KernelData} {space : AddressSpace} {args : RawArguments}
    {tty : TtyId} {bytes : List UInt8} {value : BitVec 64} {k' : KernelData}
    (h : TtyWriteOutcome k space args tty value k')
    (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (full : (space.readPrefix k.backing .read args.arg2.toNat args.arg3.toNat).bytes = bytes)
    (length : bytes.length = args.arg3.toNat) (cap : args.arg3.toNat ≤ maxRwCount) :
    (value = BitVec.ofNat 64 bytes.length ∧ k' = writeKernel k tty bytes bytes.length) ∨
      (args.arg3.toNat ≠ 0 ∧ value = Errno.ENOMEM.result ∧ k' = k) := by
  rw [← length] at full cap
  obtain ⟨hbound, hbytes⟩ := ttyWriteBytes_of_full full cap
  cases h with
  | outside hr => rw [range] at hr; cases hr
  | noMemory _ nonempty => exact Or.inr ⟨nonempty, rfl, rfl⟩
  | unreadable _ nonempty none =>
    rw [← length, hbound] at none
    rw [← length] at nonempty
    exact absurd none nonempty
  | written _ _ =>
    left
    rw [← length, hbytes]
    exact ⟨rfl, rfl⟩

theorem WriteOutcome.kept {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (h : WriteOutcome k args value k') :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.spaces = k.spaces ∧
      k'.backing = k.backing := by
  cases h with
  | badf => exact ⟨rfl, rfl, rfl, rfl⟩
  | tty _ _ h =>
    cases h with
    | outside | noMemory | unreadable => exact ⟨rfl, rfl, rfl, rfl⟩
    | written => exact writeKernel_kept _ _ _ _

theorem WriteOutcome.memory {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} {code : CodeMap} (h : WriteOutcome k args value k') :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.spaces = k.spaces ∧ CodeKept k k' code := by
  obtain ⟨h1, h2, h3, h4⟩ := h.kept
  exact ⟨h1, h2, h3, .of_backing h4⟩

theorem WriteOutcome.processes {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (h : WriteOutcome k args value k') : k'.processes = k.processes := by
  cases h with
  | badf => rfl
  | tty _ _ h => cases h <;> rfl

theorem WriteOutcome.of_not_writable {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (h : WriteOutcome k args value k') (hw : ¬WritableDescriptor k args) :
    value = Errno.EBADF.result ∧ k' = k := by
  cases h with
  | badf => exact ⟨rfl, rfl⟩
  | tty file =>
    obtain ⟨table, entry, f, ht, he, hf, -, hwr⟩ := file
    exact absurd ⟨table, entry, f, ht, he, hf, hwr⟩ hw

theorem ttyWriteBytes_length (k : KernelData) (space : AddressSpace) (buffer request : Nat) :
    (ttyWriteBytes k space buffer request).length ≤ min request maxRwCount := by
  unfold ttyWriteBytes
  refine Nat.le_trans (readPrefix_length _ _ _ _ _) ?_
  unfold ttyWriteCount
  dsimp only
  split
  · exact Nat.le_refl _
  · rename_i hlt
    have := Nat.div_mul_le_self
      (space.readPrefix k.backing .read buffer request).bytes.length ttyWriteChunk
    omega

theorem WriteOutcome.restart {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (h : WriteOutcome k args value k') :
    Errno.restartCode? value = none := by
  cases h with
  | badf => decide
  | tty _ _ h =>
    cases h with
    | outside | unreadable => decide
    | noMemory => decide
    | written =>
      exact restartCode?_ofNat
        (Nat.le_trans (ttyWriteBytes_length _ _ _ _) (Nat.min_le_right _ _))

theorem WriteOutcome.possible {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (h : WriteOutcome k args value k') :
    (-4095 ≤ value.toInt ∧ value.toInt < 0) ∨
      (0 ≤ value.toInt ∧ value.toInt ≤ min args.arg3.toNat maxRwCount) := by
  cases h with
  | badf => left; decide
  | @tty tty space _ _ _ _ h =>
    cases h with
    | outside => left; decide
    | noMemory => left; decide
    | unreadable => left; decide
    | written =>
      right
      have hl := ttyWriteBytes_length k space args.arg2.toNat args.arg3.toNat
      have hcap : maxRwCount < 2 ^ 63 := by decide
      rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega

theorem ttyAllocation_run (count : Nat) (k : KernelData) (answers : List Answer) :
    (∃ nonempty rest, answers = .error Errno.ENOMEM :: rest ∧
      (TtyWriteAllocationChoice.read count).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (.outOfMemory nonempty, ⟨k, rest, [], growths, cpu⟩)) ∨
    (TtyWriteAllocationChoice.read count).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.available, ⟨k, answers, [], growths, cpu⟩) := by
  by_cases nonempty : count ≠ 0
  · cases answers with
    | nil =>
      right
      simp [TtyWriteAllocationChoice.read, peekError?, peekAnswer?, nonempty, StateT.run, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
    | cons answer rest =>
      by_cases enomem : answer = .error Errno.ENOMEM
      · left
        subst enomem
        refine ⟨nonempty, rest, rfl, ?_⟩
        simp [TtyWriteAllocationChoice.read, peekError?, peekAnswer?, nonempty, readAnswer, StateT.run, bind, StateT.bind,
          get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure,
          StateT.pure, Except.pure, Except.bind]
      · right
        cases answer with
        | error error =>
          have : error ≠ Errno.ENOMEM := fun h => enomem (by rw [h])
          simp [TtyWriteAllocationChoice.read, peekError?, peekAnswer?, nonempty, this, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
        | value | flag | bytes | yield | ok | interrupt =>
          simp [TtyWriteAllocationChoice.read, peekError?, peekAnswer?, nonempty, StateT.run, bind, StateT.bind, get, getThe,
            MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
  · right
    simp at nonempty
    simp [TtyWriteAllocationChoice.read, nonempty, StateT.run, pure, StateT.pure, Except.pure]

theorem write_execute_run_outside (k : KernelData) (args : RawArguments) (answers : List Answer)
    (table : FileTable) (entry : DescriptorEntry) (file : OpenFile) (space : AddressSpace)
    (tty : TtyId) (tableFound : k.currentFileTable? = some table)
    (entryFound : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (openFound : k.openFiles.openFiles.get? entry.openFileId = some file)
    (isTty : file.target = .tty tty) (writable : file.writable?.isSome = true)
    (spaceFound : k.currentSpace? = some space)
    (outside : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = false) :
    (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.returns Errno.EFAULT.result, ⟨k, answers, [], growths, cpu⟩) := by
  simp only [Write.execute, Write.Arguments.decode, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure]
  simp only [spaceFound, StateT.run_pure, pure_bind,
    descriptorContext_run k table _ entry file _ entryFound openFound]
  cases hw : file.writable? with
  | none => simp [hw] at writable
  | some w =>
    simp only [checkWrite, hw, transferSupport, isTty, OpenTarget.properties, outside,
      Bool.false_eq_true, dite_false, pure_bind, StateT.run_pure]
    rfl

theorem write_execute_run_badf (k : KernelData) (args : RawArguments) (answers : List Answer)
    (table : FileTable) (space : AddressSpace) (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some space)
    (open_ : ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
      ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.writable? = none) :
    (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.returns Errno.EBADF.result, ⟨k, answers, [], growths, cpu⟩) := by
  simp only [Write.execute, Write.Arguments.decode, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure]
  cases hentry : table.descriptors.get? (args.arg1.setWidth 32).toNat with
  | none =>
    simp only [spaceFound, StateT.run_pure, pure_bind,
      descriptorContext_run_none k table _ _ hentry]
    rfl
  | some entry =>
    obtain ⟨file, openFound, readonly⟩ := open_ entry hentry
    simp only [spaceFound, StateT.run_pure, pure_bind,
      descriptorContext_run k table _ entry file _ hentry openFound, checkWrite, readonly]
    rfl

structure WriteReady (k : KernelData) (args : RawArguments) : Prop where
  table : ∃ table, k.currentFileTable? = some table ∧
    ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
      ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧
        (file.writable?.isSome = true → ∃ tty, file.target = .tty tty ∧
          (∃ terminal, k.tty? tty = some terminal ∧ terminal.isPtyMaster = false) ∧
          file.hasFlag OpenFlags.O_NONBLOCK = false)
  space : ∃ space, k.currentSpace? = some space
  access : ∀ space, k.currentSpace? = some space →
    AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true →
    AccessOk k .read args.arg2.toNat (ttyWriteWindow k space args.arg2.toNat args.arg3.toNat)
  kvm : k.allKvmReferenced = true

theorem write_effect_available (k : KernelData) (table : FileTable)
    (c : Write.TtyTarget.Context k table) (space : AddressSpace) (tty : TtyId) (args : RawArguments)
    (blocking : c.openFile.hasFlag OpenFlags.O_NONBLOCK = false) (ttyEq : c.ttyId = tty) (spaceEq : c.space = space) (bufferEq : c.buffer = args.arg2.toNat)
    (requestEq : c.request = args.arg3.toNat) :
    Write.effect k (.tty c) (.blocking blocking) =
      if args.arg3.toNat ≠ 0 ∧ ttyWriteBound k space args.arg2.toNat args.arg3.toNat = 0 then
        .returning Errno.EFAULT.result k
      else .returning
        (BitVec.ofNat 64 (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat).length)
        (writeKernel k tty (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat)
          (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat).length) := by
  have hbound : c.bound = ttyWriteBound k space args.arg2.toNat args.arg3.toNat := by
    rw [c.bound_eq, blocking, c.readablePrefix_eq, spaceEq, bufferEq, requestEq]; rfl
  have hbytes : (c.space.readPrefix k.backing .read c.buffer c.bound).bytes =
      ttyWriteBytes k space args.arg2.toNat args.arg3.toNat := by
    rw [hbound, spaceEq, bufferEq]; rfl
  change (if c.request ≠ 0 ∧ c.bound = 0 then Effect.returning Errno.EFAULT.result k else
    .returning (BitVec.ofNat 64 (c.space.readPrefix k.backing .read c.buffer c.bound).bytes.length)
      (k.modifyTty c.ttyId fun tty =>
        tty.writeOutput (c.space.readPrefix k.backing .read c.buffer c.bound).bytes)) = _
  rw [hbytes, hbound, requestEq, ttyEq]
  split
  · rfl
  · simp only [writeKernel, Int.natCast_nonneg, ite_true, Int.toNat_natCast, List.take_length]

theorem writeKernel_currentTask (k : KernelData) (tty : TtyId) (bytes : List UInt8) (r : Int) :
    (writeKernel k tty bytes r).currentTask? = k.currentTask? := by
  unfold writeKernel
  split <;> rfl

theorem write_tty_every (k : KernelData) (args : RawArguments) (answers : List Answer)
    (table : FileTable) (entry : DescriptorEntry) (file : OpenFile) (space : AddressSpace)
    (tty : TtyId) (terminal : Tty) (tableFound : k.currentFileTable? = some table)
    (entryFound : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (openFound : k.openFiles.openFiles.get? entry.openFileId = some file)
    (isTty : file.target = .tty tty) (writable : file.writable?.isSome = true)
    (blocking : file.hasFlag OpenFlags.O_NONBLOCK = false)
    (ttyFound : k.tty? tty = some terminal) (master : terminal.isPtyMaster = false)
    (spaceFound : k.currentSpace? = some space)
    (access : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true →
      AccessOk k .read args.arg2.toNat (ttyWriteWindow k space args.arg2.toNat args.arg3.toNat))
    (referenced : k.allKvmReferenced = true) :
    (∃ err, Syscalls.execute k Write.number args answers cpu = .error (.input err)) ∨
      ∃ value k', TtyWriteOutcome k space args tty value k' ∧
        Syscalls.execute k Write.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  have present : k.currentTask?.isSome = true := by
    cases hfound : k.currentTask? with
    | none => simp [KernelData.currentSpace?, hfound] at spaceFound
    | some _ => rfl
  have exec : ∀ (k' : KernelData) (rest : List Answer) (value : BitVec 64),
      (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
        .ok (.returns value, ⟨k', rest, [], some [], cpu⟩) → k'.allKvmReferenced = true →
      k'.currentTask?.isSome = true →
      ∀ (P : BitVec 64 → KernelData → Prop), P value k' →
      (∃ err, Syscalls.execute k Write.number args answers cpu = .error (.input err)) ∨
        ∃ value k', P value k' ∧
          Syscalls.execute k Write.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
    intro k' rest value ran referenced' present' P hP
    exact runOutcome_release_every P hP
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran) referenced' present'
  cases range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat with
  | false =>
    exact exec k answers _ (write_execute_run_outside k args answers table entry file space tty
      tableFound entryFound openFound isTty writable spaceFound range) referenced present _
      (.outside range)
  | true =>
    obtain ⟨c, ttyEq, spaceEq, bufferEq, requestEq, rfl, run⟩ :=
      write_execute_run_of_access (growths := some []) (cpu := cpu) k args answers table entry file
        space tty terminal tableFound entryFound openFound isTty writable ttyFound master spaceFound
        range
    rw [ttyWriteChoice_read_blocking blocking] at run
    have window : min (min c.request maxRwCount) (c.readablePrefix + 1) =
        ttyWriteWindow k space args.arg2.toNat args.arg3.toNat := by
      rw [c.readablePrefix_eq, spaceEq, bufferEq, requestEq]; rfl
    have past := checkUserAccess_run_of_ok (growths := some []) (cpu := cpu) k .read _ _ answers
      (access range)
    simp only [StateT.run] at past
    rw [← window, ← bufferEq, Nat.min_assoc] at past
    have available := write_effect_available k table c space tty args blocking ttyEq spaceEq
      bufferEq requestEq
    rcases ttyAllocation_run (growths := some []) (cpu := cpu) c.request k answers with
      ⟨nonempty, rest, rfl, alloc⟩ | alloc
    ·
      have ran : (Write.execute (Write.Arguments.decode args)).run
          ⟨k, .error Errno.ENOMEM :: rest, [], some [], cpu⟩ =
            .ok (.returns Errno.ENOMEM.result, ⟨k, rest, [], some [], cpu⟩) := by
        rw [run]
        simp only [StateT.run_bind, alloc]
        rfl
      exact exec k rest _ ran referenced present _ (.noMemory range (requestEq ▸ nonempty))
    · by_cases again : Answer.error Errno.ENOMEM ∈ answers
      ·
        have ran : (Write.execute (Write.Arguments.decode args)).run
            ⟨k, answers, [], some [], cpu⟩ = .error (.input .invalid) := by
          rw [run]
          simp only [StateT.run_bind, alloc]
          simp [again, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
            throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure]
        exact Or.inl ⟨.invalid, runOutcome_release_error k answers _ _
          (growingStacks_run_refused _ _ _ (fun _ _ _ _ h => nomatch h) ran)⟩
      have ran : (Write.execute (Write.Arguments.decode args)).run
          ⟨k, answers, [], some [], cpu⟩ =
          (Outcome.returns <$> applyEffect (Write.effect k (.tty c) (.blocking blocking))).run
            ⟨k, answers, [], some [], cpu⟩ := by
        rw [run]
        simp only [StateT.run_bind, alloc]
        have max : maxRwCount ≠ 0 := by decide
        by_cases zero : c.request = 0
        · simp [again, zero, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
            StateT.get, pure, StateT.pure, Except.pure, Except.bind]
        · simp [again, zero, max, past, StateT.run, bind, StateT.bind, get, getThe,
            MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
      rw [available] at ran
      split at ran
      · rename_i hnone
        have ran' : (Write.execute (Write.Arguments.decode args)).run
            ⟨k, answers, [], some [], cpu⟩ =
            .ok (.returns Errno.EFAULT.result, ⟨k, answers, [], some [], cpu⟩) := by rw [ran]; rfl
        exact exec k answers _ ran' referenced present _ (.unreadable range hnone.1 hnone.2)
      · rename_i hsome
        have ran' : (Write.execute (Write.Arguments.decode args)).run
            ⟨k, answers, [], some [], cpu⟩ =
            .ok (.returns (BitVec.ofNat 64
              (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat).length),
              ⟨writeKernel k tty (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat)
                (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat).length, answers, [],
                some [], cpu⟩) := by
          rw [ran]; rfl
        exact exec _ answers _ ran'
          ((writeKernel_allKvmReferenced _ _ _ _).trans referenced)
          (by rw [writeKernel_currentTask]; exact present) _ (.written range hsome)

theorem write_every (k : KernelData) (args : RawArguments) (answers : List Answer)
    (h : WriteReady k args) :
    (∃ err, Syscalls.execute k Write.number args answers cpu = .error (.input err)) ∨
      ∃ value k', WriteOutcome k args value k' ∧
        Syscalls.execute k Write.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  obtain ⟨⟨table, tableFound, files⟩, ⟨space, spaceFound⟩, access, referenced⟩ := h
  have present : k.currentTask?.isSome = true := by
    cases hfound : k.currentTask? with
    | none => simp [KernelData.currentSpace?, hfound] at spaceFound
    | some _ => rfl
  by_cases hw : WritableDescriptor k args
  · obtain ⟨table', entry, file, tableFound', entryFound, openFound, writable⟩ := hw
    obtain rfl : table = table' := Option.some.inj (tableFound.symm.trans tableFound')
    obtain ⟨file', openFound', hfile⟩ := files entry entryFound
    obtain rfl : file = file' := Option.some.inj (openFound.symm.trans openFound')
    obtain ⟨tty, isTty, ⟨terminal, ttyFound, master⟩, blocking⟩ := hfile writable
    rcases write_tty_every k args answers table entry file space tty terminal tableFound
      entryFound openFound isTty writable blocking ttyFound master spaceFound
      (access space spaceFound) referenced with
      hrej | ⟨value, k', hout, hok⟩
    · exact Or.inl hrej
    · exact Or.inr ⟨value, k', .tty ⟨table, entry, file, tableFound, entryFound, openFound, isTty,
        writable⟩ spaceFound hout, hok⟩
  · have open_ : ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
        ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.writable? = none := by
      intro entry entryFound
      obtain ⟨file, openFound, -⟩ := files entry entryFound
      refine ⟨file, openFound, ?_⟩
      cases hw' : file.writable? with
      | none => rfl
      | some _ => exact absurd ⟨table, entry, file, tableFound, entryFound, openFound,
          by rw [hw']; rfl⟩ hw
    have ran := write_execute_run_badf (growths := some []) (cpu := cpu) k args answers table space
      tableFound spaceFound open_
    exact runOutcome_release_every (WriteOutcome k args) (.badf hw)
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran) referenced present

theorem WriteReady.setPhase {k : KernelData} {args : RawArguments} {t : Tid} {task : Task}
    (h : WriteReady k args) (hcurrent : k.current = some t) (htask : k.task? t = some task)
    (hruns : task.heldWait = none) (phase : Task.Phase)
    (hruns' : ({task with phase} : Task).heldWait = none) :
    WriteReady (k.setTask t { task with phase }) args := by
  have hcur : (k.setTask t { task with phase }).currentTask? = some { task with phase } := by
    simp [KernelData.currentTask?, hcurrent, task?_setTask]
  have hcur₀ : k.currentTask? = some task := by simp [KernelData.currentTask?, hcurrent, htask]
  have htable : (k.setTask t { task with phase }).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?, hcur, hcur₀]; rfl
  have hspace : (k.setTask t { task with phase }).currentSpace? = k.currentSpace? := by
    simp only [KernelData.currentSpace?, hcur, hcur₀]; rfl
  obtain ⟨⟨table, tableFound, files⟩, ⟨space, spaceFound⟩, access, referenced⟩ := h
  refine ⟨⟨table, htable.trans tableFound, files⟩, ⟨space, hspace.trans spaceFound⟩,
    fun space' found range => (access space' (hspace.symm.trans found) range).setPhase hcurrent
      htask phase, ?_⟩
  rw [allKvmReferenced_setTask k t task _ htask hruns hruns']
  exact referenced

theorem TtyWrite.writeReady {k : KernelData} {args : RawArguments} {tty : TtyId}
    {bytes : List UInt8} (h : TtyWrite k args tty bytes) : WriteReady k args := by
  obtain ⟨⟨table, entry, file, tableFound, entryFound, openFound, isTty, -, blocking⟩,
    terminal, ⟨space, spaceFound, -, readable, accessible⟩, length, cap, referenced⟩ := h
  refine ⟨⟨table, tableFound, fun entry' entryFound' => ?_⟩, ⟨space, spaceFound⟩,
    fun space' found _ => ?_, referenced⟩
  · rw [entryFound] at entryFound'
    cases entryFound'
    exact ⟨file, openFound, fun _ => ⟨tty, isTty, terminal, blocking⟩⟩
  · obtain rfl : space = space' := Option.some.inj (spaceFound.symm.trans found)
    have window : ttyWriteWindow k space args.arg2.toNat args.arg3.toNat = args.arg3.toNat := by
      unfold ttyWriteWindow
      rw [readable, length]
      omega
    rw [window]
    exact AccessOk.of_full spaceFound accessible

theorem WriteOutcome.of_ttyWrite {k : KernelData} {args : RawArguments} {tty : TtyId}
    {bytes : List UInt8} {value : BitVec 64} {k' : KernelData} (h : WriteOutcome k args value k')
    (hw : TtyWrite k args tty bytes) :
    (value = BitVec.ofNat 64 bytes.length ∧ k' = writeKernel k tty bytes bytes.length) ∨
      (args.arg3.toNat ≠ 0 ∧ value = Errno.ENOMEM.result ∧ k' = k) := by
  obtain ⟨⟨table, entry, file, tableFound, entryFound, openFound, isTty, writable, -⟩, -,
    ⟨space, spaceFound, range, full, -⟩, length, cap, -⟩ := hw
  cases h with
  | badf hnw => exact absurd ⟨table, entry, file, tableFound, entryFound, openFound, writable⟩ hnw
  | tty hfile selected hout =>
    obtain ⟨table', entry', file', tableFound', entryFound', openFound', isTty', -⟩ := hfile
    obtain rfl : table = table' := Option.some.inj (tableFound.symm.trans tableFound')
    obtain rfl : entry = entry' := Option.some.inj (entryFound.symm.trans entryFound')
    obtain rfl : file = file' := Option.some.inj (openFound.symm.trans openFound')
    obtain rfl : space = _ := Option.some.inj (spaceFound.symm.trans selected)
    rw [isTty] at isTty'
    cases isTty'
    exact hout.of_full range full length cap

theorem Agrees.reply_write_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hquiet : CallerQuiet x.machine.external task)
    (hnumber : e.context.get .rax &&& 0xffffffff = Write.number)
    (hready : WriteReady x.machine.external (Engine.syscallArguments e.context))
    (haddr : img.blockAddr f cont = some (e.complete 0).RIP)
    (hthread : ∀ value, ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (hhandler : ¬HandlerAt x.machine.external t (e.complete 0).RIP)
    (answers : List Syscalls.Answer) :
    step img K x (.reply answers) = .reject ∨
      ∃ (value : BitVec 64) (k' : KernelData),
        WriteOutcome x.machine.external (Engine.syscallArguments e.context) value k' ∧
        ReplyReturns L x answers t f cont s body task e value k' := by
  refine h.reply_memory_every (WriteOutcome x.machine.external (Engine.syscallArguments e.context))
    hcurrent hpos htask hphase hquiet (fun answers => ?_) (fun _ _ hout => hout.memory)
    (fun _ _ hout => hout.processes) (fun _ _ hout => hout.restart) (fun _ => haddr) hthread hF hb
    (fun _ => hhandler) answers
  rw [hnumber]
  exact write_every _ _ answers hready

theorem Agrees.syscall_write_every {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {args : CFG.Values Value Reg.count} {mem : KernelData}
    {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {F : Func KernelData}
    {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hquiet : CallerQuiet x.machine.external task)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem (.block f site cont s))
    (hsys : KernelAt img.code x.machine.RIP .syscall)
    (haddr : img.blockAddr f cont = some (BitVec.add x.machine.RIP 2#64))
    (hF : img.func f = some F) (hb : F.blocks cont = some body) (inputs : StepInputs)
    (hnumber : (Machine.ThreadContext.capture x.machine).get .rax &&& 0xffffffff = Write.number)
    (hready : WriteReady x.machine.external
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)))
    (hhandler : ¬HandlerAt x.machine.external t (BitVec.add x.machine.RIP 2#64)) :
    let m := pending x.machine t task inputs.bits
    let e := entryOf (attemptState x.machine inputs.bits)
    let y : State img :=
      ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel (.block f site cont s)))⟩
    step img K x (.run inputs) = .next y [] ∧ Agrees L y ∧
      ∀ answers, step img K y (.reply answers) = .reject ∨
        ∃ (value : BitVec 64) (k' : KernelData),
          WriteOutcome m.external (Engine.syscallArguments (Machine.ThreadContext.capture x.machine))
            value k' ∧
          ReplyReturns L y answers t f cont s body task e value k' :=
  h.syscall_memory_every hcurrent hpos htask huser hquiet hstep hsys haddr hF hb inputs
    (WriteOutcome (pending x.machine t task inputs.bits).external
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)))
    (fun answers => by
      rw [entryOf_number, hnumber, entryOf_arguments]
      exact write_every _ _ answers
        (hready.setPhase hcurrent htask (by simp [Task.heldWait, huser]) _
          rfl))
    (fun _ _ hout => hout.memory) (fun _ _ hout => hout.processes) (fun _ _ hout => hout.restart)
    hhandler

theorem write_reply_exists (k : KernelData) (args : RawArguments)
    (ready : WriteReady k args) (cpu : CpuInfo) :
    ∃ value next, WriteOutcome k args value next ∧
      Syscalls.execute k Write.number args [] cpu = .ok ⟨.returns value, next, []⟩ := by
  obtain ⟨⟨table, tableFound, files⟩, ⟨space, spaceFound⟩, access, referenced⟩ := ready
  have present : k.currentTask?.isSome = true := by
    cases found : k.currentTask? with
    | none => simp [KernelData.currentSpace?, found] at spaceFound
    | some task => rfl
  have finish {value next}
      (ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, [], [], some [], cpu⟩ =
        .ok (.returns value, ⟨next, [], [], some [], cpu⟩))
      (ref : next.allKvmReferenced = true) (task : next.currentTask?.isSome = true)
      (outcome : WriteOutcome k args value next) :
      ∃ value next, WriteOutcome k args value next ∧
        Syscalls.execute k Write.number args [] cpu = .ok ⟨.returns value, next, []⟩ := by
    exact ⟨value, next, outcome, runOutcome_release_rest k next [] [] _ value
      (growingStacks_run_ok _ ⟨k, [], [], none, cpu⟩ _ _ ran) ref task⟩
  by_cases hw : WritableDescriptor k args
  · obtain ⟨table', entry, file, tableFound', entryFound, openFound, writable⟩ := hw
    obtain rfl : table = table' := Option.some.inj (tableFound.symm.trans tableFound')
    obtain ⟨file', openFound', hfile⟩ := files entry entryFound
    obtain rfl : file = file' := Option.some.inj (openFound.symm.trans openFound')
    obtain ⟨tty, isTty, ⟨terminal, ttyFound, master⟩, blocking⟩ := hfile writable
    have lift {value next} (outcome : TtyWriteOutcome k space args tty value next) :
        WriteOutcome k args value next :=
      .tty ⟨table, entry, file, tableFound', entryFound, openFound', isTty, writable⟩ spaceFound outcome
    cases range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat with
    | false =>
      exact finish (write_execute_run_outside k args [] table entry file space tty
        tableFound' entryFound openFound' isTty writable spaceFound range) referenced present (lift (.outside range))
    | true =>
      obtain ⟨c, ttyEq, spaceEq, bufferEq, requestEq, rfl, run⟩ :=
        write_execute_run_of_access (growths := some []) (cpu := cpu) k args [] table entry file
          space tty terminal tableFound' entryFound openFound' isTty writable ttyFound master
          spaceFound range
      rw [ttyWriteChoice_read_blocking blocking] at run
      have window : min (min c.request maxRwCount) (c.readablePrefix + 1) =
          ttyWriteWindow k space args.arg2.toNat args.arg3.toNat := by
        rw [c.readablePrefix_eq, spaceEq, bufferEq, requestEq]; rfl
      have past := checkUserAccess_run_of_ok (growths := some []) (cpu := cpu) k .read _ _ []
        (access space spaceFound range)
      simp only [StateT.run] at past
      rw [← window, ← bufferEq, Nat.min_assoc] at past
      have available := write_effect_available k table c space tty args blocking ttyEq spaceEq
        bufferEq requestEq
      rcases ttyAllocation_run (growths := some []) (cpu := cpu) c.request k [] with
        ⟨nonempty, rest, impossible, alloc⟩ | alloc
      · cases impossible
      · have ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, [], [], some [], cpu⟩ =
            (Outcome.returns <$> applyEffect (Write.effect k (.tty c) (.blocking blocking))).run
              ⟨k, [], [], some [], cpu⟩ := by
          rw [run]
          simp only [StateT.run_bind, alloc]
          have max : maxRwCount ≠ 0 := by decide
          by_cases zero : c.request = 0
          · simp [zero, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
              StateT.get, pure, StateT.pure, Except.pure, Except.bind]
          · simp [zero, max, past, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
              StateT.get, pure, StateT.pure, Except.pure, Except.bind]
        replace run := ran
        rw [available] at run
        split at run
        · rename_i none
          have ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, [], [], some [], cpu⟩ =
              .ok (.returns Errno.EFAULT.result, ⟨k, [], [], some [], cpu⟩) := by rw [run]; rfl
          exact finish ran referenced present (lift (.unreadable range none.1 none.2))
        · rename_i availableBytes
          have ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, [], [], some [], cpu⟩ =
              .ok (.returns (BitVec.ofNat 64 (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat).length),
                ⟨writeKernel k tty (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat)
                  (ttyWriteBytes k space args.arg2.toNat args.arg3.toNat).length, [], [], some [], cpu⟩) := by rw [run]; rfl
          exact finish ran ((writeKernel_allKvmReferenced _ _ _ _).trans referenced)
            (by rw [writeKernel_currentTask]; exact present) (lift (.written range availableBytes))
  · have absent : ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
        ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.writable? = none := by
      intro entry entryFound
      obtain ⟨file, openFound, _⟩ := files entry entryFound
      refine ⟨file, openFound, ?_⟩
      cases writable : file.writable? with
      | none => rfl
      | some _ => exact absurd ⟨table, entry, file, tableFound, entryFound, openFound,
          by rw [writable]; rfl⟩ hw
    exact finish (write_execute_run_badf k args [] table space tableFound spaceFound absent)
      referenced present (.badf hw)

end LinuxUserProofs.VM
