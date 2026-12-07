import LinuxUserProofs.VM.SyscallCommon
import LinuxUserProofs.VM.WritablePrefix

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs.Syscall
open X86.UserProcess (CodeMap)

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}
  {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

def readDequeued (request available bound : Nat) : Nat :=
  transferBound request available ((bound / 64 + 1) * 64)

def readResult (dequeued : List UInt8) (bound : Nat) : BitVec 64 :=
  if (dequeued.take bound).isEmpty && !dequeued.isEmpty then Errno.EFAULT.result
  else BitVec.ofNat 64 (dequeued.take bound).length

def readTtyEffect (kernel : KernelData) {table : FileTable}
    (c : Read.TtyTarget.Context kernel table) : SysM (BitVec 64) := do
  let some (dequeued, tty) := c.tty.readInput c.request
      (readDequeued c.request c.line.length c.bound)
    | throw (.gap "tty read would block")
  let some kernel := kernel.copyToUser c.buffer (dequeued.take c.bound)
    | throw .copyFaultWithinWritablePrefix
  applyEffect (.returning (readResult dequeued c.bound) (kernel.modifyTty c.ttyId fun _ => tty))

theorem read_effect_tty (kernel : KernelData) {table : FileTable}
    (c : Read.TtyTarget.Context kernel table) :
    Read.effect kernel (.tty c) () = readTtyEffect kernel c := rfl

def readWritable (k : KernelData) (space : AddressSpace) (buffer count : Nat) : Nat :=
  (space.readPrefix k.backing .write buffer count).bytes.length

def readBound (k : KernelData) (space : AddressSpace) (args : RawArguments) (line : List UInt8) :
    Nat :=
  transferBound args.arg3.toNat line.length (readWritable k space args.arg2.toNat args.arg3.toNat)

def ReadTtyFile (k : KernelData) (a : RawArguments) (file : OpenFile) (tty : TtyId) : Prop :=
  ∃ table entry, k.currentFileTable? = some table ∧
    table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some file ∧
    file.target = .tty tty ∧ file.readable?.isSome = true

def TtyReadMode (tty : Tty) (waits : Bool) : Prop :=
  tty.isPtyMaster = false ∧ (tty.canonical = false →
    let mode := tty.termiosOrAssumed
    (mode.localFlags &&& Tty.Termios.EXTPROC != 0 ||
      mode.controlCharacter Tty.Termios.VTIME != 0 || 1 < mode.controlCharacter Tty.Termios.VMIN) = false ∧
      (waits = true → (mode.controlCharacter Tty.Termios.VMIN == 0) = false))

inductive ReadTtyOutcome (k : KernelData) (space : AddressSpace) (args : RawArguments)
    (tty : TtyId) (terminal : Tty) (line : List UInt8) : BitVec 64 → KernelData → Prop where
  | outside (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = false) :
      ReadTtyOutcome k space args tty terminal line Errno.EFAULT.result k
  | read (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
      (bytes : List UInt8) (terminal' : Tty) (k₁ : KernelData)
      (hinput : terminal.readInput args.arg3.toNat
        (readDequeued args.arg3.toNat line.length (readBound k space args line)) =
          some (bytes, terminal'))
      (hcopy : k.copyToUser args.arg2.toNat (bytes.take (readBound k space args line)) = some k₁) :
      ReadTtyOutcome k space args tty terminal line (readResult bytes (readBound k space args line))
        (k₁.modifyTty tty fun _ => terminal')

def ReadableDescriptor (k : KernelData) (args : RawArguments) : Prop :=
  ∃ table entry file, k.currentFileTable? = some table ∧
    table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.readable?.isSome = true

inductive ReadOutcome (k : KernelData) (args : RawArguments) : BitVec 64 → KernelData → Prop where
  | badf (h : ¬ReadableDescriptor k args) : ReadOutcome k args Errno.EBADF.result k
  | tty {tty : TtyId} {terminal : Tty} {line : List UInt8} {space : AddressSpace}
      {value : BitVec 64} {k' : KernelData}
      (file : ∃ table entry file, k.currentFileTable? = some table ∧
        table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
        k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.target = .tty tty ∧
        file.readable?.isSome = true)
      (hterminal : k.tty? tty = some terminal) (hline : terminal.availableInput? = some line)
      (selected : k.currentSpace? = some space)
      (h : ReadTtyOutcome k space args tty terminal line value k') :
      ReadOutcome k args value k'
  | ttyOutside {file tty terminal} (descriptor : ReadTtyFile k args file tty)
      (present : k.tty? tty = some terminal)
      (outside : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = false) :
      ReadOutcome k args Errno.EFAULT.result k
  | ttyZero {file tty terminal} (descriptor : ReadTtyFile k args file tty)
      (present : k.tty? tty = some terminal) (zero : args.arg3.toNat = 0)
      (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true) :
      ReadOutcome k args 0 (k.modifyTty tty fun _ => terminal)
  | ttyAgain {file tty terminal} (descriptor : ReadTtyFile k args file tty)
      (present : k.tty? tty = some terminal) (positive : args.arg3.toNat ≠ 0)
      (empty : terminal.availableInput? = none) (nonblocking : file.hasFlag OpenFlags.O_NONBLOCK = true)
      (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true) :
      ReadOutcome k args Errno.EAGAIN.result k

theorem read_execute_run_tty (k : KernelData) (args : RawArguments) (answers : List Answer)
    (table : FileTable) (entry : DescriptorEntry) (file : OpenFile) (space : AddressSpace)
    (tty : TtyId) (terminal : Tty) (line : List UInt8)
    (tableFound : k.currentFileTable? = some table)
    (entryFound : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (openFound : k.openFiles.openFiles.get? entry.openFileId = some file)
    (isTty : file.target = .tty tty) (readable : file.readable?.isSome = true)
    (ttyFound : k.tty? tty = some terminal) (master : terminal.isPtyMaster = false)
    (canonical : terminal.canonical = true) (spaceFound : k.currentSpace? = some space)
    (userRange : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (hcount : args.arg3.toNat ≠ 0) (hcur : terminal.availableInput? = some line)
    (access : AccessOk k .write args.arg2.toNat
      (transferBound args.arg3.toNat line.length args.arg3.toNat)) :
    ∃ c : Read.TtyTarget.Context k table, c.ttyId = tty ∧ c.tty = terminal ∧
      c.buffer = args.arg2.toNat ∧ c.request = args.arg3.toNat ∧ c.line = line ∧
      c.bound = readBound k space args line ∧
      (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
        (Outcome.returns <$> readTtyEffect k c).run ⟨k, answers, [], growths, cpu⟩ := by
  have past := checkUserAccess_run_of_ok (growths := growths) (cpu := cpu) k .write _ _ answers
    access
  simp only [Read.execute, Read.Arguments.decode, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure]
  simp only [spaceFound, StateT.run_pure, pure_bind,
    descriptorContext_run k table _ entry file _ entryFound openFound]
  cases hr : file.readable? with
  | none => simp [hr] at readable
  | some r =>
    simp only [checkRead, hr, transferSupport, isTty, OpenTarget.properties, userRange,
      dite_true, pure_bind]
    unfold FileOperations.read
    split <;> rename_i same <;> rw [isTty] at same <;> try (cases same; done)
    cases same
    unfold Read.executeTty
    have available : (terminal.availableInput?.isNone) = false := by rw [hcur]; rfl
    have modesCanonical : terminal.termiosOrAssumed.canonical = true := canonical
    simp only [ttyFound, Tty.role, master, canonical, modesCanonical, hcount, available, Bool.and_false,
      Bool.false_and, Bool.not_true, pure_bind,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    all_goals
      split
      rotate_left
      · rename_i hnone; rw [hcur] at hnone; cases hnone
      rename_i line' hsome
      rw [hcur] at hsome
      cases hsome
      let c : Read.TtyTarget.Context k table :=
        { descriptor := (args.arg1.setWidth 32).toNat
          entry := entry
          openFile := file
          descriptorPresent := entryFound
          openFilePresent := openFound
          space := space
          ttyId := tty
          tty := terminal
          targetIsTty := isTty
          readable := r.down
          buffer := args.arg2.toNat
          request := args.arg3.toNat
          line := line
          available_spec := .inr hcur
          writablePrefix := _
          writablePrefix_eq := rfl
          bound := _
          bound_eq := rfl }
      refine ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      show StateT.run (checkUserAccess .write args.arg2.toNat
          (transferBound args.arg3.toNat line.length args.arg3.toNat) >>= fun _ =>
        Outcome.returns <$> Read.effect k (.tty c) ()) ⟨k, answers, [], growths, cpu⟩ = _
      have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
          (Except.ok a >>= f) = f a := fun _ _ => rfl
      rw [StateT.run_bind, past, okBind]
      rfl

theorem read_execute_run_again {k : KernelData} {args : RawArguments} {file tty terminal space}
    (descriptor : ReadTtyFile k args file tty) (ttyFound : k.tty? tty = some terminal)
    (spaceFound : k.currentSpace? = some space)
    (userRange : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (positive : args.arg3.toNat ≠ 0) (empty : terminal.availableInput? = none)
    (mode : TtyReadMode terminal true) (nonblocking : file.hasFlag OpenFlags.O_NONBLOCK = true) (answers : List Answer) :
    (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.returns Errno.EAGAIN.result, ⟨k, answers, [], growths, cpu⟩) := by
  obtain ⟨table, entry, tableFound, entryFound, openFound, isTty, readable⟩ := descriptor
  simp only [Read.execute, Read.Arguments.decode, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, spaceFound, StateT.run_pure,
    descriptorContext_run k table _ entry file _ entryFound openFound]
  cases hr : file.readable? with
  | none => simp [hr] at readable
  | some r =>
    simp only [checkRead, hr, transferSupport, isTty, OpenTarget.properties, userRange,
      dite_true, pure_bind]
    unfold FileOperations.read
    split <;> rename_i same <;> rw [isTty] at same <;> try (cases same; done)
    cases same
    unfold Read.executeTty
    have nz : (args.arg3.toNat != 0) = true := by simpa only [bne_iff_ne] using positive
    obtain ⟨master, modes⟩ := mode
    have modesCanonical : terminal.termiosOrAssumed.canonical = terminal.canonical := rfl
    cases canon : terminal.canonical with
    | true => simp [ttyFound, Tty.role, master, modesCanonical, canon, nz, empty, nonblocking]; rfl
    | false =>
      obtain ⟨supported, waits⟩ := modes canon
      have checks : ¬ ((terminal.termiosOrAssumed.localFlags &&& Tty.Termios.EXTPROC ≠ 0 ∨
          terminal.termiosOrAssumed.controlCharacter Tty.Termios.VTIME ≠ 0) ∨
          1 < terminal.termiosOrAssumed.controlCharacter Tty.Termios.VMIN) := by
        simpa using supported
      simp [ttyFound, Tty.role, master, modesCanonical, canon, nz, empty, nonblocking, waits rfl]
      split
      · rename_i bad
        exact (checks (by simpa using bad)).elim
      · rfl

theorem read_execute_run_outside (k : KernelData) (args : RawArguments) (answers : List Answer)
    (table : FileTable) (entry : DescriptorEntry) (file : OpenFile) (space : AddressSpace)
    (tty : TtyId) (tableFound : k.currentFileTable? = some table)
    (entryFound : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (openFound : k.openFiles.openFiles.get? entry.openFileId = some file)
    (isTty : file.target = .tty tty) (readable : file.readable?.isSome = true)
    (spaceFound : k.currentSpace? = some space)
    (outside : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = false) :
    (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.returns Errno.EFAULT.result, ⟨k, answers, [], growths, cpu⟩) := by
  simp only [Read.execute, Read.Arguments.decode, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure]
  simp only [spaceFound, StateT.run_pure, pure_bind,
    descriptorContext_run k table _ entry file _ entryFound openFound]
  cases hr : file.readable? with
  | none => simp [hr] at readable
  | some r =>
    simp only [checkRead, hr, transferSupport, isTty, OpenTarget.properties, outside,
      Bool.false_eq_true, dite_false, pure_bind, StateT.run_pure]
    rfl

theorem read_execute_run_badf (k : KernelData) (args : RawArguments) (answers : List Answer)
    (table : FileTable) (space : AddressSpace) (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some space)
    (open_ : ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
      ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.readable? = none) :
    (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.returns Errno.EBADF.result, ⟨k, answers, [], growths, cpu⟩) := by
  simp only [Read.execute, Read.Arguments.decode, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure]
  cases hentry : table.descriptors.get? (args.arg1.setWidth 32).toNat with
  | none =>
    simp only [spaceFound, StateT.run_pure, pure_bind,
      descriptorContext_run_none k table _ _ hentry]
    rfl
  | some entry =>
    obtain ⟨file, openFound, unreadable⟩ := open_ entry hentry
    simp only [spaceFound, StateT.run_pure, pure_bind,
      descriptorContext_run k table _ entry file _ hentry openFound, checkRead, unreadable]
    rfl

theorem readInput_of_line {terminal : Tty} {line : List UInt8} (request count : Nat)
    (hrequest : request ≠ 0) (hcur : terminal.availableInput? = some line) :
    ∃ terminal', terminal.readInput request count = some (line.take count, terminal') := by
  simp only [Tty.readInput, hrequest, ↓reduceIte, hcur, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  split <;> exact ⟨_, rfl⟩

theorem readTtyEffect_run (k : KernelData) {table : FileTable}
    (c : Read.TtyTarget.Context k table) (answers : List Answer) (bytes : List UInt8)
    (terminal' : Tty)
    (hinput : c.tty.readInput c.request (readDequeued c.request c.line.length c.bound) =
      some (bytes, terminal')) :
    (Outcome.returns <$> readTtyEffect k c).run ⟨k, answers, [], growths, cpu⟩ =
      match k.copyToUser c.buffer (bytes.take c.bound) with
      | some k₁ => .ok (.returns (readResult bytes c.bound),
          ⟨k₁.modifyTty c.ttyId fun _ => terminal', answers, [], growths, cpu⟩)
      | none => .error .copyFaultWithinWritablePrefix := by
  simp only [readTtyEffect, hinput, StateT.run_map]
  cases k.copyToUser c.buffer (bytes.take c.bound) <;> rfl

structure ReadReady (k : KernelData) (args : RawArguments) : Prop where
  table : ∃ table, k.currentFileTable? = some table ∧
    ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
      ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧
        (file.readable?.isSome = true → ∃ tty terminal line, file.target = .tty tty ∧
          k.tty? tty = some terminal ∧ terminal.isPtyMaster = false ∧ terminal.canonical = true ∧
          terminal.availableInput? = some line ∧
          (AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true →
            AccessOk k .write args.arg2.toNat
              (transferBound args.arg3.toNat line.length args.arg3.toNat)))
  space : ∃ space, k.currentSpace? = some space ∧ NoFilePages space args.arg2.toNat args.arg3.toNat
  count : args.arg3.toNat ≠ 0
  kvm : k.allKvmReferenced = true

theorem read_every (k : KernelData) (args : RawArguments) (answers : List Answer)
    (h : ReadReady k args) (writable : WritablePrefixAllocated k args.arg2.toNat args.arg3.toNat) :
    (∃ err, Syscalls.execute k Read.number args answers cpu = .error (.input err)) ∨
      ∃ value k', ReadOutcome k args value k' ∧
        Syscalls.execute k Read.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  obtain ⟨⟨table, tableFound, files⟩, ⟨space, spaceFound, nofile⟩, hcount, referenced⟩ := h
  have present : k.currentTask?.isSome = true := by
    cases hfound : k.currentTask? with
    | none => simp [KernelData.currentSpace?, hfound] at spaceFound
    | some _ => rfl
  obtain ⟨task, htask⟩ := Option.isSome_iff_exists.mp present
  have hspaceT : k.space? task.space = some space := by
    simpa [KernelData.currentSpace?, htask] using spaceFound
  have finish : ∀ (k' : KernelData) (value : BitVec 64),
      (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
        .ok (.returns value, ⟨k', answers, [], some [], cpu⟩) → k'.allKvmReferenced = true →
      k'.currentTask?.isSome = true → ReadOutcome k args value k' →
      (∃ err, Syscalls.execute k Read.number args answers cpu = .error (.input err)) ∨
        ∃ value k', ReadOutcome k args value k' ∧
          Syscalls.execute k Read.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
    intro k' value ran referenced' present' hout
    exact runOutcome_release_every _ hout
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran) referenced' present'
  by_cases hr : ReadableDescriptor k args
  · obtain ⟨table', entry, file, tableFound', entryFound, openFound, readable⟩ := hr
    obtain rfl : table = table' := Option.some.inj (tableFound.symm.trans tableFound')
    obtain ⟨file', openFound', hfile⟩ := files entry entryFound
    obtain rfl : file = file' := Option.some.inj (openFound.symm.trans openFound')
    obtain ⟨tty, terminal, line, isTty, ttyFound, master, canonical, hcur, access⟩ :=
      hfile readable
    have hfile' : ∃ table entry f, k.currentFileTable? = some table ∧
        table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
        k.openFiles.openFiles.get? entry.openFileId = some f ∧ f.target = .tty tty ∧
        f.readable?.isSome = true :=
      ⟨table, entry, file, tableFound, entryFound, openFound, isTty, readable⟩
    cases range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat with
    | false =>
      exact finish k _ (read_execute_run_outside k args answers table entry file space tty
        tableFound entryFound openFound isTty readable spaceFound range) referenced present
        (.tty hfile' ttyFound hcur spaceFound (.outside range))
    | true =>
      obtain ⟨c, ttyEq, termEq, bufferEq, requestEq, lineEq, boundEq, run⟩ :=
        read_execute_run_tty (growths := some []) (cpu := cpu) k args answers table entry file
          space tty terminal line tableFound entryFound openFound isTty readable ttyFound master
          canonical spaceFound range hcount hcur (access range)
      obtain ⟨terminal', hinput⟩ := readInput_of_line (terminal := terminal) args.arg3.toNat
        (readDequeued args.arg3.toNat line.length (readBound k space args line)) hcount hcur
      have hinput' : c.tty.readInput c.request (readDequeued c.request c.line.length c.bound) =
          some (line.take (readDequeued args.arg3.toNat line.length (readBound k space args line)),
            terminal') := by
        rw [termEq, requestEq, lineEq, boundEq]; exact hinput
      rw [readTtyEffect_run k c answers _ terminal' hinput', bufferEq, ttyEq, boundEq] at run
      have hbound : readBound k space args line ≤ args.arg3.toNat := by
        simp only [readBound, transferBound]
        omega
      have hlen : ((line.take (readDequeued args.arg3.toNat line.length
          (readBound k space args line))).take (readBound k space args line)).length ≤
            args.arg3.toNat := by
        rw [List.length_take]
        omega
      have hcopy := copyToUser_of_noFile (s := k) htask hspaceT
        (nofile.sub (a := args.arg2.toNat) (l := ((line.take (readDequeued args.arg3.toNat
          line.length (readBound k space args line))).take (readBound k space args line)).length)
          (Nat.le_refl _) (by omega))
      rw [hcopy] at run
      cases hw : space.writeBytes k.backing args.arg2.toNat ((line.take (readDequeued
          args.arg3.toNat line.length (readBound k space args line))).take
            (readBound k space args line)) with
      | none =>
        have copies := writeBytes_isSome_of_writable spaceFound writable nofile hlen
          (by simp only [List.length_take, readBound, transferBound, readWritable]; omega)
        rw [hw] at copies
        contradiction
      | some b =>
        rw [hw] at run
        refine finish _ _ run (by rw [← referenced]; rfl)
          (by change k.currentTask?.isSome = true; exact present)
          (.tty hfile' ttyFound hcur spaceFound (.read range _ terminal' _ hinput ?_))
        rw [hcopy, hw]; rfl
  · have open_ : ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
        ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.readable? = none := by
      intro entry entryFound
      obtain ⟨file, openFound, -⟩ := files entry entryFound
      refine ⟨file, openFound, ?_⟩
      cases hr' : file.readable? with
      | none => rfl
      | some _ => exact absurd ⟨table, entry, file, tableFound, entryFound, openFound,
          by rw [hr']; rfl⟩ hr
    exact finish k _ (read_execute_run_badf k args answers table space tableFound spaceFound open_)
      referenced present (.badf hr)

theorem readInput_length {terminal terminal' : Tty} {request count : Nat} {bytes : List UInt8}
    (h : terminal.readInput request count = some (bytes, terminal')) : bytes.length ≤ count := by
  unfold Tty.readInput at h
  split at h
  · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  · cases hline : terminal.availableInput? with
    | none => simp [hline] at h
    | some line =>
      simp only [hline, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      split at h <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact List.length_take_le _ _

theorem ReadOutcome.restart {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (h : ReadOutcome k args value k') : Errno.restartCode? value = none := by
  cases h with
  | badf | ttyOutside | ttyAgain | ttyZero => decide
  | tty _ _ _ _ h =>
    cases h with
    | outside => decide
    | read _ bytes =>
      unfold readResult
      split
      · decide
      · apply restartCode?_ofNat
        rw [List.length_take]
        unfold readBound transferBound
        omega

theorem ReadOutcome.processes {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} {space : AddressSpace} (h : ReadOutcome k args value k')
    (hspace : k.currentSpace? = some space)
    (hnofile : NoFilePages space args.arg2.toNat args.arg3.toNat) :
    k'.processes = k.processes := by
  cases h with
  | badf | ttyOutside | ttyZero | ttyAgain => rfl
  | @tty _ _ line _ _ _ _ _ _ selected h =>
    rw [hspace] at selected
    cases selected
    cases h with
    | outside => rfl
    | read _ bytes terminal' k₁ hinput hcopy =>
      have present : k.currentTask?.isSome = true := by
        cases hfound : k.currentTask? with
        | none => simp [KernelData.currentSpace?, hfound] at hspace
        | some _ => rfl
      obtain ⟨task, htask⟩ := Option.isSome_iff_exists.mp present
      have hspaceT : k.space? task.space = some space := by
        simpa [KernelData.currentSpace?, htask] using hspace
      have hlen : (bytes.take (readBound k space args line)).length ≤ args.arg3.toNat := by
        rw [List.length_take]
        have : readBound k space args line ≤ args.arg3.toNat := by
          simp only [readBound, transferBound]
          omega
        omega
      rw [copyToUser_of_noFile htask hspaceT (hnofile.sub (Nat.le_refl _) (by omega))] at hcopy
      cases hw : space.writeBytes k.backing args.arg2.toNat
          (bytes.take (readBound k space args line)) with
      | none => rw [hw] at hcopy; cases hcopy
      | some b =>
        rw [hw, Option.map_some, Option.some.injEq] at hcopy
        subst hcopy
        rfl

theorem ReadOutcome.memory {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} {space : AddressSpace} {code : CodeMap}
    (h : ReadOutcome k args value k')
    (hspace : k.currentSpace? = some space)
    (hnofile : NoFilePages space args.arg2.toNat args.arg3.toNat)
    (hcode : CodeApart k code space args.arg2.toNat args.arg3.toNat) :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.spaces = k.spaces ∧ CodeKept k k' code := by
  cases h with
  | badf | ttyOutside | ttyZero | ttyAgain => exact ⟨rfl, rfl, rfl, .of_backing rfl⟩
  | @tty _ _ line _ _ _ _ _ _ selected h =>
    rw [hspace] at selected
    cases selected
    cases h with
    | outside => exact ⟨rfl, rfl, rfl, .of_backing rfl⟩
    | read _ bytes terminal' k₁ hinput hcopy =>
      have present : k.currentTask?.isSome = true := by
        cases hfound : k.currentTask? with
        | none => simp [KernelData.currentSpace?, hfound] at hspace
        | some _ => rfl
      obtain ⟨task, htask⟩ := Option.isSome_iff_exists.mp present
      have hspaceT : k.space? task.space = some space := by
        simpa [KernelData.currentSpace?, htask] using hspace
      have hlen : (bytes.take (readBound k space args line)).length ≤ args.arg3.toNat := by
        rw [List.length_take]
        have : readBound k space args line ≤ args.arg3.toNat := by
          simp only [readBound, transferBound]
          omega
        omega
      rw [copyToUser_of_noFile htask hspaceT (hnofile.sub (Nat.le_refl _) (by omega))] at hcopy
      cases hw : space.writeBytes k.backing args.arg2.toNat
          (bytes.take (readBound k space args line)) with
      | none => rw [hw] at hcopy; cases hcopy
      | some b =>
        rw [hw, Option.map_some, Option.some.injEq] at hcopy
        subst hcopy
        exact ⟨rfl, rfl, rfl, hcode.codeKept hlen hw⟩

theorem ReadReady.setPhase {k : KernelData} {args : RawArguments} {t : Tid} {task : Task}
    (h : ReadReady k args) (hcurrent : k.current = some t) (htask : k.task? t = some task)
    (hruns : task.heldWait = none) (phase : Task.Phase)
    (hruns' : ({task with phase} : Task).heldWait = none) :
    ReadReady (k.setTask t { task with phase }) args := by
  have hcur : (k.setTask t { task with phase }).currentTask? = some { task with phase } := by
    simp [KernelData.currentTask?, hcurrent, task?_setTask]
  have hcur₀ : k.currentTask? = some task := by simp [KernelData.currentTask?, hcurrent, htask]
  have htable : (k.setTask t { task with phase }).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?, hcur, hcur₀]; rfl
  have hspace : (k.setTask t { task with phase }).currentSpace? = k.currentSpace? := by
    simp only [KernelData.currentSpace?, hcur, hcur₀]; rfl
  obtain ⟨⟨table, tableFound, files⟩, ⟨space, spaceFound, hnofile⟩, hcount, referenced⟩ := h
  refine ⟨⟨table, htable.trans tableFound, fun entry hentry => ?_⟩,
    ⟨space, hspace.trans spaceFound, hnofile⟩, hcount, ?_⟩
  · obtain ⟨file, hfile, hread⟩ := files entry hentry
    refine ⟨file, hfile, fun hr => ?_⟩
    obtain ⟨tty, terminal, line, isTty, ttyFound, master, canonical, hline, access⟩ := hread hr
    exact ⟨tty, terminal, line, isTty, ttyFound, master, canonical, hline,
      fun range => (access range).setPhase hcurrent htask phase⟩
  · rw [allKvmReferenced_setTask k t task _ htask hruns hruns']
    exact referenced

theorem Agrees.reply_read_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData} {space : AddressSpace}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hquiet : CallerQuiet x.machine.external task)
    (hnumber : e.context.get .rax &&& 0xffffffff = Read.number)
    (hready : ReadReady x.machine.external (Engine.syscallArguments e.context))
    (hwritable : WritablePrefixAllocated x.machine.external
      (Engine.syscallArguments e.context).arg2.toNat (Engine.syscallArguments e.context).arg3.toNat)
    (hspace : x.machine.external.currentSpace? = some space)
    (hcode : CodeApart x.machine.external img.code space
      (Engine.syscallArguments e.context).arg2.toNat (Engine.syscallArguments e.context).arg3.toNat)
    (haddr : img.blockAddr f cont = some (e.complete 0).RIP)
    (hthread : ∀ value, ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (hhandler : ¬HandlerAt x.machine.external t (e.complete 0).RIP)
    (answers : List Syscalls.Answer) :
    step img K x (.reply answers) = .reject ∨
      ∃ (value : BitVec 64) (k' : KernelData),
        ReadOutcome x.machine.external (Engine.syscallArguments e.context) value k' ∧
        ReplyReturns L x answers t f cont s body task e value k' := by
  have hnofile : NoFilePages space (Engine.syscallArguments e.context).arg2.toNat
      (Engine.syscallArguments e.context).arg3.toNat := by
    obtain ⟨space', hspace', hnf⟩ := hready.space
    rw [hspace] at hspace'
    cases hspace'
    exact hnf
  refine h.reply_memory_every _ hcurrent hpos htask hphase hquiet (fun answers => ?_)
    (fun _ _ hout => hout.memory hspace hnofile hcode)
    (fun _ _ hout => hout.processes hspace hnofile) (fun _ _ hout => hout.restart)
    (fun _ => haddr) hthread hF hb (fun _ => hhandler) answers
  rw [hnumber]
  exact read_every _ _ answers hready hwritable

theorem Agrees.syscall_read_every {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {args : CFG.Values Value Reg.count} {mem : KernelData}
    {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {F : Func KernelData}
    {body : Body KernelData} {space : AddressSpace}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hquiet : CallerQuiet x.machine.external task)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem (.block f site cont s))
    (hsys : KernelAt img.code x.machine.RIP .syscall)
    (haddr : img.blockAddr f cont = some (BitVec.add x.machine.RIP 2#64))
    (hF : img.func f = some F) (hb : F.blocks cont = some body) (inputs : StepInputs)
    (hnumber : (Machine.ThreadContext.capture x.machine).get .rax &&& 0xffffffff = Read.number)
    (hready : ReadReady x.machine.external
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)))
    (hwritable : WritablePrefixAllocated x.machine.external
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg2.toNat
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg3.toNat)
    (hspace : x.machine.external.currentSpace? = some space)
    (hcode : CodeApart x.machine.external img.code space
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg2.toNat
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg3.toNat)
    (hhandler : ¬HandlerAt x.machine.external t (BitVec.add x.machine.RIP 2#64)) :
    let m := pending x.machine t task inputs.bits
    let e := entryOf (attemptState x.machine inputs.bits)
    let y : State img :=
      ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel (.block f site cont s)))⟩
    step img K x (.run inputs) = .next y [] ∧ Agrees L y ∧
      ∀ answers, step img K y (.reply answers) = .reject ∨
        ∃ (value : BitVec 64) (k' : KernelData),
          ReadOutcome m.external (Engine.syscallArguments (Machine.ThreadContext.capture x.machine))
            value k' ∧
          ReplyReturns L y answers t f cont s body task e value k' := by
  have hruns : task.heldWait = none := by
    simp [Task.heldWait, huser]
  have hready' := hready.setPhase hcurrent htask hruns (.syscall
    (entryOf (attemptState x.machine inputs.bits))) rfl
  have hspace' : (pending x.machine t task inputs.bits).external.currentSpace? = some space := by
    have hcur : (pending x.machine t task inputs.bits).external.currentTask? =
        some { task with phase := .syscall (entryOf (attemptState x.machine inputs.bits)) } := by
      simp [pending, KernelData.currentTask?, hcurrent, task?_setTask]; rfl
    have hcur₀ : x.machine.external.currentTask? = some task := by
      simp [KernelData.currentTask?, hcurrent, htask]
    rw [← hspace]
    simp only [KernelData.currentSpace?, hcur, hcur₀]
    rfl
  have hnofile : NoFilePages space
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg2.toNat
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg3.toNat := by
    obtain ⟨space', hspace'', hnf⟩ := hready.space
    rw [hspace] at hspace''
    cases hspace''
    exact hnf
  exact h.syscall_memory_every hcurrent hpos htask huser hquiet hstep hsys haddr hF hb inputs _
    (fun answers => by
      rw [entryOf_number, hnumber, entryOf_arguments]
      exact read_every _ _ answers hready' (hwritable.of_space (hspace'.trans hspace.symm) rfl))
    (fun _ _ hout => hout.memory hspace' hnofile hcode)
    (fun _ _ hout => hout.processes hspace' hnofile) (fun _ _ hout => hout.restart) hhandler

end LinuxUserProofs.VM
