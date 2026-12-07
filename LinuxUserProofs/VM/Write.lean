import LinuxUserProofs.VM.DescriptorAccess
import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.VM.Reply

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}
  {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

def writeKernel (k : KernelData) (tty : TtyId) (bytes : List UInt8) (r : Int) : KernelData :=
  if 0 ≤ r then k.modifyTty tty (·.writeOutput (bytes.take r.toNat)) else k

structure TtyWrite (k : KernelData) (args : RawArguments) (tty : TtyId) (bytes : List UInt8) :
    Prop where
  file : ∃ table entry file, k.currentFileTable? = some table ∧
    table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some file ∧
    file.target = .tty tty ∧ file.writable?.isSome = true ∧
    file.hasFlag OpenFlags.O_NONBLOCK = false
  terminal : ∃ terminal, k.tty? tty = some terminal ∧ terminal.isPtyMaster = false
  buffer : ∃ space, k.currentSpace? = some space ∧
    AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true ∧
    (space.readPrefix k.backing .read args.arg2.toNat args.arg3.toNat).bytes = bytes ∧
    space.accessiblePrefix k.backing .read args.arg2.toNat args.arg3.toNat = args.arg3.toNat
  length : bytes.length = args.arg3.toNat
  cap : args.arg3.toNat ≤ maxRwCount
  kvm : k.allKvmReferenced = true

theorem write_execute_run_of_access (k : KernelData) (args : RawArguments) (answers : List Answer)
    (table : FileTable) (entry : DescriptorEntry) (file : OpenFile) (space : AddressSpace)
    (tty : TtyId) (terminal : Tty) (tableFound : k.currentFileTable? = some table)
    (entryFound : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (openFound : k.openFiles.openFiles.get? entry.openFileId = some file)
    (isTty : file.target = .tty tty) (writable : file.writable?.isSome = true)
    (ttyFound : k.tty? tty = some terminal) (master : terminal.isPtyMaster = false)
    (spaceFound : k.currentSpace? = some space)
    (userRange : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true) :
    ∃ c : Write.TtyTarget.Context k table,
      c.ttyId = tty ∧ c.space = space ∧ c.buffer = args.arg2.toNat ∧
        c.request = args.arg3.toNat ∧ c.openFile = file ∧
        (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
          (TtyWriteChoice.read (c.openFile.hasFlag OpenFlags.O_NONBLOCK) c.request c.bound
              (fun window => checkUserAccess .read c.buffer (min window (c.readablePrefix + 1))) >>=
            fun choice => Outcome.returns <$> applyEffect (Write.effect k (.tty c) choice)).run
            ⟨k, answers, [], growths, cpu⟩ := by
  simp only [Write.execute, Write.Arguments.decode, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure]
  simp only [spaceFound, StateT.run_pure, pure_bind,
    descriptorContext_run k table _ entry file _ entryFound openFound]
  cases hw : file.writable? with
  | none => simp [hw] at writable
  | some w =>
    simp only [checkWrite, hw, transferSupport, isTty, OpenTarget.properties, userRange,
      dite_true, pure_bind]
    unfold FileOperations.write
    split <;> rename_i same <;> rw [isTty] at same <;> try (cases same; done)
    cases same
    unfold Write.executeTty
    have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
        (Except.ok a >>= f) = f a := fun _ _ => rfl
    simp only [ttyFound, Tty.role, master, Bool.false_eq_true, ↓reduceIte]
    let c : Write.TtyTarget.Context k table :=
      { descriptor := (args.arg1.setWidth 32).toNat
        entry := entry
        openFile := file
        descriptorPresent := entryFound
        openFilePresent := openFound
        space := space
        ttyId := tty
        tty := terminal
        targetIsTty := isTty
        writable := w.down
        buffer := args.arg2.toNat
        request := args.arg3.toNat
        readablePrefix := _
        readablePrefix_eq := rfl
        bound := _
        bound_eq := rfl }
    exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem write_dispatch_file {k : KernelData} {table : FileTable} (c : Write.FileTarget.Context k table)
    (args : RawArguments) (answers : List Answer)
    (tableFound : k.currentFileTable? = some table) (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (buffer : c.buffer = args.arg2.toNat) (count : c.request = args.arg3.toNat)
    (range : AddressSpace.isUserRange c.buffer c.request = true) :
    (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
      (Write.executeFile c.toDescriptorContext c.space args.arg2 args.arg3).run
        ⟨k, answers, [], growths, cpu⟩ := by
  have desc := descriptorContext_run k table c.descriptor c.entry c.openFile
    (⟨k, answers, [], growths, cpu⟩ : Context) c.descriptorPresent c.openFilePresent
  have writable : c.openFile.writable? = some ⟨c.writable⟩ := by simp [OpenFile.writable?, c.writable]
  simp only [Write.execute, Write.Arguments.decode, getFileTable, getAddressSpace, StateT.run_bind,
    StateT.run_get, pure_bind, tableFound, spaceFound, StateT.run_pure, ← descriptor, desc]
  simp only [checkWrite, writable, transferSupport, c.targetIsFile, OpenTarget.properties,
    ← buffer, ← count, range, dite_true, pure_bind]
  unfold FileOperations.write
  split <;> rename_i target <;> rw [c.targetIsFile] at target <;> cases target
  rfl

theorem ttyWriteChoice_read_blocking {nonblocking : Bool} (blocking : nonblocking = false)
    (request bound : Nat) (check : Nat → SysM Unit) :
    TtyWriteChoice.read nonblocking request bound check = (do
      match ← TtyWriteAllocationChoice.read request with
      | .outOfMemory nonempty => return .outOfMemory nonempty
      | .available =>
        if (← get).answers.contains (.error Errno.ENOMEM) then throw (.input .invalid)
        if min request maxRwCount != 0 then check (min request maxRwCount)
        return .blocking blocking) := by
  subst blocking
  rfl

set_option maxHeartbeats 1000000 in
theorem ttyWriteChoice_run_nonblocking {nb : Bool} (on : nb = true) (request bound : Nat)
    (check : Nat → SysM Unit)
    (k : KernelData) (answers : List Answer)
    (checked : ∀ n, n ≤ min request maxRwCount → ∀ rest,
      (check n).run ⟨k, rest, [], growths, cpu⟩ = .ok ((), ⟨k, rest, [], growths, cpu⟩)) :
    let parse := TtyWriteChoice.read nb request bound check
    (∃ err, (err = ReplyError.missing ∨ err = .invalid) ∧
      parse.run ⟨k, answers, [], growths, cpu⟩ = .error (.input err)) ∨
      ∃ choice rest, parse.run ⟨k, answers, [], growths, cpu⟩ = .ok (choice, ⟨k, rest, [], growths, cpu⟩) ∧
        answers = TtyWriteChoice.toAnswers choice ++ rest := by
  subst nb
  have first := checked _ (Nat.min_le_left (min request maxRwCount) ttyWriteChunk)
  have later (count : Nat) := checked _ (Nat.min_le_left (min request maxRwCount) (count + ttyWriteChunk))
  simp only [StateT.run] at first later
  dsimp only
  have maxpos : maxRwCount ≠ 0 := by decide
  simp only [Nat.min_assoc] at first later
  have distinct : Errno.EAGAIN ≠ Errno.ENOMEM := by decide
  cases answers
  case' cons ans rest =>
    cases ans
    case' error e =>
      by_cases again : e = Errno.EAGAIN
      case' pos => subst e
      case' neg =>
        have again' := Ne.symm again
        by_cases mem : e = Errno.ENOMEM
        case' pos => subst e
        case' neg => have mem' := Ne.symm mem
    case' value count =>
      by_cases zero : count = 0
      case' pos => subst count
      case' neg =>
        have positive : 0 < count := Nat.pos_of_ne_zero zero
        by_cases le : count ≤ min request maxRwCount <;> by_cases room : count ≤ bound
    all_goals by_cases strayAgain : Answer.error Errno.EAGAIN ∈ rest
    all_goals by_cases strayMem : Answer.error Errno.ENOMEM ∈ rest
  all_goals by_cases nonempty : request = 0
  all_goals by_cases empty : bound = 0
  all_goals simp [TtyWriteChoice.read, TtyWriteAttemptChoice.read, TtyWriteAllocationChoice.read,
    peekError?, peekAnswer?, answerAhead,
    readAnswer, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    set, MonadStateOf.set, StateT.set, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
    StateT.lift, Except.bind, Except.pure, *]
  all_goals first
    | rfl
    | exact ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
    | exact ⟨_, _, rfl, rfl⟩
    | exact ⟨_, rfl, rfl⟩

theorem ttyWriteChoice_run_wouldBlock {nb : Bool} (on : nb = true) (request bound : Nat)
    (check : Nat → SysM Unit) (k : KernelData) :
    (TtyWriteChoice.read nb request bound check).run
      ⟨k, [.error Errno.EAGAIN], [], growths, cpu⟩ =
      .ok (.wouldBlock on, ⟨k, [], [], growths, cpu⟩) := by
  subst nb
  rfl

theorem write_effect_tty (k : KernelData) (table : FileTable)
    (c : Write.TtyTarget.Context k table) (tty : TtyId) (bytes : List UInt8)
    (blocking : c.openFile.hasFlag OpenFlags.O_NONBLOCK = false) (ttyEq : c.ttyId = tty)
    (full : (c.space.readPrefix k.backing .read c.buffer c.request).bytes = bytes)
    (length : bytes.length = c.request) (cap : c.request ≤ maxRwCount) :
    Write.effect k (.tty c) (.blocking blocking) =
      .returning (BitVec.ofNat 64 bytes.length) (writeKernel k tty bytes bytes.length) := by
  have count : c.bound = c.request := by
    rw [c.bound_eq, blocking, ttyWriteBound]
    simp only [Bool.false_eq_true, ite_false]
    rw [ttyWriteCount, c.readablePrefix_eq, full, length]
    simp [Nat.min_eq_left cap]
  change (if c.request ≠ 0 ∧ c.bound = 0 then _ else _) = _
  rw [count]
  have impossible : ¬(c.request ≠ 0 ∧ c.request = 0) := by omega
  rw [ite_eq_right_iff.mpr (fun contradiction => False.elim (impossible contradiction)), full]
  simp only [writeKernel, Int.natCast_nonneg, ite_true, Int.toNat_natCast, List.take_length]
  rw [length, ttyEq]

theorem writeKernel_kept (k : KernelData) (tty : TtyId) (bytes : List UInt8) (r : Int) :
    (writeKernel k tty bytes r).current = k.current ∧ (writeKernel k tty bytes r).tasks = k.tasks ∧
      (writeKernel k tty bytes r).spaces = k.spaces ∧
      (writeKernel k tty bytes r).backing = k.backing := by
  unfold writeKernel
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem writeKernel_allKvmReferenced (k : KernelData) (tty : TtyId) (bytes : List UInt8) (r : Int) :
    (writeKernel k tty bytes r).allKvmReferenced = k.allKvmReferenced := by
  unfold writeKernel
  split <;> rfl

theorem write_tty (k : KernelData) (args : RawArguments) (tty : TtyId) (bytes : List UInt8)
    (h : TtyWrite k args tty bytes) :
    Syscalls.execute k Write.number args [] cpu =
      .ok { outcome := .returns (BitVec.ofNat 64 bytes.length),
            kernel := writeKernel k tty bytes bytes.length } := by
  obtain ⟨⟨table, entry, file, tableFound, entryFound, openFound, isTty, writable, blocking⟩,
    ⟨terminal, ttyFound, master⟩, ⟨space, spaceFound, userRange, readable, accessible⟩, length,
    cap, referenced⟩ := h
  obtain ⟨c, ttyEq, spaceEq, bufferEq, requestEq, rfl, run⟩ := write_execute_run_of_access
    (growths := some []) (cpu := cpu) k args [] table entry file space tty terminal tableFound
    entryFound openFound isTty writable ttyFound master spaceFound userRange
  have full : (c.space.readPrefix k.backing .read c.buffer c.request).bytes = bytes := by
    simpa only [spaceEq, bufferEq, requestEq] using readable
  have size : bytes.length = c.request := length.trans requestEq.symm
  have bounded : c.request ≤ maxRwCount := requestEq ▸ cap
  have available := write_effect_tty k table c tty bytes blocking ttyEq full size bounded
  have window : min (min c.request maxRwCount) (c.readablePrefix + 1) = c.request := by
    rw [c.readablePrefix_eq, full, size]
    omega
  have past := checkUserAccess_run (growths := some []) (cpu := cpu) k c.space .read c.buffer
    c.request [] (spaceEq ▸ spaceFound) (by rw [spaceEq, bufferEq, requestEq]; exact accessible)
  simp only [StateT.run] at past
  have ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, [], [], some [], cpu⟩ =
      .ok (.returns (BitVec.ofNat 64 bytes.length),
        ⟨writeKernel k tty bytes bytes.length, [], [], some [], cpu⟩) := by
    rw [run, ttyWriteChoice_read_blocking blocking, window]
    by_cases nonempty : c.request ≠ 0
    · simp [TtyWriteAllocationChoice.read, peekError?, peekAnswer?, nonempty, bounded, Nat.min_eq_left, past, available,
        applyEffect, setKernel, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, Except.pure, Except.bind, modify, modifyGet,
        MonadStateOf.modifyGet] <;> rfl
    · simp [TtyWriteAllocationChoice.read, nonempty, available, applyEffect, setKernel,
        StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        StateT.pure, Except.pure, Except.bind] <;> rfl
  obtain ⟨hkcurrent, hktasks, -, -⟩ := writeKernel_kept k tty bytes bytes.length
  have present : (writeKernel k tty bytes bytes.length).currentTask?.isSome = true := by
    have hlook : (writeKernel k tty bytes bytes.length).task? = k.task? := by
      funext t; unfold KernelData.task?; rw [hktasks]
    have hcur : (writeKernel k tty bytes bytes.length).currentTask? = k.currentTask? := by
      simp only [KernelData.currentTask?, hkcurrent, hlook]
    rw [hcur]
    cases hfound : k.currentTask? with
    | none => simp [KernelData.currentSpace?, hfound] at spaceFound
    | some _ => rfl
  exact runOutcome_growing_release_returns k _ [] _ _ ran
    ((writeKernel_allKvmReferenced k tty bytes bytes.length).trans referenced) present

theorem write_tty_enomem (k : KernelData) (args : RawArguments) (tty : TtyId) (bytes : List UInt8)
    (h : TtyWrite k args tty bytes) (hcount : args.arg3.toNat ≠ 0) :
    Syscalls.execute k Write.number args [.error Errno.ENOMEM] cpu =
      .ok { outcome := .returns Errno.ENOMEM.result, kernel := k } := by
  obtain ⟨⟨table, entry, file, tableFound, entryFound, openFound, isTty, writable, blocking⟩,
    ⟨terminal, ttyFound, master⟩, ⟨space, spaceFound, userRange, -, -⟩, -, -, referenced⟩ := h
  obtain ⟨c, -, -, -, requestEq, rfl, run⟩ := write_execute_run_of_access (growths := some [])
    (cpu := cpu) k args [.error Errno.ENOMEM] table entry file space tty terminal tableFound
    entryFound openFound isTty writable ttyFound master spaceFound userRange
  have nonempty : c.request ≠ 0 := by rw [requestEq]; exact hcount
  have ran : (Write.execute (Write.Arguments.decode args)).run
      ⟨k, [.error Errno.ENOMEM], [], some [], cpu⟩ =
      .ok (.returns Errno.ENOMEM.result, ⟨k, [], [], some [], cpu⟩) := by
    rw [run, ttyWriteChoice_read_blocking blocking]
    dsimp [TtyWriteAllocationChoice.read, peekError?, peekAnswer?, bind, StateT.bind, get, getThe,
      MonadStateOf.get,
      StateT.get, StateT.run]
    simp only [dite_eq_left nonempty]
    dsimp [StateT.bind, StateT.get, pure, StateT.pure, Except.bind, Except.pure]
    rfl
  have present : k.currentTask?.isSome = true := by
    cases hfound : k.currentTask? with
    | none => simp [KernelData.currentSpace?, hfound] at spaceFound
    | some _ => rfl
  exact runOutcome_growing_release_returns k _ _ _ _ ran referenced present

theorem Agrees.reply_write {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {tty : TtyId} {bytes : List UInt8} {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = []) (hsignals : task.signalPending = false)
    (notify : task.rseqNotify = false)
    (hnumber : e.context.get .rax &&& 0xffffffff = Write.number)
    (hwrite : TtyWrite x.machine.external (Engine.syscallArguments e.context) tty bytes)
    (haddr : img.blockAddr f cont = some (e.complete (BitVec.ofNat 64 bytes.length)).RIP)
    (hready : ThreadReady (e.complete (BitVec.ofNat 64 bytes.length))) (hF : img.func f = some F)
    (hb : F.blocks cont = some body)
    (hhandler : ¬HandlerAt x.machine.external t (e.complete (BitVec.ofNat 64 bytes.length)).RIP) :
    let c := e.complete (BitVec.ofNat 64 bytes.length)
    let k := (writeKernel x.machine.external tty bytes bytes.length).setTask t
      { task with phase := .user }
    let th : Thread KernelData := ⟨f, cont, 0, ⟨argsOf c, body, k⟩, s⟩
    let y : State img := ⟨returned x.machine e (BitVec.ofNat 64 bytes.length) k,
      setPosition (refreshAll k x.positions) t (some (.user th))⟩
    step img K x (.reply []) = .next y [] ∧ Agrees L y := by
  have hexec := write_tty (cpu := profileCpu) x.machine.external
    (Engine.syscallArguments e.context) tty bytes hwrite
  rw [← hnumber] at hexec
  obtain ⟨hkcurrent, hktasks, hkspaces, hkbacking⟩ :=
    writeKernel_kept x.machine.external tty bytes bytes.length
  exact h.reply_kept hcurrent hpos htask hphase hfilters hsignals hexec rfl hkcurrent hktasks
    hkspaces hkbacking rfl haddr hready hF hb hhandler
    (restartCode?_ofNat (by rw [hwrite.length]; exact hwrite.cap)) notify

theorem Agrees.reply_write_enomem {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {tty : TtyId} {bytes : List UInt8} {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = []) (hsignals : task.signalPending = false)
    (notify : task.rseqNotify = false)
    (hnumber : e.context.get .rax &&& 0xffffffff = Write.number)
    (hwrite : TtyWrite x.machine.external (Engine.syscallArguments e.context) tty bytes)
    (hcount : (Engine.syscallArguments e.context).arg3.toNat ≠ 0)
    (haddr : img.blockAddr f cont = some (e.complete Errno.ENOMEM.result).RIP)
    (hready : ThreadReady (e.complete Errno.ENOMEM.result)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body)
    (hhandler : ¬HandlerAt x.machine.external t (e.complete Errno.ENOMEM.result).RIP) :
    let k := x.machine.external.setTask t { task with phase := .user }
    let th : Thread KernelData :=
      ⟨f, cont, 0, ⟨argsOf (e.complete Errno.ENOMEM.result), body, k⟩, s⟩
    let y : State img := ⟨returned x.machine e Errno.ENOMEM.result k,
      setPosition (refreshAll k x.positions) t (some (.user th))⟩
    step img K x (.reply [.error Errno.ENOMEM]) = .next y [] ∧ Agrees L y := by
  have hexec := write_tty_enomem (cpu := profileCpu) x.machine.external
    (Engine.syscallArguments e.context) tty bytes hwrite hcount
  rw [← hnumber] at hexec
  exact h.reply_kept hcurrent hpos htask hphase hfilters hsignals hexec rfl rfl rfl rfl rfl rfl
    haddr hready hF hb hhandler (by decide) notify

end LinuxUserProofs.VM
