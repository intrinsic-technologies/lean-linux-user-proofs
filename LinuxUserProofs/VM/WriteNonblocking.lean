import LinuxUserProofs.VM.WriteEvery
import LinuxUserProofs.VM.CallSteps

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

structure NonblockingWriteReady (k : KernelData) (args : RawArguments) (tty : TtyId)
    (space : AddressSpace) : Prop where
  descriptor : ∃ table entry file terminal, k.currentFileTable? = some table ∧
    table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.target = .tty tty ∧
    file.writable?.isSome = true ∧ file.hasFlag OpenFlags.O_NONBLOCK = true ∧
    k.tty? tty = some terminal ∧ terminal.isPtyMaster = false
  selected : k.currentSpace? = some space
  access : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true →
    ∀ n ≤ ttyWriteWindow k space args.arg2.toNat args.arg3.toNat, AccessOk k .read args.arg2.toNat n
  kvm : k.allKvmReferenced = true

inductive NonblockingWriteOutcome (k : KernelData) (args : RawArguments) (tty : TtyId)
    (space : AddressSpace) : List Answer → BitVec 64 → KernelData → Prop where
  | outside (range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = false) :
      NonblockingWriteOutcome k args tty space [] Errno.EFAULT.result k
  | wouldBlock : NonblockingWriteOutcome k args tty space [.error Errno.EAGAIN] Errno.EAGAIN.result k
  | noMemory (nonempty : args.arg3.toNat ≠ 0) :
      NonblockingWriteOutcome k args tty space [.error Errno.ENOMEM] Errno.ENOMEM.result k
  | unreadable (nonempty : args.arg3.toNat ≠ 0)
      (bound : nonblockingTtyWriteCount args.arg3.toNat
        (space.readPrefix k.backing .read args.arg2.toNat args.arg3.toNat).bytes.length = 0) :
      NonblockingWriteOutcome k args tty space [] Errno.EFAULT.result k
  | empty (zero : args.arg3.toNat = 0) :
      NonblockingWriteOutcome k args tty space [] 0 (writeKernel k tty [] 0)
  | full (nonempty : nonblockingTtyWriteCount args.arg3.toNat
        (space.readPrefix k.backing .read args.arg2.toNat args.arg3.toNat).bytes.length ≠ 0) :
      NonblockingWriteOutcome k args tty space [.value 0] Errno.EAGAIN.result k
  | written (n : Nat) (positive : 0 < n)
      (bounded : n ≤ nonblockingTtyWriteCount args.arg3.toNat
        (space.readPrefix k.backing .read args.arg2.toNat args.arg3.toNat).bytes.length) :
      NonblockingWriteOutcome k args tty space [.value n] (BitVec.ofNat 64 n)
        (writeKernel k tty (space.readPrefix k.backing .read args.arg2.toNat args.arg3.toNat).bytes n)

theorem NonblockingWriteOutcome.restart {k : KernelData} {args : RawArguments} {tty : TtyId}
    {space : AddressSpace} {answers : List Answer} {value : BitVec 64} {next : KernelData}
    (h : NonblockingWriteOutcome k args tty space answers value next) :
    Errno.restartCode? value = none := by
  cases h with
  | outside | wouldBlock | noMemory | unreadable | empty | full => decide
  | written n _ bounded =>
    apply restartCode?_ofNat
    unfold nonblockingTtyWriteCount at bounded
    dsimp only at bounded
    split at bounded
    · omega
    · split at bounded <;> omega

private theorem nonblocking_effect (k : KernelData) {table : FileTable}
    (c : Write.TtyTarget.Context k table) (args : RawArguments)
    (request : c.request = args.arg3.toNat) (buffer : c.buffer = args.arg2.toNat)
    (nb : c.openFile.hasFlag OpenFlags.O_NONBLOCK = true) (choice : Write.TtyTarget.Choice k c) :
    ∃ value k', Write.effect k (.tty c) choice = .returning value k' ∧
      NonblockingWriteOutcome k args c.ttyId c.space choice.toAnswers value k' := by
  have bound : c.bound = nonblockingTtyWriteCount args.arg3.toNat
      (c.space.readPrefix k.backing .read args.arg2.toNat args.arg3.toNat).bytes.length := by
    rw [c.bound_eq, c.readablePrefix_eq, nb, request, buffer]; rfl
  cases choice with
  | wouldBlock _ => exact ⟨_, _, rfl, .wouldBlock⟩
  | outOfMemory h => exact ⟨_, _, rfl, .noMemory (request ▸ h)⟩
  | blocking h => simp [nb] at h
  | nonblockingFull _ h => exact ⟨_, _, rfl, .full (bound ▸ h)⟩
  | nonblockingEmpty _ zero =>
    change ∃ v k', (if c.request ≠ 0 ∧ c.bound = 0 then _ else _) = _ ∧ _
    by_cases empty : c.request = 0
    · simp only [empty, ne_eq, not_true_eq_false, false_and, ite_false, zero]
      exact ⟨_, _, rfl, .empty (request ▸ empty)⟩
    · rw [ite_eq_left ⟨empty, zero⟩]
      exact ⟨_, _, rfl, .unreadable (request ▸ empty) (bound ▸ zero)⟩
  | nonblockingWritten _ room =>
    let bytes := (c.space.readPrefix k.backing .read args.arg2.toNat args.arg3.toNat).bytes
    have le : room.count ≤ nonblockingTtyWriteCount args.arg3.toNat bytes.length := bound ▸ room.bounded
    have cap : room.count ≤ args.arg3.toNat ∧ room.count ≤ bytes.length := by
      simp only [nonblockingTtyWriteCount] at le
      split at le
      · omega
      · split at le <;> omega
    have bytesEq := readPrefix_take c.space k.backing .read room.count args.arg3.toNat
      args.arg2.toNat cap.1
    have length : (bytes.take room.count).length = room.count := by rw [List.length_take, Nat.min_eq_left cap.2]
    refine ⟨_, _, ?_, .written room.count room.positive le⟩
    change Effect.returning (BitVec.ofNat 64
      (c.space.readPrefix k.backing .read c.buffer room.count).bytes.length)
      (k.modifyTty c.ttyId fun t => t.writeOutput
        (c.space.readPrefix k.backing .read c.buffer room.count).bytes) = _
    rw [buffer, bytesEq]
    change Effect.returning (BitVec.ofNat 64 (bytes.take room.count).length) _ = _
    rw [length]
    simp [writeKernel]

private theorem NonblockingWriteOutcome.kept {k args tty space answers value next}
    (outcome : NonblockingWriteOutcome k args tty space answers value next) :
    next.current = k.current ∧ next.tasks = k.tasks ∧ next.spaces = k.spaces ∧
      next.backing = k.backing ∧ next.processes = k.processes ∧
      next.allKvmReferenced = k.allKvmReferenced ∧ next.currentTask? = k.currentTask? := by
  cases outcome with
  | written | empty =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, writeKernel_allKvmReferenced _ _ _ _, rfl⟩
  | outside | wouldBlock | noMemory | unreadable | full =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem write_nonblocking_every {k : KernelData} {args : RawArguments} {tty : TtyId}
    {space : AddressSpace} (ready : NonblockingWriteReady k args tty space) (answers : List Answer) :
    (∃ err, Syscalls.execute k Write.number args answers cpu = .error (.input err)) ∨
    ∃ value next, NonblockingWriteOutcome k args tty space answers value next ∧
      Syscalls.execute k Write.number args answers cpu = .ok ⟨.returns value, next, []⟩ := by
  obtain ⟨table, entry, file, terminal, ht, he, hf, target, writable, nb, terminalFound, master⟩ :=
    ready.descriptor
  have present : k.currentTask?.isSome = true := by
    have selected := ready.selected
    cases found : k.currentTask? with
    | none => simp [KernelData.currentSpace?, found] at selected
    | some _ => rfl
  let ctx : Context := ⟨k, answers, [], some [], cpu⟩
  have finish {value next used rest} (outcome : NonblockingWriteOutcome k args tty space used value next)
      (encoding : answers = used ++ rest)
      (ran : (Write.execute (Write.Arguments.decode args)).run ctx =
        .ok (.returns value, ⟨next, rest, [], some [], cpu⟩)) :
      (∃ err, Syscalls.execute k Write.number args answers cpu = .error (.input err)) ∨
      ∃ value next, NonblockingWriteOutcome k args tty space answers value next ∧
        Syscalls.execute k Write.number args answers cpu = .ok ⟨.returns value, next, []⟩ := by
    obtain ⟨_, _, _, _, _, kvm, task⟩ := outcome.kept
    have result := runOutcome_release_rest k next answers rest _ value
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran)
      (kvm.trans ready.kvm) (task ▸ present)
    cases rest with
    | nil =>
      simp only [List.append_nil] at encoding
      subst used
      exact .inr ⟨_, _, outcome, result⟩
    | cons _ _ => exact .inl ⟨.extra, result⟩
  cases range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat with
  | false =>
    exact finish (.outside range) rfl (write_execute_run_outside _ _ _ table entry file space tty
      ht he hf target writable ready.selected range)
  | true =>
    obtain ⟨c, rfl, rfl, buffer, request, rfl, dispatch⟩ :=
      write_execute_run_of_access (growths := some []) (cpu := cpu) k args answers table entry file
        space tty terminal ht he hf target writable terminalFound master ready.selected range
    let check := fun window => checkUserAccess .read c.buffer (min window (c.readablePrefix + 1))
    have checks (n) (hn : n ≤ min c.request maxRwCount) (rest) :
        (check n).run ⟨k, rest, [], some [], cpu⟩ = .ok ((), ⟨k, rest, [], some [], cpu⟩) := by
      apply checkUserAccess_run_of_ok
      rw [buffer]
      apply ready.access range
      simp only [ttyWriteWindow, c.readablePrefix_eq, buffer, request] at *
      omega
    rcases ttyWriteChoice_run_nonblocking nb c.request c.bound check k answers checks with
      ⟨err, kind, refused⟩ | ⟨choice, rest, parsed, encoding⟩
    · have ran : (Write.execute (Write.Arguments.decode args)).run ctx = .error (.input err) := by
        dsimp only [ctx]
        rw [dispatch, StateT.run_bind, refused]; rfl
      exact .inl ⟨err, runOutcome_release_error k answers _ _
        (growingStacks_run_refused _ _ _ (by rcases kind with rfl | rfl <;> intro a b c d h <;> cases h) ran)⟩
    · obtain ⟨value, next, effect, outcome⟩ := nonblocking_effect k c args request buffer nb choice
      apply finish outcome encoding
      change (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ = _
      rw [dispatch, StateT.run_bind, parsed]
      change (Outcome.returns <$> applyEffect (Write.effect k (.tty c) choice)).run _ = _
      rw [effect]
      rfl

theorem write_nonblocking_reply_exists {k : KernelData} {args : RawArguments} {tty : TtyId}
    {space : AddressSpace} (ready : NonblockingWriteReady k args tty space) (cpu : CpuInfo) :
    ∃ answers value, NonblockingWriteOutcome k args tty space answers value k ∧
      Syscalls.execute k Write.number args answers cpu = .ok ⟨.returns value, k, []⟩ := by
  obtain ⟨table, entry, file, terminal, ht, he, hf, target, writable, nb, terminalFound, master⟩ :=
    ready.descriptor
  have present : k.currentTask?.isSome = true := by
    have selected := ready.selected
    cases found : k.currentTask? with
    | none => simp [KernelData.currentSpace?, found] at selected
    | some _ => rfl
  have finish {answers value} (outcome : NonblockingWriteOutcome k args tty space answers value k)
      (ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
        .ok (.returns value, ⟨k, [], [], some [], cpu⟩)) :
      ∃ answers value, NonblockingWriteOutcome k args tty space answers value k ∧
        Syscalls.execute k Write.number args answers cpu = .ok ⟨.returns value, k, []⟩ :=
    ⟨_, _, outcome, runOutcome_release_rest k k answers [] _ value
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran) ready.kvm present⟩
  cases range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat with
  | false => exact finish (.outside range) (write_execute_run_outside _ _ _ table entry file space
      tty ht he hf target writable ready.selected range)
  | true =>
    apply finish .wouldBlock
    obtain ⟨c, _, _, _, _, rfl, dispatch⟩ :=
      write_execute_run_of_access (growths := some []) (cpu := cpu) k args [.error Errno.EAGAIN]
        table entry file space tty terminal ht he hf target writable terminalFound master
        ready.selected range
    rw [dispatch, StateT.run_bind, ttyWriteChoice_run_wouldBlock nb]
    rfl

theorem PendingCall.reply_write_nonblocking_every {img : Image KernelData} {K : Knows}
    {L : Lifting img K} {x : State img} {t : Tid} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (quiet : CurrentQuiet x.machine.external) (number : callNumber regs = Write.number)
    {tty : TtyId} {space : AddressSpace}
    (ready : NonblockingWriteReady x.machine.external (callArguments regs) tty space)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (handler : ¬HandlerAt x.machine.external t a)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨ ∃ value next,
      NonblockingWriteOutcome x.machine.external (callArguments regs) tty space answers value next ∧
      ∃ scope z, ReturnedRegs regs value scope ∧ CallReturns L x answers t f cont s body next scope z := by
  rcases write_nonblocking_every (cpu := profileCpu) ready answers with
    ⟨err, refused⟩ | ⟨value, next, outcome, ran⟩
  · exact .inl (hp.reply_input quiet (number ▸ refused))
  · obtain ⟨hc, ht, hs, hbck, hp', _, _⟩ := outcome.kept
    exact .inr ⟨_, _, outcome,
      hp.reply_memory_ok h quiet number ran ⟨hc, ht, hs, .of_backing hbck⟩ hp' outcome.restart hF
        hb haddr handler⟩

end LinuxUserProofs.VM
