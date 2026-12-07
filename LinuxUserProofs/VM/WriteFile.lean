import LinuxUserProofs.VM.WriteFileChoice
import LinuxUserProofs.VM.FileWriteFrame
import LinuxUserProofs.VM.StackGrowth
import LinuxUserProofs.VM.Poll
import LinuxUserProofs.VM.ReadFile

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {k : KernelData} {table : FileTable} {args : RawArguments}
  {c : Write.FileTarget.Context k table} {r : WriteRegularContext k c.toTransfer}
  {cpu : CpuInfo} {growths : Option (List (AddressSpaceId × Nat))}

structure RegularWriteReady (k : KernelData) (args : RawArguments) {table : FileTable}
    (c : Write.FileTarget.Context k table) (r : WriteRegularContext k c.toTransfer) : Prop where
  tableFound : k.currentFileTable? = some table
  selected : k.currentSpace? = some c.space
  descriptor : c.descriptor = (args.arg1.setWidth 32).toNat
  buffer : c.buffer = args.arg2.toNat
  count : c.request = args.arg3.toNat
  range : AddressSpace.isUserRange c.buffer c.request = true
  modeled : reachesDevtmpfsFile c.metadata = false
  directIo : (c.openFile.hasFlag OpenFlags.O_DIRECT &&
    !(implementationOf c.metadata).any (·.buffersDirectIo)) = false
  immutableAllowed : c.metadata.immutable = false ∨
    ∃ implementation, implementationOf c.metadata = some implementation ∧
      implementation.refusesImmutable = false
  task : ∃ t, k.currentTask? = some t ∧ t.credentials = c.credentials
  limit : ∃ p, k.currentProcess? = some p ∧ p.limits.get? RLIMIT_FSIZE = some c.limit
  ceiling : 0 < c.request → r.effectivePosition < writeMaximum c.openFile c.metadata.maxBytes.toOption
  sealsAllow : sealRefuses c.metadata.seals r.size r.effectivePosition
    (truncatedCount c.openFile c.metadata.maxBytes.toOption c.limit r.effectivePosition c.request) = false
  identities : k.hostFacts.fileIdentitiesMapped = .known true
  access : ∀ n, n ≤ c.request → AccessOk k .read c.buffer n
  frame : FileWriteInvariant k c.file r.size r.pages
  kvm : NoKvm k

theorem gapOnDirectTransfer_of_regular (call : String) (file : FileContext k table)
    (kind : file.metadata.kind = .regular)
    (directIo : (file.openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf file.metadata).any (·.buffersDirectIo)) = false) :
    gapOnDirectTransfer call file = pure () := by
  simp only [gapOnDirectTransfer, kind, reduceBEq, Bool.true_and, directIo,
    Bool.false_eq_true, ↓reduceIte]

theorem immutableRefusal_of_allowed (call : String) (metadata : FileMetadata)
    (allowed : metadata.immutable = false ∨
      ∃ implementation, implementationOf metadata = some implementation ∧
        implementation.refusesImmutable = false) :
    immutableRefusal? call metadata = pure none := by
  rcases allowed with mutable | ⟨implementation, found, accepts⟩
  · simp [immutableRefusal?, mutable]
  · by_cases immutable : metadata.immutable = true <;>
      simp [immutableRefusal?, immutable, found, accepts]

private theorem writeKnown_selected {transfer : WriteTransferContext}
    (known : WriteKnownContext k transfer) : writeKnownContext? k transfer = some known := by
  obtain ⟨size, pages, kind, found⟩ := known
  unfold writeKnownContext?
  split
  · split
    · rename_i n ps eq
      rw [found] at eq
      cases eq; rfl
    all_goals rename_i eq; rw [found] at eq; cases eq
  all_goals rename_i contra; rw [kind] at contra; cases contra

private theorem writeRegular_selected {transfer : WriteTransferContext}
    (regular : WriteRegularContext k transfer) :
    writeRegularContext? k transfer regular.toWriteKnownContext = some regular := by
  obtain ⟨known, limit, prefixLen, prefixEq, bound, boundEq⟩ := regular
  subst prefixLen bound
  simp [writeRegularContext?, limit]

private theorem RegularWriteReady.separate (h : RegularWriteReady k args c r) :
    r.sourceFollowsTarget = false := by
  obtain ⟨task, found, _⟩ := h.task
  have space := h.selected
  simp only [KernelData.currentSpace?, found, Option.bind_some] at space
  have mem := space_mem_of_found space
  unfold WriteKnownContext.sourceFollowsTarget sourceFollowsFile
  apply Bool.and_eq_false_iff.mpr
  right
  apply List.any_eq_false.mpr
  rintro ⟨i, m⟩ member
  have apart := h.frame.unmapped (task.space, c.space) mem (i, m) member
  cases kind : m.kind <;> cases state : m.fileState <;> simp only [kind, state] <;> try decide
  all_goals
    have no {p : AddressSpace.FilePage} (eq : m.kind.filePage? = some p) :
        (p.file == c.toTransfer.file) = false := by
      exact beq_eq_false_iff_ne.mpr (apart p eq)
    rw [no (by rw [kind]; rfl)]
    simp

private theorem RegularWriteReady.noRefusal (h : RegularWriteReady k args c r)
    (answers : List Answer) :
    (r.toWriteKnownContext.refusal? "write" c.metadata c.credentials).run
      ⟨k, answers, [], growths, cpu⟩ = .ok (none, ⟨k, answers, [], growths, cpu⟩) := by
  have check := checkUserAccess_run_of_ok (growths := growths) (cpu := cpu) k .read c.buffer
    (min c.request (min maxRwCount (min (fileSizeAvailable c.limit r.effectivePosition c.request)
      (growSealAvailable c.metadata.seals r.size r.effectivePosition
        (truncatedCount c.openFile c.metadata.maxBytes.toOption c.limit r.effectivePosition c.request)))))
    answers (h.access _ (Nat.min_le_left _ _))
  have ceiling : ¬(0 < c.request ∧ writeMaximum c.openFile c.metadata.maxBytes.toOption ≤ r.effectivePosition) :=
    fun ⟨pos, le⟩ => Nat.not_le_of_gt (h.ceiling pos) le
  have limitPassed : ¬FileSizeExceeded c.limit r.effectivePosition c.request := r.limitPassed
  have past : (limitRefusal? c.metadata c.openFile c.limit r.effectivePosition c.request) =
      pure none := by simp [limitRefusal?, limitPassed, ceiling]
  change (writeRefusal? k "write" c.metadata c.credentials c.file c.openFile c.limit c.metadata.seals
    r.size r.effectivePosition c.request r.sourceFollowsTarget (checkUserAccess .read c.buffer)).run _ = _
  unfold writeRefusal?
  rw [past]
  simp only [pure_bind, h.sealsAllow, h.separate, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
  rw [check]
  rfl

theorem RegularWriteReady.dispatch (h : RegularWriteReady k args c r) (answers : List Answer) :
    (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
      ((do let choice ← writeTransferChoice "write" .current k c.toTransfer c.metadata (some r)
           Outcome.returns <$> applyEffect (Write.effect k (.file c) choice)) : SysM Outcome).run
        ⟨k, answers, [], growths, cpu⟩ := by
  rw [write_dispatch_file c args answers h.tableFound h.selected h.descriptor h.buffer h.count h.range]
  obtain ⟨task, found, creds⟩ := h.task
  obtain ⟨process, proc, lim⟩ := h.limit
  have limit := resourceLimit_run (growths := growths) (cpu := cpu) k answers [] process c.limit proc lim
  have writable : c.openFile.writable? = some ⟨c.writable⟩ := by simp [OpenFile.writable?, c.writable]
  have kind : c.metadata.kind = .regular := r.regular
  have node : c.metadata.kind.specialDevice?.isSome = false := by rw [kind]; rfl
  have direct := gapOnDirectTransfer_of_regular "write" c.toFileContext kind h.directIo
  have immutable := immutableRefusal_of_allowed "write" c.metadata h.immutableAllowed
  unfold Write.executeFile
  simp only [fileContext_selected c.toFileContext, gapOnDeviceNodeOrDevtmpfsFile, node, h.modeled,
    Bool.false_eq_true, ↓reduceIte, pure_bind, writable]
  split
  rotate_left
  · rename_i absent
    have valid : TransferRangeValid c.openFile.offset args.arg3.toNat := h.count ▸ c.rangeValid
    simp [transferRange?, valid] at absent
    exact False.elim (absent ⟨True.intro⟩)
  rename_i valid available
  simp only [kind, reduceBEq, Bool.false_eq_true, ↓reduceIte, direct, immutable, pure_bind,
    StateT.run_bind, limit]
  have current : getCurrentTask.run ⟨k, answers, [], growths, cpu⟩ =
      .ok (task, ⟨k, answers, [], growths, cpu⟩) := by
    simp [getCurrentTask, StateT.run_bind, StateT.run_get, found]
    rfl
  change getCurrentTask.run _ >>= _ = _
  rw [current]
  have eq : ({ c.toFileContext with
      space := c.space, limit := c.limit, credentials := task.credentials
      buffer := args.arg2.toNat, request := args.arg3.toNat, writable := c.writable
      rangeValid := valid.down } : Write.FileTarget.Context k table) = c := by
    cases c
    simp_all
    exact ⟨h.buffer.symm, h.count.symm⟩
  rw [show ∀ {α β : Type} (a : α) (f : α → Except Stop β), (Except.ok a >>= f) = f a from fun _ _ => rfl]
  rw [eq, creds, writeKnown_selected r.toWriteKnownContext]
  simp only [StateT.run_bind, h.noRefusal, writeRegular_selected r]
  rfl

theorem writeRegular_unique {transfer : WriteTransferContext} (a b : WriteRegularContext k transfer) :
    a = b := by
  have known := Option.some.inj ((writeKnown_selected a.toWriteKnownContext).symm.trans
    (writeKnown_selected b.toWriteKnownContext))
  apply Option.some.inj
  rw [← writeRegular_selected a, ← writeRegular_selected b, known]

theorem RegularWriteReady.positive_bound (h : RegularWriteReady k args c r)
    (request : 0 < c.request) (readable : 0 < r.readablePrefix) : 0 < r.bound := by
  have limit := r.limitPassed
  change ¬FileSizeExceeded c.limit r.effectivePosition c.request at limit
  have space : 0 < fileSizeAvailable c.limit r.effectivePosition c.request := by
    unfold FileSizeExceeded fileSizeExceeded at limit
    unfold fileSizeAvailable
    by_cases unlimited : c.limit.soft = -1
    · simp [unlimited, request]
    · simp only [show (c.limit.soft == -1) = false from beq_eq_false_iff_ne.mpr unlimited, Bool.false_eq_true, ↓reduceIte]
      simp [request] at limit
      exact Nat.sub_pos_of_lt (limit unlimited)
  have cap : 0 < maxRwCount := by decide
  have amount : 0 < truncatedCount c.openFile c.metadata.maxBytes.toOption c.limit r.effectivePosition c.request := by
    unfold truncatedCount
    have := h.ceiling request
    omega
  have seals := h.sealsAllow
  simp [sealRefuses, amount] at seals
  rw [r.bound_eq]
  change 0 < min c.request (min maxRwCount (min (fileSizeAvailable c.limit r.effectivePosition c.request)
    (min (growSealAvailable c.metadata.seals r.size r.effectivePosition
      (truncatedCount c.openFile c.metadata.maxBytes.toOption c.limit r.effectivePosition c.request))
      r.readablePrefix)))
  have grow := Nat.pos_of_ne_zero seals.2
  omega

end LinuxUserProofs.VM
