import LinuxUserProofs.VM.Read
import LinuxUserProofs.VM.Close

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {cpu : CpuInfo} {growths : Option (List (AddressSpaceId × Nat))}

theorem file_read_whole (size : Nat) (ps : Std.TreeMap Nat BackingStore.PageId compare) (b : BackingStore) :
    (FileContents.known size ps).read b 0 size = some ((List.range size).map (FileContents.byte ps b)) := by
  simp [FileContents.read]

theorem read_regular_separate_of_anonymous {k : KernelData} {context : ReadTransferContext}
    (regular : ReadRegularContext k context)
    (anonymous : ∀ page mapping, context.space.mapping? page = some mapping →
      context.buffer < (page + 1) * BackingStore.pageSize →
      page * BackingStore.pageSize < context.buffer + context.request →
      mapping.kind = .privateAnonymous) : regular.destinationFollowsSource = false := by
  unfold ReadRegularContext.destinationFollowsSource
  apply Bool.and_eq_false_iff.mpr
  right
  apply List.any_eq_false.mpr
  intro pair member
  rcases pair with ⟨page, mapping⟩
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have selected : context.space.mapping? page = some mapping := by
    simp only [AddressSpace.mappings, Std.TreeMap.getElem?_filterMap'] at found
    unfold AddressSpace.mapping?
    simp only [Std.TreeMap.get?_eq_getElem?]
    cases data : context.space.pages[page]? <;>
      cases region : context.space.region? page <;>
      simp [data, region, bind, Option.bind, pure] at found ⊢
    exact found
  by_cases overlap : max context.buffer (page * BackingStore.pageSize) <
      min (context.buffer + context.request) ((page + 1) * BackingStore.pageSize)
  · have kind := anonymous page mapping selected (by omega) (by omega)
    simp [kind]
  · cases kind : mapping.kind <;> simp [kind, shownFileBytes, overlap]

private theorem selected_regular {k : KernelData} {context : ReadTransferContext}
    (regular : ReadRegularContext k context) : readRegularContext? k context = some regular := by
  rcases regular with ⟨size, pages, kind, contents, bound, boundEq⟩
  subst bound
  unfold readRegularContext?
  split
  · split
    · rename_i size' pages' found
      rw [contents] at found
      cases found
      rfl
    · rename_i _ found
      rw [contents] at found
      cases found
    · rename_i found
      rw [contents] at found
      cases found
  all_goals rename_i impossible
  all_goals exact False.elim (by rw [kind] at impossible; cases impossible)

theorem fileContext_selected {k : KernelData} {table : FileTable} (c : FileContext k table) :
    fileContext? k c.toDescriptorContext = some c := by
  unfold fileContext?
  split
  · rename_i file' target
    rw [c.targetIsFile] at target
    cases target
    split
    · rename_i metadata found
      rw [c.metadataPresent] at found
      cases found
      rfl
    · rename_i found
      rw [c.metadataPresent] at found
      cases found
  all_goals
    rename_i impossible
    rw [c.targetIsFile] at impossible
    cases impossible

private theorem read_dispatch_direct_guard (k : KernelData) (args : Read.Arguments) (answers : List Answer)
    {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = args.descriptor.toNat)
    (buffer : c.buffer = args.buffer.toNat) (request : c.request = args.count.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk k .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request)) :
    (Read.execute args).run ⟨k, answers, [], growths, cpu⟩ =
      if c.openFile.hasFlag OpenFlags.O_DIRECT &&
          !(implementationOf c.metadata).any (·.buffersDirectIo) then
        .error (.gap "read through an O_DIRECT description")
      else ((do
        let choice ← readTransferChoice "read" .current k c.toTransfer (some regular)
        Outcome.returns <$> Read.effect k (.file c) choice) : SysM Outcome).run
          ⟨k, answers, [], growths, cpu⟩ := by
  have desc := descriptorContext_run k table c.descriptor c.entry c.openFile
    (⟨k, answers, [], growths, cpu⟩ : Context) c.descriptorPresent c.openFilePresent
  have file : fileContext? k c.toDescriptorContext = some c.toFileContext := by
    exact fileContext_selected _
  have readable : c.openFile.readable? = some ⟨c.readable⟩ := by
    simp [OpenFile.readable?, c.readable]
  have kind := regular.regular
  change c.metadata.kind = .regular at kind
  have notDevice : c.metadata.kind.specialDevice?.isSome = false := by
    rw [kind]
    rfl
  have past := checkUserAccess_run_of_ok (growths := growths) (cpu := cpu)
    k .write c.buffer _ answers access
  simp only [Read.execute, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure,
    spaceFound, ← descriptor, desc]
  simp only [checkRead, readable, transferSupport, c.targetIsFile, OpenTarget.properties,
    ← buffer, ← request, userRange, dite_true, pure_bind]
  unfold FileOperations.read
  split <;> rename_i target <;> rw [c.targetIsFile] at target <;> try (cases target; done)
  cases target
  unfold Read.executeFile
  simp only [file, gapOnDeviceNodeOrDevtmpfsFile, notDevice, notDevtmpfs, Bool.false_eq_true,
    ↓reduceIte, pure_bind, readable]
  split
  rotate_left
  · rename_i absent
    have validRaw : TransferRangeValid c.openFile.offset args.count.toNat := by
      rw [← request]
      exact c.rangeValid
    simp [transferRange?, validRaw] at absent
    exact False.elim (absent ⟨True.intro⟩)
  rename_i valid available
  have contextEq : ({ toFileContext := c.toFileContext, space := c.space, buffer := args.buffer.toNat, request := args.count.toNat, readable := c.readable, rangeValid := valid.down } : Read.FileTarget.Context k table) = c := by
    cases c
    simp_all
  rw [contextEq]
  cases direct : c.openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf c.metadata).any (·.buffersDirectIo) with
  | false =>
    simp only [gapOnDirectTransfer, kind, direct, reduceBEq, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, pure_bind, selected_regular regular, Option.any_some, separate]
    change ((do
      let _ ← regular.checkDestination
      let choice ← readTransferChoice "read" .current k c.toTransfer (some regular)
      Outcome.returns <$> Read.effect k (.file c) choice) : SysM Outcome).run _ = _
    rw [StateT.run_bind]
    change (checkUserAccess .write c.buffer _).run _ >>= _ = _
    change (checkUserAccess .write c.buffer (transferBound c.toTransfer.request (regular.size - c.toTransfer.position) c.toTransfer.request)).run _ = _ at past
    rw [past]
    rfl

  | true =>
    simp only [gapOnDirectTransfer, kind, direct, reduceBEq, Bool.true_and, ↓reduceIte,
      StateT.run_bind] <;> rfl

theorem read_dispatch (k : KernelData) (args : Read.Arguments) (answers : List Answer)
    {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = args.descriptor.toNat)
    (buffer : c.buffer = args.buffer.toNat) (request : c.request = args.count.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (direct : c.openFile.hasFlag OpenFlags.O_DIRECT = false)
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk k .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request)) :
    (Read.execute args).run ⟨k, answers, [], growths, cpu⟩ =
      ((do let choice ← readTransferChoice "read" .current k c.toTransfer (some regular)
           Outcome.returns <$> Read.effect k (.file c) choice) : SysM Outcome).run
        ⟨k, answers, [], growths, cpu⟩ := by
  simpa only [direct, Bool.false_and, Bool.false_eq_true, ite_false] using
    (read_dispatch_direct_guard (growths := growths) (cpu := cpu) k args answers c regular tableFound
      spaceFound descriptor buffer request userRange notDevtmpfs separate access)

private theorem read_choice_every (k : KernelData) {table : FileTable}
    (c : Read.FileTarget.Context k table) (regular : ReadRegularContext k c.toTransfer)
    (answers : List Answer) :
    (∃ err, NotGrowth err ∧ (readTransferChoice "read" .current k c.toTransfer (some regular)).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ choice rest, (readTransferChoice "read" .current k c.toTransfer (some regular)).run
      ⟨k, answers, [], growths, cpu⟩ = .ok (choice, ⟨k, rest, [], growths, cpu⟩) := by
  cases answers with
  | nil => exact Or.inl ⟨.missing, (by intro a b c d h; cases h), rfl⟩
  | cons answer rest =>
    cases answer with
    | flag b => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
    | bytes bs => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
    | yield => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
    | ok => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
    | interrupt => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
    | error e =>
      cases failure : ReadError.ofErrno? e with
      | none =>
        left
        refine ⟨.invalid, (by intro a b c d h; cases h), ?_⟩
        simp only [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
          getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
          pure, StateT.pure, Except.pure, Except.bind, failure]
        rfl
      | some f =>
        by_cases refused : c.toTransfer.request = 0 ∧ (f != .io) = true
        · left
          refine ⟨.invalid, (by intro a b c d h; cases h), ?_⟩
          simp [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
            pure, StateT.pure, Except.pure, Except.bind, failure, refused]
          rfl
        · simp [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
            pure, StateT.pure, Except.pure, Except.bind, failure, refused]
          split
          · exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
          · exact Or.inr ⟨.failedBeforeTransfer f, rest, rfl⟩
    | value count =>
      by_cases bounded : count ≤ regular.bound
      · cases rest with
        | nil =>
          left
          refine ⟨.missing, (by intro a b c d h; cases h), ?_⟩
          simp only [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
            pure, StateT.pure, Except.pure, Except.bind, bounded, ↓reduceDIte]
          rfl
        | cons answer rest =>
          simp only [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
            pure, StateT.pure, Except.pure, Except.bind, bounded, ↓reduceDIte]
          cases answer with
          | error e =>
            by_cases refused : (decide (c.toTransfer.request = 0) || faultsAtFirstByte
                c.toTransfer.request regular.size c.toTransfer.position regular.bound) = true
            · left
              refine ⟨.invalid, (by intro a b c d h; cases h), ?_⟩
              simp only [refused, ↓reduceIte]
              rfl
            by_cases fault : e = Errno.EFAULT
            · right
              refine ⟨.stoppedDuringTransfer ⟨regular, ⟨count, bounded⟩⟩, rest, ?_⟩
              simp only [refused, fault, ↓reduceDIte]
              rfl
            · left
              refine ⟨.invalid, (by intro a b c d h; cases h), ?_⟩
              simp only [refused, fault, ↓reduceDIte]
              rfl
          | ok =>
            split
            · exact Or.inr ⟨_, rest, rfl⟩
            split
            · exact Or.inr ⟨_, rest, rfl⟩
            · exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
          | flag b => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
          | interrupt => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
          | value n => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
          | bytes bs => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
          | yield => exact Or.inl ⟨.invalid, (by intro a b c d h; cases h), rfl⟩
      · left
        refine ⟨.invalid, (by intro a b c d h; cases h), ?_⟩
        simp only [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
          getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
          pure, StateT.pure, Except.pure, Except.bind, bounded, ↓reduceDIte]
        rfl

theorem readTransferBytes_length_le (k : KernelData) {context : ReadTransferContext}
    (regular : ReadRegularContext k context) {count : Nat} (bounded : count ≤ regular.bound) :
    (readTransferBytes k regular count).length ≤ context.request ∧
      (readTransferBytes k regular count).length ≤
        (context.space.readPrefix k.backing .write context.buffer context.request).bytes.length := by
  have bound := regular.bound_eq
  simp only [readTransferBytes, FileContents.read, Option.getD_some, List.length_map,
    List.length_range]
  unfold transferBound at bound
  omega

private theorem read_effect_every (k : KernelData) {table : FileTable}
    (c : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k c)
    (answers : List Answer) (hkvm : NoKvm k)
    (selected : k.currentSpace? = some c.space)
    (nofile : NoFilePages c.space c.buffer c.request)
    (allocated : WritablePrefixAllocated k c.buffer c.request) :
    (Read.effect k (.file c) choice).run ⟨k, answers, [], growths, cpu⟩ = .error (.input .invalid) ∨
    ∃ value k', NoKvm k' ∧ k'.currentTask? = k.currentTask? ∧
      (Read.effect k (.file c) choice).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (value, ⟨k', answers, [], growths, cpu⟩) := by
  have present : k.currentTask?.isSome = true := by
    cases found : k.currentTask? with
    | none => simp [KernelData.currentSpace?, found] at selected
    | some task => rfl
  obtain ⟨task, found⟩ := Option.isSome_iff_exists.mp present
  have space : k.space? task.space = some c.space := by
    simpa [KernelData.currentSpace?, found] using selected
  have copy {r : ReadRegularContext k c.toTransfer} {n : Nat} (hn : n ≤ r.bound) :
      k.copyToUser c.buffer (readTransferBytes k r n) =
        (c.space.writeBytes k.backing c.buffer (readTransferBytes k r n)).map
          (fun b => {k with backing := b}) := by
    have size : (readTransferBytes k r n).length ≤ c.request := by
      simp only [readTransferBytes, FileContents.read, Option.getD_some, List.length_map,
        List.length_range]
      have bounded : r.bound ≤ c.request := by rw [r.bound_eq]; exact Nat.min_le_left _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hn bounded)
    exact copyToUser_of_noFile found space (nofile.sub (Nat.le_refl _) (by omega))
  have target : ∀ o, c.openFile.target ≠ .driver (.kvm o) := by
    intro o
    rw [c.targetIsFile]
    exact nofun
  cases choice with
  | failedBeforeTransfer failure => exact Or.inr ⟨_, _, hkvm, rfl, rfl⟩
  | transferred success =>
    have copied := copy success.count.bounded
    cases written : c.space.writeBytes k.backing c.buffer
        (readTransferBytes k success.regular success.count.val) with
    | none =>
      have writes := writeBytes_isSome_of_writable selected allocated nofile
        (readTransferBytes_length_le k success.regular success.count.bounded).1
        (readTransferBytes_length_le k success.regular success.count.bounded).2
      rw [written] at writes
      contradiction
    | some backing =>
      rw [written] at copied
      right
      refine ⟨BitVec.ofNat 64 success.count.val, _, noKvm_setOpenFileOffset (k := {k with backing}) ⟨hkvm.files, hkvm.vms⟩ c.entry.openFileId c.openFile (c.openFile.offset + success.count.val) target, rfl, ?_⟩
      change ((do
        let some kernel := k.copyToUser c.buffer (readTransferBytes k success.regular success.count.val)
          | throw .copyFaultWithinWritablePrefix
        applyEffect (.returning (BitVec.ofNat 64 success.count.val)
          (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + success.count.val)))) : SysM (BitVec 64)).run _ = _
      rw [copied]
      rfl
  | stoppedDuringTransfer stopped =>
    have copied := copy stopped.copied.property
    cases written : c.space.writeBytes k.backing c.buffer
        (readTransferBytes k stopped.regular stopped.copied.val) with
    | none =>
      have writes := writeBytes_isSome_of_writable selected allocated nofile
        (readTransferBytes_length_le k stopped.regular stopped.copied.property).1
        (readTransferBytes_length_le k stopped.regular stopped.copied.property).2
      rw [written] at writes
      contradiction
    | some backing =>
      rw [written] at copied
      by_cases zero : stopped.copied.val = 0
      · right
        refine ⟨Errno.EFAULT.result, {k with backing}, ⟨hkvm.files, hkvm.vms⟩, rfl, ?_⟩
        change ((do
          let some kernel := k.copyToUser c.buffer (readTransferBytes k stopped.regular stopped.copied.val)
            | throw .copyFaultWithinWritablePrefix
          if stopped.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
          else applyEffect (.returning (BitVec.ofNat 64 stopped.copied.val)
            (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + stopped.copied.val)))) : SysM (BitVec 64)).run _ = _
        rw [copied]
        simp only [Option.map_some, zero, ↓reduceIte]
        rfl
      · right
        refine ⟨BitVec.ofNat 64 stopped.copied.val, _, noKvm_setOpenFileOffset (k := {k with backing}) ⟨hkvm.files, hkvm.vms⟩ c.entry.openFileId c.openFile (c.openFile.offset + stopped.copied.val) target, rfl, ?_⟩
        change ((do
          let some kernel := k.copyToUser c.buffer (readTransferBytes k stopped.regular stopped.copied.val)
            | throw .copyFaultWithinWritablePrefix
          if stopped.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
          else applyEffect (.returning (BitVec.ofNat 64 stopped.copied.val)
            (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + stopped.copied.val)))) : SysM (BitVec 64)).run _ = _
        rw [copied]
        simp only [Option.map_some, zero, ↓reduceIte]
        rfl

theorem read_regular_every_of_direct_guard (k : KernelData) (args : RawArguments) (answers : List Answer)
    {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (buffer : c.buffer = args.arg2.toNat) (request : c.request = args.arg3.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (direct : (c.openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf c.metadata).any (·.buffersDirectIo)) = false)
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk k .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request))
    (noFile : NoFilePages c.space c.buffer c.request)
    (allocated : WritablePrefixAllocated k c.buffer c.request)
    (hkvm : NoKvm k) :
    (∃ err, Syscalls.execute k Read.number args answers cpu = .error (.input err)) ∨
    ∃ choice value k' rest, rest = [] ∧
      (readTransferChoice "read" .current k c.toTransfer (some regular)).run
        ⟨k, answers, [], some [], cpu⟩ = .ok (choice, ⟨k, rest, [], some [], cpu⟩) ∧
      (Read.effect k (.file c) choice).run ⟨k, rest, [], some [], cpu⟩ =
        .ok (value, ⟨k', rest, [], some [], cpu⟩) ∧
      Syscalls.execute k Read.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  have lookup : catalog.lookup Read.number = some (fun raw => growingStacks (Read.execute (Read.Arguments.decode raw))) := by rfl
  simp only [Syscalls.execute, lookup]
  have dispatch := read_dispatch_direct_guard (growths := some []) (cpu := cpu) k
    (Read.Arguments.decode args) answers c regular tableFound spaceFound descriptor buffer request userRange
    notDevtmpfs separate access
  simp only [direct, Bool.false_eq_true, ite_false] at dispatch
  rcases read_choice_every (growths := some []) (cpu := cpu) k c regular answers with
    ⟨err, notGrowth, rejected⟩ | ⟨choice, rest, parsed⟩
  · left
    refine ⟨err, runOutcome_release_error k answers _ _
      (growingStacks_run_refused _ ⟨k, answers, [], none, cpu⟩ _ notGrowth ?_)⟩
    rw [dispatch, StateT.run_bind, rejected]
    rfl
  · rcases read_effect_every (growths := some []) (cpu := cpu) k c choice rest hkvm spaceFound noFile
      allocated with
      rejected | ⟨value, k', kvm, current, finished⟩
    · left
      refine ⟨.invalid, runOutcome_release_error k answers _ _
        (growingStacks_run_refused _ ⟨k, answers, [], none, cpu⟩ _ (by intro a b c d h; cases h) ?_)⟩
      rw [dispatch, StateT.run_bind, parsed]
      change (Outcome.returns <$> Read.effect k (.file c) choice).run _ = _
      rw [StateT.run_map, rejected]
      rfl
    · have ran : (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
          .ok (.returns value, ⟨k', rest, [], some [], cpu⟩) := by
        rw [dispatch, StateT.run_bind, parsed]
        change (Outcome.returns <$> Read.effect k (.file c) choice).run _ = _
        rw [StateT.run_map, finished]
        rfl
      have present : k'.currentTask?.isSome = true := by
        rw [current]
        cases found : k.currentTask? with
        | none => simp [KernelData.currentSpace?, found] at spaceFound
        | some task => rfl
      have grown := growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran
      have released := runOutcome_release_rest k k' answers rest _ value grown kvm.allKvmReferenced present
      by_cases empty : rest = []
      · right
        refine ⟨choice, value, k', rest, empty, parsed, finished, ?_⟩
        simpa only [empty, ↓reduceIte] using released
      · left
        refine ⟨.extra, ?_⟩
        simpa only [empty, ↓reduceIte] using released

theorem read_regular_every (k : KernelData) (args : RawArguments) (answers : List Answer)
    {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (buffer : c.buffer = args.arg2.toNat) (request : c.request = args.arg3.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (direct : c.openFile.hasFlag OpenFlags.O_DIRECT = false)
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk k .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request))
    (noFile : NoFilePages c.space c.buffer c.request)
    (allocated : WritablePrefixAllocated k c.buffer c.request)
    (hkvm : NoKvm k) :
    (∃ err, Syscalls.execute k Read.number args answers cpu = .error (.input err)) ∨
    ∃ choice value k' rest, rest = [] ∧
      (readTransferChoice "read" .current k c.toTransfer (some regular)).run
        ⟨k, answers, [], some [], cpu⟩ = .ok (choice, ⟨k, rest, [], some [], cpu⟩) ∧
      (Read.effect k (.file c) choice).run ⟨k, rest, [], some [], cpu⟩ =
        .ok (value, ⟨k', rest, [], some [], cpu⟩) ∧
      Syscalls.execute k Read.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  exact read_regular_every_of_direct_guard (cpu := cpu) k args answers c regular tableFound spaceFound
    descriptor buffer request userRange notDevtmpfs (by simp only [direct, Bool.false_and])
    separate access noFile allocated hkvm

theorem read_regular_direct_guard_of_execute (k : KernelData) (args : RawArguments) (answers : List Answer)
    {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (buffer : c.buffer = args.arg2.toNat) (request : c.request = args.arg3.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk k .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request))
    {result : Result} (accepted : Syscalls.execute k Read.number args answers cpu = .ok result) :
    (c.openFile.hasFlag OpenFlags.O_DIRECT && !(implementationOf c.metadata).any (·.buffersDirectIo)) = false := by
  cases direct : c.openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf c.metadata).any (·.buffersDirectIo) with
  | false => rfl
  | true =>
    let body := Read.execute (Read.Arguments.decode args)
    let stop := Stop.gap "read through an O_DIRECT description"
    have rejected : body.run ⟨k, answers, [], some [], cpu⟩ = .error stop := by
      simpa only [direct, ↓reduceIte] using
        (read_dispatch_direct_guard (growths := some []) (cpu := cpu) k (Read.Arguments.decode args)
          answers c regular tableFound spaceFound descriptor buffer request userRange notDevtmpfs separate access)
    have stopped := growingStacks_run_error body ⟨k, answers, [], none, cpu⟩ stop rejected (by
      intro space start count remaining impossible
      change Stop.gap "read through an O_DIRECT description" = .input _ at impossible
      cases impossible)
    have lookup : catalog.lookup Read.number = some (fun raw => growingStacks (Read.execute (Read.Arguments.decode raw))) := by rfl
    simp only [Syscalls.execute, lookup] at accepted
    rw [runOutcome_release_error k answers (growingStacks body) stop stopped] at accepted
    cases accepted

private theorem read_choice_cpu (k : KernelData) {table : FileTable}
    (c : Read.FileTarget.Context k table) (regular : ReadRegularContext k c.toTransfer)
    (answers : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu₁ cpu₂ : CpuInfo) :
    ((readTransferChoice "read" .current k c.toTransfer (some regular)).run
      ⟨k, answers, [], growths, cpu₁⟩).map (fun p => (p.1, {p.2 with cpu := cpu₂})) =
    (readTransferChoice "read" .current k c.toTransfer (some regular)).run
      ⟨k, answers, [], growths, cpu₂⟩ := by
  cases answers with
  | nil => rfl
  | cons answer rest =>
    cases answer with
    | value count =>
      cases rest with
      | nil =>
        simp only [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
          getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
          pure, StateT.pure, Except.pure, Except.bind]
        repeat' first | rfl | (split <;> try dsimp only [bind, pure, StateT.bind, StateT.get, StateT.set, StateT.pure, Except.pure, Except.bind])
      | cons next tail =>
        cases next <;> (try rename_i bit; cases bit) <;>
          cases hcount : transferCount? count regular.bound (c.toTransfer.request = 0 ∨ regular.size ≤ c.toTransfer.position) <;>
          simp only [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
            pure, StateT.pure, Except.pure, Except.bind, hcount]
        all_goals repeat' first | rfl | (split <;> try dsimp only [bind, pure, StateT.bind, StateT.get, StateT.set, StateT.pure, Except.pure, Except.bind])
    | error error =>
      cases hfailure : ReadError.ofErrno? error <;>
       simp only [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
        getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
        pure, StateT.pure, Except.pure, Except.bind, hfailure]
      all_goals repeat' first | rfl | (split <;> try dsimp only [bind, pure, StateT.bind, StateT.get, StateT.set, StateT.pure, Except.pure, Except.bind])
    | flag bit => rfl
    | bytes bytes => rfl
    | yield => rfl
    | ok => rfl
    | interrupt => rfl

private theorem read_effect_cpu (k : KernelData) {table : FileTable}
    (c : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k c)
    (answers : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu₁ cpu₂ : CpuInfo) :
    ((Read.effect k (.file c) choice).run ⟨k, answers, [], growths, cpu₁⟩).map
        (fun p => (p.1, {p.2 with cpu := cpu₂})) =
      (Read.effect k (.file c) choice).run ⟨k, answers, [], growths, cpu₂⟩ := by
  cases choice with
  | failedBeforeTransfer failure => rfl
  | transferred success =>
    change (((do
      let some kernel := k.copyToUser c.buffer (readTransferBytes k success.regular success.count.val)
        | throw .copyFaultWithinWritablePrefix
      applyEffect (.returning (BitVec.ofNat 64 success.count.val)
        (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + success.count.val)))) : SysM (BitVec 64)).run _).map _ = ((do
      let some kernel := k.copyToUser c.buffer (readTransferBytes k success.regular success.count.val)
        | throw .copyFaultWithinWritablePrefix
      applyEffect (.returning (BitVec.ofNat 64 success.count.val)
        (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + success.count.val)))) : SysM (BitVec 64)).run _
    cases copied : k.copyToUser c.buffer (readTransferBytes k success.regular success.count.val) <;> rfl
  | stoppedDuringTransfer stopped =>
    change (((do
      let some kernel := k.copyToUser c.buffer (readTransferBytes k stopped.regular stopped.copied.val)
        | throw .copyFaultWithinWritablePrefix
      if stopped.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
      else applyEffect (.returning (BitVec.ofNat 64 stopped.copied.val)
        (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + stopped.copied.val)))) : SysM (BitVec 64)).run _).map _ = ((do
      let some kernel := k.copyToUser c.buffer (readTransferBytes k stopped.regular stopped.copied.val)
        | throw .copyFaultWithinWritablePrefix
      if stopped.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
      else applyEffect (.returning (BitVec.ofNat 64 stopped.copied.val)
        (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + stopped.copied.val)))) : SysM (BitVec 64)).run _
    cases copied : k.copyToUser c.buffer (readTransferBytes k stopped.regular stopped.copied.val)
    · rfl
    · dsimp only
      split <;> rfl

theorem read_regular_execute_cpu (k : KernelData) (args : RawArguments) (answers : List Answer)
    {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (buffer : c.buffer = args.arg2.toNat) (request : c.request = args.arg3.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (direct : c.openFile.hasFlag OpenFlags.O_DIRECT = false)
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk k .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request))
    (noFile : NoFilePages c.space c.buffer c.request)
    (allocated : WritablePrefixAllocated k c.buffer c.request)
    (hkvm : NoKvm k) (cpu₁ cpu₂ : CpuInfo) :
    Syscalls.execute k Read.number args answers cpu₁ =
      Syscalls.execute k Read.number args answers cpu₂ := by
  have lookup : catalog.lookup Read.number = some (fun raw => growingStacks (Read.execute (Read.Arguments.decode raw))) := by rfl
  have dispatch (cpu : CpuInfo) := read_dispatch (growths := some []) (cpu := cpu) k (Read.Arguments.decode args) answers c regular
    tableFound spaceFound descriptor buffer request userRange notDevtmpfs direct separate access
  have parser (cpu : CpuInfo) := read_choice_cpu k c regular answers (some []) cpu₁ cpu
  rcases read_choice_every (growths := some []) (cpu := cpu₁) k c regular answers with
    ⟨err, notGrowth, rejected⟩ | ⟨choice, rest, parsed⟩
  · have result (cpu : CpuInfo) : Syscalls.execute k Read.number args answers cpu = .error (.input err) := by
      have rejected' : (readTransferChoice "read" .current k c.toTransfer (some regular)).run
          ⟨k, answers, [], some [], cpu⟩ = .error (.input err) := by
        have h := parser cpu
        rw [rejected] at h
        exact h.symm
      simp only [Syscalls.execute, lookup]
      apply runOutcome_release_error k answers _ _
      apply growingStacks_run_refused _ ⟨k, answers, [], none, cpu⟩ _ notGrowth
      rw [dispatch cpu, StateT.run_bind, rejected']
      rfl
    exact (result cpu₁).trans (result cpu₂).symm
  · have parsed' (cpu : CpuInfo) : (readTransferChoice "read" .current k c.toTransfer (some regular)).run
        ⟨k, answers, [], some [], cpu⟩ = .ok (choice, ⟨k, rest, [], some [], cpu⟩) := by
      have h := parser cpu
      rw [parsed] at h
      exact h.symm
    have effect (cpu : CpuInfo) := read_effect_cpu k c choice rest (some []) cpu₁ cpu
    rcases read_effect_every (growths := some []) (cpu := cpu₁) k c choice rest hkvm spaceFound noFile
      allocated with
      rejected | ⟨value, k', kvm, current, finished⟩
    · have result (cpu : CpuInfo) : Syscalls.execute k Read.number args answers cpu = .error (.input .invalid) := by
        have rejected' : (Read.effect k (.file c) choice).run ⟨k, rest, [], some [], cpu⟩ = .error (.input .invalid) := by
          have h := effect cpu
          rw [rejected] at h
          exact h.symm
        simp only [Syscalls.execute, lookup]
        apply runOutcome_release_error k answers _ _
        apply growingStacks_run_refused _ ⟨k, answers, [], none, cpu⟩ _ (by intro a b c d h; cases h)
        rw [dispatch cpu, StateT.run_bind, parsed' cpu]
        change (Outcome.returns <$> Read.effect k (.file c) choice).run _ = _
        rw [StateT.run_map, rejected']
        rfl
      exact (result cpu₁).trans (result cpu₂).symm
    · have present : k'.currentTask?.isSome = true := by
        rw [current]
        cases found : k.currentTask? with
        | none => simp [KernelData.currentSpace?, found] at spaceFound
        | some task => rfl
      have result (cpu : CpuInfo) : Syscalls.execute k Read.number args answers cpu =
          (if rest = [] then .ok ⟨.returns value, k', []⟩ else .error (.input .extra)) := by
        have finished' : (Read.effect k (.file c) choice).run ⟨k, rest, [], some [], cpu⟩ =
            .ok (value, ⟨k', rest, [], some [], cpu⟩) := by
          have h := effect cpu
          rw [finished] at h
          exact h.symm
        have ran : (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
            .ok (.returns value, ⟨k', rest, [], some [], cpu⟩) := by
          rw [dispatch cpu, StateT.run_bind, parsed' cpu]
          change (Outcome.returns <$> Read.effect k (.file c) choice).run _ = _
          rw [StateT.run_map, finished']
          rfl
        simp only [Syscalls.execute, lookup]
        exact runOutcome_release_rest k k' answers rest _ value
          (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran) kvm.allKvmReferenced present
      exact (result cpu₁).trans (result cpu₂).symm

theorem read_regular_effect_shape (k : KernelData) {table : FileTable}
    (c : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k c)
    (selected : k.currentSpace? = some c.space)
    (nofile : NoFilePages c.space c.buffer c.request)
    {answers : List Answer} {value : BitVec 64} {next : KernelData}
    (finished : (Read.effect k (.file c) choice).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (value, ⟨next, answers, [], growths, cpu⟩)) :
    match choice with
    | .failedBeforeTransfer failure => next = k ∧ value = failure.toErrno.result
    | .transferred success => ∃ written,
        c.space.writeBytes k.backing c.buffer (readTransferBytes k success.regular success.count.val) = some written ∧
        next = ({k with backing := written}).setOpenFileOffset c.entry.openFileId c.openFile
          (c.openFile.offset + success.count.val) ∧ value = BitVec.ofNat 64 success.count.val
    | .stoppedDuringTransfer stopped => ∃ written,
        c.space.writeBytes k.backing c.buffer (readTransferBytes k stopped.regular stopped.copied.val) = some written ∧
        next = (if stopped.copied.val = 0 then {k with backing := written} else
          ({k with backing := written}).setOpenFileOffset c.entry.openFileId c.openFile
            (c.openFile.offset + stopped.copied.val)) ∧
        value = (if stopped.copied.val = 0 then Errno.EFAULT.result else BitVec.ofNat 64 stopped.copied.val) := by
  have present : k.currentTask?.isSome = true := by
    cases found : k.currentTask? with
    | none => simp [KernelData.currentSpace?, found] at selected
    | some task => rfl
  obtain ⟨task, found⟩ := Option.isSome_iff_exists.mp present
  have space : k.space? task.space = some c.space := by
    simpa [KernelData.currentSpace?, found] using selected
  have copy {r : ReadRegularContext k c.toTransfer} {n : Nat} (hn : n ≤ r.bound) :
      k.copyToUser c.buffer (readTransferBytes k r n) =
        (c.space.writeBytes k.backing c.buffer (readTransferBytes k r n)).map
          (fun b => {k with backing := b}) := by
    have size : (readTransferBytes k r n).length ≤ c.request := by
      simp only [readTransferBytes, FileContents.read, Option.getD_some, List.length_map,
        List.length_range]
      have bounded : r.bound ≤ c.request := by rw [r.bound_eq]; exact Nat.min_le_left _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hn bounded)
    exact copyToUser_of_noFile found space (nofile.sub (Nat.le_refl _) (by omega))
  cases choice with
  | failedBeforeTransfer failure =>
    change (pure failure.toErrno.result : SysM (BitVec 64)).run _ = _ at finished
    cases finished
    exact ⟨rfl, rfl⟩
  | transferred success =>
    change ((do
      let some kernel := k.copyToUser c.buffer (readTransferBytes k success.regular success.count.val)
        | throw .copyFaultWithinWritablePrefix
      applyEffect (.returning (BitVec.ofNat 64 success.count.val)
        (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + success.count.val)))) : SysM (BitVec 64)).run _ = _ at finished
    rw [copy success.count.bounded] at finished
    cases written : c.space.writeBytes k.backing c.buffer (readTransferBytes k success.regular success.count.val) with
    | none => rw [written] at finished; cases finished
    | some backing =>
      rw [written] at finished
      cases finished
      exact ⟨backing, written, rfl, rfl⟩
  | stoppedDuringTransfer stopped =>
    change ((do
      let some kernel := k.copyToUser c.buffer (readTransferBytes k stopped.regular stopped.copied.val)
        | throw .copyFaultWithinWritablePrefix
      if stopped.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
      else applyEffect (.returning (BitVec.ofNat 64 stopped.copied.val)
        (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + stopped.copied.val)))) : SysM (BitVec 64)).run _ = _ at finished
    rw [copy stopped.copied.property] at finished
    cases written : c.space.writeBytes k.backing c.buffer (readTransferBytes k stopped.regular stopped.copied.val) with
    | none => rw [written] at finished; cases finished
    | some backing =>
      rw [written] at finished
      by_cases zero : stopped.copied.val = 0
      · simp only [zero, ↓reduceIte] at finished ⊢
        cases finished
        exact ⟨backing, by simpa only [zero] using written, rfl, rfl⟩
      · simp only [zero, ↓reduceIte] at finished ⊢
        cases finished
        exact ⟨backing, written, rfl, rfl⟩

theorem read_regular_effect_restart (k : KernelData) {table : FileTable}
    (c : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k c)
    {answers : List Answer} {value : BitVec 64} {next : KernelData}
    (finished : (Read.effect k (.file c) choice).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (value, ⟨next, answers, [], growths, cpu⟩)) :
    Errno.restartCode? value = none := by
  cases choice with
  | failedBeforeTransfer failure =>
    change (pure failure.toErrno.result : SysM (BitVec 64)).run _ = _ at finished
    cases finished
    cases failure <;> decide
  | transferred success =>
    change ((do
      let some kernel := k.copyToUser c.buffer (readTransferBytes k success.regular success.count.val)
        | throw .copyFaultWithinWritablePrefix
      applyEffect (.returning (BitVec.ofNat 64 success.count.val)
        (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + success.count.val)))) : SysM (BitVec 64)).run _ = _ at finished
    cases copied : k.copyToUser c.buffer (readTransferBytes k success.regular success.count.val) with
    | none => rw [copied] at finished; cases finished
    | some kernel =>
      rw [copied] at finished
      cases finished
      apply restartCode?_ofNat
      have := success.count.bounded
      have := success.regular.bound_eq
      unfold transferBound at this
      omega
  | stoppedDuringTransfer stopped =>
    change ((do
      let some kernel := k.copyToUser c.buffer (readTransferBytes k stopped.regular stopped.copied.val)
        | throw .copyFaultWithinWritablePrefix
      if stopped.copied.val = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
      else applyEffect (.returning (BitVec.ofNat 64 stopped.copied.val)
        (kernel.setOpenFileOffset c.entry.openFileId c.openFile (c.openFile.offset + stopped.copied.val)))) : SysM (BitVec 64)).run _ = _ at finished
    cases copied : k.copyToUser c.buffer (readTransferBytes k stopped.regular stopped.copied.val) with
    | none => rw [copied] at finished; cases finished
    | some kernel =>
      rw [copied] at finished
      by_cases zero : stopped.copied.val = 0
      · simp only [zero, ↓reduceIte] at finished
        cases finished
        show Errno.restartCode? Errno.EFAULT.result = none
        decide
      · simp only [zero, ↓reduceIte] at finished
        cases finished
        apply restartCode?_ofNat
        have := stopped.copied.property
        have := stopped.regular.bound_eq
        unfold transferBound at this
        omega

theorem read_regular_effect_kept (k : KernelData) {table : FileTable}
    (c : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k c)
    (selected : k.currentSpace? = some c.space) (nofile : NoFilePages c.space c.buffer c.request)
    {code : X86.UserProcess.CodeMap} (apart : CodeApart k code c.space c.buffer c.request)
    {answers : List Answer} {value : BitVec 64} {next : KernelData}
    (finished : (Read.effect k (.file c) choice).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (value, ⟨next, answers, [], growths, cpu⟩)) :
    (next.current = k.current ∧ next.tasks = k.tasks ∧ next.spaces = k.spaces ∧
      CodeKept k next code) ∧ next.processes = k.processes := by
  have shape := read_regular_effect_shape k c choice selected nofile finished
  have size (r : ReadRegularContext k c.toTransfer) (n : Nat) (hn : n ≤ r.bound) :
      (readTransferBytes k r n).length ≤ c.request := by
    simp only [readTransferBytes, FileContents.read, Option.getD_some, List.length_map,
      List.length_range]
    have bound : r.bound ≤ c.request := by rw [r.bound_eq]; exact Nat.min_le_left _ _
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hn bound)
  cases choice with
  | failedBeforeTransfer failure =>
    obtain ⟨rfl, _⟩ := shape
    exact ⟨⟨rfl, rfl, rfl, .of_backing rfl⟩, rfl⟩
  | transferred success =>
    obtain ⟨backing, store, rfl, _⟩ := shape
    exact ⟨⟨rfl, rfl, rfl, apart.codeKept (size _ _ success.count.bounded) store⟩, rfl⟩
  | stoppedDuringTransfer stopped =>
    obtain ⟨backing, store, rfl, _⟩ := shape
    split <;> exact ⟨⟨rfl, rfl, rfl, apart.codeKept (size _ _ stopped.copied.property) store⟩, rfl⟩

theorem read_regular_failure_reply (k : KernelData) (args : RawArguments)
    {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some c.space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (buffer : c.buffer = args.arg2.toNat) (request : c.request = args.arg3.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (direct : c.openFile.hasFlag OpenFlags.O_DIRECT = false)
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk k .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request))
    (hkvm : NoKvm k) (cpu : CpuInfo) :
    Syscalls.execute k Read.number args [.error Errno.EIO] cpu =
      .ok ⟨.returns Errno.EIO.result, k, []⟩ := by
  have dispatch := read_dispatch (growths := some []) (cpu := cpu) k
    (Read.Arguments.decode args) [.error Errno.EIO] c regular tableFound spaceFound
    descriptor buffer request userRange notDevtmpfs direct separate access
  have parsed : (readTransferChoice "read" .current k c.toTransfer (some regular)).run
      ⟨k, [.error Errno.EIO], [], some [], cpu⟩ =
      .ok (.failedBeforeTransfer .io, ⟨k, [], [], some [], cpu⟩) := by
    simp [readTransferChoice, readAnswer, StateT.run, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
      pure, StateT.pure, Except.pure, Except.bind, ReadError.ofErrno?, Errno.EIO, Errno.EFAULT, Errno.ENOMEM,
      show (ReadError.io != ReadError.io) = false from rfl,
      show (ReadError.io == ReadError.copyFault) = false from rfl]
  have ran : (Read.execute (Read.Arguments.decode args)).run
      ⟨k, [.error Errno.EIO], [], some [], cpu⟩ =
      .ok (.returns Errno.EIO.result, ⟨k, [], [], some [], cpu⟩) := by
    rw [dispatch, StateT.run_bind, parsed]
    rfl
  have present : k.currentTask?.isSome = true := by
    cases found : k.currentTask? with
    | none => simp [KernelData.currentSpace?, found] at spaceFound
    | some task => rfl
  exact runOutcome_release_rest k k [.error Errno.EIO] [] _ _
    (growingStacks_run_ok _ ⟨k, [.error Errno.EIO], [], none, cpu⟩ _ _ ran)
    hkvm.allKvmReferenced present

theorem read_directory_reply (k : KernelData) (args : RawArguments)
    {table : FileTable} (c : FileContext k table) (space : AddressSpace)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (readable : OpenFile.Readable c.openFile)
    (directory : c.metadata.kind = .directory)
    (hkvm : NoKvm k) (cpu : CpuInfo) :
    ∃ value, Syscalls.execute k Read.number args [] cpu =
      .ok ⟨.returns value, k, []⟩ := by
  have desc := descriptorContext_run k table c.descriptor c.entry c.openFile
    (⟨k, [], [], some [], cpu⟩ : Context) c.descriptorPresent c.openFilePresent
  have file : fileContext? k c.toDescriptorContext = some c := by
    exact fileContext_selected _
  have readableEq : c.openFile.readable? = some ⟨readable⟩ := by
    simp [OpenFile.readable?, readable]
  have notDevice : c.metadata.kind.specialDevice?.isSome = false := by
    rw [directory]
    rfl
  have notDevtmpfs : reachesDevtmpfsFile c.metadata = false := by
    unfold reachesDevtmpfsFile
    rw [directory]
    cases c.metadata.fileSystemType.any (·.properties.modelsOnlyDeviceNodes) <;> rfl
  have core (arguments : Read.Arguments)
      (descriptor : c.descriptor = arguments.descriptor.toNat) :
      ∃ value, (Read.execute arguments).run
      ⟨k, [], [], some [], cpu⟩ = .ok (.returns value, ⟨k, [], [], some [], cpu⟩) := by
    simp only [Read.execute, getFileTable, getAddressSpace,
      StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure,
      spaceFound, ← descriptor, desc]
    cases range : AddressSpace.isUserRange arguments.buffer.toNat arguments.count.toNat with
    | false =>
      simp only [checkRead, readableEq, transferSupport, c.targetIsFile, OpenTarget.properties,
        range, Bool.false_eq_true, dite_false, pure_bind, StateT.run_pure]
      exact ⟨Errno.EFAULT.result, rfl⟩
    | true =>
      simp only [checkRead, readableEq, transferSupport, c.targetIsFile, OpenTarget.properties,
        range, dite_true, pure_bind]
      unfold FileOperations.read
      split <;> rename_i target <;> rw [c.targetIsFile] at target <;> try (cases target; done)
      cases target
      unfold Read.executeFile
      simp only [file, gapOnDeviceNodeOrDevtmpfsFile, notDevice, notDevtmpfs, Bool.false_eq_true,
        ↓reduceIte, pure_bind, readableEq]
      cases bounds : transferRange? c.openFile.offset arguments.count.toNat with
      | none =>
        exact ⟨Errno.EINVAL.result, rfl⟩
      | some bound =>
        simp only [gapOnDirectTransfer, directory]
        exact ⟨Errno.EISDIR.result, rfl⟩
  have ran := core (Read.Arguments.decode args) descriptor
  obtain ⟨value, ran⟩ := ran
  have present : k.currentTask?.isSome = true := by
    cases task : k.currentTask? with
    | none => simp [KernelData.currentSpace?, task] at spaceFound
    | some task => rfl
  exact ⟨value, runOutcome_release_rest k k [] [] _ _
    (growingStacks_run_ok _ ⟨k, [], [], none, cpu⟩ _ _ ran)
    hkvm.allKvmReferenced present⟩

theorem read_missing_reply (k : KernelData) (args : RawArguments)
    (table : FileTable) (space : AddressSpace)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some space)
    (absent : table.descriptors.get? (args.arg1.setWidth 32).toNat = none)
    (hkvm : NoKvm k) (cpu : CpuInfo) :
    Syscalls.execute k Read.number args [] cpu =
      .ok ⟨.returns Errno.EBADF.result, k, []⟩ := by
  have ran := read_execute_run_badf k args [] table space tableFound spaceFound
    (growths := some []) (cpu := cpu) (by intro entry found; rw [absent] at found; cases found)
  have present : k.currentTask?.isSome = true := by
    cases task : k.currentTask? with
    | none => simp [KernelData.currentSpace?, task] at spaceFound
    | some task => rfl
  exact runOutcome_release_rest k k [] [] _ _
    (growingStacks_run_ok _ ⟨k, [], [], none, cpu⟩ _ _ ran)
    hkvm.allKvmReferenced present

theorem read_range_failure_reply (k : KernelData) (args : RawArguments)
    {table : FileTable} (c : FileContext k table) (space : AddressSpace)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (readable : OpenFile.Readable c.openFile)
    (invalid : ¬ TransferRangeValid c.openFile.offset args.arg3.toNat)
    (notDevice : c.metadata.kind.specialDevice? = none)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (hkvm : NoKvm k) (cpu : CpuInfo) :
    ∃ value, Syscalls.execute k Read.number args [] cpu =
      .ok ⟨.returns value, k, []⟩ := by
  have desc := descriptorContext_run k table c.descriptor c.entry c.openFile
    (⟨k, [], [], some [], cpu⟩ : Context) c.descriptorPresent c.openFilePresent
  have file : fileContext? k c.toDescriptorContext = some c := by
    exact fileContext_selected _
  have readableEq : c.openFile.readable? = some ⟨readable⟩ := by
    simp [OpenFile.readable?, readable]
  have notDevice' : c.metadata.kind.specialDevice?.isSome = false := by
    rw [notDevice]
    rfl
  have core (arguments : Read.Arguments)
      (descriptor : c.descriptor = arguments.descriptor.toNat)
      (count : arguments.count = args.arg3) :
      ∃ value, (Read.execute arguments).run
      ⟨k, [], [], some [], cpu⟩ = .ok (.returns value, ⟨k, [], [], some [], cpu⟩) := by
    simp only [Read.execute, getFileTable, getAddressSpace,
      StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure,
      spaceFound, ← descriptor, desc]
    cases range : AddressSpace.isUserRange arguments.buffer.toNat arguments.count.toNat with
    | false =>
      simp only [checkRead, readableEq, transferSupport, c.targetIsFile, OpenTarget.properties,
        range, Bool.false_eq_true, dite_false, pure_bind, StateT.run_pure]
      exact ⟨Errno.EFAULT.result, rfl⟩
    | true =>
      simp only [checkRead, readableEq, transferSupport, c.targetIsFile, OpenTarget.properties,
        range, dite_true, pure_bind]
      unfold FileOperations.read
      split <;> rename_i target <;> rw [c.targetIsFile] at target <;> try (cases target; done)
      cases target
      unfold Read.executeFile
      simp only [file, gapOnDeviceNodeOrDevtmpfsFile, notDevice', notDevtmpfs, Bool.false_eq_true,
        ↓reduceIte, pure_bind, readableEq]
      have bounds : transferRange? c.openFile.offset arguments.count.toNat = none := by
        simp only [transferRange?, count, invalid, ↓reduceDIte]
      rw [bounds]
      exact ⟨Errno.EINVAL.result, rfl⟩
  have ran := core (Read.Arguments.decode args) descriptor rfl
  obtain ⟨value, ran⟩ := ran
  have present : k.currentTask?.isSome = true := by
    cases task : k.currentTask? with
    | none => simp [KernelData.currentSpace?, task] at spaceFound
    | some task => rfl
  exact ⟨value, runOutcome_release_rest k k [] [] _ _
    (growingStacks_run_ok _ ⟨k, [], [], none, cpu⟩ _ _ ran)
    hkvm.allKvmReferenced present⟩

end LinuxUserProofs.VM
