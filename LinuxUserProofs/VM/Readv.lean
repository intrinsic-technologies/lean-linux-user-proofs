import LinuxUserProofs.VM.Iovec
import LinuxUserProofs.VM.Close

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86.UserProcess (CodeMap)

variable {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

theorem readv_choice_answers (k : KernelData) {table : FileTable}
    (c : Readv.Context k table) (regular : ReadIovecRegularContext k c.toTransfer)
    (answers : List Answer) :
    (∃ err, (err = .missing ∨ err = .invalid) ∧ (Readv.Choice.read k c (some regular)).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ choice rest, (Readv.Choice.read k c (some regular)).run
      ⟨k, answers, [], growths, cpu⟩ = .ok (choice, ⟨k, rest, [], growths, cpu⟩) := by
  cases answers with
  | nil => exact Or.inl ⟨.missing, .inl rfl, rfl⟩
  | cons answer rest =>
    cases answer with
    | flag b => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
    | bytes bs => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
    | yield => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
    | ok => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
    | interrupt => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
    | error e =>
      cases failure : ReadError.ofErrno? e with
      | none =>
        left
        refine ⟨.invalid, .inr rfl, ?_⟩
        simp only [Readv.Choice.read, readAnswer, StateT.run, bind, StateT.bind, get,
          getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
          pure, StateT.pure, Except.pure, Except.bind, failure]
        rfl
      | some f =>
        simp only [Readv.Choice.read, readAnswer, StateT.run, bind, StateT.bind, get,
          getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
          pure, StateT.pure, Except.pure, Except.bind, failure]
        split
        · exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
        · exact Or.inr ⟨.failedBeforeTransfer f, rest, rfl⟩
    | value count =>
      by_cases bounded : count ≤ regular.bound
      · cases rest with
        | nil =>
          left
          refine ⟨.missing, .inl rfl, ?_⟩
          simp only [Readv.Choice.read, readAnswer, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
            pure, StateT.pure, Except.pure, Except.bind, bounded, ↓reduceDIte]
          rfl
        | cons answer rest =>
          simp only [Readv.Choice.read, readAnswer, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
            pure, StateT.pure, Except.pure, Except.bind, bounded, ↓reduceDIte]
          cases answer with
          | error e =>
            split
            · exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
            by_cases fault : e = Errno.EFAULT
            · right
              refine ⟨.stoppedDuringTransfer ⟨regular, ⟨count, bounded⟩⟩, rest, ?_⟩
              simp only [fault, ↓reduceDIte]
              rfl
            · left
              refine ⟨.invalid, .inr rfl, ?_⟩
              simp only [fault, ↓reduceDIte]
              rfl
          | ok =>
            split
            · exact Or.inr ⟨_, rest, rfl⟩
            split
            · exact Or.inr ⟨_, rest, rfl⟩
            · exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
          | flag b => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
          | interrupt => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
          | value n => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
          | bytes bs => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
          | yield => exact Or.inl ⟨.invalid, .inr rfl, rfl⟩
      · left
        refine ⟨.invalid, .inr rfl, ?_⟩
        simp only [Readv.Choice.read, readAnswer, StateT.run, bind, StateT.bind, get,
          getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
          pure, StateT.pure, Except.pure, Except.bind, bounded, ↓reduceDIte]
        rfl

theorem readv_choice_every (k : KernelData) {table : FileTable}
    (c : Readv.Context k table) (regular : ReadIovecRegularContext k c.toTransfer)
    (answers : List Answer) :
    (∃ err, (Readv.Choice.read k c (some regular)).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ choice rest, (Readv.Choice.read k c (some regular)).run
      ⟨k, answers, [], growths, cpu⟩ = .ok (choice, ⟨k, rest, [], growths, cpu⟩) := by
  rcases readv_choice_answers (growths := growths) (cpu := cpu) k c regular answers with
    ⟨err, _, refused⟩ | accepted
  · exact .inl ⟨err, refused⟩
  · exact .inr accepted

inductive ReadvTransferOutcome (k : KernelData) {table : FileTable}
    (c : Readv.Context k table) : BitVec 64 → KernelData → Prop where
  | failed (failure : ReadError) : ReadvTransferOutcome k c failure.toErrno.result k
  | transferred (success : ReadIovecTransferSuccess k c.toTransfer) (copied : KernelData)
      (copy : writeIovecBytes k c.iovecs.buffers
        (readIovecTransferBytes k success.regular success.count.val) = some copied) :
      ReadvTransferOutcome k c (BitVec.ofNat 64 success.count.val)
        (copied.setOpenFileOffset c.entry.openFileId c.openFile
          (c.openFile.offset + success.count.val))
  | stopped (stopped : ReadIovecTransferStopped k c.toTransfer) (copied : KernelData)
      (copy : writeIovecBytes k c.iovecs.buffers
        (readIovecTransferBytes k stopped.regular stopped.copied.val) = some copied) :
      ReadvTransferOutcome k c
        (if stopped.copied.val = 0 then Errno.EFAULT.result
          else BitVec.ofNat 64 stopped.copied.val)
        (if stopped.copied.val = 0 then copied
          else copied.setOpenFileOffset c.entry.openFileId c.openFile
            (c.openFile.offset + stopped.copied.val))

theorem ReadvTransferOutcome.restart {k : KernelData} {table : FileTable}
    {c : Readv.Context k table} {value : BitVec 64} {k' : KernelData}
    (h : ReadvTransferOutcome k c value k') : Errno.restartCode? value = none := by
  cases h with
  | failed failure => cases failure <;> decide
  | transferred success =>
    apply restartCode?_ofNat
    have := success.count.bounded
    have := success.regular.bound_eq
    unfold transferBound at this
    omega
  | stopped stopped =>
    split
    · decide
    · apply restartCode?_ofNat
      have := stopped.copied.property
      have := stopped.regular.bound_eq
      unfold transferBound at this
      omega

theorem readIovecTransferBytes_length_le (k : KernelData) {context : ReadIovecTransferContext}
    (regular : ReadIovecRegularContext k context) {count : Nat} (bounded : count ≤ regular.bound) :
    (readIovecTransferBytes k regular count).length ≤
      iovecsAccessible context.space k .write context.iovecs.buffers := by
  have bound := regular.bound_eq
  simp only [readIovecTransferBytes, FileContents.read, Option.getD_some, List.length_map,
    List.length_range]
  unfold transferBound at bound
  omega

theorem readv_effect_every (k : KernelData) {table : FileTable}
    (c : Readv.Context k table) (choice : Readv.Choice k c) (answers : List Answer) {task : Task}
    (htask : k.currentTask? = some task) (hspace : k.space? task.space = some c.space)
    (nofile : ∀ buffer ∈ c.iovecs.buffers, NoFilePages c.space buffer.address buffer.length)
    (allocated : IovecsWritableAllocated k c.iovecs.buffers) :
    ∃ value k', ReadvTransferOutcome k c value k' ∧
      (Readv.effect k c choice).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (value, ⟨k', answers, [], growths, cpu⟩) := by
  cases choice with
  | failedBeforeTransfer failure => exact ⟨_, _, .failed failure, rfl⟩
  | transferred success =>
    cases copied : writeIovecBytes k c.iovecs.buffers
        (readIovecTransferBytes k success.regular success.count.val) with
    | none =>
      have writes := writeIovecBytes_isSome k c.iovecs.buffers _ htask hspace nofile allocated
        (readIovecTransferBytes_length_le k success.regular success.count.bounded)
      rw [copied] at writes
      contradiction
    | some k' =>
      refine ⟨_, _, .transferred success k' copied, ?_⟩
      simp only [Readv.effect, copied]
      rfl
  | stoppedDuringTransfer stopped =>
    cases copied : writeIovecBytes k c.iovecs.buffers
        (readIovecTransferBytes k stopped.regular stopped.copied.val) with
    | none =>
      have writes := writeIovecBytes_isSome k c.iovecs.buffers _ htask hspace nofile allocated
        (readIovecTransferBytes_length_le k stopped.regular stopped.copied.property)
      rw [copied] at writes
      contradiction
    | some k' =>
      refine ⟨_, _, .stopped stopped k' copied, ?_⟩
      simp only [Readv.effect, copied]
      split <;> rfl

theorem readv_transfer_every (k : KernelData) {table : FileTable}
    (c : Readv.Context k table) (regular : ReadIovecRegularContext k c.toTransfer)
    (answers : List Answer) {task : Task}
    (htask : k.currentTask? = some task) (hspace : k.space? task.space = some c.space)
    (nofile : ∀ buffer ∈ c.iovecs.buffers, NoFilePages c.space buffer.address buffer.length)
    (allocated : IovecsWritableAllocated k c.iovecs.buffers) :
    (∃ err, ((do
      let choice ← Readv.Choice.read k c (some regular)
      Readv.effect k c choice) : SysM (BitVec 64)).run ⟨k, answers, [], growths, cpu⟩ =
        .error (.input err)) ∨
    ∃ value k' rest, ReadvTransferOutcome k c value k' ∧
      ((do
        let choice ← Readv.Choice.read k c (some regular)
        Readv.effect k c choice) : SysM (BitVec 64)).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (value, ⟨k', rest, [], growths, cpu⟩) := by
  rcases readv_choice_every (growths := growths) (cpu := cpu) k c regular answers with
    ⟨err, rejected⟩ | ⟨choice, rest, ran⟩
  · left
    refine ⟨err, ?_⟩
    rw [StateT.run_bind, rejected]
    rfl
  · obtain ⟨value, k', outcome, finished⟩ := readv_effect_every (growths := growths) (cpu := cpu)
      k c choice rest htask hspace nofile allocated
    right
    refine ⟨value, k', rest, outcome, ?_⟩
    rw [StateT.run_bind, ran]
    exact finished

theorem ReadvTransferOutcome.memory {k k' : KernelData} {table : FileTable}
    {c : Readv.Context k table} {value : BitVec 64} {code : CodeMap}
    (h : ReadvTransferOutcome k c value k')
    (selected : k.currentSpace? = some c.space)
    (nofile : ∀ buffer ∈ c.iovecs.buffers, NoFilePages c.space buffer.address buffer.length)
    (apart : ∀ buffer ∈ c.iovecs.buffers, CodeApart k code c.space buffer.address buffer.length) :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.spaces = k.spaces ∧ CodeKept k k' code := by
  cases h with
  | failed => exact ⟨rfl, rfl, rfl, .of_backing rfl⟩
  | transferred success copied copy =>
    obtain ⟨backing, rfl, kept⟩ := writeIovecBytes_memory selected nofile apart copy
    exact ⟨rfl, rfl, rfl, kept⟩
  | stopped stopped copied copy =>
    obtain ⟨backing, rfl, kept⟩ := writeIovecBytes_memory selected nofile apart copy
    split <;> exact ⟨rfl, rfl, rfl, kept⟩

theorem ReadvTransferOutcome.noKvm {k k' : KernelData} {table : FileTable}
    {c : Readv.Context k table} {value : BitVec 64}
    (h : ReadvTransferOutcome k c value k') (hkvm : NoKvm k)
    (selected : k.currentSpace? = some c.space)
    (nofile : ∀ buffer ∈ c.iovecs.buffers, NoFilePages c.space buffer.address buffer.length) :
    NoKvm k' := by
  have apart : ∀ buffer ∈ c.iovecs.buffers,
      CodeApart k [] c.space buffer.address buffer.length := by
    intro buffer _ sid sp _ b hb
    cases hb
  have target : ∀ o, c.openFile.target ≠ .driver (.kvm o) := by
    intro o
    rw [c.targetIsFile]
    exact nofun
  cases h with
  | failed => exact hkvm
  | transferred success copied copy =>
    obtain ⟨backing, rfl, _⟩ := writeIovecBytes_memory selected nofile apart copy
    exact noKvm_setOpenFileOffset (k := { k with backing }) ⟨hkvm.files, hkvm.vms⟩ _ _ _ target
  | stopped stopped copied copy =>
    obtain ⟨backing, rfl, _⟩ := writeIovecBytes_memory selected nofile apart copy
    split
    · exact ⟨hkvm.files, hkvm.vms⟩
    · exact noKvm_setOpenFileOffset (k := { k with backing }) ⟨hkvm.files, hkvm.vms⟩ _ _ _ target

theorem readv_transfer_release_every (k : KernelData) {table : FileTable}
    (c : Readv.Context k table) (regular : ReadIovecRegularContext k c.toTransfer)
    (answers : List Answer) (cpu : CpuInfo) (hkvm : NoKvm k)
    (selected : k.currentSpace? = some c.space)
    (nofile : ∀ buffer ∈ c.iovecs.buffers, NoFilePages c.space buffer.address buffer.length)
    (allocated : IovecsWritableAllocated k c.iovecs.buffers) :
    let body : SysM Outcome := Outcome.returns <$> (do
      let choice ← Readv.Choice.read k c (some regular)
      Readv.effect k c choice)
    (∃ err, runOutcome k answers (withDriverReleaseOnReturn body) cpu = .error (.input err)) ∨
    ∃ value k', ReadvTransferOutcome k c value k' ∧
      runOutcome k answers (withDriverReleaseOnReturn body) cpu = .ok ⟨.returns value, k', []⟩ := by
  dsimp only
  obtain ⟨task, htask⟩ : ∃ task, k.currentTask? = some task := by
    cases found : k.currentTask? with
    | none => simp [KernelData.currentSpace?, found] at selected
    | some task => exact ⟨task, rfl⟩
  have hspace : k.space? task.space = some c.space := by
    simpa [KernelData.currentSpace?, htask] using selected
  rcases readv_transfer_every (growths := none) (cpu := cpu) k c regular answers htask hspace nofile
      allocated with
    ⟨err, rejected⟩ | ⟨value, k', rest, outcome, ran⟩
  · left
    refine ⟨err, runOutcome_release_error k answers _ _ ?_⟩
    rw [StateT.run_map, rejected]
    rfl
  · have apart : ∀ buffer ∈ c.iovecs.buffers,
        CodeApart k [] c.space buffer.address buffer.length := by
      intro buffer _ sid sp _ b hb
      cases hb
    obtain ⟨current, tasks, _, _⟩ := outcome.memory selected nofile apart
    have present : k.currentTask?.isSome = true := by
      cases found : k.currentTask? with
      | none => simp [KernelData.currentSpace?, found] at selected
      | some task => rfl
    have lookup : k'.task? = k.task? := by
      funext t
      simp [KernelData.task?, tasks]
    have present' : k'.currentTask?.isSome = true := by
      simpa [KernelData.currentTask?, current, lookup] using present
    refine runOutcome_release_every (rest := rest) (growths := none) (cpu' := cpu) (ReadvTransferOutcome k c) outcome ?_
      (outcome.noKvm hkvm selected nofile).allKvmReferenced present'
    rw [StateT.run_map, ran]
    rfl

end LinuxUserProofs.VM
