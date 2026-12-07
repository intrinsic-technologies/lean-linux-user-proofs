import LinuxUserProofs.VM.WriteFile
import LinuxUserProofs.VM.CallSteps

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {k : KernelData} {table : FileTable} {args : RawArguments}
  {c : Write.FileTarget.Context k table} {r : WriteRegularContext k c.toTransfer}
  {cpu : CpuInfo}

inductive FileWriteResult where
  | unchanged (value : BitVec 64)
  | removePrivileges (value : BitVec 64)
  | written (count : Nat)

def FileWriteResult.ofChoice : Write.FileTarget.Choice k c → FileWriteResult
  | .failedBeforeTransfer e =>
    if e.removesFilePrivileges then .removePrivileges e.toErrno.result else .unchanged e.toErrno.result
  | .transferred s => if s.count.val = 0 then .unchanged 0 else .written s.count.val
  | .stoppedDuringTransfer s =>
    if s.written.val = 0 then .removePrivileges s.error.toErrno.result else .written s.written.val

def FileWriteResult.value : FileWriteResult → BitVec 64
  | .unchanged v | .removePrivileges v => v
  | .written n => BitVec.ofNat 64 n

def FileWriteResult.kernel (c : Write.FileTarget.Context k table) (r : WriteRegularContext k c.toTransfer) :
    FileWriteResult → KernelData
  | .unchanged _ => k
  | .removePrivileges _ => k.removeFilePrivileges c.file c.credentials
  | .written n =>
    let bytes := (c.space.readPrefix k.backing .read c.buffer c.request).bytes.take n
    let data := k.writeFile c.file r.effectivePosition bytes
    (data.removeFilePrivileges c.file c.credentials).setOpenFileOffset c.entry.openFileId c.openFile
      (r.effectivePosition + n)

theorem FileWriteResult.restart_ofChoice (choice : Write.FileTarget.Choice k c) :
    Errno.restartCode? (FileWriteResult.ofChoice choice).value = none := by
  cases choice with
  | failedBeforeTransfer e =>
    simp only [FileWriteResult.ofChoice]
    split <;> (simp only [FileWriteResult.value]; cases e <;> decide)
  | transferred s =>
    simp only [FileWriteResult.ofChoice]
    split
    · decide
    · simp only [FileWriteResult.value]
      apply restartCode?_ofNat
      have := s.count.bounded
      have := s.regular.bound_eq
      omega
  | stoppedDuringTransfer s =>
    simp only [FileWriteResult.ofChoice]
    split
    · simp only [FileWriteResult.value]; cases s.error <;> decide
    · simp only [FileWriteResult.value]
      apply restartCode?_ofNat
      have := s.written.property
      have := s.regular.bound_eq
      omega

theorem fileWrite_bounded {choice : Write.FileTarget.Choice k c} {n}
    (eq : FileWriteResult.ofChoice choice = .written n) (r : WriteRegularContext k c.toTransfer) :
    0 < n ∧ n ≤ r.bound := by
  cases choice with
  | failedBeforeTransfer failure => simp only [FileWriteResult.ofChoice] at eq; split at eq <;> cases eq
  | transferred s =>
    simp only [FileWriteResult.ofChoice] at eq
    split at eq <;> cases eq
    exact ⟨Nat.pos_of_ne_zero (by assumption), writeRegular_unique s.regular r ▸ s.count.bounded⟩
  | stoppedDuringTransfer s =>
    simp only [FileWriteResult.ofChoice] at eq
    split at eq <;> cases eq
    exact ⟨Nat.pos_of_ne_zero (by assumption), writeRegular_unique s.regular r ▸ s.written.property⟩

private theorem transferBytes_take {n : Nat} (r : WriteRegularContext k c.toTransfer) (le : n ≤ r.bound) :
    writeTransferBytes k c.toTransfer n =
      (c.space.readPrefix k.backing .read c.buffer c.request).bytes.take n := by
  apply readPrefix_take
  exact Nat.le_trans le (r.bound_eq ▸ Nat.min_le_left _ _)

private theorem file_effect (choice : Write.FileTarget.Choice k c) (s : Syscalls.Context)
    (r : WriteRegularContext k c.toTransfer) :
    let result := FileWriteResult.ofChoice choice
    (applyEffect (Write.effect k (.file c) choice)).run s =
      .ok (result.value, { s with kernel := result.kernel c r }) := by
  cases choice with
  | failedBeforeTransfer e =>
    cases h : e.removesFilePrivileges <;>
      simp only [FileWriteResult.ofChoice, h, Bool.false_eq_true, ↓reduceIte] <;>
      change (applyEffect (.returning _ (if e.removesFilePrivileges then _ else _))).run s = _ <;>
      rw [h] <;> rfl
  | transferred s' =>
    have bytes := transferBytes_take s'.regular s'.count.bounded
    have pos := congrArg (fun t : WriteRegularContext k c.toTransfer => t.effectivePosition)
      (writeRegular_unique s'.regular r)
    change (applyEffect (if s'.count.val = 0 then _ else _)).run s = _
    by_cases zero : s'.count.val = 0
    · rw [ite_eq_left zero]; simp [FileWriteResult.ofChoice, zero]; rfl
    · rw [ite_eq_right zero]
      simp only [FileWriteResult.ofChoice, zero, ↓reduceIte, FileWriteResult.kernel,
        FileWriteResult.value]
      rw [bytes, pos]
      rfl
  | stoppedDuringTransfer s' =>
    have bytes := transferBytes_take s'.regular s'.written.property
    have pos := congrArg (fun t : WriteRegularContext k c.toTransfer => t.effectivePosition)
      (writeRegular_unique s'.regular r)
    change (applyEffect (if s'.written.val = 0 then _ else _)).run s = _
    by_cases zero : s'.written.val = 0
    · rw [ite_eq_left zero, zero]
      simp only [FileWriteResult.ofChoice, zero, ↓reduceIte]
      rfl
    · rw [ite_eq_right zero]
      simp only [FileWriteResult.ofChoice, zero, ↓reduceIte, FileWriteResult.kernel,
        FileWriteResult.value]
      rw [bytes, pos]
      rfl

theorem RegularWriteReady.written (h : RegularWriteReady k args c r) {n}
    (positive : 0 < n) (le : n ≤ r.bound) :
    let bytes := (c.space.readPrefix k.backing .read c.buffer c.request).bytes.take n
    let next := (FileWriteResult.written n).kernel c r
    bytes.length = n ∧ ∃ b' pages',
      next = (({ k with backing := b', fileSystem :=
          k.fileSystem.setContents c.file (.known (max r.size (r.effectivePosition + n)) pages') } : KernelData).removeFilePrivileges
          c.file c.credentials).setOpenFileOffset c.entry.openFileId c.openFile (r.effectivePosition + n) ∧
      FileWriteInvariant next c.file (max r.size (r.effectivePosition + n)) pages' ∧
      FilePagesExtended k.backing r.pages b' pages' ∧ ∀ q, FileContents.byte pages' b' q =
        fileWriteByteAt (FileContents.byte r.pages k.backing) r.effectivePosition bytes q := by
  dsimp only
  have fit : n ≤ r.readablePrefix := by rw [r.bound_eq] at le; omega
  rw [r.readablePrefix_eq] at fit
  have len : ((c.space.readPrefix k.backing .read c.buffer c.request).bytes.take n).length = n :=
    List.length_take.trans (Nat.min_eq_left fit)
  have ne : (c.space.readPrefix k.backing .read c.buffer c.request).bytes.take n ≠ [] := by
    intro eq
    rw [eq] at len
    exact (Nat.ne_of_gt positive) len.symm
  obtain ⟨b', pages', step, inv, ext, data⟩ := h.frame.write r.effectivePosition ne
  rw [len] at step inv
  refine ⟨len, b', pages', ?_, ?_, ext, data⟩
  · simp only [FileWriteResult.kernel, step]
  · exact inv.congr rfl rfl rfl

def RegularWriteOutcome (k : KernelData) {table : FileTable} (c : Write.FileTarget.Context k table)
    (r : WriteRegularContext k c.toTransfer) (answers : List Answer) (value : BitVec 64)
    (next : KernelData) (cpu : CpuInfo := profileCpu) : Prop :=
  ∃ choice, (writeTransferChoice "write" .current k c.toTransfer c.metadata (some r)).run
      ⟨k, answers, [], some [], cpu⟩ = .ok (choice, ⟨k, [], [], some [], cpu⟩) ∧
    value = (FileWriteResult.ofChoice choice).value ∧ next = (FileWriteResult.ofChoice choice).kernel c r

theorem RegularWriteOutcome.noError {answers value next}
    (out : RegularWriteOutcome k c r answers value next cpu) (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    (noErrors : ∀ e, Answer.error e ∉ answers) (request : 0 < c.request) (readable : 0 < r.readablePrefix) :
    ∃ n, answers = [.value n, .ok] ∧ 0 < n ∧ n ≤ r.bound ∧ value = BitVec.ofNat 64 n ∧
      next = (FileWriteResult.written n).kernel c r := by
  obtain ⟨choice, read, val, state⟩ := out
  obtain ⟨count, rfl, packet⟩ :=
    writeFileChoice_noError r c.metadata mapped noErrors ⟨k, [], [], some [], cpu⟩ read
  have nz : count.val ≠ 0 := fun zero => (count.allowedOfZero zero).elim
    (Nat.ne_of_gt request) (Nat.ne_of_gt readable)
  simp only [FileWriteResult.ofChoice, nz, ↓reduceIte, FileWriteResult.value] at val state
  exact ⟨_, packet, Nat.pos_of_ne_zero nz, count.bounded, val, state⟩

private theorem RegularWriteReady.kept (h : RegularWriteReady k args c r) (choice : Write.FileTarget.Choice k c) :
    let next := (FileWriteResult.ofChoice choice).kernel c r
    next.current = k.current ∧ next.tasks = k.tasks ∧ next.spaces = k.spaces ∧
      next.processes = k.processes ∧ NoKvm next ∧
      ∀ sid space, k.space? sid = some space → ∀ a, Memory.byte space next.backing a = Memory.byte space k.backing a := by
  cases result : FileWriteResult.ofChoice choice with
  | unchanged _ | removePrivileges _ =>
    exact ⟨rfl, rfl, rfl, rfl, ⟨h.kvm.files, h.kvm.vms⟩, fun _ _ _ _ => rfl⟩
  | written n =>
    obtain ⟨pos, le⟩ := fileWrite_bounded result r
    obtain ⟨_, b', pages', eq, _, ext, _⟩ := h.written pos le
    dsimp only
    rw [eq]
    refine ⟨rfl, rfl, rfl, rfl, ?_,
      fun _ _ found => h.frame.mapped_bytes ext found⟩
    apply noKvm_setOpenFileOffset
    · exact ⟨h.kvm.files, h.kvm.vms⟩
    · intro obj
      rw [c.targetIsFile]
      exact nofun

private theorem RegularWriteReady.parsed {answers rest : List Answer}
    (h : RegularWriteReady k args c r) {choice : Write.FileTarget.Choice k c}
    (read : (writeTransferChoice "write" .current k c.toTransfer c.metadata (some r)).run
      ⟨k, answers, [], some [], cpu⟩ = .ok (choice, ⟨k, rest, [], some [], cpu⟩)) :
    let result := FileWriteResult.ofChoice choice
    Syscalls.execute k Write.number args answers cpu =
      if rest = [] then .ok ⟨.returns result.value, result.kernel c r, []⟩ else .error (.input .extra) := by
  let result := FileWriteResult.ofChoice choice
  have ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.returns result.value, ⟨result.kernel c r, rest, [], some [], cpu⟩) := by
    rw [h.dispatch, StateT.run_bind, read]
    change (Outcome.returns <$> applyEffect (Write.effect k (.file c) choice)).run _ = _
    rw [StateT.run_map, file_effect choice _ r]
    rfl
  obtain ⟨cur, tasks, _, _, kvm, _⟩ := h.kept choice
  obtain ⟨task, found, _⟩ := h.task
  have present : (result.kernel c r).currentTask?.isSome = true := by
    change ((FileWriteResult.ofChoice choice).kernel c r).currentTask?.isSome = true
    have same : ((FileWriteResult.ofChoice choice).kernel c r).task? = k.task? :=
      funext fun t => by simp only [KernelData.task?, tasks]
    simpa only [KernelData.currentTask?, cur, same] using
      (show k.currentTask?.isSome = true by rw [found]; rfl)
  exact runOutcome_release_rest k _ answers rest _ result.value
    (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran) kvm.allKvmReferenced present

theorem write_regular_every (h : RegularWriteReady k args c r) (answers : List Answer) :
    (∃ err, Syscalls.execute k Write.number args answers cpu = .error (.input err)) ∨
    ∃ value next, RegularWriteOutcome k c r answers value next cpu ∧
      Syscalls.execute k Write.number args answers cpu = .ok ⟨.returns value, next, []⟩ := by
  rcases writeFileChoice_every r c.metadata h.identities ⟨k, answers, [], some [], cpu⟩ with
    ⟨err, kind, refused⟩ | ⟨choice, rest, read⟩
  · have ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
        .error (.input err) := by rw [h.dispatch, StateT.run_bind, refused]; rfl
    exact .inl ⟨err, runOutcome_release_error k answers _ _
      (growingStacks_run_refused _ ⟨k, answers, [], none, cpu⟩ _
        (by rcases kind with rfl | rfl <;> intro a b c d eq <;> cases eq) ran)⟩
  · have ran := h.parsed read
    cases rest with
    | nil => exact .inr ⟨_, _, ⟨choice, read, rfl, rfl⟩, ran⟩
    | cons _ _ => exact .inl ⟨.extra, ran⟩

theorem write_regular_reject_flag (h : RegularWriteReady k args c r) (n : Nat) :
    Syscalls.execute k Write.number args [.value n, .flag false] cpu = .error (.input .invalid) := by
  have read := writeFileChoice_old_flag r c.metadata h.identities n ⟨k, [], [], some [], cpu⟩
  have ran : (Write.execute (Write.Arguments.decode args)).run ⟨k, [.value n, .flag false], [], some [], cpu⟩ =
      .error (.input .invalid) := by rw [h.dispatch, StateT.run_bind, read]; rfl
  exact runOutcome_release_error k _ _ _ (growingStacks_run_refused _ _ _
    (by intro a b c d eq; cases eq) ran)

theorem write_regular_positive (h : RegularWriteReady k args c r) {n : Nat}
    (pos : 0 < n) (fit : n ≤ r.bound) :
    Syscalls.execute k Write.number args [.value n, .ok] cpu =
      .ok ⟨.returns (BitVec.ofNat 64 n), (FileWriteResult.written n).kernel c r, []⟩ := by
  have read := writeFileChoice_positive r c.metadata h.identities pos fit ⟨k, [], [], some [], cpu⟩
  simpa only [FileWriteResult.ofChoice, Nat.ne_of_gt pos, ↓reduceIte, FileWriteResult.value]
    using h.parsed read

theorem write_regular_reply_exists (h : RegularWriteReady k args c r) (request : 0 < c.request)
    (readable : 0 < r.readablePrefix) :
    ∃ n, 0 < n ∧ Syscalls.execute k Write.number args [.value n, .ok] cpu =
      .ok ⟨.returns (BitVec.ofNat 64 n), (FileWriteResult.written n).kernel c r, []⟩ :=
  ⟨r.bound, h.positive_bound request readable,
    write_regular_positive h (h.positive_bound request readable) (Nat.le_refl _)⟩

theorem PendingCall.reply_write_regular_every {img : Image KernelData} {K : Knows}
    {L : Lifting img K} {x : State img} {t : Tid} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (agree : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (quiet : CurrentQuiet x.machine.external) (number : callNumber regs = Write.number)
    {table : FileTable} {c : Write.FileTarget.Context x.machine.external table}
    {r : WriteRegularContext x.machine.external c.toTransfer}
    (h : RegularWriteReady x.machine.external (callArguments regs) c r)
    (func : img.func f = some F) (block : F.blocks cont = some body)
    (addr : img.blockAddr f cont = some a) (handler : ¬HandlerAt x.machine.external t a)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨ ∃ value next,
      RegularWriteOutcome x.machine.external c r answers value next ∧ ∃ scope z,
        ReturnedRegs regs value scope ∧ CallReturns L x answers t f cont s body next scope z := by
  rcases write_regular_every (cpu := profileCpu) h answers with
    ⟨err, refused⟩ | ⟨value, next, out, ran⟩
  · exact .inl (hp.reply_input quiet (number ▸ refused))
  · refine .inr ⟨value, next, out, ?_⟩
    obtain ⟨choice, _, hvalue, rfl⟩ := out
    obtain ⟨cur, tasks, spaces, processes, _, bytes⟩ := h.kept choice
    exact hp.reply_memory_ok agree quiet number ran
      ⟨cur, tasks, spaces, fun _ _ found b _ => bytes _ _ found b.1.toNat⟩ processes
      (hvalue ▸ FileWriteResult.restart_ofChoice choice) func block addr handler

theorem PendingCall.reply_write_regular_positive {img : Image KernelData} {K : Knows}
    {L : Lifting img K} {x : State img} {t : Tid} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (agree : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (quiet : CurrentQuiet x.machine.external) (number : callNumber regs = Write.number)
    {table : FileTable} {c : Write.FileTarget.Context x.machine.external table}
    {r : WriteRegularContext x.machine.external c.toTransfer}
    (h : RegularWriteReady x.machine.external (callArguments regs) c r)
    (func : img.func f = some F) (block : F.blocks cont = some body)
    (addr : img.blockAddr f cont = some a) (handler : ¬HandlerAt x.machine.external t a)
    {n : Nat} (pos : 0 < n) (fit : n ≤ r.bound) :
    ∃ scope z, ReturnedRegs regs (BitVec.ofNat 64 n) scope ∧ CallReturns L x [.value n, .ok] t f cont s
      body ((FileWriteResult.written n).kernel c r) scope z := by
  let choice : Write.FileTarget.Choice x.machine.external c :=
    .transferred ⟨r, ⟨n, fit, by omega⟩⟩
  have kept := h.kept choice
  simp only [choice, FileWriteResult.ofChoice, Nat.ne_of_gt pos, ↓reduceIte] at kept
  obtain ⟨cur, tasks, spaces, processes, _, bytes⟩ := kept
  exact hp.reply_memory_ok agree quiet number (write_regular_positive h pos fit)
    ⟨cur, tasks, spaces, fun _ _ found b _ => bytes _ _ found b.1.toNat⟩ processes
    (restartCode?_ofNat (by have := r.bound_eq; omega)) func block addr handler

end LinuxUserProofs.VM
