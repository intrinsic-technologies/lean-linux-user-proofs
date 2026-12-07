import LinuxUserProofs.VM.Close
import LinuxUserProofs.VM.Timer

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

def openIdsBelowNext (mem : KernelData) : Prop :=
  (∀ id file, mem.openFiles.openFiles.get? id = some file →
    id < mem.openFiles.nextOpenFile) ∧
  (∀ tableId table, mem.fileTables.get? tableId = some table →
    ∀ descriptor entry, table.descriptors.get? descriptor = some entry →
      entry.openFileId < mem.openFiles.nextOpenFile)

local macro "nextUnusedGo" : term => do
  let rootName := Lean.Name.num `_private.LinuxUser.KernelState 0
  return Lean.mkIdent (["LinuxUser","KernelData","nextUnused","go"].foldl Lean.Name.str rootName)

theorem freshOpenFile_ge (k : KernelData) : k.openFiles.nextOpenFile ≤ k.freshOpenFile := by
  have lower (fuel start : Nat) : start ≤ nextUnusedGo k.openFileIdsInUse fuel start := by
    induction fuel generalizing start with
    | zero => exact Nat.le_refl _
    | succ fuel ih =>
      change start ≤ if _ then nextUnusedGo _ fuel (start + 1) else start
      split
      · exact Nat.le_trans (Nat.le_succ _) (ih _)
      · exact Nat.le_refl _
  exact lower _ _

theorem freshOpenFile_of_unused (k : KernelData)
    (unused : k.openFileIdsInUse.contains k.openFiles.nextOpenFile = false) :
    k.freshOpenFile = k.openFiles.nextOpenFile := by
  change nextUnusedGo _ k.openFileIdsInUse.size k.openFiles.nextOpenFile = _
  cases k.openFileIdsInUse.size with
  | zero => rfl
  | succ fuel =>
    change (if k.openFileIdsInUse.contains _ then _ else _) = _
    rw [unused]; rfl

theorem openIdsBelowNext_expiredKernel {k : KernelData} (h : openIdsBelowNext k)
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    openIdsBelowNext (expiredKernel k file state deadline time) := by
  refine ⟨?_, h.2⟩
  intro id opened found
  change id < k.openFiles.nextOpenFile
  simp only [expiredKernel, KernelData.notifyReady, OpenFileTable.mapEpolls,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map,
    Std.TreeMap.getElem?_modify] at found
  cases old : k.openFiles.openFiles[id]? with
  | none =>
    split at found
    · rename_i cmp
      have equal : file = id := by simpa using cmp
      subst file
      rw [old] at found
      cases found
    · rw [old] at found
      cases found
  | some before =>
    exact h.1 id before (by simpa only [Std.TreeMap.get?_eq_getElem?] using old)

private def ChoiceKeeps (k : KernelData) (events : List Event)
    (failed : Option (List (AddressSpaceId × Nat))) (processor : CpuInfo) {α : Type}
    (m : SysM α) : Prop :=
  ∀ answers, (∃ err, NotGrowth err ∧ m.run ⟨k, answers, events, failed, processor⟩ = .error (.input err)) ∨
    ∃ a rest, m.run ⟨k, answers, events, failed, processor⟩ =
      .ok (a, ⟨k, rest, events, failed, processor⟩)

section ChoiceKeeps

variable {k : KernelData} {events : List Event} {failed : Option (List (AddressSpaceId × Nat))}
  {processor : CpuInfo} {α β : Type}

private theorem ChoiceKeeps.pure (a : α) : ChoiceKeeps k events failed processor (pure a) :=
  fun answers => .inr ⟨a, answers, rfl⟩

private theorem ChoiceKeeps.throwInput (e : ReplyError) (h : NotGrowth e) :
    ChoiceKeeps k events failed processor (throw (.input e) : SysM α) :=
  fun _ => .inl ⟨e, h, rfl⟩

private theorem ChoiceKeeps.get : ChoiceKeeps k events failed processor (get : SysM Context) :=
  fun answers => .inr ⟨_, answers, rfl⟩

private theorem ChoiceKeeps.readAnswer : ChoiceKeeps k events failed processor readAnswer := by
  intro answers
  cases answers with
  | nil => exact .inl ⟨.missing, fun _ _ _ _ => nofun, rfl⟩
  | cons a rest => exact .inr ⟨a, rest, rfl⟩

private theorem ChoiceKeeps.bind {m : SysM α} {f : α → SysM β}
    (hm : ChoiceKeeps k events failed processor m)
    (hf : ∀ a, ChoiceKeeps k events failed processor (f a)) :
    ChoiceKeeps k events failed processor (m >>= f) := by
  intro answers
  rcases hm answers with ⟨err, ng, h⟩ | ⟨a, rest, h⟩
  · exact .inl ⟨err, ng, by simp only [StateT.run_bind, h]; rfl⟩
  · rcases hf a rest with ⟨err, ng, h'⟩ | ⟨b, rest', h'⟩
    · exact .inl ⟨err, ng, by simp only [StateT.run_bind, h]; exact h'⟩
    · exact .inr ⟨b, rest', by simp only [StateT.run_bind, h]; exact h'⟩

end ChoiceKeeps

theorem open_tag_every (k : KernelData) (answers : List Answer) (events : List Event) :
    (∃ err, Open.FailurePacketTag.read.run ⟨k, answers, events, growths, cpu⟩ = .error (.input err)) ∨
    ∃ tag rest, Open.FailurePacketTag.read.run ⟨k, answers, events, growths, cpu⟩ =
      .ok (tag, ⟨k, rest, events, growths, cpu⟩) := by
  rcases answers with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals simp only [Open.FailurePacketTag.read, readAnswer, StateT.run, bind, StateT.bind,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
    pure, StateT.pure, Except.pure, Except.bind]
  all_goals repeat first
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr ⟨_, _, rfl⟩
    | split

def OpenTruncateTargets (k : KernelData) (r : Open.Resources) (q : Open.Request)
    (P : FileId → FileMetadata → Prop) : Prop :=
  ∀ path, Open.prepare k r q = .ready path → ∀ file md,
    Open.lookup k r q path = .existing file md → q.truncates (k.fileSystem.isDeviceNode file) = true →
    md.kind = .regular → P file md

theorem OpenTruncateTargets.of_no_truncate {k r q P}
    (no : ∀ device, q.truncates device = false) : OpenTruncateTargets k r q P :=
  fun _ _ file _ _ requested _ => Bool.noConfusion ((no (k.fileSystem.isDeviceNode file)).symm.trans requested)

def OpenTruncationNoGap (k : KernelData) (r : Open.Resources) (q : Open.Request) : Prop :=
  OpenTruncateTargets k r q fun file md => k.fileInUseForExec file = false →
    (md.removePrivileges r.credentials).mode = md.mode

def OpenInterpreterNoGap (k : KernelData) (q : Open.Request) : Prop :=
  ∀ file, (q.modifies && k.interpreterMapped file) = false

theorem OpenInterpreterNoGap.of_none {k : KernelData} {q : Open.Request}
    (none : ∀ file, k.interpreterMapped file = false) : OpenInterpreterNoGap k q :=
  fun file => by simp [none file]

theorem OpenInterpreterNoGap.of_readOnly {k : KernelData} {q : Open.Request}
    (readOnly : q.modifies = false) : OpenInterpreterNoGap k q :=
  fun _ => by simp [readOnly]

private theorem filled_zero (k : KernelData) (file : FileId) {pages}
    (zero : k.fileSystem.contents.get? file = some (.known 0 pages)) (indices : List Nat) :
    k.fillHoles file indices = k := by
  have bound : BackingStore.pageCount 0 = 0 := rfl
  unfold KernelData.fillHoles
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, zero, bound, Nat.zero_le, decide_true, Bool.true_or, ↓reduceIte]
    exact ih

private def fileView (k : KernelData) : KernelData :=
  {spaces := k.spaces, fileSystem := k.fileSystem}

private theorem sync_zero (k : KernelData) (file : FileId) {pages}
    (zero : k.fileSystem.contents.get? file = some (.known 0 pages)) :
    k.syncFile file = {k with spaces := ((fileView k).syncFile file).spaces} := by
  have other : (fileView k).fileSystem.contents.get? file = some (.known 0 pages) := zero
  simp only [KernelData.syncFile, filled_zero _ _ zero, filled_zero _ _ other, zero, other, show (fileView k).spaces = k.spaces from rfl]
  split <;> rfl

private theorem trunc_zero (contents : FileContents) (back : BackingStore) :
    ∃ pages, contents.truncate back 0 = (back,.known 0 pages) ∧
      contents.truncate ({} : KernelData).backing 0 = (({} : KernelData).backing,.known 0 pages) := by
  cases contents with
  | unknown => exact ⟨_,rfl,rfl⟩
  | known n p =>
    cases n with
    | zero => exact ⟨_,rfl,rfl⟩
    | succ n => exact ⟨_,rfl,rfl⟩

private theorem truncateContents_zero (k : KernelData) (file : FileId) :
    k.truncateFileContents file 0 = {k with
      spaces := ((fileView k).truncateFileContents file 0).spaces
      fileSystem := ((fileView k).truncateFileContents file 0).fileSystem} := by
  unfold KernelData.truncateFileContents
  cases found : k.fileSystem.contents.get? file with
  | none =>
    simp only [fileView, found]
  | some c =>
    obtain ⟨pages, hc, hv⟩ := trunc_zero c k.backing
    let fs := k.fileSystem.setContents file (.known 0 pages)
    have zero : fs.contents.get? file = some (.known 0 pages) := by
      simp [fs, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?]
    let u := {k with fileSystem := fs}
    have z : u.fileSystem.contents.get? file = some (.known 0 pages) := zero
    have z' : (fileView u).fileSystem.contents.get? file = some (.known 0 pages) := zero
    simp only [fileView, found, hc, hv]
    change u.syncFile file = {k with
      spaces := ((fileView u).syncFile file).spaces
      fileSystem := ((fileView u).syncFile file).fileSystem}
    rw [sync_zero u file z]
    have hfs := congrArg KernelData.fileSystem (sync_zero (fileView u) file z')
    rw [hfs]
    rfl

def TruncateKeepsSpaces (k : KernelData) (file : FileId) : Prop :=
  ((fileView k).truncateFileContents file 0).spaces = k.spaces

theorem truncateKeepsSpaces_iff (k : KernelData) (file : FileId) :
    TruncateKeepsSpaces k file ↔ (k.truncateFileContents file 0).spaces = k.spaces := by
  rw [truncateContents_zero]; rfl

def NoResidentFileMapping (k : KernelData) (file : FileId) : Prop :=
  (k.spaces.foldl (init := []) fun indices _ space =>
    space.mappings.foldl (init := indices) fun indices _ mapping =>
      match mapping.kind.filePage? with
      | some page => if page.file == file then page.index :: indices else indices
      | none => indices).isEmpty = true

theorem truncateKeepsSpaces_of_unmapped {k file} (h : NoResidentFileMapping k file) :
    TruncateKeepsSpaces k file := by
  apply (truncateKeepsSpaces_iff k file).mpr
  unfold KernelData.truncateFileContents
  split
  · rfl
  · rename_i contents found
    obtain ⟨pages, eq, _⟩ := trunc_zero contents k.backing
    rw [eq]
    unfold NoResidentFileMapping at h
    simp only [KernelData.syncFile]
    split
    · rfl
    · rename_i nonempty
      exact (nonempty h).elim

theorem truncateContents_only_files {k : KernelData} {file : FileId} (h : TruncateKeepsSpaces k file) :
    ∃ fs, k.truncateFileContents file 0 = {k with fileSystem := fs} := by
  refine ⟨((fileView k).truncateFileContents file 0).fileSystem, ?_⟩
  rw [truncateContents_zero k, show ((fileView k).truncateFileContents file 0).spaces = _ from h]

theorem truncateFile_only_files {k : KernelData} {file : FileId} (credentials : Credentials)
    (h : TruncateKeepsSpaces k file) : ∃ fs, k.truncateFile file 0 credentials = {k with fileSystem := fs} := by
  unfold KernelData.truncateFile
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨fs, eq⟩ := truncateContents_only_files h
    rw [eq]
    exact ⟨_, rfl⟩

set_option maxHeartbeats 400000 in
theorem open_choice_every_truncation (k : KernelData) (resources : Open.Resources)
    (request : Open.Request)
    (hprepare : ∀ reason, Open.prepare k resources request ≠ .gap reason)
    (hlookup : ∀ path, Open.prepare k resources request = .ready path →
      ∀ reason, Open.lookup k resources request path ≠ .gap reason)
    (hopen : ∀ path, Open.prepare k resources request = .ready path → ∀ file metadata,
      Open.lookup k resources request path = .existing file metadata →
      ∀ reason, Open.openTarget k request file metadata ≠ .error reason)
    (htruncate : OpenTruncationNoGap k resources request)
    (hinterp : OpenInterpreterNoGap k request)
    (answers : List Answer) (events : List Event) :
    (∃ err, NotGrowth err ∧ (Open.Choice.read k resources request).run ⟨k, answers, events, growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ choice rest, (Open.Choice.read k resources request).run
      ⟨k, answers, events, growths, cpu⟩ = .ok (choice, ⟨k, rest, events, growths, cpu⟩) := by
  suffices keeps : ChoiceKeeps k events growths cpu (Open.Choice.read k resources request) from
    keeps answers
  unfold Open.Choice.read
  run_tac Lean.Elab.Tactic.withMainContext do
    for suffix in ["decodeAfterLookup", "decodeTruncationFailure", "reservation"] do
      let n := Lean.Name.str (Lean.Name.num `_private.LinuxUser.Syscalls.Files.Open 0) "LinuxUser"
      let n := ["Syscalls", "Files", "Open", "Choice", suffix].foldl Lean.Name.str n
      Lean.Elab.Tactic.evalTactic (← `(tactic| try unfold $(Lean.mkIdent n)))
  repeat' first
    | exact ChoiceKeeps.pure _
    | exact ChoiceKeeps.throwInput _ (fun _ _ _ _ => nofun)
    | exact ChoiceKeeps.readAnswer
    | exact ChoiceKeeps.get
    | (refine ChoiceKeeps.bind ?_ fun _ => ?_)
    | dsimp only
    | split
    | (exfalso; exact hprepare _ ‹_›)
    | (exfalso; exact hlookup _ ‹_› _ ‹_›)
    | (exfalso; exact hopen _ ‹_› _ _ ‹_› _ ‹_›)
    | (exfalso
       have hm := htruncate _ ‹_› _ _ ‹_› ‹_› ‹_› (by simpa using ‹¬ _ = true›)
       simp_all only [bne_self_eq_false, Bool.false_eq_true])
    | (exfalso
       exact absurd ‹(request.modifies && k.interpreterMapped _) = true›
         (by rw [hinterp]; exact Bool.false_ne_true))

theorem open_choice_every_noGrowth (k : KernelData) (resources : Open.Resources)
    (request : Open.Request)
    (hprepare : ∀ reason, Open.prepare k resources request ≠ .gap reason)
    (hlookup : ∀ path, Open.prepare k resources request = .ready path →
      ∀ reason, Open.lookup k resources request path ≠ .gap reason)
    (hopen : ∀ path, Open.prepare k resources request = .ready path → ∀ file metadata,
      Open.lookup k resources request path = .existing file metadata →
      ∀ reason, Open.openTarget k request file metadata ≠ .error reason)
    (htruncate : ∀ device, request.truncates device = false)
    (hinterp : OpenInterpreterNoGap k request)
    (answers : List Answer) (events : List Event) :
    (∃ err, NotGrowth err ∧ (Open.Choice.read k resources request).run ⟨k, answers, events, growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ choice rest, (Open.Choice.read k resources request).run
      ⟨k, answers, events, growths, cpu⟩ = .ok (choice, ⟨k, rest, events, growths, cpu⟩) := by
  exact open_choice_every_truncation k resources request hprepare hlookup hopen
    (OpenTruncateTargets.of_no_truncate htruncate) hinterp answers events

theorem open_choice_every (k : KernelData) (resources : Open.Resources)
    (request : Open.Request)
    (hprepare : ∀ reason, Open.prepare k resources request ≠ .gap reason)
    (hlookup : ∀ path, Open.prepare k resources request = .ready path →
      ∀ reason, Open.lookup k resources request path ≠ .gap reason)
    (hopen : ∀ path, Open.prepare k resources request = .ready path → ∀ file metadata,
      Open.lookup k resources request path = .existing file metadata →
      ∀ reason, Open.openTarget k request file metadata ≠ .error reason)
    (htruncate : ∀ device, request.truncates device = false)
    (hinterp : OpenInterpreterNoGap k request)
    (answers : List Answer) (events : List Event) :
    (∃ err, (Open.Choice.read k resources request).run ⟨k, answers, events, growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ choice rest, (Open.Choice.read k resources request).run
      ⟨k, answers, events, growths, cpu⟩ = .ok (choice, ⟨k, rest, events, growths, cpu⟩) := by
  obtain ⟨err, _, refused⟩ | chosen := open_choice_every_noGrowth (growths := growths) (cpu := cpu)
    k resources request hprepare hlookup hopen htruncate hinterp answers events
  · exact .inl ⟨err, refused⟩
  · exact .inr chosen

private theorem require_run_of_toOption {α : Type} {recorded : Recorded α} {value : α}
    (known : recorded.toOption = some value) (fact : MissingFact) (context : Context) :
    (recorded.require fact) context = .ok (value, context) := by
  cases recorded
  rename_i stored
  cases stored with
  | none => cases known
  | some stored => cases known; rfl

theorem open_resources_read (k : KernelData) (task : Task) (process : Process)
    (space : AddressSpace) (table : FileTable) (fs : FsContext) (limit : Nat)
    (htask : k.currentTask? = some task) (hprocess : k.currentProcess? = some process)
    (hlimit : (Open.nofileLimit process).toOption = some limit)
    (hspace : k.currentSpace? = some space) (htable : k.currentFileTable? = some table)
    (hfs : k.currentFsContext? = some fs) (answers : List Answer) (events : List Event) :
    Open.Resources.read.run ⟨k, answers, events, growths, cpu⟩ =
      .ok (⟨space, table, fs, task.credentials, task.fileTable, limit,
        k.descriptorCeilingNat⟩, ⟨k, answers, events, growths, cpu⟩) := by
  simp only [Open.Resources.read, getCurrentTask, getProcess, getAddressSpace,
    getFileTable, getFsContext, StateT.run_bind, StateT.run_get, pure_bind,
    htask, hprocess, StateT.run_pure]
  rw [StateT.run, require_run_of_toOption hlimit]
  simp only [hspace, htable, hfs, StateT.run, pure, StateT.pure, Except.pure, bind, Except.bind]

theorem open_descriptor_bound (resources : Open.Resources) (limit : Nat)
    (hresourceLimit : resources.descriptorLimit = limit)
    (softBound : limit ≤ 2 ^ 31)
    (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0) :
    reservation.descriptor < 2 ^ 31 := by
  have lowest := reservation.lowest
  simp only [FileTable.LowestFree, FileTable.lowestFree, Bool.and_eq_true,
    decide_eq_true_eq] at lowest
  have bounded : reservation.descriptor < resources.descriptorLimit := lowest.1.1.2
  exact Nat.lt_of_lt_of_le bounded (Nat.le_trans (Nat.le_of_eq hresourceLimit) softBound)

theorem open_preparation_failure (k : KernelData) (resources : Open.Resources)
    (request : Open.Request) (flags : request.flagsValid = true)
    (modeled : request.hasUnmodeledFlags = false) :
    ∃ allowed : (match Open.prepare k resources request with
      | .fixedFailure expected => Errno.ENOMEM = expected
      | .pathFailure expected => Errno.ENOMEM = expected ∨ Errno.ENOMEM = Errno.ENOMEM
      | .ready _ => Errno.ENOMEM = Errno.ENOMEM
      | .gap _ => False),
      (Open.Choice.read k resources request).run
        ⟨k, [.error Errno.ENOMEM, .flag false, .flag false, .flag false], [], growths, cpu⟩ =
      .ok (.failed Errno.ENOMEM (.preparation Errno.ENOMEM allowed),
        ⟨k, [], [], growths, cpu⟩) := by
  have allowed : (match Open.prepare k resources request with
      | .fixedFailure expected => Errno.ENOMEM = expected
      | .pathFailure expected => Errno.ENOMEM = expected ∨ Errno.ENOMEM = Errno.ENOMEM
      | .ready _ => Errno.ENOMEM = Errno.ENOMEM
      | .gap _ => False) := by
    simp only [Open.prepare, flags, modeled, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases copyPath resources.space k.backing request.pathAddress <;> simp
  refine ⟨allowed, ?_⟩
  unfold Open.Choice.read
  split
  · rename_i reason gap
    simp only [gap] at allowed
  · rename_i expected fixed
    have equal : Errno.ENOMEM = expected := by simpa only [fixed] using allowed
    subst expected
    simp only [readAnswer, Open.FailurePacketTag.read, StateT.run, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
      pure, StateT.pure, Except.pure, Except.bind, ↓reduceDIte]
  · simp only [readAnswer, Open.FailurePacketTag.read, StateT.run, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
      pure, StateT.pure, Except.pure, Except.bind]
    split
    · rename_i equal
      cases equal
      rfl
    · simp only [↓reduceDIte]
      rfl
  · simp only [readAnswer, Open.FailurePacketTag.read, StateT.run, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
      pure, StateT.pure, Except.pure, Except.bind, ↓reduceDIte]

theorem open_choice_exists (k : KernelData) (resources : Open.Resources) (request : Open.Request)
    (hprepare : ∀ reason, Open.prepare k resources request ≠ .gap reason) :
    ∃ answers choice, (Open.Choice.read k resources request).run ⟨k, answers, [], some [], cpu⟩ =
      .ok (choice, ⟨k, [], [], some [], cpu⟩) := by
  cases hv : request.flagsValid with
  | true =>
    cases hm : request.hasUnmodeledFlags with
    | true =>
      exact (hprepare "open flag behavior is outside the model" (by
        simp only [Open.prepare, hv, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte])).elim
    | false =>
      obtain ⟨_, run⟩ := open_preparation_failure (growths := some []) (cpu := cpu)
        k resources request hv hm
      exact ⟨_, _, run⟩
  | false =>
    let e := Errno.EINVAL
    have fixed : Open.prepare k resources request = .fixedFailure e := by
      simp only [Open.prepare, hv, Bool.not_false, ↓reduceIte]
      rfl
    have allow : (match Open.prepare k resources request with
        | .fixedFailure x => e = x
        | .pathFailure x => e = x ∨ e = Errno.ENOMEM
        | .ready _ => e = Errno.ENOMEM
        | .gap _ => False) := by rw [fixed]
    refine ⟨[.error e, .flag false, .flag false, .flag false], .failed e (.preparation e allow), ?_⟩
    unfold Open.Choice.read
    split <;> rename_i eq <;> rw [fixed] at eq <;> cases eq
    simp only [readAnswer, Open.FailurePacketTag.read, StateT.run, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set,
      pure, StateT.pure, Except.pure, Except.bind, ↓reduceDIte]

end LinuxUserProofs.VM
