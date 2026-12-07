import LinuxUserProofs.VM.SyscallCommon
import LinuxUserProofs.VM.ExitRelease

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs.Syscall
open X86.UserProcess (CodeMap)

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {cpu : CpuInfo}

theorem releaseDriver_noKvm {k : KernelData} (h : NoKvm k) (id : OpenFileId) :
    (k.releaseDriverFile id).releaseDriverReferences id = k := by
  have released : k.releaseDriverFile id = k := by
    unfold KernelData.releaseDriverFile
    cases hf : k.openFiles.openFiles.get? id with
    | none => rfl
    | some f =>
      simp only
      cases ht : f.target with
      | driver d =>
        cases d with
        | kvm o => exact absurd ht (h.files id f hf o)
        | null _ | nsm _ => rfl
      | _ => rfl
  rw [released]
  unfold KernelData.releaseDriverReferences
  cases hf : k.openFiles.openFiles.get? id with
  | none => rfl
  | some f =>
    simp only
    cases f.target with
    | eventfd _ =>
      simp [OpenTarget.testEventfd, KernelData.releaseEventfdIrqfd, KernelData.releaseEventfdIoeventfds, h.vms]
    | _ => rfl

theorem noKvm_setOpenFileOffset {k : KernelData} (h : NoKvm k)
    (id : OpenFileId) (file : OpenFile) (offset : Nat)
    (target : ∀ o, file.target ≠ .driver (.kvm o)) :
    NoKvm (k.setOpenFileOffset id file offset) := by
  refine ⟨?_, h.vms⟩
  intro id' file' found o
  simp only [KernelData.setOpenFileOffset, OpenFileTable.insert,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact target o
  · exact h.files id' file' (by simpa only [Std.TreeMap.get?_eq_getElem?] using found) o

theorem noKvm_mapEpolls {k : KernelData} (h : NoKvm k) (g : Epoll.State → Epoll.State) :
    NoKvm { k with openFiles := k.openFiles.mapEpolls g } := by
  refine ⟨fun id file hf o hko => ?_, h.vms⟩
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hno := h.files id f₀ (by rw [Std.TreeMap.get?_eq_getElem?]; exact hf₀)
  cases ht : f₀.target with
  | driver d =>
    cases d with
    | kvm o' => exact hno o' ht
    | null _ | nsm _ => simp [ht, OpenTarget.testEpoll] at hko
  | epoll st => simp [ht, OpenTarget.testEpoll] at hko
  | _ => simp [ht, OpenTarget.testEpoll] at hko

theorem noKvm_eraseOpenFile {k : KernelData} (h : NoKvm k) (id : OpenFileId) :
    NoKvm { k with openFiles := k.openFiles.erase id } := by
  have erased : NoKvm
      { k with openFiles := { k.openFiles with openFiles := k.openFiles.openFiles.erase id } } := by
    refine ⟨fun id' file hf o => ?_, h.vms⟩
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at hf
    split at hf
    · simp at hf
    · exact h.files id' file (by rw [Std.TreeMap.get?_eq_getElem?]; exact hf) o
  exact noKvm_mapEpolls erased _

structure ReleaseKept (k k' : KernelData) : Prop where
  current : k'.current = k.current
  tasks : k'.tasks = k.tasks
  spaces : k'.spaces = k.spaces
  backing : k'.backing = k.backing
  processes : k'.processes = k.processes
  fileSystem : k'.fileSystem = k.fileSystem
  ttys : k'.ttys = k.ttys
  noKvm : NoKvm k'
  sockets : k'.sockets = k.sockets

theorem ReleaseKept.notifyPipe {k k' : KernelData} (h : ReleaseKept k k') (pipe : PipeId)
    (events : BitVec 32) :
    ReleaseKept k ((k'.notifyPipeReaders pipe events).notifyPipeWriters pipe events) :=
  ⟨h.current, h.tasks, h.spaces, h.backing, h.processes, h.fileSystem, h.ttys,
    noKvm_mapEpolls (noKvm_mapEpolls h.noKvm _) _, h.sockets⟩

theorem ReleaseKept.dropUnopenedPipes {k k' : KernelData} (h : ReleaseKept k k') :
    ReleaseKept k k'.dropUnopenedPipes :=
  ⟨h.current, h.tasks, h.spaces, h.backing, h.processes, h.fileSystem, h.ttys,
    ⟨h.noKvm.files, h.noKvm.vms⟩, h.sockets⟩

def releasedFileResources (s : KernelData) (file : OpenFileId) : KernelData :=
  let released := s.openFiles.openFiles.get? file
  let s := (s.releaseDriverFile file).releaseDriverReferences file
  let s := { s with openFiles := s.openFiles.erase file }
  let s := match released with
    | some opened =>
      match opened.target.testPipe with
      | .is id =>
        if opened.hasFlag Syscalls.Files.OpenFlags.O_PATH ||
            s.pipeHasReader id == s.pipeHasWriter id then s
        else
          (s.notifyPipeReaders id Epoll.anyEvents).notifyPipeWriters id Epoll.anyEvents
      | .isNot | .unknown => s
    | none => s
  s.dropUnopenedPipes

theorem releasedFileResources_kept {k : KernelData} (h : NoKvm k) (id : OpenFileId) :
    ReleaseKept k (releasedFileResources k id) := by
  simp only [releasedFileResources, releaseDriver_noKvm h id]
  have erased : ReleaseKept k { k with openFiles := k.openFiles.erase id } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, noKvm_eraseOpenFile h id, rfl⟩
  apply ReleaseKept.dropUnopenedPipes
  repeat' split
  all_goals first | exact erased | exact erased.notifyPipe _ _

def closeKernel (k : KernelData) (task : Task) (fd : Nat) (id : OpenFileId) : KernelData :=
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  if closed.openFileHeld id then closed else releasedFileResources closed id

theorem closeKernel_releaseKept {k : KernelData} (h : NoKvm k) (task : Task) (fd : Nat)
    (id : OpenFileId) : ReleaseKept k (closeKernel k task fd id) := by
  unfold closeKernel
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have hk : NoKvm closed := ⟨h.files, h.vms⟩
  change ReleaseKept k (if closed.openFileHeld id then closed else releasedFileResources closed id)
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hk, rfl⟩
  · have r := releasedFileResources_kept hk id
    exact ⟨r.current, r.tasks, r.spaces, r.backing, r.processes, r.fileSystem, r.ttys, r.noKvm, r.sockets⟩

theorem closeKernel_kept {k : KernelData} (h : NoKvm k) (task : Task) (fd : Nat)
    (id : OpenFileId) :
    (closeKernel k task fd id).current = k.current ∧ (closeKernel k task fd id).tasks = k.tasks ∧
      (closeKernel k task fd id).spaces = k.spaces ∧
      (closeKernel k task fd id).backing = k.backing ∧ NoKvm (closeKernel k task fd id) :=
  have r := closeKernel_releaseKept h task fd id
  ⟨r.current, r.tasks, r.spaces, r.backing, r.noKvm⟩

structure QuietCloseFile (k : KernelData) (id : OpenFileId) : Prop where
  pipe : ∀ opened, k.openFiles.openFiles.get? id = some opened → ∀ pid,
    opened.target = .pipe pid → opened.hasFlag OpenFlags.O_PATH = false →
      (k.openFileHeldByDescriptorOrWait id) = true ∨
        k.openFileWatchedByScanningEpoll id = false
  socket : ∀ opened, k.openFiles.openFiles.get? id = some opened → ∀ sid,
    opened.target = .socket sid →
      (k.openFileHeldByDescriptorOrWait id) = true

private theorem openFileHeld_socket {k : KernelData} {id : OpenFileId} {opened : OpenFile}
    {sid : SocketId} (found : k.openFiles.openFiles.get? id = some opened)
    (target : opened.target = .socket sid) :
    k.openFileHeld id = (k.openFileHeldByDescriptorOrWait id) := by
  rw [Std.TreeMap.get?_eq_getElem?] at found
  simp [KernelData.openFileHeld, KernelData.openFileHeldByDriver, KernelData.openFileHeldByKvm,
    KernelData.openFileHeldByVcpuMapping, KernelData.openFileHeldByKvmRun, found, target, OpenTarget.testKvmObject]

theorem QuietCloseFile.gap {k : KernelData} {id : OpenFileId} (q : QuietCloseFile k id) :
    k.pipeReleaseGap? id = none := by
  by_cases held : k.openFileHeld id = true
  · simp [KernelData.pipeReleaseGap?, held]
  · cases f : k.openFiles.openFiles.get? id with
    | none => simp [KernelData.pipeReleaseGap?, -Std.TreeMap.get?_eq_getElem?, held, f]
    | some opened =>
      cases t : opened.target with
      | pipe pid =>
        cases op : opened.hasFlag OpenFlags.O_PATH
        · rcases q.pipe opened f pid t op with yes | scan
          · exact False.elim (held ((openFileHeld_pipe f t).trans yes))
          · simp [KernelData.pipeReleaseGap?, -Std.TreeMap.get?_eq_getElem?, held, f, t, OpenTarget.testPipe, op, scan]
        · simp [KernelData.pipeReleaseGap?, -Std.TreeMap.get?_eq_getElem?, held, f, t, OpenTarget.testPipe, op]
      | _ => simp [KernelData.pipeReleaseGap?, -Std.TreeMap.get?_eq_getElem?, held, f, t, OpenTarget.testPipe]

theorem quietClose_release {k : KernelData} {task : Task} {fd : Nat} {id : OpenFileId}
    (q : QuietCloseFile (k.modifyFileTable task.fileTable (·.erase fd)) id) :
    (k.modifyFileTable task.fileTable (·.erase fd)).releaseOpenFileChecked id =
      .ok (closeKernel k task fd id) := by
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have gap : closed.pipeReleaseGap? id = none := q.gap
  change closed.releaseOpenFileChecked id =
    .ok (if closed.openFileHeld id then closed else releasedFileResources closed id)
  simp only [KernelData.releaseOpenFileChecked, gap, KernelData.releaseOpenFile]
  cases h : closed.openFileHeld id with
  | true => rfl
  | false =>
    cases f : closed.openFiles.openFiles.get? id with
    | none => simp only [releasedFileResources, f, Option.map_none]; rfl
    | some opened =>
      cases t : opened.target with
      | socket sid =>
        exact False.elim (Bool.noConfusion (h.symm.trans ((openFileHeld_socket f t).trans (q.socket _ f _ t))))
      | _ =>
        simp only [releasedFileResources, f, Option.map_some, t, OpenTarget.testSocket]
        rfl

private theorem quietClose_sameSockets {k : KernelData} {task : Task} {fd : Nat} {id : OpenFileId}
    (hk : NoKvm k) : (closeKernel k task fd id).sockets = k.sockets :=
  (closeKernel_releaseKept hk task fd id).sockets

theorem quietClose_nsm {k : KernelData} {id : OpenFileId} {file : OpenFile}
    (found : k.openFiles.openFiles.get? id = some file) {node : FileId}
    (nsm : file.target = .driver (.nsm node)) :
    QuietCloseFile k id := by
  constructor <;> intro opened lookup obj target <;> rw [found] at lookup <;> cases lookup <;>
    rw [nsm] at target <;> cases target

theorem releaseOpenFile_vsock {k : KernelData} {id : OpenFileId} {file : OpenFile}
    {sid : SocketId} (found : k.openFiles.openFiles.get? id = some file)
    (target : file.target = .socket sid) (unheld : k.openFileHeld id = false)
    (gap : k.pipeReleaseGap? id = none) :
    let released := releasedFileResources k id
    k.releaseOpenFileChecked id = .ok
      { released with sockets.sockets := released.sockets.sockets.erase sid } := by
  simp only [KernelData.releaseOpenFileChecked, gap, KernelData.releaseOpenFile, unheld,
    Bool.false_eq_true, ↓reduceIte, found, Option.map_some, target, OpenTarget.testSocket,
    OpenTarget.testPipe, releasedFileResources]
  rfl

theorem close_execute_events {k next : KernelData} {args : RawArguments} {task : Task}
    {table : FileTable} {entry : DescriptorEntry} {file : OpenFile} {events : List Event}
    (current : k.currentTask? = some task) (tableFound : k.currentFileTable? = some table)
    (descriptor : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (opened : k.openFiles.openFiles.get? entry.openFileId = some file)
    (released : (k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
      ).releaseOpenFileChecked entry.openFileId = .ok next)
    (outputs : (setReleased next).run ⟨k, [], [], none, cpu⟩ = .ok ((), ⟨next, [], events, none, cpu⟩))
    (referenced : next.allKvmReferenced = true) (present : next.currentTask?.isSome = true) :
    Syscalls.execute k Close.number args [.value 0] cpu = .ok ⟨.returns 0, next, events⟩ := by
  have gap : (k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
      ).pipeReleaseGap? entry.openFileId = none := by
    cases h : KernelData.pipeReleaseGap? _ _ with
    | none => rfl
    | some why => simp only [KernelData.releaseOpenFileChecked, h] at released; cases released
  have successor : (Close.effect k task
      ⟨(args.arg1.setWidth 32).toNat, entry, file, descriptor, opened⟩ .complete).kernel = next := by
    have release := released
    simp only [KernelData.releaseOpenFileChecked, gap, pure, Except.pure, Except.ok.injEq] at release
    exact release
  let body := Outcome.returns <$> Close.execute (Close.Arguments.decode args)
  have ran : body.run ⟨k, [.value 0], [], none, cpu⟩ =
      .ok (.returns 0, ⟨next, [], events, none, cpu⟩) := by
    have ctx := descriptorContext_run k table _ entry file
      ⟨k, [.value 0], [], none, cpu⟩ descriptor opened
    simp only [body, Close.execute, Close.Arguments.decode, getFileTable, StateT.run_map,
      StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure, ctx]
    simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, current, pure, StateT.pure, Except.pure, Except.bind, gap]
    simp only [Close.Choice.read, readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind,
      Functor.map, applyRelease, successor]
    simp only [StateT.run] at outputs
    simp only [outputs, Close.effect] <;> rfl
  change runOutcome k [.value 0] (withDriverReleaseOnReturn body) cpu = _
  have wrapped := withDriverReleaseOnReturn_run_returns body _ _ 0 ran referenced present
  simp only [runOutcome, wrapped]
  rfl

theorem close_execute_vsock {k : KernelData} {args : RawArguments} {task : Task}
    {table : FileTable} {entry : DescriptorEntry} {file : OpenFile} {sid : SocketId}
    {sock : Socket} {state : Socket.VsockState} (hk : NoKvm k)
    (current : k.currentTask? = some task) (tableFound : k.currentFileTable? = some table)
    (descriptor : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (opened : k.openFiles.openFiles.get? entry.openFileId = some file)
    (target : file.target = .socket sid) (socket : k.socket? sid = some sock)
    (vsock : sock.protocolState = .vsock state)
    (unheld : (k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
      ).openFileHeld entry.openFileId = false)
    (gap : (k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
      ).pipeReleaseGap? entry.openFileId = none) :
    let closed := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    let released := releasedFileResources closed entry.openFileId
    Syscalls.execute k Close.number args [.value 0] cpu = .ok ⟨.returns 0,
      { released with sockets.sockets := released.sockets.sockets.erase sid },
      if state matches .connected .. then [.socketOutput sid .vsockClose] else []⟩ := by
  intro closed released
  let next : KernelData := {released with sockets.sockets := released.sockets.sockets.erase sid}
  have hclosed : NoKvm closed := ⟨hk.files, hk.vms⟩
  have kept := releasedFileResources_kept hclosed entry.openFileId
  have noKvm : NoKvm next := ⟨kept.noKvm.files, kept.noKvm.vms⟩
  have outputs := setReleased_eraseVsock ⟨k, [], [], none, cpu⟩ next sid sock state socket vsock (by
    change released.sockets.sockets.erase sid = k.sockets.sockets.erase sid
    rw [show released.sockets = closed.sockets from kept.sockets]
    rfl)
  have present : next.currentTask?.isSome = true := by
    change released.currentTask?.isSome = true
    have found : released.currentTask? = closed.currentTask? := by
      unfold KernelData.currentTask? KernelData.task?
      rw [show released.current = closed.current from kept.current,
        show released.tasks = closed.tasks from kept.tasks]
    rw [found, show closed.currentTask? = k.currentTask? from rfl, current]
    rfl
  exact close_execute_events current tableFound descriptor opened
    (releaseOpenFile_vsock opened target unheld gap)
    (by cases state <;> simpa only [next, List.nil_append] using outputs) noKvm.allKvmReferenced present

inductive CloseOutcome (k : KernelData) (args : RawArguments) : BitVec 64 → KernelData → Prop where
  | badf {table : FileTable} (htable : k.currentFileTable? = some table)
      (h : ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
        k.openFiles.openFiles.get? entry.openFileId = none) :
      CloseOutcome k args Errno.EBADF.result k
  | closed {task : Task} {table : FileTable} {entry : DescriptorEntry}
      (htask : k.currentTask? = some task) (htable : k.currentFileTable? = some table)
      (h : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
      (hfile : (k.openFiles.openFiles.get? entry.openFileId).isSome = true)
      (hgap : QuietCloseFile (k.modifyFileTable task.fileTable
        (·.erase (args.arg1.setWidth 32).toNat)) entry.openFileId) :
      CloseOutcome k args 0 (closeKernel k task (args.arg1.setWidth 32).toNat entry.openFileId)

theorem CloseOutcome.restart {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (h : CloseOutcome k args value k') : Errno.restartCode? value = none := by
  cases h <;> decide

theorem CloseOutcome.kept {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (hkvm : NoKvm k) (h : CloseOutcome k args value k') :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.spaces = k.spaces ∧
      k'.backing = k.backing := by
  cases h with
  | badf => exact ⟨rfl, rfl, rfl, rfl⟩
  | closed =>
    obtain ⟨h1, h2, h3, h4, -⟩ := closeKernel_kept hkvm _ _ _
    exact ⟨h1, h2, h3, h4⟩

theorem close_every (k : KernelData) (args : RawArguments) (answers : List Answer)
    (task : Task) (table : FileTable) (htask : k.currentTask? = some task)
    (htable : k.currentFileTable? = some table)
    (hopen : let fd := (args.arg1.setWidth 32).toNat
      ∀ entry, table.descriptors.get? fd = some entry →
        (k.openFiles.openFiles.get? entry.openFileId).isSome = true ∧
          QuietCloseFile (k.modifyFileTable task.fileTable (·.erase fd)) entry.openFileId)
    (hkvm : NoKvm k) :
    (∃ err, Syscalls.execute k Close.number args answers cpu = .error (.input err)) ∨
      ∃ value k', CloseOutcome k args value k' ∧
        Syscalls.execute k Close.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  have present : k.currentTask?.isSome = true := by rw [htask]; rfl
  have hexec : Syscalls.execute k Close.number args answers cpu = runOutcome k answers
      (withDriverReleaseOnReturn (Outcome.returns <$> Close.execute (Close.Arguments.decode args)))
      cpu :=
    rfl
  rw [hexec]
  have finish : ∀ (k' : KernelData) (rest : List Answer) (value : BitVec 64),
      (Outcome.returns <$> Close.execute (Close.Arguments.decode args)).run
          ⟨k, answers, [], none, cpu⟩ =
        .ok (.returns value, ⟨k', rest, [], none, cpu⟩) → k'.allKvmReferenced = true →
      k'.currentTask?.isSome = true → CloseOutcome k args value k' →
      (∃ err, runOutcome k answers (withDriverReleaseOnReturn
          (Outcome.returns <$> Close.execute (Close.Arguments.decode args))) cpu =
        .error (.input err)) ∨
        ∃ value k', CloseOutcome k args value k' ∧ runOutcome k answers (withDriverReleaseOnReturn
          (Outcome.returns <$> Close.execute (Close.Arguments.decode args))) cpu =
            .ok ⟨.returns value, k', []⟩ := by
    intro k' rest value ran referenced' present' hout
    exact runOutcome_release_every _ hout ran referenced' present'
  cases hentry : table.descriptors.get? (args.arg1.setWidth 32).toNat with
  | none =>
    have ran : (Outcome.returns <$> Close.execute (Close.Arguments.decode args)).run
        ⟨k, answers, [], none, cpu⟩ =
          .ok (.returns Errno.EBADF.result, ⟨k, answers, [], none, cpu⟩) := by
      simp only [Close.execute, Close.Arguments.decode, getFileTable, StateT.run_map,
        StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure,
        descriptorContext_run_none k table _ _ hentry]
      rfl
    exact finish k answers _ ran hkvm.allKvmReferenced present
      (.badf htable fun _ found => by rw [hentry] at found; cases found)
  | some entry =>
    obtain ⟨presentFile, hgap⟩ := hopen entry hentry
    obtain ⟨file, openFound⟩ := Option.isSome_iff_exists.mp presentFile
    have hctx := descriptorContext_run k table _ entry file ⟨k, answers, [], none, cpu⟩ hentry
      openFound
    obtain ⟨h1, h2, -, -, hk'⟩ := closeKernel_kept hkvm task (args.arg1.setWidth 32).toNat
      entry.openFileId
    have present' : (closeKernel k task (args.arg1.setWidth 32).toNat
        entry.openFileId).currentTask?.isSome = true := by
      have : (closeKernel k task (args.arg1.setWidth 32).toNat entry.openFileId).currentTask? =
          k.currentTask? := by
        unfold KernelData.currentTask? KernelData.task?; rw [h1, h2]
      rw [this]; exact present
    cases answers with
    | nil =>
      left
      refine ⟨.missing, runOutcome_release_error k [] _ _ ?_⟩
      simp only [Close.execute, Close.Arguments.decode, getFileTable, StateT.run_map,
        StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
      simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, htask, pure, StateT.pure, Except.pure, Except.bind, hgap.gap]
      rfl
    | cons a rest =>
      by_cases ha : a = .value 0
      · subst ha
        have ran : (Outcome.returns <$> Close.execute (Close.Arguments.decode args)).run
            ⟨k, .value 0 :: rest, [], none, cpu⟩ = .ok (.returns 0,
              ⟨closeKernel k task (args.arg1.setWidth 32).toNat entry.openFileId, rest, [], none,
                cpu⟩) := by
          simp only [Close.execute, Close.Arguments.decode, getFileTable, StateT.run_map,
            StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
          simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
            StateT.get, htask, pure, StateT.pure, Except.pure, Except.bind, hgap.gap]
          have successor : (Close.effect k task
              ⟨(args.arg1.setWidth 32).toNat, entry, file, hentry, openFound⟩ .complete).kernel =
                closeKernel k task (args.arg1.setWidth 32).toNat entry.openFileId := by
            have release := quietClose_release hgap
            simp only [KernelData.releaseOpenFileChecked, hgap.gap, pure, Except.pure,
              Except.ok.injEq] at release
            exact release
          have outputs := setReleased_sameSockets ⟨k, rest, [], none, cpu⟩ _
            (quietClose_sameSockets (task := task) (fd := (args.arg1.setWidth 32).toNat)
              (id := entry.openFileId) hkvm)
          simp only [StateT.run] at outputs
          simp only [Close.Choice.read, readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get,
            MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure,
            Except.pure, Except.bind, Functor.map, applyRelease, successor]
          simp only [outputs, Close.effect] <;> rfl
        exact finish _ rest 0 ran hk'.allKvmReferenced present'
          (.closed htask htable hentry presentFile hgap)
      · left
        refine ⟨.invalid, runOutcome_release_error k _ _ _ ?_⟩
        simp only [Close.execute, Close.Arguments.decode, getFileTable, StateT.run_map,
          StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
        simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
          StateT.get, htask, pure, StateT.pure, Except.pure, Except.bind, hgap.gap]
        simp only [Close.Choice.read, readAnswer, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure,
          Except.pure, Except.bind, Functor.map]
        cases a with
        | value v =>
          have hv : v ≠ 0 := fun h => ha (by rw [h])
          cases v with
          | zero => exact absurd rfl hv
          | succ n => rfl
        | _ => rfl

structure CloseReady (k : KernelData) (args : RawArguments) : Prop where
  table : ∃ task table, k.currentTask? = some task ∧ k.currentFileTable? = some table ∧
    let fd := (args.arg1.setWidth 32).toNat
    ∀ entry, table.descriptors.get? fd = some entry →
      (k.openFiles.openFiles.get? entry.openFileId).isSome = true ∧
        QuietCloseFile (k.modifyFileTable task.fileTable (·.erase fd)) entry.openFileId
  kvm : NoKvm k

theorem close_every_of_ready (k : KernelData) (args : RawArguments) (answers : List Answer)
    (h : CloseReady k args) :
    (∃ err, Syscalls.execute k Close.number args answers cpu = .error (.input err)) ∨
      ∃ value k', CloseOutcome k args value k' ∧
        Syscalls.execute k Close.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  obtain ⟨⟨task, table, htask, htable, hopen⟩, hkvm⟩ := h
  exact close_every k args answers task table htask htable hopen hkvm

theorem CloseOutcome.memory {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} {code : CodeMap} (hkvm : NoKvm k) (h : CloseOutcome k args value k') :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.spaces = k.spaces ∧ CodeKept k k' code := by
  obtain ⟨h1, h2, h3, h4⟩ := h.kept hkvm
  exact ⟨h1, h2, h3, .of_backing h4⟩

theorem CloseOutcome.processes {k : KernelData} {args : RawArguments} {value : BitVec 64}
    {k' : KernelData} (hkvm : NoKvm k) (h : CloseOutcome k args value k') :
    k'.processes = k.processes := by
  cases h with
  | badf => rfl
  | closed => exact (closeKernel_releaseKept hkvm _ _ _).processes

theorem CloseReady.setPhase {k : KernelData} {args : RawArguments} {t : Tid} {task : Task}
    (h : CloseReady k args) (hcurrent : k.current = some t) (htask : k.task? t = some task)
    (runs : task.heldWait = none) (phase : Task.Phase)
    (runs' : ({ task with phase } : Task).heldWait = none) :
    CloseReady (k.setTask t { task with phase }) args := by
  have current : k.currentTask? = some task := by simp [KernelData.currentTask?, hcurrent, htask]
  have current' : (k.setTask t { task with phase }).currentTask? = some { task with phase } := by
    simp [KernelData.currentTask?, hcurrent, task?_setTask]
  obtain ⟨⟨caller, table, hcaller, htable, files⟩, hkvm⟩ := h
  obtain rfl := Option.some.inj (hcaller.symm.trans current)
  refine ⟨⟨_, table, current', ?_, fun entry found => ?_⟩, ⟨hkvm.files, hkvm.vms⟩⟩
  · rw [KernelData.currentFileTable?, current']
    change k.fileTable? caller.fileTable = some table
    simpa only [KernelData.currentFileTable?, current, Option.bind_some] using htable
  · obtain ⟨present, gap⟩ := files entry found
    refine ⟨present, ?_⟩
    let closed := k.modifyFileTable caller.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    change QuietCloseFile (closed.setTask t { caller with phase }) entry.openFileId
    have held := openFileHeldByDescriptorOrWait_eq_of_agree_off closed
      (closed.setTask t { caller with phase }) t rfl
      (fun other different => by rw [task?_setTask]; simp [Ne.symm different])
      (fun other found => by change k.task? t = some other at found; simp_all)
      (fun other found => by rw [task?_setTask] at found; simp_all)
      entry.openFileId
    constructor
    · intro opened found pipe target flags
      rw [held]
      exact gap.pipe opened found pipe target flags
    · intro opened found sid target
      rw [held]
      exact gap.socket opened found sid target

theorem CloseOutcome.execute {k k' : KernelData} {args : RawArguments} {value : BitVec 64}
    (hkvm : NoKvm k) (h : CloseOutcome k args value k') (cpu : CpuInfo) :
    ∃ answers, Syscalls.execute k Close.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  cases h with
  | @badf table htable absent =>
    have present : k.currentTask?.isSome = true := by
      cases ht : k.currentTask? with
      | none => simp [KernelData.currentFileTable?, ht] at htable
      | some _ => rfl
    have ran : (Outcome.returns <$> Close.execute (Close.Arguments.decode args)).run
        ⟨k, [], [], none, cpu⟩ =
          .ok (.returns Errno.EBADF.result, ⟨k, [], [], none, cpu⟩) := by
      cases hentry : table.descriptors.get? (args.arg1.setWidth 32).toNat with
      | none =>
        simp only [Close.execute, Close.Arguments.decode, getFileTable, StateT.run_map,
          StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure,
          descriptorContext_run_none k table _ _ hentry]
        rfl
      | some entry =>
        simp only [Close.execute, Close.Arguments.decode, getFileTable, StateT.run_map,
          StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure,
          descriptorContext_run_dangling k table _ entry _ hentry (absent entry hentry)]
        rfl
    exact ⟨[], runOutcome_release_rest k k [] [] _ _ ran hkvm.allKvmReferenced present⟩
  | @closed task table entry htask htable hentry presentFile hgap =>
    have present : k.currentTask?.isSome = true := by rw [htask]; rfl
    obtain ⟨file, openFound⟩ := Option.isSome_iff_exists.mp presentFile
    have r := closeKernel_releaseKept hkvm task (args.arg1.setWidth 32).toNat entry.openFileId
    have present' : (closeKernel k task (args.arg1.setWidth 32).toNat
        entry.openFileId).currentTask?.isSome = true := by
      have same : (closeKernel k task (args.arg1.setWidth 32).toNat
          entry.openFileId).currentTask? = k.currentTask? := by
        unfold KernelData.currentTask? KernelData.task?
        rw [r.current, r.tasks]
      rw [same]
      exact present
    exact ⟨[.value 0], close_execute_events htask htable hentry openFound
      (quietClose_release hgap) (setReleased_sameSockets _ _ (quietClose_sameSockets hkvm))
      r.noKvm.allKvmReferenced present'⟩

theorem close_reply_exists (k : KernelData) (args : RawArguments)
    (ready : CloseReady k args) (cpu : CpuInfo) :
    ∃ answers value next, CloseOutcome k args value next ∧
      Syscalls.execute k Close.number args answers cpu = .ok ⟨.returns value, next, []⟩ := by
  obtain ⟨⟨task, table, htask, htable, hopen⟩, hkvm⟩ := ready
  have outcome : ∃ value next, CloseOutcome k args value next := by
    cases hentry : table.descriptors.get? (args.arg1.setWidth 32).toNat with
    | none => exact ⟨_, _, .badf htable fun _ found => by rw [hentry] at found; cases found⟩
    | some entry =>
      obtain ⟨presentFile, hgap⟩ := hopen entry hentry
      exact ⟨_, _, .closed htask htable hentry presentFile hgap⟩
  obtain ⟨value, next, outcome⟩ := outcome
  obtain ⟨answers, ran⟩ := outcome.execute hkvm cpu
  exact ⟨answers, value, next, outcome, ran⟩

theorem close_outcome_resources {k after : KernelData} {args : RawArguments}
    {value : BitVec 64} (hkvm : NoKvm k) (outcome : CloseOutcome k args value after) :
    after.processes = k.processes ∧ after.fileSystem = k.fileSystem ∧ after.ttys = k.ttys := by
  cases outcome with
  | badf => exact ⟨rfl, rfl, rfl⟩
  | closed =>
    exact ⟨(closeKernel_releaseKept hkvm _ _ _).processes,
      (closeKernel_releaseKept hkvm _ _ _).fileSystem, (closeKernel_releaseKept hkvm _ _ _).ttys⟩

theorem Agrees.reply_close_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hquiet : CallerQuiet x.machine.external task)
    (hnumber : e.context.get .rax &&& 0xffffffff = Close.number)
    (hready : CloseReady x.machine.external (Engine.syscallArguments e.context))
    (haddr : img.blockAddr f cont = some (e.complete 0).RIP)
    (hthread : ∀ value, ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (hhandler : ¬HandlerAt x.machine.external t (e.complete 0).RIP)
    (answers : List Syscalls.Answer) :
    step img K x (.reply answers) = .reject ∨
      ∃ (value : BitVec 64) (k' : KernelData),
        CloseOutcome x.machine.external (Engine.syscallArguments e.context) value k' ∧
        ReplyReturns L x answers t f cont s body task e value k' := by
  refine h.reply_memory_every _ hcurrent hpos htask hphase hquiet (fun answers => ?_)
    (fun _ _ hout => hout.memory hready.kvm) (fun _ _ hout => hout.processes hready.kvm)
    (fun _ _ hout => hout.restart) (fun _ => haddr)
    hthread hF hb (fun _ => hhandler) answers
  rw [hnumber]
  exact close_every_of_ready _ _ answers hready

theorem Agrees.syscall_close_every {x : State img} (h : Agrees L x) {t : Tid}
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
    (hnumber : (Machine.ThreadContext.capture x.machine).get .rax &&& 0xffffffff = Close.number)
    (hready : CloseReady x.machine.external
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)))
    (hhandler : ¬HandlerAt x.machine.external t (BitVec.add x.machine.RIP 2#64)) :
    let m := pending x.machine t task inputs.bits
    let e := entryOf (attemptState x.machine inputs.bits)
    let y : State img :=
      ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel (.block f site cont s)))⟩
    step img K x (.run inputs) = .next y [] ∧ Agrees L y ∧
      ∀ answers, step img K y (.reply answers) = .reject ∨
        ∃ (value : BitVec 64) (k' : KernelData),
          CloseOutcome m.external
            (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)) value k' ∧
          ReplyReturns L y answers t f cont s body task e value k' :=
  have hready' := hready.setPhase hcurrent htask (by simp [Task.heldWait, huser])
    (.syscall (entryOf (attemptState x.machine inputs.bits))) rfl
  h.syscall_memory_every hcurrent hpos htask huser hquiet hstep hsys haddr hF hb inputs _
    (fun answers => by
      rw [entryOf_number, hnumber, entryOf_arguments]
      exact close_every_of_ready _ _ answers hready')
    (fun _ _ hout => hout.memory hready'.kvm) (fun _ _ hout => hout.processes hready'.kvm)
    (fun _ _ hout => hout.restart) hhandler

end LinuxUserProofs.VM
