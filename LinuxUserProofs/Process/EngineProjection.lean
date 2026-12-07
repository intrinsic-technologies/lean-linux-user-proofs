import LinuxUserProofs.Step.TwoProcessFrame

namespace LinuxUserProofs.EngineProjection

open LinuxUser

structure Child where
  tid : Tid
  task : Task
  process : Process
  space : AddressSpace
  descriptors : FileTable
  fs : FsContext

def Child.At (c : Child) (k : KernelData) : Prop :=
  k.current = some c.tid ∧ k.task? c.tid = some c.task ∧ c.task.process = c.tid.toProcessId ∧
  k.process? c.task.process = some c.process ∧ k.space? c.task.space = some c.space ∧
  k.fileTable? c.task.fileTable = some c.descriptors ∧ k.fsContext? c.task.fsContext = some c.fs

def Child.keepFile (c : Child) (reader file : OpenFileId) : Bool :=
  file == reader || c.descriptors.descriptors.toList.any (fun e => e.2.openFileId == file)

def Child.soloTask (c : Child) : Task :=
  { c.task with space := ⟨0⟩, fileTable := ⟨0⟩, fsContext := ⟨0⟩ }

def Child.kernel (c : Child) (k : KernelData) (parent : ProcessId) (reader : OpenFileId)
    (input output : PipeId) : KernelData :=
  { k with
    current := some c.tid
    tasks := (∅ : Std.TreeMap Tid Task).insert c.tid c.soloTask
    processes := (∅ : Std.TreeMap ProcessId Process).insert c.task.process
      { c.process with parentThread := none, externalParent := some (.pid (BitVec.ofNat 32 parent.val)) }
    spaces := (∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩ c.space
    fileTables := (∅ : Std.TreeMap FileTableId FileTable).insert ⟨0⟩ c.descriptors
    fsContexts := (∅ : Std.TreeMap FsContextId FsContext).insert ⟨0⟩ c.fs
    notifyingChild := none, pendingExecs := {}
    openFiles.openFiles := k.openFiles.openFiles.filter (fun f _ => c.keepFile reader f)
    pipes := k.pipes.filter (fun id _ => id == input || id == output)
    ttys := {}, drivers := {}, sockets := .empty }

theorem Child.task?_kernel (c : Child) (k parent reader input output) (t : Tid) :
    (c.kernel k parent reader input output).task? t =
      if c.tid = t then some c.soloTask else none := by
  simp [Child.kernel, KernelData.task?, Std.TreeMap.getElem?_insert]

theorem Child.currentTask_kernel (c : Child) (k parent reader input output) :
    (c.kernel k parent reader input output).currentTask? = some c.soloTask := by
  change ((some c.tid).bind fun t => (c.kernel k parent reader input output).task? t) = _
  simp [Child.task?_kernel]

theorem Child.currentSpace_kernel (c : Child) (k parent reader input output) :
    (c.kernel k parent reader input output).currentSpace? = some c.space := by
  rw [KernelData.currentSpace?, c.currentTask_kernel]
  rfl

theorem Child.currentFileTable_kernel (c : Child) (k parent reader input output) :
    (c.kernel k parent reader input output).currentFileTable? = some c.descriptors := by
  rw [KernelData.currentFileTable?, c.currentTask_kernel]
  rfl

theorem Child.currentFsContext_kernel (c : Child) (k parent reader input output) :
    (c.kernel k parent reader input output).currentFsContext? = some c.fs := by
  rw [KernelData.currentFsContext?, c.currentTask_kernel]
  rfl

theorem Child.file_kernel (c : Child) (k parent reader input output) (f : OpenFileId) :
    (c.kernel k parent reader input output).openFiles.openFiles.get? f =
      (k.openFiles.openFiles.get? f).filter (fun _ => c.keepFile reader f) := by
  simp [Child.kernel]

theorem Child.reader_kernel (c : Child) (k parent reader input output) :
    (c.kernel k parent reader input output).openFiles.openFiles.get? reader =
      k.openFiles.openFiles.get? reader := by
  rw [c.file_kernel]
  cases k.openFiles.openFiles.get? reader <;> simp [Child.keepFile]

theorem Child.pipe_kernel (c : Child) (k parent reader input output) (id : PipeId)
    (named : id = input ∨ id = output) :
    (c.kernel k parent reader input output).pipe? id = k.pipe? id := by
  rcases named with rfl | rfl <;>
    simp [KernelData.pipe?, Child.kernel] <;> cases k.pipes[id]? <;> rfl

theorem Child.output_hasReader (c : Child) {k : KernelData} (parent reader input output)
    {f : OpenFile} (held : k.openFiles.openFiles.get? reader = some f)
    (pipe : f.target = .pipe output) (readable : f.Readable) :
    (c.kernel k parent reader input output).pipeHasReader output = true := by
  unfold KernelData.pipeHasReader
  refine Bool.or_eq_true_iff.mpr (Or.inl ?_)
  apply List.any_eq_true.mpr
  refine ⟨(reader, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
    ((c.reader_kernel k parent reader input output).trans held), ?_⟩
  simp [pipe, readable]
  change (output == output) = true
  simp

theorem Child.input_noWriter (c : Child) {k : KernelData} (parent reader input output)
    (closed : k.pipeHasWriter input = false) :
    (c.kernel k parent reader input output).pipeHasWriter input = false := by
  unfold KernelData.pipeHasWriter at closed ⊢
  simp only [Child.kernel, Std.TreeMap.toList_filter, List.any_eq_false] at *
  intro entry h
  exact closed entry (List.mem_filter.mp h).1

theorem Child.jointSpace (c : Child) {k : KernelData} (owned : c.At k) :
    k.currentSpace? = some c.space := by
  obtain ⟨current, found, _, _, sp, _⟩ := owned
  simp [KernelData.currentSpace?, KernelData.currentTask?, current, found, sp]

theorem Child.read_kernel (c : Child) {k : KernelData} (owned : c.At k)
    (parent reader input output) (address : BitVec 64) :
    X86.Machine.PhysicalMemory.read (c.kernel k parent reader input output) address =
      X86.Machine.PhysicalMemory.read k address := by
  have hr : Machine.Platform.readByte (c.kernel k parent reader input output) address.toNat =
      Machine.Platform.readByte k address.toNat := by
    simp only [Machine.Platform.readByte, c.currentSpace_kernel, c.jointSpace owned]
    rfl
  change (if _ then _ else _) = (if _ then _ else _)
  simp only [hr]

theorem Child.write_kernel (c : Child) {k : KernelData} (owned : c.At k)
    (parent reader input output) (address : Nat) (v : UInt8) :
    Machine.Platform.writeByte (c.kernel k parent reader input output) address v =
      c.kernel (Machine.Platform.writeByte k address v) parent reader input output := by
  simp only [Machine.Platform.writeByte, c.currentSpace_kernel, c.jointSpace owned]
  rfl

theorem Child.At.write {c : Child} {k : KernelData} (owned : c.At k) (address : Nat)
    (v : UInt8) : c.At (Machine.Platform.writeByte k address v) := by
  rw [LinuxUserProofs.Memory.writeByte_eq]
  exact owned

theorem Child.memStore_kernel (c : Child) {k : KernelData} (owned : c.At k)
    (parent reader input output) (address : BitVec 64) {n : Nat} (v : BitVec n) :
    X86Proofs.memStore (c.kernel k parent reader input output) address v =
      c.kernel (X86Proofs.memStore k address v) parent reader input output := by
  let put (k : KernelData) (i : Nat) := Machine.Platform.writeByte k
    (address + BitVec.ofNat 64 i).toNat (UInt8.ofNat (v.toNat >>> (8 * i)))
  suffices h : ∀ (xs : List Nat) (k : KernelData), c.At k →
      xs.foldl put (c.kernel k parent reader input output) =
        c.kernel (xs.foldl put k) parent reader input output from h _ k owned
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons i xs ih =>
    intro k owns
    simp only [List.foldl_cons, put, c.write_kernel owns]
    exact ih _ (owns.write _ _)

theorem Child.memLoad_kernel (c : Child) {k : KernelData} (owned : c.At k)
    (parent reader input output) (address : BitVec 64) (width : Nat) :
    X86Proofs.memLoad (c.kernel k parent reader input output) address width =
      X86Proofs.memLoad k address width := by
  simp only [X86Proofs.memLoad, X86Proofs.memByte, c.read_kernel owned]

theorem Child.fetch_kernel (c : Child) {k : KernelData} (atExec : c.At k)
    (parent reader input output) (address : Nat) :
    Attempt.fetch (c.kernel k parent reader input output) address = Attempt.fetch k address := by
  simp only [Attempt.fetch, c.currentSpace_kernel, c.jointSpace atExec]
  rfl

end LinuxUserProofs.EngineProjection
