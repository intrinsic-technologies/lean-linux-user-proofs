import LinuxUserProofs.Process.EngineProjection

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private def getQueue (id : PipeId) : SysM LinuxUser.Pipe := do
  let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return q

private theorem queue_found (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (getQueue id).run ctx = .ok (q, ctx) := by
  simp only [getQueue, StateT.run_bind, StateT.run_get, pure_bind, found]
  rfl

theorem pipeRead_eof (ctx : Context) (file : OpenFileId) (opened : OpenFile) {id : PipeId}
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (empty : q.isEmpty = true) (closed : ctx.kernel.pipeHasWriter id = false)
    (address count : BitVec 64) :
    (Syscalls.Pipe.read file opened id address count).run ctx = .ok (.returns 0, ctx) := by
  unfold Syscalls.Pipe.read
  change (if min count.toNat Files.maxRwCount == 0 then pure (Outcome.returns 0)
    else (getQueue id >>= _)).run ctx = _
  split
  · rfl
  · rw [StateT.run_bind, queue_found ctx found, ok_bind]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, empty, closed, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ite_false]
    change (getQueue id >>= _).run ctx = _
    rw [StateT.run_bind, queue_found ctx found, ok_bind]
    simp [empty, StateT.run_bind, closed]
    rfl

theorem pipeRead_prefilled (ctx : Context) (file : OpenFileId) (opened : OpenFile) {id : PipeId}
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (nonempty : q.isEmpty = false) (room : q.isFull = false)
    (address count : BitVec 64) (positive : min count.toNat Files.maxRwCount ≠ 0)
    {copied : Nat} {ended : CopyEnd} {withCount after : Context}
    (packet : readCount.run ctx = .ok (copied, withCount))
    (bounded : copied ≤ (q.peek (min count.toNat Files.maxRwCount)).length)
    (scatter : (Files.scatterWithCount [⟨address.toNat, min count.toNat Files.maxRwCount⟩]
      (q.peek (min count.toNat Files.maxRwCount)) copied).run withCount = .ok (ended, after)) :
    let used := q.consumedLength (min count.toNat Files.maxRwCount) copied
    (Syscalls.Pipe.read file opened id address count).run ctx = .ok
      (.returns (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used),
        {after with kernel.pipes := after.kernel.pipes.insert id (q.consume used)}) := by
  intro used
  unfold Syscalls.Pipe.read
  change (if min count.toNat Files.maxRwCount == 0 then pure (Outcome.returns 0)
    else (getQueue id >>= _)).run ctx = _
  simp only [beq_iff_eq, positive, ite_false, StateT.run_bind, queue_found ctx found, ok_bind,
    StateT.run_get, pure_bind, nonempty, Bool.false_and, Bool.false_eq_true]
  change (getQueue id >>= _).run ctx = _
  rw [StateT.run_bind, queue_found ctx found, ok_bind]
  have discarded : (discard (Files.scatterWithCount
      [⟨address.toNat, min count.toNat Files.maxRwCount⟩]
      (q.peek (min count.toNat Files.maxRwCount)) copied)).run withCount =
      .ok (PUnit.unit, after) := by
    change StateT.run ((fun _ : CopyEnd => PUnit.unit) <$> Files.scatterWithCount
      [⟨address.toNat, min count.toNat Files.maxRwCount⟩]
      (q.peek (min count.toNat Files.maxRwCount)) copied) withCount = _
    rw [StateT.run_map, scatter] <;> rfl
  simp only [nonempty, Bool.false_eq_true, ite_false, StateT.run_bind, packet, ok_bind,
    discarded, Syscalls.Pipe.ReadChoice.ofCount, dite_eq_left bounded,
    StateT.run_pure, room, Bool.false_and, Bool.not_true, beq_iff_eq]
  rfl

theorem Child.read_eof (c : Child) (ctx : Context) (parent reader input output)
    {fd : DescriptorNumber} {entry : DescriptorEntry} {opened : OpenFile} {queue : LinuxUser.Pipe}
    (descriptor : c.descriptors.descriptors.get? fd = some entry)
    (description : ctx.kernel.openFiles.openFiles.get? entry.openFileId = some opened)
    (targetPipe : opened.target = .pipe input) (found : ctx.kernel.pipe? input = some queue)
    (empty : queue.isEmpty = true) (closed : ctx.kernel.pipeHasWriter input = false)
    (address count : BitVec 64) :
    let solo := {ctx with kernel := c.kernel ctx.kernel parent reader input output}
    let read := Syscalls.Pipe.read entry.openFileId opened input address count
    solo.kernel.openFiles.openFiles.get? entry.openFileId = some opened ∧
      opened.target = .pipe input ∧ read.run ctx = .ok (.returns 0, ctx) ∧
      read.run solo = .ok (.returns 0, solo) := by
  have keep : c.keepFile reader entry.openFileId = true := by
    unfold Child.keepFile
    apply Bool.or_eq_true_iff.mpr
    exact .inr (List.any_eq_true.mpr ⟨(fd, entry),
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr descriptor, by simp⟩)
  have selected := c.file_kernel ctx.kernel parent reader input output entry.openFileId
  rw [description] at selected
  exact ⟨selected.trans (by simp [keep]), targetPipe,
    pipeRead_eof _ _ _ found empty closed _ _,
    pipeRead_eof _ _ _ ((c.pipe_kernel _ _ _ _ _ _ (.inl rfl)).trans found) empty
      (c.input_noWriter _ _ _ _ closed) _ _⟩

private def waitEnd (file : OpenFileId) : SysM (OpenFile × PipeId) := do
  let some opened := (← get).kernel.openFiles.openFiles.get? file | throw .heldOpenFileMissing
  match opened.target.testPipe with
  | .is id => return (opened, id)
  | .isNot | .unknown =>
    throw (.invariant "the open description a blocked pipe call waits on is not a pipe")

theorem pipeWrite_wait (ctx : Context) {file : OpenFileId} {opened : OpenFile} {id : PipeId}
    {q : LinuxUser.Pipe} (description : ctx.kernel.openFiles.openFiles.get? file = some opened)
    (targetPipe : opened.target = .pipe id) (found : ctx.kernel.pipe? id = some q)
    (reader : ctx.kernel.pipeHasReader id = true) (nonempty : q.isEmpty = false)
    (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false)
    (buffers : List UserBuffer) (count written : Nat) (positive : count ≠ 0)
    (noRoom : q.writeChunks count false = []) (ordinary : ctx.answers = [])
    {tid : Tid} {task : Task} {entry : SyscallEntry} (current : ctx.kernel.current = some tid)
    (taskFound : ctx.kernel.task? tid = some task) (pending : task.phase = .syscall entry) :
    let k := {ctx.kernel with pipes := ctx.kernel.pipes.insert id q}
    let wait : Wait := match buffers with
      | [b] => .pipeWrite file (BitVec.ofNat 64 b.address) count written
      | _ => .pipeWritev file buffers count written
    (Syscalls.Pipe.resumeWrite file buffers count written).run ctx =
      .ok (.blocked, {ctx with kernel := k.setTask tid {task with phase := .blocked entry wait}}) := by
  intro k wait
  have lookup : (waitEnd file).run ctx = .ok ((opened, id), ctx) := by
    simp only [waitEnd, StateT.run_bind, StateT.run_get, pure_bind, description, targetPipe]
    rfl
  have active : k.currentTask? = some task := by
    change ctx.kernel.currentTask? = _
    simp [KernelData.currentTask?, current, taskFound]
  have current' : k.current = some tid := current
  unfold Syscalls.Pipe.resumeWrite
  change (waitEnd file >>= _).run ctx = _
  rw [StateT.run_bind, lookup, ok_bind]
  change (getQueue id >>= _).run ctx = _
  rw [StateT.run_bind, queue_found ctx found, ok_bind]
  simp [StateT.run_bind, StateT.run_get, reader, ordinary, noRoom, Ne.symm positive,
    nonempty, blocking]
  have choice : (Syscalls.Pipe.WriteChoice.read (q.writeChunks count false).length).run ctx =
      .ok (.copied, ctx) := by
    simp [Syscalls.Pipe.WriteChoice.read, peekAnswers, StateT.run_bind, StateT.run_get, ordinary] <;> rfl
  rw [choice, ok_bind]
  let put := modifyKernel fun (kernel : KernelData) => {kernel with pipes := kernel.pipes.insert id q}
  have setQueue : put.run ctx = .ok ((), {ctx with kernel := k}) := rfl
  change (put.run ctx >>= _) = _
  rw [setQueue, ok_bind]
  simp [StateT.run_bind, getSyscallEntry, getCurrentTask, active, block, pending, modifyCurrentTask, getCurrent,
    current', modifyKernel, setKernel]
  rw [ordinary]
  rfl

end LinuxUserProofs.EngineProjection
