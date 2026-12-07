import LinuxUser.Syscalls.Files.Readv
import LinuxUser.Syscalls.Files.Writev
import LinuxUserProofs.Process.PipeVector
import LinuxUserProofs.VM.DescriptorAccess

namespace LinuxUserProofs.EngineProjection.PipeVector

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem ok_bind {α β : Type} (a : α) (f : α → Except Stop β) :
    (Except.ok a >>= f) = f a := rfl

private def getQueue (id : PipeId) : SysM LinuxUser.Pipe := do
  let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return q

private theorem queue_found (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (getQueue id).run ctx = .ok (q, ctx) := by
  simp only [getQueue, StateT.run_bind, StateT.run_get, pure_bind, found]
  rfl

private theorem lookup (ctx : Context) {table} (d : DescriptorContext ctx.kernel table) :
    (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d, ctx) := by
  cases d with
  | mk fd entry opened fdFound fileFound =>
    exact VM.descriptorContext_run _ _ fd entry opened ctx fdFound fileFound

theorem readv_pipe (ctx : Context) {table space} (d : DescriptorContext ctx.kernel table)
    (args : Readv.Arguments) (fd : args.descriptor.toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table)
    (mapped : ctx.kernel.currentSpace? = some space) {id : PipeId}
    (pipe : d.openFile.target = .pipe id) (readable : d.openFile.Readable) :
    (Readv.execute args).run ctx =
      (Syscalls.Pipe.vector d.entry.openFileId d.openFile id args.vector args.count false).run ctx := by
  have tables : getFileTable.run ctx = .ok (table, ctx) := by
    simp [getFileTable, StateT.run_bind, files]; rfl
  have spaces : getAddressSpace.run ctx = .ok (space, ctx) := by
    simp [getAddressSpace, StateT.run_bind, mapped]; rfl
  have permitted : (checkReadVector "readv" d).run ctx = .ok (.ok ⟨readable⟩, ctx) := by
    simp [checkReadVector, OpenFile.readable?, readable, transferSupport, pipe]; rfl
  simp only [Readv.execute, StateT.run_bind, StateT.run_get, pure_bind, tables, ok_bind, spaces,
    fd, lookup, permitted, FileOperations.readv, pipe]

theorem writev_pipe (ctx : Context) {table space} (d : DescriptorContext ctx.kernel table)
    (args : Writev.Arguments) (fd : args.descriptor.toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table)
    (mapped : ctx.kernel.currentSpace? = some space) {id : PipeId}
    (pipe : d.openFile.target = .pipe id) (writable : d.openFile.Writable) :
    (Writev.execute args).run ctx =
      (Syscalls.Pipe.vector d.entry.openFileId d.openFile id args.vector args.count true).run ctx := by
  have tables : getFileTable.run ctx = .ok (table, ctx) := by
    simp [getFileTable, StateT.run_bind, files]; rfl
  have spaces : getAddressSpace.run ctx = .ok (space, ctx) := by
    simp [getAddressSpace, StateT.run_bind, mapped]; rfl
  have permitted : (checkWriteVector "writev" d).run ctx = .ok (.ok ⟨writable⟩, ctx) := by
    simp [checkWriteVector, OpenFile.writable?, writable, transferSupport, pipe]; rfl
  simp only [Writev.execute, StateT.run_bind, StateT.run_get, pure_bind, tables, ok_bind, spaces,
    fd, lookup, permitted, FileOperations.writev]
  split <;> simp_all

theorem readv_eof (k : KernelData) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (vector : BitVec 64) (n : BitVec 32) (chunks : List (List UInt8)) (cpu : CpuInfo)
    (count : n.toNat = chunks.length) (mapped : MappedEntries k vector chunks cpu)
    (small : chunks.length ≤ fastIovCount) (many : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange vector.toNat (Iovec.size * chunks.length) = true)
    {iter : ImportedIovecs} (imported : importIovecs (chunks.map decodeIovec) = .ok iter)
    (positive : iter.request ≠ 0) {q : LinuxUser.Pipe} (found : k.pipe? id = some q)
    (empty : q.isEmpty = true) (closed : k.pipeHasWriter id = false) (tail : List Answer) :
    (Syscalls.Pipe.vector file opened id vector n false).run
      ⟨k, List.replicate chunks.length .ok ++ tail, [], none, cpu⟩ =
        .ok (.returns 0, ⟨k, tail, [], none, cpu⟩) := by
  let ctx : Context := ⟨k, tail, [], none, cpu⟩
  have parsed := import_packet k vector chunks cpu tail mapped small many range imported positive
  unfold Syscalls.Pipe.vector
  rw [StateT.run_bind, count, parsed, ok_bind]
  change (if iter.request == 0 then pure (Outcome.returns 0) else (getQueue id >>= _)).run ctx = _
  simp only [beq_iff_eq, positive, ite_false, StateT.run_bind, queue_found ctx found, ok_bind,
    StateT.run_get, pure_bind, empty, show ctx.kernel.pipeHasWriter id = false from closed, Bool.and_false, Bool.false_and, Bool.false_eq_true]
  change (getQueue id >>= _).run ctx = _
  rw [StateT.run_bind, queue_found ctx found, ok_bind]
  simp [empty, StateT.run_bind, ctx, closed]
  rfl

theorem readv_data (k : KernelData) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (vector : BitVec 64) (n : BitVec 32) (chunks : List (List UInt8)) (cpu : CpuInfo)
    (count : n.toNat = chunks.length) (mapped : MappedEntries k vector chunks cpu)
    (small : chunks.length ≤ fastIovCount) (many : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange vector.toNat (Iovec.size * chunks.length) = true)
    {iter : ImportedIovecs} (imported : importIovecs (chunks.map decodeIovec) = .ok iter)
    (positive : iter.request ≠ 0) {q : LinuxUser.Pipe} (found : k.pipe? id = some q)
    (nonempty : q.isEmpty = false) (room : q.isFull = false)
    (copied : Nat) (tail : List Answer) {ended : CopyEnd} {after : Context}
    (bounded : copied ≤ (q.peek iter.request).length)
    (scatter : (scatterWithCount iter.buffers (q.peek iter.request) copied).run
      ⟨k, tail, [], none, cpu⟩ = .ok (ended, after)) :
    let used := q.consumedLength iter.request copied
    (Syscalls.Pipe.vector file opened id vector n false).run
      ⟨k, List.replicate chunks.length .ok ++ (.value copied :: tail), [], none, cpu⟩ = .ok
        (.returns (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used),
          {after with kernel.pipes := after.kernel.pipes.insert id (q.consume used)}) := by
  intro used
  let ctx : Context := ⟨k, .value copied :: tail, [], none, cpu⟩
  have parsed := import_packet k vector chunks cpu (.value copied :: tail) mapped small many range imported positive
  have lookup := queue_found ctx found
  have packet : readCount.run ctx = .ok (copied, ⟨k, tail, [], none, cpu⟩) := rfl
  unfold Syscalls.Pipe.vector
  rw [StateT.run_bind, count, parsed, ok_bind]
  change (if iter.request == 0 then pure (Outcome.returns 0) else (getQueue id >>= _)).run ctx = _
  simp only [beq_iff_eq, positive, ite_false, StateT.run_bind, lookup, ok_bind, StateT.run_get,
    pure_bind, nonempty, Bool.false_and, Bool.false_eq_true]
  change (getQueue id >>= _).run ctx = _
  rw [StateT.run_bind, lookup, ok_bind]
  have discarded : (discard (scatterWithCount iter.buffers (q.peek iter.request) copied)).run
      ⟨k, tail, [], none, cpu⟩ = .ok (PUnit.unit, after) := by
    change StateT.run ((fun _ : CopyEnd => PUnit.unit) <$>
      scatterWithCount iter.buffers (q.peek iter.request) copied) ⟨k, tail, [], none, cpu⟩ = _
    rw [StateT.run_map, scatter] <;> rfl
  simp only [nonempty, Bool.false_eq_true, ite_false, StateT.run_bind, packet, ok_bind,
    discarded, Syscalls.Pipe.ReadChoice.ofCount, dite_eq_left bounded,
    StateT.run_pure, room, Bool.false_and, Bool.not_true, beq_iff_eq]
  rfl

theorem writev_one (k : KernelData) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (vector : BitVec 64) (n : BitVec 32) (chunks : List (List UInt8)) (cpu : CpuInfo)
    (count : n.toNat = chunks.length) (mapped : MappedEntries k vector chunks cpu)
    (small : chunks.length ≤ fastIovCount) (many : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange vector.toNat (Iovec.size * chunks.length) = true)
    (buffer size : BitVec 64) (imported : importIovecs (chunks.map decodeIovec) =
      .ok ⟨[⟨buffer.toNat, size.toNat⟩], size.toNat⟩)
    (positive : size.toNat ≠ 0) (bounded : size.toNat ≤ maxRwCount) (tail : List Answer) :
    (Syscalls.Pipe.vector file opened id vector n true).run
      ⟨k, List.replicate chunks.length .ok ++ tail, [], none, cpu⟩ =
    (Syscalls.Pipe.write file opened id buffer size).run ⟨k, tail, [], none, cpu⟩ := by
  have parsed := import_packet k vector chunks cpu tail mapped small many range imported positive
  unfold Syscalls.Pipe.vector
  rw [StateT.run_bind, count, parsed, ok_bind]
  simp only [Syscalls.Pipe.write, Nat.min_eq_left bounded, beq_iff_eq, positive, ite_false]
  rfl

theorem writev_chunk (k : KernelData) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (vector : BitVec 64) (n : BitVec 32) (chunks : List (List UInt8)) (cpu : CpuInfo)
    (count : n.toNat = chunks.length) (mapped : MappedEntries k vector chunks cpu)
    (small : chunks.length ≤ fastIovCount) (many : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange vector.toNat (Iovec.size * chunks.length) = true)
    {iter : ImportedIovecs} (imported : importIovecs (chunks.map decodeIovec) = .ok iter)
    (positive : iter.request ≠ 0) {q : LinuxUser.Pipe} (found : k.pipe? id = some q)
    (reader : k.pipeHasReader id = true) (slot : q.writeChunks iter.request true = [iter.request])
    (fresh : q.mergeLength iter.request = 0)
    (packet : q.externalReaders = 0 ∨ opened.hasFlag OpenFlags.O_DIRECT = false) {bytes : List UInt8}
    (gather : (readBuffers iter.buffers iter.request none).run ⟨k, [], [], none, cpu⟩ =
      .ok (some bytes, ⟨k, [], [], none, cpu⟩)) :
    let q' := ({q with cachedPages := q.cachedPages - 1} : LinuxUser.Pipe).push bytes
    let written := {k with pipes := k.pipes.insert id q'}
    (Syscalls.Pipe.vector file opened id vector n true).run
      ⟨k, List.replicate chunks.length .ok, [], none, cpu⟩ =
        .ok (.returns (BitVec.ofNat 64 iter.request),
          ⟨written.notifyPipeReaders id (Poll.readableMask.setWidth 32), [], [], none, cpu⟩) := by
  intro q' written
  let ctx : Context := ⟨k, [], [], none, cpu⟩
  have parsed := import_packet k vector chunks cpu [] mapped small many range imported positive
  simp only [List.append_nil] at parsed
  unfold Syscalls.Pipe.vector
  rw [StateT.run_bind, count, parsed, ok_bind]
  change (getQueue id >>= _).run ctx = _
  rw [StateT.run_bind, queue_found ctx found, ok_bind]
  rcases packet with passive | stream
  · simp [StateT.run_bind, StateT.run_get, ctx, reader, slot, fresh, gather, ok_bind,
      Syscalls.Pipe.WriteChoice.read, peekAnswers, List.zipIdx, List.forIn_cons, eq_true passive] <;>
    rfl
  · simp [StateT.run_bind, StateT.run_get, ctx, reader, slot, fresh, gather, ok_bind,
      Syscalls.Pipe.WriteChoice.read, peekAnswers, List.zipIdx, List.forIn_cons, stream] <;>
    rfl

end LinuxUserProofs.EngineProjection.PipeVector
