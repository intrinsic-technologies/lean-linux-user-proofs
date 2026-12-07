import LinuxUserProofs.Process.EngineProjection
import LinuxUserProofs.Process.PipeVectorTransfer

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

theorem Child.stdioLookups (c : Child) {k : KernelData} (owns : c.At k)
    (parent reader input output) {fd : DescriptorNumber} {entry : DescriptorEntry}
    {opened : OpenFile} (fdFound : c.descriptors.descriptors.get? fd = some entry)
    (fileFound : k.openFiles.openFiles.get? entry.openFileId = some opened) :
    ∀ machine ∈ [k, c.kernel k parent reader input output],
      machine.currentFileTable? = some c.descriptors ∧ machine.currentSpace? = some c.space ∧
      machine.openFiles.openFiles.get? entry.openFileId = some opened := by
  intro machine member
  have jointSpace := c.jointSpace owns
  rcases List.mem_cons.mp member with rfl | member
  · obtain ⟨current, task, _, _, _, files, _⟩ := owns
    exact ⟨by simp [KernelData.currentFileTable?, KernelData.currentTask?, current, task, files],
      jointSpace, fileFound⟩
  · obtain rfl := List.mem_singleton.mp member
    have keep : c.keepFile reader entry.openFileId = true := by
      apply Bool.or_eq_true_iff.mpr
      exact .inr (List.any_eq_true.mpr ⟨(fd, entry),
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr fdFound, by simp⟩)
    refine ⟨c.currentFileTable_kernel .., c.currentSpace_kernel .., ?_⟩
    rw [c.file_kernel, fileFound]
    simp [keep]

theorem Child.mappedEntries (c : Child) {k : KernelData} (owns : c.At k)
    (parent reader input output) (vector : BitVec 64) (chunks : List (List UInt8)) (cpu : CpuInfo)
    (entries : ∀ i bytes, chunks[i]? = some bytes →
      let address := BitVec.ofNat 64 (vector.toNat + 16 * i)
      (decodeIovec bytes).length < 2 ^ 63 ∧ AddressSpace.isUserRange address.toNat 16 = true ∧
      c.space.accessiblePrefix k.backing .read address.toNat 16 = 16 ∧
      c.space.accessiblePrefix k.backing .read
        (vector.toNat + 16 * i + Iovec.lengthOffset) wordSize = wordSize ∧
      c.space.readBytes k.backing address.toNat 16 = some bytes) :
    ∀ machine ∈ [k, c.kernel k parent reader input output], MappedEntries machine vector chunks cpu := by
  intro machine member i bytes atIndex
  obtain ⟨small, range, full, length, contents⟩ := entries i bytes atIndex
  have equalView : machine.currentSpace? = some c.space ∧ machine.backing = k.backing := by
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨c.jointSpace owns, rfl⟩
    · obtain rfl := List.mem_singleton.mp member
      exact ⟨c.currentSpace_kernel .., rfl⟩
  refine ⟨small, c.space, equalView.1, ?_, fun tail => ⟨?_, ?_⟩⟩
  · simp [AddressSpace.readBytes, equalView.2, length, guard]
  · apply VM.checkUserAccess_run _ c.space _ _ _ _ equalView.1
    simpa only [equalView.2] using length
  apply read_entry _ c.space _ _ tail cpu equalView.1 range
  · simpa only [equalView.2] using contents
  · apply VM.checkUserAccess_run _ c.space _ _ _ _ equalView.1
    simpa only [equalView.2] using full

theorem Child.gather_two (c : Child) {k : KernelData} (owns : c.At k)
    (parent reader input output) (a b : UserBuffer) (left right : List UInt8) (cpu : CpuInfo)
    (apos : a.length ≠ 0) (bpos : b.length ≠ 0)
    (arange : AddressSpace.isUserRange a.address a.length = true)
    (brange : AddressSpace.isUserRange b.address b.length = true)
    (afull : c.space.accessiblePrefix k.backing .read a.address a.length = a.length)
    (bfull : c.space.accessiblePrefix k.backing .read b.address b.length = b.length)
    (abytes : c.space.readBytes k.backing a.address a.length = some left)
    (bbytes : c.space.readBytes k.backing b.address b.length = some right) :
    ∀ machine ∈ [k, c.kernel k parent reader input output],
      (readBuffers [a, b] (a.length + b.length) none).run ⟨machine, [], [], none, cpu⟩ =
        .ok (some (left ++ right), ⟨machine, [], [], none, cpu⟩) := by
  intro machine member
  have views : machine.currentSpace? = some c.space ∧ machine.backing = k.backing := by
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨c.jointSpace owns, rfl⟩
    · obtain rfl := List.mem_singleton.mp member
      exact ⟨c.currentSpace_kernel .., rfl⟩
  let ctx : Context := ⟨machine, [], [], none, cpu⟩
  have spaceRun : getAddressSpace.run ctx = .ok (c.space, ctx) := by
    simp [getAddressSpace, StateT.run_bind, ctx, views.1]; rfl
  have accessA : (checkUserAccess .read a.address a.length).run ctx = .ok ((), ctx) :=
    VM.checkUserAccess_run _ _ _ _ _ _ views.1 (by simpa only [views.2] using afull)
  have accessB : (checkUserAccess .read b.address b.length).run ctx = .ok ((), ctx) :=
    VM.checkUserAccess_run _ _ _ _ _ _ views.1 (by simpa only [views.2] using bfull)
  have smaller : min (a.length + b.length) a.length = a.length := Nat.min_eq_right (by omega)
  change (readBuffers [a, b] (a.length + b.length) none).run ctx = _
  simp [readBuffers, List.forIn_cons, StateT.run_bind, StateT.run_pure, ok_bind, smaller, apos, bpos, accessA,
    accessB, spaceRun, arange, brange, show ctx.kernel.backing = k.backing from views.2,
    abytes, bbytes]
  rfl

theorem Child.writev_chunk (c : Child) {k : KernelData} (owns : c.At k)
    (parent reader input output) (args : Writev.Arguments) (cpu : CpuInfo)
    {entry : DescriptorEntry} {opened readEnd : OpenFile}
    (fdFound : c.descriptors.descriptors.get? args.descriptor.toNat = some entry)
    (fileFound : k.openFiles.openFiles.get? entry.openFileId = some opened)
    (pipeTarget : opened.target = .pipe output) (writable : opened.Writable)
    (retained : k.openFiles.openFiles.get? reader = some readEnd)
    (readTarget : readEnd.target = .pipe output) (readable : readEnd.Readable)
    (chunks : List (List UInt8)) (count : args.count.toNat = chunks.length)
    (small : chunks.length ≤ fastIovCount) (many : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange args.vector.toNat (Iovec.size * chunks.length) = true)
    {iter : ImportedIovecs} (imp : importIovecs (chunks.map decodeIovec) = .ok iter)
    (positive : iter.request ≠ 0) {q : LinuxUser.Pipe} (found : k.pipe? output = some q)
    (slot : q.writeChunks iter.request true = [iter.request]) (fresh : q.mergeLength iter.request = 0)
    (packet : q.externalReaders = 0 ∨ opened.hasFlag LinuxUser.Syscalls.Files.OpenFlags.O_DIRECT = false)
    {bytes : List UInt8}
    (memory : ∀ machine ∈ [k, c.kernel k parent reader input output],
      MappedEntries machine args.vector chunks cpu ∧
      (readBuffers iter.buffers iter.request none).run ⟨machine, [], [], none, cpu⟩ =
        .ok (some bytes, ⟨machine, [], [], none, cpu⟩)) :
    let q' := ({q with cachedPages := q.cachedPages - 1} : LinuxUser.Pipe).push bytes
    ∀ machine ∈ [k, c.kernel k parent reader input output],
      let written := {machine with pipes := machine.pipes.insert output q'}
      (Writev.execute args).run ⟨machine, List.replicate chunks.length .ok, [], none, cpu⟩ =
        .ok (.returns (BitVec.ofNat 64 iter.request),
          ⟨written.notifyPipeReaders output (Poll.readableMask.setWidth 32), [], [], none, cpu⟩) := by
  intro q' machine member written
  obtain ⟨files, space, description⟩ :=
    c.stdioLookups owns parent reader input output fdFound fileFound machine member
  obtain ⟨mapped, gather⟩ := memory machine member
  have live : k.pipeHasReader output = true := by
    unfold KernelData.pipeHasReader
    rw [Bool.or_eq_true]
    apply Or.inl
    apply List.any_eq_true.mpr
    refine ⟨(reader, readEnd), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr retained, ?_⟩
    simp [readTarget, readable]
    change (output == output) = true
    simp
  have localPipe : machine.pipe? output = some q ∧ machine.pipeHasReader output = true := by
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨found, live⟩
    · obtain rfl := List.mem_singleton.mp member
      exact ⟨(c.pipe_kernel _ _ _ _ _ _ (.inr rfl)).trans found,
        c.output_hasReader parent reader input output retained readTarget readable⟩
  let ctx : Context := ⟨machine, List.replicate chunks.length .ok, [], none, cpu⟩
  let desc : DescriptorContext machine c.descriptors :=
    ⟨args.descriptor.toNat, entry, opened, fdFound, description⟩
  exact (PipeVector.writev_pipe ctx desc args rfl files space pipeTarget writable).trans
    (PipeVector.writev_chunk machine entry.openFileId opened output args.vector args.count chunks cpu
      count mapped small many range imp positive localPipe.1 localPipe.2 slot fresh packet gather)

theorem Child.readv_eof (c : Child) {k : KernelData} (owns : c.At k)
    (parent reader input output) (args : Readv.Arguments) (cpu : CpuInfo)
    {entry : DescriptorEntry} {opened : OpenFile}
    (fdFound : c.descriptors.descriptors.get? args.descriptor.toNat = some entry)
    (fileFound : k.openFiles.openFiles.get? entry.openFileId = some opened)
    (pipeTarget : opened.target = .pipe input) (readable : opened.Readable)
    (chunks : List (List UInt8)) (count : args.count.toNat = chunks.length)
    (small : chunks.length ≤ fastIovCount) (many : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange args.vector.toNat (Iovec.size * chunks.length) = true)
    {iter : ImportedIovecs} (imp : importIovecs (chunks.map decodeIovec) = .ok iter)
    (positive : iter.request ≠ 0) {q : LinuxUser.Pipe} (found : k.pipe? input = some q)
    (empty : q.isEmpty = true) (closed : k.pipeHasWriter input = false)
    (mapped : ∀ machine ∈ [k, c.kernel k parent reader input output],
      MappedEntries machine args.vector chunks cpu) :
    ∀ machine ∈ [k, c.kernel k parent reader input output],
      (Readv.execute args).run ⟨machine, List.replicate chunks.length .ok, [], none, cpu⟩ =
        .ok (.returns 0, ⟨machine, [], [], none, cpu⟩) := by
  intro machine member
  obtain ⟨files, space, description⟩ :=
    c.stdioLookups owns parent reader input output fdFound fileFound machine member
  have pipeFacts : machine.pipe? input = some q ∧ machine.pipeHasWriter input = false := by
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨found, closed⟩
    · obtain rfl := List.mem_singleton.mp member
      exact ⟨(c.pipe_kernel _ _ _ _ _ _ (.inl rfl)).trans found, c.input_noWriter _ _ _ _ closed⟩
  let ctx : Context := ⟨machine, List.replicate chunks.length .ok, [], none, cpu⟩
  let desc : DescriptorContext machine c.descriptors :=
    ⟨args.descriptor.toNat, entry, opened, fdFound, description⟩
  apply (PipeVector.readv_pipe ctx desc args rfl files space pipeTarget readable).trans
  simpa only [List.append_nil] using (PipeVector.readv_eof machine entry.openFileId opened input
    args.vector args.count chunks cpu count (mapped machine member) small many range imp positive
    pipeFacts.1 empty pipeFacts.2 [])

theorem Child.readv_data (c : Child) {k : KernelData} (owns : c.At k)
    (parent reader input output) (args : Readv.Arguments) (cpu : CpuInfo)
    {entry : DescriptorEntry} {opened : OpenFile}
    (fdFound : c.descriptors.descriptors.get? args.descriptor.toNat = some entry)
    (fileFound : k.openFiles.openFiles.get? entry.openFileId = some opened)
    (pipeTarget : opened.target = .pipe input) (readable : opened.Readable)
    (chunks : List (List UInt8)) (count : args.count.toNat = chunks.length)
    (small : chunks.length ≤ fastIovCount) (many : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange args.vector.toNat (Iovec.size * chunks.length) = true)
    {iter : ImportedIovecs} (imp : importIovecs (chunks.map decodeIovec) = .ok iter)
    (positive : iter.request ≠ 0) {q : LinuxUser.Pipe} (found : k.pipe? input = some q)
    (nonempty : q.isEmpty = false) (room : q.isFull = false) (copied : Nat) (tail : List Answer)
    (bounded : copied ≤ (q.peek iter.request).length)
    (memory : ∀ machine ∈ [k, c.kernel k parent reader input output],
      MappedEntries machine args.vector chunks cpu ∧ ∃ ended after,
      (scatterWithCount iter.buffers (q.peek iter.request) copied).run
        ⟨machine, tail, [], none, cpu⟩ = .ok (ended, after)) :
    let used := q.consumedLength iter.request copied
    ∀ machine ∈ [k, c.kernel k parent reader input output], ∃ ended after,
      (scatterWithCount iter.buffers (q.peek iter.request) copied).run
        ⟨machine, tail, [], none, cpu⟩ = .ok (ended, after) ∧
      (Readv.execute args).run ⟨machine, List.replicate chunks.length .ok ++ (.value copied :: tail),
        [], none, cpu⟩ = .ok
          (.returns (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used),
            {after with kernel.pipes := after.kernel.pipes.insert input (q.consume used)}) := by
  intro used machine member
  obtain ⟨files, space, description⟩ :=
    c.stdioLookups owns parent reader input output fdFound fileFound machine member
  obtain ⟨mapped, ended, after, scatter⟩ := memory machine member
  have localPipe : machine.pipe? input = some q := by
    rcases List.mem_cons.mp member with rfl | member
    · exact found
    · obtain rfl := List.mem_singleton.mp member
      exact (c.pipe_kernel _ _ _ _ _ _ (.inl rfl)).trans found
  let ctx : Context := ⟨machine, List.replicate chunks.length .ok ++ (.value copied :: tail), [], none, cpu⟩
  let desc : DescriptorContext machine c.descriptors :=
    ⟨args.descriptor.toNat, entry, opened, fdFound, description⟩
  exact ⟨ended, after, scatter, (PipeVector.readv_pipe ctx desc args rfl files space pipeTarget readable).trans
    (PipeVector.readv_data machine entry.openFileId opened input args.vector args.count chunks cpu
      count mapped small many range imp positive localPipe nonempty room copied tail bounded scatter)⟩

end LinuxUserProofs.EngineProjection
