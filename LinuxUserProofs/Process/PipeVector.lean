import LinuxUser.Syscalls.Files.Iovec

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem success_bind {α β : Type} (a : α) (f : α → Except Stop β) :
    (Except.ok a >>= f) = f a := rfl

theorem read_entry (k : KernelData) (sp : AddressSpace) (address : BitVec 64)
    (bytes : List UInt8) (tail : List Answer) (cpu : CpuInfo)
    (spaceFound : k.currentSpace? = some sp)
    (range : AddressSpace.isUserRange address.toNat 16 = true)
    (readable : sp.readBytes k.backing address.toNat 16 = some bytes)
    (access : (checkUserAccess .read address.toNat 16).run ⟨k, .ok :: tail, [], none, cpu⟩ =
      .ok ((), ⟨k, .ok :: tail, [], none, cpu⟩)) :
    (readUserBytes address 16).run ⟨k, .ok :: tail, [], none, cpu⟩ =
      .ok (some bytes, ⟨k, tail, [], none, cpu⟩) := by
  have selected' : getAddressSpace.run ⟨k, .ok :: tail, [], none, cpu⟩ =
      .ok (sp, ⟨k, .ok :: tail, [], none, cpu⟩) := by
    simp [getAddressSpace, StateT.run_bind, spaceFound]
    rfl
  simp only [readUserBytes, StateT.run_bind, access, success_bind,
    show ((16 : Nat) == 0) = false from rfl, Bool.false_eq_true, ite_false, StateT.run_get,
    pure_bind, selected', range, ite_true, readable]
  rfl

def MappedEntry (k : KernelData) (address : Nat) (bytes : List UInt8) (cpu : CpuInfo) : Prop :=
  (decodeIovec bytes).length < 2 ^ 63 ∧
  ∃ sp, k.currentSpace? = some sp ∧
    (sp.readBytes k.backing (address + Iovec.lengthOffset) wordSize).isSome = true ∧
    ∀ tail : List Answer,
      let ctx : Context := ⟨k, .ok :: tail, [], none, cpu⟩
      (checkUserAccess .read (address + Iovec.lengthOffset) wordSize).run ctx = .ok ((), ctx) ∧
      (readUserBytes (BitVec.ofNat 64 address) 16).run ctx =
        .ok (some bytes, ⟨k, tail, [], none, cpu⟩)

def MappedEntries (k : KernelData) (vector : BitVec 64) (chunks : List (List UInt8))
    (cpu : CpuInfo) : Prop :=
  ∀ i bytes, chunks[i]? = some bytes →
    MappedEntry k (vector.toNat + 16 * i) bytes cpu

private theorem copy_entries_loop (k : KernelData) (vector : BitVec 64) (cpu : CpuInfo)
    (tail : List Answer) (chunks : List (List UInt8)) (copied : List Iovec)
    (mapped : ∀ i bytes, chunks[i]? = some bytes →
      MappedEntry k (vector.toNat + 16 * (copied.length + i)) bytes cpu) :
    (copyIovecs.loop vector.toNat chunks.length copied).run
      ⟨k, List.replicate chunks.length .ok ++ tail, [], none, cpu⟩ =
        .ok (.ok (copied.reverse ++ chunks.map decodeIovec), ⟨k, tail, [], none, cpu⟩) := by
  induction chunks generalizing copied with
  | nil => simp [copyIovecs.loop]; rfl
  | cons bytes xs ih =>
    obtain ⟨short, sp, space, length, reads⟩ := mapped 0 bytes (by simp)
    obtain ⟨check, first⟩ := reads (List.replicate xs.length .ok ++ tail)
    simp only [Nat.add_zero] at length check first
    have rest := ih (decodeIovec bytes :: copied) (by
      intro i b hb
      have h := mapped (i+1) b (by simpa using hb)
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 i] using h)
    simp only [List.length_cons, List.replicate_succ, List.cons_append, copyIovecs.loop,
      Iovec.size, StateT.run_bind, check, getAddressSpace, StateT.run_get, StateT.run_pure,
      pure_bind, space, length, first, success_bind, Nat.not_le_of_lt short, ite_false, ite_true]
    simpa [List.append_assoc] using rest

theorem import_packet (k : KernelData) (vector : BitVec 64) (chunks : List (List UInt8))
    (cpu : CpuInfo) (tail : List Answer) (mapped : MappedEntries k vector chunks cpu)
    (small : chunks.length ≤ fastIovCount) (nonempty : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange vector.toNat (Iovec.size * chunks.length) = true)
    {iter : ImportedIovecs} (imported : importIovecs (chunks.map decodeIovec) = .ok iter)
    (positive : iter.request ≠ 0) :
    (importUserIovecs vector chunks.length).run
      ⟨k, List.replicate chunks.length .ok ++ tail, [], none, cpu⟩ =
        .ok (.imported iter, ⟨k, tail, [], none, cpu⟩) := by
  let ctx : Context := ⟨k, List.replicate chunks.length .ok ++ tail, [], none, cpu⟩
  have allocation : (IovecAllocationChoice.read chunks.length).run ctx = .ok (.available, ctx) := by
    simp [IovecAllocationChoice.read, Nat.not_lt_of_ge small]
    rfl
  have cp : (copyIovecs vector.toNat chunks.length).run ctx =
      .ok (.ok (chunks.map decodeIovec), ⟨k, tail, [], none, cpu⟩) := by
    simp only [copyIovecs, range, ite_true]
    exact copy_entries_loop k vector cpu tail chunks [] (by simpa [MappedEntries] using mapped)
  have bound : ¬ maxIovCount < chunks.length :=
    Nat.not_lt_of_ge (Nat.le_trans small (by decide : fastIovCount ≤ maxIovCount))
  change (importUserIovecs vector chunks.length).run ctx = _
  simp only [importUserIovecs, bound, nonempty, ite_false, StateT.run_bind, allocation,
    success_bind, cp, imported, positive]
  rfl

theorem import_pair {a b : KernelData} {vector chunks cpu} (tail : List Answer)
    (left : MappedEntries a vector chunks cpu) (right : MappedEntries b vector chunks cpu)
    (small : chunks.length ≤ fastIovCount) (nonempty : chunks.length ≠ 0)
    (range : AddressSpace.isUserRange vector.toNat (Iovec.size * chunks.length) = true)
    {iter : ImportedIovecs} (imported : importIovecs (chunks.map decodeIovec) = .ok iter)
    (positive : iter.request ≠ 0) :
    ∀ k ∈ [a, b], (importUserIovecs vector chunks.length).run
      ⟨k, List.replicate chunks.length .ok ++ tail, [], none, cpu⟩ =
        .ok (.imported iter, ⟨k, tail, [], none, cpu⟩) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | h
  · exact import_packet _ _ _ _ _ left small nonempty range imported positive
  · obtain rfl := List.mem_singleton.mp h
    exact import_packet _ _ _ _ _ right small nonempty range imported positive

end LinuxUserProofs.EngineProjection
