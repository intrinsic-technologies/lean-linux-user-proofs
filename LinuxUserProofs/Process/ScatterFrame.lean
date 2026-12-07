import LinuxUserProofs.VM.UserCopy
import LinuxUserProofs.VM.DescriptorAccess
import LinuxUserProofs.Process.SocketEnvironment

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.Memory

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

theorem scatter_one (k : KernelData) (sp : AddressSpace) (addr : BitVec 64) (capacity : Nat)
    (bytes : List UInt8) (nonempty : bytes ≠ []) (fits : bytes.length ≤ capacity)
    (range : AddressSpace.isUserRange addr.toNat bytes.length = true)
    (space : k.currentSpace? = some sp)
    (reach : sp.accessiblePrefix k.backing .write addr.toNat bytes.length = bytes.length)
    {copied : KernelData} (saved : k.copyToUser addr.toNat bytes = some copied)
    (rest : List Answer) (cpu : CpuInfo) :
    (scatterWithCount [⟨addr.toNat, capacity⟩] bytes bytes.length).run
      ⟨k, rest, [], none, cpu⟩ =
      .ok (.completed, ⟨copied, rest, [], none, cpu⟩) := by
  let ctx : Context := ⟨k, rest, [], none, cpu⟩
  have activeSpace : getAddressSpace.run ctx = .ok (sp, ctx) := by
    simp [getAddressSpace, ctx, StateT.run_bind, space]; rfl
  have access : (checkUserAccess .write addr.toNat bytes.length).run ctx = .ok ((), ctx) :=
    VM.checkUserAccess_run k sp .write addr.toNat bytes.length rest space reach
  have bounds : (decide (addr.toNat ≤ Syscalls.Memory.Range.taskSize) &&
      decide (bytes.length ≤ Syscalls.Memory.Range.taskSize - addr.toNat)) = true := range
  obtain ⟨low, room⟩ := Bool.and_eq_true_iff.mp bounds
  have bounded : min bytes.length (Syscalls.Memory.Range.taskSize - addr.toNat) = bytes.length :=
    Nat.min_eq_left (of_decide_eq_true room)
  have positive : bytes.length ≠ 0 := by simpa using nonempty
  have cap : capacity ≠ 0 := by omega
  have near : addr.toNat ≤ Syscalls.Memory.Range.taskSize := of_decide_eq_true low
  have write : (writeUserBytesEnd addr bytes bytes.length true).run ctx =
      .ok (.completed, ⟨copied, rest, [], none, cpu⟩) := by
    simp [writeUserBytesEnd, near, Nat.not_lt.mpr near,
      range, bounded, StateT.run_bind, access, ok_bind, activeSpace, reach, show ctx.kernel = k from rfl, saved,
      checkShortCopyFault]
    rfl
  simp [scatterWithCount, StateT.run_bind, ok_bind, List.forIn_cons, Nat.min_eq_right fits,
    nonempty, cap, BitVec.ofNat_toNat, show (⟨k, rest, [], none, cpu⟩ : Context) = ctx from rfl, write]
  rfl

def CopyFrame (sp : AddressSpace) (addr n : Nat) (before after : BackingStore) : Prop :=
  ∀ page (off : Fin BackingStore.pageSize),
    (∀ i < n, location sp (addr + i) ≠ some (page, off.val)) →
    after.read page off = before.read page off

theorem CopyFrame.mapped {sp addr n before after} (frame : CopyFrame sp addr n before after)
    (peer : AddressSpace) (x : Nat)
    (apart : ∀ i < n, ∀ loc, location sp (addr+i) = some loc → location peer x ≠ some loc) :
    byte peer after x = byte peer before x := by
  unfold byte
  cases got : location peer x with
  | none => rfl
  | some loc =>
    obtain ⟨page, off⟩ := loc
    exact frame page ⟨off, location_offset _ _ _ _ got⟩ (fun i hi eq => apart i hi _ eq got)

theorem CopyFrame.file {sp addr n before after} (frame : CopyFrame sp addr n before after)
    (file : FileContents) (apart : ∀ page ∈ file.pages, ∀ i < n, ∀ off : Fin BackingStore.pageSize,
      location sp (addr+i) ≠ some (page, off.val)) (offset count : Nat) :
    file.read after offset count = file.read before offset count := by
  cases file with
  | unknown => rfl
  | known size pages =>
    apply congrArg some
    apply List.map_congr_left
    intro i _
    unfold FileContents.byte
    cases loc : pages.get? ((offset + i) / BackingStore.pageSize) with
    | none => rfl
    | some page =>
      have member : page ∈ (FileContents.known size pages).pages := by
        apply List.mem_map.mpr
        exact ⟨(_, page), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr loc, rfl⟩
      let off : Fin BackingStore.pageSize := ⟨(offset+i) % BackingStore.pageSize, Nat.mod_lt _ (by decide)⟩
      exact frame page off (fun j hj => apart page member j hj off)

private theorem writeBytes_frame {sp : AddressSpace} {old new : BackingStore} {addr : Nat}
    {bytes : List UInt8} (store : sp.writeBytes old addr bytes = some new) :
    CopyFrame sp addr bytes.length old new := by
  unfold AddressSpace.writeBytes at store
  simp only [Option.bind_eq_bind, guard] at store
  split at store
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at store
    subst new
    intro page off apart
    suffices fold : ∀ (pairs : List (UInt8 × Nat)) (b : BackingStore),
        (∀ e ∈ pairs, location sp (addr+e.2) ≠ some (page, off.val)) →
        (pairs.foldl (fun k (v,i) => sp.writeByte k (addr+i) v) b).read page off = b.read page off from
      fold _ _ (fun e he => apart e.2 (by have := List.snd_lt_of_mem_zipIdx he; omega))
    intro pairs
    induction pairs with
    | nil => intros; rfl
    | cons e es ih =>
      obtain ⟨value, index⟩ := e
      intro b sep
      rw [List.foldl_cons, ih _ (fun x hx => sep x (List.mem_cons_of_mem _ hx))]
      change (sp.writeByte b (addr + index) value).read page off = b.read page off
      unfold AddressSpace.writeByte
      cases found : sp.resolve (addr + index) with
      | none => rfl
      | some loc =>
        obtain ⟨_, backing, pos⟩ := loc
        have cell : location sp (addr+index) = some (backing, pos) := by simp [location, found]
        rw [read_write _ _ _ _ _ _ (location_offset _ _ _ _ cell) off.isLt]
        exact ite_eq_right (fun eq => sep (value, index) List.mem_cons_self (cell.trans (congrArg some eq)))
  · simp [failure] at store

theorem copy_private_frame {k after : KernelData} {sp : AddressSpace} {task : Task}
    {addr : Nat} {bytes : List UInt8} (activeSpace : k.currentTask? = some task)
    (space : k.space? task.space = some sp) (privatePages : VM.NoFilePages sp addr bytes.length)
    (saved : k.copyToUser addr bytes = some after) :
    after = {k with backing := after.backing} ∧ CopyFrame sp addr bytes.length k.backing after.backing := by
  rw [VM.copyToUser_of_noFile activeSpace space privatePages] at saved
  cases store : sp.writeBytes k.backing addr bytes with
  | none => simp [store] at saved
  | some backing =>
    simp only [store, Option.map_some, Option.some.injEq] at saved
    subst after
    exact ⟨rfl, writeBytes_frame store⟩

theorem scatter_private (k : KernelData) (sp : AddressSpace) (task : Task)
    (addr : BitVec 64) (capacity : Nat) (bytes : List UInt8)
    (nonempty : bytes ≠ []) (fits : bytes.length ≤ capacity)
    (range : AddressSpace.isUserRange addr.toNat bytes.length = true)
    (active : k.currentTask? = some task) (space : k.space? task.space = some sp)
    (reach : sp.accessiblePrefix k.backing .write addr.toNat bytes.length = bytes.length)
    (privatePages : VM.NoFilePages sp addr.toNat bytes.length) (rest : List Answer) (cpu : CpuInfo) :
    let backing := bytes.zipIdx.foldl (fun b (v,i) => sp.writeByte b (addr.toNat+i) v) k.backing
    (Files.scatterWithCount [⟨addr.toNat, capacity⟩] bytes bytes.length).run
      ⟨k, rest, [], none, cpu⟩ =
      .ok (.completed, ⟨{k with backing}, rest, [], none, cpu⟩) ∧
      CopyFrame sp addr.toNat bytes.length k.backing backing := by
  intro backing
  have activeSpace : k.currentSpace? = some sp := by simp [KernelData.currentSpace?, active, space]
  have write : sp.writeBytes k.backing addr.toNat bytes = some backing := by
    simp [AddressSpace.writeBytes, reach, privatePages.showsFileIn, guard, backing]
  have copied : k.copyToUser addr.toNat bytes = some {k with backing} := by
    rw [VM.copyToUser_of_noFile active space privatePages, write]; rfl
  exact ⟨scatter_one k sp addr capacity bytes nonempty fits range activeSpace reach copied rest cpu,
    (copy_private_frame active space privatePages copied).2⟩

theorem vsock_read_private (k : KernelData) (iter : SocketTransfer) {opened : OpenFile}
    {id : SocketId} {socket : LinuxUser.Socket} {peer : Socket.VsockAddress} {q : Socket.VsockStream}
    (fileFound : k.openFiles.openFiles.get? iter.file = some opened)
    (targetSocket : opened.target = .socket id) (found : k.socket? id = some socket)
    (connected : socket.protocolState = .vsock (.connected peer q))
    (openSocket : socket.shutdown.read = false) (receiving : q.closing = false)
    (message : List UInt8) (queued : q.received = message) (nonempty : message ≠ [])
    (room : iter.remaining = message.length) {addr : BitVec 64} {capacity : Nat}
    (buffers : iter.buffers = [⟨addr.toNat, capacity⟩]) (fits : message.length ≤ capacity)
    (range : AddressSpace.isUserRange addr.toNat message.length = true)
    {task : Task} {sp : AddressSpace} (active : k.currentTask? = some task)
    (space : k.space? task.space = some sp)
    (reach : sp.accessiblePrefix k.backing .write addr.toNat message.length = message.length)
    (privatePages : VM.NoFilePages sp addr.toNat message.length) (rest : List Answer) (cpu : CpuInfo) :
    let backing := message.zipIdx.foldl (fun b (v,i) => sp.writeByte b (addr.toNat+i) v) k.backing
    let final := ({k with backing} : KernelData).modifySocket id (fun sock =>
      {sock with protocolState := .vsock (.connected peer {q with received := []})})
    (Syscalls.Socket.Vsock.receive iter).run ⟨k, .value message.length :: rest, [], none, cpu⟩ =
        .ok (.returns (BitVec.ofNat 64 message.length), ⟨final, rest, [], none, cpu⟩) ∧
      CopyFrame sp addr.toNat message.length k.backing backing := by
  intro backing final
  obtain ⟨raw, frame⟩ := scatter_private k sp task addr capacity message nonempty fits
    range active space reach privatePages rest cpu
  let ctx : Context := ⟨k, .value message.length :: rest, [], none, cpu⟩
  let after : Context := ⟨{k with backing}, rest, [], none, cpu⟩
  have count : readCount.run ctx = .ok (message.length, ⟨k, rest, [], none, cpu⟩) := rfl
  have copy : (scatterWithCount iter.buffers message message.length).run
      ⟨k, rest, [], none, cpu⟩ = .ok (.completed, after) := buffers ▸ raw
  exact ⟨EngineProjection.vsock_read_message ctx iter fileFound targetSocket found connected
    openSocket receiving message queued room (by simpa using nonempty) count copy, frame⟩

end LinuxUserProofs.TwoProcessFrame

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.TwoProcessFrame

theorem Child.scatter_one (c : Child) {k : KernelData} (owns : c.At k) (parent reader input output)
    (addr : BitVec 64) (capacity : Nat) (bytes : List UInt8) (nonempty : bytes ≠ [])
    (fits : bytes.length ≤ capacity)
    (range : AddressSpace.isUserRange addr.toNat bytes.length = true)
    (reach : c.space.accessiblePrefix k.backing .write addr.toNat bytes.length = bytes.length)
    (privatePages : VM.NoFilePages c.space addr.toNat bytes.length) (rest : List Answer) (cpu : CpuInfo) :
    let backing := bytes.zipIdx.foldl (fun b (v,i) => c.space.writeByte b (addr.toNat+i) v) k.backing
    ∀ machine ∈ [k, c.kernel k parent reader input output],
      (scatterWithCount [⟨addr.toNat, capacity⟩] bytes bytes.length).run ⟨machine, rest, [], none, cpu⟩ =
        .ok (.completed, ⟨{machine with backing}, rest, [], none, cpu⟩) ∧
      CopyFrame c.space addr.toNat bytes.length k.backing backing := by
  intro backing machine hm
  rcases List.mem_cons.mp hm with joint | tail
  · subst machine
    obtain ⟨current, found, _, _, space, _⟩ := owns
    have active : k.currentTask? = some c.task := by simp [KernelData.currentTask?, current, found]
    exact scatter_private k c.space c.task addr capacity bytes nonempty fits range active
      space reach privatePages rest cpu
  · obtain rfl := List.mem_singleton.mp tail
    exact scatter_private _ c.space c.soloTask addr capacity bytes nonempty fits range
      (c.currentTask_kernel ..) rfl reach privatePages rest cpu

end LinuxUserProofs.EngineProjection
