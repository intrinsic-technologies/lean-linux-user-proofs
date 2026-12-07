import LinuxUserProofs.Process.SocketProjection
import LinuxUserProofs.VM.DescriptorAccess

namespace LinuxUserProofs.EngineProjection

open LinuxUser

def GateSocketDecision (a b : SocketId) (d : Decision) : Prop :=
  ∃ id event, d = .network id event ∧ (id = a ∨ id = b)

theorem Prefix.socket_environment {p : Machine.Platform} {s u : KernelState}
    {steps : List Transition} (run : Prefix p s steps u) (a b : SocketId)
    (peer : ∀ tr ∈ steps, GateSocketDecision a b tr.decision) :
    withoutNetworkObjects u = withoutNetworkObjects s ∧
      (∀ file opened, s.external.openFiles.openFiles.get? file = some opened →
        (∀ st, opened.target.testEpoll ≠ .is st) →
        u.external.openFiles.openFiles.get? file = some opened) ∧
      (∀ pipe, u.external.pipeHasReader pipe = s.external.pipeHasReader pipe ∧
        u.external.pipeHasWriter pipe = s.external.pipeHasWriter pipe) := by
  induction run with
  | nil => exact ⟨rfl, fun _ _ h _ => h, fun _ => ⟨rfl, rfl⟩⟩
  | @cons start mid last d log tail _ step _ ih =>
    obtain ⟨id, event, rfl, _⟩ := peer ⟨start, d, mid, log⟩ List.mem_cons_self
    obtain ⟨socket, found, enabled⟩ := network_enabled_of_step step
    have moved := (network_step found enabled step).1
    obtain ⟨fixed, descriptions, endpoints⟩ := ih fun tr h => peer tr (List.mem_cons_of_mem _ h)
    refine ⟨fixed.trans (congrArg EngineSocketView.machine (network_view step)), ?_, ?_⟩
    · intro file opened held ordinary
      apply descriptions file opened _ ordinary
      rw [moved]
      exact held
    · intro pipe
      have view := network_view step
      obtain ⟨r, w⟩ := endpoints pipe
      exact ⟨r.trans (congrArg (fun v : EngineSocketView => v.reader pipe) view),
        w.trans (congrArg (fun v : EngineSocketView => v.writer pipe) view)⟩

theorem vsock_received {socket : LinuxUser.Socket} {peer : Socket.VsockAddress} {q : Socket.VsockStream}
    (connected : socket.protocolState = .vsock (.connected peer q)) (bytes : List UInt8)
    (openPeer : q.peerWriteShut = false) (nonempty : bytes.isEmpty = false)
    (capacity : q.received.length + bytes.length ≤ Socket.vsockReceiveCapacity) :
    let e := Socket.NetworkEvent.received bytes
    e.enabled socket = true ∧ e.effect socket =
      {socket with protocolState := .vsock (.connected peer {q with received := q.received ++ bytes})} := by
  let next : Socket.VsockState := .connected peer {q with received := q.received ++ bytes}
  let stream : Option Socket.VsockStream := do
    guard (!q.peerWriteShut && !bytes.isEmpty &&
      q.received.length + bytes.length ≤ Socket.vsockReceiveCapacity)
    return {q with received := q.received ++ bytes}
  let transition : Option Socket.VsockState := do
    return .connected peer (← stream)
  have admitted : transition = some next := by
    simp [transition, stream, next, openPeer, nonempty, capacity, guard]
  simp only [Socket.NetworkEvent.enabled, Socket.NetworkEvent.effect, connected]
  change transition.isSome = true ∧ (match transition with
    | none => socket
    | some st => {socket with protocolState := .vsock st}) = {socket with protocolState := .vsock next}
  rw [admitted]
  exact ⟨rfl, rfl⟩

private def readEnd (file : OpenFileId) : Syscalls.SysM (SocketId × LinuxUser.Socket × Socket.VsockState) := do
  let (id, socket) ← Syscalls.Socket.heldSocket file
  let .vsock state := socket.protocolState
  return (id, socket, state)

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Syscalls.Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem vsock_endpoint (ctx : Syscalls.Context) (file : OpenFileId) {opened : OpenFile}
    {id : SocketId} {socket : LinuxUser.Socket} {state : Socket.VsockState}
    (fileFound : ctx.kernel.openFiles.openFiles.get? file = some opened)
    (targetSocket : opened.target = .socket id) (found : ctx.kernel.socket? id = some socket)
    (connected : socket.protocolState = .vsock state) :
    (readEnd file).run ctx = .ok ((id, socket, state), ctx) := by
  simp only [readEnd, Syscalls.Socket.heldSocket, StateT.run_bind, StateT.run_get,
    pure_bind, fileFound, targetSocket, OpenTarget.testSocket, found, StateT.run_pure, connected]
  rfl

theorem vsock_read_message (ctx : Syscalls.Context) (iter : SocketTransfer)
    {opened : OpenFile} {id : SocketId} {socket : LinuxUser.Socket}
    {peer : Socket.VsockAddress} {q : Socket.VsockStream}
    (fileFound : ctx.kernel.openFiles.openFiles.get? iter.file = some opened)
    (targetSocket : opened.target = .socket id) (found : ctx.kernel.socket? id = some socket)
    (connected : socket.protocolState = .vsock (.connected peer q))
    (openSocket : socket.shutdown.read = false) (receiving : q.closing = false)
    (message : List UInt8) (queued : q.received = message)
    (room : iter.remaining = message.length) (positive : message.length ≠ 0)
    {withCount after : Syscalls.Context}
    (count : Syscalls.readCount.run ctx = .ok (message.length, withCount))
    (copied : (Syscalls.Files.scatterWithCount iter.buffers message message.length).run withCount =
      .ok (.completed, after)) :
    let final := after.kernel.modifySocket id
      ({· with protocolState := .vsock (.connected peer {q with received := []})})
    (Syscalls.Socket.Vsock.receive iter).run ctx =
      .ok (.returns (BitVec.ofNat 64 message.length), {after with kernel := final}) := by
  intro final
  have held := vsock_endpoint ctx iter.file fileFound targetSocket found connected
  unfold Syscalls.Socket.Vsock.receive
  change (readEnd iter.file >>= _).run ctx = _
  rw [StateT.run_bind, held, ok_bind]
  have nonempty : message.isEmpty = false := by cases message <;> simp_all
  simp [receiving, openSocket, room, positive, queued, nonempty, StateT.run_bind,
    count, copied, ok_bind, final]
  rfl

theorem vsock_gather_one (k : KernelData) (space : AddressSpace) (addr len : Nat)
    (active : k.currentSpace? = some space) (positive : len ≠ 0)
    (range : AddressSpace.isUserRange addr len = true)
    (full : space.accessiblePrefix k.backing .read addr len = len) (bytes : List UInt8)
    (contents : space.readBytes k.backing addr len = some bytes) (rest : List Syscalls.Answer)
    (cpu : Syscalls.CpuInfo) :
    (Syscalls.Socket.Message.gather [⟨addr, len⟩] len).run ⟨k, .ok :: rest, [], none, cpu⟩ =
      .ok (some bytes, ⟨k, rest, [], none, cpu⟩) := by
  let ctx : Syscalls.Context := ⟨k, .ok :: rest, [], none, cpu⟩
  have access : (Syscalls.checkUserAccess .read addr len).run ctx = .ok ((), ctx) :=
    VM.checkUserAccess_run _ _ _ _ _ _ active full
  have getSpace : Syscalls.getAddressSpace.run ctx = .ok (space, ctx) := by
    simp [Syscalls.getAddressSpace, StateT.run_bind, ctx, active]; rfl
  have buffer : (Syscalls.Files.readBuffers [⟨addr, len⟩] len).run ctx = .ok (some bytes, ctx) := by
    simp [Syscalls.Files.readBuffers, List.forIn_cons, StateT.run_bind, StateT.run_pure, ok_bind,
      positive, range, access, getSpace, show ctx.kernel.backing = k.backing from rfl, contents]
    rfl
  change (Syscalls.Socket.Message.gather [⟨addr,len⟩] len).run ctx = _
  have peek : (Syscalls.peekAnswers 1).run ctx = .ok ([.ok], ctx) := rfl
  have copied : (Syscalls.readSucceedsOr .EFAULT).run ctx =
      .ok (true, ⟨k, rest, [], none, cpu⟩) := rfl
  have nonzero : (len != 0) = true := by simpa using positive
  simp only [Syscalls.Socket.Message.gather, nonzero, ite_true, StateT.run_bind, peek, ok_bind,
    buffer, copied]
  rfl

theorem vsock_send_packet (k : KernelData) (iter : SocketTransfer) {opened : OpenFile}
    {id : SocketId} {socket : LinuxUser.Socket} {peer : Socket.VsockAddress} {q : Socket.VsockStream}
    (fileFound : k.openFiles.openFiles.get? iter.file = some opened) (targetSocket : opened.target = .socket id)
    (found : k.socket? id = some socket) (connected : socket.protocolState = .vsock (.connected peer q))
    (writable : socket.shutdown.write = false) (accepting : q.peerReadShut = false)
    (routed : (peer.port == -1) = false)
    (positive : 0 < iter.remaining) (packet : iter.remaining ≤ Socket.vsockMaxPacket)
    (credit : iter.remaining ≤ q.sendSpace) (bytes : List UInt8) (answers rest : List Syscalls.Answer)
    (cpu : Syscalls.CpuInfo)
    (gather : (Syscalls.Socket.Message.gather iter.buffers iter.remaining).run ⟨k, answers, [], none, cpu⟩ =
      .ok (some bytes, ⟨k, rest, [], none, cpu⟩)) :
    let final := k.modifySocket id fun sock =>
      {sock with protocolState := .vsock (.connected peer {q with sendSpace := q.sendSpace - iter.remaining})}
    (Syscalls.Socket.Vsock.send iter).run ⟨k, .value 0 :: answers, [], none, cpu⟩ =
      .ok (.returns (BitVec.ofNat 64 (iter.completed + iter.remaining)),
        ⟨final, rest, [.socketOutput id (.stream bytes)], none, cpu⟩) := by
  intro final
  let ctx : Syscalls.Context := ⟨k, .value 0 :: answers, [], none, cpu⟩
  have held := vsock_endpoint ctx iter.file fileFound targetSocket found connected
  have one : (min iter.remaining q.sendSpace + Socket.vsockMaxPacket - 1) / Socket.vsockMaxPacket = 1 := by
    rw [Nat.min_eq_left credit]
    change iter.remaining ≤ 65536 at packet
    change (iter.remaining + 65536 - 1) / 65536 = 1
    omega
  have got : (Syscalls.readErrorAnswer? [.ENOMEM]).run ctx =
      .ok (none, ⟨k, answers, [], none, cpu⟩) := rfl
  unfold Syscalls.Socket.Vsock.send
  change (readEnd iter.file >>= _).run ctx = _
  rw [StateT.run_bind, held, ok_bind]
  simp only [writable, accepting, Bool.or_self, Bool.false_eq_true, ite_false]
  split
  · rename_i anyPort
    have : peer.port = (-1 : BitVec 32) := of_decide_eq_true anyPort
    simp [this] at routed
  · rw [one, Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [show ([:1] : Std.Legacy.Range).size = 1 from rfl,
      show List.range' 0 1 = [0] from rfl, List.forIn_cons, List.forIn_nil,
      StateT.run_bind, got, ok_bind, Nat.min_eq_left credit, Nat.min_eq_right packet, gather]
    have emit : (Syscalls.Socket.Network.emit id (.stream bytes)).run ⟨k, rest, [], none, cpu⟩ =
        .ok ((), ⟨k, rest, [.socketOutput id (.stream bytes)], none, cpu⟩) := rfl
    rw [emit, ok_bind]
    let emitted : Syscalls.Context := ⟨k, rest, [.socketOutput id (.stream bytes)], none, cpu⟩
    change (do
      let p ← (Syscalls.modifyKernel (fun _ => final)).run emitted
      _) = _
    have updated : (Syscalls.modifyKernel (fun _ => final)).run emitted =
        .ok ((), {emitted with kernel := final}) := rfl
    rw [updated, ok_bind]
    simp [SocketTransfer.advance, StateT.run_pure, final, accepting]
    rfl

theorem vsock_write_one (k : KernelData) (iter : SocketTransfer) {opened : OpenFile}
    {id : SocketId} {socket : LinuxUser.Socket} {peer : Socket.VsockAddress} {q : Socket.VsockStream}
    (fileFound : k.openFiles.openFiles.get? iter.file = some opened) (targetSocket : opened.target = .socket id)
    (found : k.socket? id = some socket) (connected : socket.protocolState = .vsock (.connected peer q))
    (writable : socket.shutdown.write = false) (accepting : q.peerReadShut = false)
    (routed : (peer.port == -1) = false)
    (positive : 0 < iter.remaining) (packet : iter.remaining ≤ Socket.vsockMaxPacket)
    (credit : iter.remaining ≤ q.sendSpace) (addr : Nat) (space : AddressSpace)
    (scalar : iter.buffers = [⟨addr, iter.remaining⟩]) (active : k.currentSpace? = some space)
    (range : AddressSpace.isUserRange addr iter.remaining = true)
    (full : space.accessiblePrefix k.backing .read addr iter.remaining = iter.remaining)
    (bytes : List UInt8) (contents : space.readBytes k.backing addr iter.remaining = some bytes)
    (rest : List Syscalls.Answer) (cpu : Syscalls.CpuInfo) :
    let final := k.modifySocket id fun sock =>
      {sock with protocolState := .vsock (.connected peer {q with sendSpace := q.sendSpace - iter.remaining})}
    (Syscalls.Socket.Vsock.send iter).run ⟨k, .value 0 :: .ok :: rest, [], none, cpu⟩ =
      .ok (.returns (BitVec.ofNat 64 (iter.completed + iter.remaining)),
        ⟨final, rest, [.socketOutput id (.stream bytes)], none, cpu⟩) := by
  apply vsock_send_packet k iter fileFound targetSocket found connected writable accepting
    routed positive packet credit
  rw [scalar]
  exact vsock_gather_one k space addr iter.remaining active (Nat.ne_of_gt positive) range full bytes contents rest cpu

end LinuxUserProofs.EngineProjection
