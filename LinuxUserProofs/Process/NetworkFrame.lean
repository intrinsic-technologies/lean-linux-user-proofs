import LinuxUserProofs.Process.EngineProjection

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls

def networkResult (k : KernelData) (id : SocketId) (event : LinuxUser.Socket.NetworkEvent) :
    KernelData :=
  k.modifySocket id event.effect

theorem network_deliver (ctx : Context) (id : SocketId) (event : LinuxUser.Socket.NetworkEvent)
    {socket : LinuxUser.Socket} (found : ctx.kernel.socket? id = some socket)
    (enabled : event.enabled socket = true) :
    (Syscalls.network id event).run ctx = .ok (0,
      {ctx with kernel := networkResult ctx.kernel id event}) := by
  simp only [Syscalls.network, Syscalls.Socket.Network.deliver, StateT.run_bind, StateT.run_get,
    pure_bind, found, enabled, ite_true]
  rfl

theorem network_step {p : Machine.Platform} {s u : KernelState}
    {id : SocketId} {event : LinuxUser.Socket.NetworkEvent} {socket : LinuxUser.Socket}
    (found : s.external.socket? id = some socket)
    (enabled : event.enabled socket = true) {events : List Event}
    (accepted : Engine.step p s (.network id event) = .next u events) :
    u = {s with external := networkResult s.external id event} ∧
      events = [] := by
  let ctx : Context := ⟨s.external, [], [], none, Engine.cpuInfo p⟩
  have body := network_deliver ctx id event found enabled
  let kernel := networkResult s.external id event
  have result : Syscalls.run s.external [] (Syscalls.network id event) (Engine.cpuInfo p) =
      .ok ⟨.returns 0, kernel, []⟩ := by
    unfold Syscalls.run Syscalls.runOutcome
    rw [StateT.run_map, show (Syscalls.network id event).run _ = _ from body]
    rfl
  by_cases pending : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp only [Engine.step, pending, ite_true] at accepted
    contradiction
  · have clear := Bool.eq_false_iff.mpr pending
    simp only [Engine.step, clear, Bool.false_eq_true, ite_false, result, Rseq.guardTransition] at accepted
    split at accepted
    · obtain ⟨stateEq, logEq⟩ := Step.Result.next.inj accepted
      exact ⟨stateEq.symm, logEq.symm⟩
    · contradiction

private theorem network_denied (ctx : Context) (id : SocketId) (event : LinuxUser.Socket.NetworkEvent)
    (disabled : ∀ socket, ctx.kernel.socket? id = some socket → event.enabled socket = false) :
    ∃ stop, (Syscalls.network id event).run ctx = .error stop := by
  unfold Syscalls.network Syscalls.Socket.Network.deliver
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases got : ctx.kernel.socket? id with
  | none => exact ⟨_, rfl⟩
  | some socket =>
    simp only [disabled socket got, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl⟩

theorem network_enabled_of_step {p : Machine.Platform} {s u : KernelState}
    {id : SocketId} {event : LinuxUser.Socket.NetworkEvent} {events : List Event}
    (accepted : Engine.step p s (.network id event) = .next u events) :
    ∃ socket, s.external.socket? id = some socket ∧ event.enabled socket = true := by
  apply Classical.byContradiction
  intro impossible
  let ctx : Context := ⟨s.external, [], [], none, Engine.cpuInfo p⟩
  obtain ⟨stop, failed⟩ := network_denied ctx id event (fun sock got =>
    Bool.eq_false_iff.mpr fun live => impossible ⟨sock, got, live⟩)
  have result : Syscalls.run s.external [] (Syscalls.network id event) (Engine.cpuInfo p) = .error stop := by
    unfold Syscalls.run Syscalls.runOutcome
    rw [StateT.run_map, show (Syscalls.network id event).run _ = _ from failed]
    rfl
  by_cases pending : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp only [Engine.step, pending, ite_true] at accepted
    contradiction
  · have clear := Bool.eq_false_iff.mpr pending
    simp only [Engine.step, clear, Bool.false_eq_true, ite_false, result] at accepted
    cases stop <;> contradiction

theorem Child.network_reject (c : Child) (k parent reader input output) (s : KernelState)
    (p : Machine.Platform) (id : SocketId) (event : LinuxUser.Socket.NetworkEvent) :
    Engine.step p {s with external := c.kernel k parent reader input output} (.network id event) = .reject := by
  let kernel := c.kernel k parent reader input output
  have absent : kernel.socket? id = none := rfl
  let ctx : Context := ⟨kernel, [], [], none, Engine.cpuInfo p⟩
  have fails : (Syscalls.network id event).run ctx = .error (.input .invalid) := by
    simp only [Syscalls.network, Syscalls.Socket.Network.deliver, StateT.run_bind, StateT.run_get,
      pure_bind, show ctx.kernel.socket? id = none from absent]
    rfl
  have stop : Syscalls.run kernel [] (Syscalls.network id event) (Engine.cpuInfo p) =
      .error (.input .invalid) := by
    unfold Syscalls.run Syscalls.runOutcome
    rw [StateT.run_map, show (Syscalls.network id event).run _ = _ from fails]
    rfl
  have current : (c.kernel k parent reader input output).current = some c.tid := rfl
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, show Syscalls.run (c.kernel k parent reader input output) [] (Syscalls.network id event)
      (Engine.cpuInfo p) = _ from stop, Step.Result.ofStop]

end LinuxUserProofs.EngineProjection
