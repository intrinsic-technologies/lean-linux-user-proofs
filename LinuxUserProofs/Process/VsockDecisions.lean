import LinuxUserProofs.Process.SocketProjection

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls

private theorem network_rseq (k : KernelData) (id event) :
    Rseq.areasKept k (networkResult k id event) = true := by
  change Rseq.areasKept k k = true
  unfold Rseq.areasKept
  apply List.all_eq_true.mpr
  rintro ⟨tid, task⟩ member
  have found : k.task? tid = some task := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  cases area : task.rseq <;> simp [found, area]

theorem vsock_decision {p : Machine.Platform} (s : KernelState)
    (id : SocketId) (event : LinuxUser.Socket.NetworkEvent) :
    Engine.step p s (.network id event) = .reject ∨
      Engine.step p s (.network id event) = .gap (.environment Syscalls.Socket.Network.unmodeledEvent) ∨
      ∃ u es, Engine.step p s (.network id event) = .next u es ∧
        engineSocketView u = engineSocketView s := by
  let ctx : Context := ⟨s.external, [], [], none, Engine.cpuInfo p⟩
  have stopped {stop : Stop} (bad : (Syscalls.network id event).run ctx = .error stop) :
      Syscalls.run s.external [] (Syscalls.network id event) (Engine.cpuInfo p) = .error stop := by
    unfold Syscalls.run Syscalls.runOutcome
    rw [StateT.run_map, show (Syscalls.network id event).run _ = _ from bad]
    rfl
  by_cases pending : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · exact Or.inl (by simp [Engine.step, pending])
  cases got : s.external.socket? id with
  | none =>
    left
    have bad : (Syscalls.network id event).run ctx = .error (.input .invalid) := by
      simp only [Syscalls.network, Syscalls.Socket.Network.deliver, StateT.run_bind, StateT.run_get,
        pure_bind, show ctx.kernel.socket? id = none from got]
      rfl
    simp [Engine.step, pending, stopped bad, Step.Result.ofStop]
  | some socket =>
    cases active : event.enabled socket with
    | false =>
      right; left
      have bad : (Syscalls.network id event).run ctx =
          .error (.environment Syscalls.Socket.Network.unmodeledEvent) := by
        simp only [Syscalls.network, Syscalls.Socket.Network.deliver, StateT.run_bind, StateT.run_get,
          pure_bind, show ctx.kernel.socket? id = some socket from got, active, Bool.false_eq_true,
          ite_false]
        rfl
      simp [Engine.step, pending, stopped bad, Step.Result.ofStop]
    | true =>
      have body := network_deliver ctx id event got active
      let k := networkResult s.external id event
      have result : Syscalls.run s.external [] (Syscalls.network id event) (Engine.cpuInfo p) =
          .ok ⟨.returns 0, k, []⟩ := by
        unfold Syscalls.run Syscalls.runOutcome
        rw [StateT.run_map, show (Syscalls.network id event).run _ = _ from body]
        rfl
      have step : Engine.step p s (.network id event) = .next {s with external := k} [] := by
        simp [Engine.step, pending, result, Rseq.guardTransition,
          show Rseq.areasKept s.external k = true from network_rseq ..]
      exact Or.inr (Or.inr ⟨_, _, step, network_view step⟩)

end LinuxUserProofs.EngineProjection
