import LinuxUserProofs.VM.CallContract

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine

variable {img : Image KernelData} {α : Type} {G : Image.Instrs engineMachine img}
  {obs : KernelState → Decision → List α} {C : ProcessControl G.lifting programDecision obs}
  {tid : Tid} {Q : List Event → Nat → List α → Thread KernelData → Prop}
  {Inv : List Event → Nat → Nat → List α → Thread KernelData → Prop}

private def InvariantHolds (C : ProcessControl G.lifting programDecision obs) (tid : Tid)
    (Inv : List Event → Nat → Nat → List α → Thread KernelData → Prop)
    (x : State img) (evs : List Event) (acc : List α) (budget : Nat) : Prop :=
  C.Holds x evs acc budget ∨ NoExternalZombie x.machine.external ∧
    ((∃ th b n, budget = b + n ∧ Running x tid th ∧ OnlyTask x.machine tid ∧ Inv evs b n acc th) ∨
     ∃ b n, budget = b + (n + 1) ∧ PendingCalls G.lifting tid obs ExpiryKeeps (Inv evs b n) acc x)

variable (segment : ∀ evs b, CallsInvariant G.lifting tid obs (Q evs b) (Inv evs b))
  (terminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th → OnlyTask x.machine tid →
    Q evs b acc th → C.Holds x evs acc b)
  (runObs : ∀ s inputs, obs s (.run inputs) = [])
  (schedObs : ∀ s t, obs s (.schedule t) = [])

include segment in
private theorem InvariantHolds.leadCalls {x evs acc budget}
    (hx : InvariantHolds C tid Inv x evs acc budget) :
    (C.leadCalls G tid ExpiryKeeps Q terminal runObs schedObs).Holds x evs acc budget := by
  rcases hx with hc | ⟨hz, ⟨th, b, n, rfl, hr, ho, hi⟩ | ⟨b, n, rfl, hp⟩⟩
  · exact .inl hc
  · exact ProcessControl.leadCalls_holds G hr ho hz ((segment evs b).callSteps n acc th hi)
  · obtain ⟨args, F, f, site, cont, s, P, regs, k, keep, atCall, every, tail⟩ := hp
    refine .inr ⟨hz, .inr ⟨n, by omega, args, F, f, site, cont, s, P, regs, k,
      keep, atCall, every, ?_⟩⟩
    intro y regs k answers z v hc hy hr
    rw [Nat.add_sub_cancel]
    exact (segment evs b).callSteps n _ v (tail y regs k answers z v hc hy hr)

private theorem Running.cursor_store {x : State img} {th} (hr : Running x tid th)
    (ha : Agrees G.lifting x) : th.cursor.store = x.machine.external := by
  obtain ⟨task, htask, huser⟩ := hr.user
  exact ((ha.tasks tid _ hr.position).user htask huser).2.2.2.2.2

include segment in
private theorem InvariantHolds.expired (stable : C.ExpiryKept) {x evs acc budget}
    (ha : Agrees G.lifting x) (hx : InvariantHolds C tid Inv x evs acc budget)
    {file opened state deadline time} (hf : x.machine.external.openFiles.openFiles.get? file = some opened)
    (ht : opened.target = .timerfd state) (hs : state.timer = .armed deadline) :
    InvariantHolds C tid Inv (expiredState x file state deadline time) evs acc budget := by
  rcases hx with hc | ⟨hz, ⟨th, b, n, rfl, hr, ho, hi⟩ | ⟨b, n, rfl, hp⟩⟩
  · exact .inl (stable _ _ _ _ _ _ _ _ _ ha hc hf ht hs)
  · have kept := (segment evs b).expired n acc th file opened state deadline time hi
      (by rw [hr.cursor_store ha]; exact hf) ht hs
    rw [hr.cursor_store ha] at kept
    exact .inr ⟨hz.of_processes rfl, .inl ⟨_, b, n, rfl, hr.expired file state deadline time,
      onlyTask_expiredKernel ho file state deadline time, kept⟩⟩
  · obtain ⟨args, F, f, site, cont, s, P, regs, k, keep, atCall, every, tail⟩ := hp
    exact .inr ⟨hz.of_processes rfl, .inr ⟨b, n, rfl, args, F, f, site, cont, s, P, regs,
      _, keep, atCall.expired G keep time hf ht hs, every, tail⟩⟩

include segment terminal runObs schedObs in
private theorem InvariantHolds.step {x evs acc budget d} (ha : Agrees G.lifting x)
    (hx : InvariantHolds C tid Inv x evs acc budget) (hd : programDecision d) :
    (linuxUserVM img G.knows).StepOk exitStops productive (fun x d => obs x.machine d)
      (InvariantHolds C tid Inv) C.Done x evs acc budget d := by
  let ok := fun e => (linuxUserVM img G.knows).StepOk exitStops productive
    (fun x d => obs x.machine d) (InvariantHolds C tid Inv) C.Done x evs acc budget e
  have reject {e} (h : (linuxUserVM img G.knows).step x e = .reject) : ok e := by
    simp [ok, DecisionSemantics.StepOk, h]
  have schedule (h : (linuxUserVM img G.knows).step x (.schedule tid) = .next x []) :
      ok (.schedule tid) := by
    simp only [ok, DecisionSemantics.StepOk, h, exitStops, List.any_nil, Bool.false_eq_true,
      ↓reduceIte, List.append_nil, schedObs]
    exact ⟨budget, hx, Nat.le_refl _⟩
  rcases hx with hc | ⟨hz, active⟩
  · exact StepOk.mono (C.step x evs acc budget d ha hc hd) fun _ _ _ _ h => .inl h
  have reap (pid) : ok (.reapExternal pid) := reject (vm_reject (engine_reap_noExternalZombie pid hz))
  rcases active with ⟨th, b, n, eq, hr, ho, hi⟩ | ⟨b, n, eq, hp⟩
  · rcases (segment evs b).next n acc th hi with hq | ⟨r, u, rfl, hs, rest⟩ |
      ⟨r, args, m, f, F, site, cont, s, P, rfl, keep, hs, hsite, ready, every, tail⟩
    · exact StepOk.budget (StepOk.mono (C.step x evs acc b d ha
        (terminal x evs acc b th ha hr ho hq) hd) fun _ _ _ _ h => .inl h) (by omega)
    · rcases ha.lone_running G hr ho hs d with hj | ⟨rfl, h⟩ |
        ⟨inputs, y, rfl, h, hr', _, ho', same⟩ | ⟨_, _, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · exact reject hj
      · exact schedule h
      · simp only [DecisionSemantics.StepOk, h, exitStops, List.any_nil, Bool.false_eq_true,
          ↓reduceIte, List.append_nil, runObs]
        exact ⟨b + r, .inr ⟨hz.of_processes same.processes,
          .inl ⟨u, b, r, rfl, hr', ho', rest⟩⟩, by change b + r + 1 ≤ budget; omega⟩
      · exact hd.elim
      · exact reap pid
      · exact hd.elim
      · exact hd.elim
    · rcases ha.lone_call G hr ho hs hsite d with hj | ⟨rfl, h⟩ |
        ⟨inputs, y, rfl, h, hy, ho', phase, regs, pending, num, live⟩ |
        ⟨_, _, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · exact reject hj
      · exact schedule h
      · simp only [DecisionSemantics.StepOk, h, exitStops, List.any_nil, Bool.false_eq_true,
          ↓reduceIte, List.append_nil, runObs]
        have atCall : CallAt G.lifting tid args F f site cont s P y regs x.machine.external :=
          ⟨hy, pending, num, live, ho', hr.cursor_store ha ▸ ready, phase⟩
        exact ⟨b + (r + 1), .inr ⟨hz.of_processes phase.processes,
          .inr ⟨b, r, rfl, args, F, f, site, cont, s, P, regs, _, keep, atCall, every, tail⟩⟩,
          by change b + (r + 1) + 1 ≤ budget; omega⟩
      · exact hd.elim
      · exact reap pid
      · exact hd.elim
      · exact hd.elim
  · obtain ⟨args, F, f, site, cont, s, P, regs, k, keep, atCall, every, tail⟩ := hp
    rcases atCall.pending.any ha d with hj | ⟨rfl, h⟩ | ⟨answers, rfl⟩ |
        ⟨_, _, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · exact reject hj
    · exact schedule h
    · rcases (every x regs k atCall).every answers with hj | ⟨y, u, h, hr, ho, _, procs⟩
      · exact reject hj
      · simp only [DecisionSemantics.StepOk, h, exitStops, List.any_nil, Bool.false_eq_true,
          ↓reduceIte, List.append_nil]
        exact ⟨b + n, .inr ⟨hz.of_processes procs,
          .inl ⟨u, b, n, rfl, hr, ho, tail x regs k answers y u atCall h hr⟩⟩,
          by change b + n + 1 ≤ budget; omega⟩
    · exact hd.elim
    · exact reap pid
    · exact hd.elim
    · exact hd.elim

theorem ProcessControl.leadInvariant_withTimers : LeadInvariantWithTimers := by
  intro img G α obs C tid Q Inv segment terminal runObs schedObs count stable
  let base := C.leadCalls G tid ExpiryKeeps Q terminal runObs schedObs
  let D : ProcessControl G.lifting programDecision obs :=
    { Holds := InvariantHolds C tid Inv, Done := C.Done
      step := fun _ _ _ _ _ ha hx hd => hx.step segment terminal runObs schedObs ha hd
      advance := fun _ _ _ _ ha hx => base.advance _ _ _ _ ha
        (hx.leadCalls segment terminal runObs schedObs) }
  refine ⟨D, rfl, ?_, ?_, fun _ _ _ _ => Iff.rfl⟩
  · intro x evs acc n d y events ha hx hd step
    exact ProcessControl.leadCalls_count G count x evs acc n d y events ha
      (InvariantHolds.leadCalls segment terminal runObs schedObs hx) hd step
  · intro x evs acc n file opened state deadline time ha hx hf ht hs
    exact InvariantHolds.expired segment stable ha hx hf ht hs

end LinuxUserProofs.VM
