import LinuxUserProofs.VM.TimerProcess

namespace LinuxUserProofs.VM
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM

def RunPrefix {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (tid : Tid) (Q : State img → Prop) (n : Nat) (x : State img) : Prop :=
  ∃ I : Nat → State img → Prop, I n x ∧
    (∀ r y, I r y → Agrees G.lifting y ∧ OnlyTask y.machine tid ∧ NoExternalZombie y.machine.external) ∧
    (∀ y, I 0 y → Q y) ∧
    (∀ r y, I (r + 1) y → ∀ inputs, ∃ z,
      (linuxUserVM img G.knows).step y (.run inputs) = .next z [] ∧ I r z ∧
        armedCount z.machine.external ≤ armedCount y.machine.external) ∧
    (∀ r y, I (r + 1) y → ∀ d, programDecision d → (∀ inputs, d ≠ .run inputs) →
      (linuxUserVM img G.knows).step y d = .reject ∨
        (d = .schedule tid ∧ (linuxUserVM img G.knows).step y d = .next y [])) ∧
    (ExpiryLocalImage img → ∀ r y, I r y → ∀ file opened state dl time,
      y.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed dl →
      I r (expiredState y file state dl time))

theorem RunPrefix.reapExternal {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {tid Q n x} (seg : RunPrefix G tid Q n x) (pid : ProcessId) :
    (linuxUserVM img G.knows).step x (.reapExternal pid) = .reject := by
  obtain ⟨_, hx, state, _⟩ := seg
  exact step_reject.mpr (engine_reap_noExternalZombie pid (state _ _ hx).2.2)

theorem RunPrefix.trigger {img G tid Q n x} (loc : ExpiryLocalImage img)
    (seg : RunPrefix G tid Q n x) (file : OpenFileId) (answers : List Answer) :
    (linuxUserVM img G.knows).step x (.trigger file answers) = .reject ∨ ∃ y,
      (linuxUserVM img G.knows).step x (.trigger file answers) = .next y [] ∧
      RunPrefix G tid Q n y ∧ armedCount y.machine.external + 1 = armedCount x.machine.external := by
  obtain ⟨I, hx, agree, done, runs, other, expires⟩ := seg
  rcases (agree _ _ hx).1.trigger_every file answers with reject | ⟨o, st, dl, tm, ho, ht, hd, step, count⟩
  · exact .inl reject
  · exact .inr ⟨_, step, ⟨I, expires loc _ _ hx _ _ _ _ _ ho ht hd, agree, done, runs, other, expires⟩, count⟩

theorem RunPrefix.runs {img : Image KernelData} {G : Image.Instrs engineMachine img} {tid Q n x}
    (seg : RunPrefix G tid Q n x) (inputs : List StepInputs) (hlen : inputs.length = n) :
    ∃ y, (linuxUserVM img G.knows).run x (inputs.map .run) = ⟨y, [], .exhausted⟩ ∧ Q y := by
  subst n
  obtain ⟨I, hx, agree, done, runs, other, expires⟩ := seg
  induction inputs generalizing x with
  | nil => exact ⟨x, rfl, done x hx⟩
  | cons i is ih =>
    obtain ⟨mid, step, hm, _⟩ := runs _ _ hx i
    obtain ⟨y, tail, hq⟩ := ih hm
    exact ⟨y, by rw [List.map_cons, DecisionSemantics.run_cons_next step, tail]; rfl, hq⟩

end LinuxUserProofs.VM
