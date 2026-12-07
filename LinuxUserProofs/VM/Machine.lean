import X86Proofs.Core.Lockstep
import LinuxUser
import LinuxUser.Machine.Profile

namespace LinuxUserProofs.VM

open X86Proofs LinuxUser

def ofEngine : Step.Result → StepResult KernelState Event
  | .next s events => .next s events
  | .reject => .reject
  | .gap _ => .stuck
  | .brokenInvariant _ => .stuck

def machine : DecisionSemantics Decision Event where
  State := KernelState
  step s d := ofEngine (Engine.step Machine.Profile.platform s d)

theorem machine_step_next {s u : KernelState} {d : Decision} {events : List Event} :
    machine.step s d = .next u events ↔
      Engine.step Machine.Profile.platform s d = .next u events := by
  change ofEngine _ = _ ↔ _
  cases Engine.step Machine.Profile.platform s d with
  | next s' events' =>
    exact ⟨(fun h => by cases h; rfl), (fun h => by cases h; rfl)⟩
  | reject => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | gap _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | brokenInvariant _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem machine_step_reject {s : KernelState} {d : Decision} :
    machine.step s d = .reject ↔ Engine.step Machine.Profile.platform s d = .reject := by
  change ofEngine _ = _ ↔ _
  cases Engine.step Machine.Profile.platform s d with
  | next s' events' => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | reject => exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
  | gap _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | brokenInvariant _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem machine_step_stuck {s : KernelState} {d : Decision} :
    machine.step s d = .stuck ↔ (∃ g, Engine.step Machine.Profile.platform s d = .gap g) ∨
      ∃ what, Engine.step Machine.Profile.platform s d = .brokenInvariant what := by
  change ofEngine _ = _ ↔ _
  cases Engine.step Machine.Profile.platform s d with
  | next s' events' =>
    exact ⟨(fun h => nomatch h), (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> nomatch h)⟩
  | reject => exact ⟨(fun h => nomatch h), (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> nomatch h)⟩
  | gap g => exact ⟨(fun _ => .inl ⟨g, rfl⟩), (fun _ => rfl)⟩
  | brokenInvariant what => exact ⟨(fun _ => .inr ⟨what, rfl⟩), (fun _ => rfl)⟩

end LinuxUserProofs.VM
