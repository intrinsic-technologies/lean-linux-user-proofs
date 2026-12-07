import LinuxUser.Engine

namespace LinuxUserProofs

open LinuxUser

theorem engine_externalPipeEnd_ne_next {p : Machine.Platform} {s t : KernelState}
    {id : PipeId} {events : List Event} :
    Engine.step p s (.externalPipeEnd id) ≠ .next t events := by
  intro next
  by_cases idle : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp [Engine.step, idle] at next
  · simp only [Engine.step, idle] at next
    unfold Syscalls.run Syscalls.runOutcome Syscalls.externalPipeEnd Syscalls.Pipe.deliverExternal
      at next
    cases found : s.external.pipe? id with
    | none => simp [StateT.run_bind, StateT.run_get, found, Step.Result.ofStop] at next <;> cases next
    | some pipe =>
      by_cases readers : pipe.externalReaders = 0 <;>
        simp [StateT.run_bind, StateT.run_get, found, readers, Step.Result.ofStop] at next <;> cases next

end LinuxUserProofs
