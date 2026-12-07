import LinuxUser.Engine

namespace LinuxUserProofs.VM

open LinuxUser

theorem run_externalPipeEnd (k : KernelData) (answers : List Syscalls.Answer) (id : PipeId)
    (cpu : Syscalls.CpuInfo) :
    Syscalls.run k answers (Syscalls.externalPipeEnd id) cpu = .error (.input .invalid) ∨
      Syscalls.run k answers (Syscalls.externalPipeEnd id) cpu =
        .error (.environment Syscalls.Pipe.unmodeledExternalEvent) := by
  unfold Syscalls.run Syscalls.runOutcome Syscalls.externalPipeEnd Syscalls.Pipe.deliverExternal
  cases h : k.pipe? id with
  | none => exact .inl (by simp [h, StateT.run, bind, StateT.bind, Functor.map, StateT.map, get, getThe,
      MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, Except.bind] <;> rfl)
  | some pipe =>
    by_cases z : pipe.externalReaders = 0
    · exact .inl (by simp [h, z, StateT.run, bind, StateT.bind, Functor.map, StateT.map, get, getThe,
        MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure,
        Except.bind] <;> rfl)
    · exact .inr (by simp [h, z, StateT.run, bind, StateT.bind, Functor.map, StateT.map, get, getThe,
        MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure,
        Except.bind] <;> rfl)

theorem engine_externalPipeEnd (p : Machine.Platform) (s : KernelState) (id : PipeId) :
    Engine.step p s (.externalPipeEnd id) = .reject ∨
      Engine.step p s (.externalPipeEnd id) = .gap (.environment Syscalls.Pipe.unmodeledExternalEvent) := by
  unfold Engine.step
  by_cases c : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp only [c, ↓reduceIte]
    simp
  · simp only [c, Bool.false_eq_true, ↓reduceIte]
    rcases run_externalPipeEnd s.external [] id (Engine.cpuInfo p) with e | e <;> simp [e, Step.Result.ofStop]

theorem engine_externalPipeEnd_ne_next {p : Machine.Platform} {s u : KernelState} {id : PipeId}
    {events : List Event} : Engine.step p s (.externalPipeEnd id) ≠ .next u events := by
  intro h
  rcases engine_externalPipeEnd p s id with e | e <;> rw [e] at h <;> cases h

def NoOutsideReaders (k : KernelData) : Prop :=
  ∀ id pipe, k.pipe? id = some pipe → pipe.externalReaders = 0

theorem engine_externalPipeEnd_reject {p : Machine.Platform} {s : KernelState} (id : PipeId)
    (h : NoOutsideReaders s.external) : Engine.step p s (.externalPipeEnd id) = .reject := by
  unfold Engine.step
  by_cases c : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp only [c, ↓reduceIte]
  · simp only [c, Bool.false_eq_true, ↓reduceIte]
    have : Syscalls.run s.external [] (Syscalls.externalPipeEnd id) (Engine.cpuInfo p) =
        .error (.input .invalid) := by
      unfold Syscalls.run Syscalls.runOutcome Syscalls.externalPipeEnd Syscalls.Pipe.deliverExternal
      cases hp : s.external.pipe? id with
      | none => simp [hp, StateT.run, bind, StateT.bind, Functor.map, StateT.map, get, getThe,
          MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, Except.bind] <;> rfl
      | some pipe =>
        simp [hp, h id pipe hp, StateT.run, bind, StateT.bind, Functor.map, StateT.map, get, getThe,
          MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure,
          Except.bind] <;> rfl
    simp [this, Step.Result.ofStop]

end LinuxUserProofs.VM
