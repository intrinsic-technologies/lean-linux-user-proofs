import LinuxUser.Syscalls.Monad

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls

theorem growingStacks_run_ok {α : Type} (body : SysM α) (context after : Context) (value : α)
    (ran : body.run { context with failedGrowths := some [] } = .ok (value, after)) :
    (growingStacks body).run context =
      .ok (value, { after with failedGrowths := context.failedGrowths }) := by
  show growingStacks body context = _
  unfold growingStacks
  conv => lhs; whnf
  rw [ran]

theorem growingStacks_run_error {α : Type} (body : SysM α) (context : Context) (stop : Stop)
    (ran : body.run { context with failedGrowths := some [] } = .error stop)
    (grew : ∀ space start count remaining, stop ≠ .input (.grewStack space start count remaining)) :
    (growingStacks body).run context = .error stop := by
  show growingStacks body context = _
  unfold growingStacks
  conv => lhs; whnf
  rw [ran]
  split
  · next space start count remaining same =>
    cases same
    exact absurd rfl (grew space start count remaining)
  · next same => cases same
  · next same => cases same; rfl

end LinuxUserProofs.VM
