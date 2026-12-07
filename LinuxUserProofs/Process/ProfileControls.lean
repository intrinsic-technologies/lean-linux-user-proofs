import LinuxUserProofs.Process.ProfileInstall
import LinuxUserProofs.Step.Engine

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine LinuxUserProofs.Generated LinuxUserProofs.TwoProcessFrame

def GeneratedControlFrame (template : ThreadContext) : Prop :=
  ∀ (tsc : BitVec 64) (present : Bool) (before after : KernelState) (bits : List Bool),
    ReadyToStepAt tsc present before →
    HostControls template before (Machine.initialState Machine.Profile.platform {}) →
    letI : X86.Machine.Bindings := attemptBindings Machine.Profile.platform tsc
    X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
      some (.next after) → HostControls template after before

theorem hostControls_no_event {template p s}
    (boot : HostControls template s (Machine.initialState p {})) : s.Current_Event = .No_Event :=
  congrArg (fun cpu : X86.State Unit => cpu.Current_Event) boot

theorem hostControls_install (template saved : ThreadContext) (s : KernelState) (k : KernelData) :
    HostControls template {saved.installUser s with external := k} s := rfl

theorem hostControls_switch {s u : KernelState} {fromTid toTid outgoing incoming saved events}
    (switch : UserSwitch s u fromTid toTid outgoing incoming saved events) (template : ThreadContext) :
    HostControls template u s :=
  (congrArg (fun m : KernelState => norm (attemptState (template.installUser m) [])) switch.installed).trans
    (hostControls_install template saved s u.external)

theorem hostControls_resumeSyscall (template : ThreadContext) (s : KernelState) {t}
    (call : KernelData.PendingSyscall s.external t) (saved : ThreadContext) :
    HostControls template (Engine.resumeSyscall s call saved) s := rfl

theorem hostControls_load {p program input launch choice tid s}
    (load : Loader.load p program input launch choice tid = .ok s) (template : ThreadContext) :
    HostControls template s (Machine.initialState p {}) := by
  unfold Loader.load at load
  split at load
  · contradiction
  · dsimp only at load
    split at load
    · contradiction
    · split at load
      · contradiction
      · split at load
        · contradiction
        · split at load
          · contradiction
          · obtain rfl := Except.ok.inj load
            rfl

end LinuxUserProofs.EngineProjection
