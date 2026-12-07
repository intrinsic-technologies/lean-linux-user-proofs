import LinuxUser.Syscalls

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls

variable {α : Type}

@[simp] theorem Recorded.toOption_ofOption (value : Option α) :
    (Recorded.ofOption value).toOption = value := rfl

@[simp] theorem Recorded.toOption_known (value : α) : (Recorded.known value).toOption = some value :=
  rfl

@[simp] theorem Recorded.toOption_unknown : (Recorded.unknown : Recorded α).toOption = none := rfl

@[simp] theorem Recorded.requireExcept_known (value : α) (fact : MissingFact) :
    (Recorded.known value).requireExcept fact = .ok value := rfl

@[simp] theorem Recorded.requireExcept_ofOption_some (value : α) (fact : MissingFact) :
    (Recorded.ofOption (some value)).requireExcept fact = .ok value := rfl

@[simp] theorem Recorded.requireExcept_ofOption_none (fact : MissingFact) :
    (Recorded.ofOption (none : Option α)).requireExcept fact = .error fact := rfl

theorem Recorded.requireExcept_of_toOption {recorded : Recorded α} {value : α}
    (known : recorded.toOption = some value) (fact : MissingFact) :
    recorded.requireExcept fact = .ok value := by
  cases recorded
  rename_i stored
  cases stored with
  | none => cases known
  | some stored => cases known; rfl

theorem Recorded.require_run_of_toOption {recorded : Recorded α} {value : α}
    (known : recorded.toOption = some value) (fact : MissingFact) (context : Context) :
    (recorded.require fact) context = .ok (value, context) := by
  simp only [Recorded.require, Recorded.requireExcept_of_toOption known fact, liftRequire]
  rfl

@[simp] theorem Recorded.requireHolds_known_true (fact : MissingFact) :
    (Recorded.known true).requireHolds fact = (pure () : SysM Unit) := rfl

instance (pid : ProcessId) (nested : Recorded Bool) :
    Decidable (pid.requireNotGlobalInit nested = .ok ()) :=
  match pid.requireNotGlobalInit nested with
  | .ok () => isTrue rfl
  | .error _ => isFalse nofun

end LinuxUserProofs.VM
