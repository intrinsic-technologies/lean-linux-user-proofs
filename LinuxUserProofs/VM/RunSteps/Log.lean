import Lean.Elab.Tactic.Basic

namespace LinuxUserProofs.VM.RunSteps

open Lean

def unlessLogsError {α : Type} {m : Type → Type} [Monad m] [MonadLiftT CoreM m] [MonadFinally m]
    (x : m (Option α)) : m (Option α) := do
  let log ← Core.getMessageLog
  let empty : MessageLog := { loggedKinds := log.loggedKinds }
  Core.setMessageLog empty
  try
    let r ← x
    if (← Core.getMessageLog).hasErrors then
      Core.setMessageLog empty
      return none
    return r
  finally
    Core.setMessageLog (log ++ (← Core.getMessageLog))

end LinuxUserProofs.VM.RunSteps
