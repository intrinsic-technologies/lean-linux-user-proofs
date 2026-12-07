import LinuxUserProofs.Step.Engine

namespace LinuxUserProofs

open LinuxUser LinuxUser.Machine

private theorem afterExec_handlers (signals : List Nat) (ignored : BitVec 64)
    (actions : Std.TreeMap Nat Signal.Action compare)
    (h : ∀ signal, (actions.getD signal {}).handler = Signal.SIG_DFL ∨
      (actions.getD signal {}).handler = Signal.SIG_IGN) :
    ∀ signal, ((signals.foldl (fun actions signal =>
      if !Signal.unblockable signal && Signal.member ignored signal
      then actions.insert signal {handler := Signal.SIG_IGN} else actions) actions).getD signal {}).handler = Signal.SIG_DFL ∨
      ((signals.foldl (fun actions signal =>
      if !Signal.unblockable signal && Signal.member ignored signal
      then actions.insert signal {handler := Signal.SIG_IGN} else actions) actions).getD signal {}).handler = Signal.SIG_IGN := by
  induction signals generalizing actions with
  | nil => exact h
  | cons first rest ih =>
    simp only [List.foldl_cons]
    split
    · apply ih
      intro signal
      rw [Std.TreeMap.getD_insert]
      split
      · exact Or.inr rfl
      · exact h signal
    · exact ih actions h

theorem forcedHandler_of_disposition {process : LinuxUser.Process} {task : Task} {signal : Nat}
    (h : (process.action signal).handler = Signal.SIG_DFL ∨
      (process.action signal).handler = Signal.SIG_IGN) :
    Engine.forcedHandler process task signal = none := by
  rcases h with h | h <;> simp [Engine.forcedHandler, h]

theorem forcedHandler_afterExec (limits : ResourceLimits) (ignored : BitVec 64)
    (parent : Option ExternalParent) (task : Task) (signal : Nat) :
    Engine.forcedHandler {Process.afterExec limits ignored with externalParent := parent} task
      signal = none := by
  have h := afterExec_handlers (List.range' 1 Signal.NSIG) ignored {} (by
    intro signal
    exact Or.inl rfl) signal
  change (Process.action {Process.afterExec limits ignored with externalParent := parent}
      signal).handler = Signal.SIG_DFL ∨
    (Process.action {Process.afterExec limits ignored with externalParent := parent}
      signal).handler = Signal.SIG_IGN at h
  exact forcedHandler_of_disposition h

theorem trapped_kill {s : KernelState} {tid : Tid} (ref : KernelData.TaskAt s.external tid)
    {trap : Trap} {process : Process} {signal : Nat}
    (hprocess : s.external.process? ref.task.process = some process)
    (hgap : Signal.pastEndGap s.external ref.task trap = false)
    (hpast : Signal.pastEndFault s.external ref.task trap = false)
    (hsignal : Signal.trapSignal trap s = some signal)
    (hfatal : Engine.forcedHandler process ref.task signal = none)
    (p : Machine.Platform) (failing : List Nat) :
    Engine.trapped p s ref trap failing =
      match Syscalls.runOutcome (s.external.clearUnkillable ref.task.process) []
          (Syscalls.Exit.fatal ref.task.process (.killed signal true)) with
      | .ok result => .next { s with external := result.kernel } (.trap tid trap :: result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop := by
  simp only [Engine.trapped, Id.run, hprocess, hgap, hpast, hsignal, hfatal, Bool.false_eq_true,
    ↓reduceIte]
  rfl

theorem trapped_unmapped_pageFault {s : KernelState} {tid : Tid}
    (ref : KernelData.TaskAt s.external tid) {trap : Trap} {process : Process}
    (hprocess : s.external.process? ref.task.process = some process)
    (hvector : trap.vector = 14)
    (hunmapped : s.external.mappingAt? ref.task.space trap.cr2.toNat = none)
    (hfatal : Engine.forcedHandler process ref.task Signal.SIGSEGV = none)
    (p : Machine.Platform) (failing : List Nat) :
    Engine.trapped p s ref trap failing =
      match Syscalls.runOutcome (s.external.clearUnkillable ref.task.process) []
          (Syscalls.Exit.fatal ref.task.process (.killed Signal.SIGSEGV true)) with
      | .ok result => .next { s with external := result.kernel } (.trap tid trap :: result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop := by
  apply trapped_kill ref hprocess _ _ _ hfatal
  · simp [Signal.pastEndGap, Signal.pastEndFault, hunmapped]
  · simp [Signal.pastEndFault, hunmapped]
  · simp only [Signal.trapSignal, Trap.is, hvector]
    rfl

theorem trapped_no_process {s : KernelState} {tid : Tid} (ref : KernelData.TaskAt s.external tid)
    (missing : s.external.process? ref.task.process = none) (trap : Trap) (failing : List Nat) :
    Engine.trapped p s ref trap failing = .reject := by
  simp [Engine.trapped, missing]

theorem engineStep_trap {s after : KernelState} {tid : Tid} {inputs : StepInputs}
    {trap : Trap} {p : Machine.Platform}
    {task : KernelData.UserExecution s.external tid}
    {caller : KernelData.TaskAt after.external tid}
    (hcurrent : s.external.current = some tid)
    (htask : s.external.userExecution? tid = some task)
    (hattempt : Attempt.run p s task inputs = .trap trap after)
    (hcaller : after.external.taskAt? tid = some caller) :
    Engine.step p s (.run inputs) =
      Engine.trapped p after caller trap inputs.failingFrameGrowths := by
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, htask, hattempt, hcaller]

def EventsAfter (r : Step.Result) (events : List Event) : Prop :=
  ∀ u evs, r = .next u evs → events <+: evs

theorem writeFrame_events {p : Machine.Platform} {s : KernelState} {t : Tid} {signal : Nat}
    {action : Signal.Action} {info : Signal.Info} {events : List Event}
    {growths g : Signal.Frame.Growths} {r : Step.Result}
    (h : Engine.writeFrame p s t signal action info events growths = .ok (r, g)) :
    EventsAfter r events := by
  intro u evs hr
  subst hr
  unfold Engine.writeFrame at h
  split at h
  · cases h
  · split at h
    · rename_i stop _
      cases stop <;> cases h
    · split at h
      · cases h
      · cases h
      · cases h; exact List.prefix_refl _

theorem EventsAfter.onUserReturn {r : Step.Result} {events : List Event}
    (h : EventsAfter r events) (t : Tid) : EventsAfter (Rseq.onUserReturn t r) events := by
  intro u evs next
  cases r with
  | next s es =>
    simp only [Rseq.onUserReturn] at next
    split at next
    · rename_i stop _
      cases stop <;> cases next
    · cases next; exact h _ _ rfl
  | _ => cases next

theorem fatal_events (s : KernelState) (kernel : KernelData) (pid : ProcessId) (status : ExitStatus)
    (events : List Event) :
    EventsAfter (match Syscalls.runOutcome kernel [] (Syscalls.Exit.fatal pid status) with
      | .ok result => .next { s with external := result.kernel } (events ++ result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop) events := by
  intro u evs hr
  split at hr
  · cases hr
    exact List.prefix_append _ _
  · rename_i stop _
    cases stop <;> cases hr

theorem finished_events (s : KernelState) (events : List Event)
    (interrupted : Option (BitVec 64 × Syscalls.Errno)) :
    EventsAfter (match interrupted with
      | some (number, code) => .next (Engine.settleInterrupted s number code none) events
      | none => .next s events) events := by
  intro u evs hr
  split at hr <;> cases hr <;> exact List.prefix_refl _

theorem enterHandlerGrowing_events (p : Machine.Platform) (s : KernelState) (t : Tid)
    (signal : Nat) (action : Signal.Action) (info : Signal.Info) (events : List Event)
    (growths : Signal.Frame.Growths) :
    EventsAfter (Engine.enterHandlerGrowing p s t signal action info events growths).1 events := by
  intro u evs hr
  unfold Engine.enterHandlerGrowing at hr
  split at hr
  · rename_i entered hw
    exact writeFrame_events (r := entered.1) (g := entered.2) (by rw [hw]) u evs hr
  · simp only at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · split at hr
        · cases hr
          exact List.prefix_refl _
        · split at hr
          · exact fatal_events _ _ _ _ _ u evs hr
          · split at hr
            · rename_i entered hw
              exact writeFrame_events (r := entered.1) (g := entered.2) (by rw [hw]) u evs hr
            · exact fatal_events _ _ _ _ _ u evs hr

theorem deliverSignalsUpTo_events (p : Machine.Platform) (fuel : Nat) (s : KernelState) (t : Tid)
    (events : List Event) (interrupted : Option (BitVec 64 × Syscalls.Errno))
    (growths : Signal.Frame.Growths) :
    EventsAfter (Engine.deliverSignalsUpTo p fuel s t events interrupted growths) events := by
  induction fuel generalizing s events interrupted growths with
  | zero =>
    intro u evs hr
    unfold Engine.deliverSignalsUpTo at hr
    exact finished_events _ _ _ u evs hr
  | succ fuel ih =>
    intro u evs hr
    unfold Engine.deliverSignalsUpTo at hr
    cases hT : s.external.task? t with
    | none =>
      simp only [hT] at hr
      exact finished_events _ _ _ u evs hr
    | some task =>
      simp only [hT] at hr
      cases hN : (task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task)) with
      | none =>
        simp only [hN] at hr
        exact finished_events _ _ _ u evs hr
      | some info =>
        simp only [hN] at hr
        cases hP : s.external.process? task.process with
        | none =>
          simp only [hP] at hr
          cases hr
        | some process =>
          simp only [hP] at hr
          split at hr
          · exact ih _ _ _ _ u evs hr
          · split at hr
            · split at hr
              · rename_i entered evs' growths' hw
                exact (enterHandlerGrowing_events p _ t _ _ _ events _ entered evs'
                  (by rw [hw])).trans (ih _ _ _ _ u evs hr)
              · rename_i hnot _
                exact absurd hr (hnot u evs)
            · split at hr
              all_goals
                split at hr
                · exact ih _ _ _ _ u evs hr
                · split at hr
                  · exact fatal_events _ _ _ _ _ u evs hr
                  · cases hr
                  · cases hr

theorem trapped_events (p : Machine.Platform) (s : KernelState) {t : Tid}
    (ref : KernelData.TaskAt s.external t) (trap : Trap) (failing : List Nat) :
    EventsAfter (Engine.trapped p s ref trap failing) [.trap t trap] := by
  have deliver : ∀ (s' : KernelState) (events : List Event) (growths : Signal.Frame.Growths),
      EventsAfter (Engine.deliverSignals p s' t events none growths) events := by
    intro s' events growths
    unfold Engine.deliverSignals
    apply EventsAfter.onUserReturn
    intro u evs hr
    split at hr
    · split at hr
      · exact deliverSignalsUpTo_events p _ _ t _ _ _ u evs hr
      · exact finished_events s' events none u evs hr
    · exact finished_events s' events none u evs hr
  unfold Engine.trapped
  simp only [Id.run]
  split
  · by_cases hgap : Signal.pastEndGap s.external ref.task trap = true
    · simp only [hgap, ↓reduceIte]
      intro u evs hr; cases hr
    · simp only [hgap, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · split
          · change EventsAfter (match Engine.enterHandlerGrowing _ _ _ _ _ _ _ _ with
              | (.next entered events, growths) =>
                Engine.deliverSignals p entered t events none growths
              | (result, _) => result) _
            split
            · rename_i entered evs' growths' hw
              intro u evs hr
              exact (enterHandlerGrowing_events p _ t _ _ _ [.trap t trap] _ entered evs'
                (by rw [hw])).trans (deliver _ _ _ u evs hr)
            · rename_i hnot _
              intro u evs hr
              exact absurd hr (hnot u evs)
          · intro u evs hr; cases hr
        · intro u evs hr
          exact fatal_events _ _ _ _ _ u evs hr
      · intro u evs hr; cases hr
  · intro u evs hr; cases hr

theorem trapped_ne_next_nil (p : Machine.Platform) (s : KernelState) {t : Tid}
    (ref : KernelData.TaskAt s.external t) (trap : Trap) (failing : List Nat) (u : KernelState) :
    Engine.trapped p s ref trap failing ≠ .next u [] := fun h =>
  nomatch List.eq_nil_of_prefix_nil (trapped_events p s ref trap failing u [] h)

end LinuxUserProofs
