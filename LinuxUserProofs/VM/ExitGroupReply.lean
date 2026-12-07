import LinuxUserProofs.VM.ExitStaged

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls
variable {img : Image KernelData} {K : Knows} {L : Lifting img K}
  {k : KernelData} {t : Tid} {task : Task} {proc : LinuxUser.Process} {status : ExitStatus}

private theorem StagedFrom.advance {x : State img} {stage : ExitStep} (h : Agrees L x)
    (staged : StagedFrom x k t task proc status stage) (idle : x.machine.external.current = none) :
    ∃ mid z events, (linuxUserVM img K).step x (.schedule t) = .next mid [] ∧
      (linuxUserVM img K).step mid (.reply []) = .next z events ∧
      match nextExitStep stage with
      | some next => events = [] ∧ Agrees L z ∧ StagedFrom z k t task proc status next ∧
          z.machine.external.current = none
      | none => events = [.exit task.process (proc.groupExit.getD status)] ∧
          z.machine.external = exitGroupKernel k t task proc status := by
  obtain ⟨mid, schedule, _, kernel, atStage⟩ := staged.staged.schedule h idle
  have scheduled : Agrees L mid := h.schedule schedule
  have current : mid.machine.external.current = some t := by rw [kernel]
  have atKernel : mid.machine.external =
      { stagedKernel k t task proc status stage with current := some t } := by
    rcases staged.kernel with hk | hk
    · rw [kernel, hk]
    · rw [hk] at idle; cases idle
  have fromMid : StagedFrom mid k t task proc status stage :=
    ⟨staged.found, staged.pending, staged.quiet, .inr atKernel, atStage⟩
  have accepted : (linuxUserVM img K).step mid (.reply []) ≠ .reject := by
    rcases atStage.reply_nil scheduled current with
      ⟨_, _, _, ran, _⟩ | ⟨_, _, _, _, ran, _⟩ <;> rw [ran] <;> intro bad <;> cases bad
  rcases fromMid.every scheduled (.reply []) with reject | ⟨no, _⟩ |
    ⟨_, next, nextStage, z, ran, _, hz⟩ | ⟨_, notify, z, ran, _, _, final⟩ | ⟨_, _, no, _⟩ | ⟨_, _, no, _⟩ |
    ⟨_, no, _⟩
  · exact (accepted reject).elim
  · cases no
  · refine ⟨_, _, _, schedule, ran, ?_⟩
    rw [nextStage]
    refine ⟨rfl, scheduled.reply ran, hz, ?_⟩
    rcases atStage.reply_nil scheduled current with
      ⟨_, _, _, reply, _, update, _⟩ | ⟨_, _, _, _, reply, _⟩ <;> rw [ran] at reply
    · cases reply; rw [update]; rfl
    · cases reply
  · subst stage
    exact ⟨_, _, _, schedule, ran, rfl, final⟩
  · cases no
  · cases no
  · cases no

theorem StagedFrom.trace_exit {x : State img} (h : Agrees L x)
    (staged : StagedFrom x k t task proc status .enter) (idle : x.machine.external.current = none) :
    ∃ z, (linuxUserVM img K).trace exitStops x
        [.schedule t, .reply [], .schedule t, .reply [], .schedule t, .reply [], .schedule t, .reply []] =
        ⟨z, [.exit task.process (proc.groupExit.getD status)], .stopped⟩ ∧
      z.machine.external = exitGroupKernel k t task proc status := by
  obtain ⟨_, _, _, s1, r1, rfl, h1, entered, i1⟩ := staged.advance h idle
  obtain ⟨_, _, _, s2, r2, rfl, h2, cleaned, i2⟩ := entered.advance h1 i1
  obtain ⟨_, _, _, s3, r3, rfl, h3, released, i3⟩ := cleaned.advance h2 i2
  obtain ⟨_, z, _, s4, r4, rfl, final⟩ := released.advance h3 i3
  exact ⟨z, by simp [DecisionSemantics.trace, s1, r1, s2, r2, s3, r3, s4, r4, exitStops], final⟩

def ParentlessExitReplies (K : Knows) (x : State img) (t : Tid) (task : Task)
    (proc : LinuxUser.Process) (regs : CFG.Values Value Reg.count) : Prop :=
    let status := ExitStatus.exited (((callArguments regs).arg1.setWidth 32).setWidth 8).toNat
    let event := Event.exit task.process (proc.groupExit.getD status)
    (∃ z, (linuxUserVM img K).step x (.reply [.value t.val]) = .next z [event] ∧
      z.machine.external.task? t = none ∧ z.machine.external.process? task.process = none) ∧
    (∃ y, (linuxUserVM img K).step x (.reply [.yield]) = .next y [] ∧
      StagedFrom y x.machine.external t task proc status .enter ∧
      ∃ z, (linuxUserVM img K).trace exitStops y
        [.schedule t, .reply [], .schedule t, .reply [], .schedule t, .reply [], .schedule t, .reply []] =
        ⟨z, [event], .stopped⟩ ∧ z.machine.external.task? t = none ∧
        z.machine.external.process? task.process = none) ∧
    ∀ answers, answers ≠ [.value t.val] → answers ≠ [.yield] →
      (linuxUserVM img K).step x (.reply answers) = .reject

theorem PendingCall.exitGroup_parentless {x : State img} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (ready : ExitAlone x.machine.external t task proc) (quiet : CurrentQuiet x.machine.external)
    (number : callNumber regs = ExitGroup.number) (positive : 0 < t.val)
    (parent : proc.externalParent = none) :
    ParentlessExitReplies K x t task proc regs := by
  unfold ParentlessExitReplies
  intro status event
  obtain ⟨task', e, found, phase, hnum, hargs, _⟩ := hp.entry
  rw [ready.found] at found
  cases found
  have q := quiet.task hp.current ready.found
  have gone := (exitGroupKernel_facts _ t task proc status e ready.found phase q.signals ready.alone).2.1 t
  have removed := exitGroupKernel_process (tid := t) (status := status) phase q.signals ready.group
  rw [parent] at removed
  obtain ⟨z, ran, _, _, final⟩ := hp.reply_exitGroup h quiet number ready.found ready.group
    ready.alone positive ready.robust ready.namespaceReady ready.children ready.modeled
  refine ⟨⟨z, ran, final ▸ gone, final ▸ removed⟩, ?_⟩
  obtain ⟨y, yielded, positions, start, _⟩ := h.reply_exitGroup_staged ready hp.current phase
    q.signals q.filters (by rw [syscallNumber_eq, hnum, number]) hp.position
  rw [hargs] at start
  have staged := StagedFrom.start (status := status) ready phase q.signals start
    ⟨_, positions ▸ hp.position⟩
  obtain ⟨last, trace, final⟩ := staged.trace_exit (h.reply yielded)
    (start ▸ stagedKernel_current (.enter))
  refine ⟨⟨y, yielded, staged, last, trace, final ▸ gone, final ▸ removed⟩, ?_⟩
  intro answers otherTid otherYield
  rcases hp.reply_exitGroup_every h quiet number ready.found ready.group ready.alone positive
    ready.robust ready.namespaceReady ready.children ready.modeled answers with
    rejected | ⟨yes, _⟩ | ⟨yes, _⟩
  · exact rejected
  · exact (otherYield yes).elim
  · exact (otherTid yes).elim

end LinuxUserProofs.VM
