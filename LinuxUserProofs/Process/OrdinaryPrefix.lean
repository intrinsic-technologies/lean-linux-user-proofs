import LinuxUserProofs.Process.SyscallPrefix
import X86Proofs.Instructions.Nop.Step

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine X86 X86.Machine X86Proofs

structure FormRule (bytes : List UInt8) (pre : KernelState → Prop) (after : KernelState → KernelState)
    (i : StepInputs) : Prop where
  step : ∀ (s : KernelState), ReadyToStepAt i.tsc i.pageFaultPresent s →
    CodeAt s.external s.RIP bytes → s.RIP.toNat + bytes.length ≤ Memory.userLimit →
    pre (attemptState s i.bits) →
    StepAt i.tsc i.pageFaultPresent (attemptState s i.bits) (after (attemptState s i.bits)) ∧
    ReadyToStepAt i.tsc i.pageFaultPresent (after (attemptState s i.bits)) ∧
    SameTasks s.external (after (attemptState s i.bits)).external

theorem FormRule.engine {bytes pre after i} (form : FormRule bytes pre after i) {s : KernelState}
    {tid : Tid} {task : Task} (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (user : task.phase = .user)
    (space : (s.external.space? task.space).isSome = true)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (code : CodeAt s.external s.RIP bytes)
    (low : s.RIP.toNat + bytes.length ≤ Memory.userLimit) (admitted : pre (attemptState s i.bits))
    (supported : Machine.refusal (Attempt.fetch s.external) s.RIP = none) :
    Engine.step Machine.Profile.platform s (.run i) = .next (after (attemptState s i.bits)) [] := by
  obtain ⟨ref, lookup, _⟩ := userExecution?_of current found user space
  obtain ⟨step, ready', same⟩ := form.step _ ready code low admitted
  exact engineStep_of_ready _ _ _ _ _ lookup ready supported step ready' same

theorem Child.ordinary (c : Child) {s : KernelState} (owns : c.At s.external)
    (parent reader input output) (i : StepInputs) (user : c.task.phase = .user)
    {bytes pre after} (rule : FormRule bytes pre after i)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (code : CodeAt s.external s.RIP bytes)
    (low : s.RIP.toNat + bytes.length ≤ Memory.userLimit)
    (supported : Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (admitted : pre (attemptState s i.bits))
    (soloPre : pre (attemptState (c.state s parent reader input output) i.bits))
    (localEffect : after (attemptState (c.state s parent reader input output) i.bits) =
      c.state (after (attemptState s i.bits)) parent reader input output) :
    let u := after (attemptState s i.bits)
    Engine.step Machine.Profile.platform s (.run i) = .next u [] ∧
      Engine.step Machine.Profile.platform (c.state s parent reader input output) (.run i) =
        .next (c.state u parent reader input output) [] := by
  intro u
  have fetch := funext (c.fetch_kernel owns parent reader input output)
  have code' := c.codeAt owns parent reader input output code
  obtain ⟨current, task, _, _, space, _⟩ := owns
  refine ⟨rule.engine current task user (by simp [space]) ready code low admitted supported, ?_⟩
  rw [← localEffect]
  have selected : (c.kernel s.external parent reader input output).task? c.tid = some c.soloTask := by
    simp [Child.task?_kernel]
  have accepted : Machine.refusal (Attempt.fetch (c.kernel s.external parent reader input output))
      s.RIP = none := by rw [fetch, supported]
  exact rule.engine (s := c.state s parent reader input output) rfl selected user
    (by change (some c.space).isSome = true; rfl) (ready_replaceKernel _ _ _ _ ready)
    code' low soloPre accepted

def nopAfter (s : KernelState) : KernelState :=
  afterStep s 1 fun t => withNextIP t (BitVec.add s.RIP 1#64)

theorem nop_rule (i : StepInputs) : FormRule [0x90] (fun _ => True) nopAfter i := by
  constructor
  intro s ready code low _
  letI : Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  have r : ReadyToStep (attemptState s i.bits) := ready.attemptState i.bits
  exact ⟨nop_step _ r code low, r.afterStep_withNextIP _ _, SameTasks.of_eq rfl⟩

theorem Child.nop (c : Child) {s : KernelState} (owns : c.At s.external)
    (parent reader input output) (i : StepInputs) (user : c.task.phase = .user)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (code : CodeAt s.external s.RIP [0x90])
    (low : s.RIP.toNat + 1 ≤ Memory.userLimit) :
    let u := nopAfter (attemptState s i.bits)
    Engine.step Machine.Profile.platform s (.run i) = .next u [] ∧
      Engine.step Machine.Profile.platform (c.state s parent reader input output) (.run i) =
        .next (c.state u parent reader input output) [] :=
  c.ordinary owns _ _ _ _ i user (nop_rule i) ready code low
    (refusal_of_codeAt_legacy0 s [] 0x90 [] (by simp)
      (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by decide) code low)
    trivial trivial rfl

end LinuxUserProofs.EngineProjection
