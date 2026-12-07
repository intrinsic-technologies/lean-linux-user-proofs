import LinuxUserProofs.Process.EngineProjection
import LinuxUserProofs.Instructions.Syscall

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine X86Proofs X86 X86.Machine

def Child.state (c : Child) (s : KernelState) (parent : ProcessId) (reader : OpenFileId)
    (input output : PipeId) : KernelState :=
  {s with external := c.kernel s.external parent reader input output}

theorem Child.codeAt (c : Child) {s : KernelState} (owns : c.At s.external)
    (parent reader input output) {address : BitVec 64} {bytes : List UInt8}
    (image : CodeAt s.external address bytes) :
    CodeAt (c.kernel s.external parent reader input output) address bytes := by
  intro i hi
  have atByte := image i hi
  simp only [CodeByte, Memory.space, c.currentSpace_kernel, c.jointSpace owns] at *
  exact atByte

theorem ready_replaceKernel (s : KernelState) (k : KernelData) (tsc pf)
    (ready : ReadyToStepAt tsc pf s) : ReadyToStepAt tsc pf {s with external := k} := by
  letI : Bindings := LinuxUserProofs.Platform.Profile.bindings tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := LinuxUserProofs.memoryModel tsc pf
  have r : ReadyToStep s := ready
  exact r.of_fixedPart_model rfl (userModeReady_of_fixedPart r.model rfl)

theorem Child.syscall (c : Child) {s : KernelState} (owns : c.At s.external)
    (parent reader input output) (i : StepInputs) (user : c.task.phase = .user)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (lstar : s.IA32_LSTAR = syscallEntry)
    (sce : s.IA32_EFER.SCE = 1) (image : CodeAt s.external s.RIP [0x0f, 0x05])
    (low : s.RIP.toNat + 2 ≤ Memory.userLimit) :
    let solo := c.state s parent reader input output
    let j := Syscall.pending s c.tid c.task i.bits
    let u := Syscall.pending solo c.tid c.soloTask i.bits
    Engine.step Profile.platform s (.run i) = .next j [] ∧
      Engine.step Profile.platform solo (.run i) = .next u [] ∧
      ThreadContext.capture j = ThreadContext.capture u ∧
      (j.external.task? c.tid).map Task.phase = (u.external.task? c.tid).map Task.phase := by
  intro solo j u
  have code := c.codeAt owns parent reader input output image
  obtain ⟨current, task, _, _, space, _⟩ := owns
  have selected : solo.external.task? c.tid = some c.soloTask := by
    simp [solo, Child.state, Child.task?_kernel]
  refine ⟨Syscall.engineStep_syscall _ _ _ _ current task user (by simp [space]) ready lstar sce image low,
    Syscall.engineStep_syscall solo _ _ i rfl selected user (by change (some c.space).isSome = true; rfl)
      (ready_replaceKernel _ _ _ _ ready) lstar sce code low,
    rfl, ?_⟩
  simp [j, u, Syscall.pending, task?_setTask]
  rfl

end LinuxUserProofs.EngineProjection
