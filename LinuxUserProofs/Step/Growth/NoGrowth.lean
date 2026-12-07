import LinuxUserProofs.Step.Growth
import LinuxUserProofs.Step.Growth.Delivery
import LinuxUserProofs.Step.Growth.Kill

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine

theorem repairWrite?_unmapped {kernel : KernelData} {tid : Tid} {trap : Trap} {task : Task}
    (htask : kernel.task? tid = some task)
    (hunmapped : kernel.mappingAt? task.space trap.cr2.toNat = none) :
    Attempt.repairWrite? kernel tid trap = none := by
  unfold Attempt.repairWrite?
  cases (trap.is PF_Exception && trap.faultAccess == .write) <;>
    simp [guard, htask, hunmapped]

theorem repairWrite?_afterPageFault {s fault : KernelState} {tid : Tid} {task : Task}
    {space : AddressSpace} {address : BitVec 64}
    (mappedSpace : s.external.space? task.space = some space)
    (unmapped : space.mappingAt? address.toNat = none)
    (preserved : fault.external = s.external) :
    Attempt.repairWrite? (afterPageFault fault tid task address 6).external tid
      (pageFaultTrap { fault with CR2 := address } 6) = none := by
  apply repairWrite?_unmapped (task := { task with
    phase := .trapped (pageFaultTrap { fault with CR2 := address } 6) })
  · change (fault.external.setTask tid _).task? tid = _
    simp only [task?_setTask, ↓reduceIte]
  · change (fault.external.space? task.space).bind (fun sp => sp.mappingAt? address.toNat) = none
    rw [preserved, mappedSpace, Option.bind_some]
    exact unmapped

theorem engine_unmapped_stack_no_growth {s fault : KernelState} {tid : Tid} {task : Task}
    {space : AddressSpace} {process : Process} {address : BitVec 64} {inputs : StepInputs}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (user : task.phase = .user) (mode : s.CPL = 3)
    (mappedSpace : s.external.space? task.space = some space)
    (unmapped : space.mappingAt? address.toNat = none)
    (processFound : s.external.process? task.process = some process)
    (fatal : Engine.forcedHandler process task Signal.SIGSEGV = none)
    (preserved : fault.external = s.external)
    (noGrowth : Attempt.growStack? (afterPageFault fault tid task address 6).external tid
      (pageFaultTrap { fault with CR2 := address } 6) (inputs.failingStackGrowth == some 0) = none)
    (accepted : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (afterPageFault fault tid task address 6)) :
    Engine.step Machine.Profile.platform s (.run inputs) =
      match Syscalls.runOutcome
          ((afterPageFault fault tid task address 6).external.clearUnkillable task.process) []
          (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
      | .ok result => .next { afterPageFault fault tid task address 6 with external := result.kernel }
          (.trap tid (pageFaultTrap { fault with CR2 := address } 6) :: result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop := by
  let stopped := afterPageFault fault tid task address 6
  let trap := pageFaultTrap { fault with CR2 := address } 6
  have trapped : stopped.external.task? tid = some { task with phase := .trapped trap } := by
    change (fault.external.setTask tid _).task? tid = _
    simp only [task?_setTask, ↓reduceIte]
    rfl
  have missing : stopped.external.mappingAt? task.space address.toNat = none := by
    change (fault.external.space? task.space).bind (fun sp => sp.mappingAt? address.toNat) = none
    rw [preserved, mappedSpace, Option.bind_some]
    exact unmapped
  have repair : Attempt.repairWrite? stopped.external tid trap = none :=
    repairWrite?_afterPageFault mappedSpace unmapped preserved
  obtain ⟨ref, reference, _⟩ := userExecution?_of current found user (by rw [mappedSpace]; rfl)
  obtain ⟨caller, callerFound, callerTask⟩ := taskAt?_of_task? trapped
  have attempt : Attempt.run Machine.Profile.platform s ref inputs = .trap trap stopped := by
    unfold Attempt.run
    simp only [mode, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    conv => lhs; unfold Attempt.runRestarting
    have classified := afterPageFault_classify fault tid task address 6 (preserved ▸ current)
    change Attempt.repairWrite? (afterPageFault fault tid task address 6).external tid
      (pageFaultTrap { fault with CR2 := address } 6) = none at repair
    simp only [accepted, step, classified, repair, noGrowth]
    rfl
  rw [engineStep_trap current reference attempt callerFound]
  rw [trapped_unmapped_pageFault caller (process := process)]
  · rw [callerTask]
    rfl
  · rw [callerTask]
    change fault.external.process? task.process = some process
    rwa [preserved]
  · rfl
  · rw [callerTask]
    exact missing
  · rw [callerTask]
    exact fatal

theorem engine_unmapped_stack_failure {s fault : KernelState} {tid : Tid} {task : Task}
    {space : AddressSpace} {process : Process} {address : BitVec 64} {inputs : StepInputs}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (user : task.phase = .user) (mode : s.CPL = 3)
    (mappedSpace : s.external.space? task.space = some space)
    (unmapped : space.mappingAt? address.toNat = none)
    (processFound : s.external.process? task.process = some process)
    (fatal : Engine.forcedHandler process task Signal.SIGSEGV = none)
    (preserved : fault.external = s.external) (fails : inputs.failingStackGrowth = some 0)
    (accepted : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (afterPageFault fault tid task address 6)) :
    Engine.step Machine.Profile.platform s (.run inputs) =
      match Syscalls.runOutcome
          ((afterPageFault fault tid task address 6).external.clearUnkillable task.process) []
          (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
      | .ok result => .next { afterPageFault fault tid task address 6 with external := result.kernel }
          (.trap tid (pageFaultTrap { fault with CR2 := address } 6) :: result.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop := by
  apply engine_unmapped_stack_no_growth current found user mode mappedSpace unmapped processFound
    fatal preserved _ accepted step
  rw [fails]
  exact growStack?_failed _ _ _

end LinuxUserProofs
