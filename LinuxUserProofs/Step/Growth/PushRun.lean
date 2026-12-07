import LinuxUserProofs.Step.Growth.Retry
import LinuxUserProofs.Step.Growth.NoGrowth
import LinuxUserProofs.VM.StackGrowth

namespace LinuxUserProofs

open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

set_option backward.isDefEq.lazyWhnfCore false

def pushTrap (s : KernelState) : Trap := pageFaultTrap { s with CR2 := pushAddr s } 6

abbrev pushFault (s : KernelState) (length : Nat) (t : Tid) (task : Task) (bits : List Bool) :
    KernelState :=
  afterPageFault (pushFaultState (attemptState s bits) length) t task (pushAddr s) 6

theorem pushFault_external (s : KernelState) (length : Nat) (t : Tid) (task : Task)
    (bits : List Bool) :
    (pushFault s length t task bits).external =
      s.external.setTask t { task with phase := .trapped (pushTrap s) } := rfl

def pushGrown (s : KernelState) (t : Tid) (task : Task) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) : KernelData :=
  (StackGrowth.grow (s.external.setTask t { task with phase := .trapped (pushTrap s) }) task.space
    start count permissions kind).modifyTask t fun task => { task with phase := .user }

abbrev pushRetryBits (length : Nat) (bits : List Bool) : List Bool :=
  bits.drop (464 * (length + 1) + 336)

theorem pushGrown_current (s : KernelState) (t : Tid) (task : Task) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (pushGrown s t task start count permissions kind).current = s.external.current :=
  (VM.stackGrowth_sameTasks _ task.space start count permissions kind).current

theorem pushGrown_task? (s : KernelState) (t : Tid) (task : Task) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (t' : Tid) :
    (pushGrown s t task start count permissions kind).task? t' =
      if t = t' then some { task with phase := .user } else s.external.task? t' := by
  unfold pushGrown
  rw [task?_modifyTask]
  have htasks := (VM.stackGrowth_sameTasks (s.external.setTask t
    { task with phase := .trapped (pushTrap s) }) task.space start count permissions kind).tasks
  have hlook : ∀ t'', (StackGrowth.grow (s.external.setTask t
      { task with phase := .trapped (pushTrap s) }) task.space start count permissions
        kind).task? t''
        = (s.external.setTask t { task with phase := .trapped (pushTrap s) }).task? t'' := by
    intro t''
    unfold KernelData.task?
    rw [htasks]
  rw [hlook, hlook, task?_setTask, task?_setTask]
  split <;> simp_all

theorem growStack?_push (s : KernelState) (length : Nat) (t : Tid) (task : Task)
    (bits : List Bool) {start count : Nat} {permissions : AddressSpace.Permissions}
    {kind : AddressSpace.BackingKind}
    (hgrows : StackGrowth.outcome s.external task.space ((s.external.limits? task).getD {})
      (pushAddr s).toNat = .grows start count permissions kind) :
    Attempt.growStack? (pushFault s length t task bits).external t (pushTrap s) false =
      some (pushGrown s t task start count permissions kind) := by
  have ht : (pushFault s length t task bits).external.task? t =
      some { task with phase := .trapped (pushTrap s) } := by
    rw [pushFault_external, task?_setTask]
    simp
  exact growStack?_of_grows (task := { task with phase := .trapped (pushTrap s) }) rfl ht hgrows

theorem growStack?_push_refused (s : KernelState) (length : Nat) (t : Tid) (task : Task)
    (bits : List Bool)
    (hrefused : ∀ start count permissions kind, StackGrowth.outcome s.external task.space
      ((s.external.limits? task).getD {}) (pushAddr s).toNat ≠ .grows start count permissions kind)
    (fails : Bool) :
    Attempt.growStack? (pushFault s length t task bits).external t (pushTrap s) fails = none := by
  have ht : (pushFault s length t task bits).external.task? t =
      some { task with phase := .trapped (pushTrap s) } := by
    rw [pushFault_external, task?_setTask]
    simp
  cases hg : Attempt.growStack? (pushFault s length t task bits).external t (pushTrap s) fails with
  | none => rfl
  | some k =>
    obtain ⟨-, -, task', start, count, permissions, kind, htask', hout, -⟩ := growStack?_eq_some hg
    rw [ht] at htask'
    cases htask'
    exact absurd hout (hrefused start count permissions kind)

theorem run_unmapped_stops (s : KernelState) (t : Tid) (task : Task)
    (ref : KernelData.UserExecution s.external t) (inputs : StepInputs)
    (fault : KernelState) (addr : BitVec 64) {space : AddressSpace}
    (current : fault.external.current = some t) (cpl : s.CPL = 3)
    (accepted : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (afterPageFault fault t task addr 6))
    (mapped : fault.external.space? task.space = some space)
    (unmapped : space.mappingAt? addr.toNat = none)
    (grow : Attempt.growStack? (afterPageFault fault t task addr 6).external t
      (pageFaultTrap {fault with CR2 := addr} 6) (inputs.failingStackGrowth == some 0) = none) :
    Attempt.run Machine.Profile.platform s ref inputs =
      .trap (pageFaultTrap {fault with CR2 := addr} 6) (afterPageFault fault t task addr 6) := by
  unfold Attempt.run
  simp only [cpl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact runRestarting_unrepaired _ t _ _ _ _ _ s _ _ _ accepted step
    (afterPageFault_classify _ t task addr 6 current)
    (repairWrite?_afterPageFault mapped unmapped rfl) grow

theorem run_push_stops (s : KernelState) (length : Nat) (t : Tid) (task : Task)
    (ref : KernelData.UserExecution s.external t) (inputs : StepInputs) {space : AddressSpace}
    (hcurrent : s.external.current = some t) (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hfault : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (pushFault s length t task inputs.bits))
    (hspace : s.external.space? task.space = some space)
    (hunmapped : space.mappingAt? (pushAddr s).toNat = none)
    (hgrow : Attempt.growStack? (pushFault s length t task inputs.bits).external t (pushTrap s)
      (inputs.failingStackGrowth == some 0) = none) :
    Attempt.run Machine.Profile.platform s ref inputs =
      .trap (pushTrap s) (pushFault s length t task inputs.bits) :=
  run_unmapped_stops s t task ref inputs (pushFaultState (attemptState s inputs.bits) length) (pushAddr s)
    hcurrent hcpl hrefusal hfault hspace hunmapped hgrow

theorem engineStep_push_failed (s : KernelState) (length : Nat) (t : Tid) (task : Task)
    (inputs : StepInputs) {space : AddressSpace} (hcurrent : s.external.current = some t)
    (htask : s.external.task? t = some task) (huser : task.phase = .user) (hcpl : s.CPL = 3)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hfault : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits)
      (pushFault s length t task inputs.bits))
    (hspace : s.external.space? task.space = some space)
    (hunmapped : space.mappingAt? (pushAddr s).toNat = none)
    (hfails : inputs.failingStackGrowth = some 0) (u : KernelState) :
    Engine.step Machine.Profile.platform s (.run inputs) ≠ .next u [] := by
  obtain ⟨ref, href, -⟩ := userExecution?_of hcurrent htask huser (by rw [hspace]; rfl)
  have hstops := run_push_stops s length t task ref inputs hcurrent hcpl hrefusal hfault hspace
    hunmapped (by rw [hfails]; exact growStack?_failed _ _ _)
  have htrapped : (pushFault s length t task inputs.bits).external.task? t =
      some { task with phase := .trapped (pushTrap s) } := by
    rw [pushFault_external, task?_setTask]
    simp
  obtain ⟨caller, hcaller, -⟩ := taskAt?_of_task? htrapped
  rw [engineStep_trap hcurrent href hstops hcaller]
  exact trapped_ne_next_nil _ _ _ _ _ u

end LinuxUserProofs
