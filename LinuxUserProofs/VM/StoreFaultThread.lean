import LinuxUserProofs.VM.StoreFaultSite

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

structure StoreFaultThread (K : Knows) (img : Image KernelData) (tid : Tid) (u : Thread KernelData) where
  pc : BitVec 64
  form : StoreEndpoint
  task : Task
  proc : LinuxUser.Process
  site : StoreFaultSite K img tid u pc form task
  alone : StagedKillAlone u.cursor.store tid task proc
  uncommitted : proc.groupExit = none
  fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none
  noGrowth : ∀ inputs, StoreGrowthRefused u.cursor.store task form.addr inputs

namespace StoreFaultThread

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {tid : Tid} {u : Thread KernelData}

theorem retired (h : StoreFaultThread K img tid u) {x : State img}
    (ha : Agrees L x) (hr : Running x tid u) (clear : h.task.clearChildTid = 0)
    (inputs : StepInputs) :
    ∃ y, step img K x (.run inputs) =
        .next y [.trap tid (pushTrapAt h.form.addr), .exit h.task.process (.killed Signal.SIGSEGV true)] ∧
      (∀ u, y.positions u = none) ∧ (∀ u, y.machine.external.task? u = none) ∧ Agrees L y := by
  have store := (ha.running hr).1
  exact ha.run_store_fault_retired hr h.site (store ▸ h.alone) h.uncommitted h.fatal clear
    (store ▸ h.noGrowth inputs)

theorem staged (h : StoreFaultThread K img tid u) {x : State img}
    (ha : Agrees L x) (hr : Running x tid u) (clear : h.task.clearChildTid ≠ 0)
    (inputs : StepInputs) :
    let addr := h.form.addr
    let base := pushTrappedAt x.machine.external tid h.task addr
    ∃ y, step img K x (.run inputs) = .next y [.trap tid (pushTrapAt addr)] ∧
      y.positions tid = some (.kernel (.thread u)) ∧ (∀ u, u ≠ tid → y.positions u = none) ∧
      y.machine.external = killedKernel base tid h.task h.proc .enter ∧
      y.machine.external.current = none ∧ Agrees L y ∧
      ExitStaged y tid (stagedWork h.proc (.killed Signal.SIGSEGV true) .enter) ∧
      KilledFrom y base tid h.task h.proc .enter := by
  have store := (ha.running hr).1
  exact ha.run_store_fault_staged hr h.site (store ▸ h.alone) h.uncommitted h.fatal clear
    (store ▸ h.noGrowth inputs)

theorem staged_trace (h : StoreFaultThread K img tid u) {x : State img}
    (ha : Agrees L x) (hr : Running x tid u) (clear : h.task.clearChildTid ≠ 0)
    (inputs : StepInputs) :
    ∃ z, (linuxUserVM img K).run x (killedStagedDecisions inputs tid) =
        ⟨z, [.trap tid (pushTrapAt h.form.addr), .exit h.task.process (.killed Signal.SIGSEGV true)], .exhausted⟩ ∧
      (∀ u, z.positions u = none) ∧ z.machine.external =
        killedExitKernel (pushTrappedAt x.machine.external tid h.task h.form.addr) tid h.task h.proc := by
  have store := (ha.running hr).1
  exact ha.run_store_fault_staged_trace hr h.site (store ▸ h.alone) h.uncommitted h.fatal clear
    (store ▸ h.noGrowth inputs)

end StoreFaultThread
end LinuxUserProofs.VM
