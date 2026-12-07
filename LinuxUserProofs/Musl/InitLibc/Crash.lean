import LinuxUserProofs.Musl.InitLibc
import LinuxUserProofs.VM.KillStaged

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM

theorem initLibc_secure_exit_trace {img : Image KernelData} {s : InitLibcSyms} {c : InitLibcCall}
    {args m tid th rs K} {L : Lifting img K} {x : State img}
    (entry : (initLibcSpec img s).pre c args m) (fatal : (initLibcSpec img s).exit c tid th rs)
    (agree : Agrees L x) (running : Running x tid th) :
    ∃ task, x.machine.external.task? tid = some task ∧ ∀ inputs : StepInputs,
      ∃ z, (linuxUserVM img K).run x (killedStagedDecisions inputs tid) =
        ⟨z, [.trap tid (Hlt.gpTrap x.machine 0), .exit task.process (.killed Signal.SIGSEGV true)],
          .exhausted⟩ ∧ ∀ t, z.positions t = none := by
  obtain ⟨halt, secure, _⟩ := fatal
  obtain ⟨v, k, r, pc, task, proc, step, atPc, hlt, alone, fresh, handler, t, found, clear⟩ := halt
  have same : t = task := Option.some.inj (found.symm.trans alone.found)
  subst t
  have nonzero := (entry.2.2.secure secure).lock
  have store := (agree.running running).1
  rw [store] at alone
  refine ⟨task, alone.found, fun inputs => ?_⟩
  obtain ⟨z, run, retired, _⟩ := (VM.Agrees.run_trap_staged_vm agree running alone.found
    step atPc hlt alone fresh handler (clear ▸ nonzero) inputs).2
  exact ⟨z, run, retired⟩

end LinuxUserProofs.Musl
