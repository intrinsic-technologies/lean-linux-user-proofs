import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Step.Lock

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

theorem ForAllInputs.lockedRmw_of_addr {p q : BitVec 64} {am : AddrMode} {len : Nat}
    {L : List Reg} (h : addrRegsIn am L = true) :
    ∀ s : KernelState, s.RIP = p →
      ForAllInputs (DataLockedRmwPre p (fun s => am.addr s q) len)
        (stateOf p (entriesOf L s) s.external) →
      ForAllInputs (DataLockedRmwPre p (fun s => am.addr s q) len) s := by
  intro s hrip hs tsc pageFaultPresent
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  obtain ⟨hrmw, hlock⟩ := hs tsc pageFaultPresent
  refine ⟨DataRmwPre.of_addr h s hrip hrmw, ?_, false, profile_busLock tsc s⟩
  have hline := hlock.line
  rwa [addr_stateOf am s (fun _ => mem_of_addrRegsIn h) q] at hline

end LinuxUserProofs
