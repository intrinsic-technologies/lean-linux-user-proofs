import LinuxUserProofs.Lift.Engine
import X86Proofs.Lift.Seg

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

theorem engine_runsEffect_segLoad_of_facts {code blockCode : CodeMap} {p : BitVec 64}
    {ib : List UInt8} {seg : SegReg} {addr : KernelState → BitVec 64} {len : Nat}
    {e : KernelState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    (facts : InstrFacts p (ForAllInputs (DataLoadPre p (fun s => segBase (seg.read s) + addr s)
      len)) e R F cs)
    (heffect : ∀ tsc pageFaultPresent, StepEffectAt tsc pageFaultPresent
      (ForAllInputs (DataSegLoadPre p seg addr len)) (codeRange p ib) e)
    (hexact : ∀ tsc pageFaultPresent, StepExactAt tsc pageFaultPresent
      (ForAllInputs (DataSegLoadPre p seg addr len)) (codeRange p ib) e)
    (hfree : refusalFree ib = true) (hplain : notRepString ib = true)
    (hshort : ib.length < 2 ^ 32) :
    engineMachine.RunsEffect code blockCode p ib (Reg.operands R F)
      (ForAllInputs (DataLoadPre p (fun s => segBase (seg.read s) + addr s) len)) e :=
  engine_runsEffect
    (fun s bits hrip hready h tsc pageFaultPresent => by
      letI : Bindings := Profile.bindings tsc
      letI : Translate_Linear_To_Physical.Semantics KernelData :=
        ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
      letI := memoryModel tsc pageFaultPresent
      letI := dataModel tsc pageFaultPresent
      exact ⟨facts.pre (attemptState s bits) hrip (by rw [entriesOf_attemptState]; exact h) tsc
        pageFaultPresent, hready.segReady seg⟩)
    (fun s bits => by
      rw [facts.reads (attemptState s bits), facts.reads s, entriesOf_attemptState])
    heffect hexact hfree hplain hshort

theorem engine_runsEffect_segStore_of_facts {code blockCode : CodeMap} {p : BitVec 64}
    {ib : List UInt8} {seg : SegReg} {addr : KernelState → BitVec 64} {len : Nat}
    {e : KernelState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    (facts : InstrFacts p (ForAllInputs (DataStorePre p (fun s => segBase (seg.read s) + addr s)
      len)) e R F cs)
    (heffect : ∀ tsc pageFaultPresent, StepEffectAt tsc pageFaultPresent
      (ForAllInputs (DataSegStorePre p seg addr len)) (codeRange p ib) e)
    (hexact : ∀ tsc pageFaultPresent, StepExactAt tsc pageFaultPresent
      (ForAllInputs (DataSegStorePre p seg addr len)) (codeRange p ib) e)
    (hfree : refusalFree ib = true) (hplain : notRepString ib = true)
    (hshort : ib.length < 2 ^ 32) :
    engineMachine.RunsEffect code blockCode p ib (Reg.operands R F)
      (ForAllInputs (DataStorePre p (fun s => segBase (seg.read s) + addr s) len)) e :=
  engine_runsEffect
    (fun s bits hrip hready h tsc pageFaultPresent => by
      letI : Bindings := Profile.bindings tsc
      letI : Translate_Linear_To_Physical.Semantics KernelData :=
        ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
      letI := memoryModel tsc pageFaultPresent
      letI := dataModel tsc pageFaultPresent
      exact ⟨facts.pre (attemptState s bits) hrip (by rw [entriesOf_attemptState]; exact h) tsc
        pageFaultPresent, hready.segReady seg⟩)
    (fun s bits => by
      rw [facts.reads (attemptState s bits), facts.reads s, entriesOf_attemptState])
    heffect hexact hfree hplain hshort

end LinuxUserProofs
