import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import X86Proofs.Lift.X87Binary64
import X86Proofs.Program.ReadWrite.X87Binary64
namespace LinuxUserProofs
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform X86Proofs.Lift X86Proofs.CFG

theorem profile_x87Fdp (tsc : BitVec 64) (s : KernelState) :
    Prelude.ReportsCPUFeature (Profile.bindings tsc).processor s CPUID_FDP_EXCPTN_ONLY_Encoding false := by
  apply reportsCPUFeature_of_run (s' := s)
  have h7 : cpuidResult (Profile.bindings tsc).processor s 7#32 0#32 = .ok (2, 0, 0, 0) := by
    unfold cpuidResult
    rw [show (Profile.bindings tsc).processor = _root_.LinuxUser.Machine.Profile.processor from rfl,
      Profile.processor_cpuid]
    cases s.CR4.getLsbD 18 <;> with_unfolding_all rfl
  unfold Read_CPUID_Feature CPUID_Leaf_Available Decode_CPUID_Feature
  rw [getCPUIDValue_eq]
  simp [CPUID_FDP_EXCPTN_ONLY_Encoding, profile_cpuidResult0, h7, x86_runtime, bind, pure, Except.pure,
    StateT.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, ExceptT.pure,
    liftM, monadLift, MonadLift.monadLift, StateT.pure]

theorem profile_x87Fip (tsc : BitVec 64) : letI := Profile.bindings tsc
    Config.Value.Feature_FIP_Use_Linear_Address.value = false := by
  with_unfolding_all rfl

theorem x87StoreLoadedZero : X87ToFloatOk 64 0x37f (fldConvertSpec (x87FromFloat (size := 64) 0).1
    (x87FromFloat (size := 64) 0).2).1 := by
  refine ⟨(0, false, 0), ?_⟩
  with_unfolding_all rfl

def X87Guard (pop : Bool) (mem : KernelState → Prop) (s : KernelState) : Prop :=
  X87StackOk pop s ∧ mem s

theorem X87Guard.of_stateOf {pop : Bool} {mem : KernelState → Prop} {p : BitVec 64} {L : List Reg}
    (regs : ∀ r ∈ x87Regs, r ∈ L)
    (carry : ∀ s : KernelState, s.RIP = p → mem (stateOf p (entriesOf L s) s.external) → mem s)
    (s : KernelState) (hrip : s.RIP = p) (h : X87Guard pop mem (stateOf p (entriesOf L s) s.external)) :
    X87Guard pop mem s :=
  ⟨X87StackOk.of_stateOf pop s regs h.1, carry s hrip h.2⟩

theorem x87Regs_operands (am : AddrMode) : ∀ r ∈ x87Regs, r ∈ Reg.operands (x87Regs ++ addrRegs am) [] := by
  simp only [Reg.operands, Reg.nonFlags, List.filter_append, List.map_nil, List.append_nil]
  exact fun r hr => List.mem_append_left _ (show r ∈ x87Regs from hr)

private theorem x87EngineSpec {p : BitVec 64} {ib : List UInt8} {pre : KernelState → Prop}
    {e : KernelState → Effect} {R : List Reg} {cs : List Component}
    (facts : InstrFacts p pre e R [] cs)
    (cert : ∀ tsc pf s, ReadyToStepAt tsc pf s → CodeIn (codeRange p ib) s → pre s →
      s.CS.selector = 0x33 → ∃ u, StepAt tsc pf s u ∧ ReadyToStepAt tsc pf u ∧
      (e s).Holds s u ∧ u.external = (applyWrites s (e s).writes).external)
    (free : refusalFree ib = true) (plain : notRepString ib = true) (short : ib.length < 2 ^ 32) :
    EngineSpec p ib pre e R [] cs := by
  refine ⟨facts, fun _ _ => engine_runsEffect (q := fun s => pre s ∧ s.CS.selector = 0x33) ?_ ?_ ?_ ?_ free plain short⟩
  · intro s bits hrip ready h
    refine ⟨facts.pre (attemptState s bits) hrip ?_, ready.fsgs.selector⟩
    rwa [entriesOf_attemptState]
  · intro s bits
    rw [facts.reads (attemptState s bits), facts.reads s, entriesOf_attemptState]
  · intro tsc pf s ready code ⟨pre, cs⟩
    obtain ⟨u, step, ready', holds, _⟩ := cert tsc pf s ready code pre cs
    exact ⟨u, step, ready', holds⟩
  · intro tsc pf s ready code ⟨pre, cs⟩ u hu
    obtain ⟨v, step, _, _, exactMem⟩ := cert tsc pf s ready code pre cs
    rw [step] at hu
    cases hu
    exact exactMem

theorem fld64EngineSpec (p : BitVec 64) (pre : List UInt8) (am : AddrMode) (hv : am.Valid)
    (hpref : X87Prefixes pre am) (hr : addrRegsIn am (Reg.operands (x87Regs ++ addrRegs am) []) = true)
    (free : refusalFree (pre ++ 0xdd :: am.modrm 0 :: am.tail) = true)
    (plain : notRepString (pre ++ 0xdd :: am.modrm 0 :: am.tail) = true)
    (short : (pre ++ 0xdd :: am.modrm 0 :: am.tail).length < 2 ^ 32) :
    let len := pre.length + 2 + am.tail.length
    EngineSpec p (pre ++ 0xdd :: am.modrm 0 :: am.tail)
      (X87Guard false (ForAllInputs (DataLoadPre p (fun t => am.addr t (p + BitVec.ofNat 64 len)) 8)))
      (fld64Effect p len am) (x87Regs ++ addrRegs am) [] (x87Slots.map Component.fpr ++ [.ftw, .fsw, .fcc, .fpuPtr, .rip]) := by
  let len := pre.length + 2 + am.tail.length
  refine x87EngineSpec ((fld64Effect_footprint p len am).facts
    (X87Guard.of_stateOf (x87Regs_operands am) (ForAllInputs.of_stateOf (DataLoadPre.of_addr hr)))) ?_ free plain short
  intro tsc pf s ready code ⟨stack, mem⟩ cs
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  exact ⟨_, fld64_cert p pre am hv hpref s ready code (mem tsc pf) stack cs
    (ReadyToStepAt.sse ready).cr0 (profile_x87Fip tsc) (profile_x87Fdp tsc s)⟩

theorem fstp64EngineSpec (p : BitVec 64) (pre : List UInt8) (am : AddrMode) (hv : am.Valid)
    (hpref : X87Prefixes pre am) (hr : addrRegsIn am (Reg.operands (x87Regs ++ addrRegs am) []) = true)
    (free : refusalFree (pre ++ 0xdd :: am.modrm 3 :: am.tail) = true)
    (plain : notRepString (pre ++ 0xdd :: am.modrm 3 :: am.tail) = true)
    (short : (pre ++ 0xdd :: am.modrm 3 :: am.tail).length < 2 ^ 32) :
    let len := pre.length + 2 + am.tail.length
    EngineSpec p (pre ++ 0xdd :: am.modrm 3 :: am.tail)
      (X87Guard true (ForAllInputs (DataStorePre p (fun t => am.addr t (p + BitVec.ofNat 64 len)) 8)))
      (fstp64Effect p len am) (x87Regs ++ addrRegs am) [] [.ftw, .fsw, .fcc, .fpuPtr, .rip] := by
  let len := pre.length + 2 + am.tail.length
  refine x87EngineSpec ((fstp64Effect_footprint p len am).facts
    (X87Guard.of_stateOf (x87Regs_operands am) (ForAllInputs.of_stateOf (DataStorePre.of_addr hr)))) ?_ free plain short
  intro tsc pf s ready code ⟨stack, mem⟩ cs
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  exact ⟨_, fstp64_cert p pre am hv hpref s ready code (mem tsc pf) stack cs
    (ReadyToStepAt.sse ready).cr0 (profile_x87Fip tsc) (profile_x87Fdp tsc s)⟩

end LinuxUserProofs
