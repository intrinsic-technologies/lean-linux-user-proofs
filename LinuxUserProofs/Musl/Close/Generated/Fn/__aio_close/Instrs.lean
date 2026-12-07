import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs
import X86Proofs.VM.Placed

namespace LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32R32Effect (π.pc code 0) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR32R32Effect (π.pc code 0) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_0 (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (π.pc code 0)
      [0x89, 0xF8] (o_b0_0 π)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR32R32Effect (π.pc code 0) 2 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (π.pc code 0) 2 0 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (π.pc code 0) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (π.pc code 0) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 1) f0 r0 (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 1) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 1) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 1) (ForAllInputs (DataRetPre (π.pc code 1))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))

theorem last_b0 (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code π ctx (ir π)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1)
      [0xC3] (t_b0 π) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (π.pc code 1) (ForAllInputs (DataRetPre (π.pc code 1))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (π.pc code 1)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (π.pc code 1))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (π.pc code 1))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 58) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f1 r1 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x89, 0xF8] (o_b0_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0xC3] 1 (t_b0 π))

theorem instrs_b0_lockstep (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code π ctx (ir π)) blockCode (instrs_b0 π) :=
  .cons (instr_b0_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 π ctx cm blockCode) (List.cons_ne_nil _ _))

theorem code_b0 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 0) (instrs_b0 π).code, x ∈ cm :=
  hplaced.block_bytes (by kernel_rfl)

theorem block_b0 (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs engineMachine cm code π ctx (ir π) 0 (b0 π) (instrs_b0 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep π ctx cm _, code_b0 π cm hplaced⟩

noncomputable def instrs_from0 (π : Placement) : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b0 π]

theorem blocks_from0 (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks engineMachine cm code π ctx (ir π) 0 (instrs_from0 π) :=
  .cons (by kernel_rfl) (block_b0 π ctx cm hplaced) (.nil (blocks_past π))

noncomputable def funcInstrs (π : Placement) (ctx : FnCtx) (_hbelow : π.Below code)
    (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs engineMachine cm code π ctx (ir π) :=
  .ofBlocks (blocks_from0 π ctx cm hplaced) (by kernel_decide)

end LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close
