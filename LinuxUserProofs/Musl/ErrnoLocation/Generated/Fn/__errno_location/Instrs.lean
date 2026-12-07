import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Seg
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs
import X86Proofs.VM.Placed

namespace LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.fsBase] []) (.reg (.gpr 0))) #v[53]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 0) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.nil))

theorem instr_b0_0 (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (π.pc code 0)
      [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00] (o_b0_0 π)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 0) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0))
      [.fsBase] [] [.reg 0, .rip] :=
    ((movR64SegM64Effect_footprint (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_segAddr (by decide) rfl)))
  have r0 := engine_runsEffect_segLoad_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]) (seg := .fs)
    (addr := fun s => AddrMode.addr (.abs none 0 0x0) s ((π.pc code 0) + BitVec.ofNat 64 9)) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_seg_m64_effect_step_data (π.pc code 0) .fs 0x48 (by kernel_decide) 0 (.abs none 0 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_seg_m64_effect_exact_data (π.pc code 0) .fs 0x48 (by kernel_decide) 0 (.abs none 0 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 1) f0 r0 (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (addR64Imm8Effect (π.pc code 1) 0 0x34) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (addR64Imm8Effect (π.pc code 1) 0 0x34) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b0_1 (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1)
      [0x48, 0x83, 0xC0, 0x34] (o_b0_1 π)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (addR64Imm8Effect (π.pc code 1) 0 0x34)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (π.pc code 1) 0 0x34).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x34]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (π.pc code 1) 0x48 0xc0 0x34 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (π.pc code 1) 0x48 0xc0 0x34 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 2) f1 r1 (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 2) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 60) (.out (π.pc code 2) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 2) (ForAllInputs (DataRetPre (π.pc code 2))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62) (some ⟨59, by decide⟩)))))

theorem last_b0 (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code π ctx (ir π)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2)
      [0xC3] (t_b0 π) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (π.pc code 2) (ForAllInputs (DataRetPre (π.pc code 2))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (π.pc code 2)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (π.pc code 2))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (π.pc code 2))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 60) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 61) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f2 r2 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00] (o_b0_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x48, 0x83, 0xC0, 0x34] (o_b0_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0xC3] 1 (t_b0 π)))

theorem instrs_b0_lockstep (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code π ctx (ir π)) blockCode (instrs_b0 π) :=
  .cons (instr_b0_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 π ctx cm blockCode) (List.cons_ne_nil _ _)))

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

end LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location
