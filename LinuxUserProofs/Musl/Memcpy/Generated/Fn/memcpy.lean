import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Dec
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movs
import X86Proofs.Lift.Generated.Footprints.Rep
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Rep
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.Memcpy.Generated.Fn.memcpy

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x48, 0x89, 0xF8, 0x48, 0x83, 0xFA, 0x08, 0x72, 0x14, 0xF7, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x74,
    0x0C, 0xA4, 0x48, 0xFF, 0xCA, 0xF7, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x75, 0xF4, 0x48, 0x89, 0xD1,
    0x48, 0xC1, 0xE9, 0x03, 0xF3, 0x48, 0xA5, 0x83, 0xE2, 0x07, 0x74, 0x05, 0xA4, 0xFF, 0xCA, 0x75,
    0xFB, 0xC3]
  instrs := [(0x0, 3), (0x3, 4), (0x7, 2), (0x9, 6), (0xf, 2), (0x11, 1), (0x12, 3), (0x15, 6),
    (0x1b, 2), (0x1d, 3), (0x20, 4), (0x24, 3), (0x27, 3), (0x2a, 2), (0x2c, 1), (0x2d, 2),
    (0x2f, 2), (0x31, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0x9 (.node 0x15 (.node 0x2d .nil .nil) .nil)
    (.node 0x24 .nil .nil)) (.node 0x11 (.node 0x1d (.node 0x31 .nil .nil) .nil)
    (.node 0x2a .nil .nil))) (.node 0x7 (.node 0xf (.node 0x1b (.node 0x2f .nil .nil) .nil)
    (.node 0x27 .nil .nil)) (.node 0x12 (.node 0x20 .nil .nil) (.node 0x2c .nil .nil))))
  firsts := (.node 0x0 (.node 0x3 (.node 0x9 (.node 0x11 .nil .nil) .nil) (.node 0xc .nil .nil))
    (.node 0x5 (.node 0xb .nil .nil) (.node 0xe .nil .nil)))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 1] (.node [2, 1] (.node [2, 2] (.node [3] .nil .nil) .nil)
    (.node [3, 1] .nil .nil)) (.node [3, 2, 2, 1] (.node [5] .nil .nil)
    (.node [3, 3, 1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fc (.node 0x6c00807fc0f3fd (.node 0x6c00807fc0f3fd
    (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x6c00807fc0f3ff .nil .nil))
    (.node 0x6c00807fc0f3fd (.node 0x6c00807fc0f3ff .nil .nil) (.node 0x6c00807fc0f3ff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 17) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 17) (ForAllInputs (DataRetPre (π.pc code 17))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movsEffect 8 (π.pc code 14) 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .df] []) (.reg (.gpr 6))) #v[6, 7, 22]
    (.letOp (n := 56) (.out (π.pc code 14) (movsEffect 8 (π.pc code 14) 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .df] []) (.reg (.gpr 7))) #v[6, 7, 22]
    (.letOp (n := 57) (.exec (π.pc code 14) (ForAllInputs (DataMovsPre (π.pc code 14) 1)) (movsEffect 8 (π.pc code 14) 1) (Reg.operands [.gpr 6, .gpr 7, .df] [])) #v[6, 7, 22]
    (.letOp (n := 58) (.out (π.pc code 15) (decR32Effect (π.pc code 15) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.out (π.pc code 15) (decR32Effect (π.pc code 15) 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .ZF)) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (decR32Effect (π.pc code 15) 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (andR32Imm8Effect (π.pc code 12) 3 2 0x7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.out (π.pc code 12) (andR32Imm8Effect (π.pc code 12) 3 2 0x7) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (andR32Imm8Effect (π.pc code 12) 3 2 0x7) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (repMovsStepEffect 64 (π.pc code 11) 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 6))) #v[6, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 11) (repMovsStepEffect 64 (π.pc code 11) 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[6, 7, 1, 22]
    (.letOp (n := 57) (.out (π.pc code 11) (repMovsStepEffect 64 (π.pc code 11) 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[6, 7, 1, 22]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (RepMovsStepPre (π.pc code 11) 8)) (repMovsStepEffect 64 (π.pc code 11) 3) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[6, 7, 1, 22]
    (.letOp (n := 59) (.pure nonzeroOp) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 10) (shrR64Effect (π.pc code 10) 4 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (shrR64Effect (π.pc code 10) 4 1 3) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (movsEffect 8 (π.pc code 5) 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .df] []) (.reg (.gpr 6))) #v[6, 7, 22]
    (.letOp (n := 56) (.out (π.pc code 5) (movsEffect 8 (π.pc code 5) 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .df] []) (.reg (.gpr 7))) #v[6, 7, 22]
    (.letOp (n := 57) (.exec (π.pc code 5) (ForAllInputs (DataMovsPre (π.pc code 5) 1)) (movsEffect 8 (π.pc code 5) 1) (Reg.operands [.gpr 6, .gpr 7, .df] [])) #v[6, 7, 22]
    (.letOp (n := 58) (.out (π.pc code 6) (decR64Effect (π.pc code 6) 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (decR64Effect (π.pc code 6) 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 7) (testR32Imm32Effect (π.pc code 7) 6 7 0x7) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[56]
    (.letOp (n := 61) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (testR32Imm32Effect (π.pc code 7) 6 7 0x7) (Reg.operands [.gpr 7] [])) #v[56]
    (.letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 2, RegMap.args [(0, 0), (2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 3, RegMap.args [(0, 0), (2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (testR32Imm32Effect (π.pc code 3) 6 7 0x7) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (testR32Imm32Effect (π.pc code 3) 6 7 0x7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 3, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (cmpR64Imm8Effect (π.pc code 1) 2 0x8) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (cmpR64Imm8Effect (π.pc code 1) 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.pure (condOp 2)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 3, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 1, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-2"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"memcpy", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0
noncomputable abbrev block_0x1009 : Nat := 1
noncomputable abbrev block_0x1011 : Nat := 2
noncomputable abbrev block_0x101d : Nat := 3
noncomputable abbrev block_0x1024 : Nat := 4
noncomputable abbrev block_0x1027 : Nat := 5
noncomputable abbrev block_0x102c : Nat := 6
noncomputable abbrev block_0x1031 : Nat := 7

theorem blocks_past (π : Placement) : ∀ b, 8 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 8 (by kernel_decide)

end LinuxUserProofs.Musl.Memcpy.Generated.Fn.memcpy
