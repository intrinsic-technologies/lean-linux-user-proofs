import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.Open.Generated.Fn.open_

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x53, 0x89, 0xF3, 0x48, 0x83, 0xEC, 0x50, 0x83, 0xE6, 0x40, 0x48, 0x89, 0x54, 0x24, 0x30, 0x75,
    0x0D, 0x89, 0xD8, 0x31, 0xC9, 0xF7, 0xD0, 0xA9, 0x00, 0x00, 0x41, 0x00, 0x75, 0x20, 0x48, 0x8D,
    0x44, 0x24, 0x60, 0xC7, 0x44, 0x24, 0x08, 0x10, 0x00, 0x00, 0x00, 0x8B, 0x4C, 0x24, 0x30, 0x48,
    0x89, 0x44, 0x24, 0x10, 0x48, 0x8D, 0x44, 0x24, 0x20, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x83,
    0xEC, 0x08, 0x89, 0xDA, 0x48, 0x89, 0xFE, 0x45, 0x31, 0xC9, 0x6A, 0x00, 0x80, 0xCE, 0x80, 0xBF,
    0x02, 0x00, 0x00, 0x00, 0x45, 0x31, 0xC0, 0x48, 0x63, 0xD2, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x5A,
    0x59, 0x48, 0x63, 0xF8, 0x85, 0xC0, 0x78, 0x19, 0x81, 0xE3, 0x00, 0x00, 0x08, 0x00, 0x74, 0x11,
    0xB8, 0x48, 0x00, 0x00, 0x00, 0xBE, 0x02, 0x00, 0x00, 0x00, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x0F,
    0x05, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x50, 0x5B, 0xC3]
  instrs := [(0x0, 1), (0x1, 2), (0x3, 4), (0x7, 3), (0xa, 5), (0xf, 2), (0x11, 2), (0x13, 2),
    (0x15, 2), (0x17, 5), (0x1c, 2), (0x1e, 5), (0x23, 8), (0x2b, 4), (0x2f, 5), (0x34, 5),
    (0x39, 5), (0x3e, 4), (0x42, 2), (0x44, 3), (0x47, 3), (0x4a, 2), (0x4c, 3), (0x4f, 5),
    (0x54, 3), (0x57, 3), (0x5a, 5), (0x5f, 1), (0x60, 1), (0x61, 3), (0x64, 2), (0x66, 2),
    (0x68, 6), (0x6e, 2), (0x70, 5), (0x75, 5), (0x7a, 5), (0x7f, 2), (0x81, 5), (0x86, 4),
    (0x8a, 1), (0x8b, 1)]
  relocs := [⟨0x5b, .plt32, "__syscall_cp", (-4)⟩, ⟨0x82, .plt32, "__syscall_ret", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x7 (.node 0x13 (.node 0x34 (.node 0x66 .nil .nil) .nil)
    (.node 0x4f (.node 0x86 .nil .nil) .nil)) (.node 0x1e (.node 0x44 (.node 0x75 .nil .nil) .nil)
    (.node 0x5f .nil .nil))) (.node 0xf (.node 0x17 (.node 0x3e (.node 0x6e .nil .nil) .nil)
    (.node 0x57 (.node 0x8b .nil .nil) .nil)) (.node 0x2b (.node 0x4a (.node 0x7f .nil .nil) .nil)
    (.node 0x61 .nil .nil)))) (.node 0x3 (.node 0xa (.node 0x15 (.node 0x39
    (.node 0x68 .nil .nil) .nil) (.node 0x54 (.node 0x8a .nil .nil) .nil)) (.node 0x23 (.node 0x47
    (.node 0x7a .nil .nil) .nil) (.node 0x60 .nil .nil))) (.node 0x11 (.node 0x1c (.node 0x42
    (.node 0x70 .nil .nil) .nil) (.node 0x5a .nil .nil)) (.node 0x2f (.node 0x4c
    (.node 0x81 .nil .nil) .nil) (.node 0x64 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x6 (.node 0x11 (.node 0x25 .nil .nil) .nil) (.node 0x20
    (.node 0x27 .nil .nil) .nil)) (.node 0xb (.node 0x1b (.node 0x26 .nil .nil) .nil)
    (.node 0x22 .nil .nil)))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 1, 1] (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 3]
    (.node [0] .nil .nil) .nil) (.node [3, 1] (.node [2, 3, 3] .nil .nil) .nil))
    (.node [2, 1, 2, 1, 2, 1] (.node [3, 3, 2, 2, 1] (.node [3] .nil .nil) .nil)
    (.node [2, 2, 2] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f0fc (.node 0x6c00807fc0f0b8 (.node 0x6c00807fc0f0bb
    (.node 0x6c00807fc0f3fd .nil .nil) .nil) (.node 0x6c00807fc0f3ff
    (.node 0x6c00807fc0f3f7 .nil .nil) .nil)) (.node 0x6c00807fc0f0b8 (.node 0x6c00807fc0f379
    (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x6c00807fc0f3b8 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (addR64Imm8Effect (π.pc code 39) 4 0x50) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (addR64Imm8Effect (π.pc code 39) 4 0x50) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 40) (popR64Effect (π.pc code 40) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 40) (popR64Effect (π.pc code 40) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 40) (ForAllInputs (DataPopPre (π.pc code 40))) (popR64Effect (π.pc code 40) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 41) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 41) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 41) (ForAllInputs (DataRetPre (π.pc code 41))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 39)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 38) (ForAllInputs (DataPushPre (π.pc code 38))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 39)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 39⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b7 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 7)) 55⟩ { target := .local 8, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR32Imm32Effect (π.pc code 34) 5 0 0x48) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32Imm32Effect (π.pc code 34) 5 0 0x48) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 35) (movR32Imm32Effect (π.pc code 35) 5 6 0x2) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32Imm32Effect (π.pc code 35) 5 6 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 36) (movR32Imm32Effect (π.pc code 36) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movR32Imm32Effect (π.pc code 36) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (andR32Imm32Effect (π.pc code 32) 6 3 0x80000) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.out (π.pc code 32) (andR32Imm32Effect (π.pc code 32) 6 3 0x80000) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (andR32Imm32Effect (π.pc code 32) 6 3 0x80000) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (popR64Effect (π.pc code 27) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 27) (popR64Effect (π.pc code 27) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 27) (ForAllInputs (DataPopPre (π.pc code 27))) (popR64Effect (π.pc code 27) 1 2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 1 1) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 28) (ForAllInputs (DataPopPre (π.pc code 28))) (popR64Effect (π.pc code 28) 1 1) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 29) (movsxdR64R32Effect (π.pc code 29) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movsxdR64R32Effect (π.pc code 29) 3 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 30) (testR32R32Effect (π.pc code 30) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 64) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (testR32R32Effect (π.pc code 30) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 65) (.pure (condOp 8)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 8, RegMap.args [(0, 0), (1, 58), (2, 55), (3, 3), (4, 59), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (20, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 58), (2, 55), (3, 3), (4, 59), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (20, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (subR64Imm8Effect (π.pc code 17) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (subR64Imm8Effect (π.pc code 17) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 18) (movR32R32Effect (π.pc code 18) 2 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR32R32Effect (π.pc code 18) 2 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 20) (xorR32R32Effect (π.pc code 20) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (xorR32R32Effect (π.pc code 20) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 21) (pushImm8Effect (π.pc code 21) 2 0x0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 21) (ForAllInputs (DataPushPre (π.pc code 21))) (pushImm8Effect (π.pc code 21) 2 0x0) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 22) (orR8Imm8NoRexEffect (π.pc code 22) 3 6 0x80) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (orR8Imm8NoRexEffect (π.pc code 22) 3 6 0x80) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 67) (.out (π.pc code 23) (movR32Imm32Effect (π.pc code 23) 5 7 0x2) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR32Imm32Effect (π.pc code 23) 5 7 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 24) (xorR32R32Effect (π.pc code 24) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (xorR32R32Effect (π.pc code 24) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 25) (movsxdR64R32Effect (π.pc code 25) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[65]
    (.letOp (n := 72) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movsxdR64R32Effect (π.pc code 25) 3 2 2) (Reg.operands [.gpr 2] [])) #v[65]
    (.letOp (n := 73) (.out (π.pc code 26) (callEffect (fun _ => (π.sym "__syscall_cp")) (π.pc code 27)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 26) (ForAllInputs (DataPushPre (π.pc code 26))) (callEffect (fun _ => (π.sym "__syscall_cp")) (π.pc code 27)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 75) (.const ⟨64, π.pc code 27⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_cp", RegMap.args [(0, 0), (1, 1), (2, 71), (3, 3), (4, 73), (5, 5), (6, 59), (7, 67), (8, 69), (9, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (leaR64Effect (π.pc code 11) 0 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (leaR64Effect (π.pc code 11) 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 12) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 12) 8 (.sib 4 none 0 (.d8 0x8)) 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 13) (movR32M32LowEffect (π.pc code 13) 1 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 13) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 13) 1 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 14) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 14) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 61) (.out (π.pc code 15) (leaR64Effect (π.pc code 15) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (leaR64Effect (π.pc code 15) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 16) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 16) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 61), (1, 58), (3, 3), (4, 4), (5, 5), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movR32R32Effect (π.pc code 6) 2 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR32R32Effect (π.pc code 6) 2 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 7) (xorR32R32Effect (π.pc code 7) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (xorR32R32Effect (π.pc code 7) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 8) (notR32Effect (π.pc code 8) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (notR32Effect (π.pc code 8) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 9) (testEaxImm32Effect (π.pc code 9) 0x410000) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testEaxImm32Effect (π.pc code 9) 0x410000) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 3, RegMap.args [(0, 59), (1, 57), (3, 3), (4, 4), (5, 5), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 2, RegMap.args [(0, 59), (1, 57), (3, 3), (4, 4), (5, 5), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 2 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 6] []) (.reg (.gpr 3))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 2 3 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x50) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x50) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 3) (andR32Imm8Effect (π.pc code 3) 3 6 0x40) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (andR32Imm8Effect (π.pc code 3) 3 6 0x40) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 63) (.exec (π.pc code 4) (ForAllInputs (DataStorePre (π.pc code 4) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 4) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 4) 2 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 59]
    (.letOp (n := 64) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 64) ⟨.local 2, RegMap.args [(2, 2), (3, 57), (4, 59), (5, 5), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 1, RegMap.args [(2, 2), (3, 57), (4, 59), (5, 5), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:5ar,81r"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"open", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0
noncomputable abbrev block_0x1011 : Nat := 1
noncomputable abbrev block_0x101e : Nat := 2
noncomputable abbrev block_0x103e : Nat := 3
noncomputable abbrev block_0x105f : Nat := 4
noncomputable abbrev block_0x1068 : Nat := 5
noncomputable abbrev block_0x1070 : Nat := 6
noncomputable abbrev block_0x107f : Nat := 7
noncomputable abbrev block_0x1081 : Nat := 8
noncomputable abbrev block_0x1086 : Nat := 9

theorem blocks_past (π : Placement) : ∀ b, 10 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 10 (by kernel_decide)

end LinuxUserProofs.Musl.Open.Generated.Fn.open_
