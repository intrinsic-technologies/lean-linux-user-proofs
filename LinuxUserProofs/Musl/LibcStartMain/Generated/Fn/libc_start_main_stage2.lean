import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.libc_start_main_stage2

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x41, 0x55, 0x48, 0x63, 0xC6, 0x41, 0x54, 0x4C, 0x8D, 0x6C, 0xC2, 0x08, 0x49, 0x89, 0xFC, 0x55,
    0x48, 0x89, 0xD5, 0x53, 0x48, 0x89, 0xC3, 0x48, 0x83, 0xEC, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x89, 0xDF, 0x4C, 0x89, 0xEA, 0x48, 0x89, 0xEE, 0x41, 0xFF, 0xD4, 0x89, 0xC7, 0xE8, 0x00, 0x00,
    0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 5), (0xc, 3), (0xf, 1), (0x10, 3), (0x13, 1),
    (0x14, 3), (0x17, 4), (0x1b, 5), (0x20, 2), (0x22, 3), (0x25, 3), (0x28, 3), (0x2b, 2),
    (0x2d, 5), (0x32, 0)]
  relocs := [⟨0x1c, .plt32, "__libc_start_init", (-4)⟩, ⟨0x2e, .plt32, "exit", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x13 (.node 0x2b .nil .nil) .nil)
    (.node 0x20 .nil .nil)) (.node 0xf (.node 0x17 (.node 0x32 .nil .nil) .nil)
    (.node 0x25 .nil .nil))) (.node 0x5 (.node 0xc (.node 0x14 (.node 0x2d .nil .nil) .nil)
    (.node 0x22 .nil .nil)) (.node 0x10 (.node 0x1b .nil .nil) (.node 0x28 .nil .nil))))
  firsts := (.node 0x0 (.node 0xb (.node 0x11 .nil .nil) .nil) (.node 0xf .nil .nil))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 2, 2, 4] (.node [1] .nil .nil) .nil)
    (.node [2, 3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f33b (.node 0x0 .nil .nil) .nil)
    (.node 0x6c00807fc0f37f .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 17)

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR32R32Effect (π.pc code 15) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32R32Effect (π.pc code 15) 2 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 16) (callEffect (fun _ => (π.sym "exit")) (π.pc code 17)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 16) (ForAllInputs (DataPushPre (π.pc code 16))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 17)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 17⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR32R32Effect (π.pc code 11) 2 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32R32Effect (π.pc code 11) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 14) (callEffect (fun s => (Operand.reg 12 : Operand 64).read s) (π.pc code 15)) (EffectPart.reads (.target) [.gpr 4, .gpr 12] []) (.target)) #v[4, 12]
    (.letOp (n := 62) (.out (π.pc code 14) (callEffect (fun s => (Operand.reg 12 : Operand 64).read s) (π.pc code 15)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 63) (.exec (π.pc code 14) (ForAllInputs (DataCallPre (π.pc code 14) (fun s => (Operand.reg 12 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 12 : Operand 64).read s) (π.pc code 15)) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 64) (.const ⟨64, π.pc code 15⟩) #v[]
    (.terminate (.call ⟨.dyn, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 62), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65 ++ #v[(⟨61, by decide⟩ : Fin 65)]⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[4, 13]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[4, 13]
    (.letOp (n := 57) (.out (π.pc code 1) (movsxdR64R32Effect (π.pc code 1) 3 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movsxdR64R32Effect (π.pc code 1) 3 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[55, 12]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 61) (.out (π.pc code 3) (leaR64Effect (π.pc code 3) 13 (.sib 2 (some 0) 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2, .gpr 0] []) (.reg (.gpr 13))) #v[2, 57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR64Effect (π.pc code 3) 13 (.sib 2 (some 0) 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 57]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[59, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[59, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 5 2) (EffectPart.reads (.reg (.gpr 5)) [.gpr 2] []) (.reg (.gpr 5))) #v[2]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 5 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 3 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 73) (.out (π.pc code 9) (subR64Imm8Effect (π.pc code 9) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64Imm8Effect (π.pc code 9) 4 0x8) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 75) (.out (π.pc code 10) (callEffect (fun _ => (π.sym "__libc_start_init")) (π.pc code 11)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 10) (ForAllInputs (DataPushPre (π.pc code 10))) (callEffect (fun _ => (π.sym "__libc_start_init")) (π.pc code 11)) (Reg.operands [.gpr 4] [])) #v[73]
    (.letOp (n := 77) (.const ⟨64, π.pc code 11⟩) #v[]
    (.terminate (.call ⟨.fn "__libc_start_init", RegMap.args [(0, 57), (1, 1), (2, 2), (3, 71), (4, 75), (5, 67), (6, 6), (7, 7), (8, 8), (9, 9), (12, 63), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 77) }))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:1br,28r,2dn"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"libc_start_main_stage2", code, sig, ir⟩

noncomputable abbrev block_0x1228 : Nat := 0
noncomputable abbrev block_0x1248 : Nat := 1
noncomputable abbrev block_0x1253 : Nat := 2
noncomputable abbrev block_0x125a : Nat := 3

theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.libc_start_main_stage2
