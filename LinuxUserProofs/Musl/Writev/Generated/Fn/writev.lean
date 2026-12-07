import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.Writev.Generated.Fn.writev

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x48, 0x83, 0xEC, 0x10, 0x48, 0x89, 0xF0, 0x48, 0x63, 0xCA, 0x48, 0x63, 0xF7, 0x6A, 0x00, 0xBF,
    0x14, 0x00, 0x00, 0x00, 0x45, 0x31, 0xC9, 0x45, 0x31, 0xC0, 0x48, 0x89, 0xC2, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x83, 0xC4, 0x18, 0x48, 0x89, 0xC7, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 4), (0x4, 3), (0x7, 3), (0xa, 3), (0xd, 2), (0xf, 5), (0x14, 3), (0x17, 3),
    (0x1a, 3), (0x1d, 5), (0x22, 4), (0x26, 3), (0x29, 5)]
  relocs := [⟨0x1e, .plt32, "__syscall_cp", (-4)⟩, ⟨0x2a, .plt32, "__syscall_ret", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xa (.node 0x17 .nil .nil) (.node 0x26 .nil .nil))
    (.node 0xf (.node 0x1d .nil .nil) .nil)) (.node 0x7 (.node 0xd (.node 0x1a .nil .nil)
    (.node 0x29 .nil .nil)) (.node 0x14 (.node 0x22 .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0xa .nil .nil) .nil)

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 2, 0] .nil .nil) .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f0fc (.node 0x6c00807fc0f37f .nil .nil) .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (addR64Imm8Effect (π.pc code 10) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (addR64Imm8Effect (π.pc code 10) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm8Effect (π.pc code 0) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (movsxdR64R32Effect (π.pc code 2) 3 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movsxdR64R32Effect (π.pc code 2) 3 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 3) (movsxdR64R32Effect (π.pc code 3) 3 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movsxdR64R32Effect (π.pc code 3) 3 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (pushImm8Effect (π.pc code 4) 2 0x0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushImm8Effect (π.pc code 4) 2 0x0) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 5) (movR32Imm32Effect (π.pc code 5) 5 7 0x14) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32Imm32Effect (π.pc code 5) 5 7 0x14) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 6) (xorR32R32Effect (π.pc code 6) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (xorR32R32Effect (π.pc code 6) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 7) (xorR32R32Effect (π.pc code 7) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (xorR32R32Effect (π.pc code 7) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 2 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 73) (.out (π.pc code 9) (callEffect (fun _ => (π.sym "__syscall_cp")) (π.pc code 10)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (callEffect (fun _ => (π.sym "__syscall_cp")) (π.pc code 10)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 75) (.const ⟨64, π.pc code 10⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_cp", RegMap.args [(0, 57), (1, 59), (2, 71), (3, 3), (4, 73), (5, 5), (6, 61), (7, 65), (8, 69), (9, 67), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:1dr"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"writev", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0
noncomputable abbrev block_0x1022 : Nat := 1

theorem blocks_past (π : Placement) : ∀ b, 2 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 2 (by kernel_decide)

end LinuxUserProofs.Musl.Writev.Generated.Fn.writev
