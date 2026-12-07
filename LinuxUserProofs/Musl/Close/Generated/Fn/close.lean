import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.Close.Generated.Fn.close

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x48, 0x83, 0xEC, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xEC, 0x08, 0x45, 0x31, 0xC9,
    0x45, 0x31, 0xC0, 0x6A, 0x00, 0x31, 0xC9, 0x31, 0xD2, 0x48, 0x63, 0xF0, 0xBF, 0x03, 0x00, 0x00,
    0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x5A, 0x31, 0xD2, 0x59, 0x83, 0xF8, 0xFC, 0x0F, 0x44, 0xC2,
    0x48, 0x63, 0xF8, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x08, 0xC3]
  instrs := [(0x0, 4), (0x4, 5), (0x9, 4), (0xd, 3), (0x10, 3), (0x13, 2), (0x15, 2), (0x17, 2),
    (0x19, 3), (0x1c, 5), (0x21, 5), (0x26, 1), (0x27, 2), (0x29, 1), (0x2a, 3), (0x2d, 3),
    (0x30, 3), (0x33, 5), (0x38, 4), (0x3c, 1)]
  relocs := [⟨0x5, .plt32, "__aio_close", (-4)⟩, ⟨0x22, .plt32, "__syscall_cp", (-4)⟩,
    ⟨0x34, .plt32, "__syscall_ret", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xd (.node 0x17 (.node 0x2d .nil .nil) .nil) (.node 0x26
    (.node 0x3c .nil .nil) .nil)) (.node 0x13 (.node 0x1c (.node 0x33 .nil .nil) .nil)
    (.node 0x29 .nil .nil))) (.node 0x9 (.node 0x10 (.node 0x19 (.node 0x30 .nil .nil) .nil)
    (.node 0x27 .nil .nil)) (.node 0x15 (.node 0x21 (.node 0x38 .nil .nil) .nil)
    (.node 0x2a .nil .nil))))
  firsts := (.node 0x0 (.node 0x2 (.node 0x12 .nil .nil) .nil) (.node 0xb .nil .nil))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 3] (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 3] .nil .nil) .nil)
    (.node [2, 2, 3, 2, 2, 2, 3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f039 (.node 0x6c00807fc0f3ff .nil .nil) .nil)
    (.node 0x6c00807fc0f379 .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (addR64Imm8Effect (π.pc code 18) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (addR64Imm8Effect (π.pc code 18) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 19) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 19) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 19) (ForAllInputs (DataRetPre (π.pc code 19))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 11) (ForAllInputs (DataPopPre (π.pc code 11))) (popR64Effect (π.pc code 11) 1 2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 12) (xorR32R32Effect (π.pc code 12) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (xorR32R32Effect (π.pc code 12) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 13) (popR64Effect (π.pc code 13) 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 13) (popR64Effect (π.pc code 13) 1 1) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 13) (ForAllInputs (DataPopPre (π.pc code 13))) (popR64Effect (π.pc code 13) 1 1) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 14) (cmpR32Imm8Effect (π.pc code 14) 3 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 63) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cmpR32Imm8Effect (π.pc code 14) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 64) (.out (π.pc code 15) (atFlags (condHolds 4) (cmovR32R32Effect (π.pc code 15) 3 0 2)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[0, 57, 62]
    (.letOp (n := 65) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (atFlags (condHolds 4) (cmovR32R32Effect (π.pc code 15) 3 0 2)) (Reg.operands [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[0, 57, 62]
    (.letOp (n := 66) (.out (π.pc code 16) (movsxdR64R32Effect (π.pc code 16) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movsxdR64R32Effect (π.pc code 16) 3 7 0) (Reg.operands [.gpr 0] [])) #v[64]
    (.letOp (n := 68) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 69) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 70) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 64), (1, 59), (2, 57), (3, 3), (4, 68), (5, 5), (6, 6), (7, 66), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 3) (xorR32R32Effect (π.pc code 3) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (xorR32R32Effect (π.pc code 3) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 4) (xorR32R32Effect (π.pc code 4) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (xorR32R32Effect (π.pc code 4) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 5) (pushImm8Effect (π.pc code 5) 2 0x0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushImm8Effect (π.pc code 5) 2 0x0) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 6) (xorR32R32Effect (π.pc code 6) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (xorR32R32Effect (π.pc code 6) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 7) (xorR32R32Effect (π.pc code 7) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (xorR32R32Effect (π.pc code 7) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 8) (movsxdR64R32Effect (π.pc code 8) 3 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 68) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movsxdR64R32Effect (π.pc code 8) 3 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 69) (.out (π.pc code 9) (movR32Imm32Effect (π.pc code 9) 5 7 0x3) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32Imm32Effect (π.pc code 9) 5 7 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 10) (callEffect (fun _ => (π.sym "__syscall_cp")) (π.pc code 11)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 72) (.exec (π.pc code 10) (ForAllInputs (DataPushPre (π.pc code 10))) (callEffect (fun _ => (π.sym "__syscall_cp")) (π.pc code 11)) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 73) (.const ⟨64, π.pc code 11⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_cp", RegMap.args [(0, 0), (1, 63), (2, 65), (3, 3), (4, 71), (5, 5), (6, 67), (7, 69), (8, 59), (9, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm8Effect (π.pc code 0) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (callEffect (fun _ => (π.sym "__aio_close")) (π.pc code 2)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (callEffect (fun _ => (π.sym "__aio_close")) (π.pc code 2)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 59) (.const ⟨64, π.pc code 2⟩) #v[]
    (.terminate (.call ⟨.fn "__aio_close", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:4r,21r,33r"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"close", code, sig, ir⟩

noncomputable abbrev block_0x1003 : Nat := 0
noncomputable abbrev block_0x100c : Nat := 1
noncomputable abbrev block_0x1029 : Nat := 2
noncomputable abbrev block_0x103b : Nat := 3

theorem blocks_past (π : Placement) : ∀ b, 4 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 4 (by kernel_decide)

end LinuxUserProofs.Musl.Close.Generated.Fn.close
