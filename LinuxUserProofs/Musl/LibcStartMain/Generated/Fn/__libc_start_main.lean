import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__libc_start_main

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x41, 0x54, 0x48, 0x63, 0xC6, 0x49, 0x89, 0xFC, 0x55, 0x48, 0x8D, 0x7C, 0xC2, 0x08, 0x48, 0x89,
    0xC5, 0x53, 0x48, 0x8B, 0x32, 0x48, 0x89, 0xD3, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDA,
    0x89, 0xEE, 0x4C, 0x89, 0xE7, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x5B, 0x5D, 0x41, 0x5C,
    0xFF, 0xE0]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 3), (0x8, 1), (0x9, 5), (0xe, 3), (0x11, 1), (0x12, 3),
    (0x15, 3), (0x18, 5), (0x1d, 3), (0x20, 2), (0x22, 3), (0x25, 7), (0x2c, 1), (0x2d, 1),
    (0x2e, 2), (0x30, 2)]
  relocs := [⟨0x19, .plt32, "__init_libc", (-4)⟩, ⟨0x28, .pc32, "libc_start_main_stage2", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x8 (.node 0x12 (.node 0x2d .nil .nil) .nil)
    (.node 0x20 .nil .nil)) (.node 0xe (.node 0x18 (.node 0x30 .nil .nil) .nil)
    (.node 0x25 .nil .nil))) (.node 0x5 (.node 0x9 (.node 0x15 (.node 0x2e .nil .nil) .nil)
    (.node 0x22 .nil .nil)) (.node 0x11 (.node 0x1d .nil .nil) (.node 0x2c .nil .nil))))
  firsts := (.node 0x0 (.node 0xa .nil .nil) .nil)

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 2, 2, 2, 3, 3, 3, 1] .nil .nil) .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f33a .nil .nil) .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 11) (movR32R32Effect (π.pc code 11) 2 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32R32Effect (π.pc code 11) 2 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 13) (leaR64Effect (π.pc code 13) 0 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR64Effect (π.pc code 13) 0 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 14) (popR64Effect (π.pc code 14) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 64) (.out (π.pc code 14) (popR64Effect (π.pc code 14) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 14) (ForAllInputs (DataPopPre (π.pc code 14))) (popR64Effect (π.pc code 14) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.out (π.pc code 15) (popR64Effect (π.pc code 15) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 15) (popR64Effect (π.pc code 15) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 15) (ForAllInputs (DataPopPre (π.pc code 15))) (popR64Effect (π.pc code 15) 1 5) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 16) (ForAllInputs (DataPopPre (π.pc code 16))) (popR64Effect (π.pc code 16) 2 12) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 17) (GoesTo (ForAllInputs (DataJmpRegPre (π.pc code 17) 0)) (jmpR64Effect 0) (π.sym "libc_start_main_stage2")) (jmpR64Effect 0) (Reg.operands [.gpr 0] [])) #v[61]
    (.terminate (.br ⟨.fn "libc_start_main_stage2", RegMap.args [(0, 61), (1, 1), (2, 55), (3, 63), (4, 70), (5, 66), (6, 57), (7, 59), (8, 8), (9, 9), (12, 69), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (movsxdR64R32Effect (π.pc code 1) 3 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movsxdR64R32Effect (π.pc code 1) 3 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 63) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 7 (.sib 2 (some 0) 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2, .gpr 0] []) (.reg (.gpr 7))) #v[2, 57]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 7 (.sib 2 (some 0) 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 57]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 5 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[61, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 6 (.base 2 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 7) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 7) 6 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 73) (.out (π.pc code 9) (callEffect (fun _ => (π.sym "__init_libc")) (π.pc code 10)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (callEffect (fun _ => (π.sym "__init_libc")) (π.pc code 10)) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 75) (.const ⟨64, π.pc code 10⟩) #v[]
    (.terminate (.call ⟨.fn "__init_libc", RegMap.args [(0, 57), (1, 1), (2, 2), (3, 71), (4, 73), (5, 65), (6, 69), (7, 63), (8, 8), (9, 9), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:18r"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__libc_start_main", code, sig, ir⟩

noncomputable abbrev block_0x125a : Nat := 0
noncomputable abbrev block_0x1277 : Nat := 1

theorem blocks_past (π : Placement) : ∀ b, 2 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 2 (by kernel_decide)

end LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__libc_start_main
