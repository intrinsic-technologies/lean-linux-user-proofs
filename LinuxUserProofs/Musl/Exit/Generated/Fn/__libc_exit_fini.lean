import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.Exit.Generated.Fn.__libc_exit_fini

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x55, 0x53, 0x48, 0x83, 0xEC, 0x08, 0x48, 0xC7, 0xC3, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC5,
    0x00, 0x00, 0x00, 0x00, 0xEB, 0x08, 0x48, 0x83, 0xEB, 0x08, 0x31, 0xC0, 0xFF, 0x13, 0x48, 0x39,
    0xDD, 0x72, 0xF3, 0x48, 0x83, 0xC4, 0x08, 0x31, 0xC0, 0x5B, 0x5D, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 1), (0x1, 1), (0x2, 4), (0x6, 7), (0xd, 7), (0x14, 2), (0x16, 4), (0x1a, 2),
    (0x1c, 2), (0x1e, 3), (0x21, 2), (0x23, 4), (0x27, 2), (0x29, 1), (0x2a, 1), (0x2b, 5)]
  relocs := [⟨0x9, .abs32s, "__fini_array_end", 0⟩, ⟨0x10, .abs32s, "__fini_array_start", 0⟩,
    ⟨0x2c, .plt32, "_fini", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x6 (.node 0x1a (.node 0x2b .nil .nil) .nil)
    (.node 0x23 .nil .nil)) (.node 0x14 (.node 0x1e .nil .nil) (.node 0x29 .nil .nil))) (.node 0x2
    (.node 0xd (.node 0x1c .nil .nil) (.node 0x27 .nil .nil)) (.node 0x16 (.node 0x21 .nil .nil)
    (.node 0x2a .nil .nil))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xb .nil .nil) .nil) (.node 0x9 .nil .nil))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 0] (.node [2, 2, 4] (.node [2, 2, 3, 3, 0] .nil .nil) .nil)
    (.node [2, 1] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f3d6 .nil .nil) .nil)
    (.node 0x6c00807fc0f3fe .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (addR64Imm8Effect (π.pc code 11) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (addR64Imm8Effect (π.pc code 11) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 12) (xorR32R32Effect (π.pc code 12) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (xorR32R32Effect (π.pc code 12) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 13) (popR64Effect (π.pc code 13) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 13) (popR64Effect (π.pc code 13) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 13) (ForAllInputs (DataPopPre (π.pc code 13))) (popR64Effect (π.pc code 13) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 14) (popR64Effect (π.pc code 14) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 14) (popR64Effect (π.pc code 14) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 14) (ForAllInputs (DataPopPre (π.pc code 14))) (popR64Effect (π.pc code 14) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.terminate (.br ⟨.fn "_fini", RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (cmpR64R64Effect (π.pc code 9) 5 3) (EffectPart.reads (.flag .CF) [.gpr 5, .gpr 3] []) (.flag .CF)) #v[5, 3]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR64R64Effect (π.pc code 9) 5 3) (Reg.operands [.gpr 5, .gpr 3] [])) #v[5, 3]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 3 0x8) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 3 0x8) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 7) (xorR32R32Effect (π.pc code 7) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (xorR32R32Effect (π.pc code 7) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 8) (callEffect (callMemPtr (π.pc code 8) (.base 3 .none)) ((π.pc code 8) + BitVec.ofNat 64 (callMemLen (.base 3 .none)))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 55]
    (.letOp (n := 60) (.out (π.pc code 8) (callEffect (callMemPtr (π.pc code 8) (.base 3 .none)) ((π.pc code 8) + BitVec.ofNat 64 (callMemLen (.base 3 .none)))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 55]
    (.letOp (n := 61) (.exec (π.pc code 8) (ForAllInputs (DataCallMemPre (π.pc code 8) (.base 3 .none))) (callEffect (callMemPtr (π.pc code 8) (.base 3 .none)) ((π.pc code 8) + BitVec.ofNat 64 (callMemLen (.base 3 .none)))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 55]
    (.letOp (n := 62) (.const ⟨64, π.pc code 9⟩) #v[]
    (.terminate (.call ⟨.dyn, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 55), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63 ++ #v[(⟨59, by decide⟩ : Fin 63)]⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x8) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64Imm32Effect (π.pc code 3) 3 (π.rel32 code 0)) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64Imm32Effect (π.pc code 3) 3 (π.rel32 code 0)) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64Imm32Effect (π.pc code 4) 5 (π.rel32 code 1)) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64Imm32Effect (π.pc code 4) 5 (π.rel32 code 1)) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(1, 1), (2, 2), (3, 61), (4, 59), (5, 63), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:1cr"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__libc_exit_fini", code, sig, ir⟩

noncomputable abbrev block_0x1001 : Nat := 0
noncomputable abbrev block_0x1017 : Nat := 1
noncomputable abbrev block_0x101f : Nat := 2
noncomputable abbrev block_0x1024 : Nat := 3

theorem blocks_past (π : Placement) : ∀ b, 4 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 4 (by kernel_decide)

end LinuxUserProofs.Musl.Exit.Generated.Fn.__libc_exit_fini
