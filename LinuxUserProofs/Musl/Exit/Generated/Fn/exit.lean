import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Seg
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.Exit.Generated.Fn.exit

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x53, 0x89, 0xFB, 0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x50, 0x30, 0x31,
    0xC0, 0xF0, 0x0F, 0xB1, 0x15, 0x00, 0x00, 0x00, 0x00, 0x39, 0xD0, 0x74, 0x10, 0x85, 0xC0, 0x74,
    0x0D, 0xBA, 0x22, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD0, 0x0F, 0x05, 0xEB, 0xF9, 0xF4, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x89,
    0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 1), (0x1, 2), (0x3, 9), (0xc, 3), (0xf, 2), (0x11, 8), (0x19, 2), (0x1b, 2),
    (0x1d, 2), (0x1f, 2), (0x21, 5), (0x26, 3), (0x29, 2), (0x2b, 2), (0x2d, 1), (0x2e, 5),
    (0x33, 5), (0x38, 2), (0x3a, 5), (0x3f, 2), (0x41, 5), (0x46, 0)]
  relocs := [⟨0x15, .pc32, "exit_lock.0", (-4)⟩, ⟨0x2f, .plt32, "__funcs_on_exit", (-4)⟩,
    ⟨0x34, .plt32, "__libc_exit_fini", (-4)⟩, ⟨0x3b, .plt32, "__funcs_on_exit", (-4)⟩,
    ⟨0x42, .plt32, "_Exit", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0xc (.node 0x1b (.node 0x2e .nil .nil) .nil) (.node 0x26
    (.node 0x3f .nil .nil) .nil)) (.node 0x11 (.node 0x1f (.node 0x38 .nil .nil) .nil) (.node 0x2b
    (.node 0x46 .nil .nil) .nil))) (.node 0x3 (.node 0xf (.node 0x1d (.node 0x33 .nil .nil) .nil)
    (.node 0x29 (.node 0x41 .nil .nil) .nil)) (.node 0x19 (.node 0x21 (.node 0x3a .nil .nil) .nil)
    (.node 0x2d .nil .nil))))
  firsts := (.node 0x0 (.node 0x8 (.node 0xb (.node 0xf .nil .nil) (.node 0x15 .nil .nil))
    (.node 0xd (.node 0x11 .nil .nil) .nil)) (.node 0xa (.node 0xc (.node 0x10 .nil .nil) .nil)
    (.node 0xe (.node 0x13 .nil .nil) .nil)))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 1] (.node [2] (.node [3] .nil .nil)
    (.node [1] .nil .nil)) (.node [0] (.node [2, 3] .nil .nil) .nil)) (.node [2] (.node [0]
    (.node [3] .nil .nil) .nil) (.node [0] (.node [2, 3] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fa (.node 0x6c00807fc0f3ff (.node 0x3c4 (.node 0x6c00807fc0f3ff .nil .nil)
    (.node 0x0 .nil .nil)) (.node 0x3c4 (.node 0x6c00807fc0f3fe .nil .nil) .nil)) (.node 0x3c0
    (.node 0x3c5 (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x0
    (.node 0x6c00807fc0f37f .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 21)

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR32R32Effect (π.pc code 19) 2 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32R32Effect (π.pc code 19) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 20) (callEffect (fun _ => (π.sym "_Exit")) (π.pc code 21)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 20) (ForAllInputs (DataPushPre (π.pc code 20))) (callEffect (fun _ => (π.sym "_Exit")) (π.pc code 21)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 21⟩) #v[]
    (.terminate (.call ⟨.fn "_Exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (xorR32R32Effect (π.pc code 17) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (xorR32R32Effect (π.pc code 17) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 18) (callEffect (fun _ => (π.sym "__funcs_on_exit")) (π.pc code 19)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 18) (ForAllInputs (DataPushPre (π.pc code 18))) (callEffect (fun _ => (π.sym "__funcs_on_exit")) (π.pc code 19)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 19⟩) #v[]
    (.terminate (.call ⟨.fn "__funcs_on_exit", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (callEffect (fun _ => (π.sym "__libc_exit_fini")) (π.pc code 17)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataPushPre (π.pc code 16))) (callEffect (fun _ => (π.sym "__libc_exit_fini")) (π.pc code 17)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 17⟩) #v[]
    (.terminate (.call ⟨.fn "__libc_exit_fini", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (callEffect (fun _ => (π.sym "__funcs_on_exit")) (π.pc code 16)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataPushPre (π.pc code 15))) (callEffect (fun _ => (π.sym "__funcs_on_exit")) (π.pc code 16)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 16⟩) #v[]
    (.terminate (.call ⟨.fn "__funcs_on_exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 6)) 55⟩ { target := .local 6, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b5 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 3, RegMap.args (entryMap (live 5)) 55⟩)

@[cfg_block] noncomputable def b4 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 5, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 55), (2, 2), (6, 6), (7, 7), (8, 8), (9, 9)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR32Imm32Effect (π.pc code 10) 5 2 0x22) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR32Imm32Effect (π.pc code 10) 5 2 0x22) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(2, 55), (6, 6), (7, 7), (8, 8), (9, 9)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (testR32R32Effect (π.pc code 8) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR32R32Effect (π.pc code 8) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 2 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 2 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64SegM64Effect (π.pc code 2) 9 .fs 0 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.fsBase] []) (.reg (.gpr 0))) #v[53]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 2) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 2) 9 .fs 0 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.letOp (n := 61) (.out (π.pc code 3) (movR32M32LowEffect (π.pc code 3) 2 (.base 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataLoadPre (π.pc code 3) (fun s => AddrMode.addr (.base 0 (.d8 0x30)) s ((π.pc code 3) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 3) 2 (.base 0 (.d8 0x30))) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (xorR32R32Effect (π.pc code 4) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (xorR32R32Effect (π.pc code 4) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (cmpxchgMRAtEffect (π.pc code 5) 8 32 2 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[61, 63]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataLockedRmwPre (π.pc code 5) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 5) + BitVec.ofNat 64 8)) 4)) (cmpxchgMRAtEffect (π.pc code 5) 8 32 2 (.rip (π.rel32 code 0))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[61, 63]
    (.letOp (n := 67) (.out (π.pc code 6) (cmpR32R32Effect (π.pc code 6) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[65, 61]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (cmpR32R32Effect (π.pc code 6) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 61]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 6, RegMap.args [(0, 65), (1, 1), (2, 61), (3, 57), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 1, RegMap.args [(0, 65), (1, 1), (2, 61), (3, 57), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:2er,33r,3ar,41n"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"exit", code, sig, ir⟩

noncomputable abbrev block_0x1031 : Nat := 0
noncomputable abbrev block_0x104e : Nat := 1
noncomputable abbrev block_0x1052 : Nat := 2
noncomputable abbrev block_0x1057 : Nat := 3
noncomputable abbrev block_0x105a : Nat := 4
noncomputable abbrev block_0x105c : Nat := 5
noncomputable abbrev block_0x105e : Nat := 6
noncomputable abbrev block_0x105f : Nat := 7
noncomputable abbrev block_0x1064 : Nat := 8
noncomputable abbrev block_0x1069 : Nat := 9
noncomputable abbrev block_0x1070 : Nat := 10
noncomputable abbrev block_0x1077 : Nat := 11

theorem blocks_past (π : Placement) : ∀ b, 11 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 11 (by kernel_decide)

end LinuxUserProofs.Musl.Exit.Generated.Fn.exit
