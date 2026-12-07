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
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__libc_start_init

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x55, 0x53, 0x48, 0x83, 0xEC, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC3, 0x00, 0x00,
    0x00, 0x00, 0x48, 0xC7, 0xC5, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x06, 0xFF, 0x13, 0x48, 0x83, 0xC3,
    0x08, 0x48, 0x39, 0xEB, 0x72, 0xF5, 0x48, 0x83, 0xC4, 0x08, 0x5B, 0x5D, 0xC3]
  instrs := [(0x0, 1), (0x1, 1), (0x2, 4), (0x6, 5), (0xb, 7), (0x12, 7), (0x19, 2), (0x1b, 2),
    (0x1d, 4), (0x21, 3), (0x24, 2), (0x26, 4), (0x2a, 1), (0x2b, 1), (0x2c, 1)]
  relocs := [⟨0x7, .plt32, "_init", (-4)⟩, ⟨0xe, .abs32s, "__init_array_start", 0⟩,
    ⟨0x15, .abs32s, "__init_array_end", 0⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x6 (.node 0x1b .nil .nil) (.node 0x26 .nil .nil))
    (.node 0x12 (.node 0x21 .nil .nil) (.node 0x2b .nil .nil))) (.node 0x2 (.node 0xb
    (.node 0x1d .nil .nil) (.node 0x2a .nil .nil)) (.node 0x19 (.node 0x24 .nil .nil)
    (.node 0x2c .nil .nil))))
  firsts := (.node 0x0 (.node 0x4 (.node 0x8 .nil .nil) (.node 0xb .nil .nil)) (.node 0x7
    (.node 0x9 .nil .nil) .nil))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 3] (.node [2, 2, 0] (.node [2] .nil .nil) (.node [2, 3, 3, 3] .nil .nil))
    (.node [4] (.node [2, 1] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f3d7 (.node 0x6c00807fc0f3ff .nil .nil)
    (.node 0x6c00807fc0f3d7 .nil .nil)) (.node 0x6c00807fc0f3ff
    (.node 0x6c00807fc0f3ff .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (addR64Imm8Effect (π.pc code 11) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (addR64Imm8Effect (π.pc code 11) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 12) (popR64Effect (π.pc code 12) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 12) (popR64Effect (π.pc code 12) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 12) (ForAllInputs (DataPopPre (π.pc code 12))) (popR64Effect (π.pc code 12) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 13) (popR64Effect (π.pc code 13) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 13) (popR64Effect (π.pc code 13) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 13) (ForAllInputs (DataPopPre (π.pc code 13))) (popR64Effect (π.pc code 13) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 14) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 14) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 14) (ForAllInputs (DataRetPre (π.pc code 14))) (retEffect) (Reg.operands [.gpr 4] [])) #v[61]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 64), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66) (some ⟨63, by decide⟩)))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (cmpR64R64Effect (π.pc code 9) 3 5) (EffectPart.reads (.flag .CF) [.gpr 3, .gpr 5] []) (.flag .CF)) #v[3, 5]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR64R64Effect (π.pc code 9) 3 5) (Reg.operands [.gpr 3, .gpr 5] [])) #v[3, 5]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (addR64Imm8Effect (π.pc code 8) 3 0x8) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (addR64Imm8Effect (π.pc code 8) 3 0x8) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (callEffect (callMemPtr (π.pc code 7) (.base 3 .none)) ((π.pc code 7) + BitVec.ofNat 64 (callMemLen (.base 3 .none)))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 56) (.out (π.pc code 7) (callEffect (callMemPtr (π.pc code 7) (.base 3 .none)) ((π.pc code 7) + BitVec.ofNat 64 (callMemLen (.base 3 .none)))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 57) (.exec (π.pc code 7) (ForAllInputs (DataCallMemPre (π.pc code 7) (.base 3 .none))) (callEffect (callMemPtr (π.pc code 7) (.base 3 .none)) ((π.pc code 7) + BitVec.ofNat 64 (callMemLen (.base 3 .none)))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 58) (.const ⟨64, π.pc code 8⟩) #v[]
    (.terminate (.call ⟨.dyn, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59 ++ #v[(⟨55, by decide⟩ : Fin 59)]⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 58) })))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (movR64Imm32Effect (π.pc code 4) 3 (π.rel32 code 1)) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64Imm32Effect (π.pc code 4) 3 (π.rel32 code 1)) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 5) (movR64Imm32Effect (π.pc code 5) 5 (π.rel32 code 2)) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64Imm32Effect (π.pc code 5) 5 (π.rel32 code 2)) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x8) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (callEffect (fun _ => (π.sym "_init")) (π.pc code 4)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (callEffect (fun _ => (π.sym "_init")) (π.pc code 4)) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 63) (.const ⟨64, π.pc code 4⟩) #v[]
    (.terminate (.call ⟨.fn "_init", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:6r,1br"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__libc_start_init", code, sig, ir⟩

noncomputable abbrev block_0x11fb : Nat := 0
noncomputable abbrev block_0x1206 : Nat := 1
noncomputable abbrev block_0x1216 : Nat := 2
noncomputable abbrev block_0x1218 : Nat := 3
noncomputable abbrev block_0x121c : Nat := 4
noncomputable abbrev block_0x1221 : Nat := 5

theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__libc_start_init
