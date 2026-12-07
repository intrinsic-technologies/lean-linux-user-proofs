import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.SyscallRet.Generated.Fn.__syscall_ret

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x48, 0x81, 0xFF, 0x00, 0xF0, 0xFF, 0xFF, 0x77, 0x04, 0x48, 0x89, 0xF8, 0xC3, 0x48, 0x83, 0xEC,
    0x18, 0x48, 0x89, 0x7C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x08,
    0xF7, 0xDF, 0x89, 0x38, 0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0x83, 0xC4, 0x18, 0xC3]
  instrs := [(0x0, 7), (0x7, 2), (0x9, 3), (0xc, 1), (0xd, 4), (0x11, 5), (0x16, 5), (0x1b, 5),
    (0x20, 2), (0x22, 2), (0x24, 7), (0x2b, 4), (0x2f, 1)]
  relocs := [⟨0x17, .plt32, "__errno_location", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0xc (.node 0x1b .nil .nil) (.node 0x2b .nil .nil))
    (.node 0x11 (.node 0x22 .nil .nil) .nil)) (.node 0x9 (.node 0xd (.node 0x20 .nil .nil)
    (.node 0x2f .nil .nil)) (.node 0x16 (.node 0x24 .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x2 (.node 0x7 .nil .nil) .nil) (.node 0x4 .nil .nil))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [3, 1] (.node [2, 3] (.node [2, 2, 1, 2, 2, 3] .nil .nil) .nil)
    (.node [2, 1, 3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f37f .nil .nil) .nil)
    (.node 0x6c00807fc0f3ff .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 7) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 7) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 8) (negR32Effect (π.pc code 8) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (negR32Effect (π.pc code 8) 2 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 9) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 9) 7 (.base 0 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 60) (.out (π.pc code 10) (movR64Imm32Effect (π.pc code 10) 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64Imm32Effect (π.pc code 10) 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 11) (addR64Imm8Effect (π.pc code 11) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (addR64Imm8Effect (π.pc code 11) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[62]
    (.letOp (n := 65) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 12) (ForAllInputs (DataRetPre (π.pc code 12))) (retEffect) (Reg.operands [.gpr 4] [])) #v[62]
    (.terminate (.ret (RegMap.args [(0, 60), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67) (some ⟨64, by decide⟩))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (subR64Imm8Effect (π.pc code 4) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (subR64Imm8Effect (π.pc code 4) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 5) (ForAllInputs (DataStorePre (π.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 5) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 5) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 55]
    (.letOp (n := 58) (.out (π.pc code 6) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 7)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 7)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.const ⟨64, π.pc code 7⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 3) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 3) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 3) (ForAllInputs (DataRetPre (π.pc code 3))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (cmpR64Imm32Effect (π.pc code 0) 7 0xfffff000) (EffectPart.reads (.flag .CF) [.gpr 7] []) (.flag .CF)) #v[7]
    (.letOp (n := 56) (.out (π.pc code 0) (cmpR64Imm32Effect (π.pc code 0) 7 0xfffff000) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (cmpR64Imm32Effect (π.pc code 0) 7 0xfffff000) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:16r"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__syscall_ret", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0
noncomputable abbrev block_0x1009 : Nat := 1
noncomputable abbrev block_0x100d : Nat := 2
noncomputable abbrev block_0x101b : Nat := 3

theorem blocks_past (π : Placement) : ∀ b, 4 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 4 (by kernel_decide)

end LinuxUserProofs.Musl.SyscallRet.Generated.Fn.__syscall_ret
