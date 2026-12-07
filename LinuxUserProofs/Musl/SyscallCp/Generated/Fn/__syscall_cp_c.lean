import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.SyscallCp.Generated.Fn.__syscall_cp_c

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x48, 0x89, 0xF8, 0x4D, 0x89, 0xC2, 0x48, 0x89, 0xF7, 0x4D, 0x89, 0xC8, 0x48, 0x89, 0xD6, 0x4C,
    0x8B, 0x4C, 0x24, 0x08, 0x48, 0x89, 0xCA, 0x0F, 0x05, 0xC3]
  instrs := [(0x0, 3), (0x3, 3), (0x6, 3), (0x9, 3), (0xc, 3), (0xf, 5), (0x14, 3), (0x17, 2),
    (0x19, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0x9 (.node 0x17 .nil .nil) .nil) (.node 0xf .nil .nil))
    (.node 0x6 (.node 0xc (.node 0x19 .nil .nil) .nil) (.node 0x14 .nil .nil)))
  firsts := (.node 0x0 (.node 0x7 .nil .nil) (.node 0x8 .nil .nil))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2] (.node [0] .nil .nil) (.node [3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f7fd .nil .nil) (.node 0x6c00807fc0f3ff .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 8) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 8) (ForAllInputs (DataRetPre (π.pc code 8))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 1)) 55⟩ { target := .local 2, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 10 8) (EffectPart.reads (.reg (.gpr 10)) [.gpr 8] []) (.reg (.gpr 10))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 10 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 8 9) (EffectPart.reads (.reg (.gpr 8)) [.gpr 9] []) (.reg (.gpr 8))) #v[9]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 8 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 6 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64M64Effect (π.pc code 5) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 5) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 5) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (7, 59), (8, 61), (9, 65), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-2"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__syscall_cp_c", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0
noncomputable abbrev block_0x1017 : Nat := 1
noncomputable abbrev block_0x1019 : Nat := 2

theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end LinuxUserProofs.Musl.SyscallCp.Generated.Fn.__syscall_cp_c
