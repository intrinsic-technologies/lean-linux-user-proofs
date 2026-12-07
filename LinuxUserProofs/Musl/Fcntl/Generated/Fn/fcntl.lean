import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Neg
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

namespace LinuxUserProofs.Musl.Fcntl.Generated.Fn.fcntl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x48, 0x83, 0xEC, 0x58, 0x49, 0x89, 0xD2, 0x48, 0x63, 0xFF, 0x48, 0x8D, 0x4C, 0x24, 0x60, 0x48,
    0x89, 0x54, 0x24, 0x30, 0x48, 0x89, 0x4C, 0x24, 0x10, 0x48, 0x8D, 0x4C, 0x24, 0x20, 0xC7, 0x44,
    0x24, 0x08, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x4C, 0x24, 0x18, 0x83, 0xFE, 0x04, 0x74, 0x38,
    0x83, 0xFE, 0x07, 0x74, 0x56, 0x83, 0xFE, 0x09, 0x0F, 0x85, 0x93, 0x00, 0x00, 0x00, 0x41, 0xB8,
    0x48, 0x00, 0x00, 0x00, 0x48, 0x89, 0xE2, 0xBE, 0x10, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xC0, 0x0F,
    0x05, 0x83, 0xF8, 0xEA, 0x74, 0x62, 0x85, 0xC0, 0x75, 0x6D, 0x83, 0x3C, 0x24, 0x02, 0x8B, 0x44,
    0x24, 0x04, 0x75, 0x22, 0xF7, 0xD8, 0xEB, 0x1E, 0x49, 0x81, 0xCA, 0x00, 0x80, 0x00, 0x00, 0xBE,
    0x04, 0x00, 0x00, 0x00, 0xB8, 0x48, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xD2, 0x0F, 0x05, 0x48, 0x89,
    0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x58, 0xC3, 0x48, 0x83, 0xEC, 0x08, 0x48,
    0x89, 0xD1, 0x48, 0x89, 0xFE, 0xBA, 0x07, 0x00, 0x00, 0x00, 0x6A, 0x00, 0x45, 0x31, 0xC9, 0x45,
    0x31, 0xC0, 0xBF, 0x48, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC7, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x5A, 0x59, 0xEB, 0xCE, 0xBE, 0x09, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xC0,
    0x4C, 0x89, 0xD2, 0x0F, 0x05, 0xEB, 0xBF, 0x48, 0x63, 0xF8, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB,
    0xB5, 0x81, 0xFE, 0x06, 0x04, 0x00, 0x00, 0x75, 0x67, 0x41, 0xB8, 0x48, 0x00, 0x00, 0x00, 0xBE,
    0x06, 0x04, 0x00, 0x00, 0x4C, 0x89, 0xC0, 0x0F, 0x05, 0x83, 0xF8, 0xEA, 0x74, 0x1B, 0x48, 0x63,
    0xF8, 0x85, 0xC0, 0x78, 0x8C, 0xBE, 0x02, 0x00, 0x00, 0x00, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x4C,
    0x89, 0xC0, 0x0F, 0x05, 0xE9, 0x78, 0xFF, 0xFF, 0xFF, 0x4C, 0x89, 0xC0, 0x31, 0xD2, 0x0F, 0x05,
    0x83, 0xF8, 0xEA, 0x74, 0x1F, 0x85, 0xC0, 0x78, 0x0A, 0x48, 0x63, 0xF8, 0xB8, 0x03, 0x00, 0x00,
    0x00, 0x0F, 0x05, 0x48, 0xC7, 0xC7, 0xEA, 0xFF, 0xFF, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9,
    0x52, 0xFF, 0xFF, 0xFF, 0x4C, 0x89, 0xC0, 0x31, 0xF6, 0x4C, 0x89, 0xD2, 0x0F, 0x05, 0xEB, 0xAE,
    0x48, 0x63, 0xF6, 0xE9, 0x2C, 0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 4), (0x4, 3), (0x7, 3), (0xa, 5), (0xf, 5), (0x14, 5), (0x19, 5), (0x1e, 8),
    (0x26, 5), (0x2b, 3), (0x2e, 2), (0x30, 3), (0x33, 2), (0x35, 3), (0x38, 6), (0x3e, 6),
    (0x44, 3), (0x47, 5), (0x4c, 3), (0x4f, 2), (0x51, 3), (0x54, 2), (0x56, 2), (0x58, 2),
    (0x5a, 4), (0x5e, 4), (0x62, 2), (0x64, 2), (0x66, 2), (0x68, 7), (0x6f, 5), (0x74, 5),
    (0x79, 3), (0x7c, 2), (0x7e, 3), (0x81, 5), (0x86, 4), (0x8a, 1), (0x8b, 4), (0x8f, 3),
    (0x92, 3), (0x95, 5), (0x9a, 2), (0x9c, 3), (0x9f, 3), (0xa2, 5), (0xa7, 5), (0xac, 3),
    (0xaf, 5), (0xb4, 1), (0xb5, 1), (0xb6, 2), (0xb8, 5), (0xbd, 3), (0xc0, 3), (0xc3, 2),
    (0xc5, 2), (0xc7, 3), (0xca, 5), (0xcf, 2), (0xd1, 6), (0xd7, 2), (0xd9, 6), (0xdf, 5),
    (0xe4, 3), (0xe7, 2), (0xe9, 3), (0xec, 2), (0xee, 3), (0xf1, 2), (0xf3, 2), (0xf5, 5),
    (0xfa, 5), (0xff, 3), (0x102, 2), (0x104, 5), (0x109, 3), (0x10c, 2), (0x10e, 2), (0x110, 3),
    (0x113, 2), (0x115, 2), (0x117, 2), (0x119, 3), (0x11c, 5), (0x121, 2), (0x123, 7), (0x12a, 5),
    (0x12f, 5), (0x134, 3), (0x137, 2), (0x139, 3), (0x13c, 2), (0x13e, 2), (0x140, 3), (0x143, 5)]
  relocs := [⟨0x82, .plt32, "__syscall_ret", (-4)⟩, ⟨0xa8, .plt32, "__syscall_cp", (-4)⟩,
    ⟨0xb0, .plt32, "__syscall_ret", (-4)⟩, ⟨0xcb, .plt32, "__syscall_ret", (-4)⟩,
    ⟨0x12b, .plt32, "__syscall_ret", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xa (.node 0x1e (.node 0x3e (.node 0x74
    (.node 0xdf .nil .nil) (.node 0x143 .nil .nil)) (.node 0xac (.node 0x110 .nil .nil) .nil))
    (.node 0x58 (.node 0x8f (.node 0xf5 .nil .nil) .nil) (.node 0xc3
    (.node 0x12a .nil .nil) .nil))) (.node 0x30 (.node 0x4f (.node 0x81
    (.node 0xec .nil .nil) .nil) (.node 0xb6 (.node 0x119 .nil .nil) .nil)) (.node 0x64
    (.node 0x9c (.node 0x104 .nil .nil) .nil) (.node 0xcf (.node 0x139 .nil .nil) .nil))))
    (.node 0x14 (.node 0x2b (.node 0x47 (.node 0x7c (.node 0xe7 .nil .nil) .nil) (.node 0xb4
    (.node 0x115 .nil .nil) .nil)) (.node 0x5e (.node 0x95 (.node 0xff .nil .nil) .nil)
    (.node 0xc7 (.node 0x134 .nil .nil) .nil))) (.node 0x35 (.node 0x54 (.node 0x8a
    (.node 0xf1 .nil .nil) .nil) (.node 0xbd (.node 0x121 .nil .nil) .nil)) (.node 0x68
    (.node 0xa2 (.node 0x10c .nil .nil) .nil) (.node 0xd7 (.node 0x13e .nil .nil) .nil)))))
    (.node 0x7 (.node 0xf (.node 0x26 (.node 0x44 (.node 0x79 (.node 0xe4 .nil .nil) .nil)
    (.node 0xaf (.node 0x113 .nil .nil) .nil)) (.node 0x5a (.node 0x92
    (.node 0xfa .nil .nil) .nil) (.node 0xc5 (.node 0x12f .nil .nil) .nil))) (.node 0x33
    (.node 0x51 (.node 0x86 (.node 0xee .nil .nil) .nil) (.node 0xb8
    (.node 0x11c .nil .nil) .nil)) (.node 0x66 (.node 0x9f (.node 0x109 .nil .nil) .nil)
    (.node 0xd1 (.node 0x13c .nil .nil) .nil)))) (.node 0x19 (.node 0x2e (.node 0x4c (.node 0x7e
    (.node 0xe9 .nil .nil) .nil) (.node 0xb5 (.node 0x117 .nil .nil) .nil)) (.node 0x62
    (.node 0x9a (.node 0x102 .nil .nil) .nil) (.node 0xca (.node 0x137 .nil .nil) .nil)))
    (.node 0x38 (.node 0x56 (.node 0x8b (.node 0xf3 .nil .nil) .nil) (.node 0xc0
    (.node 0x123 .nil .nil) .nil)) (.node 0x6f (.node 0xa7 (.node 0x10e .nil .nil) .nil)
    (.node 0xd9 (.node 0x140 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0xb (.node 0xf (.node 0x18 (.node 0x26 (.node 0x4c .nil .nil) .nil)
    (.node 0x3c (.node 0x59 .nil .nil) .nil)) (.node 0x21 (.node 0x37 (.node 0x53 .nil .nil) .nil)
    (.node 0x44 .nil .nil))) (.node 0x14 (.node 0x1d (.node 0x31 (.node 0x4f .nil .nil) .nil)
    (.node 0x41 (.node 0x5d .nil .nil) .nil)) (.node 0x23 (.node 0x39 (.node 0x56 .nil .nil) .nil)
    (.node 0x4a .nil .nil)))) (.node 0xd (.node 0x13 (.node 0x1b (.node 0x2f
    (.node 0x4e .nil .nil) .nil) (.node 0x3e (.node 0x5c .nil .nil) .nil)) (.node 0x22 (.node 0x38
    (.node 0x55 .nil .nil) .nil) (.node 0x47 .nil .nil))) (.node 0x16 (.node 0x1f (.node 0x34
    (.node 0x51 .nil .nil) .nil) (.node 0x42 (.node 0x5e .nil .nil) .nil)) (.node 0x24 (.node 0x3b
    (.node 0x58 .nil .nil) .nil) (.node 0x4b .nil .nil)))))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1] (.node [2, 1] (.node [2, 2, 2, 2] (.node [2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 2] .nil .nil) .nil) (.node [2, 1]
    (.node [2, 2, 2] .nil .nil) .nil)) (.node [0] (.node [0] (.node [2, 2] .nil .nil) .nil)
    (.node [2, 2, 1] .nil .nil))) (.node [2, 1] (.node [2, 2] (.node [3, 3, 0]
    (.node [2, 1] .nil .nil) .nil) (.node [0] (.node [0] .nil .nil) .nil)) (.node [3]
    (.node [2, 3] (.node [2, 3] .nil .nil) .nil) (.node [0] .nil .nil)))) (.node [2, 1] (.node [0]
    (.node [2, 0] (.node [2, 3] (.node [0] .nil .nil) .nil) (.node [2, 2, 2]
    (.node [0] .nil .nil) .nil)) (.node [2] (.node [0] (.node [0] .nil .nil) .nil)
    (.node [2, 2, 2] .nil .nil))) (.node [2, 1] (.node [2, 2] (.node [2, 2, 2]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 1] (.node [2, 0] .nil .nil) .nil)) (.node [2, 3]
    (.node [0] (.node [0] .nil .nil) .nil) (.node [0] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fd (.node 0x6c00807fc0f7fd (.node 0x6c00807fc0f6b8 (.node 0x6c00807fc0f3fe
    (.node 0x6c00807fc0f0bd (.node 0x6c00807fc0f7f8 .nil .nil) .nil) (.node 0x6c00807fc0f7fc
    (.node 0x6c00807fc0f7b8 .nil .nil) .nil)) (.node 0x6c00807fc0f7fd (.node 0x6c00807fc0f7fd
    (.node 0x6c00807fc0f77d .nil .nil) .nil) (.node 0x6c00807fc0f77f .nil .nil)))
    (.node 0x6c00807fc0f7ff (.node 0x6c00807fc0f7b8 (.node 0x6c00807fc0f3f9
    (.node 0x6c00807fc0f7ff .nil .nil) .nil) (.node 0x6c00807fc0f7fd
    (.node 0x6c00807fc0f77f .nil .nil) .nil)) (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f37f
    (.node 0x6c00807fc0f37f .nil .nil) .nil) (.node 0x6c00807fc0f7fd .nil .nil))))
    (.node 0x6c00807fc0f7fc (.node 0x6c00807fc0f7fd (.node 0x6c00807fc0f3ff
    (.node 0x6c00807fc0f37f (.node 0x6c00807fc0f7fd .nil .nil) .nil) (.node 0x6c00807fc0f6bc
    (.node 0x6c00807fc0f7fd .nil .nil) .nil)) (.node 0x6c00807fc0f37f (.node 0x6c00807fc0f3ff
    (.node 0x6c00807fc0f7fd .nil .nil) .nil) (.node 0x6c00807fc0f7b8 .nil .nil)))
    (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f7f8 (.node 0x6c00807fc0f7b8
    (.node 0x6c00807fc0f77f .nil .nil) .nil) (.node 0x6c00807fc0f7ff
    (.node 0x6c00807fc0f7f8 .nil .nil) .nil)) (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f3ff
    (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x6c00807fc0f3ff .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (movsxdR64R32Effect (π.pc code 94) 3 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movsxdR64R32Effect (π.pc code 94) 3 6 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 10, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b41 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 27, RegMap.args (entryMap (live 41)) 55⟩)

@[cfg_block] noncomputable def b40 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 40)) 55⟩ { target := .local 41, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (movR64R64Effect (π.pc code 89) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (movR64R64Effect (π.pc code 89) 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 90) (xorR32R32Effect (π.pc code 90) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (xorR32R32Effect (π.pc code 90) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 91) (movR64R64Effect (π.pc code 91) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (movR64R64Effect (π.pc code 91) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.terminate (.br ⟨.local 40, RegMap.args [(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b38 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 14, RegMap.args (entryMap (live 38)) 55⟩)

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (movR64Imm32Effect (π.pc code 86) 7 0xffffffea) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (movR64Imm32Effect (π.pc code 86) 7 0xffffffea) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 87) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 88)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 87) (ForAllInputs (DataPushPre (π.pc code 87))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 88)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 88⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 38, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b36 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 36)) 55⟩ { target := .local 37, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (movsxdR64R32Effect (π.pc code 83) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movsxdR64R32Effect (π.pc code 83) 3 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 84) (movR32Imm32Effect (π.pc code 84) 5 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR32Imm32Effect (π.pc code 84) 5 0 0x3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (testR32R32Effect (π.pc code 81) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (testR32R32Effect (π.pc code 81) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (cmpR32Imm8Effect (π.pc code 79) 3 0 0xea) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (cmpR32Imm8Effect (π.pc code 79) 3 0 0xea) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b32 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 32)) 55⟩ { target := .local 33, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movR64R64Effect (π.pc code 76) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movR64R64Effect (π.pc code 76) 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 77) (xorR32R32Effect (π.pc code 77) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (xorR32R32Effect (π.pc code 77) 2 2 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b30 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 13, RegMap.args (entryMap (live 30)) 55⟩)

@[cfg_block] noncomputable def b29 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 29)) 55⟩ { target := .local 30, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 71) (movR32Imm32Effect (π.pc code 71) 5 6 0x2) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (movR32Imm32Effect (π.pc code 71) 5 6 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 72) (movR32Imm32Effect (π.pc code 72) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR32Imm32Effect (π.pc code 72) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 73) (movR64R64Effect (π.pc code 73) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 60) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movR64R64Effect (π.pc code 73) 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (movsxdR64R32Effect (π.pc code 68) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (movsxdR64R32Effect (π.pc code 68) 3 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 69) (testR32R32Effect (π.pc code 69) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (testR32R32Effect (π.pc code 69) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (cmpR32Imm8Effect (π.pc code 66) 3 0 0xea) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (cmpR32Imm8Effect (π.pc code 66) 3 0 0xea) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b25 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 25)) 55⟩ { target := .local 26, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (movR32Imm32Effect (π.pc code 62) 6 8 0x48) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movR32Imm32Effect (π.pc code 62) 6 8 0x48) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 63) (movR32Imm32Effect (π.pc code 63) 5 6 0x406) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR32Imm32Effect (π.pc code 63) 5 6 0x406) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 64) (movR64R64Effect (π.pc code 64) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movR64R64Effect (π.pc code 64) 0 8) (Reg.operands [.gpr 8] [])) #v[55]
    (.terminate (.br ⟨.local 25, RegMap.args [(0, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (cmpR32Imm32Effect (π.pc code 60) 6 6 0x406) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (cmpR32Imm32Effect (π.pc code 60) 6 6 0x406) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 42, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 24, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b22 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 14, RegMap.args (entryMap (live 22)) 55⟩)

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movsxdR64R32Effect (π.pc code 57) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movsxdR64R32Effect (π.pc code 57) 3 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 58) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 59)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 58) (ForAllInputs (DataPushPre (π.pc code 58))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 59)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 59⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b20 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 14, RegMap.args (entryMap (live 20)) 55⟩)

@[cfg_block] noncomputable def b19 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 19)) 55⟩ { target := .local 20, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (movR32Imm32Effect (π.pc code 52) 5 6 0x9) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR32Imm32Effect (π.pc code 52) 5 6 0x9) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 59) (.out (π.pc code 54) (movR64R64Effect (π.pc code 54) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR64R64Effect (π.pc code 54) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (popR64Effect (π.pc code 49) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 49) (popR64Effect (π.pc code 49) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 49) (ForAllInputs (DataPopPre (π.pc code 49))) (popR64Effect (π.pc code 49) 1 2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 50) (popR64Effect (π.pc code 50) 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 50) (popR64Effect (π.pc code 50) 1 1) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 50) (ForAllInputs (DataPopPre (π.pc code 50))) (popR64Effect (π.pc code 50) 1 1) (Reg.operands [.gpr 4] [])) #v[56]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (1, 58), (2, 55), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR64R64Effect (π.pc code 47) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR64R64Effect (π.pc code 47) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 48) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 49)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 48) (ForAllInputs (DataPushPre (π.pc code 48))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 49)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 49⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (subR64Imm8Effect (π.pc code 38) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (subR64Imm8Effect (π.pc code 38) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 41) (movR32Imm32Effect (π.pc code 41) 5 2 0x7) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR32Imm32Effect (π.pc code 41) 5 2 0x7) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 42) (pushImm8Effect (π.pc code 42) 2 0x0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 42) (ForAllInputs (DataPushPre (π.pc code 42))) (pushImm8Effect (π.pc code 42) 2 0x0) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 43) (xorR32R32Effect (π.pc code 43) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (xorR32R32Effect (π.pc code 43) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 44) (xorR32R32Effect (π.pc code 44) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (xorR32R32Effect (π.pc code 44) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 45) (movR32Imm32Effect (π.pc code 45) 5 7 0x48) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR32Imm32Effect (π.pc code 45) 5 7 0x48) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "__syscall_cp")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 72) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "__syscall_cp")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 73) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_cp", RegMap.args [(0, 0), (1, 57), (2, 61), (3, 3), (4, 71), (5, 5), (6, 59), (7, 69), (8, 67), (9, 65), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 16, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (addR64Imm8Effect (π.pc code 36) 4 0x58) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (addR64Imm8Effect (π.pc code 36) 4 0x58) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 37) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 37) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 37) (ForAllInputs (DataRetPre (π.pc code 37))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 36)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataPushPre (π.pc code 35))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 36)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 36⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR64R64Effect (π.pc code 34) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR64R64Effect (π.pc code 34) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b11 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 11)) 55⟩ { target := .local 12, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR32Imm32Effect (π.pc code 31) 5 0 0x48) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR32Imm32Effect (π.pc code 31) 5 0 0x48) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 32) (movR64R64Effect (π.pc code 32) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR64R64Effect (π.pc code 32) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (orR64Imm32Effect (π.pc code 29) 10 0x8000) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (orR64Imm32Effect (π.pc code 29) 10 0x8000) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 30) (movR32Imm32Effect (π.pc code 30) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR32Imm32Effect (π.pc code 30) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 10, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (negR32Effect (π.pc code 27) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (negR32Effect (π.pc code 27) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (cmpMImm8Effect (π.pc code 24) 4 32 (.sib 4 none 0 .none) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 24) (ForAllInputs (DataLoadPre (π.pc code 24) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 24) + BitVec.ofNat 64 4)) 4)) (cmpMImm8Effect (π.pc code 24) 4 32 (.sib 4 none 0 .none) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 25) (movR32M32LowEffect (π.pc code 25) 0 (.sib 4 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 25) 0 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 14, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 8, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (testR32R32Effect (π.pc code 22) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (testR32R32Effect (π.pc code 22) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (cmpR32Imm8Effect (π.pc code 20) 3 0 0xea) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (cmpR32Imm8Effect (π.pc code 20) 3 0 0xea) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 5, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR32Imm32Effect (π.pc code 15) 6 8 0x48) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32Imm32Effect (π.pc code 15) 6 8 0x48) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 2 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 17) (movR32Imm32Effect (π.pc code 17) 5 6 0x10) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32Imm32Effect (π.pc code 17) 5 6 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 0 8) (Reg.operands [.gpr 8] [])) #v[55]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (cmpR32Imm8Effect (π.pc code 13) 3 6 0x9) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR32Imm8Effect (π.pc code 13) 3 6 0x9) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (cmpR32Imm8Effect (π.pc code 11) 3 6 0x7) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR32Imm8Effect (π.pc code 11) 3 6 0x7) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 15, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm8Effect (π.pc code 0) 4 0x58) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x58) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2] []) (.reg (.gpr 10))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 10 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 2) (movsxdR64R32Effect (π.pc code 2) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movsxdR64R32Effect (π.pc code 2) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (leaR64Effect (π.pc code 3) 1 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR64Effect (π.pc code 3) 1 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 4) (ForAllInputs (DataStorePre (π.pc code 4) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 4) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 4) 2 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 55]
    (.letOp (n := 64) (.exec (π.pc code 5) (ForAllInputs (DataStorePre (π.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 5) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 5) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[61, 55]
    (.letOp (n := 65) (.out (π.pc code 6) (leaR64Effect (π.pc code 6) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (leaR64Effect (π.pc code 6) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 67) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 7) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 7) 8 (.sib 4 none 0 (.d8 0x8)) 0x10) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 68) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 8) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[65, 55]
    (.letOp (n := 69) (.out (π.pc code 9) (cmpR32Imm8Effect (π.pc code 9) 3 6 0x4) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 70) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR32Imm8Effect (π.pc code 9) 3 6 0x4) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 71) (.pure (condOp 4)) #v[69]
    (.terminate (.condBr (Fin.last 71) ⟨.local 9, RegMap.args [(0, 0), (1, 65), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 65), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) (.node
    (b41 π) .nil .nil) .nil)) (.node (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) .nil) (.node
    (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node
    (b32 π) .nil .nil) .nil) (.node (b24 π) (.node (b40 π) .nil .nil) .nil)) (.node (b12 π) (.node
    (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) .nil .nil))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π) (.node
    (b42 π) .nil .nil) .nil)) (.node (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil) .nil) (.node
    (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:81r,a7r,afr,car,12ar"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fcntl", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0
noncomputable abbrev block_0x1030 : Nat := 1
noncomputable abbrev block_0x1035 : Nat := 2
noncomputable abbrev block_0x103e : Nat := 3
noncomputable abbrev block_0x104f : Nat := 4
noncomputable abbrev block_0x1051 : Nat := 5
noncomputable abbrev block_0x1056 : Nat := 6
noncomputable abbrev block_0x105a : Nat := 7
noncomputable abbrev block_0x1064 : Nat := 8
noncomputable abbrev block_0x1068 : Nat := 9
noncomputable abbrev block_0x1074 : Nat := 10
noncomputable abbrev block_0x107c : Nat := 11
noncomputable abbrev block_0x107e : Nat := 12
noncomputable abbrev block_0x1081 : Nat := 13
noncomputable abbrev block_0x1086 : Nat := 14
noncomputable abbrev block_0x108b : Nat := 15
noncomputable abbrev block_0x10ac : Nat := 16
noncomputable abbrev block_0x10b4 : Nat := 17
noncomputable abbrev block_0x10b8 : Nat := 18
noncomputable abbrev block_0x10c3 : Nat := 19
noncomputable abbrev block_0x10c5 : Nat := 20
noncomputable abbrev block_0x10c7 : Nat := 21
noncomputable abbrev block_0x10cf : Nat := 22
noncomputable abbrev block_0x10d1 : Nat := 23
noncomputable abbrev block_0x10d9 : Nat := 24
noncomputable abbrev block_0x10e7 : Nat := 25
noncomputable abbrev block_0x10e9 : Nat := 26
noncomputable abbrev block_0x10ee : Nat := 27
noncomputable abbrev block_0x10f5 : Nat := 28
noncomputable abbrev block_0x1102 : Nat := 29
noncomputable abbrev block_0x1104 : Nat := 30
noncomputable abbrev block_0x1109 : Nat := 31
noncomputable abbrev block_0x110e : Nat := 32
noncomputable abbrev block_0x1110 : Nat := 33
noncomputable abbrev block_0x1115 : Nat := 34
noncomputable abbrev block_0x1119 : Nat := 35
noncomputable abbrev block_0x1121 : Nat := 36
noncomputable abbrev block_0x1123 : Nat := 37
noncomputable abbrev block_0x112f : Nat := 38
noncomputable abbrev block_0x1134 : Nat := 39
noncomputable abbrev block_0x113c : Nat := 40
noncomputable abbrev block_0x113e : Nat := 41
noncomputable abbrev block_0x1140 : Nat := 42

theorem blocks_past (π : Placement) : ∀ b, 43 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 43 (by kernel_decide)

end LinuxUserProofs.Musl.Fcntl.Generated.Fn.fcntl
