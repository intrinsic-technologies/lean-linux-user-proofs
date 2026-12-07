import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Stos
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Rep
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_libc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x48, 0x81, 0xEC, 0x58, 0x01, 0x00, 0x00, 0x49, 0x89, 0xF8, 0x31, 0xC0, 0x48, 0x89, 0xF2, 0x4C,
    0x8D, 0x4C, 0x24, 0x20, 0xB9, 0x26, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xCF, 0xF3, 0x48, 0xAB, 0x48,
    0xC7, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x00, 0x31, 0xC0, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x49, 0x8B, 0x0C, 0xC0, 0x48, 0x83, 0xC0, 0x01, 0x48, 0x85, 0xC9, 0x75, 0xF3, 0x49, 0x8D, 0x04,
    0xC0, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x1A, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xC0, 0x10, 0x48, 0x8B, 0x08, 0x48, 0x85, 0xC9, 0x74, 0x11, 0x48, 0x83, 0xF9, 0x25,
    0x77, 0xEE, 0x48, 0x8B, 0x70, 0x08, 0x48, 0x89, 0x74, 0xCC, 0x20, 0xEB, 0xE3, 0x48, 0x8B, 0x84,
    0x24, 0xA0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x84, 0x24,
    0x20, 0x01, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x74, 0x07, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x44, 0x24, 0x50, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xD2, 0x74,
    0x1A, 0x48, 0xC7, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC1, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x89, 0x10, 0x48, 0x8D, 0x42, 0x01, 0x48, 0x89, 0x11, 0xEB, 0x39, 0x48, 0x8B, 0x84, 0x24, 0x18,
    0x01, 0x00, 0x00, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x48, 0x0F, 0x45,
    0xD0, 0xEB, 0xCE, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66,
    0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xC0, 0x01, 0x0F, 0xB6, 0x50, 0xFF, 0x84, 0xD2, 0x74, 0x0A, 0x80, 0xFA, 0x2F, 0x75,
    0xEF, 0x48, 0x89, 0x01, 0xEB, 0xEA, 0x4C, 0x89, 0xCF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B,
    0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x84, 0x24, 0x80,
    0x00, 0x00, 0x00, 0x48, 0x39, 0x44, 0x24, 0x78, 0x74, 0x52, 0x66, 0x0F, 0xEF, 0xC0, 0x48, 0x89,
    0xE7, 0xB8, 0x07, 0x00, 0x00, 0x00, 0x31, 0xD2, 0x48, 0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00,
    0x00, 0xBE, 0x03, 0x00, 0x00, 0x00, 0x0F, 0x29, 0x04, 0x24, 0xC7, 0x44, 0x24, 0x10, 0x02, 0x00,
    0x00, 0x00, 0xC7, 0x44, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x85, 0xC0, 0x78, 0x3B,
    0x48, 0x89, 0xFA, 0x4C, 0x8D, 0x44, 0x24, 0x18, 0x41, 0xB9, 0x02, 0x00, 0x00, 0x00, 0xBE, 0x02,
    0x80, 0x00, 0x00, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x2D, 0x48, 0x8B, 0x84, 0x24,
    0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x75, 0x9C, 0x48, 0x83,
    0xBC, 0x24, 0xD8, 0x00, 0x00, 0x00, 0x00, 0x75, 0x91, 0xEB, 0x28, 0xF4, 0xEB, 0xC2, 0x66, 0x90,
    0x48, 0x83, 0xC2, 0x08, 0x49, 0x39, 0xD0, 0x74, 0x13, 0xF6, 0x42, 0x06, 0x20, 0x74, 0xF1, 0x4C,
    0x89, 0xC8, 0x0F, 0x05, 0x48, 0x85, 0xC0, 0x79, 0xE7, 0xF4, 0xEB, 0xE4, 0xC6, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x01, 0x48, 0x81, 0xC4, 0x58, 0x01, 0x00, 0x00, 0xC3]
  instrs := [(0x0, 7), (0x7, 3), (0xa, 2), (0xc, 3), (0xf, 5), (0x14, 5), (0x19, 3), (0x1c, 3),
    (0x1f, 7), (0x26, 3), (0x29, 2), (0x2b, 5), (0x30, 4), (0x34, 4), (0x38, 3), (0x3b, 2),
    (0x3d, 4), (0x41, 7), (0x48, 2), (0x60, 4), (0x64, 3), (0x67, 3), (0x6a, 2), (0x6c, 4),
    (0x70, 2), (0x72, 4), (0x76, 5), (0x7b, 2), (0x7d, 8), (0x85, 7), (0x8c, 8), (0x94, 3),
    (0x97, 2), (0x99, 7), (0xa0, 5), (0xa5, 7), (0xac, 3), (0xaf, 2), (0xb1, 7), (0xb8, 7),
    (0xbf, 3), (0xc2, 4), (0xc6, 3), (0xc9, 2), (0xcb, 8), (0xd3, 7), (0xda, 3), (0xdd, 4),
    (0xe1, 2), (0x100, 4), (0x104, 4), (0x108, 2), (0x10a, 2), (0x10c, 3), (0x10f, 2), (0x111, 3),
    (0x114, 2), (0x116, 3), (0x119, 5), (0x11e, 8), (0x126, 5), (0x12b, 8), (0x133, 5), (0x138, 2),
    (0x13a, 4), (0x13e, 3), (0x141, 5), (0x146, 2), (0x148, 9), (0x151, 5), (0x156, 4), (0x15a, 8),
    (0x162, 8), (0x16a, 2), (0x16c, 2), (0x16e, 2), (0x170, 3), (0x173, 5), (0x178, 6), (0x17e, 5),
    (0x183, 7), (0x18a, 2), (0x18c, 8), (0x194, 8), (0x19c, 2), (0x19e, 9), (0x1a7, 2), (0x1a9, 2),
    (0x1ab, 1), (0x1b0, 4), (0x1b4, 3), (0x1b7, 2), (0x1b9, 4), (0x1bd, 2), (0x1bf, 3), (0x1c2, 2),
    (0x1c4, 3), (0x1c7, 2), (0x1c9, 1), (0x1cc, 7), (0x1d3, 7), (0x1da, 1)]
  relocs := [⟨0x22, .abs32s, "__environ", 0⟩, ⟨0x44, .pc32, "__libc", 4⟩,
    ⟨0x88, .pc32, "__hwcap", (-4)⟩, ⟨0x9c, .pc32, "__sysinfo", (-4)⟩, ⟨0xa8, .pc32, "__libc", 44⟩,
    ⟨0xb4, .abs32s, "__progname_full", 0⟩, ⟨0xbb, .abs32s, "__progname", 0⟩,
    ⟨0xd6, .pc32, ".LC0", (-4)⟩, ⟨0x11a, .plt32, "__init_tls", (-4)⟩,
    ⟨0x127, .plt32, "__init_ssp", (-4)⟩, ⟨0x186, .pc32, ".LC1", (-4)⟩,
    ⟨0x1ce, .pc32, "__libc", (-3)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0xc (.node 0x1c (.node 0x3b (.node 0x94
    (.node 0x138 .nil .nil) (.node 0x1c2 .nil .nil)) (.node 0xdd (.node 0x17e .nil .nil) .nil))
    (.node 0x6c (.node 0xb8 (.node 0x15a .nil .nil) .nil) (.node 0x111
    (.node 0x1a9 .nil .nil) .nil))) (.node 0x2b (.node 0x60 (.node 0xa5 (.node 0x146 .nil .nil)
    (.node 0x1cc .nil .nil)) (.node 0x108 (.node 0x194 .nil .nil) .nil)) (.node 0x7b (.node 0xc9
    (.node 0x16e .nil .nil) .nil) (.node 0x11e (.node 0x1b7 .nil .nil) .nil)))) (.node 0x14
    (.node 0x26 (.node 0x41 (.node 0x99 (.node 0x13e .nil .nil) (.node 0x1c7 .nil .nil))
    (.node 0x100 (.node 0x18a .nil .nil) .nil)) (.node 0x72 (.node 0xc2
    (.node 0x16a .nil .nil) .nil) (.node 0x116 (.node 0x1b0 .nil .nil) .nil))) (.node 0x34
    (.node 0x67 (.node 0xaf (.node 0x151 .nil .nil) (.node 0x1da .nil .nil)) (.node 0x10c
    (.node 0x19e .nil .nil) .nil)) (.node 0x85 (.node 0xd3 (.node 0x173 .nil .nil) .nil)
    (.node 0x12b (.node 0x1bd .nil .nil) .nil))))) (.node 0xa (.node 0xf (.node 0x1f (.node 0x3d
    (.node 0x97 (.node 0x13a .nil .nil) (.node 0x1c4 .nil .nil)) (.node 0xe1
    (.node 0x183 .nil .nil) .nil)) (.node 0x70 (.node 0xbf (.node 0x162 .nil .nil) .nil)
    (.node 0x114 (.node 0x1ab .nil .nil) .nil))) (.node 0x30 (.node 0x64 (.node 0xac
    (.node 0x148 .nil .nil) (.node 0x1d3 .nil .nil)) (.node 0x10a (.node 0x19c .nil .nil) .nil))
    (.node 0x7d (.node 0xcb (.node 0x170 .nil .nil) .nil) (.node 0x126
    (.node 0x1b9 .nil .nil) .nil)))) (.node 0x19 (.node 0x29 (.node 0x48 (.node 0xa0
    (.node 0x141 .nil .nil) (.node 0x1c9 .nil .nil)) (.node 0x104 (.node 0x18c .nil .nil) .nil))
    (.node 0x76 (.node 0xc6 (.node 0x16c .nil .nil) .nil) (.node 0x119
    (.node 0x1b4 .nil .nil) .nil))) (.node 0x38 (.node 0x6a (.node 0xb1
    (.node 0x156 .nil .nil) .nil) (.node 0x10f (.node 0x1a7 .nil .nil) .nil)) (.node 0x8c
    (.node 0xda (.node 0x178 .nil .nil) .nil) (.node 0x133 (.node 0x1bf .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x7 (.node 0xc (.node 0x17 (.node 0x32 (.node 0x5e .nil .nil) .nil)
    (.node 0x4a .nil .nil)) (.node 0x22 (.node 0x3b (.node 0x63 .nil .nil) .nil)
    (.node 0x57 .nil .nil))) (.node 0x13 (.node 0x1c (.node 0x37 (.node 0x60 .nil .nil) .nil)
    (.node 0x52 .nil .nil)) (.node 0x2c (.node 0x40 .nil .nil) (.node 0x59 .nil .nil))))
    (.node 0x8 (.node 0x10 (.node 0x19 (.node 0x35 (.node 0x5f .nil .nil) .nil)
    (.node 0x4c .nil .nil)) (.node 0x26 (.node 0x3d (.node 0x64 .nil .nil) .nil)
    (.node 0x58 .nil .nil))) (.node 0x14 (.node 0x21 (.node 0x39 (.node 0x62 .nil .nil) .nil)
    (.node 0x55 .nil .nil)) (.node 0x31 (.node 0x49 .nil .nil) (.node 0x5c .nil .nil)))))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2] (.node [4] (.node [2, 2, 2, 1] (.node [3, 1] (.node [2, 2, 1]
    (.node [2] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [2, 1, 2, 1] (.node [2, 3]
    (.node [1] .nil .nil) .nil) (.node [0] .nil .nil))) (.node [2] (.node [2, 1, 2, 2, 1]
    (.node [1, 0] (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil))
    (.node [2, 2, 2, 2, 0] (.node [2, 2, 2, 2, 1, 2, 1, 1, 1] .nil .nil)
    (.node [2, 2, 1] .nil .nil)))) (.node [2, 1, 2, 1] (.node [2, 1, 0] (.node [2, 1, 0]
    (.node [2, 1] (.node [0] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 0] .nil .nil))
    (.node [2, 2, 1, 2, 1, 0] (.node [2, 2, 1] (.node [2, 3] .nil .nil) .nil)
    (.node [0] .nil .nil))) (.node [2, 2, 1] (.node [1] (.node [2, 3] (.node [0] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [2] (.node [0] .nil .nil) (.node [2, 1] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f0f8 (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f37d (.node 0x6c00807fc0f37f
    (.node 0x6c00807fc0f37b (.node 0x6c00807fc0f7fc .nil .nil) .nil)
    (.node 0x6c00807fc0f4bb .nil .nil)) (.node 0x6c00807fc0f37c (.node 0x6c00807fc0f37f
    (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x6c00807fc0f3ff .nil .nil)))
    (.node 0x6c00807fc0f37d (.node 0x6c00807fc0f37c (.node 0x6c00807fc0f37b
    (.node 0x6c00807fc0f7ff .nil .nil) .nil) (.node 0x6c00807fc0f3fe .nil .nil))
    (.node 0x6c00807fc0f378 (.node 0x6c00807fc0f338 .nil .nil)
    (.node 0x6c00807fc0f7ff .nil .nil)))) (.node 0x6c00807fc0f37c (.node 0x6c00807fc0f37d
    (.node 0x6c00807fc0f33f (.node 0x6c00807fc0f37f (.node 0x6c00807fc0f7fd .nil .nil) .nil)
    (.node 0x6c00807fc0f4bb .nil .nil)) (.node 0x6c00807fc0f37c (.node 0x6c00807fc0f3fe
    (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x0 .nil .nil))) (.node 0x6c00807fc0f37d
    (.node 0x6c00807fc0f37d (.node 0x6c00807fc0f37f (.node 0x0 .nil .nil) .nil)
    (.node 0x6c00807fc0f3ff .nil .nil)) (.node 0x6c00807fc0f37b (.node 0x6c00807fc0f3fd .nil .nil)
    (.node 0x6c00807fc0f7ff .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (addR64Imm32Effect (π.pc code 100) 4 0x158) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (addR64Imm32Effect (π.pc code 100) 4 0x158) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 101) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 101) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 101) (ForAllInputs (DataRetPre (π.pc code 101))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 99) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 99) (.rip (π.rel32 code 11)) 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b34 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 34)) 55⟩ { target := .local 34, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (testR64R64Effect (π.pc code 96) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (testR64R64Effect (π.pc code 96) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b32 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 32)) 55⟩ { target := .local 33, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (movR64R64Effect (π.pc code 94) 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movR64R64Effect (π.pc code 94) 0 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (testM8Imm8Effect (π.pc code 92) 4 (.base 2 (.d8 0x6)) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.base 2 (.d8 0x6)) s ((π.pc code 92) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 92) 4 (.base 2 (.d8 0x6)) 0x20) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (addR64Imm8Effect (π.pc code 89) 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (addR64Imm8Effect (π.pc code 89) 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 90) (cmpR64R64Effect (π.pc code 90) 8 2) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 2] []) (.flag .ZF)) #v[8, 55]
    (.letOp (n := 58) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (cmpR64R64Effect (π.pc code 90) 8 2) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b28 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 28)) 55⟩ { target := .local 28, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b27 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 36, RegMap.args (entryMap (live 27)) 55⟩)

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (cmpMImm8Effect (π.pc code 85) 9 64 (.sib 4 none 0 (.d32 0xd8)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s ((π.pc code 85) + BitVec.ofNat 64 9)) 8)) (cmpMImm8Effect (π.pc code 85) 9 64 (.sib 4 none 0 (.d32 0xd8)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (movR64M64Effect (π.pc code 82) 0 (.sib 4 none 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 82) (ForAllInputs (DataLoadPre (π.pc code 82) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 82) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 82) 0 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 83) (cmpMREffect (π.pc code 83) 8 64 0 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[55, 4]
    (.letOp (n := 58) (.exec (π.pc code 83) (ForAllInputs (DataLoadPre (π.pc code 83) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 83) + BitVec.ofNat 64 8)) 8)) (cmpMREffect (π.pc code 83) 8 64 0 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 26, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movR64R64Effect (π.pc code 76) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movR64R64Effect (π.pc code 76) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 77) (leaR64Effect (π.pc code 77) 8 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (leaR64Effect (π.pc code 77) 8 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 78) (movR32Imm32Effect (π.pc code 78) 6 9 0x2) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (movR32Imm32Effect (π.pc code 78) 6 9 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 79) (movR32Imm32Effect (π.pc code 79) 5 6 0x8002) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR32Imm32Effect (π.pc code 79) 5 6 0x8002) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 80) (leaR64Effect (π.pc code 80) 7 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (leaR64Effect (π.pc code 80) 7 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 61), (7, 63), (8, 57), (9, 59), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (testR32R32Effect (π.pc code 74) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (testR32R32Effect (π.pc code 74) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 28, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b22 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 22)) 55⟩ { target := .local 23, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (pxorXmmXmmEffect (π.pc code 64) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (pxorXmmXmmEffect (π.pc code 64) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 65) (movR64R64Effect (π.pc code 65) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movR64R64Effect (π.pc code 65) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 66) (movR32Imm32Effect (π.pc code 66) 5 0 0x7) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (movR32Imm32Effect (π.pc code 66) 5 0 0x7) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 67) (xorR32R32Effect (π.pc code 67) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (xorR32R32Effect (π.pc code 67) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 68) (ForAllInputs (DataStorePre (π.pc code 68) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 68) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 68) (.sib 4 none 0 (.d8 0x10)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 69) (movR32Imm32Effect (π.pc code 69) 5 6 0x3) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (movR32Imm32Effect (π.pc code 69) 5 6 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 70) (ForAllInputs (DataAlignedStorePre (π.pc code 70) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 70) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (π.pc code 70) 4 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 67) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 71) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 71) 8 (.sib 4 none 0 (.d8 0x10)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 72) (ForAllInputs (DataStorePre (π.pc code 72) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 72) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 72) 8 (.sib 4 none 0 (.d8 0x8)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 64), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movR64M64Effect (π.pc code 61) 0 (.sib 4 none 0 (.d32 0x80))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s ((π.pc code 61) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 61) 0 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 62) (cmpMREffect (π.pc code 62) 5 64 0 (.sib 4 none 0 (.d8 0x78))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[55, 4]
    (.letOp (n := 58) (.exec (π.pc code 62) (ForAllInputs (DataLoadPre (π.pc code 62) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s ((π.pc code 62) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 62) 5 64 0 (.sib 4 none 0 (.d8 0x78))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 25, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (movR64M64Effect (π.pc code 59) 7 (.sib 4 none 0 (.d32 0xe8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s ((π.pc code 59) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 59) 7 (.sib 4 none 0 (.d32 0xe8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 60) (callEffect (fun _ => (π.sym "__init_ssp")) (π.pc code 61)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 60) (ForAllInputs (DataPushPre (π.pc code 60))) (callEffect (fun _ => (π.sym "__init_ssp")) (π.pc code 61)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 61⟩) #v[]
    (.terminate (.call ⟨.fn "__init_ssp", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movR64R64Effect (π.pc code 57) 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 9] []) (.reg (.gpr 7))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR64R64Effect (π.pc code 57) 7 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 58) (callEffect (fun _ => (π.sym "__init_tls")) (π.pc code 59)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 58) (ForAllInputs (DataPushPre (π.pc code 58))) (callEffect (fun _ => (π.sym "__init_tls")) (π.pc code 59)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 59⟩) #v[]
    (.terminate (.call ⟨.fn "__init_tls", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 55) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 55) 0 (.base 1 .none)) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 1]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (cmpR8Imm8Effect (π.pc code 53) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (cmpR8Imm8Effect (π.pc code 53) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (movzxR32M8Effect (π.pc code 50) 4 2 (.base 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.base 0 (.d8 0xff)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 50) 4 2 (.base 0 (.d8 0xff))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 51) (testR8R8Effect (π.pc code 51) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (testR8R8Effect (π.pc code 51) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (addR64Imm8Effect (π.pc code 49) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (addR64Imm8Effect (π.pc code 49) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR64M64Effect (π.pc code 44) 0 (.sib 4 none 0 (.d32 0x118))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 44) (ForAllInputs (DataLoadPre (π.pc code 44) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x118)) s ((π.pc code 44) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 44) 0 (.sib 4 none 0 (.d32 0x118))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 45) (leaR64Effect (π.pc code 45) 2 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (leaR64Effect (π.pc code 45) 2 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 46) (testR64R64Effect (π.pc code 46) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (testR64R64Effect (π.pc code 46) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.out (π.pc code 47) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 47) 4 2 0)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[57, 55, 59]
    (.letOp (n := 62) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 47) 4 2 0)) (Reg.operands [.gpr 2, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 55, 59]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 55), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (movR64Imm32Effect (π.pc code 38) 0 (π.rel32 code 5)) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR64Imm32Effect (π.pc code 38) 0 (π.rel32 code 5)) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 39) (movR64Imm32Effect (π.pc code 39) 1 (π.rel32 code 6)) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64Imm32Effect (π.pc code 39) 1 (π.rel32 code 6)) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 40) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 40) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 55]
    (.letOp (n := 60) (.out (π.pc code 41) (leaR64Effect (π.pc code 41) 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 61) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (leaR64Effect (π.pc code 41) 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 42) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 42) 2 (.base 1 .none)) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 57]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 60), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR64M64Effect (π.pc code 34) 0 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 34) (ForAllInputs (DataLoadPre (π.pc code 34) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 34) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 34) 0 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 35) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 35) 0 (.rip (π.rel32 code 4))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 58) (.out (π.pc code 36) (testR64R64Effect (π.pc code 36) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 59) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (testR64R64Effect (π.pc code 36) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 13, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 12, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 33) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 33) 0 (.rip (π.rel32 code 3))) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR64M64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d32 0xa0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 28) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 29) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 29) 0 (.rip (π.rel32 code 2))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 58) (.out (π.pc code 30) (movR64M64Effect (π.pc code 30) 0 (.sib 4 none 0 (.d32 0x120))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x120)) s ((π.pc code 30) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 30) 0 (.sib 4 none 0 (.d32 0x120))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 31) (testR64R64Effect (π.pc code 31) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[58, 58]
    (.letOp (n := 61) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (testR64R64Effect (π.pc code 31) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[58, 58]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 11, RegMap.args [(0, 58), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 10, RegMap.args [(0, 58), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64M64Effect (π.pc code 25) 6 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 25) 6 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.sib 4 (some 1) 3 (.d8 0x20)) s ((π.pc code 26) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 26) 6 (.sib 4 (some 1) 3 (.d8 0x20))) (Reg.operands [.gpr 6, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (cmpR64Imm8Effect (π.pc code 23) 1 0x25) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 23) (cmpR64Imm8Effect (π.pc code 23) 1 0x25) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (cmpR64Imm8Effect (π.pc code 23) 1 0x25) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 1 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 20) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 20) 1 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 21) (testR64R64Effect (π.pc code 21) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (testR64R64Effect (π.pc code 21) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 9, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (addR64Imm8Effect (π.pc code 19) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (addR64Imm8Effect (π.pc code 19) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (leaR64Effect (π.pc code 16) 0 (.sib 8 (some 0) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0] []) (.reg (.gpr 0))) #v[8, 0]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (leaR64Effect (π.pc code 16) 0 (.sib 8 (some 0) 3 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 0]
    (.letOp (n := 57) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 17) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 17) 0 (.rip (π.rel32 code 1))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64M64Effect (π.pc code 12) 1 (.sib 8 (some 0) 3 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8, .gpr 0] []) (.reg (.gpr 1))) #v[8, 0]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.sib 8 (some 0) 3 .none) s ((π.pc code 12) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 12) 1 (.sib 8 (some 0) 3 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 0]
    (.letOp (n := 57) (.out (π.pc code 13) (addR64Imm8Effect (π.pc code 13) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (addR64Imm8Effect (π.pc code 13) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 14) (testR64R64Effect (π.pc code 14) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (testR64R64Effect (π.pc code 14) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 3, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 4, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64Imm32Effect (π.pc code 8) 0 (π.rel32 code 0)) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64Imm32Effect (π.pc code 8) 0 (π.rel32 code 0)) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 9) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 9) 8 (.base 0 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 55]
    (.letOp (n := 58) (.out (π.pc code 10) (xorR32R32Effect (π.pc code 10) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (xorR32R32Effect (π.pc code 10) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (fun _ => nopEffect (π.pc code 11) 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 58), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (repStosStepEffect 64 (π.pc code 7) 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[0, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 7) (repStosStepEffect 64 (π.pc code 7) 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[0, 7, 1, 22]
    (.letOp (n := 57) (.exec (π.pc code 7) (ForAllInputs (RepStosStepPre (π.pc code 7) 8)) (repStosStepEffect 64 (π.pc code 7) 3) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[0, 7, 1, 22]
    (.letOp (n := 58) (.pure nonzeroOp) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 1, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm32Effect (π.pc code 0) 4 0x158) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm32Effect (π.pc code 0) 4 0x158) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 8 7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 8 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (xorR32R32Effect (π.pc code 2) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (xorR32R32Effect (π.pc code 2) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 63) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 9 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 9 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 5) (movR32Imm32Effect (π.pc code 5) 5 1 0x26) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32Imm32Effect (π.pc code 5) 5 1 0x26) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 9] []) (.reg (.gpr 7))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 7 9) (Reg.operands [.gpr 9] [])) #v[63]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 59), (1, 65), (2, 61), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 57), (9, 63), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) (.node
    (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node
    (b21 π) .nil .nil) (.node (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node (b24 π) .nil .nil)) (.node (b12 π)
    (.node (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) .nil .nil))) (.node (b6 π)
    (.node (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π) .nil .nil))
    (.node (b14 π) (.node (b22 π) .nil .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:119r,126r"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__init_libc", code, sig, ir⟩

noncomputable abbrev block_0x1020 : Nat := 0
noncomputable abbrev block_0x103c : Nat := 1
noncomputable abbrev block_0x103f : Nat := 2
noncomputable abbrev block_0x1050 : Nat := 3
noncomputable abbrev block_0x105d : Nat := 4
noncomputable abbrev block_0x1080 : Nat := 5
noncomputable abbrev block_0x1084 : Nat := 6
noncomputable abbrev block_0x108c : Nat := 7
noncomputable abbrev block_0x1092 : Nat := 8
noncomputable abbrev block_0x109d : Nat := 9
noncomputable abbrev block_0x10b9 : Nat := 10
noncomputable abbrev block_0x10c0 : Nat := 11
noncomputable abbrev block_0x10d1 : Nat := 12
noncomputable abbrev block_0x10eb : Nat := 13
noncomputable abbrev block_0x1120 : Nat := 14
noncomputable abbrev block_0x1124 : Nat := 15
noncomputable abbrev block_0x112c : Nat := 16
noncomputable abbrev block_0x1131 : Nat := 17
noncomputable abbrev block_0x1136 : Nat := 18
noncomputable abbrev block_0x113e : Nat := 19
noncomputable abbrev block_0x114b : Nat := 20
noncomputable abbrev block_0x115a : Nat := 21
noncomputable abbrev block_0x118a : Nat := 22
noncomputable abbrev block_0x118c : Nat := 23
noncomputable abbrev block_0x1190 : Nat := 24
noncomputable abbrev block_0x11ac : Nat := 25
noncomputable abbrev block_0x11be : Nat := 26
noncomputable abbrev block_0x11c9 : Nat := 27
noncomputable abbrev block_0x11cb : Nat := 28
noncomputable abbrev block_0x11d0 : Nat := 29
noncomputable abbrev block_0x11d9 : Nat := 30
noncomputable abbrev block_0x11df : Nat := 31
noncomputable abbrev block_0x11e2 : Nat := 32
noncomputable abbrev block_0x11e4 : Nat := 33
noncomputable abbrev block_0x11e9 : Nat := 34
noncomputable abbrev block_0x11ec : Nat := 35
noncomputable abbrev block_0x11f3 : Nat := 36

theorem blocks_past (π : Placement) : ∀ b, 37 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 37 (by kernel_decide)

end LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_libc
