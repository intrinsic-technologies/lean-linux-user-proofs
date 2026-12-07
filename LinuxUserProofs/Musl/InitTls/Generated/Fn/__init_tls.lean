import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.InitTls.Generated.Fn.__init_tls

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x53, 0x31, 0xF6, 0x45, 0x31, 0xC0, 0x48, 0x83, 0xEC, 0x10, 0x4C, 0x8B, 0x57, 0x18, 0x48, 0x8B,
    0x4F, 0x28, 0x4C, 0x89, 0xD0, 0xEB, 0x18, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x4C, 0x89, 0xD6, 0x48, 0x2B, 0x70, 0x10, 0x48, 0x83, 0xE9, 0x01, 0x48, 0x03, 0x47, 0x20, 0x48,
    0x85, 0xC9, 0x74, 0x58, 0x8B, 0x10, 0x83, 0xFA, 0x06, 0x74, 0xE5, 0x83, 0xFA, 0x02, 0x75, 0x15,
    0x48, 0xC7, 0xC2, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xD2, 0x74, 0xDB, 0x48, 0x89, 0xD6, 0x48,
    0x2B, 0x70, 0x10, 0xEB, 0xD2, 0x83, 0xFA, 0x07, 0x75, 0x05, 0x49, 0x89, 0xC0, 0xEB, 0xC8, 0x81,
    0xFA, 0x51, 0xE5, 0x74, 0x64, 0x75, 0xC0, 0x48, 0x8B, 0x50, 0x28, 0x44, 0x8B, 0x0D, 0x00, 0x00,
    0x00, 0x00, 0x49, 0x39, 0xD1, 0x73, 0xB0, 0x41, 0xB9, 0x00, 0x00, 0x80, 0x00, 0x4C, 0x39, 0xCA,
    0x49, 0x0F, 0x47, 0xD1, 0x89, 0x15, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x9B, 0x4D, 0x85, 0xC0, 0x0F,
    0x84, 0x3F, 0x01, 0x00, 0x00, 0x49, 0x8B, 0x40, 0x20, 0x49, 0x03, 0x70, 0x10, 0x48, 0x8D, 0x1D,
    0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x50, 0x28, 0x48, 0x89, 0x35, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x40, 0x30, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x1D, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x01, 0xD6, 0x48, 0x8D, 0x48, 0xFF, 0x48, 0xF7, 0xDE, 0x48, 0x21, 0xCE,
    0x48, 0x01, 0xD6, 0x48, 0x8D, 0x90, 0xDF, 0x00, 0x00, 0x00, 0x48, 0x89, 0x35, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x89, 0x35, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x07, 0x77, 0x15, 0x48, 0xC7,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0xBA, 0xE7, 0x00, 0x00, 0x00, 0xB8, 0x08,
    0x00, 0x00, 0x00, 0x48, 0x01, 0xD6, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x3D,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xE6, 0xF8, 0x48, 0x89, 0x35, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x81, 0xFE, 0x50, 0x01, 0x00, 0x00, 0x76, 0x21, 0x41, 0xBA, 0x22, 0x00, 0x00, 0x00, 0x45, 0x31,
    0xC9, 0xB8, 0x09, 0x00, 0x00, 0x00, 0x31, 0xFF, 0x49, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0xBA,
    0x03, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x48, 0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89,
    0x00, 0x66, 0x48, 0x0F, 0x6E, 0xC0, 0x48, 0x89, 0xC7, 0x48, 0x89, 0xC3, 0x66, 0x0F, 0x6C, 0xC0,
    0x0F, 0x29, 0x04, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x78, 0x71, 0x75, 0x07, 0xC6,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x01, 0xC7, 0x43, 0x38, 0x02, 0x00, 0x00, 0x00, 0xB8, 0xDA, 0x00,
    0x00, 0x00, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x89, 0x43, 0x30, 0x48, 0x8D,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x0C, 0x24, 0x48, 0x89, 0x83, 0xA8, 0x00, 0x00,
    0x00, 0x48, 0x8D, 0x83, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x83, 0x88, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x4B, 0x10, 0x48, 0x89, 0x43, 0x20, 0x48, 0x83,
    0xC4, 0x10, 0x5B, 0xC3, 0x48, 0x8B, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x35, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xE5, 0xFE, 0xFF, 0xFF, 0xF4]
  instrs := [(0x0, 1), (0x1, 2), (0x3, 3), (0x6, 4), (0xa, 4), (0xe, 4), (0x12, 3), (0x15, 2),
    (0x20, 3), (0x23, 4), (0x27, 4), (0x2b, 4), (0x2f, 3), (0x32, 2), (0x34, 2), (0x36, 3),
    (0x39, 2), (0x3b, 3), (0x3e, 2), (0x40, 7), (0x47, 3), (0x4a, 2), (0x4c, 3), (0x4f, 4),
    (0x53, 2), (0x55, 3), (0x58, 2), (0x5a, 3), (0x5d, 2), (0x5f, 6), (0x65, 2), (0x67, 4),
    (0x6b, 7), (0x72, 3), (0x75, 2), (0x77, 6), (0x7d, 3), (0x80, 4), (0x84, 6), (0x8a, 2),
    (0x8c, 3), (0x8f, 6), (0x95, 4), (0x99, 4), (0x9d, 7), (0xa4, 4), (0xa8, 7), (0xaf, 7),
    (0xb6, 4), (0xba, 11), (0xc5, 7), (0xcc, 7), (0xd3, 3), (0xd6, 4), (0xda, 3), (0xdd, 3),
    (0xe0, 3), (0xe3, 7), (0xea, 7), (0xf1, 7), (0xf8, 4), (0xfc, 2), (0xfe, 11), (0x109, 5),
    (0x10e, 5), (0x113, 3), (0x116, 7), (0x11d, 7), (0x124, 4), (0x128, 7), (0x12f, 7), (0x136, 2),
    (0x138, 6), (0x13e, 3), (0x141, 5), (0x146, 2), (0x148, 7), (0x14f, 5), (0x154, 2), (0x156, 3),
    (0x159, 5), (0x15e, 3), (0x161, 5), (0x166, 3), (0x169, 3), (0x16c, 4), (0x170, 4), (0x174, 5),
    (0x179, 2), (0x17b, 2), (0x17d, 2), (0x17f, 7), (0x186, 7), (0x18d, 5), (0x192, 7), (0x199, 2),
    (0x19b, 3), (0x19e, 7), (0x1a5, 5), (0x1aa, 7), (0x1b1, 7), (0x1b8, 7), (0x1bf, 7), (0x1c6, 4),
    (0x1ca, 4), (0x1ce, 4), (0x1d2, 1), (0x1d3, 1), (0x1d4, 7), (0x1db, 7), (0x1e2, 7), (0x1e9, 5),
    (0x1ee, 1)]
  relocs := [⟨0x43, .abs32s, "_DYNAMIC", 0⟩, ⟨0x6e, .pc32, "__default_stacksize", (-4)⟩,
    ⟨0x86, .pc32, "__default_stacksize", (-4)⟩, ⟨0xa0, .pc32, "main_tls", (-4)⟩,
    ⟨0xab, .pc32, "main_tls", 4⟩, ⟨0xb2, .pc32, "main_tls", 12⟩, ⟨0xbd, .pc32, "__libc", 32⟩,
    ⟨0xc8, .pc32, "main_tls", 28⟩, ⟨0xcf, .pc32, "__libc", 12⟩, ⟨0xed, .pc32, "main_tls", 20⟩,
    ⟨0xf4, .pc32, "main_tls", 36⟩, ⟨0x101, .pc32, "main_tls", 24⟩, ⟨0x119, .pc32, "__libc", 28⟩,
    ⟨0x120, .pc32, "builtin_tls", (-4)⟩, ⟨0x12b, .pc32, "__libc", 20⟩,
    ⟨0x15a, .plt32, "__copy_tls", (-4)⟩, ⟨0x175, .plt32, "__set_thread_area", (-4)⟩,
    ⟨0x181, .pc32, "__libc", (-5)⟩, ⟨0x195, .pc32, "__thread_list_lock", (-4)⟩,
    ⟨0x1a1, .pc32, "__libc", 52⟩, ⟨0x1c2, .pc32, "__sysinfo", (-4)⟩, ⟨0x1d7, .pc32, "main_tls", 20⟩,
    ⟨0x1de, .pc32, "main_tls", 4⟩, ⟨0x1e5, .pc32, "main_tls", 28⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x6 (.node 0x15 (.node 0x36 (.node 0x67
    (.node 0x109 .nil .nil) (.node 0x199 .nil .nil)) (.node 0xaf (.node 0x156 .nil .nil)
    (.node 0x1e9 .nil .nil))) (.node 0x4f (.node 0x8a (.node 0x136 .nil .nil)
    (.node 0x1c6 .nil .nil)) (.node 0xdd (.node 0x174 .nil .nil) .nil))) (.node 0x2b (.node 0x40
    (.node 0x77 (.node 0x11d .nil .nil) (.node 0x1aa .nil .nil)) (.node 0xcc
    (.node 0x166 .nil .nil) .nil)) (.node 0x5a (.node 0x99 (.node 0x146 .nil .nil)
    (.node 0x1d3 .nil .nil)) (.node 0xf1 (.node 0x17f .nil .nil) .nil)))) (.node 0xe (.node 0x23
    (.node 0x3b (.node 0x72 (.node 0x113 .nil .nil) (.node 0x19e .nil .nil)) (.node 0xba
    (.node 0x15e .nil .nil) .nil)) (.node 0x55 (.node 0x8f (.node 0x13e .nil .nil)
    (.node 0x1ce .nil .nil)) (.node 0xe3 (.node 0x17b .nil .nil) .nil))) (.node 0x32 (.node 0x4a
    (.node 0x80 (.node 0x128 .nil .nil) (.node 0x1b8 .nil .nil)) (.node 0xd6
    (.node 0x16c .nil .nil) .nil)) (.node 0x5f (.node 0xa4 (.node 0x14f .nil .nil)
    (.node 0x1db .nil .nil)) (.node 0xfc (.node 0x18d .nil .nil) .nil))))) (.node 0x3 (.node 0xa
    (.node 0x20 (.node 0x39 (.node 0x6b (.node 0x10e .nil .nil) (.node 0x19b .nil .nil))
    (.node 0xb6 (.node 0x159 .nil .nil) (.node 0x1ee .nil .nil))) (.node 0x53 (.node 0x8c
    (.node 0x138 .nil .nil) (.node 0x1ca .nil .nil)) (.node 0xe0 (.node 0x179 .nil .nil) .nil)))
    (.node 0x2f (.node 0x47 (.node 0x7d (.node 0x124 .nil .nil) (.node 0x1b1 .nil .nil))
    (.node 0xd3 (.node 0x169 .nil .nil) .nil)) (.node 0x5d (.node 0x9d (.node 0x148 .nil .nil)
    (.node 0x1d4 .nil .nil)) (.node 0xf8 (.node 0x186 .nil .nil) .nil)))) (.node 0x12 (.node 0x27
    (.node 0x3e (.node 0x75 (.node 0x116 .nil .nil) (.node 0x1a5 .nil .nil)) (.node 0xc5
    (.node 0x161 .nil .nil) .nil)) (.node 0x58 (.node 0x95 (.node 0x141 .nil .nil)
    (.node 0x1d2 .nil .nil)) (.node 0xea (.node 0x17d .nil .nil) .nil))) (.node 0x34 (.node 0x4c
    (.node 0x84 (.node 0x12f .nil .nil) (.node 0x1bf .nil .nil)) (.node 0xda
    (.node 0x170 .nil .nil) .nil)) (.node 0x65 (.node 0xa8 (.node 0x154 .nil .nil)
    (.node 0x1e2 .nil .nil)) (.node 0xfe (.node 0x192 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x8 (.node 0xc (.node 0x16 (.node 0x34 .nil .nil)
    (.node 0x58 .nil .nil)) (.node 0x1f (.node 0x4e .nil .nil) (.node 0x5f .nil .nil)))
    (.node 0x11 (.node 0x1b (.node 0x41 .nil .nil) (.node 0x5b .nil .nil)) (.node 0x28
    (.node 0x50 .nil .nil) (.node 0x6c .nil .nil)))) (.node 0xa (.node 0xe (.node 0x19
    (.node 0x3e .nil .nil) (.node 0x5a .nil .nil)) (.node 0x23 (.node 0x4f .nil .nil)
    (.node 0x60 .nil .nil))) (.node 0x13 (.node 0x1d (.node 0x48 .nil .nil)
    (.node 0x5c .nil .nil)) (.node 0x2a (.node 0x51 .nil .nil) (.node 0x70 .nil .nil)))))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 0] (.node [2, 2] (.node [2, 1] (.node [2, 2, 0]
    (.node [2, 2, 2, 2, 2, 2, 1, 1, 3, 1] .nil .nil) (.node [3, 1] .nil .nil)) (.node [2, 2, 2, 1]
    (.node [0] .nil .nil) (.node [0] .nil .nil))) (.node [2, 1] (.node [2, 0]
    (.node [2, 1, 2, 2, 1, 3, 1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 1]
    (.node [3] .nil .nil) (.node [2, 2, 2, 0] .nil .nil)))) (.node [2, 2] (.node [2, 2, 1]
    (.node [2, 1] (.node [1, 2, 2] .nil .nil) (.node [1] .nil .nil)) (.node [2, 3, 2, 1, 0]
    (.node [2] .nil .nil) (.node [1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 3, 3] .nil .nil)))
    (.node [2, 2, 1] (.node [2, 1] (.node [2, 2, 2, 2, 2, 2] .nil .nil)
    (.node [1, 2, 2] .nil .nil)) (.node [2, 2, 2, 2, 1, 1, 2, 1, 1, 1]
    (.node [1, 2, 2, 2, 2, 1, 3] .nil .nil) (.node [0] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f2b8 (.node 0x6c00807fc0f7bb (.node 0x6c00807fc0f7fb (.node 0x6c00807fc0f7bf
    (.node 0x6c00807fc0f37d .nil .nil) (.node 0x6c00807ec0f37d .nil .nil)) (.node 0x6c00807fc0f5fb
    (.node 0x6c00807fc0f7fd .nil .nil) (.node 0x6c00807ec0f3fd .nil .nil)))
    (.node 0x6c00807fc0f7ff (.node 0x6c00807fc0f6fb (.node 0x6c00807fc0f37f .nil .nil)
    (.node 0x6c00807ec0f37c .nil .nil)) (.node 0x6c00807fc0f378 (.node 0x6c00807fc0f3ff .nil .nil)
    (.node 0x6c00807fc0f338 .nil .nil)))) (.node 0x6c00807fc0f7fb (.node 0x6c00807fc0f7fb
    (.node 0x6c00807fc0f7ff (.node 0x6c00807fc0f37a .nil .nil) (.node 0x6c00807ec8f37c .nil .nil))
    (.node 0x6c00807fc0f5ff (.node 0x6c00807fc0f37f .nil .nil)
    (.node 0x6c00807ec0f3ff .nil .nil))) (.node 0x6c00807fc0f7fb (.node 0x6c00807fc0f7ff
    (.node 0x6c00807fc0f078 .nil .nil) (.node 0x6c00807ec0f37c .nil .nil)) (.node 0x6c00807fc0f370
    (.node 0x6c00807f40f377 .nil .nil) (.node 0x0 .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b30 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 30)) 55⟩ { target := .local 30, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (movR64M64Effect (π.pc code 108) 2 (.rip (π.rel32 code 21))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 108) (ForAllInputs (DataLoadPre (π.pc code 108) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 108) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 108) 2 (.rip (π.rel32 code 21))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 109) (movR64M64Effect (π.pc code 109) 6 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 109) (ForAllInputs (DataLoadPre (π.pc code 109) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 109) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 109) 6 (.rip (π.rel32 code 22))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 110) (movR64M64Effect (π.pc code 110) 0 (.rip (π.rel32 code 23))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 110) (ForAllInputs (DataLoadPre (π.pc code 110) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 110) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 110) 0 (.rip (π.rel32 code 23))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 96) (ForAllInputs (DataStorePre (π.pc code 96) (fun s => AddrMode.addr (.base 3 (.d8 0x30)) s ((π.pc code 96) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 96) 0 (.base 3 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 56) (.out (π.pc code 97) (leaR64Effect (π.pc code 97) 0 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (leaR64Effect (π.pc code 97) 0 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 98) (movdqaXmmM128Effect (π.pc code 98) 5 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 98) (ForAllInputs (DataAlignedLoadPre (π.pc code 98) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 98) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (π.pc code 98) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.base 3 (.d32 0xa8)) s ((π.pc code 99) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 99) 0 (.base 3 (.d32 0xa8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[56, 3]
    (.letOp (n := 61) (.out (π.pc code 100) (leaR64Effect (π.pc code 100) 0 (.base 3 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (leaR64Effect (π.pc code 100) 0 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.exec (π.pc code 101) (ForAllInputs (DataStorePre (π.pc code 101) (fun s => AddrMode.addr (.base 3 (.d32 0x88)) s ((π.pc code 101) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 101) 0 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 64) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 0 (.rip (π.rel32 code 20))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.rip (π.rel32 code 20)) s ((π.pc code 102) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 102) 0 (.rip (π.rel32 code 20))) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 103) (ForAllInputs (DataStorePre (π.pc code 103) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 103) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 103) 4 1 (.base 3 (.d8 0x10))) (Reg.operands [.xmm 1, .gpr 3] [])) #v[58, 3]
    (.letOp (n := 67) (.exec (π.pc code 104) (ForAllInputs (DataStorePre (π.pc code 104) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 104) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 104) 0 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[64, 3]
    (.letOp (n := 68) (.out (π.pc code 105) (addR64Imm8Effect (π.pc code 105) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (addR64Imm8Effect (π.pc code 105) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.out (π.pc code 106) (popR64Effect (π.pc code 106) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 106) (popR64Effect (π.pc code 106) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 106) (ForAllInputs (DataPopPre (π.pc code 106))) (popR64Effect (π.pc code 106) 1 3) (Reg.operands [.gpr 4] [])) #v[68]
    (.letOp (n := 73) (.out (π.pc code 107) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[71]
    (.letOp (n := 74) (.out (π.pc code 107) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 107) (ForAllInputs (DataRetPre (π.pc code 107))) (retEffect) (Reg.operands [.gpr 4] [])) #v[71]
    (.terminate (.ret (RegMap.args [(0, 64), (1, 1), (2, 2), (3, 70), (4, 74), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 76) (some ⟨73, by decide⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b27 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 27)) 55⟩ { target := .local 28, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 92) (ForAllInputs (DataStorePre (π.pc code 92) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 92) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 92) 7 (.base 3 (.d8 0x38)) 0x2) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 93) (movR32Imm32Effect (π.pc code 93) 5 0 0xda) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (movR32Imm32Effect (π.pc code 93) 5 0 0xda) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 94) (leaR64Effect (π.pc code 94) 7 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (leaR64Effect (π.pc code 94) 7 (.rip (π.rel32 code 18))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 91) (ForAllInputs (DataStorePre (π.pc code 91) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 91) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 91) (.rip (π.rel32 code 17)) 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 26, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b24 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 26, RegMap.args (entryMap (live 24)) 56⟩ ⟨.local 25, RegMap.args (entryMap (live 24)) 56⟩))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (testR32R32Effect (π.pc code 88) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 88) (testR32R32Effect (π.pc code 88) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (testR32R32Effect (π.pc code 88) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 58) (.pure (condOp 8)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 30, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 24, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 81) (ForAllInputs (DataStorePre (π.pc code 81) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 81) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 81) 0 (.base 0 .none)) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 82) (movqXmmR64Effect (π.pc code 82) 5 0 0) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (movqXmmR64Effect (π.pc code 82) 5 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 83) (movR64R64Effect (π.pc code 83) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR64R64Effect (π.pc code 83) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 84) (movR64R64Effect (π.pc code 84) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR64R64Effect (π.pc code 84) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 85) (punpcklqdqXmmXmmEffect (π.pc code 85) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[56, 56]
    (.letOp (n := 63) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (punpcklqdqXmmXmmEffect (π.pc code 85) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[56, 56]
    (.letOp (n := 64) (.exec (π.pc code 86) (ForAllInputs (DataAlignedStorePre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 86) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (π.pc code 86) 4 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[62, 4]
    (.letOp (n := 65) (.out (π.pc code 87) (callEffect (fun _ => (π.sym "__set_thread_area")) (π.pc code 88)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 87) (ForAllInputs (DataPushPre (π.pc code 87))) (callEffect (fun _ => (π.sym "__set_thread_area")) (π.pc code 88)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 88⟩) #v[]
    (.terminate (.call ⟨.fn "__set_thread_area", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 60), (4, 65), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 23, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (callEffect (fun _ => (π.sym "__copy_tls")) (π.pc code 81)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 80) (ForAllInputs (DataPushPre (π.pc code 80))) (callEffect (fun _ => (π.sym "__copy_tls")) (π.pc code 81)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 81⟩) #v[]
    (.terminate (.call ⟨.fn "__copy_tls", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (movR64R64Effect (π.pc code 79) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR64R64Effect (π.pc code 79) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b19 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 19)) 55⟩ { target := .local 20, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (movR32Imm32Effect (π.pc code 72) 6 10 0x22) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR32Imm32Effect (π.pc code 72) 6 10 0x22) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 73) (xorR32R32Effect (π.pc code 73) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (xorR32R32Effect (π.pc code 73) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 74) (movR32Imm32Effect (π.pc code 74) 5 0 0x9) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR32Imm32Effect (π.pc code 74) 5 0 0x9) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 75) (xorR32R32Effect (π.pc code 75) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (xorR32R32Effect (π.pc code 75) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 76) (movR64Imm32Effect (π.pc code 76) 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movR64Imm32Effect (π.pc code 76) 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 77) (movR32Imm32Effect (π.pc code 77) 5 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR32Imm32Effect (π.pc code 77) 5 2 0x3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 63), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (addR64R64Effect (π.pc code 65) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (addR64R64Effect (π.pc code 65) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 57) (.exec (π.pc code 66) (ForAllInputs (DataStorePre (π.pc code 66) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 66) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 66) 0 (.rip (π.rel32 code 12))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 67) (leaR64Effect (π.pc code 67) 7 (.rip (π.rel32 code 13))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (leaR64Effect (π.pc code 67) 7 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 68) (andR64Imm8Effect (π.pc code 68) 6 0xf8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (andR64Imm8Effect (π.pc code 68) 6 0xf8) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 69) (ForAllInputs (DataStorePre (π.pc code 69) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 69) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 69) 6 (.rip (π.rel32 code 14))) (Reg.operands [.gpr 6] [])) #v[60]
    (.letOp (n := 63) (.out (π.pc code 70) (cmpR64Imm32Effect (π.pc code 70) 6 0x150) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[60]
    (.letOp (n := 64) (.out (π.pc code 70) (cmpR64Imm32Effect (π.pc code 70) 6 0x150) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[60]
    (.letOp (n := 65) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (cmpR64Imm32Effect (π.pc code 70) 6 0x150) (Reg.operands [.gpr 6] [])) #v[60]
    (.letOp (n := 66) (.pure (condOp 6)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 62) (ForAllInputs (DataStorePre (π.pc code 62) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 62) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 62) (.rip (π.rel32 code 11)) 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.out (π.pc code 63) (movR32Imm32Effect (π.pc code 63) 5 2 0xe7) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR32Imm32Effect (π.pc code 63) 5 2 0xe7) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 64) (movR32Imm32Effect (π.pc code 64) 5 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movR32Imm32Effect (π.pc code 64) 5 0 0x8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 58), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (addR64R64Effect (π.pc code 52) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (addR64R64Effect (π.pc code 52) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 57) (.out (π.pc code 53) (leaR64Effect (π.pc code 53) 1 (.base 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (leaR64Effect (π.pc code 53) 1 (.base 0 (.d8 0xff))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 54) (negR64Effect (π.pc code 54) 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (negR64Effect (π.pc code 54) 6) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 55) (andR64R64Effect (π.pc code 55) 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1] []) (.reg (.gpr 6))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (andR64R64Effect (π.pc code 55) 6 1) (Reg.operands [.gpr 6, .gpr 1] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 56) (addR64R64Effect (π.pc code 56) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[61, 2]
    (.letOp (n := 64) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (addR64R64Effect (π.pc code 56) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[61, 2]
    (.letOp (n := 65) (.out (π.pc code 57) (leaR64Effect (π.pc code 57) 2 (.base 0 (.d32 0xdf))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 66) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (leaR64Effect (π.pc code 57) 2 (.base 0 (.d32 0xdf))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 58) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 58) 6 (.rip (π.rel32 code 9))) (Reg.operands [.gpr 6] [])) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 59) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 59) 6 (.rip (π.rel32 code 10))) (Reg.operands [.gpr 6] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 60) (cmpR64Imm8Effect (π.pc code 60) 0 0x7) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 70) (.out (π.pc code 60) (cmpR64Imm8Effect (π.pc code 60) 0 0x7) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 71) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (cmpR64Imm8Effect (π.pc code 60) 0 0x7) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 72) (.pure (condOp 7)) #v[69, 70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 17, RegMap.args [(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (movR64M64Effect (π.pc code 42) 0 (.base 8 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.base 8 (.d8 0x20)) s ((π.pc code 42) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 42) 0 (.base 8 (.d8 0x20))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 43) (addR64M64Effect (π.pc code 43) 6 (.base 8 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 8] []) (.reg (.gpr 6))) #v[6, 8]
    (.letOp (n := 58) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.base 8 (.d8 0x10)) s ((π.pc code 43) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 43) 6 (.base 8 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 8] [])) #v[6, 8]
    (.letOp (n := 59) (.out (π.pc code 44) (leaR64Effect (π.pc code 44) 3 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (leaR64Effect (π.pc code 44) 3 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 45) (movR64M64Effect (π.pc code 45) 2 (.base 8 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8] []) (.reg (.gpr 2))) #v[8]
    (.letOp (n := 62) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 8 (.d8 0x28)) s ((π.pc code 45) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 45) 2 (.base 8 (.d8 0x28))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 63) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 46) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 46) 6 (.rip (π.rel32 code 4))) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 47) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 47) 0 (.rip (π.rel32 code 5))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 0 (.base 8 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 66) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 8 (.d8 0x30)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 48) 0 (.base 8 (.d8 0x30))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 67) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 49) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 49) (.rip (π.rel32 code 6)) 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 50) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 50) 0 (.rip (π.rel32 code 7))) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 51) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 51) 3 (.rip (π.rel32 code 8))) (Reg.operands [.gpr 3] [])) #v[59]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (testR64R64Effect (π.pc code 40) 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (testR64R64Effect (π.pc code 40) 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR32Imm32Effect (π.pc code 35) 6 9 0x800000) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32Imm32Effect (π.pc code 35) 6 9 0x800000) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 36) (cmpR64R64Effect (π.pc code 36) 2 9) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 9] []) (.flag .CF)) #v[2, 55]
    (.letOp (n := 58) (.out (π.pc code 36) (cmpR64R64Effect (π.pc code 36) 2 9) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 9] []) (.flag .ZF)) #v[2, 55]
    (.letOp (n := 59) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (cmpR64R64Effect (π.pc code 36) 2 9) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 55]
    (.letOp (n := 60) (.out (π.pc code 37) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 37) 4 2 9)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 2))) #v[2, 55, 57, 58]
    (.letOp (n := 61) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 37) 4 2 9)) (Reg.operands [.gpr 2, .gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[2, 55, 57, 58]
    (.letOp (n := 62) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 38) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 38) 2 (.rip (π.rel32 code 2))) (Reg.operands [.gpr 2] [])) #v[60]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR64M64Effect (π.pc code 31) 2 (.base 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.base 0 (.d8 0x28)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 31) 2 (.base 0 (.d8 0x28))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 32) (movR32M32Effect (π.pc code 32) 9 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 32) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 32) 9 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 33) (cmpR64R64Effect (π.pc code 33) 9 2) (EffectPart.reads (.flag .CF) [.gpr 9, .gpr 2] []) (.flag .CF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (cmpR64R64Effect (π.pc code 33) 9 2) (Reg.operands [.gpr 9, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (cmpR32Imm32Effect (π.pc code 29) 6 2 0x6474e551) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpR32Imm32Effect (π.pc code 29) 6 2 0x6474e551) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x7) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x7) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 6 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 23) (subR64M64Effect (π.pc code 23) 6 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 23) 6 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64Imm32Effect (π.pc code 19) 2 (π.rel32 code 0)) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64Imm32Effect (π.pc code 19) 2 (π.rel32 code 0)) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 20) (testR64R64Effect (π.pc code 20) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (testR64R64Effect (π.pc code 20) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (cmpR32Imm8Effect (π.pc code 17) 3 2 0x2) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (cmpR32Imm8Effect (π.pc code 17) 3 2 0x2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR32M32LowEffect (π.pc code 14) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 14) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 14) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 15) (cmpR32Imm8Effect (π.pc code 15) 3 2 0x6) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (cmpR32Imm8Effect (π.pc code 15) 3 2 0x6) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (testR64R64Effect (π.pc code 12) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (testR64R64Effect (π.pc code 12) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (subR64Imm8Effect (π.pc code 10) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm8Effect (π.pc code 10) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 11) (addR64M64Effect (π.pc code 11) 0 (.base 7 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 7]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 11) 0 (.base 7 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 6 10) (EffectPart.reads (.reg (.gpr 6)) [.gpr 10] []) (.reg (.gpr 6))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 6 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 9) (subR64M64Effect (π.pc code 9) 6 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 9) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 9) 6 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (xorR32R32Effect (π.pc code 1) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (xorR32R32Effect (π.pc code 1) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (xorR32R32Effect (π.pc code 2) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (xorR32R32Effect (π.pc code 2) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (subR64Imm8Effect (π.pc code 3) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64Imm8Effect (π.pc code 3) 4 0x10) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64M64Effect (π.pc code 4) 10 (.base 7 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7] []) (.reg (.gpr 10))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 4) 10 (.base 7 (.d8 0x18))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64M64Effect (π.pc code 5) 1 (.base 7 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d8 0x28)) s ((π.pc code 5) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 5) 1 (.base 7 (.d8 0x28))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 0 10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 0 10) (Reg.operands [.gpr 10] [])) #v[63]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 67), (1, 65), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) (.node (b27 π) .nil .nil)))
    (.node (b5 π) (.node (b9 π) (.node (b17 π) .nil .nil) (.node (b25 π) .nil .nil)) (.node
    (b13 π) (.node (b21 π) .nil .nil) (.node (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π)
    (.node (b8 π) (.node (b16 π) .nil .nil) (.node (b24 π) .nil .nil)) (.node (b12 π) (.node
    (b20 π) .nil .nil) (.node (b28 π) .nil .nil))) (.node (b6 π) (.node (b10 π) (.node
    (b18 π) .nil .nil) (.node (b26 π) .nil .nil)) (.node (b14 π) (.node (b22 π) .nil .nil) (.node
    (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:159r,174r"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__init_tls", code, sig, ir⟩

noncomputable abbrev block_0x1100 : Nat := 0
noncomputable abbrev block_0x1120 : Nat := 1
noncomputable abbrev block_0x1127 : Nat := 2
noncomputable abbrev block_0x112f : Nat := 3
noncomputable abbrev block_0x1134 : Nat := 4
noncomputable abbrev block_0x113b : Nat := 5
noncomputable abbrev block_0x1140 : Nat := 6
noncomputable abbrev block_0x114c : Nat := 7
noncomputable abbrev block_0x1155 : Nat := 8
noncomputable abbrev block_0x115a : Nat := 9
noncomputable abbrev block_0x115f : Nat := 10
noncomputable abbrev block_0x1167 : Nat := 11
noncomputable abbrev block_0x1177 : Nat := 12
noncomputable abbrev block_0x118c : Nat := 13
noncomputable abbrev block_0x1195 : Nat := 14
noncomputable abbrev block_0x11d3 : Nat := 15
noncomputable abbrev block_0x11fe : Nat := 16
noncomputable abbrev block_0x1213 : Nat := 17
noncomputable abbrev block_0x1238 : Nat := 18
noncomputable abbrev block_0x1254 : Nat := 19
noncomputable abbrev block_0x1256 : Nat := 20
noncomputable abbrev block_0x1259 : Nat := 21
noncomputable abbrev block_0x125e : Nat := 22
noncomputable abbrev block_0x1279 : Nat := 23
noncomputable abbrev block_0x127d : Nat := 24
noncomputable abbrev block_0x127f : Nat := 25
noncomputable abbrev block_0x1286 : Nat := 26
noncomputable abbrev block_0x1299 : Nat := 27
noncomputable abbrev block_0x129b : Nat := 28
noncomputable abbrev block_0x12d4 : Nat := 29
noncomputable abbrev block_0x12ee : Nat := 30

theorem blocks_past (π : Placement) : ∀ b, 31 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 31 (by kernel_decide)

end LinuxUserProofs.Musl.InitTls.Generated.Fn.__init_tls
