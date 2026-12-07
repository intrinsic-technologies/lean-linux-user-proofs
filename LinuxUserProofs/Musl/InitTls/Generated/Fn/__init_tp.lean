import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movups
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

namespace LinuxUserProofs.Musl.InitTls.Generated.Fn.__init_tp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x53, 0x66, 0x48, 0x0F, 0x6E, 0xC7, 0x48, 0x89, 0xFB, 0x66, 0x0F, 0x6C, 0xC0, 0x48, 0x83, 0xEC,
    0x10, 0x48, 0x89, 0x3F, 0x0F, 0x29, 0x04, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x78,
    0x59, 0x75, 0x07, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x01, 0xC7, 0x43, 0x38, 0x02, 0x00, 0x00,
    0x00, 0xB8, 0xDA, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x89,
    0x43, 0x30, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x0C, 0x24, 0x48, 0x89,
    0x83, 0xA8, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x83, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x83, 0x88,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x4B, 0x10, 0x48, 0x89,
    0x43, 0x20, 0x31, 0xC0, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0xC3, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xEB,
    0xF3]
  instrs := [(0x0, 1), (0x1, 5), (0x6, 3), (0x9, 4), (0xd, 4), (0x11, 3), (0x14, 4), (0x18, 5),
    (0x1d, 2), (0x1f, 2), (0x21, 2), (0x23, 7), (0x2a, 7), (0x31, 5), (0x36, 7), (0x3d, 2),
    (0x3f, 3), (0x42, 7), (0x49, 5), (0x4e, 7), (0x55, 7), (0x5c, 7), (0x63, 7), (0x6a, 4),
    (0x6e, 4), (0x72, 2), (0x74, 4), (0x78, 1), (0x79, 1), (0x7a, 5), (0x7f, 2)]
  relocs := [⟨0x19, .plt32, "__set_thread_area", (-4)⟩, ⟨0x25, .pc32, "__libc", (-5)⟩,
    ⟨0x39, .pc32, "__thread_list_lock", (-4)⟩, ⟨0x45, .pc32, "__libc", 52⟩,
    ⟨0x66, .pc32, "__sysinfo", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x9 (.node 0x18 (.node 0x3d .nil .nil)
    (.node 0x6a .nil .nil)) (.node 0x23 (.node 0x4e .nil .nil) (.node 0x78 .nil .nil)))
    (.node 0x11 (.node 0x1f (.node 0x42 .nil .nil) (.node 0x72 .nil .nil)) (.node 0x31
    (.node 0x5c .nil .nil) (.node 0x7a .nil .nil)))) (.node 0x6 (.node 0xd (.node 0x1d
    (.node 0x3f .nil .nil) (.node 0x6e .nil .nil)) (.node 0x2a (.node 0x55 .nil .nil)
    (.node 0x79 .nil .nil))) (.node 0x14 (.node 0x21 (.node 0x49 .nil .nil)
    (.node 0x74 .nil .nil)) (.node 0x36 (.node 0x63 .nil .nil) (.node 0x7f .nil .nil)))))
  firsts := (.node 0x0 (.node 0x8 (.node 0xb (.node 0x1a .nil .nil) .nil) (.node 0xf .nil .nil))
    (.node 0xa (.node 0xc (.node 0x1d .nil .nil) .nil) (.node 0x10 .nil .nil)))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 1, 1, 3] (.node [3, 1] (.node [1] (.node [2, 3, 3] .nil .nil) .nil)
    (.node [0] .nil .nil)) (.node [1] (.node [1, 2, 2] (.node [2, 0] .nil .nil) .nil)
    (.node [1, 2, 2, 1, 2, 1, 2, 1, 1, 2] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807f40f3ff (.node 0x6c00807fc0f3ff (.node 0x6c00807ec0f37c
    (.node 0x6c00807fc0f3f7 .nil .nil) .nil) (.node 0x6c00807ec0f3fd .nil .nil))
    (.node 0x6c00807ec8f37c (.node 0x6c00807ec0f37c (.node 0x6c00807fc0f3f6 .nil .nil) .nil)
    (.node 0x6c00807ec0f3ff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (movR32Imm32Effect (π.pc code 29) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR32Imm32Effect (π.pc code 29) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (addR64Imm8Effect (π.pc code 26) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm8Effect (π.pc code 26) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 27) (popR64Effect (π.pc code 27) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 27) (popR64Effect (π.pc code 27) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 27) (ForAllInputs (DataPopPre (π.pc code 27))) (popR64Effect (π.pc code 27) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 28) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 28) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 28) (ForAllInputs (DataRetPre (π.pc code 28))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.base 3 (.d8 0x30)) s ((π.pc code 16) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 16) 0 (.base 3 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 56) (.out (π.pc code 17) (leaR64Effect (π.pc code 17) 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (leaR64Effect (π.pc code 17) 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 18) (movdqaXmmM128Effect (π.pc code 18) 5 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 18) (ForAllInputs (DataAlignedLoadPre (π.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 18) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (π.pc code 18) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.base 3 (.d32 0xa8)) s ((π.pc code 19) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 19) 0 (.base 3 (.d32 0xa8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[56, 3]
    (.letOp (n := 61) (.out (π.pc code 20) (leaR64Effect (π.pc code 20) 0 (.base 3 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR64Effect (π.pc code 20) 0 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.base 3 (.d32 0x88)) s ((π.pc code 21) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 21) 0 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 64) (.out (π.pc code 22) (movR64M64Effect (π.pc code 22) 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 22) (ForAllInputs (DataLoadPre (π.pc code 22) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 22) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 22) 0 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 23) 4 1 (.base 3 (.d8 0x10))) (Reg.operands [.xmm 1, .gpr 3] [])) #v[58, 3]
    (.letOp (n := 67) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 24) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 24) 0 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[64, 3]
    (.letOp (n := 68) (.out (π.pc code 25) (xorR32R32Effect (π.pc code 25) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 69) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (xorR32R32Effect (π.pc code 25) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b5 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 5)) 55⟩ { target := .local 6, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 12) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 12) 7 (.base 3 (.d8 0x38)) 0x2) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 13) (movR32Imm32Effect (π.pc code 13) 5 0 0xda) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR32Imm32Effect (π.pc code 13) 5 0 0xda) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 7 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 7 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 11) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 11) (.rip (π.rel32 code 1)) 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 4, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b2 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 4, RegMap.args (entryMap (live 2)) 56⟩ ⟨.local 3, RegMap.args (entryMap (live 2)) 56⟩))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (testR32R32Effect (π.pc code 8) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 8) (testR32R32Effect (π.pc code 8) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR32R32Effect (π.pc code 8) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 58) (.pure (condOp 8)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movqXmmR64Effect (π.pc code 1) 5 0 7) (EffectPart.reads (.reg (.xmm 0)) [.gpr 7] []) (.reg (.xmm 0))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movqXmmR64Effect (π.pc code 1) 5 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (punpcklqdqXmmXmmEffect (π.pc code 3) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (punpcklqdqXmmXmmEffect (π.pc code 3) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[57, 57]
    (.letOp (n := 63) (.out (π.pc code 4) (subR64Imm8Effect (π.pc code 4) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (subR64Imm8Effect (π.pc code 4) 4 0x10) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 65) (.exec (π.pc code 5) (ForAllInputs (DataStorePre (π.pc code 5) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 5) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 5) 7 (.base 7 .none)) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 66) (.exec (π.pc code 6) (ForAllInputs (DataAlignedStorePre (π.pc code 6) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 6) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (π.pc code 6) 4 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[61, 63]
    (.letOp (n := 67) (.out (π.pc code 7) (callEffect (fun _ => (π.sym "__set_thread_area")) (π.pc code 8)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (callEffect (fun _ => (π.sym "__set_thread_area")) (π.pc code 8)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 69) (.const ⟨64, π.pc code 8⟩) #v[]
    (.terminate (.call ⟨.fn "__set_thread_area", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:18r"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__init_tp", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0
noncomputable abbrev block_0x101d : Nat := 1
noncomputable abbrev block_0x1021 : Nat := 2
noncomputable abbrev block_0x1023 : Nat := 3
noncomputable abbrev block_0x102a : Nat := 4
noncomputable abbrev block_0x103d : Nat := 5
noncomputable abbrev block_0x103f : Nat := 6
noncomputable abbrev block_0x1074 : Nat := 7
noncomputable abbrev block_0x107a : Nat := 8

theorem blocks_past (π : Placement) : ∀ b, 9 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 9 (by kernel_decide)

end LinuxUserProofs.Musl.InitTls.Generated.Fn.__init_tp
