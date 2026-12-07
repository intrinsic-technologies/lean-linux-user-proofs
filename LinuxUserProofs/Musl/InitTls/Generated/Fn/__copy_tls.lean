import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.InitTls.Generated.Fn.__copy_tls

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x41, 0x55, 0x49, 0x89, 0xFD, 0x41, 0x54, 0x55, 0x48, 0x8D, 0x6F, 0x08, 0x53, 0x48, 0x83, 0xEC,
    0x08, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x1D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x84, 0x07, 0x38, 0xFF, 0xFF, 0xFF, 0x49, 0xF7,
    0xDC, 0x49, 0x21, 0xC4, 0xEB, 0x26, 0x4C, 0x89, 0xE0, 0x48, 0x2B, 0x43, 0x28, 0x4C, 0x89, 0xE7,
    0x48, 0x83, 0xC5, 0x08, 0x48, 0x89, 0x45, 0xF8, 0x48, 0x8B, 0x53, 0x10, 0x48, 0x8B, 0x73, 0x08,
    0x48, 0x2B, 0x7B, 0x28, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x1B, 0x48, 0x85, 0xDB, 0x75,
    0xD5, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0x45, 0x00, 0x4C, 0x89, 0xE0, 0x4D,
    0x89, 0x6C, 0x24, 0x08, 0x48, 0x83, 0xC4, 0x08, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0xC3]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 1), (0x8, 4), (0xc, 1), (0xd, 4), (0x11, 7),
    (0x18, 7), (0x1f, 7), (0x26, 8), (0x2e, 3), (0x31, 3), (0x34, 2), (0x36, 3), (0x39, 4),
    (0x3d, 3), (0x40, 4), (0x44, 4), (0x48, 4), (0x4c, 4), (0x50, 4), (0x54, 5), (0x59, 3),
    (0x5c, 3), (0x5f, 2), (0x61, 7), (0x68, 4), (0x6c, 3), (0x6f, 5), (0x74, 4), (0x78, 1),
    (0x79, 1), (0x7a, 2), (0x7c, 2), (0x7e, 1)]
  relocs := [⟨0x14, .pc32, "__libc", 20⟩, ⟨0x1b, .pc32, "__libc", 28⟩, ⟨0x22, .pc32, "__libc", 12⟩,
    ⟨0x55, .plt32, "memcpy", (-4)⟩, ⟨0x64, .pc32, "__libc", 36⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x11 (.node 0x39 (.node 0x78 .nil .nil) .nil)
    (.node 0x59 .nil .nil)) (.node 0x2e (.node 0x48 (.node 0x7e .nil .nil) .nil)
    (.node 0x68 .nil .nil))) (.node 0xc (.node 0x1f (.node 0x40 (.node 0x7a .nil .nil) .nil)
    (.node 0x5f .nil .nil)) (.node 0x34 (.node 0x50 .nil .nil) (.node 0x6f .nil .nil))))
    (.node 0x5 (.node 0x8 (.node 0x18 (.node 0x3d (.node 0x79 .nil .nil) .nil)
    (.node 0x5c .nil .nil)) (.node 0x31 (.node 0x4c .nil .nil) (.node 0x6c .nil .nil))) (.node 0xd
    (.node 0x26 (.node 0x44 (.node 0x7c .nil .nil) .nil) (.node 0x61 .nil .nil)) (.node 0x36
    (.node 0x54 .nil .nil) (.node 0x74 .nil .nil)))))
  firsts := (.node 0x0 (.node 0xe (.node 0x18 .nil .nil) .nil) (.node 0x17
    (.node 0x1a .nil .nil) .nil))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] (.node [2, 2, 2, 2, 1, 2, 2, 2, 3]
    (.node [2, 1] .nil .nil) .nil) (.node [2]
    (.node [2, 1, 2, 1, 2, 3, 3, 3, 3, 3] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f33a (.node 0x6c00807fc0f3fe .nil .nil) .nil)
    (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f3d6 .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (movR64M64Effect (π.pc code 26) 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 26) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 26) 0 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 27) 0 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 58) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 29) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 29) 13 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 13, .gpr 12] [])) #v[13, 12]
    (.letOp (n := 61) (.out (π.pc code 30) (addR64Imm8Effect (π.pc code 30) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (addR64Imm8Effect (π.pc code 30) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 31) (ForAllInputs (DataPopPre (π.pc code 31))) (popR64Effect (π.pc code 31) 1 3) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 32) (ForAllInputs (DataPopPre (π.pc code 32))) (popR64Effect (π.pc code 32) 1 5) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 2 12) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 2 13) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 35) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 35) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 35) (ForAllInputs (DataRetPre (π.pc code 35))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 58), (1, 1), (2, 2), (3, 63), (4, 76), (5, 66), (6, 6), (7, 7), (8, 8), (9, 9), (12, 69), (13, 72), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (testR64R64Effect (π.pc code 24) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (testR64R64Effect (π.pc code 24) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (movR64M64Effect (π.pc code 23) 3 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 23) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 23) 3 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 3, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 15) (subR64M64Effect (π.pc code 15) 0 (.base 3 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 3] []) (.reg (.gpr 0))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 15) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 15) 0 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 17) (addR64Imm8Effect (π.pc code 17) 5 0x8) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (addR64Imm8Effect (π.pc code 17) 5 0x8) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 63) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.base 5 (.d8 0xf8)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 18) 0 (.base 5 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[57, 61]
    (.letOp (n := 64) (.out (π.pc code 19) (movR64M64Effect (π.pc code 19) 2 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 65) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 19) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 19) 2 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 66) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 6 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 67) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 20) 6 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 68) (.out (π.pc code 21) (subR64M64Effect (π.pc code 21) 7 (.base 3 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 3] []) (.reg (.gpr 7))) #v[59, 3]
    (.letOp (n := 69) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 21) 7 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 7, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 70) (.out (π.pc code 22) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 23)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 22) (ForAllInputs (DataPushPre (π.pc code 22))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 23)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 23⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 57), (1, 1), (2, 64), (3, 3), (4, 70), (5, 61), (6, 66), (7, 68), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[4, 13]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[4, 13]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[55, 12]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[59, 5]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[59, 5]
    (.letOp (n := 63) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 5 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 5 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[61, 3]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x8) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 7) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 7) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 12 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 8) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 8) 12 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64M64Effect (π.pc code 9) 3 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 9) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 9) 3 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.out (π.pc code 10) (leaR64Effect (π.pc code 10) 0 (.sib 7 (some 0) 0 (.d32 0xffffff38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7, .gpr 0] []) (.reg (.gpr 0))) #v[7, 69]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (leaR64Effect (π.pc code 10) 0 (.sib 7 (some 0) 0 (.d32 0xffffff38))) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 69]
    (.letOp (n := 77) (.out (π.pc code 11) (negR64Effect (π.pc code 11) 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[71]
    (.letOp (n := 78) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (negR64Effect (π.pc code 11) 12) (Reg.operands [.gpr 12] [])) #v[71]
    (.letOp (n := 79) (.out (π.pc code 12) (andR64R64Effect (π.pc code 12) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[77, 75]
    (.letOp (n := 80) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (andR64R64Effect (π.pc code 12) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[77, 75]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 75), (1, 1), (2, 2), (3, 73), (4, 67), (5, 63), (6, 6), (7, 7), (8, 8), (9, 9), (12, 79), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) (.node
    (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-5:54r"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__copy_tls", code, sig, ir⟩

noncomputable abbrev block_0x1081 : Nat := 0
noncomputable abbrev block_0x10b7 : Nat := 1
noncomputable abbrev block_0x10da : Nat := 2
noncomputable abbrev block_0x10dd : Nat := 3
noncomputable abbrev block_0x10e2 : Nat := 4

theorem blocks_past (π : Placement) : ∀ b, 5 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 5 (by kernel_decide)

end LinuxUserProofs.Musl.InitTls.Generated.Fn.__copy_tls
