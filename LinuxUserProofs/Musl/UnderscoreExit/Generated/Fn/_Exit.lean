import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x48, 0x63, 0xFF, 0xB8, 0xE7, 0x00, 0x00, 0x00, 0x0F, 0x05, 0xBA, 0x3C, 0x00, 0x00, 0x00, 0x48,
    0x89, 0xD0, 0x0F, 0x05, 0xEB, 0xF9]
  instrs := [(0x0, 3), (0x3, 5), (0x8, 2), (0xa, 5), (0xf, 3), (0x12, 2), (0x14, 2)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xa .nil .nil) (.node 0x12 .nil .nil)) (.node 0x8
    (.node 0xf .nil .nil) (.node 0x14 .nil .nil)))
  firsts := (.node 0x0 (.node 0x2 (.node 0x4 .nil .nil) (.node 0x6 .nil .nil)) (.node 0x3
    (.node 0x5 .nil .nil) .nil))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2] (.node [0] (.node [2] .nil .nil) (.node [0] .nil .nil)) (.node [2]
    (.node [0] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x3c4 (.node 0x3c5 (.node 0x7c4 .nil .nil) (.node 0x7c4 .nil .nil)) (.node 0x7c0
    (.node 0x7c5 .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b5 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 3, RegMap.args (entryMap (live 5)) 55⟩)

@[cfg_block] noncomputable def b4 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 5, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 55), (2, 2), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (movR32Imm32Effect (π.pc code 3) 5 2 0x3c) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32Imm32Effect (π.pc code 3) 5 2 0x3c) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(2, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10)] 57⟩)))

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 1)) 55⟩ { target := .local 2, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movsxdR64R32Effect (π.pc code 0) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movsxdR64R32Effect (π.pc code 0) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 0 0xe7) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 0 0xe7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 57), (2, 2), (6, 6), (7, 55), (8, 8), (9, 9)] 59⟩)))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-2"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"_Exit", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0
noncomputable abbrev block_0x1008 : Nat := 1
noncomputable abbrev block_0x100a : Nat := 2
noncomputable abbrev block_0x100f : Nat := 3
noncomputable abbrev block_0x1012 : Nat := 4
noncomputable abbrev block_0x1014 : Nat := 5

theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit
