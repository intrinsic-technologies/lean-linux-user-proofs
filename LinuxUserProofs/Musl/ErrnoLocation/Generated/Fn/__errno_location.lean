import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Seg
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC0, 0x34, 0xC3]
  instrs := [(0x0, 9), (0x9, 4), (0xd, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x9 .nil .nil) (.node 0xd .nil .nil))
  firsts := (.node 0x0 .nil .nil)

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 3] .nil .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fe .nil .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.fsBase] []) (.reg (.gpr 0))) #v[53]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 0) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.letOp (n := 57) (.out (π.pc code 1) (addR64Imm8Effect (π.pc code 1) 0 0x34) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (addR64Imm8Effect (π.pc code 1) 0 0x34) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 60) (.out (π.pc code 2) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 2) (ForAllInputs (DataRetPre (π.pc code 2))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62) (some ⟨59, by decide⟩)))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) .nil .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-2"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__errno_location", code, sig, ir⟩

noncomputable abbrev block_0x1000 : Nat := 0

theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location
