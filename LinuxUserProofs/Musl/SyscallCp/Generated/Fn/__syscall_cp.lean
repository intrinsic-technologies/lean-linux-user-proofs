import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Registry
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.SyscallCp.Generated.Fn.__syscall_cp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

def code : FuncCode where
  bytes := [0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 5)]
  relocs := [⟨0x1, .plt32, "__syscall_cp_c", (-4)⟩]
  links := []
  offsets := (.node 0x0 .nil .nil)
  firsts := (.node 0x0 .nil .nil)

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [0] .nil .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3ff .nil .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b0 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.fn "__syscall_cp_c", RegMap.args (entryMap (live 0)) 55⟩)

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) .nil .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

@[vm_fn "vm-2"] noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__syscall_cp", code, sig, ir⟩

noncomputable abbrev block_0x101a : Nat := 0

theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end LinuxUserProofs.Musl.SyscallCp.Generated.Fn.__syscall_cp
