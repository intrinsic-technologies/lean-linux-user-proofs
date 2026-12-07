import LinuxUserProofs.Musl.Program
import LinuxUserProofs.Musl.Exit.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.Exit.Generated

structure ExitFiniSyms where
  start : BitVec 64
  stop : BitVec 64
  fini : BitVec 64

def ExitFiniSyms.of (π : Placement) : ExitFiniSyms where
  start := π.sym "__fini_array_start"
  stop := π.sym "__fini_array_end"
  fini := π.sym "_fini"

def exitFiniWrites (rsp : BitVec 64) (h : HookFootprint) : List Range :=
  [(rsp - 8, 8), (rsp - 16, 8), (rsp - 32, 8)] ++ h.writesAt (rsp - 32) ++ h.writesAt rsp

abbrev FinalizerEffects := HookEffects

def FinalizerEffects.result (E : FinalizerEffects) (entries : List (BitVec 64)) (fini : BitVec 64)
    (initial : Nat) : Nat :=
  E.applyHook fini (entries.foldr E.applyHook initial)

abbrev FinalizerEffects.spec (E : FinalizerEffects) := HookEffects.spec E

structure LibcExitFiniCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  entries : List (BitVec 64)
  hook : HookFootprint
  effects : FinalizerEffects

namespace LibcExitFiniCall

variable (c : LibcExitFiniCall) (s : ExitFiniSyms)

abbrev rsp : BitVec 64 := c.args[4].get 64

def pushes : List Range := [(c.rsp - 8, 8), (c.rsp - 16, 8), (c.rsp - 32, 8)]

def hookWrites : List Range := c.hook.writesAt (c.rsp - 32)

def finiWrites : List Range := c.hook.writesAt c.rsp

def arrayWords : List (BitVec 64) :=
  (List.range c.entries.length).map fun i => s.start + BitVec.ofNat 64 (8 * i)

def saved : List (BitVec 64) := [c.rsp - 16, c.rsp - 8, c.rsp] ++ c.arrayWords s

end LibcExitFiniCall

structure LibcExitFiniOk (img : Image KernelData) (code : CodeMap) (s : ExitFiniSyms)
    (c : LibcExitFiniCall) : Prop where
  df : c.args[22].get 1 = 0
  wide : RegsWide Activation.calleeSavedNumbers c.args
  aligned : (c.rsp + 8).toNat % 16 = 0
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  ret : Readable c.mem c.rsp 8
  retLow : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit
  pushes : ∀ w ∈ c.pushes, Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2
  fini : Satisfies img "_fini" (arrayFnSpec code c.hook)
  array : FiniArrayAt img code c.mem s.start s.stop c.entries c.hook
  hookWrites : ∀ w ∈ c.hookWrites ++ c.finiWrites, Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2
  hookReads : ∀ r ∈ c.hook.reads, Readable c.mem r.1 8 ∧ memLoad c.mem r.1 64 = r.2
  hookStack : c.hook.StackApart c.mem (c.rsp - 32)
  finiStack : c.hook.StackApart c.mem c.rsp
  pushesApart : ApartAll c.mem ([c.rsp] ++ c.arrayWords s ++ c.hook.reads.map Prod.fst) c.pushes
  hooksApart : ApartAll c.mem (c.saved s ++ c.hook.reads.map Prod.fst) c.hookWrites

  frame : ∀ m m', Memory.space m = Memory.space c.mem → KeptApart m m' c.pushes → c.effects.observe m' = c.effects.observe m
  entriesAct : ∀ a ∈ c.entries, ∃ g, img.fnAt a = some g ∧
    Satisfies img g (c.effects.spec a code c.hook)
  finiAct : Satisfies img "_fini" (c.effects.spec s.fini code c.hook)

def libcExitFiniSpec (img : Image KernelData) (s : ExitFiniSyms) : FnSpec KernelData where
  Ctx := LibcExitFiniCall
  pre c args m := args = c.args ∧ m = c.mem ∧ LibcExitFiniOk img img.code s c
  post c o := o.values[4] = ⟨64, c.rsp + 8⟩ ∧
    VM.RegistersPreserved calleeSaved c.args o.values ∧
    o.tag = some ⟨64, memLoad c.mem c.rsp 64⟩ ∧
    KeptApart c.mem o.store (exitFiniWrites c.rsp c.hook) ∧
    c.effects.observe o.store = c.effects.result c.entries s.fini (c.effects.observe c.mem)

@[vm_env "__libc_exit_fini"]
def libcExitFiniEnv : VmEnvironmentFragment KernelData where
  callees := []

def LibcExitFiniContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn, π⟩ →
    Fn.__libc_exit_fini.code.Placed π img.code →
    libcExitFiniEnv.Linked π img.code → libcExitFiniEnv.Holds img π →
    Satisfies img "__libc_exit_fini" (libcExitFiniSpec img (ExitFiniSyms.of π))

end LinuxUserProofs.Musl
