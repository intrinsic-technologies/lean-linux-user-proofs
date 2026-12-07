import LinuxUserProofs.Musl.Program
import LinuxUserProofs.Musl.LibcStartMain.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated

structure StartInitSyms where
  start : BitVec 64
  stop : BitVec 64
  init : BitVec 64

def StartInitSyms.of (π : Placement) : StartInitSyms where
  start := π.sym "__init_array_start"
  stop := π.sym "__init_array_end"
  init := π.sym "_init"

structure LibcStartInitCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  entries : List (BitVec 64)
  hook : HookFootprint
  effects : HookEffects

namespace LibcStartInitCall

variable (c : LibcStartInitCall) (s : StartInitSyms)

abbrev rsp : BitVec 64 := c.args[4].get 64

def pushes : List Range := [(c.rsp - 8, 8), (c.rsp - 16, 8), (c.rsp - 32, 8)]

def hookWrites : List Range := c.hook.writesAt (c.rsp - 32)

def arrayWords : List (BitVec 64) :=
  (List.range c.entries.length).map fun i => s.start + BitVec.ofNat 64 (8 * i)

def saved : List (BitVec 64) := [c.rsp - 16, c.rsp - 8, c.rsp] ++ c.arrayWords s

end LibcStartInitCall

structure LibcStartInitOk (img : Image KernelData) (code : CodeMap) (s : StartInitSyms)
    (c : LibcStartInitCall) : Prop where
  df : c.args[22].get 1 = 0
  wide : RegsWide Activation.calleeSavedNumbers c.args
  aligned : (c.rsp + 8).toNat % 16 = 0
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  ret : Readable c.mem c.rsp 8
  retLow : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit
  pushes : ∀ w ∈ c.pushes, Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2
  init : Satisfies img "_init" (c.effects.spec s.init code c.hook)
  entriesAct : ∀ a ∈ c.entries, ∃ g, img.fnAt a = some g ∧
    Satisfies img g (c.effects.spec a code c.hook)
  frame : ∀ m m', Memory.space m = Memory.space c.mem → KeptApart m m' c.pushes →
    c.effects.observe m' = c.effects.observe m
  array : InitArrayAt img code c.mem s.start s.stop c.entries c.hook
  hookWrites : ∀ w ∈ c.hookWrites, Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2
  hookReads : ∀ r ∈ c.hook.reads, Readable c.mem r.1 8 ∧ memLoad c.mem r.1 64 = r.2
  hookStack : c.hook.StackApart c.mem (c.rsp - 32)
  pushesApart : ApartAll c.mem ([c.rsp] ++ c.arrayWords s ++ c.hook.reads.map Prod.fst) c.pushes
  hooksApart : ApartAll c.mem (c.saved s ++ c.hook.reads.map Prod.fst) c.hookWrites

def libcStartInitSpec (img : Image KernelData) (s : StartInitSyms) : FnSpec KernelData where
  Ctx := LibcStartInitCall
  pre c args m := args = c.args ∧ m = c.mem ∧ LibcStartInitOk img img.code s c
  post c o := o.values[4] = ⟨64, c.rsp + 8⟩ ∧
    VM.RegistersPreserved calleeSaved c.args o.values ∧
    o.tag = some ⟨64, memLoad c.mem c.rsp 64⟩ ∧
    KeptApart c.mem o.store (c.pushes ++ c.hookWrites) ∧
    c.effects.observe o.store = c.effects.initResult s.init c.entries (c.effects.observe c.mem)

@[vm_env "__libc_start_init"]
def libcStartInitEnv : VmEnvironmentFragment KernelData where
  callees := []

def LibcStartInitContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "__libc_start_init" = some ⟨Fn.__libc_start_init.fn, π⟩ →
    Fn.__libc_start_init.code.Placed π img.code →
    libcStartInitEnv.Linked π img.code → libcStartInitEnv.Holds img π →
    Satisfies img "__libc_start_init" (libcStartInitSpec img (StartInitSyms.of π))

end LinuxUserProofs.Musl
