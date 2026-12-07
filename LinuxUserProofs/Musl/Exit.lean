import LinuxUserProofs.Musl.LibcExitFini.Proof
import LinuxUserProofs.VM.PureCallBound
import LinuxUserProofs.Musl.CopyTls
import LinuxUserProofs.Musl.Program
import LinuxUserProofs.Musl.InitLibc
import LinuxUserProofs.Musl.UnderscoreExit
import LinuxUserProofs.Musl.Exit.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.Exit.Generated

structure ExitSyms where
  lock : BitVec 64
  hook : BitVec 64
  fini : ExitFiniSyms

def ExitSyms.of (π : Placement) : ExitSyms where
  lock := π.sym "exit_lock.0"
  hook := π.sym "__funcs_on_exit"
  fini := ExitFiniSyms.of π

def DirectExitCall (code : CodeMap) (pc target : BitVec 64) : Prop :=
  let disp := (target - (pc + 5)).setWidth 32
  (pc + 5) + disp.signExtend 64 = target ∧
    (List.range 5).mapM (fun i => code.lookup (pc + BitVec.ofNat 64 i)) =
      some (encodeCallRel32 disp)

structure WeakExitHooks (img : Image KernelData) (s : ExitSyms) : Prop where
  dummy : ∃ π, img.entry "__funcs_on_exit" = some ⟨Fn.__funcs_on_exit.fn, π⟩ ∧
    (Entry.mk Fn.__funcs_on_exit.fn π).addr = s.hook
  calls : ∃ π, img.entry "exit" = some ⟨Fn.exit.fn, π⟩ ∧
    DirectExitCall img.code (π.pc Fn.exit.code 15) s.hook ∧
    DirectExitCall img.code (π.pc Fn.exit.code 18) s.hook
  fini : ∃ e, img.entry "_fini" = some e ∧ e.addr = s.fini.fini
  distinct : s.fini.fini ≠ s.hook

structure ExitCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  self : BitVec 64
  entries : List (BitVec 64)
  hook : HookFootprint
  effects : FinalizerEffects

def exitPassed : List (Fin Reg.count) := [5, 12, 13, 14, 15, 22, 39, 50, 51, 53]

namespace ExitCall

variable (c : ExitCall) (s : ExitSyms)

abbrev rsp : BitVec 64 := c.args[4].get 64

abbrev code : BitVec 32 := c.args[7].get 32

abbrev fs : BitVec 64 := c.args[53].get 64

def tid : BitVec 32 := memLoad c.mem (c.self + 0x30) 32

def writes : List Range := [(c.rsp - 8, 8), (c.rsp - 16, 8), (s.lock, 4)]

structure AtFini (args' : CFG.Values Value Reg.count) (m' : KernelData) : Prop where
  rsp : args'[4] = ⟨64, c.rsp - 16⟩
  df : args'[22].get 1 = 0
  rbx : args'[3] = ⟨64, c.code.setWidth 64⟩
  saved : VM.RegistersPreserved exitPassed c.args args'
  ret : Readable m' (c.rsp - 16) 8
  retLow : (memLoad m' (c.rsp - 16) 64).toNat < Memory.userLimit
  space : Memory.space m' = Memory.space c.mem
  kept : ∃ t, CallsKeptApart c.mem m' t id (c.writes s)

def status : Nat := (c.code.setWidth 8).toNat

end ExitCall

structure ExitOk (img : Image KernelData) (code : CodeMap) (s : ExitSyms) (c : ExitCall) : Prop where
  df : c.args[22].get 1 = 0
  wide : RegsWide Activation.calleeSavedNumbers c.args
  aligned : (c.rsp + 8).toNat % 16 = 0
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  push : ∀ w ∈ [(c.rsp - 8, 8), (c.rsp - 16, 8)], Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2
  self : Readable c.mem c.fs 8 ∧ memLoad c.mem c.fs 64 = c.self
  tid : Readable c.mem (c.self + 0x30) 4 ∧ c.tid ≠ 0
  unlocked : Readable c.mem s.lock 4 ∧ Writable code c.mem s.lock 4 ∧ memLoad c.mem s.lock 32 = 0
  lockInLine : InLine s.lock 4
  readsApart : ApartAll c.mem [c.fs, c.self + 0x30, s.lock] [(c.rsp - 8, 8)]
  ready : ∃ t, c.mem.current = some t ∧ ExitReady c.mem t
  hooks : WeakExitHooks img s
  frame : ∀ t m m', Memory.space m = Memory.space c.mem → CallsKeptApart m m' t id (c.writes s) →
    c.effects.observe m' = c.effects.observe m
  fini : ∀ args' m', c.AtFini s args' m' →
    LibcExitFiniOk img code s.fini ⟨args', m', c.entries, c.hook, c.effects⟩

def exitSpec (img : Image KernelData) (s : ExitSyms) : VM.CallsSpec where
  Ctx := ExitCall
  size c := c.entries.length
  pre c args m := args = c.args ∧ m = c.mem ∧ ExitOk img img.code s c
  post _ _ _ := False
  exit c tid u rs := rs = [] ∧ ExpiryLocal img.code u.cursor.body ∧
    ExitThread img tid (fun k st => st = c.status ∧
      c.effects.observe k = c.effects.result c.entries s.fini.fini (c.effects.observe c.mem) ∧
      CallsKeptApart c.mem k tid id (c.writes s ++ exitFiniWrites (c.rsp - 16) c.hook)) u

theorem funcsOnExit_bounded (img : Image KernelData) (π : Placement)
    (he : img.entry "__funcs_on_exit" = some ⟨Fn.__funcs_on_exit.fn, π⟩) :
    PureCallBound img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint) (fun _ => 1) :=
  retHook_bounded img _ π _ (Image.func_of_entry he)

@[vm_spec "__funcs_on_exit"]
theorem funcsOnExit_satisfies (img : Image KernelData) (π : Placement)
    (he : img.entry "__funcs_on_exit" = some ⟨Fn.__funcs_on_exit.fn, π⟩) :
    Satisfies img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint) :=
  retHook_satisfies img _ π _ (Image.func_of_entry he)

def ExitDeployed (img : Image KernelData) (π : Placement) : Prop :=
  (∃ n, PureCallBound img "__funcs_on_exit" (arrayFnSpec img.code emptyFootprint) (fun _ => n)) ∧
  ∃ B : Nat → Nat, PureCallBound img "__libc_exit_fini" (libcExitFiniSpec img (ExitFiniSyms.of π))
    (fun c => B c.entries.length)

@[vm_env "exit"]
def exitEnv : VmEnvironmentFragment KernelData where
  deployment := some ExitDeployed
  callees := [
    { name := "__funcs_on_exit", sig := FnSig.abi,
      spec := fun img _ => arrayFnSpec img.code emptyFootprint, source := ``funcsOnExit_satisfies },
    { name := "__libc_exit_fini", sig := FnSig.abi,
      spec := fun img π => libcExitFiniSpec img (ExitFiniSyms.of π), source := ``libcExitFini_satisfies },
    { name := "_Exit", sig := FnSig.abi, spec := fun _ _ => callsOnlySpec,
      calls := some (fun img _ => SatisfiesCalls img "_Exit" (underscoreExitSpec img)),
      source := ``underscoreExit_satisfies }]

def ExitContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "exit" = some ⟨Fn.exit.fn, π⟩ →
    Fn.exit.code.Placed π img.code →
    exitEnv.Linked π img.code → exitEnv.HoldsCalls img π →
    SatisfiesCalls img "exit" (exitSpec img (ExitSyms.of π))

example : Fn.exit.code.relocs.map (·.sym) =
    ["exit_lock.0", "__funcs_on_exit", "__libc_exit_fini", "__funcs_on_exit", "_Exit"] := by
  decide

example : Fn.__libc_exit_fini.code.relocs.map (·.sym) =
    ["__fini_array_end", "__fini_array_start", "_fini"] := by decide

example : Fn.__funcs_on_exit.code.bytes = [0xC3] ∧ Fn.__funcs_on_exit.code.relocs = [] := by decide

example : Fn.exit.code.instrs.getLast? = some (0x46, 0) ∧ Fn.exit.code.bytes.length = 0x46 := by
  decide

example (img : Image KernelData) (s : ExitSyms) (c) (o) (rs) : ¬(exitSpec img s).post c o rs := id

example (c : ExitCall) (h : c.args[7].get 32 = 256) : c.status = 0 := by
  simp [ExitCall.status, h]

example (c : ExitCall) (h : c.args[7].get 32 = BitVec.ofInt 32 (-1)) : c.status = 255 := by
  simp [ExitCall.status, h]

example (img : Image KernelData) (a : BitVec 64) (fs : ExitFiniSyms) (h : fs.fini = a) :
    ¬WeakExitHooks img ⟨0, a, fs⟩ := by
  exact fun hooks => hooks.distinct h

example (img : Image KernelData) (code : CodeMap) (m : KernelData) (a b : BitVec 64)
    (h : HookFootprint) (hf : FiniArrayAt img code m a b [] h) : b = a := by
  obtain ⟨hb, -⟩ := hf
  simpa using hb

end LinuxUserProofs.Musl
