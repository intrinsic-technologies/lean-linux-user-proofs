import LinuxUserProofs.Musl.LibcStartInit.Proof
import LinuxUserProofs.Musl.InitLibc.Registered
import LinuxUserProofs.Musl.Exit.Proof

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated

structure Stage2Call (ε : Type := ExitCall) where
  args : CFG.Values Value Reg.count
  mem : KernelData
  entries : List (BitVec 64)
  hook : HookFootprint
  effects : HookEffects
  main : MainSpec
  mainLimit : Nat
  exitLimit : Nat
  exitCtx : CFG.Values Value Reg.count → KernelData → ε

def stage2Passed : List (Fin Reg.count) := [14, 15, 22, 39, 50, 51, 53]

namespace Stage2Call

variable {ε : Type} (c : Stage2Call ε)

abbrev rsp : BitVec 64 := c.args[4].get 64

abbrev mainAddr : BitVec 64 := c.args[7].get 64

noncomputable def ctxSize (img : Image KernelData) : Nat :=
  c.entries.length + c.exitLimit + ((img.fnAt c.mainAddr).map
    (fun g => callsBudget img g c.main.toCallsSpec c.mainLimit)).getD 0

theorem main_budget_le (img : Image KernelData) {g : Sym} (found : img.fnAt c.mainAddr = some g) :
    callsBudget img g c.main.toCallsSpec c.mainLimit ≤ c.ctxSize img := by
  simp [ctxSize, found]

abbrev argc : BitVec 32 := c.args[6].get 32

abbrev argv : BitVec 64 := c.args[2].get 64

def envp : BitVec 64 := c.argv + 8 * c.argc.signExtend 64 + 8

def writes : List Range :=
  [(c.rsp - 8, 8), (c.rsp - 16, 8), (c.rsp - 24, 8), (c.rsp - 32, 8), (c.rsp - 48, 8)]

structure AtStartInit (args' : CFG.Values Value Reg.count) (m' : KernelData) : Prop where
  nextPage : m'.backing.nextPage = c.mem.backing.nextPage
  rsp : args'[4] = ⟨64, c.rsp - 48⟩
  df : args'[22].get 1 = 0
  rbx : args'[3] = ⟨64, c.argc.signExtend 64⟩
  rbp : args'[5] = ⟨64, c.argv⟩
  r12 : args'[12] = ⟨64, c.mainAddr⟩
  r13 : args'[13] = ⟨64, c.envp⟩
  saved : VM.RegistersPreserved stage2Passed c.args args'
  ret : Readable m' (c.rsp - 48) 8
  retLow : (memLoad m' (c.rsp - 48) 64).toNat < Memory.userLimit
  kept : KeptApart.AfterTimers c.mem m' c.writes

structure AtMain (s : StartInitSyms) (args' : CFG.Values Value Reg.count) (m' : KernelData) : Prop where
  nextPage : m'.backing.nextPage = c.mem.backing.nextPage
  rdi : args'[7] = ⟨64, c.argc.setWidth 64⟩
  rsi : args'[6] = ⟨64, c.argv⟩
  rdx : args'[2] = ⟨64, c.envp⟩
  rsp : args'[4] = ⟨64, c.rsp - 48⟩
  df : args'[22].get 1 = 0
  rbx : args'[3] = ⟨64, c.argc.signExtend 64⟩
  rbp : args'[5] = ⟨64, c.argv⟩
  r12 : args'[12] = ⟨64, c.mainAddr⟩
  r13 : args'[13] = ⟨64, c.envp⟩
  saved : VM.RegistersPreserved stage2Passed c.args args'
  ret : Readable m' (c.rsp - 48) 8
  retLow : (memLoad m' (c.rsp - 48) 64).toNat < Memory.userLimit
  kept : ∃ t, CallsKeptApart c.mem m' t id
    (c.writes ++ [(c.rsp - 56, 8), (c.rsp - 64, 8), (c.rsp - 80, 8)] ++ c.hook.writesAt (c.rsp - 80))
  observed : c.effects.observe m' = c.effects.initResult s.init c.entries (c.effects.observe c.mem)

structure AtExit (o : CFG.Output Value KernelData Reg.count) (args'' : CFG.Values Value Reg.count)
    (m'' : KernelData) : Prop where
  nextPage : m''.backing.nextPage = o.store.backing.nextPage
  rdi : args''[7] = ⟨64, (o.values[0].get 32).setWidth 64⟩
  rsp : args''[4] = ⟨64, o.values[4].get 64 - 8⟩
  others : ∀ i : Fin Reg.count, i ≠ 7 → i ≠ 4 → args''[i] = o.values[i]
  ret : Readable m'' (o.values[4].get 64 - 8) 8
  retLow : (memLoad m'' (o.values[4].get 64 - 8) 64).toNat ≤ Memory.userLimit
  kept : ∃ t, CallsKeptApart o.store m'' t id [(o.values[4].get 64 - 8, 8)]

end Stage2Call

structure Stage2Ok (img : Image KernelData) (code : CodeMap) (s : StartInitSyms)
    (E : VM.CallsSpec) (c : Stage2Call E.Ctx) : Prop where
  df : c.args[22].get 1 = 0
  wide : ∀ i : Fin Reg.count, i ∈ [3, 5, 12, 13] → c.args[i] = ⟨64, c.args[i].get 64⟩
  aligned : (c.rsp + 8).toNat % 16 = 0
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  ret : Readable c.mem c.rsp 8
  retLow : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit
  written : ∀ w ∈ c.writes, Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2
  mainLow : c.mainAddr.toNat < Memory.userLimit
  frame : ∀ m m' t, Memory.space m = Memory.space c.mem →
    CallsKeptApart m m' t id c.writes → c.effects.observe m' = c.effects.observe m
  startInit : ∀ args' m', c.AtStartInit args' m' →
    LibcStartInitOk img code s ⟨args', m', c.entries, c.hook, c.effects⟩
  main : ∃ g, img.fnAt c.mainAddr = some g ∧ SatisfiesCalls img g c.main.toCallsSpec
  mainPre : ∀ args' m', c.AtMain s args' m' → c.main.pre args' m' ∧ c.main.size args' m' ≤ c.mainLimit
  mainReturns : ∀ args' m' o rs, c.AtMain s args' m' → c.main.post args' m' o rs →
    MainReturned code args' m' o
  exitPre : ∀ args' m' o rs args'' m'', c.AtMain s args' m' → c.main.post args' m' o rs →
    Stage2Call.AtExit o args'' m'' →
    E.pre (c.exitCtx args'' m'') args'' m'' ∧ E.size (c.exitCtx args'' m'') ≤ c.exitLimit

noncomputable def libcStartMainStage2Spec (img : Image KernelData) (s : StartInitSyms) (E : VM.CallsSpec) :
    VM.CallsSpec where
  Ctx := Stage2Call E.Ctx
  size c := c.ctxSize img
  pre c args m := args = c.args ∧ m = c.mem ∧ Stage2Ok img img.code s E c
  post _ _ _ := False
  exit c tid u rs := ∃ args' m', c.AtMain s args' m' ∧
    ((c.main.exit args' m' tid u rs ∧
        (ExitThread img tid (fun _ _ => True) u ∨ HltThread img tid (fun _ => True) u)) ∨
      ∃ o rs₁ args'' m'' rs₂, c.main.post args' m' o rs₁ ∧ Stage2Call.AtExit o args'' m'' ∧
        E.pre (c.exitCtx args'' m'') args'' m'' ∧ E.exit (c.exitCtx args'' m'') tid u rs₂ ∧
        rs = rs₁ ++ rs₂)

def stage2ExitSpec (img : Image KernelData) (π : Placement) : VM.CallsSpec :=
  exitSpec img (ExitSyms.of π)

def StartInitBounded (img : Image KernelData) (π : Placement) : Prop :=
  ∃ B : Nat → Nat, PureCallBound img "__libc_start_init" (libcStartInitSpec img (StartInitSyms.of π))
    (fun c => B c.entries.length)

@[vm_env "libc_start_main_stage2"]
def libcStartMainStage2Env : VmEnvironmentFragment KernelData where
  deployment := some StartInitBounded
  callees := [
    { name := "__libc_start_init", sig := FnSig.abi,
      spec := fun img π => libcStartInitSpec img (StartInitSyms.of π), source := ``libcStartInit_satisfies },
    { name := "exit", sig := FnSig.abi, spec := fun _ _ => callsOnlySpec,
      calls := some (fun img π => SatisfiesCalls img "exit" (stage2ExitSpec img π)),
      source := ``exit_satisfies }]

def LibcStartMainStage2Contract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "libc_start_main_stage2" = some ⟨Fn.libc_start_main_stage2.fn, π⟩ →
    Fn.libc_start_main_stage2.code.Placed π img.code →
    libcStartMainStage2Env.Linked π img.code → libcStartMainStage2Env.HoldsCalls img π →
    SatisfiesCalls img "libc_start_main_stage2"
      (libcStartMainStage2Spec img (StartInitSyms.of π) (stage2ExitSpec img π))

end LinuxUserProofs.Musl
