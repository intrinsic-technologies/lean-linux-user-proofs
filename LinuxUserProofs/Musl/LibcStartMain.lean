import LinuxUserProofs.Musl.LibcStartMain.Stage2Proof

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated

structure LibcStartMainSyms where
  libc : InitLibcSyms
  init : StartInitSyms

def LibcStartMainSyms.of (π : Placement) : LibcStartMainSyms where
  libc := InitLibcSyms.of π
  init := StartInitSyms.of π

structure LibcStartMainCall (ε : Type := ExitCall) where
  args : CFG.Values Value Reg.count
  mem : KernelData
  argvs : List (BitVec 64)
  envs : List (BitVec 64)
  aux : List (Nat × Nat)
  name : List UInt8
  phdrs : List Phdr
  entries : List (BitVec 64)
  hook : HookFootprint
  effects : HookEffects
  main : MainSpec
  mainLimit : Nat
  exitLimit : Nat
  exitCtx : CFG.Values Value Reg.count → KernelData → ε

namespace LibcStartMainCall

variable {ε : Type} (c : LibcStartMainCall ε)

abbrev rsp : BitVec 64 := c.args[4].get 64

abbrev mainAddr : BitVec 64 := c.args[7].get 64

abbrev argc : BitVec 32 := c.args[6].get 32

abbrev argv : BitVec 64 := c.args[2].get 64

def envp : BitVec 64 := c.argv + 8 * c.argc.signExtend 64 + 8

def savedWords : List (BitVec 64) := [c.rsp - 8, c.rsp - 16, c.rsp - 24]

def pushes : List Range := [(c.rsp - 8, 8), (c.rsp - 16, 8), (c.rsp - 24, 8)]

def writes : List Range := c.pushes ++ [(c.rsp - 32, 8)]

def initLibcCall (args' : CFG.Values Value Reg.count) (m' : KernelData) : InitLibcCall :=
  ⟨args', m', c.envs, c.aux, c.name, c.phdrs⟩

def stage2Call (args'' : CFG.Values Value Reg.count) (m'' : KernelData) : Stage2Call ε :=
  ⟨args'', m'', c.entries, c.hook, c.effects, c.main, c.mainLimit, c.exitLimit, c.exitCtx⟩

structure AtInitLibc (args' : CFG.Values Value Reg.count) (m' : KernelData) : Prop where
  unmapped : UnmappedKept c.mem m'
  rdi : args'[7] = ⟨64, c.envp⟩
  rsi : args'[6] = ⟨64, memLoad c.mem c.argv 64⟩
  rsp : args'[4] = ⟨64, c.rsp - 32⟩
  df : args'[22].get 1 = 0
  r12 : args'[12] = ⟨64, c.mainAddr⟩
  rbp : args'[5] = ⟨64, c.argc.signExtend 64⟩
  rbx : args'[3] = ⟨64, c.argv⟩
  saved : VM.RegistersPreserved [13, 14, 15, 22, 39, 50, 51, 53] c.args args'
  ret : Readable m' (c.rsp - 32) 8
  retLow : (memLoad m' (c.rsp - 32) 64).toNat < Memory.userLimit
  kept : KeptApart.AfterTimers c.mem m' c.writes

structure AtStage2 (o : CFG.Output Value KernelData Reg.count) (args'' : CFG.Values Value Reg.count)
    (m'' : KernelData) : Prop where
  unmapped : UnmappedKept o.store m''
  rdi : args''[7] = ⟨64, c.mainAddr⟩
  rsi : args''[6] = ⟨64, c.argc.setWidth 64⟩
  rdx : args''[2] = ⟨64, c.argv⟩
  rsp : args''[4] = ⟨64, c.rsp⟩
  restored : VM.RegistersPreserved [3, 5, 12] c.args args''
  saved : VM.RegistersPreserved [13, 14, 15, 22, 39, 50, 51, 53] o.values args''
  kept : ∃ t, CallsKeptApart o.store m'' t id []

variable {c} in
theorem AtInitLibc.nextPage {args m} (h : c.AtInitLibc args m) :
    m.backing.nextPage = c.mem.backing.nextPage :=
  h.unmapped.2.1

variable {c} in
theorem AtStage2.nextPage {o args m} (h : c.AtStage2 o args m) :
    m.backing.nextPage = o.store.backing.nextPage :=
  h.unmapped.2.1

theorem stage2_unmapped {args' m' o args'' m''} (hi : c.AtInitLibc args' m')
    (run : UnmappedKept m' o.store) (hs : c.AtStage2 o args'' m'') : UnmappedKept c.mem m'' :=
  (hi.unmapped.trans run).trans hs.unmapped

theorem stage2Call_size (img : Image KernelData) {o args m} (h : c.AtStage2 o args m) :
    (c.stage2Call args m).ctxSize img = (c.stage2Call c.args c.mem).ctxSize img := by
  have ha : args[7].get 64 = c.mainAddr := by rw [h.rdi]; rfl
  simp only [Stage2Call.ctxSize, Stage2Call.mainAddr, stage2Call, ha]

end LibcStartMainCall

structure LibcStartMainOk (img : Image KernelData) (code : CodeMap) (s : LibcStartMainSyms)
    (E : VM.CallsSpec) (c : LibcStartMainCall E.Ctx)
    (libcOk : InitLibcCall → Prop := fun l => InitLibcOk s.libc code l)
    (libcPost : InitLibcCall → CFG.Output Value KernelData Reg.count →
      List (KernelState × Decision) → Prop := fun l => (initLibcSpec img s.libc).post l)
    (libcRun : KernelData → KernelData → Prop := UnmappedKept)
    (frame : InitLibcCall → List (BitVec 64) → Prop := fun l w => l.CallerFrame s.libc w) :
    Prop where
  df : c.args[22].get 1 = 0
  wide : ∀ i : Fin Reg.count, i ∈ [3, 5, 12] → c.args[i] = ⟨64, c.args[i].get 64⟩
  aligned : (c.rsp + 8).toNat % 16 = 0
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  ret : Readable c.mem c.rsp 8
  retLow : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit
  written : ∀ w ∈ c.writes, Readable c.mem w.1 w.2 ∧ Writable code c.mem w.1 w.2
  argv : PointersAt c.mem c.argv c.argvs
  argvApart : ∀ w ∈ c.pushes, Apart c.mem c.argv 8 w.1 w.2
  stackApart : c.writes.Pairwise (fun a b => Apart c.mem a.1 a.2 b.1 b.2)
  savedApart : ∀ args m, c.AtInitLibc args m → frame (c.initLibcCall args m) c.savedWords
  argc : c.argc = BitVec.ofNat 32 c.argvs.length ∧ c.argvs.length < 2 ^ 31
  initLibc : ∀ args' m', c.AtInitLibc args' m' → libcOk (c.initLibcCall args' m')
  stage2 : ∀ args' m' o rs args'' m'', c.AtInitLibc args' m' →
    libcPost (c.initLibcCall args' m') o rs → libcRun m' o.store →
    c.AtStage2 o args'' m'' → Stage2Ok img code s.init E (c.stage2Call args'' m'')

theorem LibcStartMainOk.tlsBuiltin {img code s E c} (ok : LibcStartMainOk img code s E c)
    {args m} (h : c.AtInitLibc args m) : StartupTlsBuiltin s.libc (c.initLibcCall args m) :=
  (ok.initLibc args m h).tlsBuiltin

theorem LibcStartMainOk.argv_after_pushes {img code s E c} {libcOk libcPost libcRun frame}
    (ok : LibcStartMainOk img code s E c libcOk libcPost libcRun frame) :
    memLoad (memStore (memStore (memStore c.mem (c.rsp - 8) (c.args[12].get 64))
      (c.rsp - 16) (c.args[5].get 64)) (c.rsp - 24) (c.args[3].get 64)) c.argv 64 =
      memLoad c.mem c.argv 64 := by
  have frame := ((KeptApart.store c.mem (c.rsp - 8) (c.args[12].get 64)).trans
    (KeptApart.store _ (c.rsp - 16) (c.args[5].get 64))).trans
    (KeptApart.store _ (c.rsp - 24) (c.args[3].get 64))
  have hr := ok.argv.1.1
  exact frame.2 c.argv (by omega) ok.argvApart

theorem LibcStartMainOk.argv_ne_push_r12 {img code s E c} (ok : LibcStartMainOk img code s E c)
    {cell} (mapped : Memory.location (Memory.space c.mem) c.argv.toNat = some cell) :
    c.argv ≠ c.rsp - 8 := by
  intro eq
  have sep : Apart c.mem c.argv 8 c.argv 8 := by
    simpa only [eq] using ok.argvApart (c.rsp - 8, 8) (by simp [LibcStartMainCall.pushes])
  have located : Memory.location (Memory.space c.mem) (c.argv + BitVec.ofNat 64 0).toNat =
      some cell := by simpa only [BitVec.add_zero] using mapped
  exact sep 0 (by decide) 0 (by decide) cell located located

def LibcStartMainCall.Stopped {ε : Type} (c : LibcStartMainCall ε)
    (libcExit : InitLibcCall → Tid → Thread KernelData → List (KernelState × Decision) → Prop)
    (libcPost : InitLibcCall → CFG.Output Value KernelData Reg.count →
      List (KernelState × Decision) → Prop)
    (libcRun : KernelData → KernelData → Prop)
    (stage2Exit : Stage2Call ε → Tid → Thread KernelData → List (KernelState × Decision) → Prop)
    (tid : Tid) (u : Thread KernelData) (rs : List (KernelState × Decision)) : Prop :=
  ∃ args' m', c.AtInitLibc args' m' ∧
    (libcExit (c.initLibcCall args' m') tid u rs ∨
      ∃ o rs₁ args'' m'' rs₂, libcPost (c.initLibcCall args' m') o rs₁ ∧
        libcRun m' o.store ∧ c.AtStage2 o args'' m'' ∧
        stage2Exit (c.stage2Call args'' m'') tid u rs₂ ∧ rs = rs₁ ++ rs₂)

noncomputable def libcStartMainSpec (img : Image KernelData) (s : LibcStartMainSyms) (E : VM.CallsSpec) :
    VM.CallsSpec where
  Ctx := LibcStartMainCall E.Ctx
  size c := (c.initLibcCall c.args c.mem).ctxSize + (c.stage2Call c.args c.mem).ctxSize img
  pre c args m := args = c.args ∧ m = c.mem ∧ LibcStartMainOk img img.code s E c
  post _ _ _ := False
  exit c tid u rs := c.Stopped (initLibcSpec img s.libc).exit (initLibcSpec img s.libc).post
    UnmappedKept (libcStartMainStage2Spec img s.init E).exit tid u rs

@[vm_env "__libc_start_main"]
def libcStartMainEnv : VmEnvironmentFragment KernelData where
  callees := [
    { name := "__init_libc", sig := FnSig.abi, spec := fun _ _ => callsOnlySpec,
      calls := some fun img π => SatisfiesCalls img "__init_libc"
        (initLibcSpec img (InitLibcSyms.of π)), source := ``initLibc_satisfies },
    { name := "libc_start_main_stage2", sig := FnSig.abi, spec := fun _ _ => callsOnlySpec,
      calls := some fun img π => SatisfiesCalls img "libc_start_main_stage2"
        (libcStartMainStage2Spec img (StartInitSyms.of π) (stage2ExitSpec img π)),
      source := ``libcStartMainStage2_satisfies }]

def LibcStartMainContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "__libc_start_main" = some ⟨Fn.__libc_start_main.fn, π⟩ →
    Fn.__libc_start_main.code.Placed π img.code →
    libcStartMainEnv.Linked π img.code → libcStartMainEnv.HoldsCalls img π →
    SatisfiesCalls img "__libc_start_main"
      (libcStartMainSpec img (LibcStartMainSyms.of π) (stage2ExitSpec img π))

noncomputable def libcStartMainMappedSpec (img : Image KernelData) (s : LibcStartMainSyms)
    (E : VM.CallsSpec) : VM.CallsSpec true where
  Ctx := LibcStartMainCall E.Ctx
  size c := (c.initLibcCall c.args c.mem).ctxSize + (c.stage2Call c.args c.mem).ctxSize img
  pre c args m := args = c.args ∧ m = c.mem ∧
    LibcStartMainOk img img.code s E c (InitLibcMappedOk s.libc img.code)
      (fun l => (initLibcMappedSpec img s.libc).post l) UnmappedKeptAllocating
      (fun l w => l.CallerFrame s.libc w (fun t => t.staticWrites s.libc.tls))
  post _ _ _ := False
  exit c tid u rs := c.Stopped (initLibcMappedSpec img s.libc).exit
    (initLibcMappedSpec img s.libc).post UnmappedKeptAllocating
    (libcStartMainStage2Spec img s.init E).exit tid u rs
  fault K c tid u rs := ∃ args' m', c.AtInitLibc args' m' ∧
    (initLibcMappedSpec img s.libc).fault K (c.initLibcCall args' m') tid u rs

def LibcStartMainMappedContract : Prop :=
  ∀ (img : Image KernelData) (π πl πt ρ : Placement),
    img.entry "__libc_start_main" = some ⟨Fn.__libc_start_main.fn, π⟩ →
    Fn.__libc_start_main.code.Placed π img.code → libcStartMainEnv.Linked π img.code →
    SatisfiesCalls img "libc_start_main_stage2"
      (libcStartMainStage2Spec img (StartInitSyms.of π) (stage2ExitSpec img π)) →
    img.entry "__init_libc" = some ⟨Fn.__init_libc.fn, πl⟩ →
    Fn.__init_libc.code.Placed πl img.code → initLibcEnv.Linked πl img.code →
    Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint) → InitLibcDeployed img πl →
    InitLibcSyms.of πl = InitLibcSyms.of π → MappedTlsPlaced img π πt ρ →
    ∀ (G : Image.Instrs engineMachine img), TlsDtvRegisters G →
    ∀ limit, ∃ budget : Nat, ∀ (c : LibcStartMainCall (stage2ExitSpec img π).Ctx),
      let s := LibcStartMainSyms.of π
      let S := libcStartMainMappedSpec img s (stage2ExitSpec img π)
      S.size c ≤ limit →
      (∀ args' m' args m, c.AtInitLibc args' m' → (c.initLibcCall args' m').AtInitTls s.libc args m →
        (InitTlsCall.mk args m c.phdrs).mappedSize s.libc.tls ≤ limit) →
      S.pre c c.args c.mem →
      ∀ stack, ∃ t, Thread.enterFn img "__libc_start_main" c.args c.mem stack = some t ∧
        ∀ (tid : Tid) (x : State img), Running x tid t → Agrees G.lifting x →
          OnlyTask x.machine tid → NoExternalZombie x.machine.external →
          ∃ n remaining, n + 1 + remaining ≤ budget ∧ n + 24 ≤ budget ∧
            RunPrefix G tid (fun y => ∃ args' m' args m f g, c.AtInitLibc args' m' ∧
              (c.initLibcCall args' m').AtInitTls s.libc args m ∧
              MappedTlsHandoff G S c stack ⟨args, m, c.phdrs⟩ s.libc.tls πt ρ tid (g :: f :: stack)
                remaining y) n x

example : Fn.__libc_start_init.code.relocs.map (·.sym) =
      ["_init", "__init_array_start", "__init_array_end"] ∧
    Fn.libc_start_main_stage2.code.relocs.map (·.sym) = ["__libc_start_init", "exit"] ∧
    Fn.__libc_start_main.code.relocs.map (·.sym) = ["__init_libc", "libc_start_main_stage2"] := by
  decide

example (args : CFG.Values Value Reg.count) (h : args[6] = ⟨64, 2⟩) (h2 : args[2] = ⟨64, 0x7ff0⟩) :
    (Stage2Call.envp (ε := Unit) ⟨args, default, [], ⟨0, [], []⟩, ⟨fun _ => 0, fun _ n => n⟩, ⟨fun _ _ => True, fun _ _ _ _ => True,
      fun _ _ _ _ _ => False, fun _ m => armedCount m⟩, 1, 0, fun _ _ => ()⟩) = 0x7ff0 + 24 := by
  simp [Stage2Call.envp, Stage2Call.argv, Stage2Call.argc, h, h2]
  decide

example (c : LibcStartMainCall) {args' m' o args'' m''} (hc : c.mem.backing.nextPage = 1)
    (hi : c.AtInitLibc args' m') (run : UnmappedKept m' o.store) (hs : c.AtStage2 o args'' m'') :
    m''.backing.nextPage ≠ 0 := by
  rw [(c.stage2_unmapped hi run hs).2.1, hc]; decide

example : let E : HookEffects := ⟨fun _ => 0, fun addr n => 10 * n + addr.toNat⟩
    E.initResult 3 [1, 2] 0 = 312 ∧ E.initResult 3 [2, 1] 0 = 321 ∧
    E.initResult 3 [2] 0 = 32 := by decide +kernel

end LinuxUserProofs.Musl
