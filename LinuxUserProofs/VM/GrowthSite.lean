import LinuxUserProofs.VM.Growth
import LinuxUserProofs.VM.Engine
import LinuxUserProofs.Step.Growth.PushRegisterFault
import LinuxUserProofs.Step.Growth.PushImmediateFault
import LinuxUserProofs.Step.Growth.CallRegisterFault
import X86Proofs.Instructions.Push.Generated.Imm8.Triple

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

variable {img : Image KernelData}

def Thread.RegIs (K : Knows) (th : Thread KernelData) (i : Nat) (v : Value) : Prop :=
  ∃ j, (i, j) ∈ K th ∧ th.cursor.scope[j]? = some v

theorem Thread.RegIs.read {K : Knows} {th : Thread KernelData} {i : Nat} {v : Value}
    (h : Thread.RegIs K th i v) {s : KernelState} (hat : At (K th) th.cursor.scope s) :
    (Reg.ofIndex i).read s = v := by
  obtain ⟨j, hij, hj⟩ := h
  obtain ⟨hjn, hval⟩ := hat i j hij
  rw [← hval]
  rw [Vector.getElem?_eq_getElem hjn] at hj
  exact Option.some.inj hj

theorem Thread.RegIs.stackPtr_eq {K : Knows} {th : Thread KernelData} {rsp : BitVec 64}
    (h : Thread.RegIs K th 4 ⟨64, rsp⟩) {s : KernelState} (hat : At (K th) th.cursor.scope s) :
    stackPtr s = rsp := by
  rw [stackPtr_get, show Reg.gpr 4 = Reg.ofIndex 4 from rfl, h.read hat]
  rfl

theorem Thread.RegIs.pushAddr_eq {K : Knows} {th : Thread KernelData} {rsp : BitVec 64}
    (h : Thread.RegIs K th 4 ⟨64, rsp⟩) {s : KernelState} (hat : At (K th) th.cursor.scope s) :
    pushAddr s = rsp - 8 := by
  rw [X86Proofs.pushAddr, h.stackPtr_eq hat]

theorem Reg.ofIndex_gprNumber (b : BitVec 1) (r : BitVec 3) :
    Reg.ofIndex (gprNumber 0 b r).toNat = .gpr (gprNumber 0 b r) := by
  revert b r
  decide

theorem Thread.RegIs.gpr {K : Knows} {th : Thread KernelData} {b : BitVec 1} {r : BitVec 3}
    {v : BitVec 64} (h : Thread.RegIs K th (gprNumber 0 b r).toNat ⟨64, v⟩) {s : KernelState}
    (hat : At (K th) th.cursor.scope s) :
    (Operand.reg (gprNumber 0 b r) : Operand 64).read s = v := by
  have hv := h.read hat
  rw [Reg.ofIndex_gprNumber] at hv
  change (⟨64, (Operand.reg (gprNumber 0 b r) : Operand 64).read s⟩ : Value) = ⟨64, v⟩ at hv
  injection hv

def writeTrapAt (addr : BitVec 64) (present : Bool) : Trap :=
  {vector := 14, errorCode := some ((if present then 7 else 6 : BitVec 32).setWidth 64), cr2 := addr}

def pushTrapAt (addr : BitVec 64) : Trap :=
  writeTrapAt addr false

theorem pushTrap_eq (s : KernelState) : pushTrap s = pushTrapAt (pushAddr s) := rfl

def pushGrownAt (k : KernelData) (t : Tid) (task : Task) (addr : BitVec 64) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) : KernelData :=
  (StackGrowth.grow (k.setTask t { task with phase := .trapped (pushTrapAt addr) }) task.space
    start count permissions kind).modifyTask t fun task => { task with phase := .user }

theorem pushGrown_eq (s : KernelState) (t : Tid) (task : Task) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    pushGrown s t task start count permissions kind =
      pushGrownAt s.external t task (pushAddr s) start count permissions kind := rfl

structure PushSite (K : Knows) (x : State img) (t : Tid) (th : Thread KernelData)
    (p : BitVec 64) (ib : List UInt8) (rsp : BitVec 64) (task : Task) : Prop where
  running : Running x t th
  pc : Thread.pc img th = some p
  code : ∀ y ∈ codeRange p ib, y ∈ img.code
  stack : Thread.RegIs K th 4 ⟨64, rsp⟩
  entry : x.machine.external.task? t = some task
  bound : (rsp - 8).toNat + 8 ≤ Memory.userLimit
  page : 8 ≤ BackingStore.pageSize - (rsp - 8).toNat % BackingStore.pageSize
  unmapped : x.machine.external.mappingAt? task.space (rsp - 8).toNat = none

def PushFaults (K : Knows) (th : Thread KernelData) (t : Tid) (task : Task) (p : BitVec 64)
    (ib : List UInt8) (length : Nat) : Prop :=
  ∀ tsc pf (s : KernelState) (space : AddressSpace), ReadyToStepAt tsc pf s → s.RIP = p →
    s.external.current = some t → s.external.task? t = some task → task.phase = .user →
    CodeAt s.external p ib → p.toNat + ib.length ≤ Memory.userLimit →
    At (K th) th.cursor.scope s → s.external.currentSpace? = some space →
    space.mappingAt? (pushAddr s).toNat = none →
    StepAt tsc pf s (afterPageFault (pushFaultState s length) t task (pushAddr s) 6)

section Running

variable {K : Knows} {L : Lifting img K}

theorem Agrees.running {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData}
    (hrun : Running x t th) :
    th.cursor.store = x.machine.external ∧ InstrRel L th x.machine ∧
      At (K th) th.cursor.scope x.machine ∧ Thread.pc img th = some x.machine.RIP := by
  obtain ⟨task, htask, huser⟩ := hrun.user
  have hstore := ((h.tasks t _ hrun.position).user htask huser).2.2.2.2.2
  have hrel := h.instrRel hrun.current hrun.position htask huser
  rw [Thread.withStore_eq_self hstore] at hrel
  have hres := L.resumes hrel.boundary
  exact ⟨hstore, hrel, lift_at_of_install hres.2, hres.1⟩

end Running

theorem not_kernelAt_of_codeIn {code : CodeMap} {s : KernelState} {ib : List UInt8}
    (hcodeIn : CodeIn code s) (hcode : ∀ y ∈ codeRange s.RIP ib, y ∈ code) (hne : 0 < ib.length)
    (hshort : ib.length < 2 ^ 32) (hfirst : ∀ i : KernelInstr, ib[0]? ≠ i.bytes[0]?)
    (i : KernelInstr) : ¬KernelAt code s.RIP i := by
  intro hk
  obtain ⟨hlen, hshort'⟩ := i.bytes_length
  obtain ⟨-, -, -, h1⟩ := (codeAt_of_codeIn (hcodeIn.mono hcode) hne hshort).1 0 hne
  obtain ⟨-, -, -, h2⟩ := (codeAt_of_codeIn (hcodeIn.mono hk) hlen hshort').1 0 hlen
  apply hfirst i
  rw [List.getElem?_eq_getElem hne, List.getElem?_eq_getElem hlen, h1.symm.trans h2]

theorem _root_.X86Proofs.VM.Image.Instrs.step_stuck_of_engine (G : Image.Instrs engineMachine img)
    {th : Thread KernelData} {s : KernelState} (hrel : InstrRel G.lifting th s)
    (hkernel : ∀ i : KernelInstr, ¬KernelAt img.code s.RIP i) {inputs : StepInputs}
    (hengine : ∀ u, Engine.step Machine.Profile.platform s (.run inputs) ≠ .next u []) :
    th.step img = .stuck := by
  refine Classical.byContradiction fun hne => ?_
  have hk : ∀ args m r, th.step img ≠ .kernel args m r := fun args m r hk => by
    obtain ⟨i, hi⟩ := G.lifting.kernel hrel.boundary hk
    exact hkernel i hi
  have hat : ThreadAt G 0 th s :=
    hrel.boundary.congr (by rw [install_rip]; rfl) fun r => (Reg.read_install r s default).symm
  have hthread : ThreadRel G 0 th s :=
    ⟨hat, hrel.store, ⟨hrel.user, fun _ _ => ReadyMidRepAt.of_inputs hrel.ready, hrel.rep,
      hrel.fsgs⟩, hrel.code⟩
  obtain ⟨_, _, hstep⟩ := G.step_outcome hthread hne hk
  obtain ⟨u, hu, -⟩ := hstep inputs
  exact hengine u hu

section Forms

variable {G : Image.Instrs engineMachine img}

theorem PushSite.facts {x : State img} (h : Agrees G.lifting x) {t : Tid}
    {th : Thread KernelData} {p rsp : BitVec 64} {ib : List UInt8} {task : Task}
    (site : PushSite G.knows x t th p ib rsp task) {length : Nat} (hne : 0 < ib.length)
    (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true)
    (hkernel : ∀ i : KernelInstr, ib[0]? ≠ i.bytes[0]?)
    (hrefuse : ∀ k : KernelData, CodeAt k p ib → p.toNat + ib.length ≤ Memory.userLimit →
      refusal (Attempt.fetch k) p = none)
    (hfault : PushFaults G.knows th t task p ib length) :
    x.machine.RIP = p ∧ pushAddr x.machine = rsp - 8 ∧ task.phase = .user ∧
      th.withStore x.machine.external = th ∧ InstrRel G.lifting th x.machine ∧
      At (G.knows th) th.cursor.scope x.machine ∧ ReadyToStepAt 0 true x.machine ∧
      x.machine.RIP.toNat + ib.length ≤ Memory.userLimit ∧
      (∀ k : KernelData, CodeAt k x.machine.RIP ib →
        refusal (Attempt.fetch k) x.machine.RIP = none) ∧
      (∀ tsc pf bits, ReadyToStepAt tsc pf x.machine →
        StepAt tsc pf (attemptState x.machine bits) (pushFault x.machine length t task bits)) ∧
      (∃ space, x.machine.external.space? task.space = some space ∧
        space.mappingAt? (pushAddr x.machine).toNat = none) ∧
      th.step img = .stuck := by
  obtain ⟨hstore, hrel, hat, hpc⟩ := h.running site.running
  have hrip : x.machine.RIP = p := Option.some.inj (hpc.symm.trans site.pc)
  subst hrip
  obtain ⟨task', htask', huser⟩ := site.running.user
  rw [site.entry] at htask'
  cases htask'
  have hpush := site.stack.pushAddr_eq hat
  have hwith := Thread.withStore_eq_self hstore
  obtain ⟨-, hready, hcodeAt, hlow, space, hspace⟩ := h.accessFacts site.running.current
    site.running.position site.entry huser site.code hne hshort hplain
  have hunmapped : space.mappingAt? (pushAddr x.machine).toNat = none := by
    rw [hpush]
    simpa [KernelData.mappingAt?, hspace] using site.unmapped
  have hcur : x.machine.external.currentSpace? = some space := by
    simp [KernelData.currentSpace?, KernelData.currentTask?, site.running.current, site.entry,
      hspace]
  have hrefusal := fun k hk => hrefuse k hk hlow
  have hfault' : ∀ tsc pf bits, ReadyToStepAt tsc pf x.machine →
      StepAt tsc pf (attemptState x.machine bits) (pushFault x.machine length t task bits) :=
    fun tsc pf bits hr => hfault tsc pf (attemptState x.machine bits) space (hr.attemptState bits)
      rfl site.running.current site.entry huser hcodeAt hlow
      (hat.of_read_eq fun r => regRead_attemptState r _ bits) hcur hunmapped
  have hstuck : th.step img = .stuck :=
    G.step_stuck_of_engine hrel
      (not_kernelAt_of_codeIn hrel.code site.code hne hshort hkernel)
      (inputs := { (default : StepInputs) with failingStackGrowth := some 0 })
      (engineStep_push_failed x.machine length t task _ site.running.current site.entry huser
        (ReadyToStepAt.cpl hready) (hrefusal x.machine.external hcodeAt)
        (hfault' _ _ _ hready.of_inputs) hspace hunmapped rfl)
  exact ⟨rfl, hpush, huser, hwith, hrel, hat, hready, hlow, hrefusal, hfault', ⟨space, hspace,
    hunmapped⟩, hstuck⟩

def pushTrappedAt (k : KernelData) (t : Tid) (task : Task) (addr : BitVec 64) : KernelData :=
  k.setTask t { task with phase := .trapped (pushTrapAt addr) }

theorem Agrees.run_push_killed_vm {x : State img} (h : Agrees G.lifting x) {t : Tid}
    {th : Thread KernelData} {p rsp : BitVec 64} {ib : List UInt8} {task : Task}
    (site : PushSite G.knows x t th p ib rsp task) {length : Nat} (hne : 0 < ib.length)
    (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true)
    (hkernel : ∀ i : KernelInstr, ib[0]? ≠ i.bytes[0]?)
    (hrefuse : ∀ k : KernelData, CodeAt k p ib → p.toNat + ib.length ≤ Memory.userLimit →
      refusal (Attempt.fetch k) p = none)
    (hfault : PushFaults G.knows th t task p ib length) {proc : LinuxUser.Process}
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    {inputs : StepInputs}
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushTrappedAt x.machine.external t task (rsp - 8)).clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    ∃ y, step img G.knows x (.run inputs) =
        .next y (.trap t (pushTrapAt (rsp - 8)) :: result.events) ∧
      y.positions = (fun _ => none) ∧ y.machine.external = result.kernel ∧
      Agrees G.lifting y := by
  obtain ⟨hrip, hpush, huser, hwith, -, -, -, -, hrefusal, hfault', -, hstuck⟩ :=
    site.facts h hne hshort hplain hkernel hrefuse hfault
  subst hrip
  obtain ⟨hvm, hagree⟩ := h.run_push_killed_retired (length := length) site.running.current
    site.running.position site.entry huser (by rw [hwith]; exact hstuck) site.code hne hshort
    hplain hrefusal hfault' (by rw [hpush]; exact site.unmapped) hproc hfatal
    (by rw [hpush]; exact hfails) (result := result)
    (by rw [pushFault_external, pushTrap_eq, hpush]; exact hfate) hgone
  refine ⟨_, ?_, rfl, rfl, hagree⟩
  rw [hvm, pushTrap_eq, hpush]

theorem Agrees.run_push_grows_vm {x : State img} (h : Agrees G.lifting x) {t : Tid}
    {th th' : Thread KernelData} {p rsp : BitVec 64} {ib : List UInt8} {task : Task}
    (site : PushSite G.knows x t th p ib rsp task) {length : Nat} (hne : 0 < ib.length)
    (hshort : ib.length < 2 ^ 32) (hplain : notRepString ib = true)
    (hkernel : ∀ i : KernelInstr, ib[0]? ≠ i.bytes[0]?)
    (hrefuse : ∀ k : KernelData, CodeAt k p ib → p.toNat + ib.length ≤ Memory.userLimit →
      refusal (Attempt.fetch k) p = none)
    (hfault : PushFaults G.knows th t task p ib length) {pre : KernelState → Prop}
    {e : KernelState → Effect} (heffect : ∀ tsc pf, StepEffectAt tsc pf pre (codeRange p ib) e)
    (hpre : ∀ s : KernelState, s.RIP = p → At (G.knows th) th.cursor.scope s →
      Accessible .Memory_Write s.external (pushAddr s) 8 → pre s)
    {inputs : StepInputs} (hfails : inputs.failingStackGrowth ≠ some 0)
    {start count : Nat} {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (rsp - 8).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) x.positions)
    (hwrite : Accessible .Memory_Write
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) (rsp - 8) 8)
    (hthread : (th.withStore
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind)).step img =
        .next th') :
    ∃ y, step img G.knows x (.run inputs) = .next y [] ∧ Running y t th' ∧
      y.machine.external = th'.cursor.store ∧
      y.positions = setPosition (refreshAll y.machine.external x.positions) t (some (.user th')) ∧
      Agrees G.lifting y := by
  obtain ⟨hrip, hpush, huser, hwith, -, hat, hready, -, hrefusal, hfault', -, hstuck⟩ :=
    site.facts h hne hshort hplain hkernel hrefuse hfault
  subst hrip
  have hgrown : pushGrown x.machine t task start count permissions kind =
      pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind := by
    rw [pushGrown_eq, hpush]
  have hrf : Prelude.RFLAGS.ResumeFlagClear x.machine.RFLAGS :=
    letI : Bindings := Profile.bindings 0
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := true)⟩
    letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel 0 true
    (show ReadyToStep x.machine from hready).ready.rf
  have hpre' : ∀ bits, pre (clearRF (accessRetryState x.machine length (pushAddr x.machine) t task
      (pushGrown x.machine t task start count permissions kind) bits)) := fun bits =>
    hpre _ rfl (hat.of_read_eq fun r => regRead_accessRetry r x.machine length _ t task _ bits hrf)
      (by
        change Accessible .Memory_Write (pushGrown x.machine t task start count permissions kind)
          (pushAddr x.machine) 8
        rw [hgrown, hpush]
        exact hwrite)
  obtain ⟨u, hvm, hstore, -, hagree, hcur, htask⟩ := h.run_push_grows_current G.runRule
    (length := length) site.running.current site.running.position site.entry huser
    (by rw [hwith]; exact hstuck) site.code hne hshort hplain hrefusal hfault' heffect
    (by rw [hpush]; exact site.unmapped) hfails (by rw [hpush]; exact hgrows)
    (by rw [hgrown]; exact hspaceOk) hpre' (by rw [hgrown]; exact hthread)
  exact ⟨_, hvm, ⟨hcur, setPosition_same _ _ _, _, htask, rfl⟩, hstore, rfl, hagree⟩

theorem KernelInstr.first_ne {b : UInt8} (rest : List UInt8)
    (h : b ≠ 0x0F ∧ b ≠ 0xF4 ∧ b ≠ 0xCC) (i : KernelInstr) : (b :: rest)[0]? ≠ i.bytes[0]? := by
  obtain ⟨h1, h2, h3⟩ := h
  cases i <;> simp [KernelInstr.bytes, h1, h2, h3]

theorem rexPrefix_mem {rex : UInt8} (h : RexPrefix rex.toBitVec) :
    rex ∈ ([0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D,
      0x4E, 0x4F] : List UInt8) := by
  simp only [RexPrefix, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [← UInt8.toBitVec_inj, h]

theorem rexPrefix_not_kernel {rex : UInt8} (h : RexPrefix rex.toBitVec) :
    rex ≠ 0x0F ∧ rex ≠ 0xF4 ∧ rex ≠ 0xCC := by
  have hm := rexPrefix_mem h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem pushOpcode_not_kernel {op : UInt8} (h : PushOpcode op) :
    op ≠ 0x0F ∧ op ≠ 0xF4 ∧ op ≠ 0xCC := by
  simp only [PushOpcode, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem notRepString_push_r64 {op : UInt8} (h : PushOpcode op) : notRepString [op] = true := by
  simp only [PushOpcode, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem notRepString_push_r64_rex {rex op : UInt8} (hrex : RexPrefix rex.toBitVec)
    (h : PushOpcode op) : notRepString [rex, op] = true := by
  have hm := rexPrefix_mem hrex
  simp only [PushOpcode, List.mem_cons, List.not_mem_nil, or_false] at h hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem notRepString_call_r64_rex {rex : UInt8} (hrex : RexPrefix rex.toBitVec)
    (modrm : UInt8) : notRepString [rex, 0xFF, modrm] = true := by
  have hm := rexPrefix_mem hrex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

theorem PushSite.dataPushPre {K : Knows} {x : State img} {t : Tid} {th : Thread KernelData}
    {p rsp : BitVec 64} {ib : List UInt8} {task : Task} (site : PushSite K x t th p ib rsp task)
    {s : KernelState} (hrip : s.RIP = p) (hat : At (K th) th.cursor.scope s)
    (hwrite : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ForAllInputs (DataPushPre p) s := by
  intro tsc pf
  letI : Bindings := Profile.bindings tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pf)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  exact ⟨hrip, ⟨by rw [site.stack.pushAddr_eq hat]; exact site.bound, hwrite, trivial⟩⟩

theorem PushSite.faults_push_r64 {K : Knows} {x : State img} {t : Tid} {th : Thread KernelData}
    {p rsp : BitVec 64} {op : UInt8} {task : Task} (hop : PushOpcode op)
    (site : PushSite K x t th p [op] rsp task) : PushFaults K th t task p [op] 1 := by
  intro tsc pf s space hr hrip hcur htask huser hcode hlow hat hspace hunmapped
  subst hrip
  have hpush := site.stack.pushAddr_eq hat
  exact push_r64_unmapped tsc pf s t task op space hop hr hcur htask huser hcode hlow
    (by rw [hpush]; exact site.bound) (by rw [hpush]; exact site.page) hspace hunmapped

theorem PushSite.faults_push_r64_rex {K : Knows} {x : State img} {t : Tid}
    {th : Thread KernelData} {p rsp : BitVec 64} {rex op : UInt8} {task : Task}
    (hrex : RexPrefix rex.toBitVec) (hop : PushOpcode op)
    (site : PushSite K x t th p [rex, op] rsp task) : PushFaults K th t task p [rex, op] 2 := by
  intro tsc pf s space hr hrip hcur htask huser hcode hlow hat hspace hunmapped
  subst hrip
  have hpush := site.stack.pushAddr_eq hat
  exact push_r64_rex_unmapped tsc pf s t task rex op space hrex hop hr hcur htask huser hcode hlow
    (by rw [hpush]; exact site.bound) (by rw [hpush]; exact site.page) hspace hunmapped

theorem PushSite.faults_push_imm8 {K : Knows} {x : State img} {t : Tid} {th : Thread KernelData}
    {p rsp : BitVec 64} {imm : BitVec 8} {task : Task}
    (site : PushSite K x t th p (0x6A :: immBytes 8 imm) rsp task) :
    PushFaults K th t task p (0x6A :: immBytes 8 imm) 2 := by
  intro tsc pf s space hr hrip hcur htask huser hcode hlow hat hspace hunmapped
  subst hrip
  have hpush := site.stack.pushAddr_eq hat
  exact push_imm8_unmapped tsc pf s t task [] imm space hr (by simp) (by simp) rfl rfl rfl rfl
    hcur htask huser hcode (by simpa using hlow) (by rw [hpush]; exact site.bound)
    (by rw [hpush]; exact site.page) hspace hunmapped

theorem PushSite.faults_call_r64 {K : Knows} {x : State img} {t : Tid} {th : Thread KernelData}
    {p rsp : BitVec 64} {modrm : UInt8} {task : Task} (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 2) {target : BitVec 64}
    (htarget : Thread.RegIs K th (gprNumber 0 0 (modrmRm modrm)).toNat ⟨64, target⟩)
    (hlimit : target.toNat < Memory.userLimit)
    (site : PushSite K x t th p [0xFF, modrm] rsp task) :
    PushFaults K th t task p [0xFF, modrm] 2 := by
  intro tsc pf s space hr hrip hcur htask huser hcode hlow hat hspace hunmapped
  subst hrip
  have hpush := site.stack.pushAddr_eq hat
  exact call_r64_unmapped tsc pf s t task [] modrm space hr (by simp) (by simp) rfl rfl rfl hmod
    hreg hcur htask huser hcode hlow
    (show ((Operand.reg (gprNumber 0 0 (modrmRm modrm)) : Operand 64).read s).toNat < _ by
      rw [htarget.gpr hat]; exact hlimit)
    (by rw [hpush]; exact site.bound) (by rw [hpush]; exact site.page) hspace hunmapped

theorem PushSite.faults_call_r64_rex {K : Knows} {x : State img} {t : Tid}
    {th : Thread KernelData} {p rsp : BitVec 64} {rex modrm : UInt8} {task : Task}
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2)
    {target : BitVec 64}
    (htarget : Thread.RegIs K th (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
      ⟨64, target⟩)
    (hlimit : target.toNat < Memory.userLimit)
    (site : PushSite K x t th p [rex, 0xFF, modrm] rsp task) :
    PushFaults K th t task p [rex, 0xFF, modrm] 3 := by
  intro tsc pf s space hr hrip hcur htask huser hcode hlow hat hspace hunmapped
  subst hrip
  have hpush := site.stack.pushAddr_eq hat
  exact call_r64_unmapped tsc pf s t task [rex] modrm space hr
    (by simpa only [List.mem_singleton, forall_eq] using hrex.scanPrefix) (by simp)
    (by rw [scanContext_rex _ _ hrex]; rfl) (by rw [scanContext_rex _ _ hrex]; rfl)
    (by rw [scanContext_rex _ _ hrex]; rfl) hmod hreg hcur htask huser hcode hlow
    (by
      rw [scanContext_rex _ _ hrex]
      show ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read
        s).toNat < _
      rw [htarget.gpr hat]
      exact hlimit)
    (by rw [hpush]; exact site.bound) (by rw [hpush]; exact site.page) hspace hunmapped

theorem PushSite.faults_call_rel32 {K : Knows} {x : State img} {t : Tid}
    {th : Thread KernelData} {p rsp : BitVec 64} {disp : BitVec 32} {task : Task}
    (htarget : (BitVec.add (BitVec.add p 5#64) (disp.signExtend 64)).toNat < Memory.userLimit)
    (site : PushSite K x t th p (0xE8 :: immBytes 32 disp) rsp task) :
    PushFaults K th t task p (0xE8 :: immBytes 32 disp) 5 := by
  intro tsc pf s space hr hrip hcur htask huser hcode hlow hat hspace hunmapped
  subst hrip
  have hpush := site.stack.pushAddr_eq hat
  exact call_rel32_unmapped tsc pf s t task disp space hr hcur htask huser hcode hlow htarget
    (by rw [hpush]; exact site.bound) (by rw [hpush]; exact site.page) hspace hunmapped

variable {x : State img} {t : Tid} {th th' : Thread KernelData} {p rsp : BitVec 64} {task : Task}
  {proc : LinuxUser.Process} {inputs : StepInputs} {start count : Nat}
  {permissions : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}

theorem Agrees.run_push_r64_killed_vm (h : Agrees G.lifting x) {op : UInt8} (hop : PushOpcode op)
    (site : PushSite G.knows x t th p [op] rsp task)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushTrappedAt x.machine.external t task (rsp - 8)).clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    ∃ y, step img G.knows x (.run inputs) =
        .next y (.trap t (pushTrapAt (rsp - 8)) :: result.events) ∧
      y.positions = (fun _ => none) ∧ y.machine.external = result.kernel ∧
      Agrees G.lifting y :=
  h.run_push_killed_vm site (by simp) (by simp) (notRepString_push_r64 hop)
    (KernelInstr.first_ne [] (pushOpcode_not_kernel hop))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [] op [] (by simp)
      hop.legacyOpcode (by simp) hk hlow)
    (site.faults_push_r64 hop) hproc hfatal hfails hfate hgone

theorem Agrees.run_push_r64_grows_vm (h : Agrees G.lifting x) {op : UInt8} (hop : PushOpcode op)
    (site : PushSite G.knows x t th p [op] rsp task) (hfails : inputs.failingStackGrowth ≠ some 0)
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (rsp - 8).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) x.positions)
    (hwrite : Accessible .Memory_Write
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) (rsp - 8) 8)
    (hthread : (th.withStore
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind)).step img =
        .next th') :
    ∃ y, step img G.knows x (.run inputs) = .next y [] ∧ Running y t th' ∧
      y.machine.external = th'.cursor.store ∧
      y.positions = setPosition (refreshAll y.machine.external x.positions) t (some (.user th')) ∧
      Agrees G.lifting y :=
  h.run_push_grows_vm site (by simp) (by simp) (notRepString_push_r64 hop)
    (KernelInstr.first_ne [] (pushOpcode_not_kernel hop))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [] op [] (by simp)
      hop.legacyOpcode (by simp) hk hlow)
    (site.faults_push_r64 hop)
    (StepEffectAt.of_models fun _ => push_r64_effect_step_data p op hop)
    (fun _ hrip hat hw => site.dataPushPre hrip hat hw) hfails hgrows hspaceOk hwrite hthread

theorem Agrees.run_push_r64_rex_killed_vm (h : Agrees G.lifting x) {rex op : UInt8}
    (hrex : RexPrefix rex.toBitVec) (hop : PushOpcode op)
    (site : PushSite G.knows x t th p [rex, op] rsp task)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushTrappedAt x.machine.external t task (rsp - 8)).clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    ∃ y, step img G.knows x (.run inputs) =
        .next y (.trap t (pushTrapAt (rsp - 8)) :: result.events) ∧
      y.positions = (fun _ => none) ∧ y.machine.external = result.kernel ∧
      Agrees G.lifting y :=
  h.run_push_killed_vm site (by simp) (by simp) (notRepString_push_r64_rex hrex hop)
    (KernelInstr.first_ne [op] (rexPrefix_not_kernel hrex))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [rex] op []
      (by simpa only [List.mem_singleton, forall_eq] using hrex.scanPrefix) hop.legacyOpcode
      (by simp) hk hlow)
    (site.faults_push_r64_rex hrex hop) hproc hfatal hfails hfate hgone

theorem Agrees.run_push_r64_rex_grows_vm (h : Agrees G.lifting x) {rex op : UInt8}
    (hrex : RexPrefix rex.toBitVec) (hop : PushOpcode op)
    (site : PushSite G.knows x t th p [rex, op] rsp task)
    (hfails : inputs.failingStackGrowth ≠ some 0)
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (rsp - 8).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) x.positions)
    (hwrite : Accessible .Memory_Write
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) (rsp - 8) 8)
    (hthread : (th.withStore
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind)).step img =
        .next th') :
    ∃ y, step img G.knows x (.run inputs) = .next y [] ∧ Running y t th' ∧
      y.machine.external = th'.cursor.store ∧
      y.positions = setPosition (refreshAll y.machine.external x.positions) t (some (.user th')) ∧
      Agrees G.lifting y :=
  h.run_push_grows_vm site (by simp) (by simp) (notRepString_push_r64_rex hrex hop)
    (KernelInstr.first_ne [op] (rexPrefix_not_kernel hrex))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [rex] op []
      (by simpa only [List.mem_singleton, forall_eq] using hrex.scanPrefix) hop.legacyOpcode
      (by simp) hk hlow)
    (site.faults_push_r64_rex hrex hop)
    (StepEffectAt.of_models fun _ => push_r64_rex_effect_step_data p rex op hrex hop)
    (fun _ hrip hat hw => site.dataPushPre hrip hat hw) hfails hgrows hspaceOk hwrite hthread

theorem Agrees.run_push_imm8_killed_vm (h : Agrees G.lifting x) {imm : BitVec 8}
    (site : PushSite G.knows x t th p (0x6A :: immBytes 8 imm) rsp task)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushTrappedAt x.machine.external t task (rsp - 8)).clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    ∃ y, step img G.knows x (.run inputs) =
        .next y (.trap t (pushTrapAt (rsp - 8)) :: result.events) ∧
      y.positions = (fun _ => none) ∧ y.machine.external = result.kernel ∧
      Agrees G.lifting y :=
  h.run_push_killed_vm site (Nat.zero_lt_succ _) (by change 2 < 2 ^ 32; decide) rfl
    (KernelInstr.first_ne _ (by decide))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [] 0x6A (immBytes 8 imm) (by simp)
      (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by simp) hk hlow)
    site.faults_push_imm8 hproc hfatal hfails hfate hgone

theorem Agrees.run_push_imm8_grows_vm (h : Agrees G.lifting x) {imm : BitVec 8}
    (site : PushSite G.knows x t th p (0x6A :: immBytes 8 imm) rsp task)
    (hfails : inputs.failingStackGrowth ≠ some 0)
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (rsp - 8).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) x.positions)
    (hwrite : Accessible .Memory_Write
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) (rsp - 8) 8)
    (hthread : (th.withStore
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind)).step img =
        .next th') :
    ∃ y, step img G.knows x (.run inputs) = .next y [] ∧ Running y t th' ∧
      y.machine.external = th'.cursor.store ∧
      y.positions = setPosition (refreshAll y.machine.external x.positions) t (some (.user th')) ∧
      Agrees G.lifting y :=
  h.run_push_grows_vm site (Nat.zero_lt_succ _) (by change 2 < 2 ^ 32; decide) rfl
    (KernelInstr.first_ne _ (by decide))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [] 0x6A (immBytes 8 imm) (by simp)
      (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by simp) hk hlow)
    site.faults_push_imm8 (StepEffectAt.of_models fun _ => push_imm8_effect_step_data p imm)
    (fun _ hrip hat hw => site.dataPushPre hrip hat hw) hfails hgrows hspaceOk hwrite hthread

theorem Agrees.run_call_r64_killed_vm (h : Agrees G.lifting x) {modrm : UInt8}
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) {target : BitVec 64}
    (htarget : Thread.RegIs G.knows th (gprNumber 0 0 (modrmRm modrm)).toNat ⟨64, target⟩)
    (hlimit : target.toNat < Memory.userLimit)
    (site : PushSite G.knows x t th p [0xFF, modrm] rsp task)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushTrappedAt x.machine.external t task (rsp - 8)).clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    ∃ y, step img G.knows x (.run inputs) =
        .next y (.trap t (pushTrapAt (rsp - 8)) :: result.events) ∧
      y.positions = (fun _ => none) ∧ y.machine.external = result.kernel ∧
      Agrees G.lifting y :=
  h.run_push_killed_vm site (by simp) (by simp) rfl (KernelInstr.first_ne _ (by decide))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [] 0xFF [modrm] (by simp)
      (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by simp) hk hlow)
    (site.faults_call_r64 hmod hreg htarget hlimit) hproc hfatal hfails hfate hgone

theorem Agrees.run_call_r64_grows_vm (h : Agrees G.lifting x) {modrm : UInt8}
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) {target : BitVec 64}
    (htarget : Thread.RegIs G.knows th (gprNumber 0 0 (modrmRm modrm)).toNat ⟨64, target⟩)
    (hlimit : target.toNat < Memory.userLimit)
    (site : PushSite G.knows x t th p [0xFF, modrm] rsp task)
    (hfails : inputs.failingStackGrowth ≠ some 0)
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (rsp - 8).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) x.positions)
    (hwrite : Accessible .Memory_Write
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) (rsp - 8) 8)
    (hthread : (th.withStore
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind)).step img =
        .next th') :
    ∃ y, step img G.knows x (.run inputs) = .next y [] ∧ Running y t th' ∧
      y.machine.external = th'.cursor.store ∧
      y.positions = setPosition (refreshAll y.machine.external x.positions) t (some (.user th')) ∧
      Agrees G.lifting y :=
  h.run_push_grows_vm site (by simp) (by simp) rfl (KernelInstr.first_ne _ (by decide))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [] 0xFF [modrm] (by simp)
      (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by simp) hk hlow)
    (site.faults_call_r64 hmod hreg htarget hlimit)
    (StepEffectAt.of_models fun _ => call_r64_effect_step_data p modrm hmod hreg)
    (fun s hrip hat hw tsc pf =>
      ⟨site.dataPushPre hrip hat hw tsc pf, by
        show ((Operand.reg (gprNumber 0 0 (modrmRm modrm)) : Operand 64).read s).toNat < _
        rw [htarget.gpr hat]
        exact hlimit⟩)
    hfails hgrows hspaceOk hwrite hthread

theorem Agrees.run_call_r64_rex_killed_vm (h : Agrees G.lifting x) {rex modrm : UInt8}
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2)
    {target : BitVec 64}
    (htarget : Thread.RegIs G.knows th (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
      ⟨64, target⟩)
    (hlimit : target.toNat < Memory.userLimit)
    (site : PushSite G.knows x t th p [rex, 0xFF, modrm] rsp task)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushTrappedAt x.machine.external t task (rsp - 8)).clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    ∃ y, step img G.knows x (.run inputs) =
        .next y (.trap t (pushTrapAt (rsp - 8)) :: result.events) ∧
      y.positions = (fun _ => none) ∧ y.machine.external = result.kernel ∧
      Agrees G.lifting y :=
  h.run_push_killed_vm site (by simp) (by simp) (notRepString_call_r64_rex hrex modrm)
    (KernelInstr.first_ne _ (rexPrefix_not_kernel hrex))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [rex] 0xFF [modrm]
      (by simpa only [List.mem_singleton, forall_eq] using hrex.scanPrefix)
      (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by simp) hk hlow)
    (site.faults_call_r64_rex hrex hmod hreg htarget hlimit) hproc hfatal hfails hfate hgone

theorem Agrees.run_call_r64_rex_grows_vm (h : Agrees G.lifting x) {rex modrm : UInt8}
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2)
    {target : BitVec 64}
    (htarget : Thread.RegIs G.knows th (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
      ⟨64, target⟩)
    (hlimit : target.toNat < Memory.userLimit)
    (site : PushSite G.knows x t th p [rex, 0xFF, modrm] rsp task)
    (hfails : inputs.failingStackGrowth ≠ some 0)
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (rsp - 8).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) x.positions)
    (hwrite : Accessible .Memory_Write
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) (rsp - 8) 8)
    (hthread : (th.withStore
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind)).step img =
        .next th') :
    ∃ y, step img G.knows x (.run inputs) = .next y [] ∧ Running y t th' ∧
      y.machine.external = th'.cursor.store ∧
      y.positions = setPosition (refreshAll y.machine.external x.positions) t (some (.user th')) ∧
      Agrees G.lifting y :=
  h.run_push_grows_vm site (by simp) (by simp) (notRepString_call_r64_rex hrex modrm)
    (KernelInstr.first_ne _ (rexPrefix_not_kernel hrex))
    (fun k hk hlow => refusal_of_codeAt_legacy0
      { (default : KernelState) with RIP := p, external := k } [rex] 0xFF [modrm]
      (by simpa only [List.mem_singleton, forall_eq] using hrex.scanPrefix)
      (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by simp) hk hlow)
    (site.faults_call_r64_rex hrex hmod hreg htarget hlimit)
    (StepEffectAt.of_models fun _ => call_r64_rex_effect_step_data p rex modrm hrex hmod hreg)
    (fun s hrip hat hw tsc pf =>
      ⟨site.dataPushPre hrip hat hw tsc pf, by
        show ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read
          s).toNat < _
        rw [htarget.gpr hat]
        exact hlimit⟩)
    hfails hgrows hspaceOk hwrite hthread

theorem Agrees.run_call_rel32_killed_vm (h : Agrees G.lifting x) {disp : BitVec 32}
    (htarget : (BitVec.add (BitVec.add p 5#64) (disp.signExtend 64)).toNat < Memory.userLimit)
    (site : PushSite G.knows x t th p (0xE8 :: immBytes 32 disp) rsp task)
    (hproc : x.machine.external.process? task.process = some proc)
    (hfatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (hfails : inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
      StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
        (rsp - 8).toNat ≠ .grows start count permissions kind)
    {result : Syscalls.Result}
    (hfate : Syscalls.runOutcome
        ((pushTrappedAt x.machine.external t task (rsp - 8)).clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .ok result)
    (hgone : ∀ t' pos, x.positions t' = some pos → result.kernel.task? t' = none) :
    ∃ y, step img G.knows x (.run inputs) =
        .next y (.trap t (pushTrapAt (rsp - 8)) :: result.events) ∧
      y.positions = (fun _ => none) ∧ y.machine.external = result.kernel ∧
      Agrees G.lifting y :=
  h.run_push_killed_vm site (Nat.zero_lt_succ _) (by change 5 < 2 ^ 32; decide) rfl
    (KernelInstr.first_ne _ (by decide)) (fun k hk hlow => refusal_call_rel32 p disp k hk hlow)
    (site.faults_call_rel32 htarget) hproc hfatal hfails hfate hgone

theorem Agrees.run_call_rel32_grows_vm (h : Agrees G.lifting x) {disp : BitVec 32}
    (htarget : (BitVec.add (BitVec.add p 5#64) (disp.signExtend 64)).toNat < Memory.userLimit)
    (site : PushSite G.knows x t th p (0xE8 :: immBytes 32 disp) rsp task)
    (hfails : inputs.failingStackGrowth ≠ some 0)
    (hgrows : StackGrowth.outcome x.machine.external task.space
      ((x.machine.external.limits? task).getD {}) (rsp - 8).toNat =
        .grows start count permissions kind)
    (hspaceOk : SpaceOk img
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) x.positions)
    (hwrite : Accessible .Memory_Write
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind) (rsp - 8) 8)
    (hthread : (th.withStore
      (pushGrownAt x.machine.external t task (rsp - 8) start count permissions kind)).step img =
        .next th') :
    ∃ y, step img G.knows x (.run inputs) = .next y [] ∧ Running y t th' ∧
      y.machine.external = th'.cursor.store ∧
      y.positions = setPosition (refreshAll y.machine.external x.positions) t (some (.user th')) ∧
      Agrees G.lifting y :=
  h.run_push_grows_vm site (Nat.zero_lt_succ _) (by change 5 < 2 ^ 32; decide) rfl
    (KernelInstr.first_ne _ (by decide)) (fun k hk hlow => refusal_call_rel32 p disp k hk hlow)
    (site.faults_call_rel32 htarget)
    (StepEffectAt.of_models fun hl =>
      call_rel32_effect_step_data p disp (by rw [hl]; exact htarget))
    (fun _ hrip hat hw => site.dataPushPre hrip hat hw) hfails hgrows hspaceOk hwrite hthread

end Forms

end LinuxUserProofs.VM
