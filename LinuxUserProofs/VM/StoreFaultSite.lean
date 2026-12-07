import LinuxUserProofs.VM.KillStaged
import LinuxUserProofs.VM.StoreMov
import LinuxUserProofs.VM.StoreMovss
import LinuxUserProofs.VM.StoreString
import X86Proofs.Instructions.MovStore.Triple

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

namespace StoreEndpoint
export StoreForm (movBase64 movssSib dtv movR14 movsb repMovsq movSibByte movEdxDisp8 movImmRbp movByteRdx)
end StoreEndpoint

structure StoreFaultSite (K : Knows) (img : Image KernelData) (t : Tid) (th : Thread KernelData)
    (p : BitVec 64) (form : StoreEndpoint) (task : Task) : Prop where
  pc : Thread.pc img th = some p
  code : ∀ y ∈ codeRange p form.bytes, y ∈ img.code
  base : form.facts K th
  entry : th.cursor.store.task? t = some task
  stuck : th.step img = .stuck
  bound : form.addr.toNat + form.width ≤ Memory.userLimit
  page : form.width ≤ BackingStore.pageSize - form.addr.toNat % BackingStore.pageSize
  unmapped : th.cursor.store.mappingAt? task.space form.addr.toNat = none

abbrev StoreFaultSite.dtv (K : Knows) (img : Image KernelData) (t : Tid) (th : Thread KernelData)
    (p rbp : BitVec 64) (task : Task) := StoreFaultSite K img t th p (.dtv rbp) task

theorem StoreFaultSite.mkDtv {K img t th p rbp task}
    (pc : Thread.pc img th = some p)
    (code : ∀ y ∈ codeRange p [0x48,0x89,0x45,0xf8], y ∈ img.code)
    (base : Thread.RegIs K th 5 ⟨64,rbp⟩)
    (entry : th.cursor.store.task? t = some task) (stuck : th.step img = .stuck)
    (bound : (rbp - 8).toNat + 8 ≤ Memory.userLimit)
    (page : 8 ≤ BackingStore.pageSize - (rbp - 8).toNat % BackingStore.pageSize)
    (unmapped : th.cursor.store.mappingAt? task.space (rbp - 8).toNat = none) :
    StoreFaultSite.dtv K img t th p rbp task :=
  ⟨pc,code,base.toRegWordIs,entry,stuck,bound,page,unmapped⟩

def StoreGrowthRefused (k : KernelData) (task : Task) (addr : BitVec 64) (inputs : StepInputs) : Prop :=
  inputs.failingStackGrowth = some 0 ∨ ∀ start count permissions kind,
    StackGrowth.outcome k task.space ((k.limits? task).getD {}) addr.toNat ≠
      .grows start count permissions kind

section
variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {x : State img}
  {t : Tid} {th : Thread KernelData} {p : BitVec 64} {form : StoreEndpoint} {task : Task}
  {proc : LinuxUser.Process} {inputs : StepInputs}

theorem Agrees.run_store_high {form : StoreForm} (ha : Agrees L x) (hr : Running x t th)
    (pc : Thread.pc img th = some p)
    (code : ∀ y ∈ codeRange p form.bytes, y ∈ img.code)
    (base : form.facts K th) (high : 0xfffffffffffff000#64 ≤ form.addr) (inputs : StepInputs) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) =
      .gap (.step "linux-user: address outside the lower canonical range") := by
  obtain ⟨store, rel, regs, machinePc⟩ := ha.running hr
  obtain rfl := Option.some.inj (machinePc.symm.trans pc)
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn (s := x.machine) (rel.code.mono code)
    (refusalFree_ne_nil form.accepted) form.short
  obtain ⟨stop,failed⟩ := form.high base inputs.tsc inputs.pageFaultPresent
    (attemptState x.machine inputs.bits) (regs.of_read_eq fun r => regRead_attemptState r _ inputs.bits)
    store (rel.ready.of_inputs.attemptState _) (fun h => (rel.readyOf bytes low h).repeatClear)
    bytes low high
  obtain ⟨t',task,cur,found,user,space⟩ := rel.user
  obtain rfl := Option.some.inj (hr.current.symm.trans cur)
  obtain ⟨ref,href,_⟩ := userExecution?_of hr.current found user space
  exact engineStep_externalFailure Machine.Profile.platform x.machine stop t ref inputs _
    hr.current href (ReadyMidRepAt.cpl rel.ready)
    (refusal_of_codeAt _ _ form.accepted bytes low) failed

theorem Agrees.run_dtv_store_high {rbp : BitVec 64} (ha : Agrees L x) (hr : Running x t th)
    (pc : Thread.pc img th = some p)
    (code : ∀ y ∈ codeRange p [0x48, 0x89, 0x45, 0xf8], y ∈ img.code)
    (base : Thread.RegIs K th 5 ⟨64, rbp⟩) (high : 0xfffffffffffff000#64 ≤ rbp - 8) (inputs : StepInputs) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) =
      .gap (.step "linux-user: address outside the lower canonical range") :=
  ha.run_store_high (form := .dtv rbp) hr pc code base.toRegWordIs high inputs

theorem Agrees.run_store_rbp4_externalFailure (ha : Agrees L x) (hr : Running x t th)
    (pc : Thread.pc img th = some p)
    (code : ∀ y ∈ codeRange p [0x48, 0x89, 0x45, 0xf8], y ∈ img.code)
    (base : Thread.RegIs K th 5 ⟨64, 4⟩) (inputs : StepInputs) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) =
      .gap (.step "linux-user: address outside the lower canonical range") :=
  ha.run_store_high (form := .dtv 4) hr pc code base.toRegWordIs (by decide) inputs

theorem StoreFaultSite.user (site : StoreFaultSite K img t th p form task)
    (ha : Agrees L x) (hr : Running x t th) : task.phase = .user := by
  obtain ⟨store, _⟩ := ha.running hr
  obtain ⟨other, found, user⟩ := hr.user
  rw [← store, site.entry] at found
  cases found
  exact user

theorem StoreFaultSite.instruction (site : StoreFaultSite K img t th p form task)
    (ha : Agrees L x) (hr : Running x t th) (inputs : StepInputs) :
    ∃ space, x.machine.external.space? task.space = some space ∧
      space.mappingAt? form.addr.toNat = none ∧ x.machine.external.task? t = some task ∧
      task.phase = .user ∧ x.machine.CPL = 3 ∧ refusal (Attempt.fetch x.machine.external) x.machine.RIP = none ∧
      StepAt inputs.tsc inputs.pageFaultPresent (attemptState x.machine inputs.bits)
        (afterPageFault (storeAccessFaultState (attemptState x.machine inputs.bits) form.bytes.length form.skip form.trace) t task form.addr 6) := by
  obtain ⟨store, rel, regs, pc⟩ := ha.running hr
  obtain rfl := Option.some.inj (pc.symm.trans site.pc)
  have user := site.user ha hr
  have found := store ▸ site.entry
  obtain ⟨_,other,cur,entry,_,available⟩ := rel.user
  obtain rfl := Option.some.inj (hr.current.symm.trans cur)
  obtain rfl := Option.some.inj (found.symm.trans entry)
  obtain ⟨space,mapped⟩ := Option.isSome_iff_exists.mp available
  obtain ⟨code,low⟩ := codeAt_of_codeIn (s := x.machine) (rel.code.mono site.code)
    (refusalFree_ne_nil form.accepted) form.short
  have selected : x.machine.external.currentSpace? = some space := by
    simp [KernelData.currentSpace?, KernelData.currentTask?, hr.current, found, mapped]
  have hole : space.mappingAt? form.addr.toNat = none := by
    simpa [store, KernelData.mappingAt?, mapped] using site.unmapped
  exact ⟨space,mapped,hole,found,user,ReadyMidRepAt.cpl rel.ready,
    refusal_of_codeAt _ _ form.accepted code low,
    form.unmapped site.base inputs.tsc inputs.pageFaultPresent (attemptState x.machine inputs.bits)
      (regs.of_read_eq fun r => regRead_attemptState r _ inputs.bits) store
      (rel.ready.of_inputs.attemptState _) (fun h => (rel.readyOf code low h).repeatClear)
      code low t task space hr.current found user site.bound site.page selected hole⟩

theorem Agrees.run_store_no_process (ha : Agrees L x) (hr : Running x t th)
    (site : StoreFaultSite K img t th p form task)
    (absent : x.machine.external.process? task.process = none)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) = .reject ∧
      step img K x (.run inputs) = .reject := by
  obtain ⟨space,mapped,unmapped,found,user,cpl,accepted,decode⟩ := site.instruction ha hr inputs
  let fault := storeAccessFaultState (attemptState x.machine inputs.bits) form.bytes.length form.skip form.trace
  let addr := form.addr
  let trap := pageFaultTrap {fault with CR2 := addr} 6
  let stopped := afterPageFault fault t task addr 6
  have trapped : stopped.external.task? t = some {task with phase := .trapped trap} := by
    change (x.machine.external.setTask t _).task? t = _
    rw [task?_setTask, ite_eq_left rfl]
  have grow : Attempt.growStack? stopped.external t trap (inputs.failingStackGrowth == some 0) = none := by
    rcases refused with failure | no
    · rw [failure]; exact growStack?_failed _ _ _
    · cases h : Attempt.growStack? stopped.external t trap (inputs.failingStackGrowth == some 0) with
      | none => rfl
      | some k =>
        obtain ⟨_,_,_,start,count,perm,kind,entry,out,_⟩ := growStack?_eq_some h
        rw [trapped] at entry
        cases entry
        exact absurd out (no start count perm kind)
  obtain ⟨ref,here,_⟩ := userExecution?_of hr.current found user (by rw [mapped]; rfl)
  have attempt := run_unmapped_stops x.machine t task ref inputs fault addr hr.current cpl accepted decode
    mapped unmapped grow
  obtain ⟨caller,atCaller,eq⟩ := taskAt?_of_task? trapped
  have rejected := (engineStep_trap hr.current here attempt atCaller).trans
    (trapped_no_process caller (by rw [eq]; exact absent) trap inputs.failingFrameGrowths)
  exact ⟨rejected, step_reject.mpr rejected⟩

theorem dtv_store_completed {img : Image KernelData} {K : Knows} {L : Lifting img K}
    (rule : RunRule L) {th next : Thread KernelData} {s : KernelState} (rel : InstrRel L th s)
    (ready : ReadyToStepAt 0 true s) (i : StepInputs) {tid : Tid}
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (code : ∀ y ∈ codeRange s.RIP [0x48,0x89,0x45,0xf8], y ∈ img.code)
    (writable : Writable img.code s.external (AddrMode.reg64 5 s - 8) 8)
    (stepTh : th.step img = .next next) :
    ∃ u, StepAt i.tsc i.pageFaultPresent (attemptState s i.bits) u ∧
      Attempt.classify tid u = .completed u ∧ InstrRel L next u ∧ SameTasks s.external u.external := by
  let am : AddrMode := .base 5 (.d8 0xf8)
  letI : Bindings := Profile.bindings i.tsc
  letI := Attempt.translation i.pageFaultPresent
  letI := Attempt.delivery
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  let a := attemptState s i.bits
  have ra : ReadyToStep a := ready.of_inputs.attemptState i.bits
  have bytes : CodeIn (codeRange s.RIP (0x48 :: 0x89 :: am.modrm 0 :: am.tail)) a := by
    have actual : (0x48 :: 0x89 :: am.modrm 0 :: am.tail) = [0x48,0x89,0x45,0xf8] := by decide +kernel
    rw [actual]
    exact (rel.code.mono code : CodeIn _ s)
  have pre : DataStorePre s.RIP (storeAddrAt s.RIP am (3+am.tail.length)) 8 a := by
    refine ⟨rfl,?_⟩
    have address : storeAddrAt s.RIP am (3+am.tail.length) a = AddrMode.reg64 5 s - 8 := by
      change AddrMode.reg64 5 s + 0xfffffffffffffff8 = _
      bv_omega
    rw [address]
    exact ⟨writable.1,writable.2.1,trivial⟩
  obtain ⟨u,stepped,readyU,holds⟩ := mov_m64_r64_effect_step_data s.RIP 0x48 (by decide +kernel)
    0 am (by decide +kernel) (by decide +kernel) (by decide +kernel) a ra bytes pre
  obtain ⟨backing,changes⟩ := holds.agrees.grow
  have same : SameTasks s.external u.external := SameTasks.of_backing changes
  have actualCode := codeAt_of_codeIn (s := s) (ib := [0x48,0x89,0x45,0xf8]) (rel.code.mono code)
    (by decide) (by decide)
  have engine := engineStep_of_ready s u tid ref i user ready.of_inputs
    (refusal_of_codeAt _ _ (by decide +kernel) actualCode.1 actualCode.2) stepped readyU same
  obtain ⟨dst,out,agree,_⟩ := rule th next s rel stepTh i
  rw [engine] at out
  obtain rfl : u = dst := by injection out
  exact ⟨u,stepped,classify_of_ready ref (tsc := i.tsc) (pageFaultPresent := i.pageFaultPresent) readyU same,agree,same⟩

theorem StoreFaultSite.unrepaired (site : StoreFaultSite K img t th p form task)
    (ha : Agrees L x) (hr : Running x t th)
    (group : x.machine.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    let addr := form.addr
    let base := pushTrappedAt x.machine.external t task addr
    let stop := afterPageFault (storeAccessFaultState (attemptState x.machine inputs.bits) form.bytes.length form.skip form.trace)
      t task addr 6
    growthStore? x.machine inputs = none ∧
      Engine.step Machine.Profile.platform x.machine (.run inputs) =
        match Syscalls.runOutcome (base.clearUnkillable task.process) []
            (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) with
        | .ok result => .next {stop with external := result.kernel} (.trap t (pushTrapAt addr) :: result.events)
        | .error stop => Step.Result.ofStop .unsupportedForm stop := by
  obtain ⟨_,mapped,unmapped,found,user,cpl,accepted,decode⟩ := site.instruction ha hr inputs
  exact storeFault_no_growth_traced (trace := form.trace) hr.current found user cpl mapped unmapped group fatal accepted decode refused

theorem Agrees.run_store_global_init (ha : Agrees L x) (hr : Running x t th)
    (site : StoreFaultSite K img t th p form task)
    (group : x.machine.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (global : task.process.requireNotGlobalInit x.machine.external.hostFacts.nestedPidNamespace = .error .exitInitNamespace)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) =
        .gap (.feature "exiting PID 1 without a known nested PID namespace") ∧
      step img K x (.run inputs) = .stuck := by
  let stopped := pushTrappedAt x.machine.external t task form.addr
  have ns : (stopped.clearUnkillable task.process).hostFacts.nestedPidNamespace =
      x.machine.external.hostFacts.nestedPidNamespace := by
    unfold KernelData.clearUnkillable
    split <;> rfl
  have gap := (site.unrepaired ha hr group fatal refused).2
  have result := fatal_global_init (stopped.clearUnkillable task.process) task.process
    (.killed Signal.SIGSEGV true) (ns ▸ global)
  rw [result] at gap
  refine ⟨gap, ?_⟩
  cases h : step img K x (.run inputs) with
  | reject => exact nomatch gap.symm.trans (step_reject.mp h)
  | next y events => exact nomatch gap.symm.trans (step_next h).1
  | stuck => rfl

private theorem StoreFaultSite.engine (site : StoreFaultSite K img t th p form task)
    (ha : Agrees L x) (hr : Running x t th)
    (group : x.machine.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    let addr := form.addr
    let base := pushTrappedAt x.machine.external t task addr
    let stop := afterPageFault (storeAccessFaultState (attemptState x.machine inputs.bits) form.bytes.length form.skip form.trace)
      t task addr 6
    growthStore? x.machine inputs = none ∧
      ∀ result, Syscalls.runOutcome (base.clearUnkillable task.process) [] (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) =
          .ok result →
        Engine.step Machine.Profile.platform x.machine (.run inputs) =
          .next {stop with external := result.kernel} (.trap t (pushTrapAt addr) :: result.events) := by
  obtain ⟨noGrowth, behavior⟩ := site.unrepaired ha hr group fatal refused
  exact ⟨noGrowth, fun result ran => by simpa only [ran] using behavior⟩

private theorem StoreFaultSite.featureGap (site : StoreFaultSite K img t th p form task)
    (ha : Agrees L x) (hr : Running x t th) (group : x.machine.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) (reason : String)
    (stopped : Syscalls.runOutcome ((pushTrappedAt x.machine.external t task form.addr).clearUnkillable task.process) []
      (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) = .error (.gap reason)) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) = .gap (.feature reason) ∧
      step img K x (.run inputs) = .stuck := by
  have native := (site.unrepaired ha hr group fatal refused).2
  rw [stopped] at native
  refine ⟨native, ?_⟩
  cases h : step img K x (.run inputs) with
  | reject => exact nomatch native.symm.trans (step_reject.mp h)
  | next y events => exact nomatch native.symm.trans (step_next h).1
  | stuck => rfl

theorem Agrees.run_store_missing_parent (ha : Agrees L x) (hr : Running x t th)
    (site : StoreFaultSite K img t th p form task) (only : OnlyTask x.machine t)
    (group : x.machine.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (robust : task.robustHead = 0) (clear : task.clearChildTid = 0) (missing : (lastExitParent task.process t x.machine.external.namespaceReaper proc.parentThread).isSome = true)
    (ordinary : task.process.requireNotGlobalInit x.machine.external.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = x.machine.external.namespaceReaper → ∀ pid child,
      x.machine.external.process? pid = some child → pid ≠ task.process →
        child.exitStatus.isSome = true ∧ child.parentThread = some t)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) = .gap (.feature "missing parent thread of an exiting process") ∧
      step img K x (.run inputs) = .stuck := by
  let trap := pushTrapAt form.addr
  let stopped := pushTrappedAt x.machine.external t task form.addr
  let member := {task with phase := .trapped trap}
  have located : x.machine.external.task? t = some task := (ha.running hr).1 ▸ site.entry
  have trapped : stopped.task? t = some member := by
    change (x.machine.external.setTask t member).task? t = _
    rw [task?_setTask,ite_eq_left rfl]
  apply site.featureGap ha hr group fatal refused
  exact forcedFatal_last_missing_parent stopped t member proc (.killed Signal.SIGSEGV true) trap trapped
    (toList_setTask_alone (only.toList located)) rfl group robust clear missing ordinary children

theorem Agrees.run_store_namespace_gap (ha : Agrees L x) (hr : Running x t th)
    (site : StoreFaultSite K img t th p form task) (only : OnlyTask x.machine t)
    (group : x.machine.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (robust : task.robustHead = 0) (clear : task.clearChildTid = 0) (init : task.process = .namespaceInit)
    (owner : t = x.machine.external.namespaceReaper)
    (nested : task.process.requireNotGlobalInit x.machine.external.hostFacts.nestedPidNamespace = .ok ())
    (other : ProcessId) (child : LinuxUser.Process) (different : other ≠ task.process)
    (present : x.machine.external.process? other = some child)
    (remains : ¬(child.exitStatus.isSome = true ∧ child.parentThread = some t))
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    Engine.step Machine.Profile.platform x.machine (.run inputs) = .gap (.feature "PID namespace shutdown with remaining processes") ∧
      step img K x (.run inputs) = .stuck := by
  let trap := pushTrapAt form.addr
  let stopped := pushTrappedAt x.machine.external t task form.addr
  let member := {task with phase := .trapped trap}
  have located : x.machine.external.task? t = some task := (ha.running hr).1 ▸ site.entry
  have trapped : stopped.task? t = some member := by
    change (x.machine.external.setTask t member).task? t = _
    rw [task?_setTask,ite_eq_left rfl]
  apply site.featureGap ha hr group fatal refused
  exact forcedFatal_last_namespace_gap stopped t member proc (.killed Signal.SIGSEGV true) trap trapped
    (toList_setTask_alone (only.toList located)) rfl group robust clear init owner nested other child different present remains

theorem Agrees.run_store_ordinary (ha : Agrees L x) (hr : Running x t th)
    (site : StoreFaultSite K img t th p form task) (only : OnlyTask x.machine t)
    (group : x.machine.external.process? task.process = some proc)
    (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (robust : task.robustHead = 0) (clear : task.clearChildTid = 0)
    (parent : lastExitParent task.process t x.machine.external.namespaceReaper proc.parentThread = none)
    (ordinary : task.process.requireNotGlobalInit x.machine.external.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = x.machine.external.namespaceReaper → ∀ pid child,
      x.machine.external.process? pid = some child → pid ≠ task.process →
        child.exitStatus.isSome = true ∧ child.parentThread = some t)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    ∃ y, step img K x (.run inputs) = .next y
        [.trap t (pushTrapAt form.addr), .exit task.process (proc.groupExit.getD (.killed Signal.SIGSEGV true))] ∧
      (∀ u, y.positions u = none) ∧ (∀ u, y.machine.external.task? u = none) ∧ Agrees L y := by
  let trap := pushTrapAt form.addr
  let stopped := pushTrappedAt x.machine.external t task form.addr
  let member := {task with phase := .trapped trap}
  have located : x.machine.external.task? t = some task := (ha.running hr).1 ▸ site.entry
  have trapped : stopped.task? t = some member := by
    change (x.machine.external.setTask t member).task? t = _
    rw [task?_setTask,ite_eq_left rfl]
  obtain ⟨dst,exit,empty⟩ := forcedFatal_last stopped t member proc (.killed Signal.SIGSEGV true)
    trap trapped (toList_setTask_alone (only.toList located)) rfl group robust clear parent ordinary children
  have gone (u : Tid) : dst.task? u = none := Std.TreeMap.getElem?_of_isEmpty empty
  obtain ⟨growth,engine⟩ := site.engine ha hr group fatal refused
  have ran := engine _ exit
  obtain ⟨last,agree⟩ := run_killed (L := L) hr.current hr.position
    (by rw [Thread.withStore_eq_self (ha.running hr).1]; exact site.stuck)
    (fun _ => by rw [grownStep_of_none th growth]; exact nofun) ran (fun u _ => gone u)
  exact ⟨_,last,fun _ => rfl,gone,agree⟩

theorem Agrees.run_store_fault_staged (ha : Agrees L x) (hr : Running x t th)
    (site : StoreFaultSite K img t th p form task) (alone : StagedKillAlone x.machine.external t task proc)
    (uncomm : proc.groupExit = none) (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (clear : task.clearChildTid ≠ 0)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    let addr := form.addr
    let base := pushTrappedAt x.machine.external t task addr
    ∃ y, step img K x (.run inputs) = .next y [.trap t (pushTrapAt addr)] ∧
      y.positions t = some (.kernel (.thread th)) ∧ (∀ u, u ≠ t → y.positions u = none) ∧
      y.machine.external = killedKernel base t task proc .enter ∧
      y.machine.external.current = none ∧ Agrees L y ∧
      ExitStaged y t (stagedWork proc (.killed Signal.SIGSEGV true) .enter) ∧
      KilledFrom y base t task proc .enter := by
  obtain ⟨growth, engine⟩ := site.engine ha hr alone.group fatal refused
  apply ha.settle_access_killed hr alone (site.user ha hr) uncomm clear inputs form.bytes.length form.skip form.addr form.trace
  intro ran exiting
  exact run_exited hr.current hr.position
    (by rw [Thread.withStore_eq_self (ha.running hr).1]; exact site.stuck)
    (fun _ => by rw [grownStep_of_none th growth]; exact nofun) (engine _ (by simpa [KernelData.clearUnkillable, alone.outsideInit, pushTrappedAt] using ran)) exiting

theorem Agrees.run_store_fault_staged_trace (ha : Agrees L x) (hr : Running x t th)
    (site : StoreFaultSite K img t th p form task) (alone : StagedKillAlone x.machine.external t task proc)
    (uncomm : proc.groupExit = none) (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (clear : task.clearChildTid ≠ 0)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    ∃ z, (linuxUserVM img K).run x (killedStagedDecisions inputs t) =
        ⟨z, [.trap t (pushTrapAt form.addr), .exit task.process (.killed Signal.SIGSEGV true)], .exhausted⟩ ∧
      (∀ u, z.positions u = none) ∧ z.machine.external =
        killedExitKernel (pushTrappedAt x.machine.external t task form.addr) t task proc := by
  obtain ⟨_, hs, _, _, kernel, _, agrees, _, inv⟩ :=
    ha.run_store_fault_staged hr site alone uncomm fatal clear refused
  exact KilledFrom.trace hs agrees inv kernel

theorem Agrees.run_store_fault_retired (ha : Agrees L x) (hr : Running x t th)
    (site : StoreFaultSite K img t th p form task) (alone : StagedKillAlone x.machine.external t task proc)
    (uncomm : proc.groupExit = none) (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (clear : task.clearChildTid = 0)
    (refused : StoreGrowthRefused x.machine.external task form.addr inputs) :
    ∃ y, step img K x (.run inputs) =
        .next y [.trap t (pushTrapAt form.addr), .exit task.process (.killed Signal.SIGSEGV true)] ∧
      (∀ u, y.positions u = none) ∧ (∀ u, y.machine.external.task? u = none) ∧ Agrees L y := by
  obtain ⟨final, ran, gone⟩ := fatal_trapped_retired alone uncomm clear (pushTrapAt form.addr)
  obtain ⟨growth, engine⟩ := site.engine ha hr alone.group fatal refused
  obtain ⟨hs, agrees⟩ := run_killed (L := L) hr.current hr.position
    (by rw [Thread.withStore_eq_self (ha.running hr).1]; exact site.stuck)
    (fun _ => by rw [grownStep_of_none th growth]; exact nofun) (engine _ (by simpa [KernelData.clearUnkillable, alone.outsideInit, pushTrappedAt] using ran)) (fun u _ => gone u)
  exact ⟨_, hs, fun _ => rfl, gone, agrees⟩

end
end LinuxUserProofs.VM
