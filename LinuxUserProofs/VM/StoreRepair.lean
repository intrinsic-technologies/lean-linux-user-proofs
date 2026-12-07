import LinuxUserProofs.VM.StoreFaultSite
import LinuxUserProofs.VM.StoreReplay
import LinuxUserProofs.Memory.Location

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

def StoreContinued {img : Image KernelData} {K} (L : Lifting img K) (x : State img)
    (t : Tid) (th : Thread KernelData) (addr : BitVec 64) (i : StepInputs) (width : Nat := 8) : Prop :=
  ∃ k next y, (growthStore? x.machine i = some k ∨ retryStore? x.machine i = some k) ∧
    Writable img.code k addr width ∧ (th.withStore k).step img = .next next ∧
    step img K x (.run i) = .next y [] ∧ Running y t next ∧ y.machine.external = next.cursor.store ∧ Agrees L y

def StoreExited {img : Image KernelData} {K} (L : Lifting img K) (x : State img)
    (t : Tid) (task : Task) (proc : LinuxUser.Process) (addr : BitVec 64) (i : StepInputs) : Prop :=
  ∃ present y, step img K x (.run i) = .next y [.trap t (writeTrapAt addr present),
      .exit task.process (proc.groupExit.getD (.killed Signal.SIGSEGV true))] ∧
    (∀ id, y.positions id = none) ∧ (∀ id, y.machine.external.task? id = none) ∧ Agrees L y

inductive LowStoreOutcome {img : Image KernelData} {K} (L : Lifting img K) (x : State img)
    (t : Tid) (th : Thread KernelData) (task : Task) (addr : BitVec 64) (i : StepInputs) (width : Nat := 8) : Prop where
  | continued : StoreContinued L x t th addr i width → LowStoreOutcome L x t th task addr i width
  | exited (p : LinuxUser.Process) : x.machine.external.process? task.process = some p →
      StoreExited L x t task p addr i → LowStoreOutcome L x t th task addr i width
  | rejected : x.machine.external.process? task.process = none →
      Engine.step Machine.Profile.platform x.machine (.run i) = .reject → step img K x (.run i) = .reject →
      LowStoreOutcome L x t th task addr i width
  | globalInit : task.process.requireNotGlobalInit x.machine.external.hostFacts.nestedPidNamespace = .error .exitInitNamespace →
      Engine.step Machine.Profile.platform x.machine (.run i) =
        .gap (.feature "exiting PID 1 without a known nested PID namespace") → step img K x (.run i) = .stuck →
      LowStoreOutcome L x t th task addr i width
  | missingParent (p : LinuxUser.Process) : x.machine.external.process? task.process = some p →
      p.parentThread.isSome = true → Engine.step Machine.Profile.platform x.machine (.run i) =
        .gap (.feature "missing parent thread of an exiting process") → step img K x (.run i) = .stuck →
      LowStoreOutcome L x t th task addr i width
  | namespaceShutdown (other : ProcessId) (child : LinuxUser.Process) :
      task.process = .namespaceInit → t = x.machine.external.namespaceReaper → other ≠ task.process →
      x.machine.external.process? other = some child → ¬(child.exitStatus.isSome = true ∧ child.parentThread = some t) →
      Engine.step Machine.Profile.platform x.machine (.run i) =
        .gap (.feature "PID namespace shutdown with remaining processes") → step img K x (.run i) = .stuck →
      LowStoreOutcome L x t th task addr i width

private def StoreAttempt (tid : Tid) (i : StepInputs) (fuel : Nat) (bits : List Bool)
    (failing : Option Nat) (s : KernelState) (out : Attempt.Result) (last : Option KernelData) : Prop :=
  Attempt.runRestarting Machine.Profile.platform tid i.tsc i.pageFaultPresent failing
    (fun _ _ => {}) fuel bits s = out ∧ lastRepair? tid i.tsc i.pageFaultPresent fuel bits failing s = last

private theorem StoreAttempt.completed {tid i fuel bits failing s u}
    (accept : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt i.tsc i.pageFaultPresent (attemptState s bits) u)
    (classify : Attempt.classify tid u = .completed u) :
    StoreAttempt tid i (fuel+1) bits failing s (.completed u) none := by
  refine ⟨runRestarting_of_step _ _ _ _ _ _ _ _ _ accept step classify,?_⟩
  simp only [lastRepair?,accept,Option.isNone_none,guard,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
  rw [step]
  simp [classify]

private theorem StoreAttempt.trapped {tid i fuel bits failing s u trap}
    (accept : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt i.tsc i.pageFaultPresent (attemptState s bits) u)
    (classify : Attempt.classify tid u = .trap trap u)
    (noCopy : Attempt.repairWrite? u.external tid trap = none)
    (noGrowth : Attempt.growStack? u.external tid trap (failing == some 0) = none) :
    StoreAttempt tid i (fuel+1) bits failing s (.trap trap u) none := by
  refine ⟨runRestarting_unrepaired _ _ _ _ _ _ _ _ _ _ _ accept step classify noCopy noGrowth,?_⟩
  simp only [lastRepair?,accept,Option.isNone_none,guard,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
  rw [step]
  simp [classify,noCopy,noGrowth]

private theorem StoreAttempt.grew {tid i fuel bits failing s u trap grown out last}
    (accept : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt i.tsc i.pageFaultPresent (attemptState s bits) u)
    (classify : Attempt.classify tid u = .trap trap u)
    (noCopy : Attempt.repairWrite? u.external tid trap = none)
    (growth : Attempt.growStack? u.external tid trap (failing == some 0) = some grown)
    (next : StoreAttempt tid i fuel (bits.drop u.oracle.position) (failing.map (·-1))
      {u with external := grown} out last) :
    StoreAttempt tid i (fuel+1) bits failing s out (some (last.getD grown)) := by
  refine ⟨(runRestarting_grows _ _ _ _ _ _ _ _ _ _ _ _ accept step classify noCopy growth).trans next.1,?_⟩
  simp only [lastRepair?,accept,Option.isNone_none,guard,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
  rw [step]
  simp [classify,noCopy,growth,next.2]

private theorem StoreAttempt.copied {tid i fuel bits failing s u trap copied out last}
    (accept : refusal (Attempt.fetch s.external) s.RIP = none)
    (step : StepAt i.tsc i.pageFaultPresent (attemptState s bits) u)
    (classify : Attempt.classify tid u = .trap trap u)
    (copy : Attempt.repairWrite? u.external tid trap = some copied)
    (next : StoreAttempt tid i fuel (bits.drop u.oracle.position) failing {u with external := copied} out last) :
    StoreAttempt tid i (fuel+1) bits failing s out (some (last.getD copied)) := by
  constructor
  · conv => lhs; unfold Attempt.runRestarting
    simp only [accept]
    rw [step]; simp only [classify,copy]; exact next.1
  · simp only [lastRepair?,accept,Option.isNone_none,guard,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
    rw [step]
    simp [classify,copy,next.2]

def storeGrown (k : KernelData) (t : Tid) (task : Task) (addr : BitVec 64)
    (count : Nat) (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :=
  (StackGrowth.grow (pushTrappedAt k t task addr) task.space 0 count perms kind).modifyTask t
    fun u => {u with phase := .user}

structure StoreRepairFrame (img : Image KernelData) (k next : KernelData) (t : Tid) (task : Task)
    (mapping : AddressSpace.Mapping) (bp : Nat) : Prop where
  current : next.current = some t
  tasks : ∀ id, next.task? id = k.task? id
  groups : next.processes = k.processes
  sockets : next.sockets = k.sockets
  namespaceId : next.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace
  reaper : next.namespaceReaper = k.namespaceReaper
  code : CodeInSpace img next task.space
  page : ∀ sp, next.space? task.space = some sp → sp.mapping? 0 = some mapping
  backed : mapping.backing = some bp
  allocated : bp < next.backing.nextPage
  separate : ∀ sp, next.space? task.space = some sp → ∀ x ∈ img.code,
    0 < x.1.toNat / BackingStore.pageSize ∧
    ∀ cell, Memory.location sp x.1.toNat = some cell → cell.1 < bp

theorem storeGrown_frame {img : Image KernelData} {k : KernelData} {t : Tid} {task : Task}
    {addr : BitVec 64} {count perms kind} {sp : AddressSpace}
    (current : k.current = some t) (found : k.task? t = some task) (user : task.phase = .user)
    (spaceFound : k.space? task.space = some sp) (zero : addr.toNat / BackingStore.pageSize = 0)
    (grow : StackGrowth.outcome k task.space ((k.limits? task).getD {}) addr.toNat = .grows 0 count perms kind)
    (code : CodeInSpace img k task.space)
    (owners : ∀ x ∈ img.code, ∃ f r, Owns sp f r ∧ f ≤ x.1.toNat / BackingStore.pageSize ∧
      x.1.toNat / BackingStore.pageSize < f+r.pageCount)
    (before : ∀ x ∈ img.code, ∀ cell, Memory.location sp x.1.toNat = some cell → cell.1 < k.backing.nextPage) :
    ∃ m, StoreRepairFrame img k (storeGrown k t task addr count perms kind) t task m k.backing.nextPage ∧
      m.permissions = perms ∧ m.kind = kind ∧ m.fileState = .file := by
  let stopped := pushTrappedAt k t task addr
  let grown := StackGrowth.grow stopped task.space 0 count perms kind
  let next := storeGrown k t task addr count perms kind
  obtain ⟨_,pos,_⟩ := stackGrowth_zero_range spaceFound zero grow
  have spaceFound' : stopped.space? task.space = some sp := spaceFound
  obtain ⟨dst,m,hd,hm,back,per,_,kind',file⟩ := stackGrowth_newMapping stopped task.space sp spaceFound'
    0 count 0 perms kind (Nat.le_refl _) (by omega)
  have code' : CodeInSpace img stopped task.space := code
  obtain ⟨codeG,cells⟩ := stackGrowth_code_zero (s := stopped) spaceFound' zero
    (show StackGrowth.outcome stopped task.space ((k.limits? task).getD {}) addr.toNat = _ from grow) code' owners before
  have same := stackGrowth_sameTasks stopped task.space 0 count perms kind
  have entries (id : Tid) : grown.task? id = stopped.task? id := by
    unfold KernelData.task?; rw [show grown.tasks = stopped.tasks from same.tasks]
  have pageBound : k.backing.nextPage < grown.backing.nextPage := by
    change stopped.backing.nextPage < (StackGrowth.grow stopped task.space 0 count perms kind).backing.nextPage
    rw [stackGrowth_nextPage]; exact Nat.lt_add_of_pos_right pos
  have sockets : next.sockets = k.sockets := by
    unfold next storeGrown StackGrowth.grow
    split <;> rfl
  have namespaceFields : grown.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace ∧ grown.namespaceReaper = k.namespaceReaper := by
    unfold grown StackGrowth.grow; split <;> exact ⟨rfl,rfl⟩
  refine ⟨m,⟨show next.current = some t from same.current.trans current,?_,same.processes,sockets,namespaceFields.1,
    namespaceFields.2,codeG,?_,by change m.backing = some stopped.backing.nextPage; simpa only [Nat.sub_self,Nat.add_zero] using back,pageBound,?_⟩,per,?_,file⟩
  · intro id
    change (grown.modifyTask t _).task? id = _
    rw [task?_modifyTask,entries,entries]
    simp only [stopped,pushTrappedAt,task?_setTask]
    by_cases eq : t = id
    · subst id
      simp [found]
      change {task with phase := .user} = task
      rw [←user]
    · simp [eq]
  · intro sp' hs
    obtain rfl := Option.some.inj (hd.symm.trans hs)
    exact hm
  · intro sp' hs x hx
    obtain ⟨positive,locations⟩ := cells sp' hs x hx
    exact ⟨positive,fun cell atCell => before x hx cell (locations ▸ atCell)⟩
  · cases kind <;> simpa [AddressSpace.BackingKind.advance] using kind'

theorem StoreRepairFrame.copy {img k grown t task m bp} (frame : StoreRepairFrame img k grown t task m bp)
    (found : k.task? t = some task) (user : task.phase = .user) (trap : Trap)
    (pf : trap.is X86.Helpers.PF_Exception = true) (write : trap.faultAccess = .write)
    (zero : trap.cr2.toNat / BackingStore.pageSize = 0) (permit : m.permissions.write = true)
    (file : AddressSpace.FilePage) (kind : m.kind = .privateFile file) (state : m.fileState = .file) :
    let stopped := grown.setTask t {task with phase := .trapped trap}
    ∃ repaired, Attempt.repairWrite? stopped t trap = some repaired ∧
      StoreRepairFrame img k repaired t task
        {m with backing := some grown.backing.nextPage, fileState := .copy} grown.backing.nextPage := by
  intro stopped
  obtain ⟨sp,spaceFound,code⟩ := frame.code
  let marked := {task with phase := .trapped trap}
  have trapped : stopped.task? t = some marked := (task?_setTask grown t t marked).trans (ite_eq_left rfl)
  let cp := {m with backing := some grown.backing.nextPage, fileState := .copy}
  let dst := sp.setPage 0 (.ofMapping cp)
  obtain ⟨copy,made,atDst,backing,tasks,current,groups,ns,reaper,page,away⟩ :=
    copyFilePage_private (k := stopped) (show stopped.space? task.space = some sp from spaceFound)
      (frame.page sp spaceFound) frame.backed kind state
  let repaired := copy.modifyTask t (fun u => {u with phase := .user})
  have mapped : stopped.mappingAt? marked.space trap.cr2.toNat = some m := by
    simp only [KernelData.mappingAt?,show stopped.space? marked.space = some sp from spaceFound,
      Option.bind_some,AddressSpace.mappingAt?,zero,frame.page sp spaceFound]
  have sockets : repaired.sockets = k.sockets := by
    have original : stopped.space? task.space = some sp := spaceFound
    simp only [KernelData.copyFilePage, original] at made
    cases h : sp.copyFilePage stopped.backing 0 with
    | none => simp [h] at made
    | some pair =>
      cases pair
      simp [h] at made
      subst copy
      exact frame.sockets
  have copyTasks (id : Tid) : copy.task? id = stopped.task? id := by
    simp only [KernelData.task?,tasks]
  have kept (id : Tid) : repaired.task? id = k.task? id := by
    change (copy.modifyTask t _).task? id = _
    rw [task?_modifyTask,copyTasks,copyTasks]
    simp only [stopped,task?_setTask]
    by_cases eq : t = id
    · subst id
      simp [found]
      change {task with phase := .user} = task
      rw [←user]
    · simp [eq,frame.tasks]
  have cells (x) (hx : x ∈ img.code) : Memory.location dst x.1.toNat = Memory.location sp x.1.toNat := by
    have pos := (frame.separate sp spaceFound x hx).1
    have same : dst.mappingAt? x.1.toNat = sp.mappingAt? x.1.toNat := away _ (Nat.ne_of_gt pos)
    simp only [Memory.location,AddressSpace.resolve,same]
  refine ⟨repaired,?_,⟨current.trans frame.current,kept,groups.trans frame.groups,sockets,ns.trans frame.namespaceId,
    reaper.trans frame.reaper,?_,?_,rfl,?_,?_⟩⟩
  · have copyAt : stopped.copyFilePage marked.space 0 = some copy := made
    simp [Attempt.repairWrite?,pf,write,trapped,mapped,permit,zero,copyAt,repaired,guard]
  · refine ⟨dst,atDst,?_⟩
    intro x hx
    obtain ⟨limit,mp,hm,exec,byte⟩ := code x hx
    obtain ⟨pos,alloc⟩ := frame.separate sp spaceFound x hx
    refine ⟨limit,mp,(away _ (Nat.ne_of_gt pos)).trans hm,exec,?_⟩
    change Memory.byte dst copy.backing x.1.toNat = _
    rw [Memory.byte,cells x hx]
    cases loc : Memory.location sp x.1.toNat with
    | none => simpa only [Memory.byte,loc] using byte
    | some cell =>
      change copy.backing.read cell.1 cell.2 = _
      have lt := Nat.lt_trans (alloc cell loc) frame.allocated
      have off := Memory.location_offset sp x.1.toNat cell.1 cell.2 loc
      rw [backing,LinuxUserProofs.Memory.read_copyPage]
      have pageOf : (cell.1 * BackingStore.pageSize + cell.2) / BackingStore.pageSize = cell.1 := by
        rw [Nat.mul_comm cell.1, Nat.mul_add_div (by decide +kernel : 0 < BackingStore.pageSize),Nat.div_eq_of_lt off,Nat.add_zero]
      rw [pageOf,ite_eq_right (show cell.1 ≠ stopped.backing.nextPage from Nat.ne_of_lt lt)]
      change grown.backing.read cell.1 cell.2 = _
      simpa only [Memory.byte,loc] using byte
  · intro out hs
    obtain rfl := Option.some.inj (atDst.symm.trans hs)
    exact page
  · change grown.backing.nextPage < copy.backing.nextPage
    rw [backing]; exact Nat.lt_succ_self _
  · intro out hs x hx
    obtain rfl := Option.some.inj (atDst.symm.trans hs)
    obtain ⟨pos,old⟩ := frame.separate sp spaceFound x hx
    exact ⟨pos,fun cell located => Nat.lt_trans (old cell ((cells x hx) ▸ located)) frame.allocated⟩

theorem StoreRepairFrame.writable {img k next t task m bp}
    (frame : StoreRepairFrame img k next t task m bp) (found : k.task? t = some task)
    (addr : BitVec 64) {width : Nat} (low : addr.toNat + width ≤ BackingStore.pageSize) (write : m.pagePermissions.write = true) :
    Writable img.code next addr width := by
  obtain ⟨sp,spaceFound,_⟩ := frame.code
  have taskAt := (frame.tasks t).trans found
  have space : Memory.space next = sp := by
    simp [Memory.space,KernelData.currentSpace?,KernelData.currentTask?,frame.current,taskAt,spaceFound]
  have atZero := frame.page sp spaceFound
  have pageSize : BackingStore.pageSize = 4096 := rfl
  have byteAt (j : Nat) (hj : j < width) : sp.mappingAt? (addr.toNat + j) = some m := by
    change sp.mapping? ((addr.toNat + j)/BackingStore.pageSize) = some m
    rw [Nat.div_eq_of_lt (by omega)]; exact atZero
  have low' : addr.toNat + width ≤ Memory.userLimit := Nat.le_trans low (by decide +kernel)
  refine ⟨low',fun j hj => ⟨m,space ▸ byteAt j hj,write⟩,?_⟩
  intro x hx i hi j hj cell located
  obtain rfl : i = 0 := by omega
  change Memory.location (Memory.space next) (x.1 + 0).toNat = some cell at located
  rw [show x.1 + 0 = x.1 by bv_omega,space] at located
  rw [space]
  have allocated := (frame.separate sp spaceFound x hx).2 cell located
  have small : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have byteCell := Memory.location_of_mapping sp (addr.toNat+j) m bp (byteAt j hj) frame.backed
  rw [small,byteCell]
  intro alias
  have eq := congrArg Prod.fst (Option.some.inj alias)
  exact (Nat.ne_of_lt allocated) eq.symm

private theorem stepAt_of_clearRF {tsc : BitVec 64} {pf : Bool} {s u : KernelState}
    (ready : ReadyToStepAt tsc pf (clearRF s)) (step : StepAt tsc pf (clearRF s) u) : StepAt tsc pf s u := by
  letI : Bindings := Profile.bindings tsc
  letI := Attempt.translation pf
  letI := Attempt.delivery
  letI := memoryModel tsc pf
  exact (step_clearRF s (show ReadyToStep (clearRF s) from ready).readyToStepCore).trans step

theorem StoreRepairFrame.denied {img k next t task m bp}
    (frame : StoreRepairFrame img k next t task m bp) (found : k.task? t = some task)
    {addr : BitVec 64} {width : Nat} (positive : 0 < width) (zero : addr.toNat / BackingStore.pageSize = 0) (denied : m.pagePermissions.write = false) :
    ¬ Writable img.code next addr width := by
  rintro ⟨_,w,_⟩
  obtain ⟨sp,spaceFound,_⟩ := frame.code
  obtain ⟨mp,hp,perm⟩ := w 0 positive
  have taskAt := (frame.tasks t).trans found
  have space : Memory.space next = sp := by
    simp [Memory.space,KernelData.currentSpace?,KernelData.currentTask?,frame.current,taskAt,spaceFound]
  simp only [space,Nat.add_zero,AddressSpace.mappingAt?,zero,frame.page sp spaceFound,Option.some.injEq] at hp
  subst mp; change m.pagePermissions.write = true at perm; simp_all

private theorem StoreRepairFrame.spaceOk {img original next t task m bp K} {x : State img}
    (frame : StoreRepairFrame img original next t task m bp) (same : original = x.machine.external)
    (found : original.task? t = some task) (running : Running x t u) {L : Lifting img K}
    (agree : Agrees L x) : SpaceOk img next x.positions := by
  obtain ⟨sid,_,live⟩ := (agree.machine ⟨t,_,running.position⟩).1
  obtain ⟨_,entry,eq⟩ := live t _ running.position
  rw [←same,found] at entry
  cases entry
  refine ⟨task.space,frame.code,?_⟩
  intro id pos hp
  obtain ⟨other,lookup,hs⟩ := live id pos hp
  exact ⟨other,(frame.tasks id).trans (same ▸ lookup),hs.trans eq.symm⟩

private def retryBase (form : StoreForm) (s : KernelState) : KernelState :=
  {s with Repeat_String_Operation := false, traceEventsRev := form.trace ++ s.traceEventsRev}

private theorem retryBase_ready {img K} {L : Lifting img K} {th s} (rel : InstrRel L th s) (form : StoreForm) :
    ReadyToStepAt 0 true (retryBase form s) := by
  letI := Profile.bindings 0
  letI := Attempt.translation true
  letI := Attempt.delivery
  letI := memoryModel 0 true
  exact ReadyToStep.of_fixedPart (s := clearRep s) rel.ready rfl rfl

private theorem retryBase_rf {img K} {L : Lifting img K} {th s} (rel : InstrRel L th s) (form : StoreForm) :
    Prelude.RFLAGS.ResumeFlagClear (retryBase form s).RFLAGS := by
  letI := Profile.bindings 0
  letI := Attempt.translation true
  letI := Attempt.delivery
  letI := memoryModel 0 true
  exact (show ReadyToStep (retryBase form s) from retryBase_ready rel form).ready.rf

private theorem retryBase_rel {img K} {L : Lifting img K} {th s} (rel : InstrRel L th s) (form : StoreForm) :
    InstrRel L th (retryBase form s) := by
  refine ⟨rel.user,(retryBase_ready rel form).readyMidRepAt,by intro h; contradiction,
    rel.fsgs,⟨rel.setup.lstar,rel.setup.sce⟩,rel.code,rel.store,?_⟩
  apply L.context rel.boundary
  obtain ⟨pc,atRegs⟩ := L.resumes rel.boundary
  exact ⟨pc,atRegs.of_read_eq (fun r => by cases r <;> rfl)⟩

private theorem StoreAttempt.writable {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {form : StoreForm} [replay : StoreReplay form] (rule : RunRule L)
    {k next t task m bp} (frame : StoreRepairFrame img k next t task m bp)
    (found : k.task? t = some task) (user : task.phase = .user)
    {th after : Thread KernelData} {s retry : KernelState} (rel : InstrRel L th s)
    (i : StepInputs) (fuel : Nat) (bits : List Bool) (failing : Option Nat)
    {map : Knows} {owner : Thread KernelData} (facts : form.facts map owner)
    (registers : At (map owner) owner.cursor.scope s) (memory : owner.cursor.store = next)
    (flags : replay.flags s.RFLAGS)
    (code : ∀ y ∈ codeRange s.RIP form.bytes, y ∈ img.code)
    (start : attemptState retry bits = accessRetryState (retryBase form s) form.bytes.length form.addr t task next bits)
    (write : Writable img.code next form.addr form.width) (stepTh : (th.withStore next).step img = .next after) :
    ∃ u, StoreAttempt t i (fuel+1) bits failing retry (.completed u) none ∧
      InstrRel L after u ∧ SameTasks next u.external := by
  let b := retryBase form s
  let r := accessRetryState b form.bytes.length form.addr t task next bits
  have ready := retryBase_ready rel form
  have cur := frame.current
  have atTask := (frame.tasks t).trans found
  obtain ⟨space,spaceFound,_⟩ := frame.code
  have available : (next.space? task.space).isSome = true := by rw [spaceFound]; rfl
  have bytes : CodeIn img.code {b with external := next} :=
    codeIn_of_space (m := {b with external := next}) cur atTask rfl frame.code
  have cert := accessRetry_instrRel L (retryBase_rel rel form) ready form.bytes.length form.addr t task next bits
    ⟨t,task,cur,atTask,user,available⟩ bytes
  have readyR := accessRetryState_ready 0 true b form.bytes.length form.addr t task next bits ready
  obtain ⟨ref,href,_⟩ := userExecution?_of (k := (clearRF r).external) cur atTask user available
  have regs : At (map owner) owner.cursor.scope (clearRF r) :=
    registers.of_read_eq (fun reg => (regRead_accessRetry reg b _ _ t task next bits (retryBase_rf rel form)).trans
      (by cases reg <;> rfl))
  have operands := regs.of_read_eq (fun reg => regRead_attemptState reg _ bits)
  have rf := accessRetryState_rflags b form.bytes.length form.addr t task next bits (retryBase_rf rel form)
  have startFlags : replay.flags (clearRF r).RFLAGS := rf ▸ flags
  have instCode : CodeIn (codeRange r.RIP form.bytes) (clearRF r) := cert.code.mono code
  obtain ⟨dst,native,readyDst,same⟩ := replay.execute facts i.tsc i.pageFaultPresent
    (attemptState (clearRF r) bits) operands memory (readyR.of_inputs.attemptState bits) startFlags instCode write
  have chunk := codeAt_of_codeIn (s := clearRF r) instCode (refusalFree_ne_nil form.accepted) form.short
  have permitted := refusal_of_codeAt (clearRF r) _ form.accepted chunk.1 chunk.2
  have classify := classify_of_readyMidRepAt ref readyDst same
  have engine := engineStep_of_step Machine.Profile.platform (clearRF r) dst t ref {i with bits}
    cur href (ReadyToStepAt.cpl readyR) permitted native classify
  obtain ⟨other,out,link,_⟩ := rule _ after _ cert stepTh {i with bits}
  rw [engine] at out
  obtain rfl : dst = other := by injection out
  have raw : StepAt i.tsc i.pageFaultPresent (attemptState retry bits) dst := by
    rw [start]
    exact stepAt_of_clearRF (s := r) readyR.of_inputs native
  have retryCode : refusal (Attempt.fetch retry.external) retry.RIP = none := by
    have mem := congrArg (fun m : KernelState => m.external) start
    have ip := congrArg (fun m : KernelState => m.RIP) start
    change retry.external = next at mem
    change retry.RIP = s.RIP at ip
    rw [mem,ip]
    exact permitted
  exact ⟨dst,.completed retryCode raw classify,link,same⟩

private theorem StoreFaultSite.grew {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x : State img} {t th p form task} (site : StoreFaultSite K img t th p form task)
    (ha : Agrees L x) (run : Running x t th) (i : StepInputs) {count perms kind}
    (allowed : i.failingStackGrowth ≠ some 0)
    (grow : StackGrowth.outcome x.machine.external task.space ((x.machine.external.limits? task).getD {})
      form.addr.toNat = .grows 0 count perms kind) :
    let addr := form.addr
    let fault := storeAccessFaultState (attemptState x.machine i.bits) form.bytes.length form.skip form.trace
    let stopped := afterPageFault fault t task addr 6
    let grown := storeGrown x.machine.external t task addr count perms kind
    ∃ ref : KernelData.UserExecution x.machine.external t, x.machine.external.userExecution? t = some ref ∧
      growthStore? x.machine i = some grown ∧
      ∀ out last, StoreAttempt t i (ref.space.pages.size+16) (i.bits.drop stopped.oracle.position)
        (i.failingStackGrowth.map (·-1)) {stopped with external := grown} out last →
        Attempt.run Machine.Profile.platform x.machine ref i = out ∧
        lastRepair? t i.tsc i.pageFaultPresent (ref.space.pages.size+17) i.bits i.failingStackGrowth x.machine =
          some (last.getD grown) := by
  intro addr fault stopped grown
  obtain ⟨sp,spaceFound,hole,found,user,cpl,accept,decode⟩ := site.instruction ha run i
  obtain ⟨ref,entry,_⟩ := userExecution?_of run.current found user (by rw [spaceFound]; rfl)
  let trap := pushTrapAt addr
  have trapped : stopped.external.task? t = some {task with phase := .trapped trap} := by
    change (x.machine.external.setTask t {task with phase := .trapped trap}).task? t = _; rw [task?_setTask,ite_eq_left rfl]
  have noCopy : Attempt.repairWrite? stopped.external t trap = none :=
    repairWrite?_afterPageFault spaceFound hole rfl
  have doGrow : Attempt.growStack? stopped.external t trap false = some grown :=
    growStack?_of_grows (task := {task with phase := .trapped trap}) rfl trapped grow
  have growNow : Attempt.growStack? stopped.external t trap (i.failingStackGrowth == some 0) = some grown := by
    simpa only [show (i.failingStackGrowth == some 0) = false from beq_eq_false_iff_ne.mpr allowed] using doGrow
  have denied := run_unmapped_stops x.machine t task ref {i with failingStackGrowth := some 0} fault addr
    run.current cpl accept decode spaceFound hole (growStack?_failed _ _ _)
  have vm : growthStore? x.machine i = some grown := by
    simp only [growthStore?,allowed,↓reduceIte,run.current,entry,denied]
    exact doGrow
  refine ⟨ref,entry,vm,?_⟩
  intro out last later
  have paired := StoreAttempt.grew accept decode (afterPageFault_classify _ t task addr 6 run.current)
    noCopy growNow later
  refine ⟨?_,paired.2⟩
  unfold Attempt.run
  simp only [cpl,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  exact paired.1

private theorem step_stuck_of_feature {img : Image KernelData} {K x i reason}
    (h : Engine.step Machine.Profile.platform x.machine (.run i) = .gap (.feature reason)) :
    step img K x (.run i) = .stuck := by
  cases s : step img K x (.run i) with
  | reject => exact nomatch h.symm.trans (step_reject.mp s)
  | next y ev => exact nomatch h.symm.trans (step_next s).1
  | stuck => rfl

private theorem finish_store {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x : State img} {t th p form task} (site : StoreFaultSite K img t th p form task)
    (ha : Agrees L x) (run : Running x t th) (i : StepInputs) {repaired m bp}
    (frame : StoreRepairFrame img x.machine.external repaired t task m bp)
    (chosen : growthStore? x.machine i = some repaired ∨ retryStore? x.machine i = some repaired)
    (write : Writable img.code repaired form.addr form.width) {after : Thread KernelData}
    (stepped : (th.withStore repaired).step img = .next after)
    (vm : grownStep img x.positions th x.machine i = .next after) {u : KernelState}
    (native : Engine.step Machine.Profile.platform x.machine (.run i) = .next u [])
    (rel : InstrRel L after u) (same : SameTasks repaired u.external) :
    LowStoreOutcome L x t th task form.addr i form.width := by
  obtain ⟨store,_,_,_⟩ := ha.running run
  have found : x.machine.external.task? t = some task := store ▸ site.entry
  have tasks (id : Tid) : u.external.task? id = x.machine.external.task? id := by
    rw [←frame.tasks id]; unfold KernelData.task?; rw [same.tasks]
  have cur := same.current.trans frame.current
  obtain ⟨moved,mem,_,agree⟩ := ha.run_grown run.current run.position found (site.user ha run)
    (by rw [Thread.withStore_eq_self store]; exact site.stuck) vm native rel cur ((tasks t).trans found)
    (site.user ha run) rfl (fun id _ => tasks id)
  exact .continued ⟨repaired,after,_,chosen,write,stepped,moved,
    ⟨cur,by simp [setPosition],task,(tasks t).trans found,site.user ha run⟩,mem,agree⟩

private theorem finish_store_fault {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x : State img} {t th pc form task} (site : StoreFaultSite K img t th pc form task)
    (ha : Agrees L x) (run : Running x t th) (only : OnlyTask x.machine t)
    (robust : task.robustHead = 0) (clear : task.clearChildTid = 0)
    (fatal : ∀ p, x.machine.external.process? task.process = some p → Engine.forcedHandler p task Signal.SIGSEGV = none)
    (i : StepInputs) {grown m bp} (frame : StoreRepairFrame img x.machine.external grown t task m bp)
    (zero : form.addr.toNat / BackingStore.pageSize = 0) (present : Bool) (stop : KernelState)
    (kernel : stop.external = grown.setTask t { task with phase := .trapped (writeTrapAt form.addr present)})
    (ref : KernelData.UserExecution x.machine.external t) (execution : x.machine.external.userExecution? t = some ref)
    (result : Attempt.run Machine.Profile.platform x.machine ref i = .trap (writeTrapAt form.addr present) stop)
    (stuck : grownStep img x.positions th x.machine i = .stuck) :
    LowStoreOutcome L x t th task form.addr i form.width := by
  let trap := writeTrapAt form.addr present
  let member := {task with phase := .trapped trap}
  have currentTask : x.machine.external.task? t = some task := (ha.running run).1 ▸ site.entry
  have found : stop.external.task? t = some member := by rw [kernel,task?_setTask,ite_eq_left rfl]
  have alone : stop.external.tasks.toList = [(t,member)] := by
    rw [kernel]
    apply toList_setTask_alone
    have one : OnlyTask ({x.machine with external := grown}) t := fun id q h => only id q ((frame.tasks id).symm ▸ h)
    exact one.toList ((frame.tasks t).trans currentTask)
  have groups (pid : ProcessId) : stop.external.process? pid = x.machine.external.process? pid := by
    rw [kernel]; change grown.processes.get? pid = _; rw [frame.groups]; rfl
  have ns : stop.external.hostFacts.nestedPidNamespace = x.machine.external.hostFacts.nestedPidNamespace := kernel ▸ frame.namespaceId
  have reaper : stop.external.namespaceReaper = x.machine.external.namespaceReaper := kernel ▸ frame.reaper
  obtain ⟨caller,atCaller,eqMember⟩ := taskAt?_of_task? found
  have engine := engineStep_trap run.current execution result atCaller
  cases group : x.machine.external.process? task.process with
  | none =>
    have rejected := engine.trans (trapped_no_process caller (by rw [eqMember]; exact (groups _).trans group) trap _)
    exact .rejected group rejected (step_reject.mpr rejected)
  | some proc =>
    have atProc : stop.external.process? member.process = some proc := (groups _).trans group
    obtain ⟨sp,spaceFound,_⟩ := frame.code
    have mapping : stop.external.mappingAt? caller.task.space trap.cr2.toNat = some m := by
      rw [eqMember,kernel]
      change (grown.space? task.space).bind (fun space => space.mapping? (form.addr.toNat/BackingStore.pageSize)) = _
      rw [spaceFound,zero]; exact frame.page sp spaceFound
    have past : Signal.pastEndFault stop.external caller.task trap = false := by
      simp [Signal.pastEndFault,mapping,AddressSpace.Mapping.pastEnd,frame.backed]
    have delivered := trapped_kill caller (by rw [eqMember]; exact atProc)
      (by simp [Signal.pastEndGap,past]) past (show Signal.trapSignal trap stop = some Signal.SIGSEGV from rfl)
      (by rw [eqMember]; exact fatal proc group) Machine.Profile.platform i.failingFrameGrowths
    rw [eqMember] at delivered
    have behavior := engine.trans delivered
    rcases requireNotGlobalInit_cases task.process x.machine.external.hostFacts.nestedPidNamespace
      with global | global
    ·
      have noExit : member.process.requireNotGlobalInit (stop.external.clearUnkillable member.process).hostFacts.nestedPidNamespace = .error .exitInitNamespace := by
        unfold KernelData.clearUnkillable; split <;> exact ns ▸ global
      rw [fatal_global_init _ _ _ noExit] at behavior
      exact .globalInit global behavior (step_stuck_of_feature behavior)
    · have ordinary : member.process.requireNotGlobalInit stop.external.hostFacts.nestedPidNamespace = .ok () := ns ▸ global
      by_cases children : member.process = .namespaceInit → t = stop.external.namespaceReaper →
          ∀ id q, stop.external.process? id = some q → id ≠ member.process →
            q.exitStatus.isSome = true ∧ q.parentThread = some t
      · cases parent : lastExitParent member.process t stop.external.namespaceReaper proc.parentThread with
        | none =>
          obtain ⟨dst,finished,gone⟩ := forcedFatal_last stop.external t member proc (.killed Signal.SIGSEGV true)
            trap found alone rfl atProc robust clear parent ordinary children
          rw [finished] at behavior
          have absent (id : Tid) : dst.task? id = none := Std.TreeMap.getElem?_of_isEmpty gone
          obtain ⟨out,agree⟩ := run_killed (L := L) run.current run.position
            (by rw [Thread.withStore_eq_self (ha.running run).1]; exact site.stuck)
            (by intro next; rw [stuck]; exact nofun) behavior (fun id _ => absent id)
          exact .exited proc group ⟨present,_,out,fun _ => rfl,absent,agree⟩
        | some owner =>
          have reported := forcedFatal_last_missing_parent stop.external t member proc (.killed Signal.SIGSEGV true)
            trap found alone rfl atProc robust clear (by rw [parent]; rfl) ordinary children
          rw [reported] at behavior
          have hasParent : proc.parentThread.isSome = true := by
            cases hp : proc.parentThread with
            | none => simp [lastExitParent,hp] at parent
            | some _ => rfl
          exact .missingParent proc group hasParent behavior (step_stuck_of_feature behavior)
      · have init : member.process = .namespaceInit := Classical.byContradiction fun ne => children fun eq => (ne eq).elim
        have leader : t = stop.external.namespaceReaper := Classical.byContradiction fun ne =>
          children fun _ eq => (ne eq).elim
        have bad : ∃ id q, stop.external.process? id = some q ∧ id ≠ member.process ∧
            ¬(q.exitStatus.isSome = true ∧ q.parentThread = some t) := by
          apply Classical.byContradiction
          intro none
          exact children fun _ _ id q h ne => Classical.byContradiction fun rest => none ⟨id,q,h,ne,rest⟩
        obtain ⟨id,q,h,ne,remains⟩ := bad
        have reported := forcedFatal_last_namespace_gap stop.external t member proc (.killed Signal.SIGSEGV true)
          trap found alone rfl atProc robust clear init leader ordinary id q ne h remains
        rw [reported] at behavior
        exact .namespaceShutdown id q init (leader.trans reaper) ne ((groups id).symm.trans h) remains
          behavior (step_stuck_of_feature behavior)

private theorem StoreRepairFrame.retry {img : Image KernelData} {s : KernelState} {k t task m bp}
    (frame : StoreRepairFrame img s.external k t task m bp)
    (found : s.external.task? t = some task) (user : task.phase = .user)
    (i : StepInputs) (ref : KernelData.UserExecution s.external t)
    (atRef : s.external.userExecution? t = some ref)
    (last : lastRepair? t i.tsc i.pageFaultPresent (ref.space.pages.size+17) i.bits i.failingStackGrowth s = some k) :
    retryStore? s i = some k := by
  obtain ⟨sp,spaceFound,_⟩ := frame.code
  obtain ⟨_,valid,_⟩ := userExecution?_of frame.current ((frame.tasks t).trans found) user (by rw [spaceFound]; rfl)
  simp only [retryStore?,ref.selected,atRef,Option.bind_eq_bind,Option.bind_some]
  rw [show ref.space.pages.size + Attempt.maxStackGrowths + 1 = ref.space.pages.size + 17 from rfl,last]
  simp [valid]

set_option backward.isDefEq.lazyWhnfCore false in
set_option maxHeartbeats 1500000 in
private theorem storeRetry_eq (form : StoreForm) (s : KernelState) (t : Tid) (task : Task)
    (err : BitVec 32) (k : KernelData) (bits : List Bool) :
    attemptState {afterPageFault (storeAccessFaultState s form.bytes.length form.skip form.trace) t task form.addr err with external := k} bits =
      accessRetryState (retryBase form s) form.bytes.length form.addr t task k bits := rfl

set_option maxHeartbeats 1500000 in
theorem Agrees.run_store_growing {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x : State img} {t th pc task} {form : StoreForm} [replay : StoreReplay form]
    (ha : Agrees L x) (rule : RunRule L) (run : Running x t th)
    (site : StoreFaultSite K img t th pc form task)
    (restored : ∀ {k m bp}, StoreRepairFrame img x.machine.external k t task m bp →
      form.facts (fun _ => K th) (th.withStore k)) (flags : replay.flags x.machine.RFLAGS)
    (only : OnlyTask x.machine t)
    (low : form.addr.toNat+form.width ≤ BackingStore.pageSize)
    (owners : ∀ x' ∈ img.code, ∃ f r, Owns (Memory.space x.machine.external) f r ∧
      f ≤ x'.1.toNat/BackingStore.pageSize ∧ x'.1.toNat/BackingStore.pageSize < f+r.pageCount)
    (allocated : ∀ x' ∈ img.code, ∀ cell, Memory.location (Memory.space x.machine.external) x'.1.toNat = some cell →
      cell.1 < x.machine.external.backing.nextPage)
    (robust : task.robustHead = 0) (clear : task.clearChildTid = 0)
    (fatal : ∀ p, x.machine.external.process? task.process = some p → Engine.forcedHandler p task Signal.SIGSEGV = none)
    (denied : ∀ k, ¬ Writable img.code k form.addr form.width → (th.withStore k).step img = .stuck)
    (writes : ∀ k, Writable img.code k form.addr form.width → ∃ after, (th.withStore k).step img = .next after)
    (i : StepInputs) (granted : ¬ StoreGrowthRefused x.machine.external task form.addr i) :
    LowStoreOutcome L x t th task form.addr i form.width := by
  classical
  let addr := form.addr
  let orig := x.machine.external
  have positive := form.positive
  have allowed : i.failingStackGrowth ≠ some 0 := fun eq => granted (.inl eq)
  have possible : ∃ count perm kind, StackGrowth.outcome orig task.space ((orig.limits? task).getD {}) addr.toNat =
      .grows 0 count perm kind := by
    obtain ⟨sp,spaceFound,_⟩ := site.instruction ha run i
    rcases h : StackGrowth.outcome orig task.space ((orig.limits? task).getD {}) addr.toNat with _ | _ | ⟨start,count,perms,kind⟩
    · exact (granted (.inr fun _ _ _ _ eq => nomatch h.symm.trans eq)).elim
    · exact (granted (.inr fun _ _ _ _ eq => nomatch h.symm.trans eq)).elim
    · have zero := (stackGrowth_zero_range spaceFound (Nat.div_eq_of_lt (by change addr.toNat + form.width ≤ _ at low; omega)) h).1
      subst start; exact ⟨count,perms,kind,rfl⟩
  obtain ⟨count,perms,kind,grow⟩ := possible
  obtain ⟨store,rel,regs,mapPc⟩ := ha.running run
  obtain rfl := Option.some.inj (mapPc.symm.trans site.pc)
  have found : x.machine.external.task? t = some task := store ▸ site.entry
  have user := site.user ha run
  have code := site.code
  obtain ⟨sp,spaceFound,_⟩ := site.instruction ha run i
  let b := retryBase form x.machine
  have ready := retryBase_ready rel form
  have space : Memory.space orig = sp := by simp [Memory.space,KernelData.currentSpace?,KernelData.currentTask?,run.current,found,spaceFound,orig]
  obtain ⟨sid,codeAt,which⟩ := (ha.machine ⟨t,_,run.position⟩).1
  obtain ⟨_,atT,hs⟩ := which t _ run.position
  rw [show x.machine.external.task? t = some task from found] at atT
  cases atT
  have zero : addr.toNat / BackingStore.pageSize = 0 := Nat.div_eq_of_lt (by change addr.toNat+form.width ≤ _ at low; omega)
  let grown := storeGrown orig t task addr count perms kind
  obtain ⟨m,frame,per,_,fileState⟩ := storeGrown_frame run.current found user spaceFound zero grow
    (hs ▸ codeAt) (space ▸ owners) (space ▸ allocated)
  let fault := storeAccessFaultState (attemptState x.machine i.bits) form.bytes.length form.skip form.trace
  let stopped := afterPageFault fault t task addr 6
  let first := {stopped with external := grown}
  let bits := i.bits.drop stopped.oracle.position
  have firstState : attemptState first bits = accessRetryState b form.bytes.length addr t task grown bits :=
    rfl
  let failing := i.failingStackGrowth.map (·-1)
  obtain ⟨ref,entry,growth,join⟩ := site.grew ha run i allowed grow
  have okG := frame.spaceOk rfl found run ha
  have complete (u : KernelState) (h : Attempt.run Machine.Profile.platform x.machine ref i = .completed u) :
      Engine.step Machine.Profile.platform x.machine (.run i) = .next u [] := by
    simp only [Engine.step,run.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,↓reduceIte,entry,h]
  by_cases write : m.pagePermissions.write = true
  · have writable := frame.writable found addr low write
    obtain ⟨after,moved⟩ := writes grown writable
    obtain ⟨u,done,link,same⟩ := StoreAttempt.writable (form := form) rule frame found user rel i
      (ref.space.pages.size+15) bits failing (restored frame) regs rfl flags code (retry := first) firstState writable moved
    have engine := complete u (join _ _ done).1
    have vm := (grownStep_of_some th growth okG (by rw [moved]; exact nofun)).trans moved
    exact finish_store site ha run i frame (.inl growth) writable moved vm engine link same
  · have deniedM : m.pagePermissions.write = false := Bool.eq_false_iff.mpr write
    have blocked := denied grown (frame.denied found form.positive zero deniedM)
    let r := accessRetryState b form.bytes.length addr t task grown bits
    let s := clearRF r
    let present := m.present && m.pagePermissions.allows .read && i.pageFaultPresent
    let trap := writeTrapAt addr present
    let stop := afterPageFault (storeAccessFaultState s form.bytes.length form.skip form.trace) t task addr (if present then 7 else 6)
    have gtask := (frame.tasks t).trans found
    obtain ⟨gs,whereG,_⟩ := frame.code
    have gc : grown.currentSpace? = some gs := by
      have curG : grown.current = some t := frame.current
      have tg : grown.task? t = some task := gtask
      have selectedG : grown.space? task.space = some gs := whereG
      simp [KernelData.currentSpace?,KernelData.currentTask?,curG,tg,selectedG]
    have kernel : stop.external = grown.setTask t {task with phase := .trapped trap} := rfl
    have ccode : CodeIn img.code {x.machine with external := grown} :=
      codeIn_of_space (m := {x.machine with external := grown}) frame.current gtask rfl frame.code
    have bytes := codeAt_of_codeIn (s := {x.machine with external := grown}) (ib := form.bytes)
      (ccode.mono code) (refusalFree_ne_nil form.accepted) form.short
    have accept := refusal_of_codeAt _ _ form.accepted bytes.1 bytes.2
    have rdy : ReadyToStepAt 0 true s := accessRetryState_ready 0 true b form.bytes.length addr t task grown bits ready
    have rregs : At (K th) th.cursor.scope s := regs.of_read_eq fun reg =>
      (regRead_accessRetry reg b _ _ t task grown bits (retryBase_rf rel form)).trans (by cases reg <;> rfl)
    have rflags : replay.flags s.RFLAGS := (accessRetryState_rflags b _ _ t task grown bits (retryBase_rf rel form)) ▸ flags
    have mapping : gs.mappingAt? addr.toNat = some m := by
      change gs.mapping? (addr.toNat/BackingStore.pageSize) = _
      rw [zero]
      exact frame.page gs whereG
    have decode : StepAt i.tsc i.pageFaultPresent s stop :=
      form.fault (K := fun _ => K th) (th := th.withStore grown) (restored frame) i.tsc i.pageFaultPresent s rregs rfl
        rdy.of_inputs.readyMidRepAt (fun _ => rdy.repeatClear) bytes.1 bytes.2 t task gs frame.current gtask user
        site.bound site.page gc (.denied m mapping deniedM)
    have raw : StepAt i.tsc i.pageFaultPresent (attemptState first bits) stop := by
      rw [firstState]
      exact stepAt_of_clearRF (s := r) (tsc := i.tsc) (pf := i.pageFaultPresent) rdy.of_inputs decode
    have classify : Attempt.classify t stop = .trap trap stop :=
      afterPageFault_classify _ t task addr _ frame.current
    let marked := {task with phase := .trapped trap}
    have trapped : stop.external.task? t = some marked := by
      rw [kernel,task?_setTask,ite_eq_left rfl]
    have mapped : stop.external.mappingAt? marked.space trap.cr2.toNat = some m := by
      rw [kernel]; change (grown.space? task.space).bind (fun sp => sp.mapping? (addr.toNat/BackingStore.pageSize)) = _
      rw [whereG,zero]; exact frame.page gs whereG
    have access : trap.faultAccess = .write := by cases hp : present <;> simp only [trap,writeTrapAt,hp] <;> rfl
    by_cases wants : m.permissions.write = true
    · have privatePage : ∃ file, m.kind = .privateFile file := by
        cases hk : m.kind <;> simp [AddressSpace.Mapping.pagePermissions,frame.backed,hk,fileState,wants] at deniedM ⊢
      obtain ⟨file,hk⟩ := privatePage
      obtain ⟨copied,repair,copiedFrame⟩ := frame.copy found user trap rfl access zero wants file hk fileState
      have repair' : Attempt.repairWrite? stop.external t trap = some copied := kernel ▸ repair
      let bits' := bits.drop stop.oracle.position
      have relR := accessRetry_instrRel L (retryBase_rel rel form) ready form.bytes.length addr t task grown bits
        ⟨t,task,frame.current,gtask,user,by rw [whereG]; rfl⟩ ccode
      have writable := copiedFrame.writable found addr low
        (by simp [AddressSpace.Mapping.pagePermissions,hk,wants])
      obtain ⟨after,moved⟩ := writes copied writable
      obtain ⟨u,final,link,same⟩ := StoreAttempt.writable (form := form) rule copiedFrame found user relR i
        (ref.space.pages.size+14) bits' failing (restored copiedFrame) rregs rfl rflags code (retry := {stop with external := copied})
        (storeRetry_eq form s t task _ copied bits') writable moved
      have resumed : StoreAttempt t i (ref.space.pages.size+16) bits failing first (.completed u) (some copied) :=
        StoreAttempt.copied (s := first) (i := i) (fuel := ref.space.pages.size+15) (bits := bits)
          (failing := failing) (u := stop) (last := none) accept raw classify repair' final
      obtain ⟨native,last⟩ := join _ _ resumed
      have chosen := copiedFrame.retry found user i ref entry last
      have vm := (grownStep_of_retry th growth okG blocked chosen (copiedFrame.spaceOk rfl found run ha)).trans moved
      exact finish_store site ha run i copiedFrame (.inr chosen) writable moved vm (complete u native) link same
    · have noWrite : m.permissions.write = false := Bool.eq_false_iff.mpr wants
      have noCopy : Attempt.repairWrite? stop.external t trap = none := by
        simp [Attempt.repairWrite?,show trap.is X86.Helpers.PF_Exception = true from rfl,access,
          trapped,mapped,noWrite,guard]
      have noGrowth : Attempt.growStack? stop.external t trap (failing == some 0) = none := by
        cases h : Attempt.growStack? stop.external t trap (failing == some 0) with
        | none => rfl
        | some next =>
          obtain ⟨_,_,task',start,len,ps,ks,lookup,out,_⟩ := growStack?_eq_some h
          rw [trapped] at lookup; cases lookup
          have stopSp : stop.external.space? marked.space = some gs := kernel ▸ whereG
          have hole := stackGrowth_grows_unmapped stopSp out
          change gs.mappings.contains (addr.toNat/BackingStore.pageSize) = false at hole
          rw [zero] at hole
          have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr
            (Option.isSome_of_eq_some ((LinuxUserProofs.Memory.getElem?_mappings gs 0).trans (frame.page gs whereG)))
          exact Bool.noConfusion (hole.symm.trans (Std.TreeMap.contains_iff_mem.mpr member))
      have halted : StoreAttempt t i (ref.space.pages.size+16) bits failing first (.trap trap stop) none :=
        StoreAttempt.trapped accept raw classify noCopy noGrowth
      obtain ⟨native,last⟩ := join _ _ halted
      have chosen := frame.retry found user i ref entry last
      have still := (grownStep_of_retry th growth okG blocked chosen okG).trans blocked
      exact finish_store_fault site ha run only robust clear fatal i frame zero present stop kernel ref entry native still

theorem Agrees.run_dtv_store_growing {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x : State img} {t th pc rbp task} (ha : Agrees L x) (rule : RunRule L) (run : Running x t th)
    (site : StoreFaultSite.dtv K img t th pc rbp task) (only : OnlyTask x.machine t)
    (low : (rbp-8).toNat+8 ≤ BackingStore.pageSize)
    (owners : ∀ x' ∈ img.code, ∃ f r, Owns (Memory.space x.machine.external) f r ∧
      f ≤ x'.1.toNat/BackingStore.pageSize ∧ x'.1.toNat/BackingStore.pageSize < f+r.pageCount)
    (allocated : ∀ x' ∈ img.code, ∀ cell, Memory.location (Memory.space x.machine.external) x'.1.toNat = some cell →
      cell.1 < x.machine.external.backing.nextPage)
    (robust : task.robustHead = 0) (clear : task.clearChildTid = 0)
    (fatal : ∀ p, x.machine.external.process? task.process = some p → Engine.forcedHandler p task Signal.SIGSEGV = none)
    (denied : ∀ k, ¬ Writable img.code k (rbp-8) 8 → (th.withStore k).step img = .stuck)
    (writes : ∀ k, Writable img.code k (rbp-8) 8 → ∃ after, (th.withStore k).step img = .next after)
    (i : StepInputs) (granted : ¬ StoreGrowthRefused x.machine.external task (rbp-8) i) :
    LowStoreOutcome L x t th task (rbp-8) i :=
  ha.run_store_growing rule run site (fun _ => site.base) trivial only low owners allocated robust clear fatal
    denied writes i granted

end LinuxUserProofs.VM
