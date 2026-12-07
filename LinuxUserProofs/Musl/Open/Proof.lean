import LinuxUserProofs.Musl.Open
import LinuxUserProofs.Musl.Unmapped
import LinuxUserProofs.Musl.WrapperCompose

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

structure OpenEffects (k dst : KernelData) : Prop where
  current : dst.current = k.current
  tasks : dst.tasks = k.tasks
  spaces : dst.spaces = k.spaces
  backing : dst.backing = k.backing
  processes : dst.processes = k.processes
  kvm : NoKvm dst
  armed : armedCount dst = armedCount k

theorem OpenEffects.task {k dst} (h : OpenEffects k dst) : dst.currentTask? = k.currentTask? := by
  have e : dst.task? = k.task? := by funext t; exact congrArg (fun m => m.get? t) h.tasks
  simp only [KernelData.currentTask?, h.current, e]

theorem OpenEffects.space {k dst} (h : OpenEffects k dst) : dst.currentSpace? = k.currentSpace? := by
  simp only [KernelData.currentSpace?, h.task, KernelData.space?, h.spaces]

theorem OpenEffects.calls {k dst} (h : OpenEffects k dst) (ready : CallsReady k) : CallsReady dst := by
  refine ⟨?_,h.kvm,?_⟩
  · exact ready.quiet.of_tasks h.current h.tasks
  · intro t a
    simpa only [HandlerAt, KernelData.task?, KernelData.process?, h.tasks,h.processes] using ready.noHandler t a

open scoped LinuxUserProofs.VM.FileTableOrder

private theorem open_effect_install {k : KernelData} {file : OpenFile} {table : FileTableId}
    {d : Nat} {clo : Bool} (hk : NoKvm k)
    (no : ∀ o, file.target ≠ .driver (.kvm o))
    (disarmed : isArmed file = false) :
    OpenEffects k (k.installOpenFile table d file clo) := by
  let dst := k.installOpenFile table d file clo
  have fa : ∀ q, dst.openFiles.openFiles.get? q = if k.freshOpenFile = q then
      some file else k.openFiles.openFiles.get? q := by
    intro q
    change (k.openFiles.openFiles.insert _ _).get? _ = _
    simp [Std.TreeMap.getElem?_insert]
  refine ⟨rfl,rfl,rfl,rfl,rfl,⟨?_,hk.vms⟩,?_⟩
  · intro q f found
    change dst.openFiles.openFiles.get? q = _ at found
    rw [fa] at found
    split at found
    · cases found; exact no
    · exact hk.files q f found
  · have equiv : (armedTimers dst).Equiv (armedTimers k) := by
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro q
      rw [armedTimers, armedTimers, Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_filter',
        ← Std.TreeMap.get?_eq_getElem?, ← Std.TreeMap.get?_eq_getElem?, fa]
      split <;> rename_i eq
      · subst q
        have fresh := freshOpenFile_get? k
        simp only [fresh, Option.filter_none, Option.filter_some, disarmed, Bool.false_eq_true, ↓reduceIte]
      · rfl
    exact equiv.size_eq

def OpenProvenance (flags : BitVec 32) (value : BitVec 64) (dst : KernelData) : Prop :=
  OpenSetsCloexec flags value → ∃ table, dst.currentFileTable? = some table ∧
    ∃ c : DescriptorContext dst table, c.descriptor = (value.setWidth 32).toNat

private theorem installProvenance {k : KernelData} {task : Task} {table : FileTable}
    {file : OpenFile} {d : Nat} {clo : Bool} {flags : BitVec 32}
    (hcur : k.currentTask? = some task) (ht : k.currentFileTable? = some table)
    (bound : flags &&& 0x80000 ≠ 0 → d < 2 ^ 31) :
    OpenProvenance flags (BitVec.ofNat 64 d) (k.installOpenFile task.fileTable d file clo) := by
  intro yes
  have hd := bound yes.1
  have fd : ((BitVec.ofNat 64 d).setWidth 32).toNat = d := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let dst := k.installOpenFile task.fileTable d file clo
  have hnow : dst.currentTask? = some task := hcur
  have existsTable : dst.currentFileTable? = some (table.insert d ⟨k.freshOpenFile,clo⟩) := by
    simp only [KernelData.currentFileTable?, hnow, Option.bind_some]
    simp only [KernelData.currentFileTable?, hcur, Option.bind_some, KernelData.fileTable?] at ht
    change (k.fileTables.modify task.fileTable _).get? task.fileTable = _
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
    simp only [Std.ReflCmp.compare_self, ↓reduceIte, ←Std.TreeMap.get?_eq_getElem?, ht, Option.map_some]
  refine ⟨_,existsTable,⟨d,⟨k.freshOpenFile,clo⟩,file,?_,?_⟩,fd.symm⟩
  · change (table.descriptors.insert d _).get? d = _
    simp
  · change (k.openFiles.openFiles.insert _ file).get? _ = _
    simp

private theorem errno_negative (e : Errno) (flags : BitVec 32) : ¬OpenSetsCloexec flags e.result := by
  intro ⟨_,h⟩
  have lo := e.property.1
  have hi := e.property.2
  obtain ⟨n,hr⟩ := e
  cases n with
  | zero => contradiction
  | succ n =>
    change ((BitVec.ofInt 64 (Int.negSucc n)).setWidth 32).msb = false at h
    rw [BitVec.ofInt_negSucc_eq_not_ofNat, BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat] at h
    change n+1 ≤ 4095 at hi
    omega

private theorem sameEffects {k k' : KernelData}
    (cur : k'.current = k.current) (tasks : k'.tasks = k.tasks) (sp : k'.spaces = k.spaces)
    (store : k'.backing = k.backing) (procs : k'.processes = k.processes)
    (files : k'.openFiles = k.openFiles)
    (kvm : k'.drivers.kvm = k.drivers.kvm) (hk : NoKvm k) : OpenEffects k k' := by
  refine ⟨cur,tasks,sp,store,procs,⟨?_,?_⟩,?_⟩
  · simpa only [files] using hk.files
  · simpa only [kvm] using hk.vms
  · simp only [armedCount, armedTimers, files]

local macro "creationKernel" : term => do
  let rootName := Lean.Name.num `_private.LinuxUser.Syscalls.Files.Open 0
  let name := ["LinuxUser", "Syscalls", "Files", "Open", "create"].foldl Lean.Name.str rootName
  return Lean.mkIdent name

private theorem choiceEffects {k : KernelData} {t : Task} {table : FileTable}
    (flags : BitVec 32) (request : Open.Request) (ht : k.currentTask? = some t) (hTable : k.currentFileTable? = some table)
    (hk : NoKvm k)
    (R : Open.Resources)
    (rId : R.fileTableId = t.fileTable)
    (frame : OpenTruncateTargets k R request (fun id _ => TruncateKeepsSpaces k id)) (hno : OpenNoKvm k R request)
    (bound : flags &&& 0x80000 ≠ 0 → ∀ d, FileTable.LowestFree R.fileTable R.descriptorLimit 0 d →
      d < 2^31)
    (c : Open.Choice k R request) :
    let res := Open.effect k R request c
    OpenEffects k res.kernel ∧ OpenProvenance flags res.value res.kernel := by
  cases c with
  | failed e failure =>
    refine ⟨?_, fun eligible => (errno_negative e flags eligible).elim⟩
    cases failure <;> try exact sameEffects rfl rfl rfl rfl rfl rfl rfl hk
    case truncation res path copied id md found requested regular err state =>
      cases state
      · exact sameEffects rfl rfl rfl rfl rfl rfl rfl hk
      · change OpenEffects k (k.truncateFileContents id 0)
        obtain ⟨fs, update⟩ := truncateContents_only_files (frame path copied id md found requested regular)
        rw [update]
        exact sameEffects rfl rfl rfl rfl rfl rfl rfl hk
  | openedExisting res path copied id md found after target kernel opened =>
    have no := hno path copied id md found target kernel opened
    obtain ⟨equal,armed⟩ := openTarget_kept opened
    subst kernel
    let f : OpenFile := ⟨target,0,Open.openStatus request.flags⟩
    let clo := request.flags &&& OpenFlags.O_CLOEXEC != 0
    let eff := Open.effect k R request (.openedExisting res path copied id md found after target k opened)
    have state : ∃ fs, eff.kernel =
        ({k with fileSystem := fs} : KernelData).installOpenFile t.fileTable res.descriptor f clo := by
      change ∃ fs, (if request.truncates (k.fileSystem.isDeviceNode id) && md.kind == .regular then
        k.truncateFile id 0 R.credentials else k).installOpenFile R.fileTableId _ _ _ = _
      rw [rId]
      split
      · rename_i yes
        obtain ⟨requested,regular⟩ := Bool.and_eq_true_iff.mp yes
        have reg : md.kind = .regular := by
          cases h : md.kind <;> rw [h] at regular <;> first | rfl | contradiction
        obtain ⟨fs,update⟩ := truncateFile_only_files R.credentials
          (frame path copied id md found requested reg)
        exact ⟨fs, by rw [update]⟩
      · exact ⟨k.fileSystem,rfl⟩
    obtain ⟨fs,update⟩ := state
    let k' := {k with fileSystem := fs}
    change OpenEffects k eff.kernel ∧ OpenProvenance flags (BitVec.ofNat 64 res.descriptor) eff.kernel
    rw [update]
    have same := open_effect_install (k := k') (table := t.fileTable) (d := res.descriptor)
      (clo := clo) (file := f) ⟨hk.files,hk.vms⟩ no (armed ..)
    exact ⟨⟨same.current,same.tasks,same.spaces,same.backing,same.processes,same.kvm,same.armed⟩,
      installProvenance (k := k') ht hTable (fun flags => bound flags _ res.lowest)⟩
  | created res path copied parent name md found inode fresh =>
    let k' : KernelData := (creationKernel k R parent name md request inode).2
    let f : OpenFile := ⟨.file k.freshFile,0,Open.openStatus request.flags⟩
    let clo := request.flags &&& OpenFlags.O_CLOEXEC != 0
    let dst := k'.installOpenFile t.fileTable res.descriptor f clo
    have same : OpenEffects k' dst := open_effect_install (k := k') ⟨hk.files,hk.vms⟩
      (fun _ e => by cases e) rfl
    change OpenEffects k (k'.installOpenFile R.fileTableId res.descriptor f clo) ∧
      OpenProvenance flags (BitVec.ofNat 64 res.descriptor)
        (k'.installOpenFile R.fileTableId res.descriptor f clo)
    rw [rId]
    exact ⟨⟨same.current,same.tasks,same.spaces,same.backing,same.processes,same.kvm,same.armed⟩,
      installProvenance (k := k') ht hTable (fun flags => bound flags _ res.lowest)⟩

variable {cpu : CpuInfo}

theorem OpenEffects.process {k dst} (h : OpenEffects k dst) : dst.currentProcess? = k.currentProcess? := by
  simp only [KernelData.currentProcess?,h.task,KernelData.process?,h.processes]

theorem openReady_phase {k k' : KernelData} {t : Tid} {a : RawArguments}
    (hc : k.current = some t) (ph : PhaseChanged k k' t) (h : OpenReady k a) : OpenReady k' a := by
  obtain ⟨task,phase,ht,_,_,rfl⟩ := ph
  have ct : k.currentTask? = some task := by simp [KernelData.currentTask?,hc,ht]
  let u := k.setTask t {task with phase}
  have ct' : u.currentTask? = some {task with phase} := by
    simp [u,KernelData.currentTask?,hc,task?_setTask]
  obtain ⟨task₀,proc,lim,space,table,fs,ht₀,hp,hl,hs,htab,hfs,bnd,path,alloc,gap,frame,nokvm⟩ := h
  obtain rfl := Option.some.inj (ht₀.symm.trans ct)
  have pr : u.currentProcess? = k.currentProcess? := by simp only [KernelData.currentProcess?,ct,ct']; rfl
  have sp : u.currentSpace? = k.currentSpace? := by simp only [KernelData.currentSpace?,ct,ct']; rfl
  have tb : u.currentFileTable? = k.currentFileTable? := by simp only [KernelData.currentFileTable?,ct,ct']; rfl
  have fsc : u.currentFsContext? = k.currentFsContext? := by simp only [KernelData.currentFsContext?,ct,ct']; rfl
  refine ⟨_,proc,lim,space,table,fs,ct',pr.trans hp,hl,sp.trans hs,tb.trans htab,fsc.trans hfs,bnd,?_,alloc,?_,frame,?_⟩
  · intro v m
    specialize path v m
    dsimp only at path ⊢
    split at path <;> rename_i he <;> rw [show u.backing = k.backing from rfl] <;>
      simp only [he]
    · exact path.setPhase hc ht phase
    · exact fun word => (path word).setPhase hc ht phase
  · refine ⟨gap.1,gap.2.1,?_,gap.2.2.2⟩
    intro p prep id md lookup reason
    rw [openTarget_setTask]
    have ok := gap.2.2.1 p prep id md lookup
    cases ho : Open.openTarget k (Open.Arguments.decode a).toRequest id md with
    | ok => simp [Except.map]
    | error e => exact (ok e ho).elim
  · intro p prep id md lookup target k' opened o
    rw [openTarget_setTask] at opened
    cases ho : Open.openTarget k (Open.Arguments.decode a).toRequest id md with
    | error => simp [ho, Except.map] at opened
    | ok pair =>
      obtain ⟨target₀, k₀⟩ := pair
      simp only [ho, Except.map, Except.ok.injEq, Prod.mk.injEq] at opened
      exact opened.1 ▸ nokvm p prep id md lookup target₀ k₀ ho o

private theorem openStringPassed {k : KernelData} {R : Open.Request} {space : AddressSpace} {t : Task}
    (ht : k.currentTask? = some t) (hs : k.space? t.space = some space)
    (acc : OpenPathAccess k space R) (flags : R.flagsValid = true)
    (modeled : R.hasUnmodeledFlags = false) (ctx : Context) (cur : ctx.kernel = k) :
    (checkUserString R.pathAddress pathMax).run ctx = .ok ((),ctx) := by
  subst k
  specialize acc flags modeled
  unfold checkUserString
  simp only [StateT.run_bind,StateT.run_get,pure_bind,ht,hs]
  dsimp only at acc
  split at acc <;> rename_i eq <;> simp only [eq]
  · exact checkUserAccessFor_run_of_ok _ _ _ _ _ (acc t ht).1 (acc t ht).2
  · split
    · rename_i small
      have ⟨no,grows⟩ := acc small t ht
      have passed := checkUserAccessFor_run_of_ok t _ _ _ ctx no grows
      simp only [checkUserAccessFor,StateT.run_bind,StateT.run_get,pure_bind,no,
        Option.isSome_none,Bool.false_eq_true,↓reduceIte] at passed
      exact passed
    · rfl

theorem open_run {k : KernelData} (a : Open.Arguments) (t : Task) (proc : LinuxUser.Process)
    (space : AddressSpace) (tab : FileTable) (fs : FsContext) (limit : Nat)
    (ht : k.currentTask? = some t) (hp : k.currentProcess? = some proc)
    (hl : (Open.nofileLimit proc).toOption = some limit) (hs : k.currentSpace? = some space)
    (htab : k.currentFileTable? = some tab) (hf : k.currentFsContext? = some fs)
    (acc : OpenPathAccess k space a.toRequest) (answers : List Answer) :
    let R : Open.Resources := ⟨space,tab,fs,t.credentials,t.fileTable,limit,k.descriptorCeilingNat⟩
    let ctx : Context := ⟨k,answers,[],some [],cpu⟩
    (Open.execute a).run ctx = ((Open.Choice.read k R a.toRequest) >>= fun c =>
      applyEffect (Open.effect k R a.toRequest c)).run ctx := by
  dsimp only
  have selected : k.space? t.space = some space := by
    simpa only [KernelData.currentSpace?,ht,Option.bind_some] using hs
  simp only [Open.execute,Open.Request.execute,StateT.run_bind,StateT.run_get,pure_bind,
    open_resources_read k t proc space tab fs limit ht hp hl hs htab hf]
  dsimp only [bind,Except.bind]
  by_cases yes : (a.toRequest.flagsValid && !a.toRequest.hasUnmodeledFlags) = true
  · have both : a.toRequest.flagsValid = true ∧ a.toRequest.hasUnmodeledFlags = false := by simpa only [Bool.and_eq_true,Bool.not_eq_true'] using yes
    obtain ⟨valid,modeled⟩ := both
    have check := openStringPassed ht selected acc valid modeled
      ⟨k,answers,[],some [],cpu⟩ rfl
    simp only [StateT.run] at check
    simp only [yes,ite_true,StateT.run,StateT.bind,check,bind,Except.bind]
  · simp only [ite_eq_right yes]
    rfl

theorem acceptedChoice {k : KernelData} (a : Open.Arguments) (t : Task)
    (proc : LinuxUser.Process) (space : AddressSpace) (tab : FileTable) (fs : FsContext) (limit : Nat)
    (ht : k.currentTask? = some t) (hp : k.currentProcess? = some proc)
    (hl : (Open.nofileLimit proc).toOption = some limit) (hs : k.currentSpace? = some space)
    (htab : k.currentFileTable? = some tab) (hf : k.currentFsContext? = some fs)
    (acc : OpenPathAccess k space a.toRequest) (answers rest : List Answer)
    (R : Open.Resources := ⟨space,tab,fs,t.credentials,t.fileTable,limit,k.descriptorCeilingNat⟩)
    (c : Open.Choice k R a.toRequest)
    (definitionR : R = ⟨space,tab,fs,t.credentials,t.fileTable,limit,k.descriptorCeilingNat⟩)
    (ran : (Open.Choice.read k R a.toRequest).run ⟨k,answers,[],some [],cpu⟩ =
      .ok (c,⟨k,rest,[],some [],cpu⟩)) :
    (Open.execute a).run ⟨k,answers,[],some [],cpu⟩ =
      .ok ((Open.effect k R a.toRequest c).value,
        ⟨(Open.effect k R a.toRequest c).kernel,rest,[],some [],cpu⟩) := by
  subst R
  rw [open_run _ _ _ _ _ _ _ ht hp hl hs htab hf acc,StateT.run_bind,ran]
  dsimp only [bind,Except.bind]
  rfl

local macro "split_failed" h:ident : tactic => `(tactic| (
  repeat' (first | (split at $h:ident) | (dsimp only at $h:ident; split at $h:ident))
  all_goals first | (cases $h:ident; done) | (injection $h:ident with $h:ident; subst $h:ident; try decide) | skip))

private theorem descriptorFile_failed {k table d e}
    (h : FileInode.DescriptorFile.ofDescriptor k table d = .failed e) : Errno.restartCode? e.result = none := by
  unfold FileInode.DescriptorFile.ofDescriptor at h
  split_failed h

private theorem lookupStart_failed {k table fs dirfd path e}
    (h : PathInit.lookupStart k table fs dirfd path = .failed e) : Errno.restartCode? e.result = none := by
  unfold PathInit.lookupStart PathInit.LookupStart.ofDescriptor at h
  split_failed h
  exact descriptorFile_failed (by assumption)

private theorem lookup_failed {k R req path e}
    (h : Open.lookup k R req path = .failed e) : Errno.restartCode? e.result = none := by
  unfold Open.lookup at h
  split_failed h
  exact lookupStart_failed (by assumption)

private theorem descriptorReservationError_restart (x : DescriptorReservationError) :
    Errno.restartCode? x.toErrno.result = none := by
  rcases x with _ | g
  · decide
  · cases g <;> decide

private theorem ext4FileOpenErrorAllowed_restart (md : FileMetadata) :
    ∀ c ∈ Errno.restartCodes, Open.ext4FileOpenErrorAllowed md c = false := by
  intro c hc
  unfold Open.ext4FileOpenErrorAllowed implementationOf
  cases md.fileSystemType with
  | none => simp
  | some t =>
    rw [Bool.and_eq_false_iff]
    right
    cases t <;> simp only [Errno.restartCodes, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl | rfl | rfl <;> decide

private theorem afterLookupDeterministicError_some {req md dn ex x}
    (h : Open.afterLookupDeterministicError req md dn ex = some x) : x = Errno.EPERM ∨ x = Errno.ETXTBSY := by
  unfold Open.afterLookupDeterministicError at h
  split at h
  · cases h; exact .inl rfl
  · dsimp only at h
    split at h
    · cases h; exact .inr rfl
    · cases h

theorem open_failure_restart {k R req e} (f : Open.Failure k R req e) :
    Errno.restartCode? e.result = none := by
  cases f with
  | preparation error allowed =>
    cases hp : Open.prepare k R req with
    | fixedFailure x =>
      rw [hp] at allowed; subst allowed
      unfold Open.prepare at hp
      split_failed hp
    | pathFailure x =>
      rw [hp] at allowed
      rcases allowed with rfl | rfl
      · unfold Open.prepare at hp
        split_failed hp
        rename_i err _
        cases err <;> decide
      · decide
    | ready _ => rw [hp] at allowed; subst allowed; decide
    | gap _ => rw [hp] at allowed; exact allowed.elim
  | descriptor _ _ failure => exact descriptorReservationError_restart _
  | openFile _ _ _ failure => cases failure <;> decide
  | lookupDeterministic _ _ _ error occurs => exact lookup_failed occurs
  | lookupAllocation => decide
  | lookupStorage _ _ _ error => cases error <;> decide
  | existingAfterLookup _ _ _ file md _ _ allowed =>
    refine not_restart_of (P := fun err =>
      Open.existingAfterLookupErrorAllowed req md
        (k.fileSystem.isDeviceNode file) (k.fileInUseForExec file)
        (Open.writersExcludeLeases k file) err k.hostFacts.nsmMinor = true)
      allowed fun c hc bad => ?_
    have ext := ext4FileOpenErrorAllowed_restart md c hc
    simp only [Errno.restartCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    unfold Open.existingAfterLookupErrorAllowed at bad
    split at bad
    · rename_i x hx
      rcases afterLookupDeterministicError_some hx with rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) at bad
    · have hdrv : ∀ d c, Driver.openErrorAllowed d c = false := by intro d c; cases d <;> rfl
      simp only [ext, Open.leaseBreakErrorAllowed] at bad
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [hdrv, Option.any_eq_true] at bad
  | creation _ _ _ _ _ _ _ error => cases error <;> decide
  | createdAfterLookup _ _ _ _ _ _ _ _ _ _ allowed =>
    refine not_restart_of (P := fun e => _ = true) allowed fun c hc bad => ?_
    unfold Open.createdAfterLookupErrorAllowed at bad
    rw [ext4FileOpenErrorAllowed_restart _ c hc] at bad
    simp only [Errno.restartCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Open.leaseBreakErrorAllowed] at bad
    rcases hc with rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) at bad
  | truncation _ _ _ _ _ _ _ _ error => cases error <;> decide

theorem open_effect_restart {k : KernelData} {R : Open.Resources} {request : Open.Request}
    (bound : ∀ r : DescriptorReservation R.fileTable R.descriptorLimit 0, r.descriptor < 2 ^ 31)
    (c : Open.Choice k R request) : Errno.restartCode? (Open.effect k R request c).value = none := by
  cases c with
  | failed e failure => exact open_failure_restart failure
  | openedExisting reservation =>
    have h31 : reservation.descriptor < 2 ^ 31 := bound reservation
    have h64 : reservation.descriptor < 2 ^ 64 - 516 := Nat.lt_of_lt_of_le h31 (by decide)
    apply restartCode?_eq_none_of_lt
    show (BitVec.ofNat 64 reservation.descriptor).toNat < _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h64 (by decide))]
    exact h64
  | created reservation =>
    have h31 : reservation.descriptor < 2 ^ 31 := bound reservation
    have h64 : reservation.descriptor < 2 ^ 64 - 516 := Nat.lt_of_lt_of_le h31 (by decide)
    apply restartCode?_eq_none_of_lt
    show (BitVec.ofNat 64 reservation.descriptor).toNat < _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h64 (by decide))]
    exact h64

def OpenReturned (k : KernelData) (a : RawArguments) (v : BitVec 64) (dst : KernelData) : Prop :=
  OpenEffects k dst ∧ (∃ proc, dst.currentProcess? = some proc) ∧ OpenProvenance (a.arg2.setWidth 32) v dst ∧
    Errno.restartCode? v = none

theorem open_every {k : KernelData} {a : RawArguments} (h : OpenReady k a) (hk : NoKvm k)
    (answers : List Answer) (cpu : CpuInfo) :
    (∃ err, Syscalls.execute k Open.number a answers cpu = .error (.input err)) ∨
      ∃ value dst, OpenReturned k a value dst ∧
        Syscalls.execute k Open.number a answers cpu = .ok ⟨.returns value,dst,[]⟩ := by
  obtain ⟨t,p,l,s,tab,fs,ht,hp,hl,hs,htab,hf,bound,acc,_,gap,frame,no⟩ := h
  let R : Open.Resources := ⟨s,tab,fs,t.credentials,t.fileTable,l,k.descriptorCeilingNat⟩
  let args := Open.Arguments.decode a
  obtain ⟨e,ng,ran⟩ | ⟨c,rest,ran⟩ := open_choice_every_truncation (growths := some []) (cpu := cpu)
    k R args.toRequest gap.1 gap.2.1 gap.2.2.1 gap.2.2.2.1 gap.2.2.2.2 answers []
  · have fail : (Open.execute args).run ⟨k,answers,[],some [],cpu⟩ = .error (.input e) := by
      rw [open_run _ _ _ _ _ _ _ ht hp hl hs htab hf acc,StateT.run_bind,ran]; rfl
    have refused := growingStacks_run_refused _ ⟨k,answers,[],none,cpu⟩ _ ng fail
    refine .inl ⟨e,runOutcome_release_error k answers (Outcome.returns <$> growingStacks (Open.execute args)) _ ?_⟩
    simp only [StateT.run_map,refused]; rfl
  · let effect := Open.effect k R args.toRequest c
    obtain ⟨eff,prov⟩ := choiceEffects (a.arg2.setWidth 32) args.toRequest ht htab hk R rfl frame no
      (fun _ fd low => bound ⟨fd,low⟩) c
    have allowed : OpenReturned k a effect.value effect.kernel :=
      ⟨eff,⟨p,eff.process.trans hp⟩,prov,open_effect_restart (fun r => bound r) c⟩
    have run := acceptedChoice args _ _ _ _ _ _ ht hp hl hs htab hf acc answers rest R c rfl ran
    have grown := growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ run
    have body : (Outcome.returns <$> growingStacks (Open.execute args)).run ⟨k,answers,[],none,cpu⟩ =
        .ok (.returns effect.value,⟨effect.kernel,rest,[],none,cpu⟩) := by
      rw [StateT.run_map,grown]; rfl
    exact runOutcome_release_every _ allowed body eff.kvm.allKvmReferenced
      (by change effect.kernel.currentTask?.isSome = true; rw [eff.task,ht]; rfl)

theorem open_some {k : KernelData} {a : RawArguments} (h : OpenReady k a) (hk : NoKvm k)
    (cpu : CpuInfo) : ∃ answers value dst, OpenReturned k a value dst ∧
      Syscalls.execute k Open.number a answers cpu = .ok ⟨.returns value,dst,[]⟩ := by
  obtain ⟨t,p,l,s,tab,fs,ht,hp,hl,hs,htab,hf,bound,acc,_,gap,frame,no⟩ := h
  let R : Open.Resources := ⟨s,tab,fs,t.credentials,t.fileTable,l,k.descriptorCeilingNat⟩
  let args := Open.Arguments.decode a
  obtain ⟨answers,c,ran⟩ := open_choice_exists (cpu := cpu) k R args.toRequest gap.1
  let effect := Open.effect k R args.toRequest c
  obtain ⟨eff,prov⟩ := choiceEffects (a.arg2.setWidth 32) args.toRequest ht htab hk R rfl frame no
    (fun _ fd low => bound ⟨fd,low⟩) c
  have run := acceptedChoice args _ _ _ _ _ _ ht hp hl hs htab hf acc answers [] R c rfl ran
  have grown := growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ run
  have body : (Outcome.returns <$> growingStacks (Open.execute args)).run ⟨k,answers,[],none,cpu⟩ =
      .ok (.returns effect.value,⟨effect.kernel,[],[],none,cpu⟩) := by rw [StateT.run_map,grown]; rfl
  exact ⟨answers,effect.value,effect.kernel,⟨eff,⟨p,eff.process.trans hp⟩,prov,
    open_effect_restart (fun r => bound r) c⟩,
    runOutcome_release_returns _ _ _ _ _ body eff.kvm.allKvmReferenced
      (by change effect.kernel.currentTask?.isSome = true; rw [eff.task,ht]; rfl)⟩

end LinuxUserProofs.Musl

namespace LinuxUserProofs.Musl.Open
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl.Open.Generated.Fn.open_

private abbrev Regs := Values Value Reg.count
private abbrev atBlock (label : Nat) (body : Body KernelData) (v : Regs)
    (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"open", label, 0, ⟨v, body, m⟩, stack⟩

private abbrev saved : List (Fin Reg.count) := [5,12,13,14,15,22,39,50,51,53]

private theorem flagsMatch (f mask : BitVec 32) : ~~~f &&& mask = 0 ↔ f &&& mask = mask := by
  simp only [BitVec.eq_of_getElem_eq_iff, BitVec.getElem_and, BitVec.getElem_not]
  constructor <;> intro h i hi <;> specialize h i hi <;> cases h1 : f[i] <;> cases h2 : mask[i] <;> simp_all

private theorem largeFlag (f : BitVec 32) :
    (mergeByteReg 6 ((f.setWidth 64).extractLsb' 8 8 ||| 128) (f.setWidth 64)).setWidth 32 =
      f ||| 0x8000 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((X86.Runtime.setSlice (f.setWidth 64) 8 8 ((f.setWidth 64).extractLsb' 8 8 ||| 128)).setWidth 32).getLsbD i = _
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have bit15 (j : Nat) : (0x8000 : BitVec 32).getLsbD j = decide (j = 15) := by
    change (BitVec.twoPow 32 15).getLsbD j = _
    simp [BitVec.getLsbD_twoPow, eq_comm]
  have bit7 (j : Nat) : (128 : BitVec 8).getLsbD j = decide (j = 7) := by
    change (BitVec.twoPow 8 7).getLsbD j = _
    simp [BitVec.getLsbD_twoPow, eq_comm]
  rw [bit15,bit7]
  split <;> rename_i h
  · simp [show i - 8 < 8 by omega, show 8 + (i-8) = i by omega, show i < 64 by omega,
        show (i-8=7) ↔ i=15 by omega]
  · simp [show i < 64 by omega, show i ≠ 15 by omega]

private theorem storeFrame {cm v m k} (w : WrapperEntry cm v m openDepth) {i n : Nat}
    (val : BitVec n) (size : n/8 ≤ i) (inside : i ≤ openDepth)
    (prev : KeptApart m k [wrapperFrame v openDepth]) :
    KeptApart m (memStore k (v[4].get 64 - BitVec.ofNat 64 i) val) [wrapperFrame v openDepth] := by
  obtain ⟨b,hs⟩ := memStore_kernel_eq k (v[4].get 64 - BitVec.ofNat 64 i) val
  refine ⟨by obtain ⟨_,rfl⟩ := prev.1; exact ⟨b,hs⟩,?_⟩
  intro p low ap
  have fr := ap _ List.mem_cons_self
  have off := w.offset i inside
  exact (memLoad_memStore_apart_kernel _ val low
    (prev.apart (fr.sub w.frame.1.1 (by omega) (by change _ ≤ (wrapperFrame v openDepth).1.toNat + openDepth; omega)))).trans
    (prev.2 p low ap)

private theorem loadAt_storeAt {cm v m k} (w : WrapperEntry cm v m openDepth)
    (prev : KeptApart m k [wrapperFrame v openDepth]) {i j n l} (val : BitVec l)
    (hi : i ≤ openDepth) (hj : j ≤ openDepth) (ni : n/8 ≤ i) (lj : l/8 ≤ j)
    (sep : i+l/8 ≤ j ∨ j+n/8 ≤ i) :
    memLoad (memStore k (v[4].get 64 - BitVec.ofNat 64 j) val) (v[4].get 64 - BitVec.ofNat 64 i) n =
      memLoad k (v[4].get 64 - BitVec.ofNat 64 i) n :=
  memLoad_memStore_apart_kernel _ _ (w.slot ni hi).2.1
    (prev.apart (w.stackApart hi hj (by omega) (by omega) sep))

private abbrev p (v : Regs) := v[4].get 64
private abbrev m0 (v : Regs) (m : KernelData) := memStore m (p v-8) (v[3].get 64)
private abbrev m1 (v : Regs) (m : KernelData) := memStore (m0 v m) (p v-40) (v[2].get 64)

private structure PathRegs (v a : Regs) : Prop where
  rsp : a[4].get 64 = p v-88
  rbx : a[3].get 64 = (openFlags v).setWidth 64
  rdi : a[7].get 64 = v[7].get 64
  keep : RegistersPreserved saved v a

private structure ModePath {img : Image KernelData} (π : Placement) (v : Regs) (m : KernelData)
    (stack : List (Frame KernelData)) (n : Nat) (a : Regs) (k : KernelData) : Prop where
  path : StepsN img n (atBlock 0 (b0 π) v m stack) (atBlock 3 (b3 π) a k stack)
  bound : n ≤ 17
  regs : PathRegs v a
  mode : a[1].get 64 = openMode (openFlags v) (v[2].get 64)
  kept : KeptApart m k [wrapperFrame v openDepth]
  savedRBX : memLoad k (p v-8) 64 = v[3].get 64

private def regsWith (v : Regs) (rax := v[0]) (rcx := v[1]) (rdx := v[2]) (rbx := v[3])
    (rsp := v[4]) (rsi := v[6]) (rdi := v[7]) (r8 := v[8]) (r9 := v[9]) (zf := v[19]) (sf := v[20]) : Regs :=
  #v[rax, rcx, rdx, rbx, rsp, v[5], rsi, rdi,
    r8, r9, v[10], v[11], v[12], v[13], v[14], v[15],
    v[16], v[17], v[18], zf, sf, v[21], v[22], v[23],
    v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31],
    v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
    v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47],
    v[48], v[49], v[50], v[51], v[52], v[53], v[54]]

private def after0 (v : Regs) : Regs :=
  regsWith v (rbx := ⟨64,(openFlags v).setWidth 64⟩) (rsp := ⟨64,p v-88⟩)
    (zf := Value.ofBool ((andFlags (openFlags v &&& 0x40)).ZF.getD false))

private def after1 (v : Regs) : Regs :=
  let mask := ~~~((v[3].get 64).setWidth 32)
  regsWith v (rax := ⟨64,mask.setWidth 64⟩) (rcx := ⟨64,0⟩)
    (zf := Value.ofBool ((testFlags (mask &&& 0x410000)).ZF.getD false))

private def after2 (v : Regs) (mode : BitVec 32) : Regs :=
  regsWith v (rax := ⟨64,p v+32⟩) (rcx := ⟨64,mode.setWidth 64⟩)

private def after3 (v : Regs) (rsp : BitVec 64) : Regs :=
  regsWith v (rdx := ⟨64,(((v[3].get 64).setWidth 32 ||| 0x8000).signExtend 64)⟩)
    (rsp := ⟨64,rsp⟩) (rsi := ⟨64,v[7].get 64⟩) (rdi := ⟨64,2⟩) (r8 := ⟨64,0⟩) (r9 := ⟨64,0⟩)

private theorem mode_path {img : Image KernelData} {π v m} (stack : List (Frame KernelData))
    (hf : img.func "open" = some (ir π)) (w : WrapperEntry img.code v m openDepth) :
    ∃ n a k, ModePath (img := img) π v m stack n a k := by
  let f := openFlags v
  let A : Prop := f &&& 64 ≠ 0
  let B : Prop := f &&& 0x410000 = 0x410000
  let f0 := after0 v
  let f1 := after1 f0
  let start := atBlock 0 (b0 π) v m stack
  let k := m1 v m
  have M0 := storeFrame w (i := 8) (v[3].get 64) (by decide) (by decide) (.refl _ _)
  have M1 := storeFrame w (i := 40) (v[2].get 64) (by decide) (by decide) M0
  change KeptApart m k [wrapperFrame v openDepth] at M1
  have W (i n : Nat) (hn : n ≤ i) (hi : i ≤ openDepth) := (w.slot (i := i) (n := n) hn hi).1
  have R (i n : Nat) (hn : n ≤ i) (hi : i ≤ openDepth) := (w.slot (i := i) (n := n) hn hi).2
  have W8 : Writable img.code m (p v-8) 8 := W 8 8 (by decide) (by decide)
  have W40 : Writable img.code (m0 v m) (p v-40) 8 := M0.writable (W 40 8 (by decide) (by decide))
  have RB : memLoad k (p v-8) 64 = v[3].get 64 :=
    (loadAt_storeAt w M0 (i := 8) (j := 40) (v[2].get 64) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ W8)
  have first : PathRegs v f0 := ⟨rfl,rfl,rfl,by
    change RegistersPreserved [5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl⟩
  have second : PathRegs v f1 := ⟨first.rsp,first.rbx,first.rdi,by
    change RegistersPreserved [5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl⟩
  have branch0 : ((!(andFlags (openFlags v &&& 64)).ZF.getD false) = true) ↔ A := by
    change (!(f &&& 64 == 0) = true) ↔ f &&& 64 ≠ 0
    simp
  have branch1 : ((!(testFlags (~~~((f0[3].get 64).setWidth 32) &&& 4259840)).ZF.getD false) = true) ↔ ¬B := by
    change (!(~~~((f.setWidth 64).setWidth 32) &&& 4259840 == 0) = true) ↔ ¬B
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    change (!(~~~f &&& 4259840 == 0) = true) ↔ ¬(f &&& 4259840 = 4259840)
    simp; exact not_congr (flagsMatch f 4259840)
  have varargs {j a} (regs : PathRegs v a)
      (taken : A ∨ B) (bound : j ≤ 11)
      (path : StepsN img j start (atBlock 2 (b2 π) a k stack)) :
      ∃ n a k, ModePath (img := img) π v m stack n a k := by
    let q := p v
    let t := memStore k (q-80) (16 : BitVec 32)
    let t' := memStore t (q-72) (p a+96)
    let t'' := memStore t' (q-64) (p a+32)
    have sp := regs.rsp
    change p a = q-88 at sp
    have s8 : p a+8=q-80 := by rw [sp]; bv_omega
    have s16 : p a+16=q-72 := by rw [sp]; bv_omega
    have s24 : p a+24=q-64 := by rw [sp]; bv_omega
    have s48 : p a+48=q-40 := by rw [sp]; bv_omega
    have Mt := storeFrame w (i := 80) (16 : BitVec 32) (by decide) (by decide) M1
    have Mt' := storeFrame w (i := 72) (p a+96) (by decide) (by decide) Mt
    have Mt'' := storeFrame w (i := 64) (p a+32) (by decide) (by decide) Mt'
    have ld64 : memLoad t (q-40) 64 = v[2].get 64 :=
      (loadAt_storeAt w M1 (i := 40) (j := 80) (16 : BitVec 32) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ W40)
    have ld32 : memLoad t (q-40) 32 = (v[2].get 64).setWidth 32 := by
      have slice := extractLsb'_memLoad t (q-40) (n := 64) 0 32 (by decide) (by decide) (by decide)
      rw [ld64, ← BitVec.setWidth_eq_extractLsb' (by decide)] at slice
      change _ = memLoad t (q-40+0) 32 at slice
      rw [show q-40+0=q-40 from by bv_omega] at slice
      exact slice.symm
    let out := after2 a ((v[2].get 64).setWidth 32)
    have step : (atBlock 2 (b2 π) a k stack).blockStep img = .next (atBlock 3 (b3 π) out t'' stack) := by
      rw [Thread.blockStep_enter hf,b2_eval]; dsimp only
      change Thread.transfer _ _ _ _ (if Writable _ k (p a+8) 4 then _ else _) = _
      simp only [show a[4].get 64 = p a from rfl,s8,s16,s24,s48]
      rw [ite_eq_left (show Writable img.code k (q-80) 4 from M1.writable (W 80 4 (by decide) (by decide))),
        ite_eq_left (show Readable t (q-40) 4 from Mt.readable (R 40 4 (by decide) (by decide))),
        ite_eq_left (show Writable img.code t (q-72) 8 from Mt.writable (W 72 8 (by decide) (by decide))),
        ite_eq_left (show Writable img.code t' (q-64) 8 from Mt'.writable (W 64 8 (by decide) (by decide)))]
      rw [Thread.transfer_jump_local, Thread.enter_of_blocks hf (body := b3 π) rfl]
      exact congrArg (fun mode => Thread.Outcome.next (atBlock 3 (b3 π) (after2 a mode) t'' stack)) ld32
    refine ⟨j+6,out,t'',path.trans (StepsN.of_blockStep (F := ir π) hf step),by omega,
      ⟨regs.rsp,regs.rbx,regs.rdi,regs.keep.trans ?_⟩,?_,Mt'',?_⟩
    · change RegistersPreserved [5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
    · unfold openMode
      rw [ite_eq_left taken]; rfl
    · exact (loadAt_storeAt w Mt' (i := 8) (j := 64) (p a+32) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((loadAt_storeAt w Mt (i := 8) (j := 72) (p a+96) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((loadAt_storeAt w M1 (i := 8) (j := 80) (16 : BitVec 32) (by decide) (by decide) (by decide) (by decide) (by decide)).trans RB))
  dsimp only [m0, p] at W40
  unfold openFlags at branch0
  by_cases ha : A
  · have step : start.blockStep img = .next (atBlock 2 (b2 π) f0 k stack) := by
      rw [Thread.blockStep_enter hf,b0_eval]; dsimp only
      rw [ite_eq_left W8, ite_eq_left W40, ite_eq_left (branch0.mpr ha),
        Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b2 π) rfl]
      rfl
    exact varargs first (.inl ha) (j := 6) (by decide) (StepsN.of_blockStep (F := ir π) hf step)
  · have step : start.blockStep img = .next (atBlock 1 (b1 π) f0 k stack) := by
      rw [Thread.blockStep_enter hf,b0_eval]; dsimp only
      rw [ite_eq_left W8, ite_eq_left W40, ite_eq_right (fun g => ha (branch0.mp g)),
        Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b1 π) rfl]
      rfl
    have path : StepsN img 6 start (atBlock 1 (b1 π) f0 k stack) := StepsN.of_blockStep (F := ir π) hf step
    by_cases hb : B
    · have step1 : (atBlock 1 (b1 π) f0 k stack).blockStep img = .next (atBlock 2 (b2 π) f1 k stack) := by
        rw [Thread.blockStep_enter hf,b1_eval,ite_eq_right (fun bad => branch1.mp bad hb),
          Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b2 π) rfl]; rfl
      exact varargs second (.inr hb) (j := 11) (by decide) (path.trans (StepsN.of_blockStep (F := ir π) hf step1))
    · have step1 : (atBlock 1 (b1 π) f0 k stack).blockStep img = .next (atBlock 3 (b3 π) f1 k stack) := by
        rw [Thread.blockStep_enter hf,b1_eval,ite_eq_left (branch1.mpr hb),
          Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b3 π) rfl]; rfl
      refine ⟨11,f1,k,path.trans (StepsN.of_blockStep (F := ir π) hf step1),by decide,second,?_,M1,RB⟩
      unfold openMode; rw [ite_eq_right (not_or_intro ha hb)]; rfl

private theorem cpEntry {img : Image KernelData} {π v m} (stack : List (Frame KernelData))
    (hf : img.func "open" = some (ir π)) (w : WrapperEntry img.code v m openDepth) :
    ∃ n u a k, n ≤ 27 ∧ StepsN img n (atBlock 0 (b0 π) v m stack) u ∧ u.fn = "open" ∧ u.stack = stack ∧
      u.step img = .ofOption (Thread.enterFn img "__syscall_cp" a k
        (.call "open" 4 (some ⟨64,π.pc code 27⟩) :: stack)) ∧
      KeptApart m k [wrapperFrame v openDepth] ∧ UnmappedKept m k ∧
      a[3].get 64 = (openFlags v).setWidth 64 ∧
      a[4].get 64 = p v-112 ∧ RegistersPreserved [5,12,13,14,15,22,39,50,51,53] v a ∧
      memLoad k (p v-8) 64 = v[3].get 64 ∧ memLoad k (a[4].get 64) 64 = π.pc code 27 ∧
      Readable k (a[4].get 64) 8 ∧ Readable k (a[4].get 64+8) 8 ∧
      ∀ ready outcome, let c : SyscallCpCall := ⟨a,k,ready,outcome⟩
        c.number = Files.Open.number ∧ c.arguments = openArguments v := by
  obtain ⟨j,b,s,⟨path,hj,regs,mode,S,RB⟩⟩ := mode_path stack hf w
  let a := after3 b (p b-24)
  let q := p v
  let z := memStore s (q-104) (0 : BitVec 64)
  let link := π.pc code 27
  let k := memStore z (q-112) link
  let entry := atBlock 3 (b3 π) b s stack
  have sp := regs.rsp
  change p b = q-88 at sp
  have q16 : p b-16=q-104 := by rw [sp]; bv_omega
  have q24 : p b-24=q-112 := by rw [sp]; bv_omega
  have asp : a[4].get 64=q-112 := q24
  have arg : a[4].get 64+8=q-104 := by rw [asp]; bv_omega
  have zkept := storeFrame w (i := 104) (0 : BitVec 64) (by decide) (by decide) S
  have kkept := storeFrame w (i := 112) link (by decide) (by decide) zkept
  have Wz : Writable img.code s (q-104) 8 := S.writable (w.slot (i := 104) (by decide) (by decide)).1
  have Wk : Writable img.code z (q-112) 8 := zkept.writable (w.slot (i := 112) (by decide) (by decide)).1
  have step : entry.blockStep img = .ofOption (Thread.enterFn img "__syscall_cp" a k
      (.call "open" 4 (some ⟨64,link⟩) :: stack)) := by
    rw [Thread.blockStep_enter hf,b3_eval]; dsimp only
    simp only [show b[4].get 64 = p b from rfl,q16,q24]
    rw [ite_eq_left Wz, ite_eq_left Wk,largeFlag]
    change Thread.Outcome.ofOption (Thread.enterFn img "__syscall_cp" _ _ _) = _
    congr 2
    · exact congrArg (after3 b) q24.symm
  obtain ⟨i,u,hi,tail,name,st,move⟩ := before_transfer (F := ir π) entry hf
  change i ≤ 10 at hi
  have load0 : memLoad k (q-104) 64 = 0 :=
    (loadAt_storeAt w zkept (i := 104) (j := 112) link (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ Wz)
  have pushed := memLoad_memStore_kernel _ _ _ (n := 64) (by decide) (by decide) link Wk
  have unmapped : UnmappedKept m k := ((UnmappedKept.of_steps path).trans
    (.store s (q-104) (0 : BitVec 64))).trans (.store z (q-112) link)
  refine ⟨j+i,u,a,k,by omega,path.trans tail,name,st,move.trans step,kkept,unmapped,regs.rbx,asp,regs.keep.trans ?_,
    ?_,asp ▸ pushed,asp ▸ kkept.readable (w.slot (i := 112) (by decide) (by decide)).2,
    arg ▸ kkept.readable (w.slot (i := 104) (by decide) (by decide)).2,?_⟩
  · change RegistersPreserved [5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  · exact (loadAt_storeAt w zkept (i := 8) (j := 112) link (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((loadAt_storeAt w S (i := 8) (j := 104) (0 : BitVec 64) (by decide) (by decide) (by decide) (by decide) (by decide)).trans RB)
  · intro ready outcome
    refine ⟨by change (2 : BitVec 64) &&& 0xffffffff = 2; decide +kernel,?_⟩
    have flags : (b[3].get 64).setWidth 32 = openFlags v := by
      rw [regs.rbx, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]; rfl
    change RawArguments.mk (b[7].get 64) (((b[3].get 64).setWidth 32 ||| 0x8000).signExtend 64)
      (b[1].get 64) 0 0 (memLoad k (a[4].get 64+8) 64) = _
    rw [flags,regs.rdi,mode,arg,load0]
    rfl

private def popped (w : Regs) (k : KernelData) : Regs :=
  regsWith w (rcx := ⟨64,memLoad k (w[4].get 64+8) 64⟩)
    (rdx := ⟨64,memLoad k (w[4].get 64) 64⟩) (rsp := ⟨64,w[4].get 64+16⟩)
    (rdi := ⟨64,openResult (w[0].get 64)⟩) (sf := Value.ofBool ((w[0].get 64).setWidth 32).msb)

private def tested (w : Regs) : Regs :=
  let bits := ((w[3].get 64).setWidth 32 &&& 0x80000)
  regsWith w (rbx := ⟨64,bits.setWidth 64⟩) (zf := Value.ofBool (bits == 0))

private def fcntlArgs (w : Regs) : Regs :=
  regsWith w (rax := ⟨64,72⟩) (rsi := ⟨64,2⟩) (rdx := ⟨64,1⟩)

private theorem regsWith_keeps {v : Regs} {ax cx dx bx sp si di zf sf} :
    RegistersPreserved calleeSaved.tail v (regsWith v ax cx dx bx sp si di v[8] v[9] zf sf) := by
  change RegistersPreserved [5,12,13,14,15,22,39,50,51,53] _ _
  program_keep <;> subst_vars <;> rfl

private theorem afterPop {img : Image KernelData} {π w k stack}
    (hf : img.func "open" = some (ir π))
    (r0 : Readable k (w[4].get 64) 8) (r8 : Readable k (w[4].get 64+8) 8) :
    let u := popped w k
    if ((w[0].get 64).setWidth 32).msb then
      StepsN img 5 (atBlock 4 (b4 π) w k stack) (atBlock 8 (b8 π) u k stack)
    else StepsN img 5 (atBlock 4 (b4 π) w k stack) (atBlock 5 (b5 π) u k stack) := by
  dsimp only
  have flag : (testFlags ((w[0].get 64).setWidth 32 &&& (w[0].get 64).setWidth 32)).SF.getD false =
      ((w[0].get 64).setWidth 32).msb := by rw [BitVec.and_self]; rfl
  split <;> rename_i h
  · apply StepsN.of_blockStep (t := atBlock 4 (b4 π) w k stack) (F := ir π) hf
    rw [Thread.blockStep_enter hf,b4_eval,ite_eq_left r0,ite_eq_left r8,flag,ite_eq_left h,
      Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b8 π) rfl]; rfl
  · apply StepsN.of_blockStep (t := atBlock 4 (b4 π) w k stack) (F := ir π) hf
    rw [Thread.blockStep_enter hf,b4_eval,ite_eq_left r0,ite_eq_left r8,flag,ite_eq_right h,
      Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b5 π) rfl]; rfl

private theorem afterTest {img : Image KernelData} {π w k stack}
    (hf : img.func "open" = some (ir π)) :
    if (w[3].get 64).setWidth 32 &&& 0x80000 = 0 then
      StepsN img 2 (atBlock 5 (b5 π) w k stack) (atBlock 8 (b8 π) (tested w) k stack)
    else StepsN img 2 (atBlock 5 (b5 π) w k stack) (atBlock 6 (b6 π) (tested w) k stack) := by
  have flag : (andFlags ((w[3].get 64).setWidth 32 &&& 0x80000)).ZF.getD false =
      (((w[3].get 64).setWidth 32 &&& 0x80000) == 0) := rfl
  split <;> rename_i h
  · apply StepsN.of_blockStep (t := atBlock 5 (b5 π) w k stack) (F := ir π) hf
    rw [Thread.blockStep_enter hf,b5_eval,flag,ite_eq_left (beq_iff_eq.mpr h),
      Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b8 π) rfl]; rfl
  · apply StepsN.of_blockStep (t := atBlock 5 (b5 π) w k stack) (F := ir π) hf
    rw [Thread.blockStep_enter hf,b5_eval,flag,ite_eq_right (fun e => h (beq_iff_eq.mp e)),
      Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b6 π) rfl]; rfl

private theorem afterCp {img : Image KernelData} {π : Placement} {v scope : Regs} {k : KernelData}
    {raw : BitVec 64} {stack : List (Frame KernelData)} (hf : img.func "open" = some (ir π))
    (r0 : Readable k (scope[4].get 64) 8) (r8 : Readable k (scope[4].get 64+8) 8)
    (val : scope[0].get 64 = raw) (flags : (scope[3].get 64).setWidth 32 = openFlags v)
    (sp : scope[4].get 64 = v[4].get 64-104) (saved : RegistersPreserved calleeSaved.tail v scope) :
    (¬OpenSetsCloexec (openFlags v) raw ∧ ∃ n, n ≤ 10 ∧ ∃ e,
      StepsN img n (atBlock 4 (b4 π) scope k stack) (atBlock 8 (b8 π) e k stack) ∧
      e[4].get 64 = v[4].get 64-88 ∧ e[7].get 64 = openResult raw ∧
      RegistersPreserved calleeSaved.tail v e) ∨
    (OpenSetsCloexec (openFlags v) raw ∧ ∃ e,
      StepsN img 10 (atBlock 4 (b4 π) scope k stack) (atBlock 7 (b7 π) e k stack) ∧
      callNumber e = 72 ∧ SetCloexecArguments raw (callArguments e) ∧
      e[4].get 64 = v[4].get 64-88 ∧ e[7].get 64 = openResult raw ∧
      RegistersPreserved calleeSaved.tail v e) := by
  let u := popped scope k
  let c := tested u
  let endRegs := fcntlArgs c
  have ptr : u[4].get 64 = v[4].get 64-88 := by
    change scope[4].get 64 + 16 = _; rw [sp]; bv_omega
  have rdi : u[7].get 64 = openResult raw := congrArg openResult val
  have kept : RegistersPreserved calleeSaved.tail v u := saved.trans regsWith_keeps
  have pop := afterPop hf r0 r8 (stack := stack)
  rw [val] at pop
  split at pop <;> rename_i sign
  · exact .inl ⟨fun h => Bool.noConfusion (sign.symm.trans h.2),5,by decide,u,pop,ptr,rdi,kept⟩
  have nonneg : (raw.setWidth 32).msb = false := Bool.eq_false_iff.mpr sign
  have test := afterTest (w := u) (k := k) (stack := stack) hf
  rw [show (u[3].get 64).setWidth 32 = openFlags v from flags] at test
  have kept' : RegistersPreserved calleeSaved.tail v c := kept.trans regsWith_keeps
  split at test <;> rename_i mask
  · exact .inl ⟨fun h => h.1 mask,7,by decide,c,pop.trans test,ptr,rdi,kept'⟩
  have last : StepsN img 3 (atBlock 6 (b6 π) c k stack) (atBlock 7 (b7 π) endRegs k stack) := by
    apply StepsN.of_blockStep (t := atBlock 6 (b6 π) c k stack) (F := ir π) hf
    rw [Thread.blockStep_enter hf,b6_eval,Thread.transfer_jump_local,
      Thread.enter_of_blocks hf (body := b7 π) rfl]; rfl
  right
  exact ⟨⟨mask,nonneg⟩,endRegs,pop.trans (test.trans last),
    by change (72 : BitVec 64) &&& 0xffffffff = 72; decide +kernel,
    ⟨rdi,rfl,rfl⟩,ptr,rdi,kept'.trans regsWith_keeps⟩

private theorem apartFrameSlot {cm v m depth} (w : WrapperEntry cm v m depth) {i n p l}
    (size : n ≤ i) (inside : i ≤ depth) (ap : Apart m p l (wrapperFrame v depth).1 depth) :
    Apart m p l (v[4].get 64 - BitVec.ofNat 64 i) n := by
  have off := w.offset i inside
  exact ap.sub w.frame.1.1 (by omega) (by omega)



private def retArgs (v : Regs) : Regs := regsWith v (rsp := ⟨64,v[4].get 64-8⟩)

private def finishOutput (v : Regs) (m : KernelData) : Output Value KernelData Reg.count :=
  ⟨regsWith v (rbx := ⟨64,memLoad m (v[4].get 64+80) 64⟩) (rsp := ⟨64,v[4].get 64+96⟩),some ⟨64,memLoad m (v[4].get 64+88) 64⟩,m⟩

private theorem openPostKept {cm c rs} (o : Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (openSpec cm).post c {o with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨⟨t,s,d,v,dst,cur,before,call,paths⟩,unmapped⟩
  refine ⟨⟨t,s,d,v,dst,cur,before,call,?_⟩,unmapped⟩
  rcases paths with ⟨set,s₂,d₂,r₂,k₂,rs,pre,sys,res,rsp,saved,tag,after⟩ |
      ⟨skip,rs,res,rsp,saved,tag,after⟩
  · exact .inl ⟨set,s₂,d₂,r₂,k₂,rs,pre,sys,res,rsp,saved,tag,
      CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd⟩
  · exact .inr ⟨skip,rs,res,rsp,saved,tag,
      CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd⟩

set_option maxHeartbeats 800000 in
private theorem convertResult {cm v m} {base dst : KernelData} {tid} {val link : BitVec 64} {scope : Regs}
    (w : WrapperEntry cm v m openDepth)
    (view : Memory.space base = Memory.space m) (dstView : Memory.space base = Memory.space dst)
    (after : CallsKeptApart dst base tid id [])
    (fsWord : memLoad base (v[53].get 64) 64 = memLoad m (v[53].get 64) 64)
    (retWord : memLoad base (v[4].get 64) 64 = memLoad m (v[4].get 64) 64)
    (savedBX : (⟨64,memLoad base (v[4].get 64-8) 64⟩ : Value) = v[3])
    (sp : scope[4].get 64 = v[4].get 64-88) (rdi : scope[7].get 64 = val)
    (saved : RegistersPreserved calleeSaved.tail v scope) (low : link.toNat < Memory.userLimit) :
    let a := retArgs scope
    let k := memStore base (scope[4].get 64-8) link
    Writable cm base (scope[4].get 64-8) 8 ∧ (syscallRetSpec cm).pre (a,k) a k ∧
    ∀ u, (syscallRetSpec cm).post (a,k) u →
      Frame.accepts (some ⟨64,link⟩) u.tag = true ∧
      Readable u.store (u.values[4].get 64+80) 8 ∧
      Readable u.store (u.values[4].get 64+88) 8 ∧
      (memLoad u.store (u.values[4].get 64+88) 64).toNat < Memory.userLimit ∧
      WrapperReturned v m openDepth val dst tid (finishOutput u.values u.store) := by
  dsimp only
  let p := v[4].get 64
  let a := retArgs scope
  let k := memStore base (scope[4].get 64-8) link
  have R {p n} (h : Readable m p n) : Readable base p n := ⟨h.1,Accessible.of_space view h.2⟩
  have W {p n} (h : Writable cm m p n) : Writable cm base p n :=
    ⟨h.1,Accessible.of_space view h.2.1,fun x hx => Apart.of_space view (h.2.2 x hx)⟩
  have q : scope[4].get 64-8 = p-96 := by rw [sp]; change p-88-8=p-96; bv_omega
  have sp' : a[4].get 64 = p-96 := q
  have write : Writable cm base (scope[4].get 64-8) 8 :=
    q ▸ W (w.slot (i := 96) (n := 8) (by decide) (by decide)).1
  have F : KeptApart base k [wrapperFrame v openDepth] := by
    have writes := KeptApart.store base (scope[4].get 64-8) link
    refine ⟨writes.1,fun addr bound apart => writes.2 addr bound ?_⟩
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    change Apart base addr 8 (scope[4].get 64-8) 8; rw [q]
    exact Apart.of_space view (apartFrameSlot w (i := 96) (by decide) (by decide)
      (Apart.of_space view.symm (apart _ List.mem_cons_self)))
  have same {a} (read : Readable m a 8) (sep : Apart m a 8 (p-128) 128) :
      memLoad k a 64 = memLoad base a 64 :=
    F.load (R read) (fun _ h => List.mem_singleton.mp h ▸ Apart.of_space view sep)
  have outside := w.stackApart (i := 0) (j := 128) (n := 8) (l := 128)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change Apart m (p-0) 8 (p-128) 128 at outside
  rw [show p-0=p from BitVec.sub_zero _] at outside
  have fsSep := w.apartSlot (i := 128) (n := 128) (by decide) (by decide) w.fsApart
  have word := (same w.fs fsSep).trans fsWord
  have origRet := (same w.ret outside).trans retWord
  have pres : RegistersPreserved calleeSaved.tail scope a := by
    change RegistersPreserved [5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have av := saved.trans pres
  have fs : a[53].get 64 = v[53].get 64 := congrArg (Value.get 64) (av 53 (by decide))
  have slot : errnoSlot k (v[53].get 64) = errnoSlotOf v m := congrArg (· + (0x34 : BitVec 64)) word
  have valEq : a[7].get 64 = val := rdi
  have pushed : memLoad k (a[4].get 64) 64 = link :=
    memLoad_memStore_kernel cm _ _ (by decide) (by decide) _ write
  have read := R (w.slot (i := 96) (n := 8) (by decide) (by decide)).2
  have mview := F.space.trans view
  refine ⟨write,⟨rfl,rfl,?_,?_,fun _ => w.retErrorOk 96 (by decide) sp' fs mview slot⟩,?_⟩
  · change Readable k (a[4].get 64) 8; rw [sp']; exact F.readable read
  · change (memLoad k (a[4].get 64) 64).toNat < _; rw [pushed]; exact low
  intro u hp
  obtain ⟨r4,regs,tag,failure,success⟩ := hp
  change u.tag = some ⟨64,memLoad k (a[4].get 64) 64⟩ at tag
  rw [pushed] at tag
  change u.values[4] = ⟨64,a[4].get 64+8⟩ at r4
  have endPtr : u.values[4].get 64+88 = p := by rw [r4]; change a[4].get 64+8+88 = _; rw [sp']; bv_omega
  have result : u.values[4].get 64+96 = p+8 := by rw [r4]; change a[4].get 64+8+96 = _; rw [sp']; bv_omega
  have endSaved : RegistersPreserved calleeSaved.tail u.values (finishOutput u.values u.store).values := by
    change RegistersPreserved [5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have bxRead := R (w.slot (i := 8) (n := 8) (by decide) (by decide)).2
  have bxPrior : memLoad k (p-8) 64 = memLoad base (p-8) 64 := by
    apply memLoad_memStore_apart_kernel base link bxRead.1
    rw [q]
    exact Apart.of_space view (w.stackApart (i := 8) (j := 96) (by decide) (by decide)
      (by decide) (by decide) (by decide))
  have bxPtr : u.values[4].get 64+80 = p-8 := by
    rw [r4]; change a[4].get 64+8+80 = _; rw [sp']; bv_omega
  have eff : (if ErrorResult val then u.values[0] = ⟨64,-1⟩ ∧
        memLoad u.store (errnoSlotOf v m) 32 = (-val).setWidth 32
      else u.values[0] = ⟨64,val⟩) ∧ memLoad u.store (p-8) 64 = memLoad k (p-8) 64 ∧ KeptApart k u.store
        (wrapperFrame v openDepth :: errnoWrites val (errnoSlotOf v m)) := by
    by_cases err : ErrorResult val
    · obtain ⟨r0,errno,_,writes⟩ := failure (valEq ▸ err)
      change memLoad u.store (errnoSlot k (a[53].get 64)) 32 = (-a[7].get 64).setWidth 32 at errno
      change KeptApart k u.store [(a[4].get 64-16,8),(a[4].get 64-32,8),(errnoSlot k (a[53].get 64),4)] at writes
      rw [fs,slot,valEq] at errno
      rw [sp',fs,slot,BitVec.sub_sub,BitVec.sub_sub] at writes
      have bx := writes.load (F.readable bxRead) (by
        intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl|rfl|rfl
        · exact Apart.of_space mview (w.stackApart (i := 8) (j := 112) (n := 8) (l := 8)
            (by decide) (by decide) (by decide) (by decide) (by decide))
        · exact Apart.of_space mview (w.stackApart (i := 8) (j := 128) (n := 8) (l := 8)
            (by decide) (by decide) (by decide) (by decide) (by decide))
        · exact Apart.of_space mview (w.apartSlot (i := 8) (by decide) (by decide) w.errnoApart).symm)
      refine ⟨by simpa only [err,↓reduceIte] using And.intro r0 errno,bx,⟨writes.1,?_⟩⟩
      intro addr bound apart
      have region := Apart.of_space mview.symm (apart _ List.mem_cons_self)
      apply writes.2 addr bound
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Apart.of_space mview (apartFrameSlot w (i := 112) (n := 8) (by decide) (by decide) region)
      · exact Apart.of_space mview (apartFrameSlot w (i := 128) (n := 8) (by decide) (by decide) region)
      · exact apart _ (by simp [errnoWrites,err])
    · obtain ⟨r0,store⟩ := success (valEq ▸ err)
      change u.values[0] = ⟨64,a[7].get 64⟩ at r0
      rw [valEq] at r0
      exact ⟨by simpa only [err,↓reduceIte] using r0,store ▸ rfl,store ▸ KeptApart.refl _ _⟩
  have retSep : ∀ y ∈ (wrapperFrame v openDepth :: errnoWrites val (errnoSlotOf v m)), Apart k p 8 y.1 y.2 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact Apart.of_space mview outside
    · unfold errnoWrites at h
      split at h <;> try contradiction
      obtain rfl := List.mem_singleton.mp h
      have sep := w.apartSlot (i := 0) (n := 8) (by decide) (by decide) w.errnoApart
      change Apart m _ 4 (p-0) 8 at sep
      rw [show p-0=p from BitVec.sub_zero _] at sep
      exact Apart.of_space mview sep.symm
  have readFinal := eff.2.2.readable (F.readable (R w.ret))
  have finalWord := (eff.2.2.load (F.readable (R w.ret)) retSep).trans origRet
  have whole : KeptApart base u.store (wrapperFrame v openDepth :: errnoWrites val (errnoSlotOf v m)) :=
    (F.trans eff.2.2).mono (by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
      · exact h)
  have ended : CallsKeptApart dst u.store tid id (wrapperFrame v openDepth :: errnoWrites val (errnoSlotOf v m)) := by
    obtain ⟨task,ph,z,found,times,back⟩ := after.1
    refine ⟨⟨task,ph,z,found,times,?_⟩,fun a ha ap =>
      (whole.2 a ha fun y hy => Apart.of_space dstView (ap y hy)).trans (after.2 a ha (by simp))⟩
    obtain ⟨b,hb⟩ := whole.1
    rw [hb,back]
  rw [endPtr,bxPtr]
  refine ⟨by simp [Frame.accepts,tag],eff.2.2.readable (F.readable bxRead),readFinal,
    finalWord ▸ w.retLow,eff.1,?_,?_,?_,ended⟩
  · exact congrArg (fun b : BitVec 64 => (⟨64,b⟩ : Value)) result
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | ht
    · change (⟨64,memLoad u.store (u.values[4].get 64+80) 64⟩ : Value) = _
      rw [bxPtr,eff.2.1,bxPrior]; exact savedBX
    · exact ((endSaved i ht).trans (regs i (List.mem_cons_of_mem 3 ht))).trans (av i ht)
  · change some (⟨64,memLoad u.store (u.values[4].get 64+88) 64⟩ : Value) = _; rw [endPtr,finalWord]

private theorem returnBlock {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m rs}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {u : Output Value KernelData Reg.count} {stack : List (Frame KernelData)}
    (hf : img.func "open" = some (ir π)) (hb : Readable u.store (u.values[4].get 64+80) 8)
    (hr : Readable u.store (u.values[4].get 64+88) 8)
    (low : (memLoad u.store (u.values[4].get 64+88) 64).toNat < Memory.userLimit)
    (post : (openSpec img.code).post (v,m) (finishOutput u.values u.store) rs) :
    CallsSegment L tid (obs : KernelState → Decision → List α) (CallsEnd img (openSpec img.code) (v,m) stack tid obs acc)
      3 (acc ++ callsObserved obs rs) ⟨"open",9,0,⟨u.values,b9 π,u.store⟩,stack⟩ := by
  let base : Thread KernelData := ⟨"open",9,0,⟨u.values,b9 π,u.store⟩,[]⟩
  have block : base.blockStep img = .done (finishOutput u.values u.store) := by
    rw [Thread.blockStep_enter hf,b9_eval,ite_eq_left hb,ite_eq_left ⟨hr,low⟩]; rfl
  obtain ⟨n,t,bound,path,name,same,done_⟩ := before_transfer base hf
  have done := done_.trans block
  have found : img.func t.fn = some (ir π) := name ▸ hf
  have last : ¬t.index+1 < ((ir π).counts t.label).length := by
    intro inside; rw [Thread.step_inside found inside] at done; split at done <;> contradiction
  rw [Thread.step_last found last] at done
  obtain ⟨_,out⟩ := Thread.transfer_eq_done done
  have under := path.append stack
  have hloc (hi : ExpiryLocalImage img) : ExpiryLocal img.code base.cursor.body := hi "open" _ 9 _ hf rfl
  have seg := segment_returned (tid := tid) (s := stack) (S := openSpec img.code) (c := (v,m)) (L := L) (obs := obs) (acc := acc) (u := t.withStack (t.stack ++ stack))
    found last (fun hi => (stepsN_expiredKernel hi (hloc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by simp only [Thread.withStack_stack,same,base,List.nil_append]) out post (fun o => openPostKept o)
  change n ≤ 3 at bound
  exact (CallsInvariant.steps (t := base.withStack (base.stack ++ stack)) (fun hi => hloc hi) under seg).mono (by omega)

private theorem syscallRet_unmapped {cm a k u} (post : (syscallRetSpec cm).post (a,k) u) :
    UnmappedKept k u.store := by
  obtain ⟨_, _, _, failure, success⟩ := post
  by_cases err : ErrorResult (a[7].get 64)
  · obtain ⟨_, _, ⟨link, backing⟩, writes⟩ := failure err
    let rsp := a[4].get 64
    let raw := a[7].get 64
    let slot := errnoSlot k (a[53].get 64)
    let saved := memStore k (rsp - 16) raw
    let pushed := memStore saved (rsp - 32) link
    have frame := ((UnmappedKept.store k (rsp - 16) raw).trans
      (.store saved (rsp - 32) link)).trans (.store pushed slot (-raw.setWidth 32))
    exact frame.trans (.of_memory (writes.space.trans frame.1.symm) backing)
  · rw [(success err).2]
    exact .refl _

private theorem openReturnSegment {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} {stack : List (Frame KernelData)}
    {rs : List (KernelState × Decision)} {base dst : KernelData} {raw : BitVec 64} {cap} {scope : Regs}
    (hf : img.func "open" = some (ir π)) (placed : code.Placed π img.code)
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => cap))
    (w : WrapperEntry img.code v m openDepth)
    (unmapped : UnmappedKept m base) (dstView : Memory.space base = Memory.space dst)
    (after : CallsKeptApart dst base tid id [])
    (fsWord : memLoad base (v[53].get 64) 64 = memLoad m (v[53].get 64) 64)
    (retWord : memLoad base (v[4].get 64) 64 = memLoad m (v[4].get 64) 64)
    (savedBX : (⟨64,memLoad base (v[4].get 64-8) 64⟩ : Value) = v[3])
    (sp : scope[4].get 64 = v[4].get 64-88) (rdi : scope[7].get 64 = openResult raw)
    (saved : RegistersPreserved calleeSaved.tail v scope)
    (post : ∀ o, WrapperReturned v m openDepth (openResult raw) dst tid o →
      (openLegacySpec img.code).post (v,m) o rs) :
    CallsSegment L tid obs (CallsEnd img (openSpec img.code) (v,m) stack tid obs acc)
      (1+(cap+1+3)) (acc ++ callsObserved obs rs) ⟨"open",8,0,⟨scope,b8 π,base⟩,stack⟩ := by
  let link := π.pc code 39
  have low := w.codeLow _ (placed.instr_bytes (j := 39) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))
  obtain ⟨wr,hp,next⟩ := convertResult w unmapped.1 dstView after fsWord retWord savedBX sp rdi saved
    (link := link) (by simpa [link] using low)
  let a := retArgs scope
  let k := memStore base (scope[4].get 64-8) link
  let pushed := Frame.call "open" 9 (some ⟨64,link⟩) :: stack
  obtain ⟨e,_,he,_⟩ := ret _ _ _ hp
  change Thread.enterFn img "__syscall_ret" a k [] = some e at he
  have entered : Thread.enterFn img "__syscall_ret" a k pushed = some (e.withStack pushed) := by
    rw [Thread.enterFn_stack (stack := []) pushed,he]; rfl
  have step : (atBlock 8 (b8 π) scope base stack).blockStep img = .next (e.withStack pushed) := by
    rw [Thread.blockStep_enter hf,b8_eval,ite_eq_left wr]
    change Thread.Outcome.ofOption (Thread.enterFn img "__syscall_ret" a k pushed) = _
    rw [entered]; rfl
  apply CallsInvariant.steps (fun hi => hi "open" _ 8 _ hf rfl) (StepsN.of_blockStep hf step)
  apply CallsInvariant.of_satisfies ret bounded hp entered
  intro u spec
  obtain ⟨accept,bx,hr,hl,wrapper⟩ := next u spec
  have converter := syscallRet_unmapped (cm := img.code) (a := a) (k := k) (u := u) spec
  exact ⟨_,ret_call_next img _ _ _ _ _ _ _ accept hf (show (ir π).blocks 9 = some (b9 π) from rfl),
    returnBlock hf bx hr hl ⟨post _ wrapper,
      (unmapped.trans (.store base (scope[4].get 64-8) link)).trans converter⟩⟩

private theorem historyAppend {a b c} (h : VM.TimersExpired a b) (h' : VM.TimersExpired b c) :
    VM.TimersExpired a c := by
  induction h with
  | refl => exact h'
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih h')

private theorem betweenCalls {a b c d : KernelData} {tid}
    (p : PhaseChanged a b tid) (timers : VM.TimersExpired b c) (q : PhaseChanged c d tid)
    (cur : a.current = some tid) : CallsKeptApart a d tid id [] := by
  have mem := TimersExpired.memory timers
  have bm := PhaseChanged.memory p cur
  have dm := PhaseChanged.memory q (mem.2.2.1.trans (p.current.trans cur))
  obtain ⟨old, p, found, _, _, rfl⟩ := p
  obtain ⟨now, q, ready, _, _, rfl⟩ := q
  have nowEq : (a.setTask tid {old with phase := p}).task? tid = some now :=
    (congrArg (fun tbl => tbl.get? tid) mem.2.2.2).symm.trans ready
  rw [task?_setTask, ite_eq_left rfl] at nowEq
  cases nowEq
  refine ⟨⟨old,q,c.setTask tid {old with phase := q},found,?_,rfl⟩,fun addr _ _ =>
    memLoad_of_memory (dm.1.trans (mem.1.trans bm.1)) (dm.2.trans (mem.2.1.trans bm.2)) addr 64⟩
  have lifted := timers.mapKernel (fun z => z.setTask tid {old with phase := q}) (fun _ => rfl)
    (fun z file st dl tm => ⟨tm, (expiredKernel_setTask ..).symm⟩)
  rw [setTask_setTask_of_present found] at lifted
  exact lifted

private theorem site {img : Image KernelData} {π} (entry : img.entry "open" = some ⟨fn,π⟩) :
    SysCall img "open" (ir π) 7 8 := by
  refine ⟨Image.func_of_entry entry,⟨rfl,_,rfl,rfl⟩,_,Image.blockAddr_of_entry entry 7,?_⟩
  rw [Image.blockAddr_of_entry entry 8]
  change some (π.base + 129) = some ((π.base + 127) + 2)
  rw [BitVec.add_assoc]; rfl

private abbrev kept : List (Fin Reg.count) := [4,7,5,12,13,14,15,22,39,50,51,53]

private theorem kernelStep {img : Image KernelData} {π v m stack} (hf : img.func "open" = some (ir π)) :
    ∃ raw, (atBlock 7 (b7 π) v m stack).step img = .kernel raw m (.block "open" 7 8 stack) ∧
      callNumber raw = callNumber v ∧ callArguments raw = callArguments v ∧
      RegistersPreserved kept v raw := by
  refine ⟨?_,?step,?num,?args,?_⟩
  case step =>
    rw [Thread.step_last (t := atBlock 7 (b7 π) v m stack) hf (by change ¬1 < 1; decide)]
    change Thread.transfer img _ _ _ ((b7 π).eval _ v m) = _
    rw [b7_eval]; rfl
  case num => rfl
  case args => rfl
  change RegistersPreserved [4,7,5,12,13,14,15,22,39,50,51,53] _ _
  program_keep <;> subst_vars <;> rfl

private structure ReturnWords (v : Regs) (m base : KernelData) : Prop where
  unmapped : UnmappedKept m base
  fs : memLoad base (v[53].get 64) 64 = memLoad m (v[53].get 64) 64
  ret : memLoad base (v[4].get 64) 64 = memLoad m (v[4].get 64) 64
  rbx : (⟨64,memLoad base (v[4].get 64 - 8) 64⟩ : Value) = v[3]

private theorem ReturnWords.of_memory {v m a b} (h : ReturnWords v m a)
    (space : b.currentSpace? = a.currentSpace?) (back : b.backing = a.backing) : ReturnWords v m b :=
  ⟨h.unmapped.trans (.of_memory (congrArg (fun opt => opt.getD {}) space) back),
    (memLoad_of_memory space back _ _).trans h.fs,
    (memLoad_of_memory space back _ _).trans h.ret,
    (congrArg (fun w => (⟨64,w⟩ : Value)) (memLoad_of_memory space back _ _)).trans h.rbx⟩

private theorem inlineSegment {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} {stack : List (Frame KernelData)}
    {a : Regs} {base dst after₁ : KernelData} {value : BitVec 64} {cap} {s : KernelState} {d : Decision}
    (entry : img.entry "open" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => cap))
    (w : WrapperEntry img.code v m openDepth) (cur : m.current = some tid)
    (pre : CallsKeptApart m s.external tid id [wrapperFrame v openDepth])
    (first : CallReplied s d Files.Open.number (· = openArguments v) value dst)
    (set : OpenSetsCloexec (openFlags v) value)
    (dstCur : dst.current = some tid) (phase : PhaseChanged dst after₁ tid)
    (history : VM.TimersExpired after₁ base) (calls : CallsReady base)
    (ready : ∀ args, SetCloexecArguments value args → FcntlReady base args)
    (words : ReturnWords v m base) (nr : callNumber a = Files.Fcntl.number)
    (args : SetCloexecArguments value (callArguments a)) (sp : a[4].get 64 = v[4].get 64-88)
    (saved : RegistersPreserved calleeSaved.tail v a) :
    CallsSegment L tid obs (CallsEnd img (openSpec img.code) (v,m) stack tid obs acc)
      ((1+(cap+1+3))+2) (acc ++ obs s d) (atBlock 7 (b7 π) a base stack) := by
  let Raw := fun (r : Regs) => callNumber r = Files.Fcntl.number ∧ SetCloexecArguments value (callArguments r) ∧
    r[4].get 64 = v[4].get 64-88 ∧ RegistersPreserved calleeSaved.tail v r
  apply CallsInvariant.inlineSyscall (site entry) Raw
  · intro k _
    obtain ⟨r,step,num,ar,pres⟩ := kernelStep (v := a) (m := k) (stack := stack) (Image.func_of_entry entry)
    exact ⟨r,⟨num.trans nr,ar ▸ args,(congrArg (Value.get 64) (pres 4 (by decide))).trans sp,
      saved.trans (pres.mono (fun i hi => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))⟩,step⟩
  rintro r ⟨n,ar,rsp,keep⟩ y regs k hc
  have number := hc.number.trans n
  have argv : SetCloexecArguments value (callArguments regs) :=
    ⟨(congrArg (Value.get 64) (hc.live 7 (by decide) (show Live (live 7) 7 from by decide))).trans ar.1,
     (congrArg (Value.get 64) (hc.live 6 (by decide) (show Live (live 7) 6 from by decide))).trans ar.2.1,
     (congrArg (Value.get 64) (hc.live 2 (by decide) (show Live (live 7) 2 from by decide))).trans ar.2.2⟩
  have cur₀ := hc.phase.current.symm.trans hc.pending.current
  have later := CallsReady.expiryKeeps.along hc.ready calls
  have quiet := hc.phase.currentQuiet later.quiet
  have moved := FcntlReady.phase ((fcntlReadyKept _).along hc.ready (ready _ argv)) cur₀ hc.phase
  obtain ⟨val,dst₂,dcur,dtasks,dspaces,back,proc,armed,run,restart⟩ := FcntlReady.reply moved profileCpu
  have ok : Syscalls.execute y.machine.external Files.Fcntl.number (callArguments regs) [] profileCpu =
      .ok ⟨.returns val,dst₂,[]⟩ := by rw [run]; rfl
  have refuse (ans : List Answer) (ne : ans ≠ []) : (linuxUserVM img K).step y (.reply ans) = .reject := by
    apply hc.pending.reply_input quiet
    rw [number,run,ite_eq_right ne]
  obtain ⟨scope,z,registers,returned⟩ := hc.pending.reply_memory_ok hc.agrees quiet number ok
    ⟨dcur,dtasks,dspaces,CodeKept.of_backing back⟩ proc restart
    (Image.func_of_entry entry) (body := b8 π) rfl (Image.blockAddr_of_entry entry 8)
    (fun h => later.noHandler tid _ (hc.phase.handlerAt.mp h))
  refine ⟨⟨⟨[],z,returned.step⟩,?_⟩,?_⟩
  · intro ans
    by_cases empty : ans = []
    · subst ans
      exact .inr ⟨z,_,returned.step,returned.running,returned.onlyTask dtasks hc.alone,
        Nat.le_of_eq (returned.store.armedCount.trans armed),returned.store.processes.trans proc⟩
    · exact .inl (refuse ans empty)
  · intro ans z' u step running
    have empty : ans = [] := by
      by_cases ne : ans = []
      · exact ne
      · rw [refuse ans ne] at step; contradiction
    subst ans
    rw [returned.step] at step
    cases step
    rw [← returned.running.thread_eq running]
    have allKept : ∀ i : Fin Reg.count, i ∈ kept →
        Live (live 7) i.val ∧ i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 11 := by decide +kernel
    have pres : RegistersPreserved kept r scope := by
      intro i hi
      obtain ⟨live',hn,hn',hn''⟩ := allKept i hi
      exact (registers.2 i.val i.isLt hn hn' hn'').trans (hc.live i.val i.isLt live')
    have cur₂ := dcur.trans hc.pending.current
    have space : dst₂.currentSpace? = y.machine.external.currentSpace? := by
      have tasks : dst₂.task? = y.machine.external.task? := by
        funext t; exact congrArg (fun ts => ts.get? t) dtasks
      simp only [KernelData.currentSpace?,KernelData.currentTask?,dcur,tasks,KernelData.space?,dspaces]
    have tmem := TimersExpired.memory hc.ready
    have pmem := PhaseChanged.memory hc.phase cur₀
    have rmem := PhaseChanged.memory returned.store cur₂
    have words' := words.of_memory (rmem.1.trans (space.trans (pmem.1.trans tmem.1)))
      (rmem.2.trans (back.trans (pmem.2.trans tmem.2.1)))
    have made := hc.pending.madeCall
    rw [number] at made
    have prior := betweenCalls phase (historyAppend history hc.ready) hc.phase dstCur
    have done := openReturnSegment (L := L) (obs := obs) (acc := acc) (stack := stack)
      (rs := [(s,d),(y.machine,.reply [])]) (Image.func_of_entry entry) placed ret bounded w
      words'.unmapped (congrArg (fun opt => opt.getD {}) rmem.1)
      (wrapper_after_call returned.store (.refl _) (.refl _ _) cur₂) words'.fs words'.ret words'.rbx
      ((congrArg (Value.get 64) (pres 4 (by decide))).trans rsp)
      ((congrArg (Value.get 64) (pres 7 (by decide))).trans ar.1)
      (keep.trans (pres.mono (fun i hi => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))))
      (fun o wrap => ⟨tid,s,d,value,dst,cur,pre,first,.inl ⟨set,y.machine,.reply [],val,dst₂,rfl,
        prior,⟨_,argv,made,[],rfl,ok⟩,wrap⟩⟩)
    simpa only [callsObserved,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using done

private theorem lowSignExtend (v : BitVec 32) : (v.signExtend 64).setWidth 32 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [BitVec.getElem_setWidth,BitVec.getElem_signExtend,hi,show i < 64 by omega]

private theorem argumentCloexec (v : Values Value Reg.count) :
    (openArguments v).arg2.setWidth 32 &&& 0x80000 = openFlags v &&& 0x80000 := by
  change ((openFlags v ||| 0x8000).signExtend 64).setWidth 32 &&& _ = _
  rw [lowSignExtend,BitVec.and_or_distrib_right]; exact BitVec.or_zero

private theorem provenanceReady {v : Values Value Reg.count} {value : BitVec 64} {dst : KernelData}
    (result : OpenProvenance ((openArguments v).arg2.setWidth 32) value dst)
    (set : OpenSetsCloexec (openFlags v) value) (task : ∃ task, dst.currentTask? = some task)
    (proc : ∃ proc, dst.currentProcess? = some proc) (kvm : NoKvm dst)
    (a : RawArguments) (args : SetCloexecArguments value a) : FcntlReady dst a := by
  obtain ⟨tab,atTab,c,fd⟩ := result ⟨fun eq => set.1 ((argumentCloexec v).symm.trans eq),set.2⟩
  have fd' : (a.arg1.setWidth 32).toNat = c.descriptor := by
    rw [args.1,fd]; exact congrArg BitVec.toNat (lowSignExtend _)
  refine ⟨?_,task,proc,⟨tab,atTab,?_⟩,kvm,?_⟩
  · rw [args.2.1]; decide
  · intro e entry
    rw [fd',c.descriptorPresent] at entry
    cases entry; rw [c.openFilePresent]; rfl
  · rw [args.2.1]
    intro inconsistent; contradiction

private theorem cpReplySegment {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m}
    {α : Type} {obs : KernelState → Decision → List α} {acc : List α} {stack : List (Frame KernelData)}
    {cap} {c : SyscallCpCall} {o rs}
    (entry : img.entry "open" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => cap))
    (w : WrapperEntry img.code v m openDepth) (cur : m.current = some tid)
    (frame : KeptApart m c.mem [wrapperFrame v openDepth]) (unmapped : UnmappedKept m c.mem)
    (sp : c.rsp = v[4].get 64-112)
    (flags : c.args[3].get 64 = (openFlags v).setWidth 64)
    (saved : RegistersPreserved calleeSaved.tail v c.args)
    (rbx : memLoad c.mem (v[4].get 64-8) 64 = v[3].get 64) (wide : RegsWide [3] v)
    (nr : c.number = Files.Open.number) (argv : c.arguments = openArguments v)
    (effects : ∀ k r dst, c.Outcome k r dst → OpenReturned k (openArguments v) r dst)
    (post : (syscallCpSpec img.code).post c o rs) :
    CallsSegment L tid obs (CallsEnd img (openSpec img.code) (v,m) stack tid obs acc)
      (10+((1+(cap+1+3))+2)) (acc ++ callsObserved obs rs) (atBlock 4 (b4 π) o.values o.store stack) := by
  obtain ⟨t,s,answers,val,dst,curr,rfl,⟨made,⟨k₀,early,_,before⟩,outcome,ran⟩,rax,rsp,regs,_,mid,phase,later⟩ := post
  have curM : c.mem.current = m.current := by obtain ⟨b,h⟩ := frame.1; rw [h]
  have eq := (curr.symm.trans (curM.trans cur))
  cases Option.some.inj eq
  obtain ⟨effect,proc,prov,_⟩ := effects _ _ _ outcome
  have earlyM := TimersExpired.memory early
  have cur₀ := earlyM.2.2.1.trans curr
  have preM := PhaseChanged.memory before cur₀
  have curD := effect.current.trans (before.current.trans cur₀)
  have phaseM := PhaseChanged.memory phase curD
  have laterM := TimersExpired.memory later
  have space := laterM.1.trans (phaseM.1.trans (effect.space.trans (preM.1.trans earlyM.1)))
  have back := laterM.2.1.trans (phaseM.2.trans (effect.backing.trans (preM.2.trans earlyM.2.1)))
  have view := (congrArg (fun z => z.getD {}) space).trans frame.space
  let p := v[4].get 64
  have save : (⟨64,memLoad c.mem (p-8) 64⟩ : Value) = v[3] := by rw [rbx]; exact (wide.get (by decide) (by decide)).symm
  have apartRet := w.stackApart (i := 0) (j := 128) (n := 8) (l := 128)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change Apart m (p-0) 8 (p-128) 128 at apartRet
  rw [show p-0=p from BitVec.sub_zero p] at apartRet
  have words : ReturnWords v m o.store := ReturnWords.of_memory
    (a := c.mem) ⟨unmapped,frame.load w.fs (fun _ h => List.mem_singleton.mp h ▸
      w.apartSlot (i := 128) (n := 128) (by decide) (by decide) w.fsApart),
      frame.load w.ret (fun _ h => List.mem_singleton.mp h ▸ apartRet),save⟩ space back
  have ptr : o.values[4].get 64 = p-104 := by rw [rsp]; change c.rsp+8 = _; rw [sp]; dsimp only [p]; bv_omega
  have ptr8 : o.values[4].get 64+8 = p-96 := by rw [ptr]; bv_omega
  have read {a n} (r : Readable m a n) : Readable o.store a n := ⟨r.1,Accessible.of_space view r.2⟩
  have firstRead : Readable o.store (o.values[4].get 64) 8 := ptr ▸ read (w.slot (i := 104) (by decide) (by decide)).2
  have nextRead : Readable o.store (o.values[4].get 64+8) 8 := ptr8 ▸ read (w.slot (i := 96) (by decide) (by decide)).2
  have flags' : (o.values[3].get 64).setWidth 32 = openFlags v := by
    have flagBits : o.values[3].get 64 = (openFlags v).setWidth 64 :=
      (congrArg (Value.get 64) (regs 3 (by decide))).trans flags
    rw [flagBits,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have keep := saved.trans (regs.mono (by intro i hi; exact List.mem_cons_of_mem 3 hi))
  have route := afterCp (stack := stack) (Image.func_of_entry entry) firstRead nextRead
    (show o.values[0].get 64 = val by rw [rax]; rfl) flags' ptr keep
  have pre := wrapper_before_call frame early before curr
  rw [nr,argv] at made ran
  have first : CallReplied s (.reply answers) Files.Open.number (· = openArguments v) val dst :=
    ⟨_,rfl,made,answers,rfl,ran⟩
  rcases route with ⟨skip,n,bound,e,steps,sp8,di8,keep8⟩ | ⟨set,e,steps,nr7,args7,sp7,_,keep7⟩
  · have done := openReturnSegment (L := L) (obs := obs) (acc := acc) (stack := stack)
      (rs := [(s,.reply answers)]) (Image.func_of_entry entry) placed ret bounded w words.unmapped
      (congrArg (fun z => z.getD {}) (laterM.1.trans phaseM.1))
      (wrapper_after_call phase later (.refl _ _) curD) words.fs words.ret words.rbx sp8 di8 keep8
      (fun o ho => ⟨tid,s,.reply answers,val,dst,cur,pre,first,.inr ⟨skip,rfl,ho⟩⟩)
    exact (CallsInvariant.steps (fun hi => hi "open" _ 4 _ (Image.func_of_entry entry) rfl) steps done).mono (by omega)
  · have ready₀ : CallsReady c.mem := by
      obtain ⟨b,h⟩ := frame.1
      rw [h]; exact w.ready.withBacking
    have readyD := effect.calls (CallsReady.phase before (CallsReady.expiryKeeps.along early ready₀))
    obtain ⟨task,_,found,_,_,_⟩ := phase.setPhase
    have hasTask : ∃ t', dst.currentTask? = some t' := by
      refine ⟨task,?_⟩
      simp only [KernelData.currentTask?,curD,Option.bind_some,found]
    have frdy (args) (ok : SetCloexecArguments val args) : FcntlReady o.store args :=
      (fcntlReadyKept _).along later ((provenanceReady prov set hasTask proc effect.kvm args ok).phase curD phase)
    have done := inlineSegment (L := L) (obs := obs) (acc := acc) (stack := stack) entry placed ret
      bounded w cur pre first set curD phase later (CallsReady.expiryKeeps.along later (CallsReady.phase phase readyD))
      frdy words nr7 args7 sp7 keep7
    have path := CallsInvariant.steps (fun hi => hi "open" _ 4 _ (Image.func_of_entry entry) rfl) steps done
    simpa only [callsObserved,List.flatMap_cons,List.flatMap_nil,List.append_nil] using path

end LinuxUserProofs.Musl.Open

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open Open.Generated.Fn.open_

@[vm_spec "open"]
theorem open_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "open" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (_linked : openEnv.Linked π img.code) (holds : openEnv.HoldsCalls img π) :
    SatisfiesCalls img "open" (openSpec img.code) := by
  have hf := Image.func_of_entry entry
  obtain ⟨⟨cp,ret,_⟩,cap,bounded⟩ := holds
  let tail := 10 + ((1 + (cap + 1 + 3)) + 2)
  let cost := 1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 + tail
  refine fun _ => ⟨27 + cost,?_⟩
  rintro ⟨_,_⟩ v m _ ⟨rfl,rfl,wide,w,ready⟩ stack
  let start : Thread KernelData := ⟨"open",0,0,⟨v,b0 π,m⟩,stack⟩
  have enter : Thread.enterFn img "open" v m stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start,enter,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨n,u,a,k,hn,path,name,st,step,frame,unmapped,flags,sp,saved,rbx,pushed,rdLink,rdArg,setup⟩ :=
    Open.cpEntry stack hf w
  let args := openArguments v
  let c : SyscallCpCall := ⟨a,k,fun b => OpenReady b args,fun b val dst => OpenReturned b args val dst⟩
  obtain ⟨nr,argv⟩ := setup c.Ready c.Outcome
  change c.number = Files.Open.number at nr
  change c.arguments = args at argv
  have atCur : k.current = some tid := by obtain ⟨_,h⟩ := frame.1; rw [h]; exact taskEntry.current
  have atAlone : TaskAlone k tid := by obtain ⟨_,h⟩ := frame.1; rw [h]; exact taskEntry.alone
  have low := w.codeLow _ (placed.instr_bytes (j := 27) (bytes := [0x5a]) rfl _
    (mem_codeRange _ [0x5a] 0 (by simp)))
  have hp : SyscallCpOk img.code c := by
    constructor
    · exact ready k frame
    · change CallsReady k
      obtain ⟨_,h⟩ := frame.1; rw [h]
      exact w.ready.withBacking
    · exact openReadyKept args
    · intro b b' t current r calls ph answers
      rw [nr,argv]
      exact open_every (openReady_phase current ph r) (CallsReady.phase ph calls).kvm answers profileCpu
    · intro b b' t current r calls ph
      rw [nr,argv]
      exact open_some (openReady_phase current ph r) (CallsReady.phase ph calls).kvm profileCpu
    · intro b val dst result
      have h : OpenEffects b dst := result.1
      exact ⟨h.current,h.tasks,h.spaces,CodeKept.of_backing h.backing⟩
    · exact fun _ _ _ out => out.1.processes
    · exact fun _ _ _ out => out.2.2.2
    · exact fun _ _ _ out => Nat.le_of_eq out.1.armed
    · exact fun _ _ _ out => memLoad_of_memory out.1.space out.1.backing _ _
    · exact rdArg
    · exact rdLink
    · change (memLoad k (a[4].get 64) 64).toNat < _
      rw [pushed]; simpa only [BitVec.add_zero] using low
  have hl (hi : ExpiryLocalImage img) : ExpiryLocal img.code u.cursor.body :=
    (stepsN_expiredKernel hi (hi.enterFn enter) path 0 {} ⟨.monotonic,0⟩ default).2.1
  let Resumed := fun (log : List α) (th : Thread KernelData) =>
    ∃ o rs, (syscallCpSpec img.code).post c o rs ∧ log = acc ++ callsObserved obs rs ∧
      th = ⟨"open",4,0,⟨o.values,b4 π,o.store⟩,stack⟩
  have first : CallsSegment L tid obs Resumed
      (1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 + 0) acc u := by
    apply SatisfiesCalls.call_cont cp (c := c) (limit := 0) (cont := 4) (guard := some ⟨64,π.pc code 27⟩)
      (by exact Nat.zero_le _) ⟨rfl,rfl,hp⟩ atCur atAlone hl (by simpa only [name,st] using step)
    · intro o rs post
      have tag := post
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tag,_⟩ := tag
      change o.tag = some ⟨64,memLoad k (a[4].get 64) 64⟩ at tag
      rw [pushed] at tag
      rw [name,st]
      refine ⟨_,ret_call_next img _ _ _ _ _ _ _ (by simp [tag,Frame.accepts]) hf
        (show (ir π).blocks 4 = some (b4 π) from rfl),?_⟩
      refine ⟨fun _ => Resumed, fun _ _ _ h => .inl h, ?_, o, rs, post, rfl, rfl⟩
      rintro _ _ _ _ file opened state deadline time ⟨out,events,h,log,rfl⟩ found target armed
      obtain ⟨t,s,answers,value,dst,hcur,hist,call,rax,rsp,pres,guard,mid,phase,later⟩ := h
      refine ⟨{out with store := expiredKernel out.store file state deadline time}, events,
        ⟨t,s,answers,value,dst,hcur,hist,call,rax,rsp,pres,guard,mid,phase,?_⟩,log,rfl⟩
      exact later.appendExpiry time found target armed
    · intro _ _ _ impossible; exact False.elim impossible
  have seg : CallsSegment L tid obs (CallsEnd img (openSpec img.code) (v,m) stack tid obs acc) cost acc u := by
    apply CallsInvariant.bind first
    rintro _ _ ⟨o,rs,post,rfl,rfl⟩
    exact Open.cpReplySegment (c := c) entry placed ret bounded w taskEntry.current frame unmapped
      sp flags saved rbx wide nr argv (fun _ _ _ h => h) post
  exact (CallsInvariant.steps (fun hi => hi.enterFn enter) path seg).mono (Nat.add_le_add_right hn cost)

example : OpenContract := open_satisfies

end LinuxUserProofs.Musl
