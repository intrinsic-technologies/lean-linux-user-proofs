import LinuxUserProofs.VM.WritablePrefix
import LinuxUserProofs.Step.Tasks
import LinuxUserProofs.VM.Write
import LinuxUserProofs.VM.Quiet

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM
open X86.UserProcess (CodeMap)
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

def AccessOk (k : KernelData) (access : AddressSpace.Access) (address length : Nat) : Prop :=
  ∀ task, k.currentTask? = some task → k.pastEndStop? task.space access address length = none ∧
    ∀ space, k.space? task.space = some space →
      space.accessiblePrefix k.backing access address length = length ∨
        ∀ start count permissions kind, StackGrowth.accessOutcome k task.space
          ((k.limits? task).getD {}) access address length ≠ .grows start count permissions kind

theorem AccessOk.of_full {k : KernelData} {space : AddressSpace} {access : AddressSpace.Access}
    {address length : Nat} (selected : k.currentSpace? = some space)
    (full : space.accessiblePrefix k.backing access address length = length) :
    AccessOk k access address length := by
  intro task htask
  have found : k.space? task.space = some space := by
    simpa [KernelData.currentSpace?, htask] using selected
  refine ⟨by simp [KernelData.pastEndStop?, found, full, guard], fun space' hspace' => ?_⟩
  rw [found] at hspace'
  cases hspace'
  exact Or.inl full

theorem checkUserAccessFor_run_of_ok (task : Task) (access : AddressSpace.Access)
    (address length : Nat) (context : Context)
    (stops : context.kernel.pastEndStop? task.space access address length = none)
    (grows : ∀ space, context.kernel.space? task.space = some space →
      space.accessiblePrefix context.kernel.backing access address length = length ∨
        ∀ start count permissions kind, StackGrowth.accessOutcome context.kernel task.space
          ((context.kernel.limits? task).getD {}) access address length ≠
            .grows start count permissions kind) :
    (checkUserAccessFor task access address length).run context = .ok ((), context) := by
  have body : checkUserAccessFor task access address length = (do
      if ((← get).kernel.pastEndStop? task.space access address length).isSome then
        throw (.gap KernelData.pastEndGapReason)
      let context ← get
      let kernel := context.kernel
      let some space := kernel.space? task.space | return
      if space.accessiblePrefix kernel.backing access address length == length then return
      let .grows start count _ _ := StackGrowth.accessOutcome kernel task.space
          ((kernel.limits? task).getD {}) access address length
        | return
      let some failed := context.failedGrowths | throw (.gap StackGrowth.copyGapReason)
      let stack := (task.space, start + count)
      if failed.contains stack then return
      if ← readSucceedsOr Errno.EFAULT then
        throw (.input (.grewStack task.space.val start count (← get).answers.length))
      modify fun context => { context with failedGrowths := some (stack :: failed) } : SysM Unit) :=
    rfl
  rw [body]
  cases hs : context.kernel.space? task.space with
  | none =>
    simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, stops, hs,
      pure, StateT.pure, Except.pure, Except.bind]
  | some space =>
    by_cases full : space.accessiblePrefix context.kernel.backing access address length = length
    · simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, stops, hs,
        full, pure, StateT.pure, Except.pure, Except.bind]
    · have nogrowth := (grows space hs).resolve_left full
      cases outcome : StackGrowth.accessOutcome context.kernel task.space
          ((context.kernel.limits? task).getD {}) access address length with
      | grows start count permissions kind =>
        exact absurd outcome (nogrowth start count permissions kind)
      | notStack | refuses =>
        simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, stops, hs,
          full, outcome, pure, StateT.pure, Except.pure, Except.bind]

theorem checkUserAccess_run_of_ok (k : KernelData) (access : AddressSpace.Access)
    (address length : Nat) (answers : List Answer) {growths : Option (List (AddressSpaceId × Nat))}
    {cpu : CpuInfo} (h : AccessOk k access address length) (events : List Event := []) :
    (checkUserAccess access address length).run ⟨k, answers, events, growths, cpu⟩ =
      .ok ((), ⟨k, answers, events, growths, cpu⟩) := by
  cases taskFound : k.currentTask? with
  | none =>
    simp [checkUserAccess, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, taskFound, pure, StateT.pure, Except.pure, Except.bind]
  | some task =>
    obtain ⟨stops, grows⟩ := h task taskFound
    have ran := checkUserAccessFor_run_of_ok task access address length
      ⟨k, answers, events, growths, cpu⟩ stops grows
    simp only [StateT.run] at ran
    simp [checkUserAccess, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, taskFound, ran, pure, Except.pure, Except.bind]

theorem readPrefix_length (space : AddressSpace) (backing : BackingStore)
    (access : AddressSpace.Access) : ∀ (length address : Nat),
    (space.readPrefix backing access address length).bytes.length ≤ length
  | 0, _ => by simp [AddressSpace.readPrefix]
  | length + 1, address => by
    unfold AddressSpace.readPrefix
    split
    · simp
    · split
      · simp
      · have := readPrefix_length space backing access length (address + 1)
        simp only [List.length_cons]
        omega

theorem readPrefix_take (space : AddressSpace) (backing : BackingStore) (access : AddressSpace.Access) :
    ∀ n length address, n ≤ length →
      (space.readPrefix backing access address n).bytes =
        (space.readPrefix backing access address length).bytes.take n
  | 0, _, _, _ => by simp [AddressSpace.readPrefix]
  | n + 1, length + 1, address, h => by
    simp only [AddressSpace.readPrefix]
    split
    · rfl
    · split
      · rfl
      · simp only [List.take_succ_cons, List.cons.injEq, true_and]
        exact readPrefix_take space backing access n length (address + 1) (Nat.le_of_succ_le_succ h)

theorem descriptorContext_run_none (k : KernelData) (table : FileTable)
    (descriptor : DescriptorNumber) (context : Context)
    (absent : table.descriptors.get? descriptor = none) :
    (descriptorContext? k table descriptor).run context = pure (none, context) := by
  unfold descriptorContext?
  split
  · rfl
  · next entry found => rw [absent] at found; cases found

theorem descriptorContext_run_dangling (k : KernelData) (table : FileTable)
    (descriptor : DescriptorNumber) (entry : DescriptorEntry) (context : Context)
    (entryFound : table.descriptors.get? descriptor = some entry)
    (absent : k.openFiles.openFiles.get? entry.openFileId = none) :
    (descriptorContext? k table descriptor).run context = pure (none, context) := by
  unfold descriptorContext?
  split
  · rfl
  · next entry' found =>
    have same : entry' = entry := Option.some.inj (found.symm.trans entryFound)
    subst same
    split
    · rfl
    · next file found' => rw [absent] at found'; cases found'

theorem AccessOk.setPhase {k : KernelData} {access : AddressSpace.Access} {address length : Nat}
    {t : Tid} {task : Task} (h : AccessOk k access address length) (hcurrent : k.current = some t)
    (htask : k.task? t = some task) (phase : Task.Phase) :
    AccessOk (k.setTask t { task with phase }) access address length := by
  have hcur : (k.setTask t { task with phase }).currentTask? = some { task with phase } := by
    simp [KernelData.currentTask?, hcurrent, task?_setTask]
  have hcur₀ : k.currentTask? = some task := by simp [KernelData.currentTask?, hcurrent, htask]
  intro task' htask'
  rw [hcur] at htask'
  cases htask'
  exact h task hcur₀

theorem runOutcome_release_rest (k k' : KernelData) (answers rest : List Answer)
    (body : SysM Outcome) (value : BitVec 64) {cpu cpu' : CpuInfo}
    {growths : Option (List (AddressSpaceId × Nat))}
    (ran : body.run ⟨k, answers, [], none, cpu⟩ =
      .ok (.returns value, ⟨k', rest, [], growths, cpu'⟩))
    (referenced : k'.allKvmReferenced = true) (present : k'.currentTask?.isSome = true) :
    runOutcome k answers (withDriverReleaseOnReturn body) cpu =
      if rest = [] then .ok { outcome := .returns value, kernel := k' }
      else .error (.input .extra) := by
  have released := withDriverReleaseOnReturn_run_returns body _ _ value ran referenced present
  simp only [runOutcome, StateT.run] at released ⊢
  rw [released]
  cases rest <;> rfl

theorem runOutcome_release_error (k : KernelData) (answers : List Answer) (body : SysM Outcome)
    (e : Stop) {cpu : CpuInfo} (ran : body.run ⟨k, answers, [], none, cpu⟩ = .error e) :
    runOutcome k answers (withDriverReleaseOnReturn body) cpu = .error e := by
  unfold withDriverReleaseOnReturn
  simp only [runOutcome, StateT.run, bind, StateT.bind] at ran ⊢
  simp only [ran]
  rfl

theorem runOutcome_release_every {k k' : KernelData} {answers rest : List Answer}
    {body : SysM Outcome} {value : BitVec 64} {cpu cpu' : CpuInfo}
    {growths : Option (List (AddressSpaceId × Nat))} (R : BitVec 64 → KernelData → Prop)
    (hR : R value k') (ran : body.run ⟨k, answers, [], none, cpu⟩ =
      .ok (.returns value, ⟨k', rest, [], growths, cpu'⟩))
    (referenced : k'.allKvmReferenced = true) (present : k'.currentTask?.isSome = true) :
    (∃ err, runOutcome k answers (withDriverReleaseOnReturn body) cpu = .error (.input err)) ∨
      ∃ value k', R value k' ∧
        runOutcome k answers (withDriverReleaseOnReturn body) cpu = .ok ⟨.returns value, k', []⟩ := by
  have result := runOutcome_release_rest k k' answers rest _ value ran referenced present
  by_cases empty : rest = []
  · rw [ite_eq_left_of_eq_true _ _ (eq_true empty)] at result
    exact Or.inr ⟨value, k', hR, result⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false empty)] at result
    exact Or.inl ⟨.extra, result⟩

theorem copyFilePage_private {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {P bp : Nat} {m : AddressSpace.Mapping} {file : AddressSpace.FilePage}
    (spaceFound : k.space? id = some sp) (mapped : sp.mapping? P = some m)
    (backed : m.backing = some bp) (privatePage : m.kind = .privateFile file)
    (shows : m.fileState = .file) :
    let copied := {m with backing := some k.backing.nextPage, fileState := .copy}
    let backing := ({k.backing with nextPage := k.backing.nextPage + 1} : BackingStore).copyPage bp k.backing.nextPage
    let dst := sp.setPage P (.ofMapping copied)
    ∃ next, k.copyFilePage id P = some next ∧ next.space? id = some dst ∧
      next.backing = backing ∧ next.tasks = k.tasks ∧ next.current = k.current ∧
      next.processes = k.processes ∧ next.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace ∧
      next.namespaceReaper = k.namespaceReaper ∧ dst.mapping? P = some copied ∧ ∀ Q, Q ≠ P → dst.mapping? Q = sp.mapping? Q := by
  intro copied backing dst
  let next := ({k with backing} : KernelData).modifySpace id (·.setPage P (.ofMapping copied))
  refine ⟨next,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · simp [KernelData.copyFilePage,AddressSpace.copyFilePage,spaceFound,mapped,backed,privatePage,
      shows,BackingStore.allocate,next,copied,backing]
  · have found : ({k with backing} : KernelData).space? id = some sp := spaceFound
    rw [LinuxUserProofs.space?_modifySpace_self,found]
    rfl
  · cases page : sp.pages.get? P with
    | none => simp only [AddressSpace.mapping?,page,Option.bind_eq_bind,Option.bind_none] at mapped; contradiction
    | some data =>
      cases region : sp.region? P with
      | none => simp only [AddressSpace.mapping?,page,region,Option.bind_eq_bind,Option.bind_some,Option.bind_none] at mapped; contradiction
      | some pair =>
        obtain ⟨f,r⟩ := pair
        simp only [AddressSpace.mapping?,page,region,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
          Option.some.injEq] at mapped
        subst m
        have here : dst.pages.get? P = some (.ofMapping copied) := by
          change (sp.pages.modify P _).get? P = _
          rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,←Std.TreeMap.get?_eq_getElem?,page]
          rfl
        change (do let data ← dst.pages.get? P; let (f,r) ← sp.region? P; pure (r.mapping (P-f) data)) = _
        rw [here,region]; rfl
  · intro Q different
    have raw : dst.pages.get? Q = sp.pages.get? Q := by
      change (sp.pages.modify P _).get? Q = _
      rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify,
        ite_eq_right (fun h => different (Nat.compare_eq_eq.mp h).symm),Std.TreeMap.get?_eq_getElem?]
    simp only [AddressSpace.mapping?,raw]
    rfl

theorem failedStore_of_noFile {s : KernelData} {task : Task} {space : AddressSpace}
    {address length : Nat} (htask : s.currentTask? = some task)
    (hspace : s.space? task.space = some space) (h : NoFilePages space address length)
    (hlen : 0 < length) : s.failedStore address length = s := by
  have hps : KernelData.pageSize = BackingStore.pageSize := rfl
  have hfirst : (s.space? task.space).bind (·.mapping? (address / KernelData.pageSize)) =
      space.mapping? (address / BackingStore.pageSize) := by
    rw [hspace, hps]; rfl
  have hno : ∀ m, space.mapping? (address / BackingStore.pageSize) = some m →
      m.showsFile = false :=
    h _ (Nat.le_refl _) (Nat.div_le_div_right (by omega))
  unfold KernelData.failedStore
  simp only [htask]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  obtain ⟨pages, hpages⟩ : ∃ pages, BackingStore.pagesSpanned address length = pages + 1 :=
    ⟨_, rfl⟩
  simp only [hpages, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.takeWhile_cons,
    hfirst]
  cases hm : space.mapping? (address / BackingStore.pageSize) with
  | none => simp
  | some m => simp [hno m hm]

open LinuxUserProofs.Memory in
theorem byte_writeByte_other (space sp : AddressSpace) (backing : BackingStore) (a x : Nat)
    (v : UInt8) (h : ∀ place, location space a = some place → location sp x ≠ some place) :
    byte sp (space.writeByte backing a v) x = byte sp backing x := by
  unfold byte
  cases hx : location sp x with
  | none => rfl
  | some place =>
    obtain ⟨page, off⟩ := place
    simp only
    unfold AddressSpace.writeByte
    cases hr : space.resolve a with
    | none => rfl
    | some r =>
      obtain ⟨m, page', off'⟩ := r
      simp only
      have hloc : location space a = some (page', off') := by simp [location, hr]
      rw [read_write _ _ _ _ _ _ (location_offset _ _ _ _ hloc) (location_offset _ _ _ _ hx)]
      have hne : ¬(page', off') = (page, off) := fun e => h _ hloc (hx.trans (congrArg some e.symm))
      simp only [hne, ↓reduceIte]

open LinuxUserProofs.Memory in
theorem byte_foldl_writeByte (space sp : AddressSpace) (a x : Nat) :
    ∀ (l : List (UInt8 × Nat)) (backing : BackingStore),
    (∀ e ∈ l, ∀ place, location space (a + e.2) = some place → location sp x ≠ some place) →
    byte sp (l.foldl (fun backing (byte, offset) => space.writeByte backing (a + offset) byte)
      backing) x = byte sp backing x
  | [], _, _ => rfl
  | e :: rest, backing, h => by
    rw [List.foldl_cons, byte_foldl_writeByte space sp a x rest _
      (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    exact byte_writeByte_other space sp backing (a + e.2) x e.1 (h e List.mem_cons_self)

open LinuxUserProofs.Memory in
theorem byte_writeBytes_other {space sp : AddressSpace} {backing b : BackingStore} {a x : Nat}
    {bytes : List UInt8} (hw : space.writeBytes backing a bytes = some b)
    (h : ∀ i < bytes.length, ∀ place, location space (a + i) = some place →
      location sp x ≠ some place) :
    byte sp b x = byte sp backing x := by
  unfold AddressSpace.writeBytes at hw
  simp only [Option.bind_eq_bind, guard] at hw
  split at hw
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hw
    subst hw
    exact byte_foldl_writeByte space sp a x _ backing (fun e he place hl => h e.2
      (by have := List.snd_lt_of_mem_zipIdx he; omega) place hl)
  · simp [failure] at hw

def backingPage (space : AddressSpace) (address : Nat) : Option BackingStore.PageId :=
  (space.mappingAt? address).bind (·.backing)

theorem location_eq_backingPage (space : AddressSpace) (address : Nat) :
    Memory.location space address =
      (backingPage space address).map (·, address % BackingStore.pageSize) := by
  unfold Memory.location AddressSpace.resolve backingPage
  cases space.mappingAt? address with
  | none => rfl
  | some m =>
    cases hb : m.backing with
    | none => simp [hb]
    | some p => simp [hb]

theorem backingPage_page {space : AddressSpace} {address : Nat} {p : BackingStore.PageId}
    (h : backingPage space address = some p) :
    ∃ page, space.pages.get? (address / BackingStore.pageSize) = some page ∧
      page.backing = some p := by
  unfold backingPage AddressSpace.mappingAt? AddressSpace.mapping? at h
  cases hp : space.pages.get? (address / BackingStore.pageSize) with
  | none => simp [-Std.TreeMap.get?_eq_getElem?, hp] at h
  | some page =>
    refine ⟨page, rfl, ?_⟩
    cases hr : space.region? (address / BackingStore.pageSize) with
    | none => simp [-Std.TreeMap.get?_eq_getElem?, hp, hr] at h
    | some r =>
      simpa [-Std.TreeMap.get?_eq_getElem?, hp, hr, AddressSpace.Region.mapping] using h

def CodeApart (k : KernelData) (code : CodeMap) (space : AddressSpace) (address length : Nat) :
    Prop :=
  ∀ sid sp, k.space? sid = some sp → ∀ b ∈ code, ∀ i < length, ∀ place,
    Memory.location space (address + i) = some place → Memory.location sp b.1.toNat ≠ some place

theorem CodeApart.sub {k : KernelData} {code : CodeMap} {space : AddressSpace}
    {address length a l : Nat} (h : CodeApart k code space address length) (h1 : address ≤ a)
    (h2 : a + l ≤ address + length) : CodeApart k code space a l := by
  intro sid sp hsp b hb i hi place hplace
  exact h sid sp hsp b hb (a - address + i) (by omega) place
    (by rw [show address + (a - address + i) = a + i by omega]; exact hplace)

theorem CodeApart.of_pages {k : KernelData} {code : CodeMap} {space : AddressSpace}
    {address length : Nat} (pages : BackingStore.PageId → Prop)
    (hcode : ∀ sid sp, k.space? sid = some sp → ∀ b ∈ code, ∀ p,
      backingPage sp b.1.toNat = some p → pages p)
    (hbuffer : ∀ i < length, ∀ p, backingPage space (address + i) = some p → ¬pages p) :
    CodeApart k code space address length := by
  intro sid sp hsp b hb i hi place hplace hcodeplace
  rw [location_eq_backingPage] at hplace hcodeplace
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hplace
  obtain ⟨p', hp', heq⟩ := Option.map_eq_some_iff.mp hcodeplace
  obtain rfl : p' = p := congrArg Prod.fst heq
  exact hbuffer i hi p' hp (hcode sid sp hsp b hb p' hp')

theorem CodeApart.codeKept {k : KernelData} {code : CodeMap} {space : AddressSpace}
    {address length : Nat} {bytes : List UInt8} {b : BackingStore}
    (h : CodeApart k code space address length) (hlen : bytes.length ≤ length)
    (hw : space.writeBytes k.backing address bytes = some b) :
    CodeKept k { k with backing := b } code :=
  fun sid sp hsp c hc => byte_writeBytes_other hw
    (fun i hi place hplace => h sid sp hsp c hc i (by omega) place hplace)

end LinuxUserProofs.VM
