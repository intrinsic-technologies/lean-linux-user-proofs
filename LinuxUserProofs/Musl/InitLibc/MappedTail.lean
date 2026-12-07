import LinuxUserProofs.Musl.InitLibc.MappedProof
import LinuxUserProofs.Musl.InitLibc.Registered

namespace LinuxUserProofs.Musl.InitLibc
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LibcStartMain.Generated.Fn.__init_libc

theorem TlsReturnMemory.mapped {img : Image KernelData} {c : InitLibcCall} {s : InitLibcSyms}
    {tc : InitTlsCall} {y : State img} {tid regs inner addr mapped out t}
    (tls : c.AtInitTls s tc.args tc.mem)
    (start : InitTls.MmapEntry tc s.tls y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (ok : InitTlsMappedOk s.tls img.code tc)
    (alloc : tc.Allocated s.tls y.machine addr mapped)
    (frame : CallsKeptApart mapped out t (fun task => {task with clearChildTid := s.tls.threadListLock})
      (tc.staticWrites s.tls ++ [(BitVec.ofNat 64 addr, (tc.tlsSize s.tls).toNat)])) :
    TlsReturnMemory c s img.code tc.mem out (tc.staticWrites s.tls) := by
  have base := tls.kept.bytes.1
  obtain ⟨space,_,eq,_,_,_,_,_⟩ := InitTls.allocated_space start pending ok.1 ok.2 alloc
  obtain ⟨_,_,empty,_,pos⟩ := InitTls.allocated_geometry alloc ok.1.fits
  rw [eq] at empty
  have last := CallsKeptApart.space frame (fun _ => rfl)
  have readEntry {a n} (h : Readable c.mem a n) : Readable tc.mem a n := ⟨h.1,h.2.of_space base⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a n rd
    exact ⟨rd.1,(InitTls.fresh_accessible space empty pos (readEntry rd).2).of_space last⟩
  · intro a n _ wr
    refine ⟨wr.1,(InitTls.fresh_accessible space empty pos (wr.2.1.of_space base)).of_space last,?_⟩
    intro x hx
    apply Apart.of_space last
    apply InitTls.fresh_apart space empty pos rfl (by have := ok.1.codeLow x hx; omega)
      wr.1 _ (.of_accessible (wr.2.1.of_space base)) ((wr.2.2 x hx).of_space base)
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [Nat.add_zero]
    have located := ok.1.fits.codeMapped x hx
    cases found : (Memory.space tc.mem).mappingAt? x.1.toNat with
    | some mp => exact ⟨mp,rfl⟩
    | none =>
      change (Option.map _ (((Memory.space tc.mem).mappingAt? x.1.toNat).bind _)).isSome at located
      rw [found] at located
      contradiction
  · intro a b n k ra rb sep
    exact (InitTls.fresh_apart space empty pos rfl ra.1 rb.1
      (.of_accessible (readEntry ra).2) (.of_accessible (readEntry rb).2) (sep.of_space base)).of_space last
  · intro a rd sep
    exact (start.callerWord pending ok alloc frame (readEntry rd) fun w hw => (sep w hw).of_space base).2

def tlsMappedKernel (base : KernelData) (id : AddressSpaceId) (addr : Nat) (len : BitVec 64) : KernelData :=
  base.mapFreshPages id (addr / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount len)
    ⟨true,true,false⟩ .privateAnonymous false

private abbrev timerTables (d k : KernelData) :=
  {k with tasks := d.tasks, spaces := d.spaces, backing := d.backing}

private theorem timerTables_expired {a b : KernelData} (h : TimersExpired a b) (d : KernelData) :
    TimersExpired (timerTables d a) (timerTables d b) :=
  h.mapKernel (timerTables d) (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm,rfl⟩)

private theorem timerTables_append {a b z : KernelData} (h : TimersExpired a b) (g : TimersExpired b z) :
    TimersExpired a z :=
  ExpiryKeeps.along (P := TimersExpired a)
    (fun _ _ _ _ _ tm file timer armed prev => prev.appendExpiry tm file timer armed) g h

private theorem timerTables_prefix {a b w} (frame : KeptApart.AfterTimers a b w) (d : KernelData) :
    TimersExpired (timerTables d a) (timerTables d b) := by
  obtain ⟨nom,⟨⟨bk,rfl⟩,_⟩,times⟩ := frame
  exact timerTables_expired times d

private theorem timerSpaces {a b : KernelData} (times : TimersExpired a b) : b.spaces = a.spaces := by
  induction times with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem tlsMappedKernel.spaces {a b : KernelData} {id id' addr len}
    (spaces : a.spaces = b.spaces) (cursor : a.backing.nextPage = b.backing.nextPage)
    (selected : id = id') :
    (tlsMappedKernel a id addr len).spaces = (tlsMappedKernel b id' addr len).spaces := by
  cases selected
  change a.spaces.modify id (fun sp => sp.mapPages _ a.backing.nextPage _ _ _ _) =
    b.spaces.modify id (fun sp => sp.mapPages _ b.backing.nextPage _ _ _ _)
  rw [spaces,cursor]

private theorem tlsMappedKernel.cursor {a b : KernelData} (same : a.backing.nextPage = b.backing.nextPage)
    (id id' : AddressSpaceId) (addr : Nat) (len : BitVec 64) :
    (tlsMappedKernel a id addr len).backing.nextPage = (tlsMappedKernel b id' addr len).backing.nextPage :=
  congrArg (· + Syscalls.Memory.Range.pageCount len) same

theorem tlsMappedKernel.files {base k : KernelData} {id addr len}
    (kept : InitLibcCall.SecureFilesKept (tlsMappedKernel base id addr len) k) :
    InitLibcCall.SecureFilesKept base k := by
  obtain ⟨proc,processes,tables,mid,times,files⟩ := kept
  exact ⟨proc,processes,tables,_,timerTables_expired times base,files⟩

theorem mappedKernelHistory {img : Image KernelData} {c : InitLibcCall} {s : InitLibcSyms}
    {tc : InitTlsCall} {y : State img} {tid regs inner addr mapped out k w}
    (tls : c.AtInitTls s tc.args tc.mem)
    (start : InitTls.MmapEntry tc s.tls y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (ok : InitTlsMappedOk s.tls img.code tc)
    (alloc : tc.Allocated s.tls y.machine addr mapped)
    (frame : CallsKeptApart mapped out tid (fun task => {task with clearChildTid := s.tls.threadListLock})
      (tc.staticWrites s.tls ++ [(BitVec.ofNat 64 addr,(tc.tlsSize s.tls).toNat)]))
    (push : KeptApart out k w)
    (cursor : k.backing.nextPage = mapped.backing.nextPage) :
    let fresh := tlsMappedKernel c.mem ((c.mem.currentTask?.map (·.space)).getD default) addr (tc.tlsSize s.tls)
    k.currentSpace? = fresh.currentSpace? ∧ k.backing.nextPage = fresh.backing.nextPage ∧
      ∃ old ph mid, fresh.task? tid = some old ∧
        TimersExpired (fresh.setTask tid {old with phase := ph, clearChildTid := s.tls.threadListLock}) mid ∧
        k = {mid with backing := k.backing} := by
  let before := y.machine.external
  let sid (z : KernelData) := ((z.currentTask?.map (·.space)).getD default)
  let fresh := tlsMappedKernel c.mem (sid c.mem) addr (tc.tlsSize s.tls)
  change k.currentSpace? = fresh.currentSpace? ∧ k.backing.nextPage = fresh.backing.nextPage ∧ _
  obtain ⟨_,_,nextPending,_,prior,curM⟩ := start.kernel pending.current ok.1 ok.2
  have pre := tls.kept
  obtain ⟨nom,⟨⟨bk,nomEq⟩,_⟩,preTime⟩ := pre
  have preTasks : tc.mem.tasks = c.mem.tasks :=
    (TimersExpired.memory preTime).2.2.2.trans (by rw [nomEq])
  have preCur : tc.mem.current = c.mem.current :=
    (TimersExpired.memory preTime).2.2.1.trans (by rw [nomEq])
  have preSpaces : tc.mem.spaces = c.mem.spaces := (timerSpaces preTime).trans (by rw [nomEq])
  obtain ⟨⟨old,p,mid₀,found,times₀,eq₀⟩,_⟩ := prior
  have oldEntry : c.mem.task? tid = some old := (congrArg (fun tbl => tbl.get? tid) preTasks).symm.trans found
  have oldCur : c.mem.current = some tid := preCur.symm.trans curM
  have tasks₀ : before.tasks = (c.mem.setTask tid {old with phase := p}).tasks := by
    have h := (congrArg KernelData.tasks eq₀).trans (TimersExpired.memory times₀).2.2.2
    exact h.trans (congrArg (fun tbl => tbl.insert tid {old with phase := p}) preTasks)
  have atPending : before.task? tid = some {old with phase := p} := by
    change before.tasks.get? tid = _
    rw [tasks₀]
    exact (task?_setTask ..).trans (ite_eq_left rfl)
  have selected : sid before = sid c.mem := by
    simp only [sid,KernelData.currentTask?,show before.current = some tid from pending.current,
      oldCur,Option.bind_some,atPending,oldEntry,Option.map_some,Option.getD_some]
  have spaces₀ : before.spaces = c.mem.spaces := by
    have h := timerSpaces times₀
    exact ((congrArg KernelData.spaces eq₀).trans h).trans preSpaces
  have mapEq : mapped = tlsMappedKernel before (sid before) addr (tc.tlsSize s.tls) := by
    have perms : (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs (tc.tlsSize s.tls))).permissions =
        ⟨true,true,false⟩ :=
      (by decide +kernel : (Syscalls.Memory.Mmap.Arguments.decode (tlsMmapArgs 0)).permissions = ⟨true,true,false⟩)
    exact alloc.2.2.2.1.trans (congrArg (fun p => before.mapFreshPages (sid before)
      (addr / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount (tc.tlsSize s.tls)) p) perms)
  have next := nextPending.trans tls.nextPage
  have mapSpaces : mapped.spaces = fresh.spaces := by
    rw [mapEq]
    exact tlsMappedKernel.spaces spaces₀ next selected
  have freshCursor : mapped.backing.nextPage = fresh.backing.nextPage := by
    rw [mapEq]
    exact tlsMappedKernel.cursor next _ _ _ _
  have mappedTasks : mapped.tasks = before.tasks := by rw [mapEq]; rfl
  obtain ⟨⟨task,q,mid₁,found₁,times₁,eq₁⟩,_⟩ := frame
  have taskEq : some {old with phase := p} = some task :=
    (atPending.symm.trans (congrArg (fun tbl => tbl.get? tid) mappedTasks).symm).trans found₁
  obtain rfl := Option.some.inj taskEq
  let doneTask := {old with phase := q, clearChildTid := s.tls.threadListLock}
  let d := fresh.setTask tid doneTask
  obtain ⟨bkOut,eqOut⟩ := push.1
  have finalSpaces : k.spaces = fresh.spaces := by
    rw [eqOut,eq₁]
    exact (timerSpaces times₁).trans mapSpaces
  have finalTasks : k.tasks = d.tasks := by
    rw [eqOut,eq₁]
    refine (TimersExpired.memory times₁).2.2.2.trans ?_
    change mapped.tasks.insert tid doneTask = (c.mem.setTask tid doneTask).tasks
    rw [mappedTasks,tasks₀]
    exact congrArg KernelData.tasks (setTask_setTask_of_present oldEntry _ _)
  have curK : k.current = fresh.current := by
    rw [eqOut,eq₁]
    refine (TimersExpired.memory times₁).2.2.1.trans ?_
    change mapped.current = c.mem.current
    rw [mapEq]
    exact pending.current.trans oldCur.symm
  have curSp : k.currentSpace? = d.currentSpace? := by
    change (k.current.bind (fun i => k.tasks.get? i)).bind (fun t => k.spaces.get? t.space) =
      (fresh.current.bind (fun i => d.tasks.get? i)).bind (fun t => fresh.spaces.get? t.space)
    rw [curK,finalTasks,finalSpaces]
  refine ⟨curSp.trans (currentSpace_setTask _ _ old _ oldCur oldEntry rfl),cursor.trans freshCursor,
    old,q,timerTables d k,oldEntry,?_,?_⟩
  · have h₀ := timerTables_prefix tls.kept d
    have h₁ := timerTables_expired times₀ d
    have h₂ := timerTables_expired times₁ d
    apply timerTables_append h₀
    apply timerTables_append (show TimersExpired (timerTables d tc.mem) (timerTables d mid₀) from h₁)
    have source : timerTables d mapped = timerTables d mid₀ := by
      rw [mapEq]
      change timerTables d y.machine.external = _
      rw [eq₀]
    have dest : timerTables d k = timerTables d mid₁ := by rw [eqOut,eq₁]
    rw [dest,← source]
    exact h₂
  · change k = {k with tasks := d.tasks, spaces := fresh.spaces}
    rw [← finalTasks,← finalSpaces]

theorem mappedKernelHistory_next {fresh out k : KernelData} {tid t : Tid} {lock : BitVec 64}
    {w : List Range} (current : fresh.current = some tid) (alone : TaskAlone fresh tid)
    (earlier : out.currentSpace? = fresh.currentSpace? ∧
      out.backing.nextPage = fresh.backing.nextPage ∧
      ∃ old ph mid, fresh.task? tid = some old ∧
        TimersExpired (fresh.setTask tid {old with phase := ph, clearChildTid := lock}) mid ∧
        out = {mid with backing := out.backing})
    (poll : CallsKeptApart out k t id w)
    (cursor : k.backing.nextPage = out.backing.nextPage) :
    k.currentSpace? = fresh.currentSpace? ∧ k.backing.nextPage = fresh.backing.nextPage ∧
      ∃ old ph mid, fresh.task? tid = some old ∧
        TimersExpired (fresh.setTask tid {old with phase := ph, clearChildTid := lock}) mid ∧
        k = {mid with backing := k.backing} := by
  obtain ⟨space,oldCursor,old,phase,mid,found,times,outEq⟩ := earlier
  let first := {old with phase, clearChildTid := lock}
  let before := fresh.setTask tid first
  have tasks : out.tasks = before.tasks :=
    (congrArg KernelData.tasks outEq).trans (TimersExpired.memory times).2.2.2
  have cur : out.current = some tid :=
    ((congrArg KernelData.current outEq).trans (TimersExpired.memory times).2.2.1).trans current
  obtain ⟨⟨task,q,mid',present,later,endEq⟩,_⟩ := poll
  have beforeTask : before.task? t = some task :=
    (congrArg (fun tbl => tbl.get? t) tasks).symm.trans present
  have same : t = tid := by
    by_cases eq : tid = t
    · exact eq.symm
    · change (fresh.setTask tid first).task? t = some task at beforeTask
      rw [task?_setTask,ite_eq_right eq] at beforeTask
      exact alone _ _ beforeTask
  subst t
  change (fresh.setTask tid first).task? tid = some task at beforeTask
  rw [task?_setTask,ite_eq_left rfl] at beforeTask
  cases Option.some.inj beforeTask
  let finalTask := {first with phase := q}
  let d := fresh.setTask tid finalTask
  have finalTasks : k.tasks = d.tasks := by
    rw [endEq]
    refine (TimersExpired.memory later).2.2.2.trans ?_
    change out.tasks.insert tid finalTask = _
    rw [tasks]
    exact congrArg KernelData.tasks (setTask_setTask_of_present found first finalTask)
  have finalSpaces : k.spaces = fresh.spaces := by
    have h := timerSpaces later
    rw [endEq]
    refine h.trans ?_
    change out.spaces = fresh.spaces
    rw [outEq]
    have earlierSpaces := timerSpaces times
    exact earlierSpaces
  have ks : k.currentSpace? = out.currentSpace? :=
    (show k.currentSpace? = mid'.currentSpace? by rw [endEq]; rfl).trans
      ((TimersExpired.memory later).1.trans (currentSpace_setTask _ _ first _ cur present rfl))
  refine ⟨ks.trans space,cursor.trans oldCursor,old,q,timerTables d k,found,?_,?_⟩
  · have early := timerTables_expired times d
    have late := timerTables_expired later d
    apply timerTables_append (show TimersExpired d (timerTables d mid) from early)
    have h : timerTables d out = timerTables d mid := by rw [outEq]
    rw [← h,endEq]
    exact late
  · change k = {k with tasks := d.tasks, spaces := fresh.spaces}
    rw [← finalTasks,← finalSpaces]

theorem tlsMappedKernel.alone {base : KernelData} {tid task proc}
    (alone : StagedKillAlone base tid task proc) (id : AddressSpaceId) (addr : Nat) (len : BitVec 64) :
    StagedKillAlone (tlsMappedKernel base id addr len) tid task proc :=
  ⟨alone.found,alone.group,alone.alone,alone.robust,alone.outsideInit,alone.children,
    alone.modeled,alone.external,alone.notifying,alone.zombies.of_processes rfl⟩

private def pageAllows (mp : Option AddressSpace.Mapping) (b : BackingStore) (a : AddressSpace.Access) :=
  mp.any fun m => m.kernelAllows a && m.backing.any b.allocated

private theorem short_prefix (sp : AddressSpace) (b : BackingStore) {p len : Nat}
    {a : AddressSpace.Access} (pos : 0 < len) (short : len ≤ 4096)
    (first : pageAllows (sp.mappingAt? p) b a = true) :
    let cut := (p/4096 + 1)*4096
    sp.accessiblePrefix b a p len =
      if p+len ≤ cut ∨ pageAllows (sp.mappingAt? cut) b a = true then len else cut - p := by
  intro cut
  change pageAllows (sp.mapping? (p/4096)) b a = true at first
  cases hm : sp.mapping? (p/4096) with
  | none => rw [hm] at first; contradiction
  | some m =>
    rw [hm] at first
    change (m.kernelAllows a && m.backing.any b.allocated) = true at first
    by_cases inPage : p+len ≤ cut
    · have n : BackingStore.pagesSpanned p len = 1 := by
        dsimp only [cut] at inPage
        simp only [BackingStore.pagesSpanned, BackingStore.pageSize]; omega
      rw [ite_eq_left (Or.inl inPage)]
      simp only [AddressSpace.accessiblePrefix,Nat.ne_of_gt pos, ↓reduceIte,n,
        AddressSpace.accessiblePrefix.go,BackingStore.pageSize,hm,first]
      change min (p+len) cut - p = len
      omega
    · have n : BackingStore.pagesSpanned p len = 2 := by
        dsimp only [cut] at inPage
        simp only [BackingStore.pagesSpanned, BackingStore.pageSize]; omega
      have mn : min (p+len) ((p/4096+1)*4096) = cut := Nat.min_eq_right (by omega)
      have last : min (p+len) ((cut/4096+1)*4096) = p+len := by
        apply Nat.min_eq_left
        dsimp only [cut]; omega
      simp only [AddressSpace.accessiblePrefix,Nat.ne_of_gt pos, ↓reduceIte,n,
        AddressSpace.accessiblePrefix.go,BackingStore.pageSize,hm,first,mn,
        inPage,false_or,AddressSpace.mappingAt?]
      cases second : sp.mapping? (cut / 4096) with
      | none => rfl
      | some m' =>
        simp only [pageAllows, Option.any_some]
        split <;> rename_i h <;> simp only [h, Bool.false_eq_true, ↓reduceIte, last, Nat.add_sub_cancel_left]

private theorem short_access (sp : AddressSpace) (bk : BackingStore) (a : AddressSpace.Access)
    {p len : Nat} (pos : 0 < len) (short : len ≤ 4096)
    (good : ∀ q, p ≤ q → q < p+len → ∃ m, sp.mappingAt? q = some m ∧
      m.kernelAllows a = true ∧ m.backing.any bk.allocated = true) :
    sp.accessiblePrefix bk a p len = len := by
  let cut := (p/4096+1)*4096
  have page (q : Nat) (lo : p ≤ q) (hi : q < p+len) :
      pageAllows (sp.mappingAt? q) bk a = true := by
    obtain ⟨m,hm,perm,alloc⟩ := good q lo hi
    simp only [pageAllows,hm,Option.any_some,perm,alloc,Bool.true_and]
  rw [short_prefix sp bk pos short (page p (Nat.le_refl _) (by omega))]
  apply ite_eq_left
  by_cases h : p+len ≤ cut
  · exact Or.inl h
  · exact Or.inr (page cut (by dsimp only [cut]; omega) (Nat.lt_of_not_ge h))

private theorem kernel_allows {m : AddressSpace.Mapping} {a : AddressSpace.Access}
    (h : m.pagePermissions.allows a = true) : m.kernelAllows a = true := by
  obtain ⟨b,⟨r,w,e⟩,kind,g,state⟩ := m
  cases b <;> cases kind <;> cases state <;> cases a <;> cases r <;> cases w <;> cases e <;>
    first | rfl | contradiction

private theorem readiness_mapFresh (k : KernelData) (space : AddressSpaceId)
    (start count : Nat) (table : FileTable) (e : Poll.Entry) (ctx : Context) :
    (Poll.readiness (k.mapFreshPages space start count ⟨true,true,false⟩) table e).run ctx =
      (Poll.readiness k table e).run ctx := by
  let u := k.mapFreshPages space start count ⟨true,true,false⟩
  by_cases neg : e.descriptor.toInt < 0
  · rw [readiness_negative _ _ _ neg,readiness_negative _ _ _ neg]
  cases hd : table.descriptors.get? e.descriptor.toNat with
  | none => rw [readiness_closed _ _ _ neg hd,readiness_closed _ _ _ neg hd]
  | some d =>
    cases hf : k.openFiles.openFiles.get? d.openFileId with
    | none => rw [readiness_dangling u _ _ d neg hd hf,readiness_dangling k _ _ d neg hd hf]
    | some f =>
      rw [readiness_openFile u _ _ _ f neg hd hf,readiness_openFile k _ _ _ f neg hd hf]
      split <;> rfl

theorem cStringAt_mapFresh {k : KernelData} {t : Task} {sp : AddressSpace}
    {start count} (ht : k.currentTask? = some t) (hs : k.space? t.space = some sp)
    (empty : sp.Unmapped start count) (pos : 0 < count)
    (below : ∀ a cell, Memory.location sp a = some cell → cell.1 < k.backing.nextPage)
    {p : BitVec 64} {bytes : List UInt8} (old : CStringAt k p bytes) :
    CStringAt (k.mapFreshPages t.space start count ⟨true,true,false⟩) p bytes := by
  let dst := k.mapFreshPages t.space start count ⟨true,true,false⟩
  have sel : k.currentSpace? = some sp := by simp only [KernelData.currentSpace?,ht, Option.bind_some,hs]
  have before : Memory.space k = sp := congrArg (fun v : Option AddressSpace => v.getD {}) sel
  obtain ⟨sel',bk,_,_⟩ := InitTls.mapFresh_current ht hs start count ⟨true,true,false⟩
  have after := congrArg (fun v : Option AddressSpace => v.getD {}) sel'
  change Memory.space dst = _ at after
  have eq (i : Nat) (hi : i ≤ bytes.length) :
      memLoad dst (p + BitVec.ofNat 64 i) 8 = memLoad k (p + BitVec.ofNat 64 i) 8 := by
    have off := LinuxUserProofs.toNat_add_ofNat old.1.1 (Nat.lt_succ_of_le hi)
    have rd := old.1.sub (b := p + BitVec.ofNat 64 i) (k := 1)
      (by rw [off]; omega) (by rw [off]; omega)
    have mr := InitTls.MappedRange.of_accessible rd.2
    rw [before] at mr
    exact InitTls.fresh_load after empty pos below before bk rd.1 mr
  have src := old.1.2
  change ∀ i < _, ∃ mp, (Memory.space k).mappingAt? _ = some mp ∧ _ at src
  rw [before] at src
  exact ⟨⟨old.1.1,InitTls.fresh_accessible after empty pos src⟩,
    fun i hi => ⟨(old.2.1 i hi).1,(eq i (Nat.le_of_lt hi)).trans (old.2.1 i hi).2⟩,
    (eq _ (Nat.le_refl _)).trans old.2.2⟩

theorem securePollAt_mapFresh {c : InitLibcCall} {s : InitLibcSyms} {ws} {code : CodeMap}
    (ready : SecureStartReady s c ws) (wr : Writable code c.mem c.frame 24)
    {t : Task} {sp : AddressSpace} {start count : Nat}
    (task : c.mem.currentTask? = some t) (space : c.mem.space? t.space = some sp)
    (empty : sp.Unmapped start count) (pos : 0 < count) :
    SecurePollAt c (c.mem.mapFreshPages t.space start count ⟨true,true,false⟩) := by
  let k := c.mem.mapFreshPages t.space start count ⟨true,true,false⟩
  have source : c.mem.currentSpace? = some sp := by
    simp only [KernelData.currentSpace?, task, Option.bind_some, space]
  obtain ⟨dest,_,_,_⟩ := InitTls.mapFresh_current task space start count ⟨true,true,false⟩
  have after := congrArg (fun v : Option AddressSpace => v.getD {}) dest
  change Memory.space k = _ at after
  have next : c.mem.backing.nextPage ≤ k.backing.nextPage := by
    exact Nat.le_add_right _ _
  obtain ⟨range,old,oldAt,reads⟩ := ready.pollReadable
  cases Option.some.inj (source.symm.trans oldAt)
  have entrySpace : Memory.space c.mem = sp := congrArg (fun v : Option AddressSpace => v.getD {}) source
  have frame (i : Nat) (hi : i < 24) :
      ∃ m page, sp.mappingAt? (c.frame.toNat+i) = some m ∧
        m.pagePermissions.allows .read = true ∧ m.pagePermissions.allows .write = true ∧
        m.backing = some page ∧ page < k.backing.nextPage := by
    obtain ⟨m,page,atP,perm,cell,alloc⟩ := reads i hi
    obtain ⟨m',atP',write⟩ := wr.2.1 i hi
    rw [entrySpace,atP] at atP'
    cases atP'
    exact ⟨_,_,atP,perm,write,cell,Nat.lt_of_lt_of_le alloc next⟩
  have access (a : AddressSpace.Access) (h : a = .read ∨ a = .write) :
      AccessOk k a c.frame.toNat 24 := by
    apply AccessOk.of_full dest
    apply short_access _ _ _ (by decide) (by decide)
    intro p lower upper
    obtain ⟨m,page,atP,read,write,cell,alloc⟩ := frame (p-c.frame.toNat) (by omega)
    rw [Nat.add_sub_of_le lower] at atP
    refine ⟨m,(InitTls.fresh_mapping_old empty pos atP).1,
      kernel_allows (h.elim (fun eq => eq ▸ read) (fun eq => eq ▸ write)),?_⟩
    rw [cell]
    exact decide_eq_true alloc
  obtain ⟨table,ht,tgt,total⟩ := ready.targets
  obtain ⟨rd,read⟩ := securePoll_readiness total
  refine ⟨⟨range,_,dest,?_⟩,⟨access _ (.inl rfl),access _ (.inr rfl)⟩,?_,
    ready.limit,table,rd,ht,tgt,?_⟩
  · intro i hi
    obtain ⟨m,page,atP,read,_,cell,alloc⟩ := frame i hi
    exact ⟨m,page,(InitTls.fresh_mapping_old empty pos atP).1,read,cell,alloc⟩
  · obtain ⟨o,ho,absent⟩ := ready.noFile
    cases Option.some.inj (source.symm.trans ho)
    refine ⟨_,dest,?_⟩
    simp only [Option.getD_some] at after
    rw [← after]
    apply InitTls.fresh_noFilePages after empty pos (by decide) _ absent
    intro i hi
    obtain ⟨m,_,atP,_⟩ := reads i hi
    exact ⟨m,atP⟩
  · intro e he ctx
    exact (readiness_mapFresh c.mem t.space start count table e ctx).trans (read e he ctx)

private theorem fresh_read_access {k : KernelData} {t : Task} {sp : AddressSpace}
    {start count} (ht : k.currentTask? = some t) (hs : k.space? t.space = some sp)
    (empty : sp.Unmapped start count) (pos : 0 < count)
    (below : ∀ a cell, Memory.location sp a = some cell → cell.1 < k.backing.nextPage)
    {p : BitVec 64} {len : Nat} (short : len ≤ 16) (head : Readable k p 1)
    (old : AccessOk k .read p.toNat len) :
    AccessOk (k.mapFreshPages t.space start count ⟨true,true,false⟩) .read p.toNat len := by
  let dst := k.mapFreshPages t.space start count ⟨true,true,false⟩
  let sp' := sp.mapPages start k.backing.nextPage count ⟨true,true,false⟩
  obtain ⟨dest,bk,_,_⟩ := InitTls.mapFresh_current ht hs start count ⟨true,true,false⟩
  change dst.currentSpace? = some sp' at dest
  have current : dst.currentTask? = some t := ht
  have dstSpace : dst.space? t.space = some sp' := by
    simpa only [KernelData.currentSpace?,current,Option.bind_some] using dest
  have src : k.currentSpace? = some sp := by simp only [KernelData.currentSpace?,ht,Option.bind_some,hs]
  have srcView : Memory.space k = sp := congrArg (fun o : Option AddressSpace => o.getD {}) src
  have cursor : dst.backing.nextPage = k.backing.nextPage + count := rfl
  let a := p.toNat
  let cut := (a/4096+1)*4096
  have stays (x : Nat) {m : AddressSpace.Mapping} (found : sp.mappingAt? x = some m) :
      pageAllows (sp.mappingAt? x) k.backing .read = pageAllows (sp'.mappingAt? x) dst.backing .read := by
    have found' : sp'.mappingAt? x = some m := (InitTls.fresh_mapping_old empty pos found).1
    rw [found,found']
    cases cell : m.backing with
    | none => simp only [pageAllows, Option.any_some, cell, Option.any_none]
    | some page =>
      have alloc := below x _ (Memory.location_of_mapping _ _ _ _ found cell)
      change page < k.backing.nextPage at alloc
      have later : page < dst.backing.nextPage := Nat.lt_of_lt_of_le alloc (Nat.le_add_right _ _)
      simp only [pageAllows, Option.any_some, cell, BackingStore.allocated, decide_eq_true alloc,
        decide_eq_true later]
  have startPage := head.2 0 (by decide)
  rw [Nat.add_zero,srcView] at startPage
  obtain ⟨m,first,perm⟩ := startPage
  have firstGood : pageAllows (sp.mappingAt? a) k.backing .read = true := by
    obtain ⟨page,cell⟩ := Memory.backed_of_page_permissions perm
    have alloc := below a _ (Memory.location_of_mapping _ _ _ _ first cell)
    change m.pagePermissions.allows .read = true at perm
    change pageAllows (sp.mappingAt? p.toNat) _ _ = true
    rw [first]
    simp only [pageAllows, Option.any_some, kernel_allows perm, Bool.true_and, cell,
      BackingStore.allocated, decide_eq_true alloc]
  have afterGood := (stays a first).symm.trans firstGood
  by_cases zero : len = 0
  · subst len
    exact AccessOk.of_full dest (by simp [AddressSpace.accessiblePrefix])
  have oldLen := short_prefix sp k.backing (a := .read) (Nat.pos_of_ne_zero zero) (by omega : len ≤ 4096) firstGood
  have newLen := short_prefix sp' dst.backing (a := .read) (Nat.pos_of_ne_zero zero) (by omega : len ≤ 4096) afterGood
  change sp.accessiblePrefix k.backing .read a len = if a+len ≤ cut ∨ _ then len else cut-a at oldLen
  change sp'.accessiblePrefix dst.backing .read a len = if a+len ≤ cut ∨ _ then len else cut-a at newLen
  by_cases complete : a+len ≤ cut ∨ pageAllows (sp'.mappingAt? cut) dst.backing .read = true
  · exact AccessOk.of_full dest (newLen.trans (ite_eq_left complete))
  have fault : ¬ pageAllows (sp'.mappingAt? cut) dst.backing .read = true := fun h => complete (Or.inr h)
  have off : ¬(start ≤ cut/4096 ∧ cut/4096 < start+count) := by
    intro ⟨lo,hi⟩
    have eq := InitTls.fresh_mapping_new (first := k.backing.nextPage)
      (perms := ⟨true,true,false⟩) (sp := sp) pos lo hi
    apply fault
    change pageAllows (sp'.mapping? (cut / 4096)) _ _ = true
    rw [show sp'.mapping? (cut / 4096) = _ from eq]
    change decide (k.backing.nextPage + (cut/4096-start) < dst.backing.nextPage) = true
    apply decide_eq_true
    rw [cursor, Nat.add_lt_add_iff_left]
    omega
  have same : sp'.mappingAt? cut = sp.mappingAt? cut := InitTls.fresh_mapping_outside empty pos off
  have oldFault : ¬(a+len ≤ cut ∨ pageAllows (sp.mappingAt? cut) k.backing .read = true) := by
    rintro (le | h)
    · exact complete (Or.inl le)
    · cases found : sp.mappingAt? cut with
      | none => rw [found] at h; contradiction
      | some mp => exact fault ((stays cut found).symm.trans h)
  rw [ite_eq_right complete] at newLen
  rw [ite_eq_right oldFault] at oldLen
  have notFull : ¬ a+len ≤ cut := fun h => complete (.inl h)
  have bound : cut-a < len := by omega
  have atCut : a+(cut-a) = cut := by dsimp only [cut]; omega
  obtain ⟨stop,check⟩ := old t ht
  intro task found
  cases Option.some.inj (current.symm.trans found)
  refine ⟨?_,?_⟩
  · change dst.pastEndStop? t.space .read a len = none
    change k.pastEndStop? t.space .read a len = none at stop
    simp only [KernelData.pastEndStop?,hs,Option.bind_eq_bind,Option.bind_some,oldLen,atCut] at stop
    have sameFile (mp) : dst.pastEndMayBeMapped mp = k.pastEndMayBeMapped mp := rfl
    simpa only [KernelData.pastEndStop?,dstSpace,Option.bind_eq_bind,Option.bind_some,newLen,atCut,same,sameFile] using stop
  · intro which pick
    cases Option.some.inj (dstSpace.symm.trans pick)
    right
    intro lo n perms kind grow
    have g : StackGrowth.outcome dst t.space ((k.limits? t).getD {}) cut = .grows lo n perms kind := by
      change StackGrowth.accessOutcome dst t.space ((k.limits? t).getD {}) .read a len = _ at grow
      simpa only [StackGrowth.accessOutcome,dstSpace,newLen,atCut,ite_eq_left bound] using grow
    have prev : cut/4096-1 = a/4096 := by dsimp only [cut]; omega
    have was := InitTls.grows_before_mapFreshPages ht hs empty pos
      (show 0 < cut/BackingStore.pageSize by change 0 < cut/4096; dsimp only [cut]; omega) (prev ▸ ⟨m,first⟩) g
    rcases check sp hs with full | blocked
    · change sp.accessiblePrefix k.backing .read a len = len at full
      omega
    · apply blocked lo n perms kind
      change StackGrowth.accessOutcome k t.space ((k.limits? t).getD {}) .read a len = _
      simpa only [StackGrowth.accessOutcome,hs,oldLen,atCut,ite_eq_left bound] using was

private theorem prefixEnd {sp : AddressSpace} {b : BackingStore} {a last : Nat}
    (nul : ∀ v, sp.readByte? b .read (a+last) = some v → v = 0)
    (n i : Nat) (le : i ≤ last) :
    let xs := (sp.readPrefix b .read (a+i) n).bytes
    (xs.idxOf? 0).getD xs.length ≤ last-i := by
  induction n generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [AddressSpace.readPrefix]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    rename_i v hv
    by_cases isZero : v = 0
    · simp [isZero,List.idxOf?_cons]
    have earlier : i < last := by
      apply Classical.byContradiction
      intro no
      exact isZero (nul v (by simpa only [show last = i by omega] using hv))
    have bound := ih (i+1) (by omega)
    simp only [List.idxOf?_cons, beq_iff_eq, isZero, ↓reduceIte, Nat.add_assoc, List.length_cons]
    cases h : ((sp.readPrefix b .read (a+(i+1)) n).bytes).idxOf? 0 <;>
      simp only [h, Option.getD_none, Option.getD_some, Option.map_none, Option.map_some] at bound ⊢ <;> omega

theorem secureOpenAt_mapFresh {k : KernelData} {s : InitLibcSyms} {t : Task}
    {sp : AddressSpace} {start count : Nat}
    (ht : k.currentTask? = some t) (hs : k.space? t.space = some sp)
    (empty : sp.Unmapped start count) (pos : 0 < count)
    (below : ∀ a cell, Memory.location sp a = some cell → cell.1 < k.backing.nextPage)
    (old : CStringAt k s.devNull devNullPath) (ready : SecureOpenAt s k)
    (referenced : (k.mapFreshPages t.space start count ⟨true,true,false⟩).allKvmReferenced = true) :
    SecureOpenAt s (k.mapFreshPages t.space start count ⟨true,true,false⟩) := by
  let dst := k.mapFreshPages t.space start count ⟨true,true,false⟩
  let sp' := sp.mapPages start k.backing.nextPage count ⟨true,true,false⟩
  let p := s.devNull
  have newPath := cStringAt_mapFresh ht hs empty pos below old
  obtain ⟨dest,_,_,_⟩ := InitTls.mapFresh_current ht hs start count ⟨true,true,false⟩
  change dst.currentSpace? = some sp' at dest
  have src : k.currentSpace? = some sp := by simp only [KernelData.currentSpace?,ht, Option.bind_some,hs]
  have before : Memory.space k = sp := congrArg (fun o : Option AddressSpace => o.getD {}) src
  have raw (i : Nat) (h : i ≤ devNullPath.length) :
      sp'.readByte? dst.backing .read (p.toNat+i) = sp.readByte? k.backing .read (p.toNat+i) := by
    obtain ⟨m,found,_⟩ := old.1.2 i (Nat.lt_succ_of_le h)
    rw [before] at found
    change sp.mappingAt? (p.toNat+i) = some m at found
    have found' : sp'.mappingAt? (p.toNat+i) = some m := (InitTls.fresh_mapping_old empty pos found).1
    have resolve : sp'.resolve (p.toNat+i) = sp.resolve (p.toNat+i) := by
      simp only [AddressSpace.resolve,found,found',Option.bind_some]
    have word : memLoad dst (p + BitVec.ofNat 64 i) 8 = memLoad k (p + BitVec.ofNat 64 i) 8 := by
      rcases Nat.lt_or_eq_of_le h with lt | rfl
      · exact (newPath.2.1 i lt).2.trans (old.2.1 i lt).2.symm
      · exact newPath.2.2.trans old.2.2.symm
    have R := kernelByte src old.1.1 (Nat.lt_succ_of_le h)
    have L := kernelByte dest old.1.1 (Nat.lt_succ_of_le h)
    rw [word] at L
    rw [optionalByte,optionalByte,resolve,L.trans R.symm]
  have nul (v : UInt8) (h : sp.readByte? k.backing .read (p.toNat+devNullPath.length) = some v) : v = 0 := by
    rw [optionalByte] at h
    split at h
    · have val := kernelByte src old.1.1 (i := devNullPath.length) (Nat.lt_succ_self _)
      rw [old.2.2] at val
      exact (Option.some.inj h).symm.trans val
    · contradiction
  have addr : (Open.Arguments.toRequest ⟨s.devNull,devNullFlags,0⟩).pathAddress = p.toNat := rfl
  obtain ⟨⟨task,proc,limit,space,table,fs,atTask,curProc,lim,atSpace,tab,curFs,lb,gap⟩,path,_⟩ := ready
  cases Option.some.inj (ht.symm.trans atTask)
  cases Option.some.inj (src.symm.trans atSpace)
  refine ⟨⟨t,proc,limit,sp',table,fs,ht,curProc,lim,dest,tab,curFs,lb,?_⟩,?_,referenced⟩
  · apply gap_of_openTarget_map (k' := dst) (R' := ⟨sp',table,fs,t.credentials,t.fileTable,limit,dst.descriptorCeilingNat⟩) gap ?_ (fun _ => rfl)
      (fun z => z.mapFreshPages t.space start count ⟨true,true,false⟩) rfl rfl
      (interpreters := interpreterMapped_mapFreshPages _ _ _ _ _ _ _)
    simp only [Open.prepare,addr,show copyPath sp' dst.backing p.toNat = _ from copyPathEq raw nul]
  · intro space sel valid modeled
    cases Option.some.inj (dest.symm.trans sel)
    have access := path sp src valid modeled
    dsimp only at access ⊢
    simp only [addr] at access ⊢
    obtain ⟨idx,len⟩ := prefixEq raw nul pathMax 0 (Nat.zero_le _)
    have bound := prefixEnd nul pathMax 0 (Nat.zero_le _)
    simp only [Nat.add_zero,Nat.sub_zero] at idx len bound
    change (match (sp'.readPrefix dst.backing .read p.toNat pathMax).bytes.idxOf? 0 with | none => _ | some _ => _)
    rw [idx]
    have head : Readable k p 1 := old.1.sub (Nat.le_refl _) (by change s.devNull.toNat+1 ≤ s.devNull.toNat+10; omega)
    split at access
    · rename_i no
      rw [no,len no]
      rw [no] at bound
      apply fresh_read_access ht hs empty pos below _ head access
      simp only [Option.getD_none] at bound
      change (sp.readPrefix k.backing .read p.toNat pathMax).bytes.length ≤ 9 at bound
      omega
    · rename_i n found
      rw [found]
      rw [found] at bound
      intro fit
      apply fresh_read_access ht hs empty pos below _ head (access fit)
      change n ≤ 9 at bound
      omega

private theorem mappedReturnFrame {img : Image KernelData} {s : InitTlsSyms} {tc : InitTlsCall}
    {y : State img} {addr mapped o rs tid}
    (cur : tc.mem.current = some tid) (alloc : tc.Allocated s y.machine addr mapped)
    (post : (initTlsMappedSpec img s).post tc o rs)
    (first : rs.head? = some (y.machine,.reply [.value addr])) :
    o.values[4] = ⟨64,tc.rsp+8⟩ ∧ RegistersPreserved calleeSavedButFs tc.args o.values ∧
    CallsKeptApart mapped o.store tid (fun task => {task with clearChildTid := s.threadListLock})
      (tc.staticWrites s ++ [(BitVec.ofNat 64 addr,(tc.tlsSize s).toNat)]) := by
  obtain ⟨a,k,z,fs,t,ha,rfl,_,_,ret⟩ := post
  cases first
  have hk := ha.2.2.2.1.trans alloc.2.2.2.1.symm
  cases hk
  refine ⟨ret.2.1,ret.2.2.1,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,h,frame,_⟩ := ret
  cases Option.some.inj (cur.symm.trans h)
  exact frame

private theorem taskAtTlsReturn {base out : KernelData} {tid lock w}
    (frame : CallsKeptApart base out tid (fun task => {task with clearChildTid := lock}) w) :
    ∃ task, out.task? tid = some task ∧ task.clearChildTid = lock := by
  obtain ⟨⟨old,ph,mid,found,times,eq⟩,_⟩ := frame
  refine ⟨{old with phase := ph, clearChildTid := lock},?_,rfl⟩
  rw [eq]
  change mid.tasks.get? tid = _
  rw [(TimersExpired.memory times).2.2.2]
  exact (task?_setTask ..).trans (ite_eq_left rfl)

private theorem mappedSecureEntry {img : Image KernelData} {c : InitLibcCall} {s : InitLibcSyms}
    {args m} (tls : c.AtInitTls s args m) (back : ∃ bk, m = {c.mem with backing := bk})
    (ok : InitLibcMappedOk s img.code c) (sec : LibcSecure c.aux)
    {y : State img} {tid regs inner addr mapped}
    (cur : c.mem.current = some tid)
    (start : InitTls.MmapEntry ⟨args,m,c.phdrs⟩ s.tls y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (alloc : (⟨args,m,c.phdrs⟩ : InitTlsCall).Allocated s.tls y.machine addr mapped) :
    let tc : InitTlsCall := ⟨args,m,c.phdrs⟩
    let fresh := tlsMappedKernel c.mem ((c.mem.currentTask?.map (·.space)).getD default) addr (tc.tlsSize s.tls)
    CallsReady fresh ∧ SecureOpenAt s fresh ∧ SecurePollAt c fresh ∧ CStringAt fresh s.devNull devNullPath ∧
      ∃ task proc, StagedKillAlone fresh tid task proc ∧ proc.groupExit = none ∧
        Engine.forcedHandler proc task Signal.SIGSEGV = none := by
  let tc : InitTlsCall := ⟨args,m,c.phdrs⟩
  have tlsOk : InitTlsMappedOk s.tls img.code tc := (ok.tls args m tls).1
  obtain ⟨_,_,spEq,_,_,_,_,_⟩ := InitTls.allocated_space start pending tlsOk.1 tlsOk.2 alloc
  obtain ⟨_,_,empty,_,pos⟩ := InitTls.allocated_geometry alloc tlsOk.1.fits
  have ready := ok.secure sec
  obtain ⟨t,task,proc,ct,alone,group,signal⟩ := ready.alone
  cases Option.some.inj (cur.symm.trans ct)
  have currTask : c.mem.currentTask? = some task := by simp only [KernelData.currentTask?,cur,Option.bind_some,alone.found]
  obtain ⟨sp,sel,_⟩ := ready.noFile
  have space : c.mem.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?,currTask,Option.bind_some] using sel
  have oldSpace := tls.kept.bytes.1.trans (congrArg (fun v : Option AddressSpace => v.getD {}) sel)
  rw [spEq,oldSpace] at empty
  have below (a cell) (h : Memory.location sp a = some cell) : cell.1 < c.mem.backing.nextPage := by
    rw [← tls.nextPage]
    exact tlsOk.1.fits.fresh a cell (oldSpace ▸ h)
  have calls : CallsReady c.mem := by
    have h := tlsOk.1.ready
    obtain ⟨_,rfl⟩ := back
    exact ⟨h.quiet,⟨h.kvm.files,h.kvm.vms⟩,h.noHandler⟩
  dsimp only
  rw [currTask, Option.map_some,Option.getD_some]
  refine ⟨⟨calls.quiet,⟨calls.kvm.files,calls.kvm.vms⟩,calls.noHandler⟩,?_,?_,
    cStringAt_mapFresh currTask space empty pos below ready.devNull,task,proc,
    tlsMappedKernel.alone alone _ _ _,group,signal⟩
  · have opened : SecureOpenAt s c.mem := ready.openAt
    have nokvm : NoKvm (c.mem.mapFreshPages task.space (addr/BackingStore.pageSize)
        (Syscalls.Memory.Range.pageCount (tc.tlsSize s.tls)) ⟨true,true,false⟩) :=
      ⟨calls.kvm.files,calls.kvm.vms⟩
    exact secureOpenAt_mapFresh currTask space empty pos below ready.devNull opened nokvm.allKvmReferenced
  · exact securePollAt_mapFresh ready (ok.written _ (List.mem_append_right _ (.head _))).2
      currTask space empty pos

private theorem mappedKernelAt {img : Image KernelData} {c : InitLibcCall} {s : InitLibcSyms}
    {args m out k w} (tls : c.AtInitTls s args m) (back : ∃ bk, m = {c.mem with backing := bk})
    (loads : LoadsKept c.mem c.mem m (c.writes s)) (ok : InitLibcMappedOk s img.code c) (sec : LibcSecure c.aux)
    {y : State img} {tid regs inner addr mapped t} (cur : c.mem.current = some tid)
    (start : InitTls.MmapEntry ⟨args,m,c.phdrs⟩ s.tls y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (alloc : (⟨args,m,c.phdrs⟩ : InitTlsCall).Allocated s.tls y.machine addr mapped)
    (frame : CallsKeptApart mapped out tid (fun task => {task with clearChildTid := s.tls.threadListLock})
      ((⟨args,m,c.phdrs⟩ : InitTlsCall).staticWrites s.tls ++
        [(BitVec.ofNat 64 addr, ((⟨args,m,c.phdrs⟩ : InitTlsCall).tlsSize s.tls).toNat)]))
    (cursor : out.backing.nextPage = mapped.backing.nextPage)
    (after : CallsKeptApart out k t id w) (next : k.backing.nextPage = out.backing.nextPage)
    (subset : w ⊆ c.writes s ++ c.secureWrites s) :
    k.current = some tid ∧ CallsReady k ∧ SecureOpenAt s k ∧ SecurePollAt c k ∧
      CStringAt k s.devNull devNullPath ∧ Apart k s.devNull (devNullPath.length+1) c.frame 24 ∧
      InitLibcCall.SecureFilesKept c.mem k ∧
      ∃ task proc, StagedKillAlone k tid task proc ∧ task.clearChildTid = s.tls.threadListLock ∧
        proc.groupExit = none ∧ Engine.forcedHandler proc task Signal.SIGSEGV = none := by
  let tc : InitTlsCall := ⟨args,m,c.phdrs⟩
  let fresh := tlsMappedKernel c.mem ((c.mem.currentTask?.map (·.space)).getD default) addr (tc.tlsSize s.tls)
  have tlsOk : InitTlsMappedOk s.tls img.code tc := (ok.tls args m tls).1
  have ready := ok.secure sec
  have memory := TlsReturnMemory.mapped tls start pending tlsOk alloc frame
  obtain ⟨calls,opened,poll,path,task,proc,alone,group,signal⟩ := mappedSecureEntry tls back ok sec cur start pending alloc
  have solo : TaskAlone fresh tid := fun _ _ found => eq_of_task?_alone alone.alone found
  have base := mappedKernelHistory tls start pending tlsOk alloc frame (KeptApart.refl out []) cursor
  obtain ⟨space,cursor',hist⟩ := mappedKernelHistory_next (fresh := fresh) cur solo base after next
  have view := CallsKeptApart.space after (fun _ => rfl)
  have path' := memory.securePathWords ok ready tls loads subset ⟨view,after.2⟩
  obtain ⟨curK,_,files,exit⟩ := secureProcessAfterHistory (base := fresh) cur alone group signal hist
  obtain ⟨rdy,op,pl⟩ := secureKernelAfterHistory poll opened path calls path' cur cursor' hist space files
  have pfd : (c.frame,24) ∈ c.writes s ++ c.secureWrites s := List.mem_append_right _ (.head _)
  exact ⟨curK,rdy,op,pl,path', (memory.apart ready.devNull.1 (ok.written _ pfd).1 (ready.pathApart _ pfd)).of_space view,
    tlsMappedKernel.files files,exit⟩

theorem mappedPollKernel {img : Image KernelData} {c : InitLibcCall} {s : InitLibcSyms}
    {args m o rs} (tls : c.AtInitTls s args m) (back : ∃ bk, m = {c.mem with backing := bk})
    (loads : LoadsKept c.mem c.mem m (c.writes s)) (ok : InitLibcMappedOk s img.code c) (sec : LibcSecure c.aux)
    {y : State img} {tid regs inner addr mapped}
    (start : InitTls.MmapEntry ⟨args,m,c.phdrs⟩ s.tls y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (alloc : (⟨args,m,c.phdrs⟩ : InitTlsCall).Allocated s.tls y.machine addr mapped)
    (post : (initTlsMappedSpec img s.tls).post ⟨args,m,c.phdrs⟩ o rs)
    (first : rs.head? = some (y.machine,.reply [.value addr]))
    (cursor : o.store.backing.nextPage = mapped.backing.nextPage)
    {dst t} (poll : CallsKeptApart o.store dst t id [(c.frame-8,8),(c.frame,24)])
    (next : dst.backing.nextPage = o.store.backing.nextPage) :
    CallsReady dst ∧ SecureOpenAt s dst ∧ SecurePollAt c dst ∧ CStringAt dst s.devNull devNullPath ∧
      Apart dst s.devNull (devNullPath.length+1) c.frame 24 := by
  have tlsOk := (ok.tls args m tls).1
  have curM := (start.kernel pending.current tlsOk.1 tlsOk.2).2.2.2.2.2
  have cur : c.mem.current = some tid := by obtain ⟨_,rfl⟩ := back; exact curM
  obtain ⟨_,_,frame⟩ := mappedReturnFrame curM alloc post first
  obtain ⟨_,rdy,op,pl,path,apart,_⟩ := mappedKernelAt tls back loads ok sec cur start pending alloc frame cursor poll next
    (fun w h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_append_left _ (.head _)
      · obtain rfl := List.mem_singleton.mp h
        exact List.mem_append_right _ (.head _))
  exact ⟨rdy,op,pl,path,apart⟩
theorem mappedAfterTls {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (c : InitLibcCall) (ok : InitLibcMappedOk (InitLibcSyms.of π) img.code c)
    (source : Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint))
    {cap : Nat} (bound : InitSspBounded img π cap) (stack : List (Frame KernelData))
    {args m o rs} (tls : c.AtInitTls (InitLibcSyms.of π) args m)
    (back : ∃ bk, m = {c.mem with backing := bk})
    (loads : LoadsKept c.mem c.mem m (c.writes (InitLibcSyms.of π)))
    {y : State img} {tid regs inner addr mapped}
    (start : InitTls.MmapEntry ⟨args,m,c.phdrs⟩ (InitTlsSyms.of π) y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (alloc : (⟨args,m,c.phdrs⟩ : InitTlsCall).Allocated (InitTlsSyms.of π) y.machine addr mapped)
    (post : (initTlsMappedSpec img (InitTlsSyms.of π)).post ⟨args,m,c.phdrs⟩ o rs)
    (first : rs.head? = some (y.machine,.reply [.value addr]))
    (cursor : o.store.backing.nextPage = mapped.backing.nextPage)
    {mayFault} {S : VM.CallsSpec mayFault} {sc : S.Ctx}
    {tlsPost : InitTlsCall → Output Value KernelData Reg.count → List (KernelState × Decision) → Prop}
    (witness : tlsPost ⟨args,m,c.phdrs⟩ o rs)
    (toPost : ∀ z l, c.Returned (InitLibcSyms.of π) tlsPost z l → S.post sc z l)
    (toExit : ∀ t u l, c.Crashed img (InitLibcSyms.of π) tlsPost t u l → S.exit sc t u l)
    {K} {L : Lifting img K} {α : Type} {obs : KernelState → Decision → List α} {acc : List α} :
    CallsSegment L tid obs (CallsEnd (K := K) img S sc stack tid obs acc) (2 + (cap + 1 + (9+52)))
      (acc ++ callsObserved obs rs) ⟨"__init_libc",19,0,⟨o.values,b19 π,o.store⟩,stack⟩ := by
  let s := InitLibcSyms.of π
  let tc : InitTlsCall := ⟨args,m,c.phdrs⟩
  have tlsOk : InitTlsMappedOk s.tls img.code tc := (ok.tls args m tls).1
  have curM := (start.kernel pending.current tlsOk.1 tlsOk.2).2.2.2.2.2
  have cur : c.mem.current = some tid := by obtain ⟨_,rfl⟩ := back; exact curM
  obtain ⟨rsp,regsOut,frame⟩ := mappedReturnFrame curM alloc post first
  have memory := TlsReturnMemory.mapped tls start pending tlsOk alloc frame
  apply afterTls (Image.func_of_entry entry) placed c ok source bound stack cur toPost tls loads witness memory
    rsp regsOut (taskAtTlsReturn frame)
  intro sec v k sp saved push next
  obtain ⟨task,found,_⟩ := taskAtTlsReturn frame
  have after : CallsKeptApart o.store k tid id [(c.frame-8,8)] := by
    have atK : k.task? tid = some task := by obtain ⟨_,eq⟩ := push.1; rw [eq]; exact found
    simpa only [List.append_nil] using CallsKeptApart.after_kept push (CallsKeptApart.refl atK [])
  obtain ⟨curK,rdy,op,pl,_,_,files,exit⟩ := mappedKernelAt tls back loads ok sec cur start pending alloc frame cursor
    after next (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact List.mem_append_left _ (.head _))
  exact secureAfterTls secureSegment entry placed ok tls loads toPost toExit witness regsOut memory
    sec sp saved push cur curK rdy op pl files exit stack

end LinuxUserProofs.Musl.InitLibc
