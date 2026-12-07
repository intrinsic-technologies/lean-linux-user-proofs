import LinuxUserProofs.Musl.InitLibc.Proof
import LinuxUserProofs.Musl.Unmapped

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM

theorem expiryKeeps_unmapped (m : KernelData) : ExpiryKeeps (UnmappedKept m) :=
  fun _ _ _ _ _ _ _ _ _ h => h

theorem UnmappedKept.setTask {k : KernelData} {tid : Tid} {old new : Task}
    (cur : k.current = some tid) (found : k.task? tid = some old) (space : new.space = old.space) :
    UnmappedKept k (k.setTask tid new) :=
  ⟨congrArg (fun sp : Option AddressSpace => sp.getD {})
    (currentSpace_setTask k tid old new cur found space), rfl, fun _ _ _ _ => rfl⟩

theorem UnmappedKept.phaseChanged {k dst : KernelData} {tid : Tid} (h : PhaseChanged k dst tid)
    (cur : k.current = some tid) : UnmappedKept k dst := by
  obtain ⟨old, ph, found, _, _, rfl⟩ := h
  exact .setTask cur found rfl

theorem UnmappedKept.of_pollOutcome {k dst : KernelData} {sp : AddressSpace} {a soft rs v}
    (selected : k.currentSpace? = some sp) (outcome : PollOutcome k sp a soft rs v dst) :
    UnmappedKept k dst := by
  obtain ⟨b, eq⟩ := outcome.backing
  refine ⟨eq ▸ rfl, outcome.nextPage, ?_⟩
  intro page off inside unreachable
  let view : AddressSpace := {
    regions := (∅ : Std.TreeMap Nat AddressSpace.Region).insert 0 { pageCount := 1, permissions := {} }
    pages := (∅ : Std.TreeMap Nat AddressSpace.Page).insert 0 {backing := some page} }
  have found : view.mapping? 0 = some ({backing := some page, permissions := {}} : AddressSpace.Mapping) := by
    rfl
  have loc : Memory.location view off = some (page, off) := by
    apply Eq.trans (Memory.location_of_mapping _ _ ({backing := some page, permissions := {}} : AddressSpace.Mapping) page ?_ rfl)
    · rw [Nat.mod_eq_of_lt inside]
    · change view.mapping? (off / BackingStore.pageSize) = _
      rw [Nat.div_eq_of_lt inside]
      exact found
  have keep := outcome.byte_apart (sp := view) (x := off) (fun i _ cell hit alias => by
    obtain rfl := Option.some.inj (alias.symm.trans loc)
    exact unreachable (a + i) (by simpa only [Memory.space, selected, Option.getD_some] using hit))
  simpa only [Memory.byte, loc] using keep

namespace InitLibc

private structure BetweenReplies (a b : KernelData) : Prop where
  frame : UnmappedKept a b
  timers : ∃ m, TimersExpired a m ∧ b = {m with backing := b.backing}

private theorem BetweenReplies.refl (a : KernelData) : BetweenReplies a a :=
  ⟨.refl _, _, .refl _, rfl⟩

private theorem betweenOps (a : KernelData) (code : CodeMap) : OpsKeep (BetweenReplies a) code := by
  intro n op args k k' v h hk
  obtain ⟨m, tm, eq⟩ := hk.timers
  refine ⟨opsKeep_unmapped a code op args k k' v h hk.frame, m, tm, ?_⟩
  exact (op_eval_backing _ _ _ _ _ _ h).trans
    (congrArg (fun z : KernelData => {z with backing := k'.backing}) eq)

private theorem betweenExpiry (a : KernelData) : ExpiryKeeps (BetweenReplies a) := by
  intro k file opened st dl tm hf ht hs hk
  obtain ⟨m, times, eq⟩ := hk.timers
  have files := congrArg KernelData.openFiles eq
  refine ⟨expiryKeeps_unmapped a _ _ _ _ _ _ hf ht hs hk.frame, _,
    times.appendExpiry tm (files ▸ hf) ht hs, ?_⟩
  rw [eq] <;> rfl

private inductive ObservedReply (img : Image KernelData) :
    KernelState × Decision → KernelData → KernelData → Prop where
  | resume {K} {L : Lifting img K} {tid args F sym site cont stack P y regs k answers z u}
      (call : CallAt L tid args F sym site cont stack P y regs k)
      (step : (linuxUserVM img K).step y (.reply answers) = .next z []) (runs : Running z tid u)
      (entry : CallsTaskEntry u.cursor.store tid) :
      ObservedReply img (y.machine, .reply answers) k u.cursor.store

def ReplyHistory (img : Image KernelData) :
    List (KernelState × Decision) → KernelData → KernelData → Prop
  | [], a, b => BetweenReplies a b
  | r :: rs, a, b => ∃ k m, BetweenReplies a k ∧ ObservedReply img r k m ∧ ReplyHistory img rs m b

private theorem ReplyHistory.append {img rs a b r m} (h : ReplyHistory img rs a b)
    (reply : ObservedReply img r b m) : ReplyHistory img (rs ++ [r]) a m := by
  induction rs generalizing a with
  | nil => exact ⟨b, m, h, reply, .refl _⟩
  | cons _ _ ih =>
    obtain ⟨k, v, before, step, rest⟩ := h
    exact ⟨k, v, before, step, ih rest⟩

private theorem ReplyHistory.mapLast {img rs a b b'} (h : ReplyHistory img rs a b)
    (f : ∀ m, BetweenReplies m b → BetweenReplies m b') : ReplyHistory img rs a b' := by
  induction rs generalizing a with
  | nil => exact f _ h
  | cons _ _ ih =>
    obtain ⟨k, v, before, step, rest⟩ := h
    exact ⟨k, v, before, step, ih rest⟩

private theorem BetweenReplies.taskEntry {a b tid} (h : BetweenReplies a b)
    (entry : CallsTaskEntry a tid) : CallsTaskEntry b tid := by
  obtain ⟨m,times,eq⟩ := h.timers
  have tm := TimersExpired.memory times
  exact entry.of_tasks ((congrArg KernelData.current eq).trans tm.2.2.1)
    ((congrArg KernelData.tasks eq).trans tm.2.2.2)

theorem ReplyHistory.taskEntry {img rs a b tid} (h : ReplyHistory img rs a b)
    (entry : CallsTaskEntry a tid) : CallsTaskEntry b tid := by
  induction rs generalizing a with
  | nil => exact BetweenReplies.taskEntry h entry
  | cons r rs ih =>
    obtain ⟨k,m,before,step,rest⟩ := h
    have atCall := before.taskEntry entry
    cases step with
    | resume call _ _ ready =>
      have same := atCall.current.symm.trans (call.phase.current.symm.trans call.pending.current)
      cases Option.some.inj same
      exact ih rest ready

theorem ReplyHistory.returned {img rs a} {u : Thread KernelData} {o} (h : ReplyHistory img rs a u.cursor.store)
    (out : u.cursor.finish (dialect img.code) = .returned o) :
    ReplyHistory img rs a o.store := by
  have ops : OpsKeep (ReplyHistory img rs a) img.code := fun op v m m' x step hist =>
    hist.mapLast fun _ prev => betweenOps _ _ op v m m' x step prev
  have last := Block.eval_store ops u.cursor.body u.cursor.scope _ h
  change TransferStore _ (u.cursor.finish _) at last
  rwa [out] at last

theorem replaySegment {img : Image KernelData} {K tid n t} {L : Lifting img K}
    {prior : List (KernelState × Decision)} {Q : List (KernelState × Decision) → Thread KernelData → Prop}
    (run : CallsSegment L tid (fun st d => [(st,d)]) Q n prior t)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α)
    {R : List α → Thread KernelData → Prop}
    (finish : ∀ rs u, Q (prior ++ rs) u → ReplyHistory img rs t.cursor.store u.cursor.store →
      R (acc ++ callsObserved obs (prior ++ rs)) u) :
    CallsSegment L tid obs R n (acc ++ callsObserved obs prior) t := by
  let k := t.cursor.store
  obtain ⟨I,advance,expired,start⟩ := run
  let J := fun n a (u : Thread KernelData) => ∃ rs, I n (prior ++ rs) u ∧
    a = acc ++ callsObserved obs (prior ++ rs) ∧ ReplyHistory img rs k u.cursor.store
  have ops rs : OpsKeep (ReplyHistory img rs k) img.code := fun op v m m' x step h =>
    h.mapLast fun _ prev => betweenOps _ _ op v m m' x step prev
  have timers rs : ExpiryKeeps (ReplyHistory img rs k) := fun _ _ _ _ _ _ hf ht hs h =>
    h.mapLast fun _ prev => betweenExpiry _ _ _ _ _ _ _ hf ht hs prev
  refine ⟨J, ?_, ?_, [], by simpa using start, by simp, BetweenReplies.refl _⟩
  · rintro n _ u ⟨rs, hi, rfl, kept⟩
    rcases advance n (prior ++ rs) u hi with stop | ⟨n', v, rfl, step, hv⟩ |
      ⟨n', raw, m, sym, F, site, cont, stk, P, rfl, stable, step, sc, hp, every, tail⟩
    · exact .inl (finish rs u stop kept)
    · exact .inr (.inl ⟨n', v, rfl, step, rs, hv, rfl, step_store (ops _) step kept⟩)
    · let P' := fun b => P b ∧ ReplyHistory img rs k b
      have forget {y regs b} (h : CallAt L tid raw F sym site cont stk P' y regs b) :
          CallAt L tid raw F sym site cont stk P y regs b := {h with ready := h.ready.1}
      refine .inr (.inr ⟨n', raw, m, sym, F, site, cont, stk, P', rfl, ?_, step, sc,
        ⟨hp, kept⟩, fun _ _ _ hc => every _ _ _ (forget hc), ?_⟩)
      · intro b file opened state deadline time hf ht hs h
        exact ⟨stable _ _ _ _ _ _ hf ht hs h.1, timers _ _ _ _ _ _ _ hf ht hs h.2⟩
      · intro y regs b ans z v hc hz hr
        have after : CallsTaskEntry v.cursor.store tid := by
          obtain ⟨_, _, _, _, _, _, _, store, _⟩ := (hc.agrees.reply hz).tasks tid (.user v) hr.position
          rw [store]
          rcases (every _ _ _ (forget hc)).every ans with rejected | ⟨z',v',next,_,only,_⟩
          · rw [hz] at rejected; cases rejected
          · rw [hz] at next
            cases next
            exact ⟨hr.current,only⟩
        exact ⟨rs ++ [(y.machine, .reply ans)], by simpa only [List.append_assoc] using tail _ _ _ _ _ _ (forget hc) hz hr,
          by simp [callsObserved, List.append_assoc], hc.ready.2.append (.resume (forget hc) hz hr after)⟩
  · rintro localImg n a u file opened state deadline time ⟨rs, hi, ha, kept⟩ hf ht hs
    exact ⟨rs, expired localImg _ _ _ _ _ _ _ _ hi hf ht hs, ha, timers _ _ _ _ _ _ _ hf ht hs kept⟩

theorem replayThenNext {img : Image KernelData} {K tid n b t} {L : Lifting img K}
    {prior : List (KernelState × Decision)} {Q : List (KernelState × Decision) → Thread KernelData → Prop}
    (run : CallsSegment L tid (fun st d => [(st,d)]) Q n prior t)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α)
    {R : List α → Thread KernelData → Prop}
    (next : ∀ rs u, Q (prior ++ rs) u → ReplyHistory img rs t.cursor.store u.cursor.store →
      CallsStep L tid obs R (CallsSegment L tid obs R) b (acc ++ callsObserved obs (prior ++ rs)) u) :
    CallsSegment L tid obs R (n+b) (acc ++ callsObserved obs prior) t := by
  let end_ := fun a (u : Thread KernelData) => ∃ rs, Q (prior ++ rs) u ∧
    ReplyHistory img rs t.cursor.store u.cursor.store ∧ a = acc ++ callsObserved obs (prior ++ rs)
  apply (replaySegment (R := end_) run obs acc fun rs u stop hist => ⟨rs,stop,hist,rfl⟩).thenNext
  rintro a u ⟨rs,stop,hist,rfl⟩
  exact next rs u stop hist

private theorem withReturnHistory {img : Image KernelData} {f : Sym} {S : CallsSpec}
    (contract : SatisfiesCalls img f S) (result : S.Ctx → KernelData → Prop)
    (finish : ∀ c args k o rs, S.pre c args k → S.post c o rs →
      ReplyHistory img rs k o.store → result c o.store) :
    SatisfiesCalls img f (S.withReturnStore result) := by
  intro limit
  obtain ⟨N, budget⟩ := contract limit
  refine ⟨N, ?_⟩
  intro c args k size pre stack
  obtain ⟨t, ht, play⟩ := budget c args k size pre stack
  refine ⟨t, ht, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let record := fun (s : KernelState) (d : Decision) => [(s,d)]
  rw [← List.append_nil acc]
  apply replaySegment (play K L tid taskEntry.current taskEntry.alone _ record []) obs acc
  rintro rs u (⟨F,o,logs,hf,last,hs,hout,post,eq⟩ | ⟨exit,logs,post,eq⟩) history
  · obtain rfl : rs = logs := by simpa [record,callsObserved] using eq
    have finalStore := history.returned hout
    rw [Thread.enterFn_store ht] at finalStore
    exact .inl ⟨F,o,rs,hf,last,hs,hout,⟨post,finish _ _ _ _ _ pre post finalStore⟩,by simp⟩
  · obtain rfl : rs = logs := by simpa [record,callsObserved] using eq
    exact .inr ⟨exit,rs,post,by simp⟩

private theorem readyAtEntry {c s code args m} (ok : InitLibcOk s code c)
    (atTls : c.AtInitTls s args m) : CallsReady c.mem := by
  obtain ⟨b, frame, times⟩ := atTls.kept
  obtain ⟨space, backing, _⟩ := TimersExpired.memory times
  have loads := memLoad_of_memory space.symm backing.symm
  have prior : c.AtInitTls s args b := ⟨atTls.rsp, atTls.rdi, atTls.df, atTls.saved,
    ⟨atTls.ret.1, atTls.ret.2.of_space (congrArg (fun sp => sp.getD {}) space.symm)⟩,
    (by rw [loads]; exact atTls.retLow), fun i hi => (loads _ _).trans (atTls.aux i hi),
    atTls.globals.carry fun p _ => loads p 64, frame.afterTimers,
    (congrArg BackingStore.nextPage backing.symm).trans atTls.nextPage⟩
  have ready := (ok.tls args b prior).1.ready
  obtain ⟨_, rfl⟩ := frame.1
  exact ⟨ready.quiet, ⟨ready.kvm.files, ready.kvm.vms⟩, ready.noHandler⟩

private theorem carryPath {k dst : KernelData} {addr : BitVec 64} {w : List Range}
    (path : CStringAt k addr devNullPath) (space : Memory.space dst = Memory.space k)
    (loads : ∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit →
      (∀ r ∈ w, Apart k a 8 r.1 r.2) → memLoad dst a 64 = memLoad k a 64)
    (apart : ∀ r ∈ w, Apart k addr (devNullPath.length + 1) r.1 r.2) :
    CStringAt dst addr devNullPath := by
  have low : addr.toNat + 10 ≤ Memory.userLimit := path.1.1
  have byte (i : Nat) (hi : i ≤ 9) :
      memLoad dst (addr + BitVec.ofNat 64 i) 8 = memLoad k (addr + BitVec.ofNat 64 i) 8 := by
    let j := min i 2
    let d := i-j
    have bound := toNat_add_ofNat low (i := j) (by dsimp [j]; omega)
    have hj : j ≤ 2 := Nat.min_le_right ..
    have fits : 8*d+8 ≤ 64 := by dsimp [d,j]; omega
    have addrEq : addr+BitVec.ofNat 64 j+BitVec.ofNat 64 d = addr+BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show j + d = i by dsimp [d,j]; omega]
    have h := congrArg (fun x : BitVec 64 => x.extractLsb' (8*d) 8)
      (loads (addr + BitVec.ofNat 64 j) (by omega) fun r hr =>
        ((apart r hr).symm.sub low (by omega) (by change _ ≤ addr.toNat + 10; omega)).symm)
    simpa only [extractLsb'_memLoad _ _ _ _ (by omega : 8*d%8=0) (by decide : 8%8=0) fits,
      show 8*d/8=d by omega,addrEq] using h
  exact ⟨⟨path.1.1,path.1.2.of_space space⟩,fun i hi => ⟨(path.2.1 i hi).1,
    (byte i (by change i < 9 at hi; omega)).trans (path.2.1 i hi).2⟩,(byte 9 (by decide)).trans path.2.2⟩

private theorem tlsTrace {s cm c o rs} (post : (initTlsSpec s cm).post c o rs) :
    (∃ tid, c.mem.current = some tid ∧ CallsKeptApart c.mem o.store tid
       (fun task => {task with clearChildTid := s.threadListLock}) (c.writes s)) ∧
    ∃ fs tid, rs = [(fs, .reply []), (tid, .reply [])] ∧
      MadeCall fs ArchPrctl.number (fun a => a.arg1 = 0x1002 ∧ a.arg2 = c.td s) ∧
      MadeCall tid SetTidAddress.number (fun a => a.arg1 = s.threadListLock) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨tid,current,frame,_⟩,log⟩ := post
  exact ⟨⟨tid,current,frame⟩,log⟩

private theorem afterCallPath {c s code args m o rs k t}
    (ready : SecureStartReady s c) (atTls : c.AtInitTls s args m)
    (tls : (initTlsSpec s.tls code).post ⟨args,m,c.phdrs⟩ o rs)
    (poll : CallsKeptApart o.store k t id [(c.frame - 8,8), (c.frame,24)]) :
    CStringAt k s.devNull devNullPath := by
  obtain ⟨_,_,frame⟩ := (tlsTrace tls).1
  have view₁ := atTls.kept.bytes.1
  have view₂ := CallsKeptApart.space frame (fun _ => rfl)
  have view₃ := CallsKeptApart.space poll (fun _ => rfl)
  have path₁ := carryPath ready.devNull view₁ atTls.kept.bytes.2 fun r hr =>
    ready.pathApart r (List.mem_append_left _ hr)
  have path₂ := carryPath path₁ view₂ frame.2 fun r hr =>
    (ready.pathApartTls args m atTls r hr).of_space view₁
  apply carryPath path₂ view₃ poll.2
  intro r hr
  apply Apart.of_space (view₂.trans view₁)
  apply ready.pathApart
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact List.mem_append_left _ (.head _)
  · exact List.mem_append_right _ (.head _)

private theorem timersTrans {a b c} (h : TimersExpired a b) (j : TimersExpired b c) :
    TimersExpired a c := by
  induction h with
  | refl => exact j
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih j)

private theorem timersOver {a b : KernelData} (h : TimersExpired a b) (d : KernelData) :
    TimersExpired {a with tasks := d.tasks, backing := d.backing}
      {b with tasks := d.tasks, backing := d.backing} :=
  h.mapKernel (fun k => {k with tasks := d.tasks, backing := d.backing}) (fun _ => rfl)
    (fun _ _ _ _ tm => ⟨tm,rfl⟩)

private theorem pollKernel {c s args m o rs k t code}
    (ok : InitLibcOk s code c) (ready : SecureStartReady s c) (atTls : c.AtInitTls s args m)
    (post : (initTlsSpec s.tls code).post ⟨args,m,c.phdrs⟩ o rs)
    (poll : CallsKeptApart o.store k t id [(c.frame - 8,8), (c.frame,24)])
    (cursor : k.backing.nextPage = c.mem.backing.nextPage) (files : InitLibcCall.SecureFilesKept c.mem k) :
    CallsReady k ∧ SecureOpenAt s k ∧ SecurePollAt c k := by
  have path := afterCallPath ready atTls post poll
  obtain ⟨b, fb, tb⟩ := atTls.kept
  obtain ⟨bk, eb⟩ := fb.1
  obtain ⟨sp₁, _, cur₁, tasks₁⟩ := TimersExpired.memory tb
  rw [eb] at sp₁ cur₁ tasks₁
  obtain ⟨tid,cur,frame⟩ := (tlsTrace post).1
  have origCur : c.mem.current = some tid := cur₁.symm.trans cur
  obtain ⟨solo,old,proc,sel,alone,_,_⟩ := ready.alone
  have same : solo = tid := Option.some.inj (sel.symm.trans origCur)
  subst solo
  obtain ⟨⟨task₁,p₁,m₁,ft₁,ht₁,eq₁⟩,_⟩ := frame
  change m.task? tid = some task₁ at ft₁
  have found₁ := (congrArg (fun tbl => tbl.get? tid) tasks₁).symm.trans ft₁
  obtain rfl := Option.some.inj (alone.found.symm.trans found₁)
  let newTask := {old with clearChildTid := s.tls.threadListLock, phase := p₁}
  have tasks₂ : o.store.tasks = (c.mem.setTask tid newTask).tasks := by
    rw [eq₁, (TimersExpired.memory ht₁).2.2.2]
    exact congrArg (fun tbl : Std.TreeMap Tid Task => tbl.insert tid newTask) tasks₁
  obtain ⟨⟨task₂,p₂,m₂,ft₂,ht₂,eq₂⟩,_⟩ := poll
  have found₂ : (c.mem.setTask tid newTask).task? t = some task₂ :=
    (congrArg (fun tbl => tbl.get? t) tasks₂).symm.trans ft₂
  have same : t = tid := eq_of_task?_alone (toList_setTask_alone alone.alone) found₂
  subst t
  rw [task?_setTask, ite_eq_left rfl] at found₂
  obtain rfl := Option.some.inj found₂
  let finalTask := {newTask with phase := p₂}
  let start := c.mem.setTask tid finalTask
  have tasks₃ : k.tasks = start.tasks := by
    rw [eq₂, (TimersExpired.memory ht₂).2.2.2]
    calc
      _ = ((c.mem.setTask tid newTask).setTask tid finalTask).tasks := ?_
      _ = start.tasks := congrArg KernelData.tasks (setTask_setTask_of_present alone.found newTask finalTask)
    change o.store.tasks.insert tid finalTask = _
    rw [tasks₂] <;> rfl
  have hist : TimersExpired start {k with tasks := start.tasks, backing := start.backing} := by
    have h₁ := timersOver tb start
    have h₂ := timersOver ht₁ start
    have h₃ := timersOver ht₂ start
    rw [eb] at h₁
    rw [eq₁] at h₃
    rw [eq₂]
    exact timersTrans h₁ (timersTrans h₂ h₃)
  apply secureKernel_of_history ready (readyAtEntry ok atTls) path origCur cursor _ _ files
  · refine ⟨old, p₂, _, alone.found, hist, ?_⟩
    change k = {k with tasks := start.tasks}
    rw [← tasks₃]
  · have space := (TimersExpired.memory hist).1
    have origin := currentSpace_setTask c.mem tid old finalTask origCur alone.found rfl
    rw [← tasks₃] at space
    exact space.trans origin

private theorem BetweenReplies.ready {a b} (h : BetweenReplies a b) (ready : CallsReady a) :
    CallsReady b := by
  obtain ⟨m, tm, eq⟩ := h.timers
  have moved := CallsReady.expiryKeeps.along tm ready
  rw [eq]
  exact ⟨moved.quiet, ⟨moved.kvm.files, moved.kvm.vms⟩, moved.noHandler⟩

private theorem ObservedReply.tls {img r k m} (step : ObservedReply img r k m)
    (record : tlsReply r) (ready : CallsReady k) : CallsReady m ∧ UnmappedKept k m := by
  cases step with
  | resume call hz hr _ =>
    have cur := call.phase.current.symm.trans call.pending.current
    obtain ⟨rdy,space,back⟩ := tlsReply_store call.agrees call.pending (ready.phase call.phase) record hz hr
    refine ⟨rdy,(UnmappedKept.phaseChanged call.phase cur).trans ?_⟩
    exact ⟨congrArg (fun sp => sp.getD {}) space,congrArg BackingStore.nextPage back,
      fun page off _ _ => congrArg (fun b : BackingStore => b.read page off) back⟩

theorem ReplyHistory.tls {img rs a b} (steps : ReplyHistory img rs a b)
    (ready : CallsReady a) (onlyTls : ∀ r ∈ rs, tlsReply r) : UnmappedKept a b := by
  induction rs generalizing a with
  | nil => exact steps.frame
  | cons r rs ih =>
    obtain ⟨k,m,before,reply,rest⟩ := steps
    obtain ⟨ready',frame⟩ := reply.tls (onlyTls r (.head _)) (before.ready ready)
    exact (before.frame.trans frame).trans (ih rest ready' fun q hq => onlyTls q (.tail _ hq))

private theorem ObservedReply.returned {img r k m n P v dst} (step : ObservedReply img r k m)
    (ret : CallReplied r.1 r.2 n P v dst) (quiet : CurrentQuiet r.1.external)
    (current : dst.current = r.1.external.current) (tasks : dst.tasks = r.1.external.tasks) :
    ∃ tid, dst.current = some tid ∧ PhaseChanged dst m tid := by
  cases step with
  | @resume K L tid args F sym site cont stack pred y regs k ans z u call hz hr _ =>
    obtain ⟨a, _, made, answers, eq, run⟩ := ret
    obtain rfl := Decision.reply.inj eq
    obtain ⟨task,e,found,ph,_,_,_⟩ := call.pending.entry
    obtain ⟨num,rfl⟩ := madeCall_entry call.pending.current found ph made
    have cur := current.trans call.pending.current
    have found' : dst.task? tid = some task := (congrArg (fun tbl => tbl.get? tid) tasks).trans found
    rw [← num] at run
    have q := quiet.task call.pending.current found
    have restart := engine_reply_restart call.pending.current found ph q.filters run rfl
      (step_next hz).1
    have next := engine_reply_returns y.machine tid task task e e ans _ v call.pending.current found ph
      q.filters run rfl restart cur found' ph q.signals q.notify (q.noRseq.of_tasks tasks).areasKept
    have agrees := call.agrees.reply hz
    obtain ⟨_,_,_,_,_,_,_,store,_⟩ := agrees.tasks tid (.user u) hr.position
    have same := (step_next hz).1.symm.trans next
    injection same with machine
    rw [store, machine]
    exact ⟨tid,cur,task,.user,found',by simp [Task.heldWait,ph],rfl,rfl⟩

private theorem ObservedReply.pendingPhase {img r k m} (h : ObservedReply img r k m) :
    ∃ tid, k.current = some tid ∧ PhaseChanged k r.1.external tid := by
  cases h with
  | resume call _ _ _ => exact ⟨_,call.phase.current.symm.trans call.pending.current,call.phase⟩

private theorem pathMemory {a b : KernelData} {addr}
    (path : CStringAt a addr devNullPath) (space : b.currentSpace? = a.currentSpace?)
    (back : b.backing = a.backing) : CStringAt b addr devNullPath :=
  carryPath (w := []) path (congrArg (fun x => x.getD {}) space)
    (fun p _ _ => memLoad_of_memory space back p 64) (by simp)

private theorem BetweenReplies.openAt {s : InitLibcSyms} {a b} (h : BetweenReplies a b)
    (opened : SecureOpenAt s a) (start : CStringAt a s.devNull devNullPath)
    (finish : CStringAt b s.devNull devNullPath) : SecureOpenAt s b := by
  obtain ⟨m, times, eq⟩ := h.timers
  obtain ⟨space,back,_,_⟩ := TimersExpired.memory times
  have cursor := h.frame.2.1.trans (congrArg BackingStore.nextPage back).symm
  have ready := (SecureOpenAt.expiryKeeps s).along times opened
  exact eq ▸ ready.withBacking cursor (pathMemory start space back) (eq ▸ finish)

private theorem BetweenReplies.quiet {a b} (h : BetweenReplies a b) (quiet : CurrentQuiet a) :
    CurrentQuiet b := by
  obtain ⟨m,times,eq⟩ := h.timers
  rw [eq]
  have stable : ExpiryKeeps CurrentQuiet := fun _ _ _ _ _ _ _ _ _ q => q
  have moved : CurrentQuiet m := stable.along times quiet
  exact moved

private theorem openTrace {img : Image KernelData} {s : InitLibcSyms}
    {rs src dst prev last tid} (hist : ReplyHistory img rs src dst)
    (log : InitLibcCall.SecureOpens s prev rs last) (phase : PhaseChanged prev src tid)
    (current : prev.current = some tid) (path : CStringAt prev s.devNull devNullPath)
    (opened : SecureOpenAt s prev) (quiet : CurrentQuiet prev) : UnmappedKept prev dst := by
  induction rs generalizing src prev tid with
  | nil => exact (UnmappedKept.phaseChanged phase current).trans hist.frame
  | cons r rs ih =>
    obtain ⟨k,m,gap,reply,tail⟩ := hist
    obtain ⟨_,_,_,v,b,_,_,_,_,ret,_,_,_,_,⟨t,keep⟩,rest⟩ := log
    obtain ⟨t',curK,pending⟩ := reply.pendingPhase
    obtain ⟨sp₀,bk₀⟩ := PhaseChanged.memory phase current
    obtain ⟨sp₁,bk₁⟩ := PhaseChanged.memory pending curK
    have atR := carryPath path (CallsKeptApart.space keep (fun _ => rfl)) keep.2 (by simp)
    have atK := pathMemory atR sp₁.symm bk₁.symm
    have canOpen := (gap.openAt (opened.phase current phase) (pathMemory path sp₀ bk₀) atK).phase curK pending
    have q := pending.currentQuiet (gap.quiet (phase.currentQuiet quiet))
    have effect := canOpen.returned ret
    have same : b.tasks = r.1.external.tasks ∧ b.current = r.1.external.current ∧
        b.currentSpace? = r.1.external.currentSpace? ∧ b.backing = r.1.external.backing := by
      cases effect with
      | error _ _ eq => subst b; exact ⟨rfl,rfl,rfl,rfl⟩
      | installed _ _ _ _ _ _ _ _ _ _ _ eq => subst b; exact ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨t'',curB,ph⟩ := reply.returned ret q same.2.1 same.1
    have view : UnmappedKept r.1.external b := ⟨congrArg (fun sp => sp.getD {}) same.2.2.1,
      congrArg BackingStore.nextPage same.2.2.2, fun page off _ _ =>
      congrArg (fun bs : BackingStore => bs.read page off) same.2.2.2⟩
    have qb : CurrentQuiet b := q.of_tasks same.2.1 same.1
    exact (UnmappedKept.phaseChanged phase current).trans (gap.frame.trans
      ((UnmappedKept.phaseChanged pending curK).trans (view.trans
        (ih tail rest ph curB (pathMemory atR same.2.2.1 same.2.2.2) (canOpen.afterReply effect) qb))))

theorem ReplyHistory.secure {img : Image KernelData} {c s src out r opens}
    (history : ReplyHistory img (r :: opens) src out)
    (done_ : c.SecureDone s (r :: opens) (some out))
    (low : c.frame.toNat + 24 ≤ Memory.userLimit)
    (kernel : UnmappedKept src r.1.external → InitLibcCall.SecureFilesKept c.mem r.1.external →
      CallsReady r.1.external ∧ SecureOpenAt s r.1.external ∧ SecurePollAt c r.1.external ∧
      CStringAt r.1.external s.devNull devNullPath ∧
      Apart r.1.external s.devNull (devNullPath.length+1) c.frame 24) :
    UnmappedKept src out := by
  obtain ⟨k,after,gap,reply,rest⟩ := history
  obtain ⟨_,value,dst,_,e,ret,_,_,last,logs,_,_,input,files⟩ := done_
  cases e
  obtain ⟨tid,current,phase⟩ := reply.pendingPhase
  have frame := gap.frame.trans (UnmappedKept.phaseChanged phase current)
  obtain ⟨calls,opened,pollAt,path,apart⟩ := kernel frame files
  obtain ⟨a,arguments,_,ans,_,execute⟩ := id ret
  obtain ⟨sp,lim,rd,h⟩ := pollAt.ready arguments input calls.kvm.allKvmReferenced
  obtain ⟨_, refused⟩ | ⟨v,b,outcome,success⟩ := poll_every r.1.external a ans h
  · rw [execute] at refused; cases refused
  rw [execute] at success
  cases success
  have cnt : (a.arg2.setWidth 32).toNat = 3 := by rw [arguments.2.1]; rfl
  rw [arguments.1, cnt] at outcome
  have len : 8 * ((pollEntryList stdPollBytes 3).map rd).length = 24 := by
    rw [List.length_map]; decide +kernel
  obtain ⟨bk,eq⟩ := outcome.backing
  have spEq : dst.currentSpace? = r.1.external.currentSpace? := eq ▸ rfl
  have preserved : LoadsKept r.1.external r.1.external dst [(c.frame,24)] := by
    intro p n bound apart
    exact outcome.memLoad_apart h.spaceFound (len ▸ low) bound (len ▸ apart _ (.head _))
  have path' := pathAfterPfd spEq preserved path
    apart
  have open' : SecureOpenAt s dst := by
    rw [eq] at path' ⊢
    exact opened.withBacking (by simpa only [eq] using outcome.nextPage) path path'
  obtain ⟨t',cur,ph⟩ := reply.returned ret calls.quiet (eq ▸ rfl) (eq ▸ rfl)
  have quiet : CurrentQuiet dst := by rw [eq]; exact calls.quiet
  exact (frame.trans (.of_pollOutcome h.spaceFound outcome)).trans
    (openTrace rest logs ph cur path' open' quiet)

theorem ReplyHistory.startupReturn {img : Image KernelData} {c : InitLibcCall} {s src prior rs P} {o : Output Value KernelData Reg.count}
    (h : ReplyHistory img rs src o.store) (post : c.Returned s P o (prior ++ rs))
    (pin : ∀ tc out log, P tc out log → out.store = src ∧ log = prior)
    (low : c.frame.toNat + 24 ≤ Memory.userLimit)
    (kernel : LibcSecure c.aux → ∀ (r : KernelState × Decision) t,
      CallsKeptApart src r.1.external t id [(c.frame - 8,8),(c.frame,24)] →
      r.1.external.backing.nextPage = src.backing.nextPage →
      InitLibcCall.SecureFilesKept c.mem r.1.external →
      CallsReady r.1.external ∧ SecureOpenAt s r.1.external ∧ SecurePollAt c r.1.external ∧
      CStringAt r.1.external s.devNull devNullPath ∧
      Apart r.1.external s.devNull (devNullPath.length+1) c.frame 24) :
    UnmappedKept src o.store := by
  obtain ⟨_,_,_,_,_,args,m,out,log,_,hit,_,branch⟩ := post
  obtain ⟨store,rfl⟩ := pin _ _ _ hit
  rcases branch with ⟨_,eq,_⟩ | ⟨secure,_,_,_,replies,eq,poll,done_⟩
  · have empty : rs = [] := List.append_cancel_left (eq.trans (List.append_nil _).symm)
    subst rs
    exact h.frame
  · obtain rfl := List.append_cancel_left eq
    obtain ⟨r,opens,t,rfl,frame⟩ := poll
    rw [store] at frame
    exact h.secure done_ low (fun pre => kernel secure r t frame pre.2.1)

private theorem pollTrace {img : Image KernelData} {c s code args m o rs₁ src out r opens t}
    (ok : InitLibcOk s code c) (ready : SecureStartReady s c) (atTls : c.AtInitTls s args m)
    (tls : (initTlsSpec s.tls code).post ⟨args,m,c.phdrs⟩ o rs₁)
    (poll : CallsKeptApart o.store r.1.external t id [(c.frame - 8,8), (c.frame,24)])
    (done_ : c.SecureDone s (r :: opens) (some out))
    (before : UnmappedKept c.mem src) (history : ReplyHistory img (r :: opens) src out) :
    UnmappedKept c.mem out := by
  apply before.trans (history.secure done_ _ _)
  · exact (ok.written _ (List.mem_append_right _ (.head _))).1.1
  · intro after files
    have frame := before.trans after
    obtain ⟨calls,opened,pollAt⟩ := pollKernel ok ready atTls tls poll frame.2.1 files
    exact ⟨calls,opened,pollAt,afterCallPath ready atTls tls poll,
      (ready.pathApart _ (List.mem_append_right _ (.head _))).of_space frame.1⟩

end InitLibc

theorem initLibc_unmapped {img : Image KernelData} {s : InitLibcSyms} {R : InitLibcCall → KernelData → Prop}
    (h : SatisfiesCalls img "__init_libc" ((initLibcSpec img s).withReturnStore R)) :
    SatisfiesCalls img "__init_libc" (((initLibcSpec img s).withReturnStore R).withReturnStore
      fun c k => UnmappedKept c.mem k) := by
  apply InitLibc.withReturnHistory h
  rintro c args k out rs ⟨_,rfl,ok⟩ ⟨post,_⟩ history
  obtain ⟨_,_,_,_,_,args',m',o,ts,atTls,tls,_,branch⟩ := post
  have ready := InitLibc.readyAtEntry ok atTls
  obtain ⟨_,fs,tid,log,mkFS,mkTid⟩ := InitLibc.tlsTrace tls
  have first : tlsReply (fs,.reply []) := by
    obtain ⟨t,ref,found,nr,option,_⟩ := mkFS
    exact ⟨rfl,.inl ⟨t,ref,found,nr,option⟩⟩
  have second : tlsReply (tid,.reply []) := by
    obtain ⟨t,ref,found,nr,_⟩ := mkTid
    exact ⟨rfl,.inr ⟨t,ref,found,nr,trivial⟩⟩
  have suffix {tail} (steps : InitLibc.ReplyHistory img ((fs,.reply []) :: (tid,.reply []) :: tail) c.mem out.store) :
      ∃ mid, UnmappedKept c.mem mid ∧ InitLibc.ReplyHistory img tail mid out.store := by
    obtain ⟨k₀,k₁,before,step,k₂,k₃,between,next,rest⟩ := steps
    obtain ⟨r₁,f₁⟩ := step.tls first (before.ready ready)
    obtain ⟨_,f₂⟩ := next.tls second (between.ready r₁)
    exact ⟨k₃,((before.frame.trans f₁).trans between.frame).trans f₂,rest⟩
  rcases branch with ⟨_,rfl,_⟩ | ⟨secure,_,_,_,rs₂,rfl,pollFrom,done_⟩
  · rw [log] at history
    obtain ⟨_,frame,last⟩ := suffix history
    exact frame.trans last.frame
  · obtain ⟨r,opens,t,rfl,frame⟩ := pollFrom
    rw [log] at history
    obtain ⟨_,before,actual⟩ := suffix history
    exact InitLibc.pollTrace ok (ok.secure secure) atTls tls frame done_ before actual

end LinuxUserProofs.Musl
