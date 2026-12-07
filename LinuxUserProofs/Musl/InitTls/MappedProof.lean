import LinuxUserProofs.Musl.InitTls.Proof
import LinuxUserProofs.Musl.WrapperCompose

namespace LinuxUserProofs.Musl.InitTls
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open Generated.Fn.__init_tls

private theorem runPrefix_stepsLocal {img : Image KernelData} (G : Image.Instrs engineMachine img)
    {tid x th last n} (ha : Agrees G.lifting x) (hr : Running x tid th)
    (only : OnlyTask x.machine tid) (hz : NoExternalZombie x.machine.external)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code th.cursor.body)
    (steps : StepsN img n th last) :
    RunPrefix G tid (fun y => ∃ k, (k = last.cursor.store ∨ ExpiryLocal img.code last.cursor.body) ∧ TimersExpired last.cursor.store k ∧ Running y tid (last.withStore k)) n x := by
  let I := fun r (y : State img) => Agrees G.lifting y ∧ OnlyTask y.machine tid ∧
    NoExternalZombie y.machine.external ∧ ∃ u k, Running y tid u ∧
      (ExpiryLocalImage img → ExpiryLocal img.code u.cursor.body) ∧ (k = last.cursor.store ∨ ExpiryLocal img.code last.cursor.body) ∧ TimersExpired last.cursor.store k ∧
      StepsN img r u (last.withStore k)
  have init : I n x := ⟨ha,only,hz,th,last.cursor.store,hr,locality,.inl rfl,.refl _,by rwa [Thread.withStore_eq_self (t := last) rfl]⟩
  refine ⟨I,init,fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩,?_,?_,?_,?_⟩
  · rintro y ⟨_,_,_,u,k,run,_,hlocal,times,path⟩
    cases path; exact ⟨k,hlocal,times,run⟩
  · rintro r y ⟨ag,one,zombies,u,k,run,loc,hlocal,times,path⟩ inputs
    cases path with
    | @succ _ _ mid _ hs rest =>
      obtain ⟨z,moved,run',ag'⟩ := G.run_step hs ag run inputs
      have one' : OnlyTask z.machine tid := by
        rcases ag.lone_running G run one hs (.run inputs) with
          h | ⟨eq,_⟩ | ⟨_,_,eq,vm,_,_,one',_⟩ | ⟨_,_,eq,_⟩ | ⟨_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,eq,_⟩
        · rw [h] at moved; cases moved
        · cases eq
        · cases eq; rw [vm] at moved; cases moved; exact one'
        · cases eq
        · cases eq
        · cases eq
        · cases eq
      refine ⟨z,moved,⟨ag',one',zombies.run G ag run one hs moved,mid,k,run',?_,hlocal,times,rest⟩,
        ag.lone_running_armedCount G run one hs (by trivial) moved⟩
      exact fun h => (thread_step_expiredKernel h (loc h) hs 0 {} ⟨.monotonic,0⟩ default).2.1
  · rintro r y ⟨ag,one,zombies,u,k,run,_,_,_,path⟩ d hd other
    cases path with
    | succ hs _ =>
      rcases ag.lone_running G run one hs d with
        h | h | ⟨i,_,eq,_⟩ | ⟨_,_,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,rfl,_⟩
      · exact .inl h
      · exact .inr h
      · exact (other i eq).elim
      · exact hd.elim
      · exact .inl (step_reject.mpr (engine_reap_noExternalZombie pid zombies))
      · exact hd.elim
      · exact hd.elim
  · rintro loc r y ⟨ag,one,zombies,u,k,run,uloc,_,times,path⟩ file opened state dl tm found timer armed
    have ⟨task,ht,huser⟩ := run.user
    have store := ((ag.tasks tid _ run.position).user ht huser).2.2.2.2.2
    have shifted := stepsN_expiredKernel loc (uloc loc) path file state dl tm
    have endStore : k.openFiles = y.machine.external.openFiles := by
      have eq := congrArg KernelData.openFiles shifted.2.2
      change k.openFiles = u.cursor.store.openFiles at eq
      rw [eq,store]
    refine ⟨ag.expired file state dl tm,one,zombies.expiredKernel file state dl tm,
      _,_,run.expired file state dl tm,uloc,.inr shifted.2.1,times.appendExpiry tm (by rw [endStore]; exact found) timer armed,?_⟩
    have moved : StepsN img r (u.withStore (expiredKernel u.cursor.store file state dl tm))
        (last.withStore (expiredKernel k file state dl tm)) := shifted.1
    exact store ▸ moved

theorem runPrefix_steps {img : Image KernelData} (G : Image.Instrs engineMachine img)
    {tid x th last n} (ha : Agrees G.lifting x) (hr : Running x tid th)
    (only : OnlyTask x.machine tid) (hz : NoExternalZombie x.machine.external)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code th.cursor.body)
    (steps : StepsN img n th last) :
    RunPrefix G tid (fun y => ∃ k, TimersExpired last.cursor.store k ∧ Running y tid (last.withStore k)) n x := by
  obtain ⟨I,h,c,q,m,o,e⟩ := runPrefix_stepsLocal G ha hr only hz locality steps
  refine ⟨I,h,c,?_,m,o,e⟩
  intro y hy
  obtain ⟨k,_,times,r⟩ := q y hy
  exact ⟨k,times,r⟩

theorem runPrefix_then {img : Image KernelData} {G : Image.Instrs engineMachine img} {tid} {P Q : State img → Prop} {n b x}
    (first : RunPrefix G tid P n x)
    (next : ∀ y, Agrees G.lifting y → OnlyTask y.machine tid → NoExternalZombie y.machine.external →
      P y → RunPrefix G tid Q b y) : RunPrefix G tid Q (n+b) x := by
  obtain ⟨I,initial,consistent,done,runs,other,expiry⟩ := first
  let J := fun r y => (∃ k, r = k+b ∧ I k y) ∨ RunPrefix G tid Q r y
  have tail {y} (h : I 0 y) := next y (consistent _ _ h).1 (consistent _ _ h).2.1 (consistent _ _ h).2.2 (done _ h)
  refine ⟨J,.inl ⟨n,rfl,initial⟩,?_,?_,?_,?_,?_⟩
  · rintro _ y (⟨k,_,h⟩ | ⟨_,h,hc,_⟩)
    · exact consistent k y h
    · exact hc _ _ h
  · rintro y (⟨k,eq,h⟩ | ⟨_,h,_,hq,_⟩)
    · obtain rfl : k = 0 := by omega
      obtain rfl : b = 0 := by omega
      obtain ⟨_,h,_,hq,_⟩ := tail h; exact hq _ h
    · exact hq _ h
  · intro r y hy inputs
    have advance (p : RunPrefix G tid Q (r+1) y) : ∃ z,
        (linuxUserVM img G.knows).step y (.run inputs) = .next z [] ∧ J r z ∧
          armedCount z.machine.external ≤ armedCount y.machine.external := by
      obtain ⟨T,ht,c,q,m,o,e⟩ := p
      obtain ⟨z,h,ht',count⟩ := m r y ht inputs
      exact ⟨z,h,.inr ⟨T,ht',c,q,m,o,e⟩,count⟩
    rcases hy with ⟨k,eq,h⟩ | p
    · cases k with
      | zero => exact advance (by simpa only [eq,Nat.zero_add] using tail h)
      | succ k =>
        obtain ⟨z,vm,rem,count⟩ := runs k y h inputs
        exact ⟨z,vm,.inl ⟨k,by omega,rem⟩,count⟩
    · exact advance p
  · intro r y hy d hd nr
    have check (p : RunPrefix G tid Q (r+1) y) := p.choose_spec.2.2.2.2.1 r y p.choose_spec.1 d hd nr
    rcases hy with ⟨k,eq,h⟩ | p
    · cases k with
      | zero => exact check (by simpa only [eq,Nat.zero_add] using tail h)
      | succ k => exact other k y h d hd nr
    · exact check p
  · rintro localImage r y (⟨k,rfl,h⟩ | ⟨T,ht,c,q,m,o,e⟩) f op st dl tm found target armed
    · exact .inl ⟨k,rfl,expiry localImage k y h f op st dl tm found target armed⟩
    · exact .inr ⟨T,e localImage _ y ht f op st dl tm found target armed,c,q,m,o,e⟩

private abbrev tlsAt (b : Nat) (body : Body KernelData) (v : Values Value Reg.count)
    (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__init_tls",b,0,⟨v,body,m⟩,stack⟩

theorem mmapSite {img : Image KernelData} {π}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩) : SysCall img "__init_tls" (ir π) 19 20 := by
  refine ⟨Image.func_of_entry entry,⟨rfl,_,rfl,rfl⟩,_,Image.blockAddr_of_entry entry 19,?_⟩
  rw [Image.blockAddr_of_entry entry 20]
  change some (π.base+0x156) = some ((π.base+0x154)+2)
  rw [BitVec.add_assoc]; rfl

private abbrev mmapSaved : List (Fin Reg.count) := [3,4,5,12,13,14,15,22,39,50,51,53]

theorem mmapSetup {img : Image KernelData} {π} (hf : img.func "__init_tls" = some (ir π))
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData)) :
    ∃ w raw, StepsN img 6 (tlsAt 18 (b18 π) v m stack) (tlsAt 19 (b19 π) w m stack) ∧
      (∀ k, (tlsAt 19 (b19 π) w k stack).step img = .kernel raw k (.block "__init_tls" 19 20 stack)) ∧
      callNumber raw = Syscalls.Memory.Mmap.number ∧ callArguments raw = tlsMmapArgs (v[6].get 64) ∧
      RegistersPreserved mmapSaved v raw := by
  obtain ⟨w,move,number,hArguments,keep⟩ : ∃ w,
      (tlsAt 18 (b18 π) v m stack).blockStep img = .next (tlsAt 19 (b19 π) w m stack) ∧
      callNumber w = Syscalls.Memory.Mmap.number ∧ callArguments w = tlsMmapArgs (v[6].get 64) ∧
      RegistersPreserved mmapSaved v w := by
    refine ⟨?_,?step,?_,?_,?_⟩
    case step =>
      rw [Thread.blockStep_enter hf,b18_eval,Thread.transfer_jump_local,Thread.enter_of_blocks hf (body := b19 π) rfl]
      rfl
    · change ((9 : BitVec 64) &&& 0xffffffff) = 9; decide +kernel
    · rfl
    · unfold mmapSaved
      program_keep <;> subst_vars <;> rfl
  refine ⟨w,?_,StepsN.of_blockStep (F := ir π) hf move,?step,?num,?arguments,?keep⟩
  case step =>
    intro k
    rw [Thread.step_last (t := tlsAt 19 (b19 π) w k stack) hf (by change ¬1 < 1; decide)]
    change Thread.transfer img _ _ _ ((b19 π).eval _ w k) = _
    rw [b19_eval]; rfl
  case num => exact number
  case arguments => exact hArguments
  case keep =>
    apply keep.trans
    unfold mmapSaved
    program_keep <;> subst_vars <;> rfl

theorem runPrefix_call {img : Image KernelData} (G : Image.Instrs engineMachine img)
    {tid x f F site cont stack args} {th : Thread KernelData} (sys : SysCall img f F site cont)
    (ha : Agrees G.lifting x) (one : OnlyTask x.machine tid) (hz : NoExternalZombie x.machine.external)
    {P : KernelData → Prop} (keep : ExpiryKeeps P)
    {k} (pk : P k) (hr : Running x tid (th.withStore k))
    (enter : ∀ k', (th.withStore k').step img = .kernel args k' (.block f site cont stack)) :
    RunPrefix G tid (fun y => ∃ regs k', CallAt G.lifting tid args F f site cont stack P y regs k') 1 x := by
  let Pending := fun y => ∃ regs k', CallAt G.lifting tid args F f site cont stack P y regs k'
  let I := fun (r : Nat) (y : State img) => Agrees G.lifting y ∧ OnlyTask y.machine tid ∧
    NoExternalZombie y.machine.external ∧ ((r=0 ∧ Pending y) ∨ (r=1 ∧
      ∃ k', Running y tid (th.withStore k') ∧ P k'))
  refine ⟨I,⟨ha,one,hz,.inr ⟨rfl,k,hr,pk⟩⟩,fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩,?_,?_,?_,?_⟩
  · rintro y ⟨_,_,_,⟨_,p⟩ | ⟨eq,_⟩⟩
    · exact p
    · contradiction
  · rintro r y ⟨ag,only,zombies,⟨eq,_⟩ | ⟨eq,k',run,p⟩⟩ i
    · contradiction
    obtain rfl : r = 0 := by omega
    obtain ⟨task,ht,hu⟩ := run.user
    have store : k' = y.machine.external := ((ag.tasks tid _ run.position).user ht hu).2.2.2.2.2
    obtain ⟨z,vm,ag',phase,regs,pending,num,live⟩ := ag.run_call G run (enter k') sys i
    have alone := phase.onlyTask (m' := z.machine) only
    exact ⟨z,vm,⟨ag',alone,zombies.of_processes phase.processes,.inl ⟨rfl,regs,_,ag',pending,num,live,alone,store ▸ p,phase⟩⟩,
      Nat.le_of_eq phase.armedCount⟩
  · rintro r y ⟨ag,only,zombies,⟨eq,_⟩ | ⟨eq,k',run,p⟩⟩ d hd nr
    · contradiction
    rcases ag.lone_call G run only (enter k') sys d with
      h | h | ⟨i,_,eq,_⟩ | ⟨_,_,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl h
    · exact .inr h
    · exact (nr i eq).elim
    · exact hd.elim
    · exact .inl (step_reject.mpr (engine_reap_noExternalZombie pid zombies))
    · exact hd.elim
    · exact hd.elim
  · rintro _ r y ⟨ag,only,zombies,pending | active⟩ file opened state dl tm found timer armed
    · obtain ⟨rfl,regs,k',p⟩ := pending
      exact ⟨ag.expired _ _ _ _,only,zombies.expiredKernel _ _ _ _,.inl ⟨rfl,regs,_,p.expired G keep tm found timer armed⟩⟩
    · obtain ⟨rfl,k',run,p⟩ := active
      obtain ⟨task,ht,hu⟩ := run.user
      have store : k' = y.machine.external := ((ag.tasks tid _ run.position).user ht hu).2.2.2.2.2
      refine ⟨ag.expired _ _ _ _,only,zombies.expiredKernel _ _ _ _,.inr ⟨rfl,_,run.expired _ _ _ _,?_⟩⟩
      exact keep _ _ _ _ _ _ found timer armed (store ▸ p)

def MappedPending {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (c : InitTlsCall) (s : InitTlsSyms) (π : Placement) (stack : List (Frame KernelData))
    (tid : Tid) (y : State img) : Prop :=
  ∃ m₀ raw regs k,
    memLoad m₀ (c.rsp-8) 64 = c.args[3].get 64 ∧ memLoad m₀ s.defaultStacksize 32 = c.stackSize s ∧
    (∃ b, m₀ = {c.mem with backing := b}) ∧ LoadsKept c.mem c.mem m₀ [(c.rsp-8,8),(s.defaultStacksize,4)] ∧
    callNumber raw = Syscalls.Memory.Mmap.number ∧ callArguments raw = tlsMmapArgs (c.tlsSize s) ∧
    raw[4].get 64 = c.rsp-24 ∧ raw[3] = ⟨64,raw[3].get 64⟩ ∧
    RegistersPreserved [5,12,13,14,15,22,39,50,51,53] c.args raw ∧
    CallAt G.lifting tid raw (ir π) "__init_tls" 19 20 stack
      (TimersExpired (storeWords m₀ (preparationWords c s))) y regs k

theorem runPrefix_map {img : Image KernelData} {G : Image.Instrs engineMachine img} {tid n x}
    {P Q : State img → Prop} (seg : RunPrefix G tid P n x) (f : ∀ y, P y → Q y) :
    RunPrefix G tid Q n x := by
  obtain ⟨I,hi,hc,hp,m,o,e⟩ := seg
  exact ⟨I,hi,hc,fun y hy => f y (hp y hy),m,o,e⟩

theorem _root_.LinuxUserProofs.Musl.TlsMmapLowStore.of_lastExitReady {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {tid y ρ initial first} (all : TlsMmapLowStore G tid y ρ initial)
    (entry : initial.task? tid = some first) (ordinary : LastExitReady initial tid first.process)
    (e : Errno) (allowed : TlsMmapErrno e) (low : (e.result + 8).toNat + 8 ≤ BackingStore.pageSize) :
    TlsMmapErrorPrefix G tid y e fun z => ∃ (u : Thread KernelData) (task : Task), Running z tid u ∧ task.process = first.process ∧
      ∀ i, TlsDtvContinued G z tid u ρ (e.result + 8) i ∨ ∃ p,
        z.machine.external.process? task.process = some p ∧ StoreExited G.lifting z tid task p (e.result + 8) i := by
  obtain ⟨after,reply,count,path⟩ := all e allowed low
  refine ⟨after,reply,count,runPrefix_map path ?_⟩
  rintro z ⟨u,task,run,_,write,_,carry,⟨old,found,pid⟩,every⟩
  rw [entry] at found
  cases found
  have current := carry (pid ▸ ordinary)
  obtain ⟨group,existsGroup,parent⟩ := current.group
  refine ⟨u,task,run,pid.symm,fun i => ?_⟩
  cases every i with
  | continued done => exact .inl (write.continued done)
  | exited p present done => exact .inr ⟨p,present,done⟩
  | rejected missing _ _ => rw [existsGroup] at missing; contradiction
  | globalInit global _ _ => rw [current.notGlobalInit] at global; contradiction
  | missingParent p present recorded _ _ =>
    rw [existsGroup] at present
    cases present
    rw [parent] at recorded
    contradiction
  | namespaceShutdown id child init leader other present bad _ _ =>
    exact (bad (current.children init leader id child present other)).elim

structure MmapEntry (c : InitTlsCall) (s : InitTlsSyms) (y : KernelData) (tid : Tid)
    (regs : Values Value Reg.count) : Prop where
  number : callNumber regs = Syscalls.Memory.Mmap.number
  arguments : callArguments regs = tlsMmapArgs (c.tlsSize s)
  rsp : regs[4].get 64 = c.rsp-24
  wide : regs[3] = ⟨64,regs[3].get 64⟩
  saved : RegistersPreserved [5,12,13,14,15,22,39,50,51,53] c.args regs
  memory : ∃ base k, PreparedMemory c s base (c.staticWrites s) ∧ base.backing.nextPage = c.mem.backing.nextPage ∧
    TimersExpired base k ∧ PhaseChanged k y tid

theorem mappedHeaderPrepared {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (G : Image.Instrs engineMachine img) (c : InitTlsCall)
    (ok : InitTlsOk (InitTlsSyms.of π) img.code c (TlsNeedsMapping (InitTlsSyms.of π) img.code c)
      (c.staticWrites (InitTlsSyms.of π))) (stack : List (Frame KernelData)) :
    ∃ t, Thread.enterFn img "__init_tls" c.args c.mem stack = some t ∧
      ∀ tid x, Running x tid t → Agrees G.lifting x → OnlyTask x.machine tid → NoExternalZombie x.machine.external →
        ∃ n, n ≤ 49+24*c.phdrs.length ∧ RunPrefix G tid (fun y => MappedPending G c (InitTlsSyms.of π) π stack tid y ∧
          ∃ regs, PendingCall y tid "__init_tls" 19 20 stack regs ∧ MmapEntry c (InitTlsSyms.of π) y.machine.external tid regs) n x := by
  let s := InitTlsSyms.of π
  let t := tlsAt 0 (b0 π) c.args c.mem stack
  have hf : img.func "__init_tls" = some (ir π) := Image.func_of_entry entry
  refine ⟨t,(Thread.enterFn_of_func hf ..).trans (Thread.enter_of_blocks hf (b := 0) rfl ..),?_⟩
  intro tid x hr ha one hz
  have stk : (c.rsp-80,80) ∈ c.staticWrites s := List.mem_cons_self ..
  have global : (s.defaultStacksize,4) ∈ c.staticWrites s := by simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast]
  have lib : (s.libc+16,32) ∈ c.staticWrites s := by simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast]
  have main : (s.mainTls,48) ∈ c.staticWrites s := by simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast]
  obtain ⟨n,w,m₀,bound,path,length,_,sp,wide,saved,rbx,ss,back,nextPage,loads⟩ :=
    prepareStorageNextPage placed stack entry c ok stk global lib main
  have large : ¬ (c.tlsSize s).toNat ≤ builtinTlsSize := Nat.not_le.mpr ok.fits.large
  rw [ite_eq_right large] at path
  let m := storeWords m₀ (preparationWords c s)
  change StepsN img n t (tlsAt 18 (b18 π) w m stack) at path
  obtain ⟨v,raw,moves,enter,num,args,pres⟩ := mmapSetup hf w m stack
  have walked := runPrefix_steps G ha hr one hz (fun loc => loc _ _ 0 _ hf rfl) (path.trans moves)
  refine ⟨(n+6)+1,by omega,runPrefix_then walked ?_⟩
  rintro y ag alone zombies ⟨k,times,run⟩
  have stable : ExpiryKeeps (TimersExpired m) := fun _ _ _ _ _ tm found timer armed e =>
    e.appendExpiry tm found timer armed
  apply runPrefix_map (runPrefix_call G (th := tlsAt 19 (b19 π) v m stack) (mmapSite entry) ag alone zombies stable times run enter)
  rintro z ⟨regs,k',pending⟩
  have sr : raw[4].get 64 = c.rsp-24 := (congrArg (Value.get 64) (pres.get 4 (by decide) (by decide))).trans sp
  have wr : raw[3] = ⟨64,raw[3].get 64⟩ := by rw [pres.get 3 (by decide) (by decide)]; exact wide
  have sv := saved.trans (pres.mono (smaller := [5,12,13,14,15,22,39,50,51,53]) (by decide))
  have ar := args.trans (congrArg tlsMmapArgs length)
  have snap (i : Fin Reg.count) (hi : i ∈ mmapSaved) : regs[i] = raw[i] :=
    pending.live i i.isLt (by change Live (live 19) i; exact (by decide +kernel : ∀ j : Fin Reg.count, j ∈ mmapSaved → Live (live 19) j) i hi)
  refine ⟨⟨m₀,raw,regs,k',rbx,ss,back,loads,num,ar,sr,wr,sv,pending⟩,regs,pending.pending,
    pending.number.trans num,(callArguments_of_live pending.live (by change ArgsLive (live 19); decide +kernel)).trans ar,
    ?_,?_,sv.trans ((show RegistersPreserved mmapSaved raw regs from snap).mono (by decide)),
    m,k',mappedPreparationMemory ok m₀ rbx ss back loads,(storeWords_nextPage ..).trans nextPage,pending.ready,pending.phase⟩
  · exact (congrArg (Value.get 64) (snap 4 (by decide))).trans sr
  · have eq : regs[3] = raw[3] := snap 3 (by decide)
    rwa [eq]

theorem mappedHeaderPrefix {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (G : Image.Instrs engineMachine img) (c : InitTlsCall)
    (ok : InitTlsOk (InitTlsSyms.of π) img.code c (TlsNeedsMapping (InitTlsSyms.of π) img.code c)
      (c.staticWrites (InitTlsSyms.of π))) (stack : List (Frame KernelData)) :
    ∃ t, Thread.enterFn img "__init_tls" c.args c.mem stack = some t ∧
      ∀ tid x, Running x tid t → Agrees G.lifting x → OnlyTask x.machine tid → NoExternalZombie x.machine.external →
        ∃ n, n ≤ 49+24*c.phdrs.length ∧ RunPrefix G tid (MappedPending G c (InitTlsSyms.of π) π stack tid) n x := by
  obtain ⟨t,enter,all⟩ := mappedHeaderPrepared entry placed G c ok stack
  refine ⟨t,enter,?_⟩
  intro tid x hr ha only hz
  obtain ⟨n,bound,path⟩ := all tid x hr ha only hz
  exact ⟨n,bound,runPrefix_map path (fun _ h => h.1)⟩

private theorem advanceNone {code : CodeMap} {n} {body : Body KernelData n}
    (localBody : ExpiryLocal code body) {count v k}
    (failed : body.advance (dialect code) count v k = none)
    (f : OpenFileId) (s : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    body.advance (dialect code) count v (expiredKernel k f s dl tm) = none := by
  induction count generalizing n k with
  | zero => contradiction
  | succ j ih =>
    cases body with
    | terminate _ => contradiction
    | letOp op operands next =>
      obtain ⟨comm,_,tail⟩ := localBody
      simp only [Block.advance, dialect] at failed ⊢
      rw [comm]
      cases h : op.eval code (v.select operands) k with
      | none => rfl
      | some p =>
        obtain ⟨val,k'⟩ := p
        rw [h] at failed
        exact ih tail failed

private theorem stuckInside {img : Image KernelData} {F : Func KernelData} (u : Thread KernelData)
    (func : img.func u.fn = some F) (inside : u.index+1 < (F.counts u.label).length)
    (body : ExpiryLocal img.code u.cursor.body) (failed : u.step img = .stuck)
    {k} (expired : TimersExpired u.cursor.store k) : (u.withStore k).step img = .stuck := by
  rw [Thread.step_inside func inside] at failed
  rw [Thread.step_inside (t := u.withStore k) func inside]
  cases old : u.cursor.advance (dialect img.code) (F.counts u.label)[u.index] with
  | some cursor => rw [old] at failed; cases failed
  | none =>
    have stays {a b : KernelData} (h : TimersExpired a b)
        (no : u.cursor.body.advance (dialect img.code) (F.counts u.label)[u.index] u.cursor.scope a = none) :
        u.cursor.body.advance (dialect img.code) (F.counts u.label)[u.index] u.cursor.scope b = none := by
      induction h with
      | refl => exact no
      | expire tm _ _ _ _ ih => exact ih (advanceNone body no _ _ _ tm)
    have no : (u.withStore k).cursor.advance (dialect img.code) (F.counts u.label)[u.index] = none := stays expired old
    simp only [Thread.withStore_label,Thread.withStore_index,no]

private theorem projectPrefix {img : Image KernelData} {G : Image.Instrs engineMachine img} {tid n x}
    {P Q : State img → Prop} (seg : RunPrefix G tid P n x)
    (f : ∀ y, Agrees G.lifting y → OnlyTask y.machine tid → NoExternalZombie y.machine.external → P y → Q y) :
    RunPrefix G tid Q n x := by
  obtain ⟨I,hi,hc,hp,m,o,e⟩ := seg
  exact ⟨I,hi,hc,fun y h => f y (hc _ _ h).1 (hc _ _ h).2.1 (hc _ _ h).2.2 (hp y h),m,o,e⟩

theorem errorStorePrefix {img : Image KernelData} {π ρ : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Generated.Fn.__copy_tls.fn,ρ⟩)
    (placed : Generated.Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (cert : TlsDtvRegisters G)
    {y tid stack regs} (ha : Agrees G.lifting y) (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (only : OnlyTask y.machine tid) (hz : NoExternalZombie y.machine.external)
    (ready : CallsReady y.machine.external) (space : y.machine.external.currentSpace?.isSome)
    {task sc} (found : y.machine.external.task? tid = some task) (phase : task.phase = .syscall sc)
    (c : InitTlsCall) (s : InitTlsSyms) (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (args : callArguments regs = tlsMmapArgs (c.tlsSize s)) (e : Errno)
    (allowed : TlsMmapMayFail (c.tlsSize s) e)
    (layout : TlsMmapErrorStack img.code π ρ y.machine.external tid task sc e)
    (denied : ¬Writable img.code y.machine.external (e.result+8) 8) :
    let v := argsOf (sc.complete e.result)
    let m := y.machine.external.setTask tid {task with phase := .user}
    let pushed := (tlsMmapCopyCall π v m).pushed
    TlsMmapReturned c s y.machine [.error e] e.result y.machine.external ∧
      TlsMmapErrorPrefix G tid y e fun z => ∃ u, Running z tid u ∧ u.fn = "__copy_tls" ∧
        u.label = 1 ∧ u.index = 4 ∧ Thread.pc img u = some (ρ.base+0x44) ∧
        Thread.RegIs G.knows u 5 ⟨64,e.result+16⟩ ∧ TimersExpired pushed u.cursor.store ∧ u.step img = .stuck ∧
        TlsDtvWrite img u ρ (e.result + 8) := by
  let v := argsOf (sc.complete e.result)
  let m := y.machine.external.setTask tid {task with phase := .user}
  obtain ⟨reply,ret,z,vm,run,ag⟩ := tlsMmap_reply_error entry ha hp ready space found phase c s num args e allowed
  have raw : v[0].get 64 = e.result := (congrArg (Value.get 64) ret.1).trans (Value.get_mk64 _)
  have same : Memory.space (tlsMmapCopyCall π v m).pushed = Memory.space y.machine.external := by
    rw [(tlsMmapCopyCall π v m).pushed_kept.space,
      show (tlsMmapCopyCall π v m).mem = memStore m (v[4].get 64-8) (π.pc code 81) from rfl,space_memStore]
    exact congrArg (fun o : Option AddressSpace => o.getD {}) (currentSpace_setTask _ _ _ _ hp.current found rfl)
  have bad : ¬Writable img.code (tlsMmapCopyCall π v m).pushed (v[0].get 64+8) 8 := by
    rw [raw]
    exact fun w => denied ⟨w.1,Accessible.of_space same.symm w.2.1, fun x hx => Apart.of_space same.symm (w.2.2 x hx)⟩
  obtain ⟨u,path,fn,lbl,idx,_,pc,store,base,failed,retry⟩ := tlsMmap_to_dtv entry copy placed v m stack layout.1 layout.2 bad
  obtain ⟨task',ht,hu⟩ := run.user
  have eq : m = z.machine.external := ((ag.tasks tid _ run.position).user ht hu).2.2.2.2.2
  have phase' : PhaseChanged y.machine.external z.machine.external tid :=
    ⟨task,.user,found,by simp [Task.heldWait,phase],rfl,eq.symm⟩
  refine ⟨reply,z,vm,Nat.le_of_eq phase'.armedCount,?_⟩
  apply runPrefix_map (runPrefix_stepsLocal G ag run (phase'.onlyTask only) (hz.of_processes phase'.processes)
    (fun loc => loc _ _ 20 _ (Image.func_of_entry entry) rfl) path)
  rintro endState ⟨k,atStore,times,hr⟩
  refine ⟨u.withStore k,hr,fn,lbl,idx,pc,⟨61,cert _ fn lbl idx,?_⟩,store ▸ times,?_,raw ▸ retry.withStore k⟩
  · exact raw ▸ base
  · rcases atStore with rfl | localBody
    · rwa [Thread.withStore_eq_self rfl]
    · exact stuckInside u (fn ▸ Image.func_of_entry copy) (by rw [idx,lbl]; change 5 < 9; decide) localBody failed times

theorem mmapErrorPrefix_highAddressGap {img : Image KernelData} {π ρ : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Generated.Fn.__copy_tls.fn,ρ⟩)
    (placed : Generated.Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (cert : TlsDtvRegisters G)
    {y tid stack regs} (ha : Agrees G.lifting y) (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (only : OnlyTask y.machine tid) (hz : NoExternalZombie y.machine.external)
    (ready : CallsReady y.machine.external) (space : y.machine.external.currentSpace?.isSome)
    {task sc} (found : y.machine.external.task? tid = some task) (phase : task.phase = .syscall sc)
    (c : InitTlsCall) (s : InitTlsSyms) (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (args : callArguments regs = tlsMmapArgs (c.tlsSize s))
    (e : Errno) (allowed : TlsMmapErrno e) (high : ¬ ((e.result + 8).toNat + 8 ≤ BackingStore.pageSize))
    (layout : TlsMmapErrorStack img.code π ρ y.machine.external tid task sc e) :
    TlsMmapErrorPrefix G tid y e fun z => ∃ u, Running z tid u ∧ Thread.pc img u = some (ρ.base+0x44) ∧
      Thread.RegIs G.knows u 5 ⟨64,e.result + 16⟩ ∧ ∀ attempt,
        Engine.step Machine.Profile.platform z.machine (.run attempt) = .gap (.step "linux-user: address outside the lower canonical range") ∧
        (linuxUserVM img G.knows).run z [.run attempt] = ⟨z,[],.stuck⟩ := by
  have destination := tlsMmap_error_high e high
  have outside : ¬ ((e.result + 8).toNat + 8 ≤ Memory.userLimit) := by
    rw [show e.result + 16 - 8 = e.result + 8 by bv_omega] at destination
    change 0xfffffffffffff000 ≤ (e.result + 8).toNat at destination
    change ¬ ((e.result + 8).toNat + 8 ≤ 2^47)
    omega
  obtain ⟨_,z,vm,count,seg⟩ := errorStorePrefix entry copy placed G cert ha hp only hz ready space found phase
    c s num args e (tlsMmapMayFail_iff.mpr allowed) layout (fun w => outside w.1)
  refine ⟨z,vm,count,projectPrefix seg ?_⟩
  rintro x agree _ _ ⟨u,hr,_,_,_,pc,base,_⟩
  have rbp : Thread.RegIs G.knows u 5 ⟨64,e.result + 16⟩ := base
  refine ⟨u,hr,pc,rbp,?_⟩
  intro i
  have gap := agree.run_dtv_store_high hr pc (placed.instr_bytes (j := 18) rfl) rbp destination i
  refine ⟨gap,?_⟩
  have stopped : (linuxUserVM img G.knows).step x (.run i) = .stuck := by
    change step img G.knows x _ = _
    cases h : step img G.knows x (.run i) with
    | reject => exact nomatch gap.symm.trans (step_reject.mp h)
    | next z es => exact nomatch gap.symm.trans (step_next h).1
    | stuck => rfl
  rw [DecisionSemantics.run_cons_stuck stopped]

private theorem fatalAfterExpiry {k k' tid task proc addr}
    (times : TimersExpired k k') (fresh : TlsMmapFatal k tid task proc addr) :
    TlsMmapFatal k' tid task proc addr := by
  induction times with
  | refl => exact fresh
  | expire tm _ _ _ _ ih =>
    have h := fresh.alone
    exact ih ⟨⟨h.found,h.group,h.alone,h.robust,h.outsideInit,h.children,h.modeled,h.external,
      h.notifying,h.zombies.of_processes rfl⟩,fresh.uncommitted,fresh.fatal,fresh.unmapped,fresh.noGrowth⟩

theorem lowPrefix {img : Image KernelData} {π ρ : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩) (copy : img.entry "__copy_tls" = some ⟨Generated.Fn.__copy_tls.fn,ρ⟩)
    (placed : Generated.Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (cert : TlsDtvRegisters G)
    {y tid stack regs} (ha : Agrees G.lifting y) (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (only : OnlyTask y.machine tid) (hz : NoExternalZombie y.machine.external)
    (ready : CallsReady y.machine.external) (space : y.machine.external.currentSpace?.isSome)
    {task sc} (found : y.machine.external.task? tid = some task) (phase : task.phase = .syscall sc)
    (c : InitTlsCall) (s : InitTlsSyms) (num : callNumber regs = Syscalls.Memory.Mmap.number)
    (args : callArguments regs = tlsMmapArgs (c.tlsSize s)) (e : Errno) (allowed : TlsMmapErrno e)
    (layout : TlsMmapErrorStack img.code π ρ y.machine.external tid task sc e)
    (low : (e.result+8).toNat+8 ≤ BackingStore.pageSize) {proc}
    (fresh : TlsMmapFatal y.machine.external tid task proc (e.result+8)) (clear : task.clearChildTid = 0) :
    TlsMmapErrorPrefix G tid y e fun z => ∃ u, Running z tid u ∧
      Thread.pc img u = some (ρ.base+0x44) ∧ Thread.RegIs G.knows u 5 ⟨64,e.result+16⟩ ∧
      CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid (fun st d => [(st,d)]) [] [(y.machine,.reply [.error e])] u ∧
      ∀ i, ∃ final, step img G.knows z (.run i) =
        .next final [.trap tid (pushTrapAt (e.result+8)),.exit task.process (.killed Signal.SIGSEGV true)] ∧
        (∀ t, final.positions t = none) ∧ (∀ t, final.machine.external.task? t = none) ∧ Agrees G.lifting final := by
  have denied : ¬Writable img.code y.machine.external (e.result+8) 8 := by
    intro w
    obtain ⟨sp,hs⟩ := Option.isSome_iff_exists.mp space
    have cur : y.machine.external.currentTask? = some task := by simp [KernelData.currentTask?,hp.current,found]
    have sel : y.machine.external.space? task.space = some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using hs
    have noMap := fresh.unmapped
    simp only [KernelData.mappingAt?,sel,Option.bind_some] at noMap
    obtain ⟨mp,hm,_⟩ := w.2.1 0 (by decide)
    simp only [Memory.space,hs,Option.getD_some,Nat.add_zero] at hm
    exact nomatch noMap.symm.trans hm
  obtain ⟨reply,z,vm,count,seg⟩ := errorStorePrefix entry copy placed G cert ha hp only hz ready space found phase
    c s num args e (tlsMmapMayFail_iff.mpr allowed) layout denied
  refine ⟨z,vm,count,projectPrefix seg ?_⟩
  rintro x ag _ _ ⟨u,run,name,lbl,idx,pc,rbp,times,stuck,_⟩
  have atStore := fatalAfterExpiry times (fresh.copyStack π (argsOf (sc.complete e.result)))
  have endAt (i : StepInputs) := tlsMmap_low_end copy placed G ag run c s y.machine e reply low name lbl idx pc
    rbp stuck atStore clear stack (fun st d => [(st,d)]) [] i
  exact ⟨u,run,pc,rbp,(endAt default).1,fun i => (endAt i).2⟩
theorem MmapEntry.kernel {c s y tid regs code} (start : MmapEntry c s y tid regs)
    (cur : y.current = some tid) (ok : InitTlsOk s code c (TlsNeedsMapping s code c) (c.staticWrites s))
    (images : TlsMmapCode code c.mem (Memory.space c.mem)) :
    CallsReady y ∧ y.currentSpace? = c.mem.currentSpace? ∧ y.backing.nextPage = c.mem.backing.nextPage ∧
      TlsMmapCode code y (Memory.space y) ∧ CallsKeptApart c.mem y tid id (c.staticWrites s) ∧
      c.mem.current = some tid := by
  obtain ⟨base,k,mem,next,times,phase⟩ := start.memory
  have ⟨task,ph,found,held,hheld,eq⟩ := phase
  have ck : k.current = some tid := by rwa [eq] at cur
  have old := TimersExpired.memory times
  have finalMem := PhaseChanged.memory phase ck
  have frame : KeptApart c.mem base (c.staticWrites s) := ⟨mem.backing, fun a => mem.loads a 64⟩
  have ready := CallsReady.phase phase ((show KeptApart.AfterTimers c.mem k (c.staticWrites s) from ⟨base,frame,times⟩).ready ok.ready)
  obtain ⟨b,eb⟩ := mem.backing
  have sp : y.currentSpace? = c.mem.currentSpace? := (finalMem.1.trans old.1).trans (by rw [eb]; rfl)
  have bk : y.backing = base.backing := finalMem.2.trans old.2.1
  have orig : c.mem.current = some tid := by rw [eb] at old; exact old.2.2.1.symm.trans ck
  have ss : y.spaces = c.mem.spaces := by
    have ss' {a b : KernelData} (h : TimersExpired a b) : b.spaces = a.spaces := by
      induction h with | refl => rfl | expire _ _ _ _ _ ih => exact ih
    exact (show y.spaces = k.spaces by rw [eq]; rfl).trans ((ss' times).trans (by rw [eb]))
  have hframes := wrapper_before_call frame times phase (old.2.2.1.symm.trans ck)
  refine ⟨ready,sp,(congrArg BackingStore.nextPage bk).trans next,?_,hframes,orig⟩
  have sy : Memory.space y = Memory.space c.mem := congrArg (fun z : Option AddressSpace => z.getD {}) sp
  rw [sy]
  refine ⟨images.owners,?_⟩
  intro sid space hs x hx cell atCell
  have prev : c.mem.space? sid = some space := by simpa only [KernelData.space?,ss] using hs
  rw [(congrArg BackingStore.nextPage bk).trans next]; exact images.allocated sid space prev x hx cell atCell

private theorem errorCopyReady {c s base code} (ok : InitTlsOk s code c (TlsNeedsMapping s code c) (c.staticWrites s))
    (mem : PreparedMemory c s base (c.staticWrites s)) (π : Placement)
    (v : Values Value Reg.count) (m : KernelData) (sp : v[4].get 64 = c.rsp-24)
    (hs : m.currentSpace? = base.currentSpace?) (hb : m.backing = base.backing) :
    Writable code m (v[4].get 64-8) 8 ∧ CopyTlsDtvReady s.libc code (tlsMmapCopyCall π v m) := by
  let cc := tlsMmapCopyCall π v m
  have frame := (KeptApart.store m (v[4].get 64-8) (π.pc Generated.Fn.__init_tls.code 81)).trans cc.pushed_kept
  have callFrame : KeptApart m cc.mem [(v[4].get 64-8,8)] := KeptApart.store m (v[4].get 64-8) (π.pc Generated.Fn.__init_tls.code 81)
  obtain ⟨b,be⟩ := mem.backing
  have same : Memory.space m = Memory.space c.mem := by
    have eq := congrArg (fun o : Option AddressSpace => o.getD {}) hs
    rw [be] at eq; exact eq
  have stk := ok.written (c.rsp-80,80) (List.mem_cons_self ..)
  have lib := ok.written (s.libc+16,32) (by simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast])
  have main := ok.written (s.mainTls,48) (by simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast])
  let apart (x y : Range) := Apart c.mem x.1 x.2 y.1 y.2
  let tail : List Range := [(s.libc,1),(s.libc+16,32),(s.mainTls,48),(s.defaultStacksize,4)]
  have pairs : ((c.rsp-80,80)::tail).Pairwise apart := ok.writesApart
  have sep : Apart c.mem (c.rsp-80) 80 (s.libc+16) 32 := (List.pairwise_cons.mp pairs).1
    (s.libc+16,32) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have slot : v[4].get 64 - 8 = c.rsp-32 := by rw [sp]; bv_omega
  have rsp : cc.rsp = c.rsp-32 := by
    simpa (disch := decide) only [cc,tlsMmapCopyCall,CopyTlsCall.rsp,Vector.getElem_set,
      Nat.reduceEqDiff,↓reduceIte,Value.get_mk64] using slot
  have bounds : ∀ (w : Range), w ∈ [(v[4].get 64-8,8)] ++ cc.pushes → (c.rsp-80).toNat ≤ w.1.toNat ∧
      w.1.toNat+w.2 ≤ (c.rsp-80).toNat+80 ∧ w.2 = 8 := by
    have low : (c.rsp-80).toNat+80 ≤ 2^47 := stk.1.1
    simp only [List.singleton_append,CopyTlsCall.pushes,List.mem_cons,List.not_mem_nil,or_false,slot,rsp]
    rintro _ (rfl|rfl|rfl|rfl|rfl) <;> dsimp <;> refine ⟨?_,?_,rfl⟩ <;> bv_omega
  have writable (w : Range) (hw : w ∈ [(v[4].get 64-8,8)] ++ cc.pushes) : Writable code m w.1 8 := by
    obtain ⟨lo,up,len⟩ := bounds w hw
    have wr := stk.2.1.sub lo (len ▸ up)
    exact ⟨wr.1,Accessible.of_space same wr.2.1,fun x hx => Apart.of_space same (wr.2.2 x hx)⟩
  have rd {a n} (r : Readable c.mem a n) : Readable m a n := ⟨r.1, Accessible.of_space same r.2⟩
  have libcRead (k : BitVec 64) (hk : k ∈ [16,24,32]) : Readable m (s.libc+k) 8 := by
    apply rd
    have low : (s.libc+16).toNat+32 ≤ 2^47 := lib.1.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> apply lib.1.sub <;> bv_omega
  have head : memLoad cc.pushed (s.libc+16) 64 = s.mainTls := by
    refine (frame.load (libcRead 16 (by decide)) ?_).trans
      ((memLoad_of_memory hs hb _ _).trans ((show memLoad base (s.libc+16) 64 = c.tlsHead s from mem.fields (.inr 0)).trans ?_))
    · intro w hw
      obtain ⟨lo,up,_⟩ := bounds w hw
      exact Apart.of_space same ((sep.sub lib.1.1 (Nat.le_refl _) (by omega)).symm.sub stk.1.1 lo up)
    · simp [InitTlsCall.tlsHead,ok.fits.module]
  have offset : Readable m (s.mainTls+40) 8 := by
    have low : s.mainTls.toNat+48 ≤ 2^47 := main.1.1
    apply rd; apply main.1.sub <;> bv_omega
  exact ⟨writable _ (List.mem_cons_self ..),fun w hw => callFrame.writable
    (writable w (List.mem_append_right _ hw)),fun k hk => callFrame.readable (libcRead k hk),
    head ▸ ok.mainTls,head ▸ frame.readable offset⟩

theorem MmapEntry.errorStack {img : Image KernelData} {c s} {y : State img} {tid stack regs} {π ρ : Placement} (start : MmapEntry c s y.machine.external tid regs)
    (hp : PendingCall (img := img) y tid "__init_tls" 19 20 stack regs)
    (ok : InitTlsOk s img.code c (TlsNeedsMapping s img.code c) (c.staticWrites s))
    (libc : s.libc = ρ.sym "__libc") {task sc} (found : y.machine.external.task? tid = some task)
    (phase : task.phase = .syscall sc) (e : Errno) : TlsMmapErrorStack img.code π ρ y.machine.external tid task sc e := by
  obtain ⟨a,b,mem,_,times,changed⟩ := start.memory
  have kcur := changed.current.symm.trans hp.current
  have pre := PhaseChanged.memory changed kcur
  have tm := TimersExpired.memory times
  obtain ⟨old,ent,hte,hph,_,_,rest⟩ := hp.entry
  have ht := Option.some.inj (found.symm.trans hte)
  subst task
  have he := Task.Phase.syscall.inj (phase.symm.trans hph)
  subst sc
  let v := argsOf (ent.complete e.result)
  have ret := (rest e.result).2.2
  have rsp : v[4].get 64 = c.rsp-24 := (congrArg (Value.get 64) (ret.2 4 (by decide) (by decide) (by decide) (by decide))).trans start.rsp
  let m := y.machine.external.setTask tid {old with phase := .user}
  have hs := currentSpace_setTask y.machine.external tid old {old with phase := .user} hp.current hte rfl
  change Writable _ m _ _ ∧ CopyTlsDtvReady (ρ.sym "__libc") img.code (tlsMmapCopyCall π v m)
  rw [← libc]
  exact errorCopyReady ok mem π v m rsp (hs.trans (pre.1.trans tm.1)) (pre.2.trans tm.2.1)

theorem MmapEntry.fatal {c s y tid regs addr task proc code} (start : MmapEntry c s y tid regs)
    (cur : y.current = some tid) (ok : TlsNeedsMapping s code c)
    (fresh : TlsMmapFatal c.mem tid task proc addr) {pending}
    (found : y.task? tid = some pending) :
    TlsMmapFatal y tid pending proc addr ∧ pending.clearChildTid = 0 ∧ pending.process = task.process := by
  obtain ⟨a,b,mem,_,times,changed⟩ := start.memory
  have ⟨backing,wa⟩ := mem.backing
  have fa : TlsMmapFatal a tid task proc addr := by
    rw [wa]
    have h := fresh.alone
    exact ⟨⟨h.found,h.group,h.alone,h.robust,h.outsideInit,h.children,h.modeled,h.external,h.notifying,
      h.zombies.of_processes rfl⟩,fresh.uncommitted,fresh.fatal,fresh.unmapped,fresh.noGrowth⟩
  have fb := fatalAfterExpiry times fa
  obtain ⟨old,ph,hold,_,_,wy⟩ := changed
  have he := Option.some.inj (fb.alone.found.symm.trans hold)
  subst task
  have fy : TlsMmapFatal y tid {old with phase := ph} proc addr := by
    rw [wy]; exact fb.setPhaseBacking ph b.backing
  have heq := Option.some.inj (found.symm.trans fy.alone.found)
  subst pending
  obtain ⟨first,hf,_,zero⟩ := ok.execReset
  have orig : c.mem.current = some tid := by
    rw [wy] at cur
    have eq := (TimersExpired.memory times).2.2.1
    rw [wa] at eq
    exact eq.symm.trans cur
  simp only [KernelData.currentTask?,orig,Option.bind_some,fresh.alone.found,Option.some.injEq] at hf
  exact ⟨fy,hf.symm ▸ zero,rfl⟩

theorem MmapEntry.replies {img : Image KernelData} {c s π ρ remaining tid stack regs} {y : State img}
    (start : MmapEntry c s y.machine.external tid regs)
    (init : img.entry "__init_tls" = some ⟨fn,π⟩) (copy : img.entry "__copy_tls" = some ⟨Generated.Fn.__copy_tls.fn,ρ⟩)
    (placed : Generated.Fn.__copy_tls.code.Placed ρ img.code) (G : Image.Instrs engineMachine img) (reg : TlsDtvRegisters G)
    (ha : Agrees G.lifting y) (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (one : OnlyTask y.machine tid) (hz : NoExternalZombie y.machine.external)
    (ok : InitTlsOk s img.code c (TlsNeedsMapping s img.code c) (c.staticWrites s)) (libc : s.libc = ρ.sym "__libc")
    (ready : CallsReady y.machine.external) (space : y.machine.external.currentSpace?.isSome)
    (codeAt : TlsMmapCode img.code y.machine.external (Memory.space y.machine.external))
    (success : InitTlsMappedSuccess G c s π tid stack y regs remaining) :
    InitTlsMappedReplies G c s π ρ tid stack remaining y := by
  obtain ⟨pending,sc,found,phase,_⟩ := hp.entry
  have geometry := start.errorStack (π := π) hp ok libc found phase
  refine ⟨regs,hp,start.number,start.arguments,success,?_,
    fun e allowed high => mmapErrorPrefix_highAddressGap init copy placed G reg ha hp one hz ready space found phase c s start.number
      start.arguments e allowed high (geometry e), ?_⟩
  · intro e allowed low task proc fresh
    obtain ⟨fatal,clear,pid⟩ := start.fatal hp.current ok.fits fresh found
    have result := lowPrefix init copy placed G reg ha hp one hz ready space found phase c s start.number start.arguments
      e allowed (geometry e) low fatal clear
    simpa only [pid] using result
  · intro e allowed low
    obtain ⟨a,b,mem,_,expiries,changed⟩ := start.memory
    obtain ⟨backing,wa⟩ := mem.backing
    have cur : b.current = some tid := by
      obtain ⟨_,_,_,_,_,wy⟩ := changed
      simpa only [wy, setTask_current] using hp.current
    have sp := (changed.memory cur).1.trans (TimersExpired.memory expiries).1
    rw [wa] at sp
    have zeroPage : (Memory.space y.machine.external).mapping? 0 = none := by
      unfold Memory.space
      rw [sp]
      exact ok.fits.zeroPage
    let addr := e.result + 8
    have page : addr.toNat / BackingStore.pageSize = 0 := Nat.div_eq_of_lt (by
      change addr.toNat + 8 ≤ BackingStore.pageSize at low
      omega)
    have hole : (Memory.space y.machine.external).mappingAt? addr.toNat = none := by
      change (Memory.space y.machine.external).mapping? (addr.toNat / BackingStore.pageSize) = none
      rw [page,zeroPage]
    have denied : ¬ Writable img.code y.machine.external addr 8 := by
      rintro ⟨_,w,_⟩
      obtain ⟨_,hm,_⟩ := w 0 (by decide)
      simp only [Nat.add_zero, hole] at hm
      cases hm
    obtain ⟨_,first,answer,count,path⟩ := errorStorePrefix init copy placed G reg ha hp one hz ready space
      found phase c s start.number start.arguments e (tlsMmapMayFail_iff.mpr allowed) (geometry e) denied
    refine ⟨first,answer,count,projectPrefix path ?_⟩
    rintro x agree only _ ⟨u,run,_,_,_,pc,rbp,times,stuck,retry⟩
    obtain ⟨actual,lookup,user⟩ := run.user
    obtain ⟨store,rel,_⟩ := agree.running run
    have selectedSpace : x.machine.external.space? actual.space = x.machine.external.currentSpace? := by
      simp [KernelData.currentSpace?,KernelData.currentTask?,run.current,lookup]
    have initial := currentSpace_setTask y.machine.external tid pending {pending with phase := .user}
      hp.current found rfl
    have same : Memory.space u.cursor.store = Memory.space y.machine.external := by
      let m := y.machine.external.setTask tid {pending with phase := .user}
      let v := argsOf (sc.complete e.result)
      rw [show Memory.space u.cursor.store = Memory.space (tlsMmapCopyCall π v m).pushed from
        congrArg (fun o : Option AddressSpace => o.getD {}) (TimersExpired.memory times).1]
      rw [(tlsMmapCopyCall π _ _).pushed_kept.space]
      change Memory.space (memStore _ _ _) = _
      rw [space_memStore]
      exact congrArg (fun o : Option AddressSpace => o.getD {}) initial
    have ea : e.result + 16 - 8 = addr := by dsimp [addr]; bv_omega
    have dest : (StoreForm.dtv (e.result + 16)).addr = addr := ea
    have site : StoreFaultSite.dtv G.knows img tid u (ρ.base + 0x44) (e.result + 16) actual := by
      refine StoreFaultSite.mkDtv pc (placed.instr_bytes (j := 18) rfl) rbp (store ▸ lookup) stuck
        (ea ▸ Nat.le_trans low (by decide +kernel)) ?_ ?_
      change addr.toNat + 8 ≤ BackingStore.pageSize at low
      · rw [ea, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [ea,store]
        obtain ⟨t₁,task₁,hcur,hfound,_,existsSpace⟩ := rel.user
        obtain rfl := Option.some.inj (hcur.symm.trans run.current)
        obtain rfl := Option.some.inj (hfound.symm.trans lookup)
        obtain ⟨sp,hs⟩ := Option.isSome_iff_exists.mp existsSpace
        have eq : Memory.space u.cursor.store = sp := by simp [Memory.space,store,←selectedSpace,hs]
        simpa only [KernelData.mappingAt?, hs, Option.bind_some, ←eq, same] using hole
    let m := y.machine.external.setTask tid {pending with phase := .user}
    let v := argsOf (sc.complete e.result)
    let call := tlsMmapCopyCall π v m
    obtain ⟨back, pushed⟩ := call.pushed_kept.1
    obtain ⟨stackBacking, stackWrite⟩ := memStore_kernel_eq m (v[4].get 64 - 8) (π.pc code 81)
    have pushedMem : call.mem = {m with backing := stackBacking} := stackWrite
    have move : PhaseChanged y.machine.external m tid :=
      ⟨pending,.user,found,by simp [Task.heldWait, phase],rfl,rfl⟩
    have atM := ready.phase move
    have pushedReady : CallsReady call.pushed := by
      rw [pushed,pushedMem]
      exact ⟨atM.quiet,⟨atM.kvm.files,atM.kvm.vms⟩,atM.noHandler⟩
    have now : CallsReady x.machine.external := store ▸ CallsReady.expiryKeeps.along times pushedReady
    have fatal (proc : LinuxUser.Process) (present : x.machine.external.process? actual.process = some proc) : Engine.forcedHandler proc actual Signal.SIGSEGV = none := by
        apply forcedHandler_of_disposition
        by_cases defaultAction : (proc.action Signal.SIGSEGV).handler = Signal.SIG_DFL
        · exact .inl defaultAction
        · by_cases ignored : (proc.action Signal.SIGSEGV).handler = Signal.SIG_IGN
          · exact .inr ignored
          · exact False.elim (now.noHandler tid _ ⟨actual,proc,Signal.SIGSEGV,lookup,present,defaultAction,ignored,rfl⟩)
    have reset : actual.robustHead = 0 ∧ actual.clearChildTid = 0 ∧
        ∃ first, c.mem.task? tid = some first ∧ first.process = actual.process := by
      obtain ⟨old,ph,atB,_,_,wy⟩ := changed
      obtain ⟨first,hfirst,robust,clear⟩ := ok.fits.execReset
      have startCur : c.mem.current = some tid := by
        have eq := (TimersExpired.memory expiries).2.2.1
        rw [wa] at eq
        exact eq.symm.trans cur
      have initialFound : c.mem.task? tid = some first := by simpa [KernelData.currentTask?,startCur] using hfirst
      have orig : c.mem.task? tid = some old := by
        change b.tasks[tid]? = some old at atB
        rw [(TimersExpired.memory expiries).2.2.2,wa] at atB
        exact atB
      have sameFirst : first = old := Option.some.inj (initialFound.symm.trans orig)
      subst first
      rw [wy,task?_setTask,ite_eq_left rfl] at found
      have pendingEq := Option.some.inj found
      have endTask : x.machine.external.task? tid = some {pending with phase := .user} := by
        rw [←store]
        change u.cursor.store.tasks[tid]? = _
        rw [(TimersExpired.memory times).2.2.2,pushed,pushedMem]
        change (y.machine.external.setTask tid _).task? tid = _
        rw [task?_setTask,ite_eq_left rfl]
      have actualEq := Option.some.inj (lookup.symm.trans endTask)
      have rr : actual.robustHead = 0 := by rw [actualEq,←pendingEq]; exact robust
      have cc : actual.clearChildTid = 0 := by rw [actualEq,←pendingEq]; exact clear
      exact ⟨rr,cc,old,orig,by rw [actualEq,←pendingEq]⟩
    have cases : TlsDtvTrap G x actual addr := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro absent i refused
        exact agree.run_store_no_process run site absent (dest ▸ refused)
      · intro proc present global i refused
        exact agree.run_store_global_init run site present (fatal proc present) global (dest ▸ refused)
      · intro id current proc present missing ordinary children i refused
        obtain rfl := Option.some.inj (current.symm.trans run.current)
        exact agree.run_store_missing_parent run site only present (fatal proc present) reset.1 reset.2.1
          missing ordinary children (dest ▸ refused)
      · intro id current proc present init owner nested other child different entry remains i refused
        obtain rfl := Option.some.inj (current.symm.trans run.current)
        exact agree.run_store_namespace_gap run site only present (fatal proc present) reset.1 reset.2.1
          init owner nested other child different entry remains (dest ▸ refused)
      · intro id current proc present parent ordinary children i refused
        obtain rfl := Option.some.inj (current.symm.trans run.current)
        simpa only [dest] using agree.run_store_ordinary run site only present (fatal proc present) reset.1 reset.2.1
          parent ordinary children (dest ▸ refused)
      · intro id current ordinary proc present i refused
        have sameId : id = tid := Option.some.inj (current.symm.trans run.current)
        subst id
        obtain ⟨p,group,parent⟩ := ordinary.group
        have sameProc : proc = p := Option.some.inj (present.symm.trans group)
        subst proc
        simpa only [dest] using agree.run_store_ordinary run site only group (fatal p group) reset.1 reset.2.1
          (by simp [lastExitParent,parent]) ordinary.notGlobalInit ordinary.children (dest ▸ refused)
    refine ⟨u,actual,run,site,retry,cases,?_,reset.2.2,?_⟩
    · intro before
      have atA : LastExitReady a tid actual.process := by rw [wa]; exact before.of_tables rfl rfl rfl
      have atB := atA.afterTimers expiries
      have atY : LastExitReady y.machine.external tid actual.process := by
        obtain ⟨_,_,_,_,_,hy⟩ := changed
        rw [hy]; exact atB.of_tables rfl rfl rfl
      have atStore : LastExitReady call.pushed tid actual.process := by
        rw [pushed,pushedMem]; exact atY.of_tables rfl rfl rfl
      exact store ▸ atStore.afterTimers times

    · intro i
      by_cases refused : StoreGrowthRefused x.machine.external actual addr i
      · exact cases.refused run.current refused
      · have currSpace : Memory.space x.machine.external = Memory.space y.machine.external := store ▸ same
        have cursor : x.machine.external.backing.nextPage = y.machine.external.backing.nextPage := by
          rw [←store]
          calc u.cursor.store.backing.nextPage = call.pushed.backing.nextPage :=
                congrArg BackingStore.nextPage (TimersExpired.memory times).2.1
            _ = call.mem.backing.nextPage := by simp only [CopyTlsCall.pushed,nextPage_memStore]
            _ = m.backing.nextPage := nextPage_memStore _ _ _
            _ = _ := rfl
        have mapY : y.machine.external.space? pending.space = some (Memory.space y.machine.external) := by
          obtain ⟨sp,atSp⟩ := Option.isSome_iff_exists.mp space
          have atPending : y.machine.external.currentSpace? = y.machine.external.space? pending.space := by
            simp [KernelData.currentSpace?,KernelData.currentTask?,hp.current,found]
          simp [←atPending,Memory.space,atSp]
        obtain ⟨_,_,bad,good⟩ := retry
        simpa only [ea] using agree.run_dtv_store_growing G.runRule run site only (ea ▸ low)
          (currSpace ▸ codeAt.owners) (by
            intro x' hx cell hcell
            rw [currSpace] at hcell; rw [cursor]
            exact codeAt.allocated pending.space _ mapY x' hx cell hcell)
          reset.1 reset.2.1 fatal (fun k h => bad k (show ¬ Writable img.code k addr 8 by rwa [ea] at h))
          (fun k h => by obtain ⟨next,moved,_⟩ := good k (show Writable img.code k addr 8 by rwa [ea] at h); exact ⟨next,moved⟩) i (ea ▸ refused)

def MappedCopyContinuation {img : Image KernelData} (π : Placement)
    (G : Image.Instrs engineMachine img) (c : InitTlsCall) (s : InitTlsSyms)
    (stack : List (Frame KernelData)) (tid : Tid) (y : State img)
    (regs : Values Value Reg.count) (budget : Nat) : Prop :=
  ∀ addr mapped v z, c.Allocated s y.machine addr mapped →
    ReturnedRegs regs (BitVec.ofNat 64 addr) v →
    CallReturns G.lifting y [.value addr] tid "__init_tls" 20 stack (b20 π) mapped v z →
    Writable img.code z.machine.external (v[4].get 64-8) 8 ∧
    ∀ args : Values Value Reg.count, args[7].get 64 = BitVec.ofNat 64 addr →
      args[4].get 64 = v[4].get 64-8 → RegistersPreserved calleeSaved v args →
      let cc : CopyTlsCall := ⟨args,memStore z.machine.external (v[4].get 64-8) (π.pc code 81),c.mods s⟩
      CopyTlsOk (π.sym "__libc") img.code cc ∧
        ∀ o, (copyTlsSpec (π.sym "__libc") img.code).post cc o →
          ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
            CallsSegment G.lifting tid obs (fun acc' u =>
              CallsEnd (K := G.knows) img (initTlsMappedSpec img s) c stack tid obs acc acc' u ∧
                ∃ out, u.cursor.finish (dialect img.code) = .returned out)
              budget (acc ++ obs y.machine (.reply [.value addr]))
              ⟨"__init_tls",22,0,⟨o.values,b22 π,o.store⟩,stack⟩

theorem MmapEntry.repliesOfBound {img : Image KernelData} {π ρ : Placement}
    (init : img.entry "__init_tls" = some ⟨fn,π⟩)
    (copy : img.entry "__copy_tls" = some ⟨Generated.Fn.__copy_tls.fn,ρ⟩)
    (copyPlaced : Generated.Fn.__copy_tls.code.Placed ρ img.code)
    (G : Image.Instrs engineMachine img) (reg : TlsDtvRegisters G)
    (c : InitTlsCall) (s : InitTlsSyms) (libc : s.libc = ρ.sym "__libc")
    (ok : InitTlsOk s img.code c (TlsNeedsMapping s img.code c) (c.staticWrites s))
    (images : TlsMmapCode img.code c.mem (Memory.space c.mem))
    {stack tid y regs} (ag : Agrees G.lifting y) (one : OnlyTask y.machine tid)
    (hz : NoExternalZombie y.machine.external) (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (start : MmapEntry c s y.machine.external tid regs)
    (source : Satisfies img "__copy_tls" (copyTlsSpec (π.sym "__libc") img.code))
    (B : Nat → Nat) (mono : ∀ i j, i ≤ j → B i ≤ B j) (bounded : CopyTlsBounded img π B)
    {b remaining : Nat} (resume : MappedCopyContinuation π G c s stack tid y regs b)
    (credit : 2 + (B (c.mappedSize s) + 1 + b) ≤ remaining) :
    InitTlsMappedReplies G c s π ρ tid stack remaining y := by
  obtain ⟨ready,eq,_,codeAt,frame,current⟩ := start.kernel hp.current ok images
  have existsSpace : y.machine.external.currentSpace?.isSome := eq ▸ ok.fits.space
  have whereAt : y.machine.external.currentSpace? = some (Memory.space y.machine.external) := by
    obtain ⟨space,hs⟩ := Option.isSome_iff_exists.mp existsSpace
    simp only [Memory.space,hs,Option.getD_some]
  apply start.replies init copy copyPlaced G reg ag hp one hz ok libc ready existsSpace codeAt
  have success := tlsMmap_mappedSuccess_of_bound init copy G ag hp ready whereAt codeAt c s
    start.number start.arguments frame current source B mono bounded b resume
  intro addr args space candidate valid
  obtain ⟨mapped,v,z,alloc,ret,replied,tail⟩ := success addr candidate valid
  refine ⟨mapped,v,z,alloc,ret,replied,?_⟩
  intro α obs acc
  exact CallsSegment.mono (tail α obs acc) credit

theorem mappedInitTlsOfContinuation
    (continuation : ∀ (img : Image KernelData) (π ρ : Placement),
      img.entry "__init_tls" = some ⟨fn,π⟩ → code.Placed π img.code →
      img.entry "__copy_tls" = some ⟨Generated.Fn.__copy_tls.fn,ρ⟩ → Generated.Fn.__copy_tls.code.Placed ρ img.code →
      π.sym "__copy_tls" = ρ.base → π.sym "__libc" = ρ.sym "__libc" →
      initTlsEnv.Linked π img.code → initTlsEnv.HoldsCalls img π →
      ∀ (G : Image.Instrs engineMachine img) (limit : Nat), ∃ b : Nat, ∀ (c : InitTlsCall),
        let s := InitTlsSyms.of π
        c.mappedSize s ≤ limit → InitTlsOk s img.code c (TlsNeedsMapping s img.code c) (c.staticWrites s) →
        TlsMmapCode img.code c.mem (Memory.space c.mem) →
        ∀ stack tid y regs, Agrees G.lifting y → OnlyTask y.machine tid →
          PendingCall y tid "__init_tls" 19 20 stack regs →
          MmapEntry c s y.machine.external tid regs → MappedCopyContinuation π G c s stack tid y regs b) :
    InitTlsMappedContract := by
  intro img π ρ init placed copy copyPlaced target libc linked env G reg limit
  obtain ⟨b,resume⟩ := continuation img π ρ init placed copy copyPlaced target libc linked env G limit
  obtain ⟨⟨source,_,_⟩,B,mono,bounded⟩ := env
  refine ⟨49+24*limit+max (1+(2+(B limit+1+b))) 24,?_⟩
  intro c s size pre images stack
  have ok := pre.2.2
  obtain ⟨t,enter,walk⟩ := mappedHeaderPrepared init placed G c ok stack
  refine ⟨t,enter,?_⟩
  intro tid x run ha only nz
  obtain ⟨n,cost,path⟩ := walk tid x run ha only nz
  have headers : c.phdrs.length ≤ c.mappedSize s := Nat.le_add_right ..
  have copyCost := mono _ _ size
  refine ⟨n,2+(B (c.mappedSize s)+1+b),by omega,by omega,projectPrefix path ?_⟩
  rintro y ag one hz ⟨_,regs,hp,start⟩
  exact MmapEntry.repliesOfBound init copy copyPlaced G reg c s libc ok images ag one hz hp start
    source B mono bounded (resume c size ok images stack tid y regs ag one hp start) (Nat.le_refl _)
end LinuxUserProofs.Musl.InitTls
