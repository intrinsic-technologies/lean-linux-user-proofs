import LinuxUserProofs.Musl.InitLibc.Unmapped
import LinuxUserProofs.Musl.InitTls.MappedReturn

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM

private theorem mmapErrorEnd {K : Knows} {img s tc stack tid st e u}
    (h : CallsEnd (K := K) img (initTlsMappedSpec img s) tc stack tid
      (fun k d => [(k,d)]) [] [(st,.reply [.error e])] u) :
    TlsMmapLowFault K img tc s tid u [(st,.reply [.error e])] := by
  rcases h with (⟨_,o,rs,_,_,_,_,post,trace⟩ | ⟨_,rs,stop,trace⟩) | ⟨_,rs,fault,trace⟩
  · obtain ⟨_,_,_,_,_,_,rfl,_⟩ := post
    simp [callsObserved] at trace
  · obtain ⟨_,_,_,_,_,_,rfl,_⟩ := stop
    simp [callsObserved] at trace
  · have eq : [(st, Decision.reply [.error e])] = rs := by simpa [callsObserved] using trace
    exact eq ▸ fault

theorem InitTlsMappedReplies.handoff {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {tc s π ρ tid inner n y} (h : InitTlsMappedReplies G tc s π ρ tid inner n y)
    {S : VM.CallsSpec true} {sc : S.Ctx} {stack b}
    (fault : ∀ u rs, TlsMmapLowFault G.knows img tc s tid u rs → S.fault G.knows sc tid u rs)
    (tail : ∀ (α : Type) (obs : KernelState → Decision → List α) (acc a : List α) u,
      CallsEnd (K := G.knows) img (initTlsMappedSpec img s) tc inner tid obs acc a u →
      (∃ o, u.cursor.finish (dialect img.code) = .returned o) →
      CallsSegment G.lifting tid obs (CallsEnd (K := G.knows) img S sc stack tid obs acc) b a u) :
    MappedTlsHandoff G S sc stack tc s π ρ tid inner (n+b) y := by
  obtain ⟨regs, pending, number, arguments, success, low, enomem⟩ := h
  refine ⟨regs, pending, number, arguments, ?_, ?_, enomem⟩
  · intro addr a sp candidate valid
    obtain ⟨mapped,v,z,alloc,returned,call,run⟩ := success addr candidate valid
    refine ⟨mapped,v,z,alloc,returned,call,?_⟩
    intro α obs acc
    exact CallsInvariant.bind (run α obs acc) fun a u ⟨end_,out⟩ => tail α obs acc a u end_ out
  · intro e allowed bound task proc fatal
    obtain ⟨z,step,count,path⟩ := low e allowed bound task proc fatal
    refine ⟨z,step,count,InitTls.runPrefix_map path ?_⟩
    rintro z' ⟨u,run,pc,rbp,end_,trap⟩
    have hlow := mmapErrorEnd end_
    obtain ⟨_,_,_,cert,_⟩ := hlow
    exact ⟨u,run,pc,rbp,CallsEnd.of_storeFault cert (fault u _ (mmapErrorEnd end_)) rfl,trap⟩

theorem InitTlsCall.Allocated.unmapped {tc : InitTlsCall} {s y addr mapped}
    (h : tc.Allocated s y addr mapped) : UnmappedKeptAllocating y.external mapped := by
  obtain ⟨_,_,_,rfl,_⟩ := h
  constructor
  · exact Nat.le_add_right _ _
  · intro page off old bounded _
    exact read_clearPages_outside _ _ _ _ _ bounded (fun inside => Nat.not_le_of_lt old inside.1)

theorem InitTls.MmapEntry.callerWord {img : Image KernelData} {tc : InitTlsCall} {s}
    {y : State img} {tid stack regs addr mapped out t}
    (start : InitTls.MmapEntry tc s y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 stack regs)
    (ok : InitTlsMappedOk s img.code tc)
    (alloc : tc.Allocated s y.machine addr mapped)
    (frame : CallsKeptApart mapped out t (fun task => {task with clearChildTid := s.threadListLock})
      (tc.staticWrites s ++ [(BitVec.ofNat 64 addr, (tc.tlsSize s).toNat)]))
    {a} (rd : Readable tc.mem a 8)
    (sep : ∀ w ∈ tc.staticWrites s, Apart tc.mem a 8 w.1 w.2) :
    Readable out a 8 ∧ memLoad out a 64 = memLoad tc.mem a 64 := by
  obtain ⟨sp,bk,old,_,_,_,prior,_⟩ := InitTls.allocated_space start pending ok.1 ok.2 alloc
  obtain ⟨aligned,low,empty,cover,pos⟩ := InitTls.allocated_geometry alloc ok.1.fits
  rw [old] at empty
  have below := Nat.le_trans low (show Syscalls.Memory.Range.taskSize ≤ Memory.userLimit by decide +kernel)
  have fresh := InitTls.fresh_block_apart sp empty pos aligned rfl cover below ok.1.fits.fresh
    rd.1 (.of_accessible rd.2)
  have same := CallsKeptApart.space frame (fun _ => rfl)
  obtain ⟨_,_,read,load⟩ := InitTls.allocatedGeometry start pending ok.1 ok.2 alloc
  refine ⟨⟨rd.1,(read rd).2.of_space same⟩,?_⟩
  have word := @load a 64 rd
  refine (frame.2 a rd.1 fun w hw => ?_).trans (word.trans (prior.2 a rd.1 sep))
  rcases List.mem_append.mp hw with static | block
  · have wr := (ok.1.written w static).1
    exact InitTls.fresh_apart sp empty pos rfl rd.1 wr.1
      (.of_accessible rd.2) (.of_accessible wr.2) (sep w static)
  · obtain rfl := List.mem_singleton.mp block
    exact fresh

open LibcStartMain.Generated.Fn.__init_libc in
theorem InitLibc.mappedTlsEntry {img : Image KernelData} {π πt : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (tlsEntry : img.entry "__init_tls" = some ⟨InitTls.Generated.Fn.__init_tls.fn,πt⟩)
    (G : Image.Instrs engineMachine img) (c : InitLibcCall)
    (ok : InitLibcMappedOk (InitLibcSyms.of π) img.code c) (stack : List (Frame KernelData)) :
    ∃ t n, Thread.enterFn img "__init_libc" c.args c.mem stack = some t ∧
      n ≤ 87 + 9*c.ctxSize ∧
      ∀ tid x, Running x tid t → Agrees G.lifting x → OnlyTask x.machine tid →
        NoExternalZombie x.machine.external →
        RunPrefix G tid (fun y => ∃ args m u, c.AtInitTls (InitLibcSyms.of π) args m ∧
          memLoad m (c.frame-8) 64 = π.pc code 59 ∧ UnmappedKept c.mem m ∧
          Thread.enterFn img "__init_tls" args m
            (.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack) = some u ∧
          Running y tid u) n x := by
  have hf := Image.func_of_entry entry
  have tf := Image.func_of_entry tlsEntry
  obtain ⟨n,u,args,m,bound,path,_,_,call,h,ret,_,_,_⟩ := InitLibc.toInitTls hf placed c ok stack
  let inner := Frame.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack
  let tls (k : KernelData) : Thread KernelData :=
    ⟨"__init_tls", 0, 0, ⟨args, InitTls.Generated.Fn.__init_tls.b0 πt, k⟩, inner⟩
  have ent (k : KernelData) : Thread.enterFn img "__init_tls" args k inner = some (tls k) :=
    (Thread.enterFn_of_func tf ..).trans (Thread.enter_of_blocks tf rfl ..)
  rw [ent m] at call
  have all := path.trans (.succ call (.zero (tls m)))
  have cells : UnmappedKept c.mem m := .of_steps all
  refine ⟨_, n+1, (Thread.enterFn_of_func hf ..).trans (Thread.enter_of_blocks hf rfl ..), ?_, ?_⟩
  · dsimp only [InitLibcCall.ctxSize]
    omega
  · intro tid x run ag one nz
    apply InitTls.runPrefix_map (InitTls.runPrefix_steps G ag run one nz (fun loc => loc _ _ 0 _ hf rfl) all)
    rintro y ⟨k, times, running⟩
    have expires : ExpiryKeeps (c.AtInitTls (InitLibcSyms.of π) args) :=
      fun _ _ _ _ _ tm found target armed old => old.expired _ _ tm found target armed
    have history : TimersExpired m k := times
    have tm := TimersExpired.memory history
    exact ⟨args,k,tls k,expires.along history h,(memLoad_of_memory tm.1 tm.2.1 ..).trans ret,
      (expiryKeeps_unmapped _).along history cells,ent k,running⟩

namespace InitTls

open Generated.Fn.__init_tls

theorem mappedCallerPrefix {img : Image KernelData} {π : Placement}
    (entry : img.entry "__init_tls" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (G : Image.Instrs engineMachine img) (c : InitTlsCall)
    (ok : InitTlsMappedOk (InitTlsSyms.of π) img.code c) (stack : List (Frame KernelData))
    {prior : Nat} {first tls : Thread KernelData} (before : StepsN img prior first tls)
    (tlsEntry : Thread.enterFn img "__init_tls" c.args c.mem stack = some tls)
    (localBody : ExpiryLocalImage img → ExpiryLocal img.code first.cursor.body)
    {x tid} (ha : Agrees G.lifting x) (hr : Running x tid first) (one : OnlyTask x.machine tid)
    (hz : NoExternalZombie x.machine.external) :
    ∃ n, n ≤ prior + 49 + 24*c.phdrs.length ∧ RunPrefix G tid (fun y =>
      ∃ regs, PendingCall y tid "__init_tls" 19 20 stack regs ∧ UnmappedKept c.mem y.machine.external ∧
        (Agrees G.lifting y ∧ OnlyTask y.machine tid ∧ NoExternalZombie y.machine.external) ∧
        MmapEntry c (InitTlsSyms.of π) y.machine.external tid regs) n x := by
  let s := InitTlsSyms.of π
  have hf := Image.func_of_entry entry
  obtain ⟨ok, _⟩ := ok
  have stk : (c.rsp-80,80) ∈ c.staticWrites s := List.mem_cons_self ..
  have global : (s.defaultStacksize,4) ∈ c.staticWrites s := by simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast]
  have lib : (s.libc+16,32) ∈ c.staticWrites s := by simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast]
  have main : (s.mainTls,48) ∈ c.staticWrites s := by simp [InitTlsCall.staticWrites,InitTlsCall.writes,List.dropLast]
  obtain ⟨n,w,m₀,bound,path,length,_,sp,wide,saved,rbx,ss,back,nextPage,loads⟩ :=
    prepareStorageNextPage placed stack entry c ok stk global lib main
  have large : ¬ (c.tlsSize s).toNat ≤ builtinTlsSize := Nat.not_le.mpr ok.fits.large
  rw [ite_eq_right large] at path
  let m := storeWords m₀ (preparationWords c s)
  let t : Thread KernelData := ⟨"__init_tls",0,0,⟨c.args,b0 π,c.mem⟩,stack⟩
  have start : Thread.enterFn img "__init_tls" c.args c.mem stack = some t :=
    (Thread.enterFn_of_func hf ..).trans (Thread.enter_of_blocks hf (b := 0) rfl ..)
  rw [start] at tlsEntry
  obtain rfl := Option.some.inj tlsEntry
  change StepsN img n t _ at path
  obtain ⟨v,raw,moves,enter,num,args,pres⟩ := mmapSetup hf w m stack
  have nominal := path.trans moves
  have unmapped : UnmappedKept c.mem m := .of_steps nominal
  have walked := runPrefix_steps G ha hr one hz localBody (before.trans nominal)
  refine ⟨(prior+(n+6))+1,by omega,runPrefix_then walked ?_⟩
  rintro y ag alone zombies ⟨k,times,run⟩
  have stable : ExpiryKeeps (TimersExpired m) := fun _ _ _ _ _ tm found timer armed e =>
    e.appendExpiry tm found timer armed
  obtain ⟨I,initial,consistent,done_,more,other,expires⟩ :=
    runPrefix_call G (th := ⟨"__init_tls",19,0,⟨v,b19 π,m⟩,stack⟩) (mmapSite entry)
      ag alone zombies stable times run enter
  refine ⟨I,initial,consistent,?_,more,other,expires⟩
  intro z atEnd
  obtain ⟨regs,k',pending⟩ := done_ z atEnd
  have sr : raw[4].get 64 = c.rsp-24 := (congrArg (Value.get 64) (pres.get 4 (by decide) (by decide))).trans sp
  have wr : raw[3] = ⟨64,raw[3].get 64⟩ := by rw [pres.get 3 (by decide) (by decide)]; exact wide
  have sv := saved.trans (pres.mono (smaller := [5,12,13,14,15,22,39,50,51,53]) (by decide))
  have ar := args.trans (congrArg tlsMmapArgs length)
  let mmapSaved : List (Fin Reg.count) := [3,4,5,12,13,14,15,22,39,50,51,53]
  have snap (i : Fin Reg.count) (hi : i ∈ mmapSaved) : regs[i] = raw[i] :=
    pending.live i i.isLt (by change Live (live 19) i; exact (by decide +kernel : ∀ j : Fin Reg.count, j ∈ mmapSaved → Live (live 19) j) i hi)
  have kept := (expiryKeeps_unmapped c.mem).along pending.ready unmapped
  have phase := UnmappedKept.phaseChanged pending.phase (pending.phase.current.symm.trans pending.pending.current)
  refine ⟨regs,pending.pending,kept.trans phase,(consistent 0 z atEnd),
    pending.number.trans num,(callArguments_of_live pending.live (by change ArgsLive (live 19); decide +kernel)).trans ar,
    ?_,?_,sv.trans ((show RegistersPreserved mmapSaved raw regs from snap).mono (by decide)),
    m,k',mappedPreparationMemory ok m₀ rbx ss back loads,(storeWords_nextPage ..).trans nextPage,pending.ready,pending.phase⟩
  · exact (congrArg (Value.get 64) (snap 4 (by decide))).trans sr
  · have eq : regs[3] = raw[3] := snap 3 (by decide)
    rwa [eq]

end InitTls

open LibcStartMain.Generated.Fn.__init_libc in
theorem InitLibc.mappedMmapPrefix {img : Image KernelData} {π πt ρ : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (tls : MappedTlsPlaced img π πt ρ) (G : Image.Instrs engineMachine img)
    (c : InitLibcCall) (ok : InitLibcMappedOk (InitLibcSyms.of π) img.code c)
    (stack : List (Frame KernelData)) {prior first lib}
    (before : StepsN img prior first lib)
    (libEntry : Thread.enterFn img "__init_libc" c.args c.mem stack = some lib)
    (localBody : ExpiryLocalImage img → ExpiryLocal img.code first.cursor.body) :
    let s := InitLibcSyms.of π
    let inner := Frame.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack
    ∃ args m, c.AtInitTls s args m ∧ memLoad m (c.frame-8) 64 = π.pc code 59 ∧
      (∃ b, m = {c.mem with backing := b}) ∧ LoadsKept c.mem c.mem m (c.writes s) ∧
      UnmappedKept c.mem m ∧
      ∀ tid x, Running x tid first → Agrees G.lifting x → OnlyTask x.machine tid →
        NoExternalZombie x.machine.external →
        ∃ n, n ≤ prior + 136 + 24*c.ctxSize ∧ RunPrefix G tid (fun y =>
          ∃ regs, PendingCall y tid "__init_tls" 19 20 inner regs ∧
            UnmappedKept m y.machine.external ∧
            (Agrees G.lifting y ∧ OnlyTask y.machine tid ∧ NoExternalZombie y.machine.external) ∧
            InitTls.MmapEntry ⟨args,m,c.phdrs⟩ s.tls y.machine.external tid regs) n x := by
  dsimp only
  have hf := Image.func_of_entry entry
  let inner := Frame.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack
  obtain ⟨n,u,args,m,bound,path,_,_,call,atTls,ret,back,loads,_⟩ :=
    InitLibc.toInitTls hf placed c ok stack
  have start := (Thread.enterFn_of_func hf c.args c.mem stack).trans
    (Thread.enter_of_blocks hf (b := 0) (body := b0 π) rfl ..)
  rw [start] at libEntry
  cases libEntry
  have tf := Image.func_of_entry tls.entry
  let target : Thread KernelData :=
    ⟨"__init_tls",0,0,⟨args,InitTls.Generated.Fn.__init_tls.b0 πt,m⟩,inner⟩
  have enter : Thread.enterFn img "__init_tls" args m inner = some target :=
    (Thread.enterFn_of_func tf ..).trans (Thread.enter_of_blocks tf rfl ..)
  rw [show Thread.enterFn img "__init_tls" args m _ = some target from enter] at call
  have pathToTls := path.trans (.succ call (.zero target))
  have kept : UnmappedKept c.mem m := .of_steps pathToTls
  refine ⟨args,m,atTls,ret,back,loads,kept,?_⟩
  intro tid x run agrees alone zombies
  have mapped := (ok.tls args m atTls).1
  change InitTlsMappedOk (InitTlsSyms.of π) img.code _ at mapped
  rw [← tls.syms] at mapped
  obtain ⟨k,hk,pending⟩ := InitTls.mappedCallerPrefix tls.entry tls.placed G
    ⟨args,m,c.phdrs⟩ mapped inner (before.trans pathToTls) enter localBody agrees run alone zombies
  rw [tls.syms] at pending
  refine ⟨k,?_,pending⟩
  dsimp only [InitLibcCall.ctxSize] at *
  omega

end LinuxUserProofs.Musl
