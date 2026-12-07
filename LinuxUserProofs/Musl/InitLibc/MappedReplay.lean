import LinuxUserProofs.Musl.InitLibc.MappedTail

namespace LinuxUserProofs.Musl

open X86Proofs.Lift X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open InitLibc

theorem InitTls.MmapEntry.allocatingFrame {img : Image KernelData} {tc : InitTlsCall} {s}
    {y : State img} {tid regs inner addr mapped entry out}
    (start : InitTls.MmapEntry tc s y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (ok : InitTlsMappedOk s img.code tc)
    (prior : UnmappedKept entry tc.mem) (header : UnmappedKept tc.mem y.machine.external)
    (alloc : tc.Allocated s y.machine addr mapped) (after : UnmappedKept mapped out) :
    UnmappedKeptAllocating entry out := by
  obtain ⟨space,_,old,_,_,_,_,_⟩ := InitTls.allocated_space start pending ok.1 ok.2 alloc
  obtain ⟨_,_,empty,_,pos⟩ := InitTls.allocated_geometry alloc ok.1.fits
  rw [old] at empty
  have pre := prior.trans header
  have allocated := alloc.unmapped
  constructor
  · rw [after.2.1, ← pre.2.1]; exact allocated.1
  · intro page off before bounded unreachable
    have oldPage : page < tc.mem.backing.nextPage := prior.2.1.symm ▸ before
    have atCall : ∀ x, Memory.location (Memory.space y.machine.external) x ≠ some (page,off) := by
      rw [pre.1]; exact unreachable
    have atBlock : ∀ x, Memory.location (Memory.space mapped) x ≠ some (page,off) := by
      rw [space]
      intro x found
      exact unreachable x (prior.1 ▸ InitTls.location_before_fresh empty pos oldPage found)
    exact (after.2.2 page off bounded atBlock).trans
      ((allocated.2 page off (pre.2.1.symm ▸ before) bounded atCall).trans
        (pre.2.2 page off bounded unreachable))

theorem InitTls.MmapEntry.returnFrame {img : Image KernelData} {tc : InitTlsCall} {s}
    {y z : State img} {tid regs inner addr mapped v π K} {L : Lifting img K}
    {o : Output Value KernelData Reg.count} {rs}
    (start : InitTls.MmapEntry tc s y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (ok : InitTlsMappedOk s img.code tc)
    (alloc : tc.Allocated s y.machine addr mapped)
    (call : CallReturns L y [.value addr] tid "__init_tls" 20 inner
      (InitTls.Generated.Fn.__init_tls.b20 π) mapped v z)
    (post : (initTlsMappedSpec img s).post tc o ((y.machine,.reply [.value addr]) :: rs))
    (hist : ReplyHistory img rs z.machine.external o.store) :
    UnmappedKept mapped o.store ∧ ∃ t, tc.mem.current = some t ∧
      CallsKeptApart mapped o.store t (fun task => {task with clearChildTid := s.threadListLock})
        (tc.staticWrites s ++ [(BitVec.ofNat 64 addr,(tc.tlsSize s).toNat)]) := by
  obtain ⟨a,m,st,fs,tidCall,other,eq,arch,set,returned⟩ := post
  cases eq
  obtain rfl : m = mapped := other.2.2.2.1.trans alloc.2.2.2.1.symm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,cur,frame,_⟩ := returned
  obtain ⟨_,_,_,current,_,ready,_,_⟩ := InitTls.allocated_space start pending ok.1 ok.2 alloc
  refine ⟨(UnmappedKept.phaseChanged call.store current).trans (hist.tls (ready.phase call.store) ?_),
    t,cur,frame⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨t,ref,found,nr,opt,_⟩ := arch
    exact ⟨rfl,.inl ⟨t,ref,found,nr,opt⟩⟩
  · obtain ⟨t,ref,found,nr,_⟩ := set
    exact ⟨rfl,.inr ⟨t,ref,found,nr,trivial⟩⟩

theorem InitTlsCall.Allocated.returnEntry {img : Image KernelData} {tc : InitTlsCall} {s}
    {y z : State img} {tid inner addr mapped v π K rs out} {L : Lifting img K}
    (alloc : tc.Allocated s y.machine addr mapped)
    (call : CallReturns L y [.value addr] tid "__init_tls" 20 inner
      (InitTls.Generated.Fn.__init_tls.b20 π) mapped v z)
    (one : OnlyTask y.machine tid) (h : ReplyHistory img rs z.machine.external out) :
    CallsTaskEntry out tid := by
  have same : mapped.tasks = y.machine.external.tasks := by rw [alloc.2.2.2.1]; rfl
  exact h.taskEntry ⟨call.running.current,call.onlyTask same one⟩

theorem InitLibcCall.CallerFrame.mappedPreserved {img : Image KernelData} {c : InitLibcCall}
    {s : InitLibcSyms} {words args m} {y : State img} {tid regs inner addr mapped tlsOut out log P}
    (h : c.CallerFrame s words (fun t => t.staticWrites s.tls))
    (ok : InitLibcMappedOk s img.code c) (atTls : c.AtInitTls s args m)
    (start : InitTls.MmapEntry ⟨args,m,c.phdrs⟩ s.tls y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (alloc : (InitTlsCall.mk args m c.phdrs).Allocated s.tls y.machine addr mapped)
    (tlsFrame : CallsKeptApart mapped tlsOut tid (fun task => {task with clearChildTid := s.tls.threadListLock})
      ((InitTlsCall.mk args m c.phdrs).staticWrites s.tls ++
       [(BitVec.ofNat 64 addr, ((InitTlsCall.mk args m c.phdrs).tlsSize s.tls).toNat)]))
    (post : c.Returned s P out log) (pinned : ∀ tc o rs, P tc o rs → o.store = tlsOut) :
    ∀ a ∈ words, Readable c.mem a 8 →
      Readable out.store a 8 ∧ memLoad out.store a 64 = memLoad c.mem a 64 := by
  intro a ha read
  obtain ⟨b,kb,times⟩ := atTls.kept
  have tm := TimersExpired.memory times
  have sp := (congrArg (fun x => x.getD {}) tm.1).trans kb.space
  have atM : Readable m a 8 := ⟨read.1,read.2.of_space sp⟩
  let tc := InitTlsCall.mk args m c.phdrs
  have tok := (ok.tls args m atTls).1
  obtain ⟨rd,load⟩ := start.callerWord pending tok alloc tlsFrame atM (h.tlsWrites args m atTls a ha)
  have old := (memLoad_of_memory tm.1 tm.2.1 a 64).trans (kb.2 a read.1 (h.prefixWrites a ha))
  obtain ⟨ms,_,space,_,_,_,_,_⟩ := InitTls.allocated_space start pending tok.1 tok.2 alloc
  obtain ⟨_,_,empty,_,pos⟩ := InitTls.allocated_geometry alloc tok.1.fits
  rw [space] at empty
  have after := CallsKeptApart.space tlsFrame (fun _ => rfl)
  have apart (w : Range) (hw : w ∈ c.writes s ++ c.secureWrites s) (sep : Apart c.mem a 8 w.1 w.2) :
      Apart tlsOut a 8 w.1 w.2 := by
    have wr := (ok.written w hw).1
    exact (InitTls.fresh_apart ms empty pos (m := m) rfl read.1 wr.1
      (.of_accessible atM.2) (.of_accessible (wr.2.of_space sp)) (sep.of_space sp)).of_space after
  have slot : (c.frame - 8,8) ∈ c.writes s := by simp [InitLibcCall.writes]
  have atSlot := apart _ (List.mem_append_left _ slot) (h.prefixWrites a ha _ slot)
  obtain ⟨_,_,_,_,_,aa,mm,o,rs,_,hit,_,branch⟩ := post
  have pin := pinned _ _ _ hit
  rw [pin] at branch
  rcases branch with ⟨_,_,_,rest⟩ | ⟨secure,_,bytes,_⟩
  · have last := CallsKeptApart.space rest (fun _ => rfl)
    exact ⟨⟨rd.1,rd.2.of_space last⟩,(rest.2 a read.1 (fun w hw => List.mem_singleton.mp hw ▸ atSlot)).trans
      (load.trans old)⟩
  · refine ⟨⟨rd.1,rd.2.of_space bytes.1⟩,(bytes.2 a read.1 ?_).trans (load.trans old)⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact atSlot
    · exact apart w (List.mem_append_right _ hw) (h.secure secure a ha _ hw)

theorem InitLibc.mappedReturnReplay {img : Image KernelData} {c : InitLibcCall}
    {s : InitLibcSyms} {args m} {y z : State img} {tid regs inner addr mapped v π K} {L : Lifting img K}
    {tlsOut out : Output Value KernelData Reg.count} {fsTid rest P}
    (ok : InitLibcMappedOk s img.code c) (atTls : c.AtInitTls s args m)
    (back : ∃ bk, m = {c.mem with backing := bk})
    (loads : LoadsKept c.mem c.mem m (c.writes s))
    (start : InitTls.MmapEntry ⟨args,m,c.phdrs⟩ s.tls y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs)
    (one : OnlyTask y.machine tid) (prior : UnmappedKept c.mem m)
    (header : UnmappedKept m y.machine.external)
    (alloc : (InitTlsCall.mk args m c.phdrs).Allocated s.tls y.machine addr mapped)
    (call : CallReturns L y [.value addr] tid "__init_tls" 20 inner
      (InitTls.Generated.Fn.__init_tls.b20 π) mapped v z)
    (tls : (initTlsMappedSpec img s.tls).post ⟨args,m,c.phdrs⟩ tlsOut
      ((y.machine,.reply [.value addr]) :: fsTid))
    (tlsHist : ReplyHistory img fsTid z.machine.external tlsOut.store)
    (libc : c.Returned s P out (((y.machine,.reply [.value addr]) :: fsTid) ++ rest))
    (pin : ∀ tc o rs, P tc o rs → o.store = tlsOut.store ∧ rs = (y.machine,.reply [.value addr]) :: fsTid)
    (libcHist : ReplyHistory img rest tlsOut.store out.store) :
    UnmappedKeptAllocating c.mem out.store ∧ CallsTaskEntry out.store tid ∧
      ∀ ws, c.CallerFrame s ws (fun t => t.staticWrites s.tls) → ∀ a ∈ ws, Readable c.mem a 8 →
        Readable out.store a 8 ∧ memLoad out.store a 64 = memLoad c.mem a 64 := by
  have tok := (ok.tls args m atTls).1
  obtain ⟨tlsKept,t,current,frame⟩ := start.returnFrame pending tok alloc call tls tlsHist
  have entered := (start.kernel pending.current tok.1 tok.2).2.2.2.2.2
  cases Option.some.inj (current.symm.trans entered)
  have after := libcHist.startupReturn libc pin
    (ok.written _ (List.mem_append_right _ (.head _))).1.1
    (fun secure _ t poll next _ => mappedPollKernel atTls back loads ok secure start pending alloc tls rfl tlsKept.2.1 poll next)
  exact ⟨start.allocatingFrame pending tok prior header alloc (tlsKept.trans after),
    libcHist.taskEntry (alloc.returnEntry call one tlsHist),
    fun _ h => h.mappedPreserved ok atTls start pending alloc frame libc (fun tc o rs hp => (pin tc o rs hp).1)⟩

open LibcStartMain.Generated.Fn.__init_libc in
theorem InitLibc.mappedAfterTlsReplay {img : Image KernelData} {π πt : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    {c : InitLibcCall} (ok : InitLibcMappedOk (InitLibcSyms.of π) img.code c)
    (source : Satisfies img "__init_ssp" (arrayFnSpec img.code emptyFootprint))
    {cap} (bound : InitSspBounded img π cap) (stack : List (Frame KernelData))
    {args m} (atTls : c.AtInitTls (InitLibcSyms.of π) args m) (back : ∃ bk, m = {c.mem with backing := bk})
    (loads : LoadsKept c.mem c.mem m (c.writes (InitLibcSyms.of π)))
    {y z : State img} {tid regs inner addr mapped v K} {L : Lifting img K} {o fsTid}
    (start : InitTls.MmapEntry ⟨args,m,c.phdrs⟩ (InitTlsSyms.of π) y.machine.external tid regs)
    (pending : PendingCall y tid "__init_tls" 19 20 inner regs) (one : OnlyTask y.machine tid)
    (prior : UnmappedKept c.mem m) (header : UnmappedKept m y.machine.external)
    (alloc : (InitTlsCall.mk args m c.phdrs).Allocated (InitTlsSyms.of π) y.machine addr mapped)
    (call : CallReturns L y [.value addr] tid "__init_tls" 20 inner
      (InitTls.Generated.Fn.__init_tls.b20 πt) mapped v z)
    (tls : (initTlsMappedSpec img (InitTlsSyms.of π)).post ⟨args,m,c.phdrs⟩ o
      ((y.machine,.reply [.value addr]) :: fsTid))
    (hist : ReplyHistory img fsTid z.machine.external o.store)
    {ws} (frame : c.CallerFrame (InitLibcSyms.of π) ws (fun tc => tc.staticWrites (InitTlsSyms.of π)))
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α)
    {R : List α → Thread KernelData → Prop} {b : Nat}
    (onReturn : ∀ out rs u, ReturnThread img stack out u →
      (initLibcMappedSpec img (InitLibcSyms.of π)).post c out rs →
      UnmappedKeptAllocating c.mem out.store → CallsTaskEntry out.store tid →
      (∀ a ∈ ws, Readable c.mem a 8 → Readable out.store a 8 ∧ memLoad out.store a 64 = memLoad c.mem a 64) →
      CallsStep L tid obs R (CallsSegment L tid obs R) b (acc ++ callsObserved obs rs) u)
    (onCrash : ∀ u rs, c.Crashed img (InitLibcSyms.of π) (initTlsMappedSpec img (InitTlsSyms.of π)).post tid u rs →
      R (acc ++ callsObserved obs rs) u) :
    CallsSegment L tid obs R (2 + (cap + 1 + (9+52)) + b)
      (acc ++ callsObserved obs ((y.machine,.reply [.value addr]) :: fsTid))
      ⟨"__init_libc",19,0,⟨o.values,b19 π,o.store⟩,stack⟩ := by
  let first := (y.machine,Decision.reply [.value addr]) :: fsTid
  let base := (initTlsMappedSpec img (InitTlsSyms.of π)).post
  let P := fun tc out rs => base tc out rs ∧ out = o ∧ rs = first
  let S : VM.CallsSpec := {
    Ctx := Unit
    pre := fun _ _ _ => True
    post := fun _ => c.Returned (InitLibcSyms.of π) P
    exit := fun _ => c.Crashed img (InitLibcSyms.of π) P }
  have cursor := (start.returnFrame pending (ok.tls args m atTls).1 alloc call tls hist).1.2.1
  let record := fun (k : KernelState) (d : Decision) => [(k,d)]
  have run := mappedAfterTls entry placed c ok source bound stack atTls back loads start pending alloc tls rfl cursor
    (S := S) (sc := ()) (tlsPost := P) ⟨tls,rfl,rfl⟩ (fun _ _ h => h) (fun _ _ _ h => h)
    (L := L) (obs := record) (acc := [])
  have segment : CallsSegment L tid record (CallsEnd (K := K) img S () stack tid record []) (2 + (cap + 1 + (9+52))) first
      ⟨"__init_libc",19,0,⟨o.values,b19 π,o.store⟩,stack⟩ := by simpa [record,callsObserved] using run
  apply replayThenNext (prior := first) segment obs acc
  rintro rest u (⟨F,out,rs,hf,last,st,done,post,eq⟩ | ⟨_,rs,crash,eq⟩) history
  · obtain rfl : first ++ rest = rs := by simpa [record,callsObserved] using eq
    have facts := mappedReturnReplay ok atTls back loads start pending one prior header alloc call tls hist
      (P := P) post (fun _ _ _ h => ⟨congrArg Output.store h.2.1,h.2.2⟩) (history.returned done)
    obtain ⟨r,vs,tag,globals,tidSet,a,m',o',rs',reach,p,restPost⟩ := post
    exact onReturn out _ u ⟨F,hf,last,st,done⟩
      ⟨r,vs,tag,globals,tidSet,a,m',o',rs',reach,p.1,restPost⟩ facts.1 facts.2.1 (facts.2.2 _ frame)
  · obtain rfl : first ++ rest = rs := by simpa [record,callsObserved] using eq
    obtain ⟨halt,sec,a,m',o',rs',reach,p,restPost⟩ := crash
    exact .stop (onCrash _ _ ⟨halt,sec,a,m',o',rs',reach,p.1,restPost⟩)

theorem InitTlsMappedReplies.handoffReplay {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {tc s π ρ tid inner n y} (h : InitTlsMappedReplies G tc s π ρ tid inner n y)
    {S : VM.CallsSpec true} {sc : S.Ctx} {stack b}
    (onFault : ∀ u rs, TlsMmapLowFault G.knows img tc s tid u rs → S.fault G.knows sc tid u rs)
    (onExit : ∀ u rs, (initTlsMappedSpec img s).exit tc tid u rs → S.exit sc tid u rs)
    (tail : ∀ addr mapped v z, tc.Allocated s y.machine addr mapped →
      CallReturns G.lifting y [.value addr] tid "__init_tls" 20 inner
        (InitTls.Generated.Fn.__init_tls.b20 π) mapped v z →
      ∀ o rs u, ReturnThread img inner o u →
        (initTlsMappedSpec img s).post tc o ((y.machine,.reply [.value addr]) :: rs) →
        ReplyHistory img rs z.machine.external o.store →
        ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
        CallsStep G.lifting tid obs (CallsEnd (K := G.knows) img S sc stack tid obs acc)
          (CallsSegment G.lifting tid obs (CallsEnd (K := G.knows) img S sc stack tid obs acc)) b
          (acc ++ callsObserved obs ((y.machine,.reply [.value addr]) :: rs)) u) :
    MappedTlsHandoff G S sc stack tc s π ρ tid inner (n+b) y := by
  obtain ⟨regs,hp,number,args,success,low,enomem⟩ := h
  refine ⟨regs,hp,number,args,?_,?_,enomem⟩
  · intro addr a sp candidate valid
    obtain ⟨mapped,v,z,alloc,ret,call,run⟩ := success addr candidate valid
    refine ⟨mapped,v,z,alloc,ret,call,?_⟩
    intro α obs acc
    let record := fun (st : KernelState) (d : Decision) => [(st,d)]
    let first := (y.machine,Decision.reply [.value addr])
    rw [show obs y.machine (.reply [.value addr]) = callsObserved obs [first] by simp [callsObserved,first]]
    apply replayThenNext (prior := [first]) (run _ record []) obs acc
    rintro rs u ⟨ended,_⟩ hist
    rcases ended with (⟨F,o,log,hf,last,hs,hout,post,eq⟩ | ⟨stop,log,post,eq⟩) | ⟨fault,log,post,eq⟩
    · obtain rfl : first :: rs = log := by simpa [record,callsObserved] using eq
      exact tail addr mapped v z alloc call o _ u ⟨F,hf,last,hs,hout⟩ post (hist.returned hout) α obs acc
    · obtain rfl : first :: rs = log := by simpa [record,callsObserved] using eq
      exact .stop (.inl (.inr ⟨stop,_,onExit u _ post,rfl⟩))
    · obtain ⟨_,_,_,_,shape,_⟩ := post
      simp [record,callsObserved,first,shape] at eq
  · intro e allowed bound task proc fatal
    obtain ⟨z,step,count,path⟩ := low e allowed bound task proc fatal
    refine ⟨z,step,count,InitTls.runPrefix_map path ?_⟩
    rintro z' ⟨u,run,pc,rbp,end_,trap⟩
    rcases end_ with (⟨_,o,rs,_,_,_,_,post,trace⟩ | ⟨_,rs,post,trace⟩) | ⟨cert,rs,post,trace⟩
    · obtain ⟨_,_,_,_,_,_,rfl,_⟩ := post
      simp [callsObserved] at trace
    · obtain ⟨_,_,_,_,_,_,rfl,_⟩ := post
      simp [callsObserved] at trace
    · exact ⟨u,run,pc,rbp, .inr ⟨.of_current cert,rs,onFault _ _ post,trace⟩,trap⟩

end LinuxUserProofs.Musl
