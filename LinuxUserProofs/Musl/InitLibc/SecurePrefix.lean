import LinuxUserProofs.Musl.InitLibc.SecureLoop

namespace LinuxUserProofs.Musl.InitLibc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_libc

private theorem pollAtSetup {c : InitLibcCall} {k : KernelData} {b : BackingStore}
    (h : SecurePollAt c k) (next : b.nextPage = k.backing.nextPage) :
    SecurePollAt c {k with backing := b} := by
  obtain ⟨table, rd, ht, targets, read⟩ := h.targets
  exact ⟨h.readable.of_space rfl (Nat.le_of_eq next.symm),
    ⟨h.access.1.withBacking next, h.access.2.withBacking next⟩, h.noFile, h.limit,
    table, rd, ht, targets, fun e he ctx => (readiness_run_withBacking b table e ctx).trans (read e he ctx)⟩

private theorem pollAtEntry {c : InitLibcCall} {k mid pending : KernelData} {tid}
    (before : SecurePollAt c k) (input : c.StdPollInput k) (calls : CallsReady k)
    (cur : k.current = some tid) {a : RawArguments} (args : c.PollArgs a)
    (hist : VM.TimersExpired k mid) (phase : PhaseChanged mid pending tid) :
    ∃ sp lim rd, PollReady pending a sp lim stdPollBytes rd := by
  obtain ⟨sp,lim,rd,h⟩ := before.ready args input calls.kvm.allKvmReferenced
  have keep : ExpiryKeeps (fun z => PollReady z a sp lim stdPollBytes rd) :=
    fun _ _ _ _ _ tm hf ht armed old => old.expiredKernel tm hf ht armed
  obtain ⟨task,p,found,held,held',rfl⟩ := phase
  exact ⟨sp,lim,rd,(keep.along hist h).setPhase ((TimersExpired.memory hist).2.2.1.trans cur) found held p held'⟩

private def PollReplyAt (cm : CodeMap) (c : InitLibcCall) (k : KernelData) (value : BitVec 64)
    (dst : KernelData) : Prop :=
  ∃ sp soft, ∃ rs : List FileOperations.PollReadiness, k.currentSpace? = some sp ∧
    Writable cm k c.frame 24 ∧ rs.length = 3 ∧ PollOutcome k sp c.frame.toNat soft rs value dst

private theorem pollPackets {cm : CodeMap} {c : InitLibcCall} {k : KernelData} {a : RawArguments}
    (args : c.PollArgs a) (wr : Writable cm k c.frame 24) {sp lim rd}
    (ready : PollReady k a sp lim stdPollBytes rd) (ans : List Answer) :
    (∃ e, Syscalls.execute k Poll.number a ans profileCpu = .error (.input e)) ∨
    ∃ value dst, PollReplyAt cm c k value dst ∧
      Syscalls.execute k Poll.number a ans profileCpu = .ok ⟨.returns value,dst,[]⟩ := by
  have count : (a.arg2.setWidth 32).toNat = 3 := by rw [args.2.1]; rfl
  obtain refused | ⟨val,dst,result,answer⟩ := poll_every (cpu := profileCpu) k a ans ready
  · exact .inl refused
  rw [args.1,count] at result
  exact .inr ⟨val,dst,⟨sp,_,_,ready.spaceFound,wr,by rw [List.length_map]; decide +kernel,result⟩,answer⟩

private theorem loadFrame {cm c k v dst} (r : PollReplyAt cm c k v dst) :
    LoadsKept k k dst [(c.frame,24)] := by
  obtain ⟨sp,soft,rs,sel,wr,len,h⟩ := r
  have n : 8 * rs.length = 24 := by omega
  intro q bits low away
  exact h.memLoad_apart sel (n ▸ wr.1) low (n ▸ away _ (.head _))

private theorem replyEffects {cm c k v dst} (r : PollReplyAt cm c k v dst) :
    dst.current = k.current ∧ dst.tasks = k.tasks ∧ dst.spaces = k.spaces ∧
    (∀ sp, k.currentSpace? = some sp → ∀ byte ∈ cm,
      Memory.byte sp dst.backing byte.1.toNat = Memory.byte sp k.backing byte.1.toNat) ∧
    dst.processes = k.processes ∧ armedCount dst ≤ armedCount k ∧ Errno.restartCode? v = none := by
  obtain ⟨sp,soft,rs,sel,wr,len,h⟩ := r
  obtain ⟨cur,tasks,spaces,code⟩ := h.memory_currentSpace sel (show Writable cm k c.frame (8*rs.length) by simpa only [len] using wr)
  obtain ⟨b,rfl⟩ := h.backing
  exact ⟨cur,tasks,spaces,code,rfl,Nat.le_refl _,h.restart (by omega)⟩


private theorem backingSpace {a b : KernelData} {store : BackingStore}
    (h : b = {a with backing := store}) : b.currentSpace? = a.currentSpace? := h ▸ rfl

private theorem callsBacking {k : KernelData} (b : BackingStore) (h : CallsReady k) :
    CallsReady {k with backing := b} := ⟨h.quiet,⟨h.kvm.files,h.kvm.vms⟩,h.noHandler⟩

theorem secureSegment_of_afterPoll (afterPoll : AfterPoll) : SecureSegment := by
  intro img π K L tid α obs Q acc budget c v k stack s entry placed rsp align rd wr flag poll op calls cur path apart files fatal ret crash
  obtain ⟨w,steps,number,args,regs⟩ := pollSetup (Image.func_of_entry entry) v k stack c rsp wr align
  let setup := pollSetupStore k c.frame
  obtain ⟨eq,next,keep⟩ := setupFrame wr.1
  have eq' : setup = {k with backing := setup.backing} := eq
  have space : setup.currentSpace? = k.currentSpace? := backingSpace eq'
  have setupPoll : SecurePollAt c setup := eq'.symm ▸ pollAtSetup poll next
  have setupInput := c.stdPollInput_of_words setupPoll.readable (pollSetupWords wr)
  have setupCalls : CallsReady setup := eq'.symm ▸ callsBacking setup.backing calls
  have setupPath := pathAfterPfd space keep path apart
  have oper : RepairReady s tid k := ⟨cur,calls.quiet,calls.noHandler tid,op,fatal⟩
  have setupOp : RepairReady s tid setup := by
    have h := op.withBacking next path (eq' ▸ setupPath)
    exact eq'.symm ▸ oper.backing h
  have setupFiles : InitLibcCall.SecureFilesKept c.mem setup := eq'.symm ▸ files
  have hf := Image.func_of_entry entry
  apply (CallsInvariant.steps (t := secureBlock 21 (b21 π) v k stack) (b := 39+budget+2)
    (fun loc => loc _ _ 21 _ hf rfl) steps ?_).mono (by omega)
  apply inlineRepair (budget := 39+budget) entry false stack w setup Poll.number number c.PollArgs
    (fun a h₁ h₂ h₃ => ⟨h₁.trans args.1,h₂.trans args.2.1,h₃.trans args.2.2⟩)
    (PollReplyAt img.code c)
  · intro mid pending a ha hist ph _
    have live := (setupOp.timers hist).phase ph
    obtain ⟨sp,lim,rd',ready⟩ := pollAtEntry setupPoll setupInput setupCalls setupOp.current ha hist ph
    obtain ⟨ans,val,run⟩ := poll_reply_exists pending a ready profileCpu
    have view := (PhaseChanged.memory ph (setupOp.timers hist).current).1.trans ((TimersExpired.memory hist).1.trans space)
    exact ⟨live.quiet,live.handler,⟨ans,val,pending,run⟩,pollPackets ha (writeAt view wr) ready⟩
  · exact fun _ _ _ => replyEffects
  · intro mid state a answers value dst scope out hist ph current params made run result retPhase rax preserved
    have midLive := setupOp.timers hist
    have live := midLive.phase ph
    have tm := TimersExpired.memory hist
    have pm := PhaseChanged.memory ph midLive.current
    have view := pm.1.trans tm.1
    have backing := pm.2.trans tm.2.1
    have sel := view.trans space
    have same := congrArg (fun o : Option AddressSpace => o.getD {}) sel
    obtain ⟨sp,lim,rd',ready⟩ := pollAtEntry setupPoll setupInput setupCalls setupOp.current params hist ph
    have count : (a.arg2.setWidth 32).toNat = 3 := by rw [params.2.1]; rfl
    have inp : c.StdPollInput state.external :=
      ⟨sp,ready.spaceFound,by simpa only [params.1,count] using ready.entries⟩
    have loadBefore := memLoad_of_memory view backing
    have pendingPath : CStringAt state.external s.devNull devNullPath := by
      refine ⟨readAt view setupPath.1,fun i hi => ⟨(setupPath.2.1 i hi).1,?_⟩,?_⟩
      · exact (loadBefore _ 8).trans (setupPath.2.1 i hi).2
      · exact (loadBefore _ 8).trans setupPath.2.2
    have kept := loadFrame result
    obtain ⟨_,_,_,_,_,_,h⟩ := result
    obtain ⟨b,hd⟩ := h.backing
    have dstView := backingSpace hd
    have dstPath := pathAfterPfd dstView kept pendingPath (Apart.of_space same apart)
    have dstOp : RepairReady s tid dst := by
      obtain rfl := hd
      exact live.backing (live.opens.withBacking h.nextPage pendingPath dstPath)
    have fr : BytesKeptApart k dst (c.secureWrites s) := by
      refine ⟨(congrArg (fun o : Option AddressSpace => o.getD {}) dstView).trans same,?_⟩
      intro q low away
      have sep := away (c.frame,24) (.head _)
      have eq1 := kept q 64 low (fun pair mem => by
        cases List.mem_singleton.mp mem; exact Apart.of_space same sep)
      exact eq1.trans ((loadBefore _ _).trans (keep q 64 low (fun pair mem => by
        cases List.mem_singleton.mp mem; exact sep)))
    have endMem := PhaseChanged.memory retPhase dstOp.current
    have endFiles := phaseFiles dstOp.current (InitLibcCall.SecureFilesKept.refl dst) retPhase
    have pollFrom : CallsKeptApart k state.external tid id [(c.frame,24)] :=
      wrapper_before_call ⟨⟨_,eq'⟩,fun q low apart => keep q 64 low apart⟩ hist ph setupOp.current
    apply afterPoll acc budget c v k stack scope out (state,.reply answers) value dst entry placed
      ⟨a,params,made,answers,rfl,run⟩ inp (phaseFiles midLive.current (carryFiles setupFiles hist) ph).1
    · exact congrArg (Value.get 64) rax
    · exact (congrArg (Value.get 64) (preserved.get 7 (by decide) (by decide))).trans args.1
    · exact (congrArg (Value.get 64) ((preserved.get 4 (by decide) (by decide)).trans
        (regs.get 4 (by decide) (by decide)))).trans rsp
    · exact (regs.mono (fun i hi => List.mem_cons_of_mem _ hi)).trans
        (preserved.mono (by decide +kernel))
    · exact dstOp.phase retPhase
    · exact endMem.1
    · exact endMem.2
    · exact endFiles.2
    · exact endFiles.1
    · exact CallsKeptApart.of_phase retPhase dstOp.current
    · exact readAt (dstView.trans sel) rd
    · exact writeAt (dstView.trans sel) flag
    · exact fr
    · exact c.missingStdFds_le_nvalCount inp params ready (writeAt sel wr) run
    · intro w' out suffix task rsp' saved' writes flag' fds found lock done_ ⟨rest,eq⟩
      exact ret w' out suffix task rsp' saved' writes flag' fds found lock done_ ⟨_,rest,eq,pollFrom⟩
    · intro fromOpen w' out suffix task proc solo group signal lock failed ⟨rest,eq⟩
      exact crash fromOpen w' out suffix task proc solo group signal lock failed ⟨_,rest,eq,pollFrom⟩

end LinuxUserProofs.Musl.InitLibc
