import LinuxUserProofs.VM.AllocationCursor
import LinuxUserProofs.Musl.InitTls
import LinuxUserProofs.Musl.Program

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM

theorem arrayFnSpec_nextPage {img : Image KernelData} {f : Sym} {code h}
    (contract : Satisfies img f (arrayFnSpec code h)) :
    Satisfies img f { arrayFnSpec code h with
      post := fun c o => (arrayFnSpec code h).post c o ∧ o.store.backing.nextPage = c.2.backing.nextPage } := by
  intro c args m pre
  obtain ⟨t, o, enter, run, post⟩ := contract c args m pre
  refine ⟨t, o, enter, run, post, ?_⟩
  rw [exec_nextPage run, Thread.enterFn_store enter, pre.2.1]

def tlsReply (r : KernelState × Decision) : Prop :=
  r.2 = .reply [] ∧
    (MadeCall r.1 ArchPrctl.number (fun a => a.arg1 = 0x1002) ∨
      MadeCall r.1 SetTidAddress.number (fun _ => True))

theorem madeCall_entry {s : KernelState} {tid task e n P}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .syscall e) (made : MadeCall s n P) :
    e.context.get .rax &&& 0xffffffff = n ∧ P (Engine.syscallArguments e.context) := by
  obtain ⟨t, ref, hr, num, args⟩ := made
  obtain rfl := Option.some.inj (ref.selected.symm.trans current)
  obtain ⟨ref', hr', _, he⟩ := pendingSyscall?_of current found phase
  obtain rfl := Option.some.inj (hr'.symm.trans hr)
  rw [he, syscallNumber_eq] at num
  exact ⟨num, he ▸ args⟩

theorem tlsReply_store {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {tid f site cont stack regs} {y z : VM.State img} {answers u}
    (agrees : Agrees L y) (pending : PendingCall y tid f site cont stack regs)
    (ready : CallsReady y.machine.external) (good : tlsReply (y.machine, .reply answers))
    (step : (linuxUserVM img K).step y (.reply answers) = .next z []) (run : Running z tid u) :
    CallsReady u.cursor.store ∧ u.cursor.store.currentSpace? = y.machine.external.currentSpace? ∧
      u.cursor.store.backing = y.machine.external.backing := by
  obtain ⟨eq, made⟩ := good
  cases Decision.reply.inj eq
  obtain ⟨task, e, found, phase, _, _, _⟩ := pending.entry
  have current := pending.current
  have quiet := ready.quiet.task current found
  obtain ⟨rt, lookup, user⟩ := run.user
  have store := ((agrees.reply step).tasks _ _ run.position).user lookup user
  rw [store.2.2.2.2.2]
  have resume (k : KernelData) (task' : Task) (e' : SyscallEntry) (v : BitVec 64)
      (exec : Syscalls.execute y.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) [] profileCpu = .ok ⟨.returns v, k, []⟩)
      (cur : k.current = some tid) (look : k.task? tid = some task') (ph : task'.phase = .syscall e')
      (rdy : CallsReady k) (space : k.currentSpace? = y.machine.external.currentSpace?)
      (backing : k.backing = y.machine.external.backing) :
      CallsReady z.machine.external ∧ z.machine.external.currentSpace? = y.machine.external.currentSpace? ∧
        z.machine.external.backing = y.machine.external.backing := by
    have restart := engine_reply_restart current found phase quiet.filters exec rfl
      (step_next step).1
    have returnedQuiet := rdy.quiet.task cur look
    have next := engine_reply_returns y.machine tid task task' e e' [] _ v current found phase
      quiet.filters exec rfl restart cur look ph returnedQuiet.signals returnedQuiet.notify returnedQuiet.noRseq.areasKept
    have same := (step_next step).1.symm.trans next
    injection same with machine
    rw [machine]
    have changePhase : PhaseChanged k (k.setTask tid {task' with phase := .user}) tid :=
      ⟨task', .user, look, by simp [Task.heldWait, ph], rfl, rfl⟩
    exact ⟨rdy.phase changePhase, (currentSpace_setTask k tid task' {task' with phase := .user}
      cur look rfl).trans space, backing⟩
  rcases made with fs | tidCall
  · obtain ⟨num, arg⟩ := madeCall_entry current found phase fs
    let args := Engine.syscallArguments e.context
    have option : args.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by
      change (Engine.syscallArguments e.context).arg1.setWidth 32 = _
      rw [show (Engine.syscallArguments e.context).arg1 = 0x1002 from arg]
      rfl
    by_cases low : args.arg2.toNat < Syscalls.Memory.Range.taskSize
    · let e' := withFS e args.arg2
      let task' := {task with phase := .syscall e'}
      have changed : PhaseChanged y.machine.external (y.machine.external.setTask tid task') tid :=
        ⟨task, .syscall e', found, by simp [Task.heldWait, phase], rfl, rfl⟩
      apply resume (y.machine.external.setTask tid task') task' e' 0 _ current (by simp [task?_setTask]) rfl (ready.phase changed)
        (currentSpace_setTask _ tid task task' current found rfl) rfl
      rw [num]
      exact archPrctl_setFS _ _ _ _ _ current found phase option low ready.kvm.allKvmReferenced
    · apply resume _ task e Errno.EPERM.result _ current found phase ready rfl rfl
      rw [num, archPrctl_setFS_eperm_exact _ _ _ option (Nat.le_of_not_gt low) ready.kvm,
        ite_eq_left rfl]
      simp [KernelData.currentTask?, current, found]
  · obtain ⟨num, _⟩ := madeCall_entry current found phase tidCall
    let addr := (Engine.syscallArguments e.context).arg1
    let task' := {task with clearChildTid := addr}
    have set : ClearChildTidSet y.machine.external (y.machine.external.setTask tid task') tid addr :=
      ⟨task, found, rfl⟩
    apply resume (y.machine.external.setTask tid task') task' e (BitVec.ofNat 64 tid.val) _ current (by simp [task?_setTask]) phase
      ⟨set.currentQuiet ready.quiet, set.noKvm ready.kvm,
        fun t a hit => ready.noHandler t a (set.handlerAt.mp hit)⟩
      (currentSpace_setTask _ tid task task' current found rfl) rfl
    rw [num, setTidAddress_exact _ _ _ _ _ current found ready.kvm, ite_eq_left rfl]

theorem initTlsSpec_nextPage {img : Image KernelData} {s : InitTlsSyms} {code : CodeMap}
    (contract : SatisfiesCalls img "__init_tls" (initTlsSpec s code)) :
    SatisfiesCalls img "__init_tls" ((initTlsSpec s code).withReturnStore
      fun c k => k.backing.nextPage = c.mem.backing.nextPage) := by
  let H := fun (c : InitTlsCall) (k : KernelData) =>
    CallsReady k ∧ k.backing.nextPage = c.mem.backing.nextPage
  apply contract.withReturnStore H _ (fun _ _ hk => hk.2) tlsReply
  · rintro c args m ⟨_, rfl, ok⟩
    exact ⟨ok.ready, rfl⟩
  · intro c n op args k k' v he hk
    have eq := op_eval_backing _ _ _ _ _ _ he
    have page := opsKeep_nextPage _ _ op args k k' v he hk.2
    refine ⟨?_, page⟩
    rw [eq]
    exact hk.1.withBacking
  · intro c k file opened st dl tm hf ht hd hk
    exact ⟨CallsReady.expiryKeeps _ _ _ _ _ _ hf ht hd hk.1, hk.2⟩
  · rintro c o rs ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,z,rfl,fs,tid⟩ r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · obtain ⟨t, ref, found, nr, opt, _⟩ := fs
      exact ⟨rfl, .inl ⟨t, ref, found, nr, opt⟩⟩
    · obtain ⟨t, ref, found, nr, _⟩ := tid
      exact ⟨rfl, .inr ⟨t, ref, found, nr, trivial⟩⟩
  · intro c K L tid args F sym site cont stack P y regs k ans z u hc hz hr good hk
    obtain ⟨ready, _, backing⟩ := tlsReply_store hc.agrees hc.pending (hk.1.phase hc.phase) good hz hr
    exact ⟨ready, (congrArg BackingStore.nextPage backing).trans
      ((congrArg (fun m : KernelData => m.backing.nextPage) hc.phase.eq_tasks).trans hk.2)⟩

end LinuxUserProofs.Musl
