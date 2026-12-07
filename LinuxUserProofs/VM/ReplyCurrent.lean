import LinuxUserProofs.VM.CallSteps

namespace LinuxUserProofs.VM
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Syscall

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {x : State img}
  {t : Tid} {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {regs : Values Value Reg.count}

theorem PendingCall.reply_memory_ok_currentSpace (h : Agrees L x) {n a : BitVec 64} {F : Func KernelData}
    {body : Body KernelData} (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = n)
    {answers : List Syscalls.Answer} {value : BitVec 64} {k' : KernelData}
    (hok : Syscalls.execute x.machine.external n (callArguments regs) answers profileCpu =
      .ok ⟨.returns value, k', []⟩) (hrestart : Syscalls.Errno.restartCode? value = none)
    (hmemory : k'.current = x.machine.external.current ∧ k'.tasks = x.machine.external.tasks ∧
      k'.spaces = x.machine.external.spaces ∧ (∀ space, x.machine.external.currentSpace? = some space → ∀ b ∈ img.code,
        Memory.byte space k'.backing b.1.toNat = Memory.byte space x.machine.external.backing b.1.toNat))
    (hprocesses : k'.processes = x.machine.external.processes)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a) :
    ∃ scope z, ReturnedRegs regs value scope ∧
      CallReturns L x answers t f cont s body k' scope z := by
  obtain ⟨task, e, htask, hphase, hnum, hargs, hcont⟩ := hp.entry
  have hrip : (e.complete value).RIP = a := by
    have := (hcont value).1
    rw [haddr, Option.some.injEq] at this
    exact this.symm
  have hq := hquiet.task hp.current htask
  obtain ⟨hkcurrent, hktasks, hkspaces, hkcode⟩ := hmemory
  have look (u : Tid) : k'.task? u = x.machine.external.task? u := by
    unfold KernelData.task?
    rw [hktasks]
  have current := hkcurrent.trans hp.current
  have found := (look t).trans htask
  let out := k'.setTask t {task with phase := .user}
  have engine := engine_reply_returns x.machine t task task e e answers ⟨.returns value,k',[]⟩ value
    hp.current htask hphase hq.filters (by rw [hnum,hargs,hnumber]; exact hok)
    rfl hrestart current found hphase hq.signals hq.notify (hq.noRseq.of_tasks hktasks).areasKept
  have noHandler : ¬HandlerAt k' t a :=
    fun bad => hhandler ((HandlerAt.congr (k₀ := x.machine.external) (k := k') (by rw [look]) hprocesses).mp bad)
  have step : ReplyReturns L x answers t f cont s body task e value k' := by
    refine h.reply_returns_currentSpace (task' := {task with phase := .user}) hp.current
      hp.position htask engine current (by rw [task?_setTask]; simp) rfl rfl ?_ ?_
      (hcont value).1 (hcont value).2.1 hF hb (hrip ▸ hhandler) ?_
    · intro u other
      rw [task?_setTask, ite_eq_right (Ne.symm other), look]
    · rintro ⟨space, selected, code⟩
      have sel : x.machine.external.currentSpace? = some space := by
        simpa only [KernelData.currentSpace?,KernelData.currentTask?,hp.current,Option.bind_some,htask] using selected
      refine ⟨space, ?_, fun b member => ?_⟩
      · change k'.space? task.space = some space
        unfold KernelData.space? at selected ⊢
        rwa [hkspaces]
      · obtain ⟨low,m,mapped,perm,byte⟩ := code b member
        exact ⟨low,m,mapped,perm,(hkcode space sel b member).trans byte⟩
    · rw [hrip]
      exact fun hh => noHandler ((HandlerAt.congr (k₀ := k') (k := out)
        (by rw [task?_setTask, found]; simp) rfl).mp hh)
  obtain ⟨z, hz⟩ := step.callReturns current found hphase
  exact ⟨_,z,(hcont value).2.2,hz⟩

theorem PollOutcome.memLoad_apart {k dst : KernelData} {space : AddressSpace} {p q : BitVec 64}
    {soft rs value bits} (h : PollOutcome k space p.toNat soft rs value dst)
    (sel : k.currentSpace? = some space) (buffer : p.toNat + 8 * rs.length ≤ Memory.userLimit)
    (low : q.toNat + bits / 8 ≤ Memory.userLimit) (apart : Apart k q (bits / 8) p (8 * rs.length)) :
    memLoad dst q bits = memLoad k q bits := by
  have src : Memory.space k = space := congrArg (fun o : Option AddressSpace => o.getD {}) sel
  have same : Memory.space dst = space := by
    obtain ⟨_,rfl⟩ := h.backing
    exact src
  apply memLoad_congr
  intro j hj
  have addr := LinuxUserProofs.toNat_add_ofNat low hj
  have below : (q + BitVec.ofNat 64 j).toNat < Memory.userLimit := by rw [addr]; omega
  rw [memByte_kernel _ _ below, memByte_kernel _ _ below, same, src]
  apply h.byte_apart
  intro i hi cell atCell atLoad
  have sep := apart j hj i hi cell
  rw [src, LinuxUserProofs.toNat_add_ofNat buffer hi] at sep
  exact sep atLoad atCell

theorem PollOutcome.memory_currentSpace {k dst : KernelData} {space : AddressSpace}
    {p : BitVec 64} {soft rs value} {code : CodeMap}
    (h : PollOutcome k space p.toNat soft rs value dst)
    (selected : k.currentSpace? = some space) (write : Writable code k p (8 * rs.length)) :
    dst.current = k.current ∧ dst.tasks = k.tasks ∧ dst.spaces = k.spaces ∧
      ∀ sp, k.currentSpace? = some sp → ∀ b ∈ code,
        Memory.byte sp dst.backing b.1.toNat = Memory.byte sp k.backing b.1.toNat := by
  obtain ⟨_, rfl⟩ := h.backing
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro sp found b member
  obtain rfl := Option.some.inj (found.symm.trans selected)
  apply h.byte_apart
  intro i hi cell atBuffer atCode
  have sep := write.2.2 b member 0 (by decide) i hi cell
  have ss : Memory.space k = sp := congrArg (fun o : Option AddressSpace => o.getD {}) found
  rw [ss, LinuxUserProofs.toNat_add_ofNat write.1 hi] at sep
  exact sep (by simpa using atCode) atBuffer

end LinuxUserProofs.VM
