import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.VM.Reply
import LinuxUserProofs.VM.SyscallCommon

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUser.Syscalls

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}
  {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

theorem setTidAddress_run (k : KernelData) (t : Tid) (task : Task) (tidptr : BitVec 64)
    (answers : List Answer) (current : k.current = some t) (found : k.task? t = some task) :
    (SetTidAddress.execute tidptr).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (BitVec.ofNat 64 t.val,
        ⟨k.setTask t { task with clearChildTid := tidptr }, answers, [], growths, cpu⟩) := by
  simp [SetTidAddress.execute, getCurrent, modifyCurrentTask, getCurrentTask, modifyKernel,
    setKernel, KernelData.currentTask?, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, pure, StateT.pure, Except.bind, Except.pure,
    current, found]
  rfl

theorem setTidAddress (k : KernelData) (t : Tid) (task : Task) (args : RawArguments)
    (current : k.current = some t) (found : k.task? t = some task)
    (runs : task.heldWait = none)
    (referenced : k.allKvmReferenced = true) :
    Syscalls.execute k SetTidAddress.number args [] cpu =
      .ok ⟨.returns (BitVec.ofNat 64 t.val),
        k.setTask t { task with clearChildTid := args.arg1 }, []⟩ := by
  change runOutcome k [] (withDriverReleaseOnReturn
    (Outcome.returns <$> SetTidAddress.execute args.arg1)) cpu = _
  have ran : (Outcome.returns <$> SetTidAddress.execute args.arg1).run ⟨k, [], [], none, cpu⟩ =
      .ok (.returns (BitVec.ofNat 64 t.val),
        ⟨k.setTask t { task with clearChildTid := args.arg1 }, [], [], none, cpu⟩) := by
    simp only [StateT.run_map, setTidAddress_run k t task args.arg1 [] current found]
    rfl
  refine runOutcome_release_returns k _ [] _ _ ran ?_ ?_
  · rw [allKvmReferenced_setTask k t task { task with clearChildTid := args.arg1 } found runs runs]
    exact referenced
  · simp [KernelData.currentTask?, current, task?_setTask]

theorem Agrees.reply_setTidAddress {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = []) (hsignals : task.signalPending = false)
    (notify : task.rseqNotify = false)
    (hkvm : x.machine.external.allKvmReferenced = true)
    (hnumber : e.context.get .rax &&& 0xffffffff = SetTidAddress.number)
    (htid : t.val ≤ pidMaxLimit)
    (haddr : img.blockAddr f cont = some (e.complete (BitVec.ofNat 64 t.val)).RIP)
    (hready : ThreadReady (e.complete (BitVec.ofNat 64 t.val))) (hF : img.func f = some F)
    (hb : F.blocks cont = some body)
    (hhandler : ¬HandlerAt x.machine.external t (e.complete (BitVec.ofNat 64 t.val)).RIP) :
    let task' : Task := { task with clearChildTid := (Engine.syscallArguments e.context).arg1 }
    let k := (x.machine.external.setTask t task').setTask t { task' with phase := .user }
    let th : Thread KernelData :=
      ⟨f, cont, 0, ⟨argsOf (e.complete (BitVec.ofNat 64 t.val)), body, k⟩, s⟩
    let y : State img := ⟨returned x.machine e (BitVec.ofNat 64 t.val) k,
      setPosition (refreshAll k x.positions) t (some (.user th))⟩
    step img K x (.reply []) = .next y [] ∧ Agrees L y := by
  intro task' k th y
  have hexec := setTidAddress (cpu := profileCpu) x.machine.external t task
    (Engine.syscallArguments e.context)
    hcurrent htask (by simp [Task.heldWait, hphase]) hkvm
  rw [← hnumber] at hexec
  have heffect : ReturnsToCaller img x.machine.external (x.machine.external.setTask t task') t
      (BitVec.ofNat 64 t.val) (e.complete (BitVec.ofNat 64 t.val)).RIP :=
    ReturnsToCaller.of_setTask hcurrent htask hphase rfl rfl hready hsignals rfl hhandler
      (restartCode?_tid htid) notify
  obtain ⟨task₁, e₁, hktask, hkphase, hstep⟩ :=
    h.reply_syscall hcurrent hpos htask hphase hfilters hexec rfl heffect haddr hF hb
  have hlook : (x.machine.external.setTask t task').task? t = some task' := by
    rw [task?_setTask]; simp
  obtain rfl : task₁ = task' := Option.some.inj (hktask.symm.trans hlook)
  obtain rfl : e₁ = e := by
    have : task'.phase = .syscall e := hphase
    rw [this] at hkphase
    exact (Task.Phase.syscall.inj hkphase).symm
  exact hstep

theorem setTidAddress_exact (k : KernelData) (tid : Tid) (task : Task)
    (args : RawArguments) (answers : List Answer)
    (hcurrent : k.current = some tid) (htask : k.task? tid = some task)
    (hkvm : NoKvm k) :
    Syscalls.execute k SetTidAddress.number args answers cpu =
      if answers = [] then
      .ok ⟨.returns (BitVec.ofNat 64 tid.val),
        k.setTask tid { task with clearChildTid := args.arg1 }, []⟩
      else .error (.input .extra) := by
  have ran : (Outcome.returns <$> SetTidAddress.execute args.arg1).run
      ⟨k, answers, [], none, cpu⟩ = .ok (.returns (BitVec.ofNat 64 tid.val),
        ⟨k.setTask tid { task with clearChildTid := args.arg1 }, answers, [], none, cpu⟩) := by
    simp only [StateT.run_map, setTidAddress_run k tid task args.arg1 answers hcurrent htask]
    rfl
  have kn : NoKvm (k.setTask tid { task with clearChildTid := args.arg1 }) :=
    ⟨hkvm.files, hkvm.vms⟩
  have present : (k.setTask tid { task with clearChildTid := args.arg1 }).currentTask?.isSome = true := by
    simp only [KernelData.currentTask?, setTask_current, hcurrent, Option.bind_some,
      task?_setTask, ↓reduceIte, Option.isSome_some]
  exact runOutcome_release_rest k _ answers answers _ _ ran kn.allKvmReferenced present

theorem setTidAddress_every (k : KernelData) (tid : Tid) (task : Task)
    (args : RawArguments) (answers : List Answer)
    (hcurrent : k.current = some tid) (htask : k.task? tid = some task)
    (hkvm : NoKvm k) :
    (∃ err, Syscalls.execute k SetTidAddress.number args answers cpu = .error (.input err)) ∨
    Syscalls.execute k SetTidAddress.number args answers cpu =
      .ok ⟨.returns (BitVec.ofNat 64 tid.val),
        k.setTask tid { task with clearChildTid := args.arg1 }, []⟩ := by
  rw [setTidAddress_exact k tid task args answers hcurrent htask hkvm]
  split
  · exact Or.inr rfl
  · exact Or.inl ⟨.extra, rfl⟩

end LinuxUserProofs.VM
