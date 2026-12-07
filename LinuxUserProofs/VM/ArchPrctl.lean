import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.VM.Reply
import LinuxUserProofs.VM.SyscallCommon

namespace LinuxUserProofs.VM

open X86 X86.Helpers X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUser.Syscalls
open LinuxUserProofs.Syscall LinuxUserProofs.ArchPrctl

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}
  {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

theorem segBase_loadedNullWithBase (segment : Segment) (base : BitVec 64) :
    segBase (loadedNullWithBase segment base) = base := by
  unfold segBase
  rw [getSegmentBase_loadedNullWithBase]

theorem segReady_loadedNullWithBase {segment : Segment} (base : BitVec 64)
    (hmode : segment.is_64bit_mode_data_segment = some true) (hcode : segment.is_code.isSome) :
    SegReady (loadedNullWithBase segment base) where
  base := by rw [getSegmentBase_loadedNullWithBase, segBase_loadedNullWithBase]
  mode64 := hmode
  system := isSystemSegment_loadedNullWithBase segment base
  code := hcode

theorem segReady_nullSegmentWithBase (base : BitVec 64) : SegReady (nullSegmentWithBase base) :=
  segReady_loadedNullWithBase (segment := nullSegmentWithBase base) base rfl rfl

theorem validSegment_loadedNullWithBase {segment : Segment} (base : BitVec 64)
    (valid : Profile.validSegment segment false false true = true) :
    Profile.validSegment (loadedNullWithBase segment base) false false true = true := by
  simp only [Profile.validSegment, Bool.and_eq_true] at valid
  change (true && true && true && (segment.is_code == some false) &&
      (segment.is_stack == some false) && (segment.is_64bit_mode_data_segment == some true)) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, valid.1.1.2⟩, valid.1.2⟩, valid.2⟩

theorem validSegments_withFS {c : ThreadContext} {fs : Segment}
    (h : Profile.validSegments c = true)
    (hfs : Profile.validSegment fs false false true = true) :
    Profile.validSegments { c with FS := fs } = true := by
  simp only [Profile.validSegments, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcs, hss⟩, hdata⟩, ⟨-, hgs⟩⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcs, hss⟩, hdata⟩, ⟨hfs, hgs⟩⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩

theorem ThreadReady.withFS {c : ThreadContext} (h : ThreadReady c) (base : BitVec 64) :
    ThreadReady { c with FS := loadedNullWithBase c.FS base } := by
  have hvalid := h.valid
  have hfs : Profile.validSegment c.FS false false true = true := by
    simp only [Profile.validSegments, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.1.1.1.1.2.1
  exact ⟨h.cs, h.sti, h.movss, h.singleStep, h.taskSwitch, h.breakpoint, h.busLock, h.tf, h.rf,
    h.ac, h.repeatClear, validSegments_withFS hvalid (validSegment_loadedNullWithBase base hfs),
    ⟨⟨segReady_loadedNullWithBase base h.fsgs.fs.mode64 h.fsgs.fs.code, h.fsgs.gs⟩, h.fsgs.selector⟩⟩

def withFS (e : SyscallEntry) (base : BitVec 64) : SyscallEntry :=
  ⟨{ e.context with FS := loadedNullWithBase e.context.FS base }⟩

theorem withFS_complete (e : SyscallEntry) (base value : BitVec 64) :
    (withFS e base).complete value =
      { e.complete value with FS := loadedNullWithBase e.context.FS base } :=
  rfl

theorem archPrctl_setFS_run (k : KernelData) (t : Tid) (task : Task) (e : SyscallEntry)
    (base : BitVec 64) (answers : List Answer) (current : k.current = some t)
    (found : k.task? t = some task) (phase : task.phase = .syscall e)
    (bound : base.toNat < Syscalls.Memory.Range.taskSize) :
    (ArchPrctl.execute ArchPrctl.ARCH_SET_FS base).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (0, ⟨k.setTask t { task with phase := .syscall (withFS e base) }, answers, [], growths,
        cpu⟩) := by
  have within : ¬Syscalls.Memory.Range.taskSize ≤ base.toNat := by omega
  have loaded := loadNullWithBase_eq e.context.FS base
  unfold ArchPrctl.execute
  simp only [show (ArchPrctl.ARCH_SET_FS == ArchPrctl.ARCH_GET_CPUID) = false from rfl,
    show (ArchPrctl.ARCH_SET_FS == ArchPrctl.ARCH_SET_CPUID) = false from rfl,
    show (ArchPrctl.ARCH_SET_FS == ArchPrctl.ARCH_GET_XCOMP_SUPP) = false from rfl,
    show ((ArchPrctl.ARCH_SET_FS == ArchPrctl.ARCH_GET_XCOMP_PERM) ||
      (ArchPrctl.ARCH_SET_FS == ArchPrctl.ARCH_GET_XCOMP_GUEST_PERM)) = false from rfl,
    show ((ArchPrctl.ARCH_SET_FS == ArchPrctl.ARCH_REQ_XCOMP_PERM) ||
      (ArchPrctl.ARCH_SET_FS == ArchPrctl.ARCH_REQ_XCOMP_GUEST_PERM)) = false from rfl,
    show (ArchPrctl.ARCH_SET_FS == ArchPrctl.ARCH_SET_FS) = true from rfl, Bool.false_eq_true,
    ite_false, ite_true, within]
  simp [modifyEntryContext, getEntryContext, getSyscallEntry, getCurrent, modifyCurrentTask, getCurrentTask,
    modifyKernel, setKernel, KernelData.currentTask?, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, pure, StateT.pure, Except.bind, Except.pure,
    current, found, phase, loaded, liftM, monadLift, MonadLift.monadLift, StateT.lift]
  rfl

theorem archPrctl_setFS (k : KernelData) (t : Tid) (task : Task) (e : SyscallEntry)
    (args : RawArguments) (current : k.current = some t) (found : k.task? t = some task)
    (phase : task.phase = .syscall e) (option : args.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (bound : args.arg2.toNat < Syscalls.Memory.Range.taskSize)
    (referenced : k.allKvmReferenced = true) :
    Syscalls.execute k ArchPrctl.number args [] cpu =
      .ok ⟨.returns 0, k.setTask t { task with phase := .syscall (withFS e args.arg2) }, []⟩ := by
  change runOutcome k [] (withDriverReleaseOnReturn
    (Outcome.returns <$>
      growingStacks (ArchPrctl.execute (args.arg1.setWidth 32) args.arg2))) cpu = _
  rw [option]
  have ran : (Outcome.returns <$>
      growingStacks (ArchPrctl.execute ArchPrctl.ARCH_SET_FS args.arg2)).run
      ⟨k, [], [], none, cpu⟩ =
      .ok (.returns 0,
        ⟨k.setTask t { task with phase := .syscall (withFS e args.arg2) }, [], [], none, cpu⟩) := by
    simp only [StateT.run_map, growingStacks_run_ok _ ⟨k, [], [], none, cpu⟩ _ _
      (archPrctl_setFS_run (growths := some []) k t task e args.arg2 [] current found phase bound)]
    rfl
  refine runOutcome_release_returns k _ [] _ _ ran ?_ ?_
  · rw [allKvmReferenced_setTask k t task { task with phase := .syscall (withFS e args.arg2) }
      found (by simp [Task.heldWait, phase]) rfl]
    exact referenced
  · simp [KernelData.currentTask?, current, task?_setTask]

theorem Agrees.reply_archPrctl {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hfilters : task.seccompFilters = []) (hsignals : task.signalPending = false)
    (notify : task.rseqNotify = false)
    (hkvm : x.machine.external.allKvmReferenced = true)
    (hnumber : e.context.get .rax &&& 0xffffffff = ArchPrctl.number)
    (hoption : (Engine.syscallArguments e.context).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (hbound : (Engine.syscallArguments e.context).arg2.toNat < Syscalls.Memory.Range.taskSize)
    (haddr : img.blockAddr f cont = some (e.complete 0).RIP) (hready : ThreadReady (e.complete 0))
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (hhandler : ¬HandlerAt x.machine.external t (e.complete 0).RIP) :
    let e' := withFS e (Engine.syscallArguments e.context).arg2
    let task' : Task := { task with phase := .syscall e' }
    let k := (x.machine.external.setTask t task').setTask t { task' with phase := .user }
    let th : Thread KernelData := ⟨f, cont, 0, ⟨argsOf (e'.complete 0), body, k⟩, s⟩
    let y : State img := ⟨returned x.machine e' 0 k,
      setPosition (refreshAll k x.positions) t (some (.user th))⟩
    step img K x (.reply []) = .next y [] ∧ Agrees L y := by
  intro e' task' k th y
  have hexec := archPrctl_setFS (cpu := profileCpu) x.machine.external t task e
    (Engine.syscallArguments e.context)
    hcurrent htask hphase hoption hbound hkvm
  rw [← hnumber] at hexec
  have heffect : ReturnsToCaller img x.machine.external (x.machine.external.setTask t task') t 0
      (e.complete 0).RIP :=
    ReturnsToCaller.of_setTask hcurrent htask rfl rfl (by rw [withFS_complete])
      (by rw [withFS_complete]; exact hready.withFS _) hsignals rfl hhandler (by decide) notify
  obtain ⟨task₁, e₁, hktask, hkphase, hstep⟩ :=
    h.reply_syscall hcurrent hpos htask hphase hfilters hexec rfl heffect haddr hF hb
  have hlook : (x.machine.external.setTask t task').task? t = some task' := by
    rw [task?_setTask]; simp
  obtain rfl : task₁ = task' := Option.some.inj (hktask.symm.trans hlook)
  obtain rfl : e₁ = e' := (Task.Phase.syscall.inj hkphase).symm
  exact hstep

theorem archPrctl_setFS_exact (k : KernelData) (tid : Tid) (task : Task)
    (entry : SyscallEntry) (args : RawArguments) (answers : List Answer)
    (hcurrent : k.current = some tid) (htask : k.task? tid = some task)
    (hphase : task.phase = .syscall entry)
    (hoption : args.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (hbound : args.arg2.toNat < Syscalls.Memory.Range.taskSize) (hkvm : NoKvm k) :
    Syscalls.execute k ArchPrctl.number args answers cpu =
      if answers = [] then
      .ok ⟨.returns 0,
        k.setTask tid { task with phase := .syscall (withFS entry args.arg2) }, []⟩
      else .error (.input .extra) := by
  have ran : (Outcome.returns <$>
      growingStacks (ArchPrctl.execute (args.arg1.setWidth 32) args.arg2)).run
      ⟨k, answers, [], none, cpu⟩ = .ok (.returns 0,
        ⟨k.setTask tid { task with phase := .syscall (withFS entry args.arg2) },
          answers, [], none, cpu⟩) := by
    rw [hoption]
    simp only [StateT.run_map, growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _
      (archPrctl_setFS_run (growths := some []) k tid task entry args.arg2 answers
        hcurrent htask hphase hbound)]
    rfl
  have kn : NoKvm (k.setTask tid { task with phase := .syscall (withFS entry args.arg2) }) :=
    ⟨hkvm.files, hkvm.vms⟩
  have present : (k.setTask tid { task with phase := .syscall (withFS entry args.arg2) }).currentTask?.isSome = true := by
    simp only [KernelData.currentTask?, setTask_current, hcurrent, Option.bind_some,
      task?_setTask, ↓reduceIte, Option.isSome_some]
  exact runOutcome_release_rest k _ answers answers _ _ ran kn.allKvmReferenced present

theorem archPrctl_setFS_every (k : KernelData) (tid : Tid) (task : Task)
    (entry : SyscallEntry) (args : RawArguments) (answers : List Answer)
    (hcurrent : k.current = some tid) (htask : k.task? tid = some task)
    (hphase : task.phase = .syscall entry)
    (hoption : args.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (hbound : args.arg2.toNat < Syscalls.Memory.Range.taskSize) (hkvm : NoKvm k) :
    (∃ err, Syscalls.execute k ArchPrctl.number args answers cpu = .error (.input err)) ∨
    Syscalls.execute k ArchPrctl.number args answers cpu =
      .ok ⟨.returns 0,
        k.setTask tid { task with phase := .syscall (withFS entry args.arg2) }, []⟩ := by
  rw [archPrctl_setFS_exact k tid task entry args answers hcurrent htask hphase hoption hbound hkvm]
  split
  · exact Or.inr rfl
  · exact Or.inl ⟨.extra, rfl⟩

theorem archPrctl_setFS_eperm_exact (k : KernelData) (args : RawArguments) (answers : List Answer)
    (option : args.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (bound : Syscalls.Memory.Range.taskSize ≤ args.arg2.toNat) (hkvm : NoKvm k)
    (present : k.currentTask?.isSome = true) :
    Syscalls.execute k ArchPrctl.number args answers cpu =
      if answers = [] then .ok ⟨.returns Errno.EPERM.result, k, []⟩
      else .error (.input .extra) := by
  have body : (ArchPrctl.execute ArchPrctl.ARCH_SET_FS args.arg2).run
      ⟨k, answers, [], some [], cpu⟩ =
        .ok (Errno.EPERM.result, ⟨k, answers, [], some [], cpu⟩) := by
    simp [ArchPrctl.execute, ArchPrctl.ARCH_SET_FS, ArchPrctl.ARCH_GET_CPUID,
      ArchPrctl.ARCH_SET_CPUID, ArchPrctl.ARCH_GET_XCOMP_SUPP, ArchPrctl.ARCH_GET_XCOMP_PERM,
      ArchPrctl.ARCH_GET_XCOMP_GUEST_PERM, ArchPrctl.ARCH_REQ_XCOMP_PERM,
      ArchPrctl.ARCH_REQ_XCOMP_GUEST_PERM, bound]
    <;> rfl
  have ran : (Outcome.returns <$>
      growingStacks (ArchPrctl.execute (args.arg1.setWidth 32) args.arg2)).run
      ⟨k, answers, [], none, cpu⟩ =
        .ok (.returns Errno.EPERM.result, ⟨k, answers, [], none, cpu⟩) := by
    rw [option]
    simp only [StateT.run_map, growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ body]
    rfl
  exact runOutcome_release_rest k k answers answers _ _ ran hkvm.allKvmReferenced present

end LinuxUserProofs.VM
