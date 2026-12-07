import LinuxUser.Syscalls
import LinuxUserProofs.VM.GrowingStacks
import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls

private theorem foldl_fixed {α β : Type _} (f : β → α → β) (b : β) :
    ∀ l : List α, (∀ x ∈ l, f b x = b) → l.foldl f b = b
  | [], _ => rfl
  | x :: l, stays => by
    rw [List.foldl_cons, stays x List.mem_cons_self]
    exact foldl_fixed f b l fun y member => stays y (List.mem_cons_of_mem x member)

private theorem allKvmReferenced_parts (s : KernelData) (referenced : s.allKvmReferenced = true) :
    (∀ x ∈ s.openFiles.openFiles.toList, (match x.2.target.testKvmObject with
      | .is object => !object.isVmOrVcpu || s.openFileHeld x.1
      | .isNot | .unknown => true) = true) ∧
    ∀ x ∈ s.drivers.kvm.vms.toList, s.kvmVmReferenced x.1 = true := by
  unfold KernelData.allKvmReferenced at referenced
  simp only [Bool.and_eq_true, List.all_eq_true] at referenced
  exact referenced

theorem releaseKvmFiles_eq_self_of_allKvmReferenced (s : KernelData)
    (referenced : s.allKvmReferenced = true) : s.releaseKvmFiles = s := by
  have files := (allKvmReferenced_parts s referenced).1
  unfold KernelData.releaseKvmFiles
  apply foldl_fixed
  intro ⟨id, openFile⟩ member
  have held := files (id, openFile) member
  dsimp only at held ⊢
  cases targetKind : openFile.target.testKvmObject with
  | is object =>
    rw [targetKind] at held
    cases object <;> simp_all [Kvm.Object.isVmOrVcpu]
  | isNot | unknown => rfl

theorem kvmApicTeardowns_eq_nil_of_allKvmReferenced (s : KernelData) (space : AddressSpaceId)
    (referenced : s.allKvmReferenced = true) : s.kvmApicTeardowns space = [] := by
  have vms := (allKvmReferenced_parts s referenced).2
  unfold KernelData.kvmApicTeardowns
  rw [List.filterMap_eq_nil_iff]
  intro ⟨id, vm⟩ member
  simp [vms (id, vm) member]

theorem releaseKvm_eq_self_of_allKvmReferenced (s : KernelData) (space : AddressSpaceId)
    (slotsDeleted : KvmVmId → Bool) (referenced : s.allKvmReferenced = true) :
    s.releaseKvm space slotsDeleted = s := by
  have vms := (allKvmReferenced_parts s referenced).2
  simp only [KernelData.releaseKvm, releaseKvmFiles_eq_self_of_allKvmReferenced s referenced]
  apply foldl_fixed
  intro ⟨id, vm⟩ member
  simp [vms (id, vm) member]

theorem releaseUnheld_run_of_allKvmReferenced (space : AddressSpaceId) (context : Context)
    (referenced : context.kernel.allKvmReferenced = true) :
    Kvm.releaseUnheld space context = .ok ((), context) := by
  rcases context with ⟨kernel, answers, events⟩
  dsimp only at referenced
  simp only [Kvm.releaseUnheld, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.bind]
  rw [releaseKvmFiles_eq_self_of_allKvmReferenced kernel referenced,
    kvmApicTeardowns_eq_nil_of_allKvmReferenced kernel space referenced]
  simp only [List.forIn_nil, releaseKvm_eq_self_of_allKvmReferenced kernel space _ referenced]
  rfl

theorem withDriverReleaseOnReturn_run_returns (body : SysM Outcome) (context context' : Context)
    (value : BitVec 64) (ran : body.run context = .ok (.returns value, context'))
    (referenced : context'.kernel.allKvmReferenced = true)
    (present : context'.kernel.currentTask?.isSome = true) :
    (withDriverReleaseOnReturn body).run context = .ok (.returns value, context') := by
  obtain ⟨task, found⟩ := Option.isSome_iff_exists.mp present
  have release := releaseUnheld_run_of_allKvmReferenced task.space context' referenced
  have current : getCurrentTask context' = .ok (task, context') := by
    simp only [getCurrentTask, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, found,
      pure, StateT.pure, Except.pure, Except.bind]
  unfold withDriverReleaseOnReturn
  simp only [StateT.run, bind, StateT.bind] at ran ⊢
  simp only [ran, ↓reduceIte, StateT.bind, StateT.pure, bind, pure, Except.pure, Except.bind,
    current, Driver.releaseUnheld, release]

theorem withDriverReleaseOnReturn_run_exits (body : SysM Outcome) (context context' : Context)
    (ran : body.run context = .ok (.exits, context')) :
    (withDriverReleaseOnReturn body).run context = .ok (.exits, context') := by
  unfold withDriverReleaseOnReturn
  simp only [StateT.run, bind, StateT.bind] at ran ⊢
  simp only [ran, pure, Except.bind]
  rfl

private theorem tasks_any_eq_of_agree_off (s t : Std.TreeMap Tid Task compare) (tid : Tid)
    (f : Tid × Task → Bool)
    (blocked : ∀ other task, f (other, task) = true →
      task.heldWait.isSome)
    (others : ∀ other, other ≠ tid → t.get? other = s.get? other)
    (sRuns : ∀ task, s.get? tid = some task → task.heldWait = none)
    (tRuns : ∀ task, t.get? tid = some task → task.heldWait = none) :
    t.toList.any f = s.toList.any f := by
  have transfer : ∀ (a b : Std.TreeMap Tid Task compare),
      (∀ other, other ≠ tid → a.get? other = b.get? other) →
      (∀ task, b.get? tid = some task → task.heldWait = none) →
      b.toList.any f = true → a.toList.any f = true := by
    intro a b same runs found
    rw [List.any_eq_true] at found ⊢
    obtain ⟨⟨other, task⟩, member, holds⟩ := found
    have present := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have different : other ≠ tid := by
      rintro rfl
      have held := blocked _ task holds
      simp [runs task present] at held
    refine ⟨(other, task), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, holds⟩
    exact (same other different).trans present
  apply Bool.eq_iff_iff.mpr
  exact ⟨transfer s t (fun other different => (others other different).symm) tRuns,
    transfer t s others sRuns⟩

theorem openFileHeld_pipe {k : KernelData} {id : OpenFileId} {opened : OpenFile} {pipe : PipeId}
    (found : k.openFiles.openFiles.get? id = some opened) (target : opened.target = .pipe pipe) :
    k.openFileHeld id = k.openFileHeldByDescriptorOrWait id := by
  rw [Std.TreeMap.get?_eq_getElem?] at found
  simp [KernelData.openFileHeld, KernelData.openFileHeldByDriver, KernelData.openFileHeldByKvm,
    KernelData.openFileHeldByVcpuMapping, KernelData.openFileHeldByKvmRun, found, target, OpenTarget.testKvmObject]

theorem openFileHeldByDescriptorOrWait_eq_of_agree_off (initial kernel : KernelData) (tid : Tid)
    (fileTables : kernel.fileTables = initial.fileTables)
    (others : ∀ other, other ≠ tid → kernel.task? other = initial.task? other)
    (initialRuns : ∀ task, initial.task? tid = some task → task.heldWait = none)
    (runs : ∀ task, kernel.task? tid = some task → task.heldWait = none) (id : OpenFileId) :
    kernel.openFileHeldByDescriptorOrWait id = initial.openFileHeldByDescriptorOrWait id := by
  unfold KernelData.openFileHeldByDescriptorOrWait
  rw [fileTables, tasks_any_eq_of_agree_off initial.tasks kernel.tasks tid _ ?_ others initialRuns runs]
  intro _ task held
  cases wait : task.heldWait with
  | none => simp [wait] at held
  | some _ => rfl

theorem allKvmReferenced_eq_of_agree_off (initial kernel : KernelData) (tid : Tid)
    (openFiles : kernel.openFiles = initial.openFiles)
    (fileTables : kernel.fileTables = initial.fileTables)
    (kvm : kernel.drivers.kvm = initial.drivers.kvm) (spaces : kernel.spaces = initial.spaces)
    (others : ∀ other, other ≠ tid → kernel.task? other = initial.task? other)
    (initialRuns : ∀ task, initial.task? tid = some task →
      task.heldWait = none)
    (runs : ∀ task, kernel.task? tid = some task →
      task.heldWait = none) :
    kernel.allKvmReferenced = initial.allKvmReferenced := by
  have tasks : ∀ f : Tid × Task → Bool,
      (∀ other task, f (other, task) = true →
        task.heldWait.isSome) →
      kernel.tasks.toList.any f = initial.tasks.toList.any f := fun f blocked =>
    tasks_any_eq_of_agree_off initial.tasks kernel.tasks tid f blocked others initialRuns runs
  have running : ∀ id, kernel.kvmVcpuRunning id = initial.kvmVcpuRunning id := by
    intro id
    unfold KernelData.kvmVcpuRunning
    apply tasks
    intro other task holds
    cases wait : task.heldWait with
    | none => simp [wait] at holds
    | some _ => rfl
  have mapping : ∀ id, kernel.openFileHeldByVcpuMapping id =
      initial.openFileHeldByVcpuMapping id := by
    intro id
    simp only [KernelData.openFileHeldByVcpuMapping, KernelData.kvmVcpu?, KernelData.kvmVm?,
      openFiles, kvm, spaces]
  have held : ∀ id, kernel.openFileHeld id = initial.openFileHeld id := by
    intro id
    have descriptors := openFileHeldByDescriptorOrWait_eq_of_agree_off initial kernel tid
      fileTables others initialRuns runs id
    simp only [KernelData.openFileHeld, KernelData.openFileHeldByDriver, KernelData.openFileHeldByKvm, descriptors, mapping,
      KernelData.openFileHeldByKvmRun, openFiles, running]
  have vmReferenced : ∀ id, kernel.kvmVmReferenced id = initial.kvmVmReferenced id := by
    intro id
    simp only [KernelData.kvmVmReferenced, KernelData.kvmVcpu?, openFiles, kvm]
  unfold KernelData.allKvmReferenced
  simp only [openFiles, kvm, held, vmReferenced]

theorem allKvmReferenced_setTask (k : KernelData) (t : Tid) (task task' : Task)
    (found : k.task? t = some task) (runs : task.heldWait = none)
    (runs' : task'.heldWait = none) :
    (k.setTask t task').allKvmReferenced = k.allKvmReferenced :=
  allKvmReferenced_eq_of_agree_off k (k.setTask t task') t rfl rfl rfl rfl
    (fun other different => by rw [task?_setTask]; simp [Ne.symm different])
    (fun task₀ found₀ => by rw [found] at found₀; cases found₀; exact runs)
    (fun task₀ found₀ => by
      rw [task?_setTask] at found₀
      simp only [↓reduceIte, Option.some.injEq] at found₀
      subst found₀
      exact runs')

def NotGrowth (e : ReplyError) : Prop :=
  ∀ space start count remaining, e ≠ .grewStack space start count remaining

theorem growingStacks_run_refused {α : Type} (body : SysM α) (context : Context) (e : ReplyError)
    (hng : NotGrowth e)
    (ran : body.run { context with failedGrowths := some [] } = .error (.input e)) :
    (growingStacks body).run context = .error (.input e) :=
  growingStacks_run_error body context _ ran fun a b c d h => hng a b c d (by injection h)

theorem runOutcome_of_run (k k' : KernelData) (answers : List Answer) (body : SysM Outcome)
    (outcome : Outcome) {cpu cpu' : CpuInfo} {growths : Option (List (AddressSpaceId × Nat))}
    (ran : body.run ⟨k, answers, [], none, cpu⟩ = .ok (outcome, ⟨k', [], [], growths, cpu'⟩)) :
    runOutcome k answers body cpu = .ok { outcome, kernel := k' } := by
  simp only [runOutcome, ran] <;> rfl

theorem runOutcome_release_returns (k k' : KernelData) (answers : List Answer) (body : SysM Outcome)
    (value : BitVec 64) {cpu cpu' : CpuInfo} {growths : Option (List (AddressSpaceId × Nat))}
    (ran : body.run ⟨k, answers, [], none, cpu⟩ = .ok (.returns value, ⟨k', [], [], growths, cpu'⟩))
    (referenced : k'.allKvmReferenced = true) (present : k'.currentTask?.isSome = true) :
    runOutcome k answers (withDriverReleaseOnReturn body) cpu =
      .ok { outcome := .returns value, kernel := k' } :=
  runOutcome_of_run k k' answers _ _
    (withDriverReleaseOnReturn_run_returns body _ _ value ran referenced present)

theorem runOutcome_growing_release_returns (k k' : KernelData) (answers : List Answer)
    (body : SysM Outcome) (value : BitVec 64) {cpu cpu' : CpuInfo}
    {growths : Option (List (AddressSpaceId × Nat))}
    (ran : body.run ⟨k, answers, [], some [], cpu⟩ =
      .ok (.returns value, ⟨k', [], [], growths, cpu'⟩))
    (referenced : k'.allKvmReferenced = true) (present : k'.currentTask?.isSome = true) :
    runOutcome k answers (withDriverReleaseOnReturn (growingStacks body)) cpu =
      .ok { outcome := .returns value, kernel := k' } :=
  runOutcome_release_returns k k' answers _ value
    (growingStacks_run_ok body ⟨k, answers, [], none, cpu⟩ _ _ ran) referenced present

structure NoKvm (k : KernelData) : Prop where
  files : ∀ id file, k.openFiles.openFiles.get? id = some file → ∀ o, file.target ≠ .driver (.kvm o)
  vms : k.drivers.kvm.vms.toList = []

theorem NoKvm.allKvmReferenced {k : KernelData} (h : NoKvm k) : k.allKvmReferenced = true := by
  unfold KernelData.allKvmReferenced
  rw [h.vms]
  simp only [List.all_nil, Bool.and_true, List.all_eq_true]
  intro p hp
  have hget : k.openFiles.openFiles.get? p.1 = some p.2 := by
    rw [Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
  cases ht : p.2.target with
  | driver driver =>
    cases driver with
    | null _ | nsm => rfl
    | kvm o => exact absurd ht (h.files p.1 p.2 hget o)
  | _ => rfl

end LinuxUserProofs.VM
