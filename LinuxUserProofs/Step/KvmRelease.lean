import LinuxUser.Syscalls
import LinuxUserProofs.Step.Tasks

open LinuxUser LinuxUser.Syscalls

namespace LinuxUserProofs.KvmRelease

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
    ∀ x ∈ s.kvm.vms.toList, s.kvmVmReferenced x.1 = true := by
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
  cases target : openFile.target.testKvmObject with
  | is object =>
    rw [target] at held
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

theorem withDriverReleaseOnReturn_run (kernel : KernelData) (answers : List Answer)
    (body : SysM (BitVec 64)) {cpu : CpuInfo}
    (returned : ∀ value context, body.run { kernel, answers, cpu } = .ok (value, context) →
      context.kernel.allKvmReferenced = true ∧ context.kernel.currentTask?.isSome = true) :
    runOutcome kernel answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu =
      run kernel answers body cpu := by
  unfold run runOutcome withDriverReleaseOnReturn
  cases ran : body { kernel, answers, cpu } with
  | error error =>
    simp only [StateT.run, bind, StateT.bind, Functor.map, StateT.map, ran]
    rfl
  | ok pair =>
    obtain ⟨value, context⟩ := pair
    obtain ⟨referenced, present⟩ := returned value context ran
    obtain ⟨task, found⟩ := Option.isSome_iff_exists.mp present
    have release := releaseUnheld_run_of_allKvmReferenced task.space context referenced
    simp only [StateT.run, bind, StateT.bind, Functor.map, StateT.map, ran, getCurrentTask,
      get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
      ite_true, found, Driver.releaseUnheld, release]

end LinuxUserProofs.KvmRelease
