import LinuxUser
import Std.Data.DTreeMap.Internal.WF.Lemmas

open LinuxUser

namespace LinuxUserProofs

theorem tid_compare (first second : Tid) : compare first second = compare first.val second.val := by
  cases first; cases second; simp [compare, instOrdTid.ord]

instance tidOrientedCmp : Std.OrientedCmp (compare : Tid → Tid → Ordering) where
  eq_swap {first second} := by
    rw [tid_compare, tid_compare]
    exact Std.OrientedCmp.eq_swap

instance tidTransCmp : Std.TransCmp (compare : Tid → Tid → Ordering) where
  isLE_trans {first second third} := by
    rw [tid_compare, tid_compare, tid_compare]
    exact Std.TransCmp.isLE_trans

private theorem processId_compare (a b : ProcessId) : compare a b = compare a.val b.val := by
  cases a
  cases b
  simp [compare, instOrdProcessId.ord]

instance processIdTransCmp : Std.TransCmp (compare : ProcessId → ProcessId → Ordering) where
  eq_swap {first second} := by
    rw [processId_compare, processId_compare]
    exact Std.OrientedCmp.eq_swap
  isLE_trans {first second third} := by
    rw [processId_compare, processId_compare, processId_compare]
    exact Std.TransCmp.isLE_trans

theorem tid_compare_eq (first second : Tid) : compare first second = .eq ↔ first = second := by
  rw [tid_compare, Std.compare_eq_iff_eq]
  constructor
  · intro same
    cases first; cases second
    cases same
    rfl
  · intro same
    rw [same]

instance tidLawfulEqCmp : Std.LawfulEqCmp (compare : Tid → Tid → Ordering) where
  eq_of_compare equal := (tid_compare_eq _ _).mp equal

private theorem spaceId_compare (first second : AddressSpaceId) :
    compare first second = compare first.val second.val := by
  cases first; cases second; simp [compare, instOrdAddressSpaceId.ord]

instance spaceIdOrientedCmp : Std.OrientedCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_swap {first second} := by
    rw [spaceId_compare, spaceId_compare]
    exact Std.OrientedCmp.eq_swap

instance spaceIdTransCmp : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  isLE_trans {first second third} := by
    rw [spaceId_compare, spaceId_compare, spaceId_compare]
    exact Std.TransCmp.isLE_trans

theorem spaceId_compare_eq (first second : AddressSpaceId) : compare first second = .eq ↔ first = second := by
  rw [spaceId_compare, Std.compare_eq_iff_eq]
  constructor
  · intro same
    cases first; cases second
    cases same
    rfl
  · intro same
    rw [same]

instance spaceIdLawfulEqCmp : Std.LawfulEqCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_of_compare equal := (spaceId_compare_eq _ _).mp equal

theorem space?_modifySpace_self (s : KernelData) (id : AddressSpaceId) (f : AddressSpace → AddressSpace) :
    (s.modifySpace id f).space? id = (s.space? id).map f := by
  simp [KernelData.modifySpace, KernelData.space?]

theorem task?_setTask (k : KernelData) (t other : Tid) (task : Task) :
    (k.setTask t task).task? other = if t = other then some task else k.task? other := by
  simp [KernelData.setTask, KernelData.task?, Std.TreeMap.getElem?_insert]

section TaskUpdates

open Std.DTreeMap.Internal Std.DTreeMap.Internal.Impl

private theorem overwrite_present (t : Impl Tid (fun _ => Task)) (balanced : t.Balanced)
    (k : Tid) (v : Task) (present : t.contains k = true) :
    (t.insert k v balanced).impl = Impl.Const.modify k (fun _ => v) t := by
  induction t with
  | leaf => contradiction
  | inner sz k' v' l r ihl ihr =>
    have hb := Impl.Const.balanced_modify (f := fun _ => v) (k := k) balanced
    simp only [Impl.contains, Impl.insert, Impl.Const.modify] at present hb ⊢
    split at present <;> rename_i cmp <;> simp only [cmp] at hb ⊢
    · simp only [ihl balanced.left present, balanceL_eq_balance, balance_eq_inner hb]
    · simp only [ihr balanced.right present, balanceR_eq_balance, balance_eq_inner hb]

private theorem modify_overwrite (t : Impl Tid (fun _ => Task)) (k : Tid) (a b : Task) :
    Impl.Const.modify k (fun _ => b) (Impl.Const.modify k (fun _ => a) t) =
      Impl.Const.modify k (fun _ => b) t := by
  induction t with
  | leaf => rfl
  | inner sz k' v l r ihl ihr =>
    cases h : compare k k' <;>
      simp only [Impl.Const.modify, h, Std.compare_self, ihl, ihr]

theorem setTask_setTask_of_present {k : KernelData} {tid : Tid} {old : Task}
    (found : k.task? tid = some old) (a b : Task) :
    (k.setTask tid a).setTask tid b = k.setTask tid b := by
  have hp : k.tasks.contains tid = true :=
    Std.TreeMap.contains_iff_mem.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some found))
  have hp' : (k.tasks.insert tid a).contains tid = true := by simp
  suffices eq : (k.tasks.insert tid a).insert tid b = k.tasks.insert tid b by
    exact congrArg (fun tbl => {k with tasks := tbl}) eq
  change Std.TreeMap.mk _ = Std.TreeMap.mk _
  rw [Std.TreeMap.mk.injEq]
  change Std.DTreeMap.mk _ _ = Std.DTreeMap.mk _ _
  rw [Std.DTreeMap.mk.injEq]
  rw [overwrite_present _ _ _ _ hp', overwrite_present _ _ _ _ hp]
  change Impl.Const.modify tid _ (Impl.insert tid a k.tasks.inner.inner _).impl = _
  rw [overwrite_present _ _ _ _ hp, modify_overwrite]

private theorem modify_found (t : Impl Tid (fun _ => Task)) (k : Tid) (task : Task)
    (h : Impl.Const.get? t k = some task) : Impl.Const.modify k (fun _ => task) t = t := by
  induction t with
  | leaf => contradiction
  | inner sz k' v l r ihl ihr =>
    simp only [Impl.Const.get?] at h
    cases cmp : compare k k' <;> simp only [cmp, Impl.Const.modify] at h ⊢
    · rw [ihl h]
    · cases (tid_compare_eq _ _).mp cmp
      cases h
      rfl
    · rw [ihr h]

theorem setTask_of_found {k : KernelData} {tid : Tid} {task : Task}
    (found : k.task? tid = some task) : k.setTask tid task = k := by
  have hp : k.tasks.contains tid = true :=
    Std.TreeMap.contains_iff_mem.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some found))
  suffices eq : k.tasks.insert tid task = k.tasks by
    exact congrArg (fun tbl => {k with tasks := tbl}) eq
  change Std.TreeMap.mk _ = Std.TreeMap.mk _
  rw [Std.TreeMap.mk.injEq]
  change Std.DTreeMap.mk _ _ = Std.DTreeMap.mk _ _
  rw [Std.DTreeMap.mk.injEq, overwrite_present _ _ _ _ hp, modify_found _ _ _ found]

end TaskUpdates

theorem eq_of_task?_alone {k : KernelData} {t other : Tid} {task found : Task}
    (alone : k.tasks.toList = [(t, task)]) (h : k.task? other = some found) : other = t := by
  unfold KernelData.task? at h
  rw [Std.TreeMap.get?_eq_getElem?] at h
  have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
  rw [alone] at member
  simp only [List.mem_singleton, Prod.mk.injEq] at member
  exact member.1

theorem task?_modifyTask (k : KernelData) (t other : Tid) (f : Task → Task) :
    (k.modifyTask t f).task? other = if t = other then (k.task? t).map f else k.task? other := by
  simp only [KernelData.modifyTask, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify, tid_compare_eq]

@[simp] theorem setTask_current (k : KernelData) (t : Tid) (task : Task) :
    (k.setTask t task).current = k.current :=
  rfl

theorem TaskAt.lookup {k : KernelData} {t : Tid} (ref : KernelData.TaskAt k t) :
    k.task? t = some ref.task :=
  Option.get_mem ref.present

theorem taskAt?_of_task? {k : KernelData} {t : Tid} {task : Task} (h : k.task? t = some task) :
    ∃ ref : KernelData.TaskAt k t, k.taskAt? t = some ref ∧ ref.task = task := by
  have present : (k.task? t).isSome = true := by rw [h]; rfl
  refine ⟨⟨present⟩, by simp [KernelData.taskAt?, present], ?_⟩
  exact Option.some.inj ((TaskAt.lookup ⟨present⟩).symm.trans h)

theorem taskAt?_none {k : KernelData} {t : Tid} (h : k.taskAt? t = none) : k.task? t = none := by
  unfold KernelData.taskAt? at h
  split at h
  · exact nomatch h
  · rename_i hn
    cases hk : k.task? t with
    | none => rfl
    | some _ => rw [hk] at hn; exact absurd rfl hn

theorem userExecution?_of {k : KernelData} {t : Tid} {task : Task} (hcurrent : k.current = some t)
    (h : k.task? t = some task) (huser : task.phase = .user)
    (hspace : (k.space? task.space).isSome = true) :
    ∃ ref : KernelData.UserExecution k t, k.userExecution? t = some ref ∧ ref.task = task := by
  obtain ⟨ref, href, htask⟩ := taskAt?_of_task? h
  have user : ref.task.phase.isUser = true := by rw [htask, huser]; rfl
  have spacePresent : (k.space? ref.task.space).isSome = true := by rw [htask]; exact hspace
  refine ⟨{ toTaskAt := ref, selected := hcurrent, user, spacePresent }, ?_, htask⟩
  simp only [KernelData.userExecution?, href, bind, Option.bind]
  rw [dite_eq_left_of_eq_true (eq_true hcurrent), dite_eq_left_of_eq_true (eq_true user),
    dite_eq_left_of_eq_true (eq_true spacePresent)]
  rfl

theorem pendingSyscall?_of {k : KernelData} {t : Tid} {task : Task} {entry : SyscallEntry}
    (hcurrent : k.current = some t) (h : k.task? t = some task)
    (hphase : task.phase = .syscall entry) :
    ∃ ref : KernelData.PendingSyscall k t, k.pendingSyscall? t = some ref ∧ ref.task = task ∧
      ref.entry = entry := by
  obtain ⟨ref, href, htask⟩ := taskAt?_of_task? h
  have pending : ref.task.phase.syscallEntry?.isSome = true := by rw [htask, hphase]; rfl
  refine ⟨{ toTaskAt := ref, selected := hcurrent, pending }, ?_, htask, ?_⟩
  · simp only [KernelData.pendingSyscall?, href, bind, Option.bind]
    rw [dite_eq_left_of_eq_true (eq_true hcurrent), dite_eq_left_of_eq_true (eq_true pending)]
    rfl
  · simp only [KernelData.PendingSyscall.entry, KernelData.PendingSyscall.task]
    simp only [htask, hphase, Task.Phase.syscallEntry?, Option.get_some]

end LinuxUserProofs
