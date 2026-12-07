import LinuxUserProofs.VM.Timer
import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.ExitGroup

namespace LinuxUserProofs.VM

open LinuxUser

structure LastExitReady (k : KernelData) (t : Tid) (pid : ProcessId) : Prop where
  group : ∃ proc, k.process? pid = some proc ∧ proc.parentThread = none
  notGlobalInit : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()
  children : pid = .namespaceInit → t = k.namespaceReaper → ∀ other child,
    k.process? other = some child → other ≠ pid →
    child.exitStatus.isSome = true ∧ child.parentThread = some t

theorem LastExitReady.of_only_process {k : KernelData} {t : Tid} {pid : ProcessId}
    {p : LinuxUser.Process} (found : k.process? pid = some p) (parent : p.parentThread = none)
    (only : ∀ other child, k.process? other = some child → other = pid)
    (ordinary : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) : LastExitReady k t pid :=
  ⟨⟨p,found,parent⟩,ordinary,fun _ _ other child entry different => (different (only other child entry)).elim⟩

theorem LastExitReady.of_tables {a b : KernelData} {t pid} (h : LastExitReady a t pid)
    (table : b.processes = a.processes) (ns : b.hostFacts.nestedPidNamespace = a.hostFacts.nestedPidNamespace)
    (reaper : b.namespaceReaper = a.namespaceReaper) : LastExitReady b t pid := by
  have lookup (p : ProcessId) : b.process? p = a.process? p := by simp [KernelData.process?, table]
  obtain ⟨proc, entry, parent⟩ := h.group
  exact ⟨⟨proc, (lookup _).trans entry, parent⟩, ns ▸ h.notGlobalInit,
    fun init leader other child found ne =>
      h.children init (leader.trans reaper) _ _ ((lookup other).symm.trans found) ne⟩

theorem LastExitReady.afterTimers {a b : KernelData} {t pid}
    (expired : TimersExpired a b) (h : LastExitReady a t pid) : LastExitReady b t pid := by
  induction expired with
  | refl => exact h
  | expire _ _ _ _ _ ih => exact ih (h.of_tables rfl rfl rfl)

theorem LastExitReady.of_valid {k : KernelData} {t : Tid} {task : Task}
    (valid : k.valid = true) (found : k.task? t = some task)
    (only : ∀ i a, k.task? i = some a → i = t) (zombies : NoExternalZombie k)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) :
    LastExitReady k t task.process := by
  simp only [KernelData.valid, Bool.and_eq_true] at valid
  have tables := valid.1.1.1.1.1.1.1
  have tasks := List.all_eq_true.mp tables.1.2
  have processes := List.all_eq_true.mp tables.2
  have here := tasks (t,task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at here
  obtain ⟨proc, group, _⟩ := (Option.any_eq_true _ _).mp here.1.1.1.1.1.2
  have parents (pid : ProcessId) (p : LinuxUser.Process) (lookup : k.process? pid = some p) := by
    have checked := processes (pid,p) (process_mem_toList lookup)
    simp only [Bool.and_eq_true] at checked
    exact And.intro checked.1.2 checked.2
  have owner (pid : ProcessId) (p : LinuxUser.Process) (lookup : k.process? pid = some p)
      {i : Tid} (parent : p.parentThread = some i) : i = t ∧ task.process ≠ pid := by
    have check := (parents pid p lookup).2
    simp only [parent, Option.all_some] at check
    obtain ⟨other, entry, different⟩ := (Option.any_eq_true _ _).mp check
    have same := only i other entry
    subst i
    rw [found] at entry
    cases entry
    exact ⟨rfl, by simpa using different⟩
  refine ⟨⟨proc, group, ?_⟩, ordinary, ?_⟩
  · cases hp : proc.parentThread with
    | none => rfl
    | some i => exact ((owner _ _ group hp).2 rfl).elim
  · intro _ _ pid p lookup distinct
    have status : p.exitStatus.isSome = true := by
      rcases Bool.or_eq_true_iff.mp (parents pid p lookup).1 with h | live
      · exact h
      · obtain ⟨⟨i,other⟩, hm, eq⟩ := List.any_eq_true.mp live
        have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
        have same := only i other entry
        subst i
        rw [show k.tasks[t]? = some task from found] at entry
        cases entry
        exact (distinct (beq_iff_eq.mp eq).symm).elim
    refine ⟨status, ?_⟩
    cases hp : p.parentThread with
    | none => have h := zombies pid p lookup; simp [hp, status] at h
    | some i => rw [(owner _ _ lookup hp).1]

end LinuxUserProofs.VM
