import LinuxUserProofs.Step.Growth
import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.EngineProjection

open LinuxUser

private theorem phase_only (k : KernelData) (tid other : Tid) :
    ((k.modifyTask tid fun t => {t with phase := .user}).task? other).map Task.signalFault =
      (k.task? other).map Task.signalFault := by
  rw [task?_modifyTask]
  split
  · subst other
    cases k.task? tid <;> rfl
  · rfl

theorem repairWrite_fault_history {k u : KernelData} {tid : Tid} {trap : Trap}
    (repair : Attempt.repairWrite? k tid trap = some u) (other : Tid) :
    (u.task? other).map Task.signalFault = (k.task? other).map Task.signalFault := by
  unfold Attempt.repairWrite? at repair
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repair
  obtain ⟨_, _, t, _, _, _, _, _, copy, copied, rfl⟩ := repair
  rw [phase_only]
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copied
  rfl

theorem growStack_fault_history {k u : KernelData} {tid : Tid} {trap : Trap} {fails : Bool}
    (growth : Attempt.growStack? k tid trap fails = some u) (other : Tid) :
    (u.task? other).map Task.signalFault = (k.task? other).map Task.signalFault := by
  obtain ⟨_, _, t, start, count, perm, kind, _, _, rfl⟩ := growStack?_eq_some growth
  rw [phase_only]
  unfold StackGrowth.grow
  split <;> rfl

end LinuxUserProofs.EngineProjection
