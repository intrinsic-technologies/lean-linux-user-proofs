import LinuxUserProofs.Memory
import LinuxUserProofs.Step.Tasks

open LinuxUser

namespace LinuxUserProofs.Execution

theorem selected_space (s : KernelData)
    (present : s.currentSpace? = some (LinuxUserProofs.Memory.space s)) :
    s.space? (LinuxUserProofs.Memory.spaceId s) = some (LinuxUserProofs.Memory.space s) := by
  cases current : s.currentTask? with
  | none => simp [KernelData.currentSpace?, current] at present
  | some task =>
    simpa only [KernelData.currentSpace?, current, Option.bind_some,
      LinuxUserProofs.Memory.spaceId, Option.map_some, Option.getD_some] using present

theorem modifySpace_self (s : KernelData) (id : AddressSpaceId) (f : AddressSpace → AddressSpace) :
    (s.modifySpace id f).space? id = (s.space? id).map f := by
  simp [KernelData.modifySpace, KernelData.space?]

theorem modifySpace_currentSpace (s : KernelData) (f : AddressSpace → AddressSpace) :
    (s.modifySpace (LinuxUserProofs.Memory.spaceId s) f).currentSpace? = s.currentSpace?.map f := by
  cases current : s.currentTask? with
  | none =>
    unfold KernelData.currentSpace?
    change (s.currentTask?.bind _)= _
    rw [current]
    rfl
  | some task =>
    have id : LinuxUserProofs.Memory.spaceId s = task.space := by
      simp only [LinuxUserProofs.Memory.spaceId, current, Option.map_some, Option.getD_some]
    rw [id]
    unfold KernelData.currentSpace?
    change (s.currentTask?.bind (fun current => (s.modifySpace task.space f).space? current.space)) = _
    rw [current]
    simp only [Option.bind_some]
    exact modifySpace_self s task.space f

end LinuxUserProofs.Execution
