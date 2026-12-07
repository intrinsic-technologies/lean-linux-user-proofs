import LinuxUser.Syscalls
import LinuxUserProofs.Memory

open LinuxUser

namespace LinuxUserProofs.Syscalls

theorem mmap_tasks (kernel : KernelData) (arguments : Syscalls.Memory.Mmap.Arguments)
    (choice : Syscalls.Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
      (Syscalls.Memory.Mmap.Form.ofAnonymous arguments)) :
    (Syscalls.Memory.Mmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) (LinuxUserProofs.Memory.space kernel) arguments choice).kernel.tasks = kernel.tasks := by
  cases choice <;> simp only [Syscalls.Memory.Mmap.effect, Syscalls.Memory.Mmap.Choice.resolve]
  all_goals split <;> (first | rfl | (split <;> rfl))

theorem mmap_current (kernel : KernelData) (arguments : Syscalls.Memory.Mmap.Arguments)
    (choice : Syscalls.Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
      (Syscalls.Memory.Mmap.Form.ofAnonymous arguments)) :
    (Syscalls.Memory.Mmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) (LinuxUserProofs.Memory.space kernel) arguments choice).kernel.current = kernel.current := by
  cases choice <;> simp only [Syscalls.Memory.Mmap.effect, Syscalls.Memory.Mmap.Choice.resolve]
  all_goals split <;> (first | rfl | (split <;> rfl))

theorem munmap_tasks (kernel : KernelData) (arguments : Syscalls.Memory.Munmap.Arguments)
    {space : AddressSpace} (choice : Syscalls.Memory.Munmap.Choice space arguments) :
    (Syscalls.Memory.Munmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) arguments choice).kernel.tasks = kernel.tasks := by
  cases choice <;> simp only [Syscalls.Memory.Munmap.effect] <;> split <;> rfl

theorem munmap_current (kernel : KernelData) (arguments : Syscalls.Memory.Munmap.Arguments)
    {space : AddressSpace} (choice : Syscalls.Memory.Munmap.Choice space arguments) :
    (Syscalls.Memory.Munmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) arguments choice).kernel.current = kernel.current := by
  cases choice <;> simp only [Syscalls.Memory.Munmap.effect] <;> split <;> rfl

end LinuxUserProofs.Syscalls
