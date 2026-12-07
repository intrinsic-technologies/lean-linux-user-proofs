import LinuxUserProofs.Step.SyscallChoices
import LinuxUserProofs.Step.Syscalls
import LinuxUserProofs.Step.KvmRelease

open LinuxUser

namespace LinuxUserProofs.SyscallReplies

variable {cpu : Syscalls.CpuInfo}

theorem mmap_withDriverReleaseOnReturn_run (kernel : KernelData)
    (arguments : Syscalls.Memory.Mmap.Arguments)
    (packet : List Syscalls.Answer) (supported : Syscalls.Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Syscalls.Memory.Range.byteLength arguments.length)) = false)
    (referenced : ∀ choice : Syscalls.Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Syscalls.Memory.Mmap.Form.ofAnonymous arguments),
      (Syscalls.Memory.Mmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel)
        (LinuxUserProofs.Memory.space kernel) arguments choice).kernel.allKvmReferenced = true)
    (present : kernel.currentTask?.isSome = true) :
    Syscalls.runOutcome kernel packet (Syscalls.withDriverReleaseOnReturn
      (Syscalls.Outcome.returns <$> Syscalls.Memory.Mmap.execute arguments)) cpu =
      Syscalls.run kernel packet (Syscalls.Memory.Mmap.execute arguments) cpu := by
  apply KvmRelease.withDriverReleaseOnReturn_run
  intro value context ran
  obtain ⟨choice, kernelEq⟩ :=
    Syscalls.mmap_execute_kernel kernel arguments packet supported apic value context ran
  rw [kernelEq]
  refine ⟨referenced choice, ?_⟩
  have sameTasks : ∀ other : KernelData, other.tasks = kernel.tasks → other.task? = kernel.task? :=
    fun other same => funext fun tid => by simp only [KernelData.task?, same]
  unfold KernelData.currentTask? at present ⊢
  rw [Syscalls.mmap_current, sameTasks _ (Syscalls.mmap_tasks _ _ _)]
  exact present

theorem munmap_withDriverReleaseOnReturn_run (kernel : KernelData)
    (arguments : Syscalls.Memory.Munmap.Arguments)
    (packet : List Syscalls.Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Syscalls.Memory.Range.byteLength arguments.length) = false)
    (untagged : Syscalls.Memory.Munmap.validOnlyUntagged arguments = false)
    (referenced : ∀ choice : Syscalls.Memory.Munmap.Choice (LinuxUserProofs.Memory.space kernel) arguments,
      (Syscalls.Memory.Munmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) arguments
        choice).kernel.allKvmReferenced = true)
    (present : kernel.currentTask?.isSome = true) :
    Syscalls.runOutcome kernel packet (Syscalls.withDriverReleaseOnReturn
      (Syscalls.Outcome.returns <$> Syscalls.Memory.Munmap.execute arguments)) cpu =
      Syscalls.run kernel packet (Syscalls.Memory.Munmap.execute arguments) cpu := by
  apply KvmRelease.withDriverReleaseOnReturn_run
  intro value context ran
  obtain ⟨choice, kernelEq⟩ :=
    Syscalls.munmap_execute_kernel kernel arguments packet apic untagged value context ran
  rw [kernelEq]
  refine ⟨referenced choice, ?_⟩
  have sameTasks : ∀ other : KernelData, other.tasks = kernel.tasks → other.task? = kernel.task? :=
    fun other same => funext fun tid => by simp only [KernelData.task?, same]
  unfold KernelData.currentTask? at present ⊢
  rw [Syscalls.munmap_current, sameTasks _ (Syscalls.munmap_tasks _ _ _)]
  exact present

end LinuxUserProofs.SyscallReplies
