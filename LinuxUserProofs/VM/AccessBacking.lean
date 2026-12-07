import LinuxUserProofs.VM.SyscallCommon
import LinuxUserProofs.Memory.AddressSpace

namespace LinuxUserProofs.VM
open LinuxUser
open LinuxUserProofs.Memory (accessiblePrefix_eq_accessiblePrefixScan accessiblePrefixScan getElem?_mappings)
theorem AccessOk.withBacking {k : KernelData} {access address length}
    (h : AccessOk k access address length) {b : BackingStore}
    (cursor : b.nextPage = k.backing.nextPage) :
    AccessOk {k with backing := b} access address length := by
  have pref (sp : AddressSpace) : sp.accessiblePrefix b access address length =
      sp.accessiblePrefix k.backing access address length := by
    have alloc : b.allocated = k.backing.allocated := by
      funext p
      simp only [BackingStore.allocated, cursor]
    simp only [accessiblePrefix_eq_accessiblePrefixScan, accessiblePrefixScan,
      alloc]
  intro task ht
  obtain ⟨stop, ok⟩ := h task ht
  refine ⟨?_, ?_⟩
  · rw [← stop]
    unfold KernelData.pastEndStop?
    change (k.space? task.space).bind _ = (k.space? task.space).bind _
    congr 1
    funext sp
    dsimp only
    rw [pref sp]
    rfl
  · intro sp hs
    rw [pref sp]
    rcases ok sp hs with full | grow
    · exact Or.inl full
    · right
      intro start count perms kind
      intro bad
      apply grow start count perms kind
      have hs' : ({k with backing := b} : KernelData).space? task.space = some sp := hs
      simp only [StackGrowth.accessOutcome,hs',pref] at bad
      simp only [StackGrowth.accessOutcome,show k.space? task.space = some sp from hs]
      exact bad
end LinuxUserProofs.VM
