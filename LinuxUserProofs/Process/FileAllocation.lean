import LinuxUserProofs.Process.CheckpointAliases

namespace LinuxUserProofs.EngineProjection
open LinuxUser

def InodeAllocated (k : KernelData) (file : FileId) : Prop :=
  ∀ {size ps}, k.fileSystem.contents.get? file = some (.known size ps) →
    ∀ {i p : Nat}, ps[i]? = some p → p < k.backing.nextPage

theorem InodeAllocated.of_valid {k : KernelData} (valid : k.valid = true) (file : FileId) :
    InodeAllocated k file := by
  have pages : k.fileSystem.pages.all k.backing.allocated = true := by
    simp only [KernelData.valid, Bool.and_eq_true] at valid
    exact valid.2.1
  intro size ps contents i p hit
  apply of_decide_eq_true
  apply List.all_eq_true.mp pages p
  exact List.mem_flatMap.mpr ⟨(file,.known size ps),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr contents,
    List.mem_map.mpr ⟨(i,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩⟩

theorem InodeAllocated.transport {k u : KernelData} {file} (old : InodeAllocated k file)
    (row : u.fileSystem.contents.get? file = k.fileSystem.contents.get? file)
    (cursor : k.backing.nextPage ≤ u.backing.nextPage) : InodeAllocated u file := by
  intro size ps entry i p hit
  exact Nat.lt_of_lt_of_le (old (row.symm.trans entry) hit) cursor

theorem InodeAllocated.of_row {k : KernelData} {file size ps}
    (atFile : k.fileSystem.contents.get? file = some (.known size ps))
    (low : ∀ {i p : Nat}, ps[i]? = some p → p < k.backing.nextPage) : InodeAllocated k file := by
  intro _ other found i p h
  cases Option.some.inj (atFile.symm.trans found)
  exact low h

end LinuxUserProofs.EngineProjection
