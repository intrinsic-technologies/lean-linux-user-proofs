import LinuxUserProofs.Process.SyncFilePair

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUserProofs.VM LinuxUser.Syscalls.Memory

private abbrev blank (sp : AddressSpace) (start : Nat) (region : AddressSpace.Region) :=
  sp.mapRegion start region fun _ => { backing := none }

private theorem blank_page (sp : AddressSpace) (start : Nat) (region : AddressSpace.Region) (v : Nat) :
    (blank sp start region).pages[v]? = if start ≤ v ∧ v < start + region.pageCount then
      some ({backing := none} : AddressSpace.Page) else sp.pages[v]? :=
  LinuxUserProofs.Memory.Regions.mapRegion_page sp start v region _

private theorem blank_pair {rho a b j s} (rel : ChildSpace rho a b j s) (start region) :
    ChildSpace rho (blank a start region) (blank b start region) j s := by
  constructor
  · by_cases zero : region.pageCount = 0 <;>
      simp [blank,AddressSpace.mapRegion,AddressSpace.unmapPages,zero,rel.regions]
  · by_cases zero : region.pageCount = 0 <;>
      simpa [blank,AddressSpace.mapRegion,AddressSpace.unmapPages,zero] using rel.executable
  · by_cases zero : region.pageCount = 0 <;>
      simpa [blank,AddressSpace.mapRegion,AddressSpace.unmapPages,zero] using rel.programBreak
  · by_cases zero : region.pageCount = 0 <;>
      simpa [blank,AddressSpace.mapRegion,AddressSpace.unmapPages,zero] using rel.imageDataBytes
  · intro v
    rw [blank_page,blank_page]
    split
    · rfl
    · exact rel.pages v
  · intro v p q pa pb jp sq ap bq
    rw [blank_page] at jp sq
    split at jp
    · obtain rfl := Option.some.inj jp; contradiction
    · rename_i outside
      rw [ite_eq_right outside] at sq
      exact rel.backed v p q pa pb jp sq ap bq

private theorem blank_allocated {a j} (alloc : PtesAllocated a j) (start region) :
    PtesAllocated (blank a start region) j := by
  intro v page id hp backing
  rw [blank_page] at hp
  split at hp
  · obtain rfl := Option.some.inj hp; contradiction
  · exact alloc v page id hp backing

theorem ChildSpace.mapFilePages_zero {j s ji si a b rho file size left right}
    (jr : KernelData.space? j ji = some a) (sr : KernelData.space? s si = some b)
    (rel : ChildSpace rho a b j.backing s.backing) (ja : PtesAllocated a j.backing) (sa : PtesAllocated b s.backing)
    (jl : j.fileSystem.contents.get? file = some (.known size left))
    (sl : s.fileSystem.contents.get? file = some (.known size right))
    (jbound : ∀ {i p : Nat}, left[i]? = some p → p < j.backing.nextPage)
    (sbound : ∀ {i q : Nat}, right[i]? = some q → q < s.backing.nextPage)
    (pages : FilePagesMatch rho size left right j.backing s.backing)
    (args : Mmap.Arguments) (addr : Nat) (mayWrite : Bool) :
    let u := Mmap.mapFilePages j ji args file addr mayWrite ⟨0,Nat.zero_le _⟩
    let v := Mmap.mapFilePages s si args file addr mayWrite ⟨0,Nat.zero_le _⟩
    u = {j with spaces := u.spaces} ∧ v = {s with spaces := v.spaces} ∧
      ∃ a' b', u.space? ji = some a' ∧ v.space? si = some b' ∧
        ChildSpace rho a' b' u.backing v.backing ∧ PtesAllocated a' u.backing ∧ PtesAllocated b' v.backing := by
  let start := addr / BackingStore.pageSize
  let region : AddressSpace.Region := {
    pageCount := Range.pageCount args.length, permissions := args.permissions
    kind := Mmap.fileKind args mayWrite ⟨file,args.offset.toNat / BackingStore.pageSize⟩ }
  let prep (k : KernelData) (id : AddressSpaceId) := k.modifySpace id (blank · start region)
  have image {k : KernelData} {id sp} (row : k.space? id = some sp) :
      (prep k id).space? id = some (blank sp start region) := by
    dsimp only [prep]; rw [LinuxUserProofs.space?_modifySpace_self,row]; rfl
  obtain ⟨jd,sd⟩ := pages.dense
  have paired := ChildSpace.syncFile (image jr) (image sr) (blank_pair rel start region) jl sl pages
  obtain ⟨a',b',ju,sv,equiv⟩ := paired
  have installed (k : KernelData) (id : AddressSpaceId) :
      Mmap.mapFilePages k id args file addr mayWrite ⟨0,Nat.zero_le _⟩ = (prep k id).syncFile file := by
    simp only [Mmap.mapFilePages,Nat.zero_mul,KernelData.copyFilePages,↓reduceIte]
    rfl
  dsimp only
  rw [installed j ji,installed s si]
  exact ⟨syncFile_dense_tables (k := prep j ji) jl jd,syncFile_dense_tables (k := prep s si) sl sd,
    a',b',ju,sv,equiv,PtesAllocated.syncFile (image jr) ju jl jd jbound (blank_allocated ja start region),
    PtesAllocated.syncFile (image sr) sv sl sd sbound (blank_allocated sa start region)⟩

end LinuxUserProofs.EngineProjection
