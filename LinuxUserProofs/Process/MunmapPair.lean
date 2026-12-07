import LinuxUserProofs.Process.StackGrowthPages
import LinuxUserProofs.Memory.Regions
import LinuxUser.Syscalls.Memory.Munmap

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls.Memory

private theorem split_regions (sp : AddressSpace) (start : Nat) :
    (sp.splitAt start).regions =
      match sp.region? start with
      | none => sp.regions
      | some (first,r) => if start == first then sp.regions else
        (sp.regions.insert first (r.slice 0 (start-first))).insert start
          (r.slice (start-first) (r.pageCount-(start-first))) := by
  cases h : sp.region? start with
  | none => simp [AddressSpace.splitAt,h]
  | some pair =>
    obtain ⟨first,r⟩ := pair
    by_cases eq : start = first
    · subst first; simp [AddressSpace.splitAt,h]
    · simp [AddressSpace.splitAt,h,eq]

private theorem split_fields (sp : AddressSpace) (v : Nat) :
    (sp.splitAt v).pages = sp.pages ∧ (sp.splitAt v).executable = sp.executable ∧
      (sp.splitAt v).programBreak = sp.programBreak ∧ (sp.splitAt v).imageDataBytes = sp.imageDataBytes := by
  unfold AddressSpace.splitAt
  split <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ChildSpace.splitAt {rho a b j s} (rel : ChildSpace rho a b j s) (v : Nat) :
    ChildSpace rho (a.splitAt v) (b.splitAt v) j s := by
  obtain ⟨jp,je,jb,jd⟩ := split_fields a v
  obtain ⟨sp,se,sb,sd⟩ := split_fields b v
  refine ⟨?_,je.trans (rel.executable.trans se.symm),jb.trans (rel.programBreak.trans sb.symm),
    jd.trans (rel.imageDataBytes.trans sd.symm),?_,?_⟩
  · simp only [split_regions,AddressSpace.region?,rel.regions]
  · simpa only [jp,sp] using rel.pages
  · simpa only [jp,sp] using rel.backed

theorem ChildSpace.splitRange {rho a b j s} (rel : ChildSpace rho a b j s) (start count : Nat) :
    ChildSpace rho (a.splitRange start count) (b.splitRange start count) j s := by
  unfold AddressSpace.splitRange
  split
  · exact rel
  · exact (rel.splitAt start).splitAt (start+count)

theorem PtesAllocated.splitRange {sp store} (prior : PtesAllocated sp store) (start count : Nat) :
    PtesAllocated (sp.splitRange start count) store := by
  unfold AddressSpace.splitRange
  split
  · exact prior
  · simpa only [PtesAllocated,(split_fields (sp.splitAt start) (start+count)).1,(split_fields sp start).1] using prior

private theorem unmap_pte (sp : AddressSpace) (start count v : Nat) :
    (sp.unmapPages start count).pages[v]? = if v < start ∨ start+count ≤ v then sp.pages[v]? else none :=
  LinuxUserProofs.Memory.Regions.unmapPages_page sp start count v

theorem ChildSpace.unmapPages {rho a b j s} (rel : ChildSpace rho a b j s) (start count : Nat) :
    ChildSpace rho (a.unmapPages start count) (b.unmapPages start count) j s := by
  by_cases zero : count = 0
  · simpa [AddressSpace.unmapPages,zero] using rel
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [AddressSpace.unmapPages,zero,rel.regions]
  · simpa [AddressSpace.unmapPages,zero] using rel.executable
  · simpa [AddressSpace.unmapPages,zero] using rel.programBreak
  · simpa [AddressSpace.unmapPages,zero] using rel.imageDataBytes
  · intro v
    simp only [unmap_pte]
    split
    · exact rel.pages v
    · rfl
  · intro v p q pa pb hp hq
    rw [unmap_pte] at hp hq
    split at hp
    next outside => exact rel.backed v p q pa pb hp (by simpa only [ite_eq_left outside] using hq)
    next => contradiction

theorem PtesAllocated.unmapPages {sp store} (prior : PtesAllocated sp store) (start count : Nat) :
    PtesAllocated (sp.unmapPages start count) store := by
  intro v p id found backed
  rw [unmap_pte] at found
  split at found
  · exact prior v p id found backed
  · contradiction

def ChildSpace.munmapChoice {rho a b j s} (rel : ChildSpace rho a b j s) {args} :
    Munmap.Choice a args → Munmap.Choice b args
  | .released => .released
  | .failed errno allowed => .failed errno (by
    have equiv (v n : Nat) : a.Unmapped v n ↔ b.Unmapped v n := by simp only [AddressSpace.Unmapped,rel.regions]
    simpa only [Munmap.mayFailWith,Munmap.removesNothing,decide_eq_decide.mpr (equiv _ _)] using allowed)

theorem ChildSpace.munmap_answers {rho a b j s} (rel : ChildSpace rho a b j s) {args} (ch : Munmap.Choice a args) :
    (rel.munmapChoice ch).toAnswers = ch.toAnswers := by cases ch <;> rfl

end LinuxUserProofs.EngineProjection
