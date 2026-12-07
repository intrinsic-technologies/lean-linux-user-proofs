import LinuxUserProofs.Process.MunmapPair
import LinuxUser.Syscalls.Memory.Mmap

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls.Memory

theorem ChildSpace.mmap_placement {rho a b j s} (rel : ChildSpace rho a b j s) (floor : Nat) (args : Mmap.Arguments)
    (addr : Nat) (keeps : Bool := true) :
    Mmap.validatePlacement a floor args addr keeps = Mmap.validatePlacement b floor args addr keeps := by
  have free (start count : Nat) : a.Unmapped start count ↔ b.Unmapped start count := by
    simp only [AddressSpace.Unmapped,rel.regions]
  simp only [Mmap.validatePlacement,decide_eq_decide.mpr (free _ _)]

theorem ChildSpace.mmap_validate {rho a b j s} (rel : ChildSpace rho a b j s)
    (floor : Nat) (args : Mmap.Arguments) (addr : Nat) :
    Mmap.validate a floor args addr = Mmap.validate b floor args addr := by
  simp only [Mmap.validate,rel.mmap_placement]

def ChildSpace.mmapChoice {rho a b j s minimum other args form} (rel : ChildSpace rho a b j s)
    (low : minimum = other) : Mmap.Choice a minimum args form → Mmap.Choice b other args form
  | .allocated addr => .allocated ⟨addr.val,by simpa only [Mmap.Arguments.Candidate,AddressSpace.Unmapped,rel.regions,low]
      using addr.property⟩
  | .failed error allowed => .failed error allowed
  | .failedAfterUnmap error replacement allowed => .failedAfterUnmap error replacement (by
    simpa only [Mmap.Form.mayFailAfterUnmapWith,rel.mmap_placement] using allowed)

theorem ChildSpace.mmap_answers {rho a b j s minA minB args form} (rel : ChildSpace rho a b j s)
    (low : minA = minB) (choice : Mmap.Choice a minA args form) :
    (rel.mmapChoice low choice).toAnswers = choice.toAnswers := by cases choice <;> rfl

structure SpaceUpdatePair (j s : KernelData) (ji si : AddressSpaceId) (u v : KernelData) : Prop where
  jointTables : u = {j with spaces := u.spaces, backing := u.backing}
  soloTables : v = {s with spaces := v.spaces, backing := v.backing}
  images : ∃ a b rho, u.space? ji = some a ∧ v.space? si = some b ∧ ChildSpace rho a b u.backing v.backing ∧
    PtesAllocated a u.backing ∧ PtesAllocated b v.backing

private theorem same_images {j s ji si a b rho} (left : KernelData.space? j ji = some a)
    (right : KernelData.space? s si = some b) (rel : ChildSpace rho a b j.backing s.backing)
    (la : PtesAllocated a j.backing) (lb : PtesAllocated b s.backing) : SpaceUpdatePair j s ji si j s :=
  ⟨rfl,rfl,⟨a,b,rho,left,right,rel,la,lb⟩⟩

theorem SpaceUpdatePair.splitRange {j s ji si u v} (h : SpaceUpdatePair j s ji si u v) (first count : Nat) :
    SpaceUpdatePair j s ji si (u.modifySpace ji (·.splitRange first count))
      (v.modifySpace si (·.splitRange first count)) := by
  obtain ⟨a,b,rho,left,right,rel,la,lb⟩ := h.images
  refine ⟨?_,?_,⟨_,_,rho,?_,?_,rel.splitRange first count,la.splitRange first count,lb.splitRange first count⟩⟩
  · exact congrArg (fun k : KernelData => k.modifySpace ji (·.splitRange first count)) h.jointTables
  · exact congrArg (fun k : KernelData => k.modifySpace si (·.splitRange first count)) h.soloTables
  · rw [LinuxUserProofs.space?_modifySpace_self,left]; rfl
  · rw [LinuxUserProofs.space?_modifySpace_self,right]; rfl

theorem SpaceUpdatePair.unmap {j s ji si u v} (h : SpaceUpdatePair j s ji si u v) (first count : Nat) :
    SpaceUpdatePair j s ji si (u.unmapPages ji first count) (v.unmapPages si first count) := by
  obtain ⟨a,b,rho,left,right,rel,la,lb⟩ := h.images
  refine ⟨?_,?_,⟨_,_,rho,?_,?_,rel.unmapPages first count,la.unmapPages first count,lb.unmapPages first count⟩⟩
  · exact congrArg (fun k : KernelData => k.unmapPages ji first count) h.jointTables
  · exact congrArg (fun k : KernelData => k.unmapPages si first count) h.soloTables
  · rw [KernelData.unmapPages,LinuxUserProofs.space?_modifySpace_self,left]; rfl
  · rw [KernelData.unmapPages,LinuxUserProofs.space?_modifySpace_self,right]; rfl

theorem SpaceUpdatePair.fresh {j s ji si u v} (h : SpaceUpdatePair j s ji si u v) (first count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool) :
    SpaceUpdatePair j s ji si (u.mapFreshPages ji first count perms kind grows)
      (v.mapFreshPages si first count perms kind grows) := by
  obtain ⟨a,b,rho,left,right,rel,la,lb⟩ := h.images
  have image (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace) (row : k.space? sid = some sp) :
      (k.mapFreshPages sid first count perms kind grows).space? sid =
        some (sp.mapPages first k.backing.nextPage count perms kind grows) := by
    simp only [KernelData.mapFreshPages,LinuxUserProofs.space?_modifySpace_self]
    change (k.space? sid).map _ = _
    rw [row]; rfl
  refine ⟨?_,?_,⟨_,_,_,image _ _ _ left,image _ _ _ right,rel.mapFresh la lb _ _ _ _ _,
    la.mapFresh _ _ _ _ _,lb.mapFresh _ _ _ _ _⟩⟩
  · exact congrArg (fun k : KernelData => k.mapFreshPages ji first count perms kind grows) h.jointTables
  · exact congrArg (fun k : KernelData => k.mapFreshPages si first count perms kind grows) h.soloTables

theorem ChildSpace.anonymous_mmap {j s ji si a b rho args}
    (left : KernelData.space? j ji = some a) (right : KernelData.space? s si = some b)
    (rel : ChildSpace rho a b j.backing s.backing) (la : PtesAllocated a j.backing) (lb : PtesAllocated b s.backing)
    (low : j.placementFloor = s.placementFloor) (cap : j.capMmapFloor = s.capMmapFloor)
    (ch : Mmap.Choice a j.placementFloor args (Mmap.Form.ofAnonymous args)) :
    let joint := Mmap.effect j ji a args ch
    let solo := Mmap.effect s si b args (rel.mmapChoice low ch)
    joint.value = solo.value ∧ SpaceUpdatePair j s ji si joint.kernel solo.kernel := by
  have original := same_images left right rel la lb
  have checks (addr : Nat) :
      Mmap.validate a j.capMmapFloor args addr = Mmap.validate b s.capMmapFloor args addr := by
    rw [rel.mmap_validate, cap]
  cases off : args.offset.toNat % BackingStore.pageSize != 0 with
  | true => exact (by simp only [Mmap.effect,off,↓reduceIte]; exact ⟨rfl,original⟩)
  | false =>
    simp only [Mmap.effect,off,Bool.false_eq_true,↓reduceIte]
    cases ch with
    | allocated addr =>
      cases check : Mmap.validate b s.capMmapFloor args addr.val <;>
        simp only [Mmap.Choice.resolve,ChildSpace.mmapChoice,checks,check,Mmap.install,Syscalls.Effect.returning]
      · exact ⟨True.intro,original.fresh _ _ _ _ _⟩
      · exact ⟨True.intro,original⟩
    | failed errno ok =>
      cases early : args.replaces && (Mmap.validate b s.capMmapFloor args args.addressHint.toNat).isNone <;>
        simp only [Mmap.Choice.resolve,ChildSpace.mmapChoice,checks,early,Bool.false_eq_true,↓reduceIte,Syscalls.Effect.returning]
      · exact ⟨True.intro,original⟩
      · exact ⟨True.intro,original.splitRange _ _⟩
    | failedAfterUnmap errno fixed ok =>
      cases check : Mmap.validate b s.capMmapFloor args args.addressHint.toNat <;>
        simp only [Mmap.Choice.resolve,ChildSpace.mmapChoice,checks,check,Syscalls.Effect.returning]
      · exact ⟨True.intro,original.unmap _ _⟩
      · exact ⟨True.intro,original⟩

end LinuxUserProofs.EngineProjection
