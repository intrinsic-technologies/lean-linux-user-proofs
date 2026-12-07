import LinuxUserProofs.Process.ChildSpace
import LinuxUserProofs.Memory.AddressSpace
import LinuxUserProofs.VM.UserCopy

namespace LinuxUserProofs.EngineProjection

open LinuxUser

def MappedPagesAllocated (sp : AddressSpace) (store : BackingStore) : Prop :=
  ∀ v m page, sp.mapping? v = some m → m.backing = some page → store.allocated page = true

theorem mappedPagesAllocated_of_valid {k : KernelData} {sid : AddressSpaceId} {sp : AddressSpace}
    (valid : k.valid = true) (found : (sid, sp) ∈ k.spaces.toList) : MappedPagesAllocated sp k.backing := by
  intro v m page mapped backed
  have spaces : k.spaces.toList.all (fun (_, space) =>
      space.valid && space.executable.all k.fileSystem.metadata.contains &&
      space.interpreter.all k.fileSystem.metadata.contains &&
      space.mappings.toList.all (fun (_, mapping) =>
        mapping.backing.all k.backing.allocated && k.mappingAgrees mapping)) = true := by
    simp only [KernelData.valid, Bool.and_eq_true] at valid
    exact valid.1.1.1.1.1.1.2
  have all := List.all_eq_true.mp spaces (sid, sp) found
  have members := (Bool.and_eq_true_iff.mp all).2
  have lookup : sp.mappings[v]? = some m := by
    exact (LinuxUserProofs.Memory.getElem?_mappings sp v).trans mapped
  have item := List.all_eq_true.mp members (v, m) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup)
  simpa only [backed, Option.all_some] using (Bool.and_eq_true_iff.mp item).1

def mappingView (m : AddressSpace.Mapping) : AddressSpace.Mapping :=
  {m with backing := m.backing.map fun _ => 0}

private theorem view_lookup (sp : AddressSpace) (v : Nat) :
    (sp.mapping? v).map mappingView =
      (sp.pages[v]?.map pageView).bind fun p =>
        (sp.region? v).map fun r => r.2.mapping (v-r.1) p := by
  unfold AddressSpace.mapping?
  simp only [Std.TreeMap.get?_eq_getElem?]
  cases sp.pages[v]? <;> cases sp.region? v <;> rfl

theorem ChildSpace.mappings {rho a b real stand} (space : ChildSpace rho a b real stand) (v : Nat) :
    (a.mapping? v).map mappingView = (b.mapping? v).map mappingView := by
  rw [view_lookup, view_lookup, space.pages]
  simp only [AddressSpace.region?, space.regions]

private def checks (m : AddressSpace.Mapping) (access : AddressSpace.Access) : Bool × Bool :=
  (m.kernelAllows access, m.showsFile)

private theorem checks_view (m : AddressSpace.Mapping) (access : AddressSpace.Access) :
    checks (mappingView m) access = checks m access := by
  cases m with
  | mk backing perm kind grows state =>
    cases backing <;> cases kind <;> cases state <;> rfl

private theorem allocated_test {sp : AddressSpace} {store : BackingStore}
    (allocated : MappedPagesAllocated sp store) {v m} (found : sp.mapping? v = some m) :
    m.backing.any store.allocated = m.present := by
  cases h : m.backing with
  | none => simp [AddressSpace.Mapping.present, h]
  | some p => simp [AddressSpace.Mapping.present, h, allocated _ _ _ found h]

private theorem permitted_test {sp : AddressSpace} {store : BackingStore} (allocated : MappedPagesAllocated sp store)
    {v m} (found : sp.mapping? v = some m) (access : AddressSpace.Access) :
    (m.kernelAllows access && m.backing.any store.allocated) = m.kernelAllows access := by
  rw [allocated_test allocated found, AddressSpace.Mapping.kernelAllows]
  cases m.present <;> simp

private theorem checks_of_mappings {rho a b real stand} (space : ChildSpace rho a b real stand) (v : Nat)
    {x y} (left : a.mapping? v = some x) (right : b.mapping? v = some y) (access : AddressSpace.Access) :
    checks x access = checks y access := by
  have same := space.mappings v
  rw [left, right] at same
  exact (checks_view x access).symm.trans ((congrArg (checks · access) (Option.some.inj same)).trans (checks_view y access))

theorem ChildSpace.accessiblePrefix {rho a b real stand} (space : ChildSpace rho a b real stand)
    (left : MappedPagesAllocated a real) (right : MappedPagesAllocated b stand)
    (access : AddressSpace.Access) (addr len : Nat) :
    a.accessiblePrefix real access addr len = b.accessiblePrefix stand access addr len := by
  have go (n x : Nat) : AddressSpace.accessiblePrefix.go a real access addr len x n =
      AddressSpace.accessiblePrefix.go b stand access addr len x n := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      simp only [AddressSpace.accessiblePrefix.go]
      have same := space.mappings (x / BackingStore.pageSize)
      cases ja : a.mapping? (x / BackingStore.pageSize) <;> cases sb : b.mapping? (x / BackingStore.pageSize) <;>
        simp only [ja, sb, Option.map_none, Option.map_some] at same
      · rfl
      · contradiction
      · contradiction
      · rename_i m l
        have ok : m.kernelAllows access = l.kernelAllows access := congrArg Prod.fst (checks_of_mappings space _ ja sb access)
        simp only [permitted_test left ja, permitted_test right sb]
        rw [ok, ih]
  simp only [AddressSpace.accessiblePrefix, go]

theorem ChildSpace.showsFileIn {rho a b real stand} (space : ChildSpace rho a b real stand) (addr len : Nat) :
    a.showsFileIn addr len = b.showsFileIn addr len := by
  have go (n v : Nat) : AddressSpace.showsFileIn.go a v n = AddressSpace.showsFileIn.go b v n := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      simp only [AddressSpace.showsFileIn.go, ih]
      have same := space.mappings v
      cases ja : a.mapping? v <;> cases sb : b.mapping? v <;>
        simp only [ja, sb, Option.map_none, Option.map_some] at same
      · rfl
      · contradiction
      · contradiction
      · exact congrArg (fun x => x || _) (congrArg Prod.snd (checks_of_mappings space _ ja sb .write))
  simp only [AddressSpace.showsFileIn, go]

private theorem raw_read (sp : AddressSpace) (store : BackingStore) (x : Nat) :
    sp.readByte store x = Memory.byte sp store x := by
  unfold AddressSpace.readByte Memory.byte Memory.location
  cases sp.resolve x with
  | none => rfl
  | some cell => rcases cell with ⟨_, _, _⟩; rfl

theorem ChildSpace.readBytes {rho a b real stand} (space : ChildSpace rho a b real stand)
    (left : MappedPagesAllocated a real) (right : MappedPagesAllocated b stand) (addr len : Nat) :
    a.readBytes real addr len = b.readBytes stand addr len := by
  simp only [AddressSpace.readBytes, space.accessiblePrefix left right, raw_read, space.byte]

private theorem raw_write (sp : AddressSpace) (store : BackingStore) (x : Nat) (v : UInt8) :
    sp.writeByte store x v = Memory.writeByte sp store x v := by
  unfold AddressSpace.writeByte Memory.writeByte Memory.location
  cases sp.resolve x with
  | none => rfl
  | some cell => rcases cell with ⟨_, _, _⟩; rfl

theorem ChildSpace.writeBytes {rho a b real stand} (space : ChildSpace rho a b real stand)
    (left : MappedPagesAllocated a real) (right : MappedPagesAllocated b stand) (addr : Nat) (bytes : List UInt8) :
    Option.Rel (ChildSpace rho a b) (a.writeBytes real addr bytes) (b.writeBytes stand addr bytes) := by
  have fold (xs : List (UInt8 × Nat)) (m n : BackingStore) (h : ChildSpace rho a b m n) :
      ChildSpace rho a b (xs.foldl (fun k x => a.writeByte k (addr + x.2) x.1) m)
        (xs.foldl (fun k x => b.writeByte k (addr + x.2) x.1) n) := by
    induction xs generalizing m n with
    | nil => exact h
    | cons head tail ih =>
      apply ih
      simpa only [raw_write] using h.writeByte (addr + head.2) head.1
  simp only [AddressSpace.writeBytes, space.accessiblePrefix left right, space.showsFileIn, guard]
  split
  · exact .some (fold _ _ _ space)
  · exact .none

theorem ChildSpace.noFilePages {rho a b real stand} (space : ChildSpace rho a b real stand) {addr len}
    (privatePages : VM.NoFilePages a addr len) : VM.NoFilePages b addr len := by
  intro v lo hi m mapped
  have same := space.mappings v
  cases ja : a.mapping? v with
  | none => simp [ja, mapped] at same
  | some l =>
    exact (congrArg Prod.snd (checks_of_mappings space _ ja mapped .write)).symm.trans (privatePages v lo hi l ja)

theorem ChildSpace.copyToUser_private {rho a b} {j s : KernelData} {jt st : Task}
    (space : ChildSpace rho a b j.backing s.backing)
    (left : MappedPagesAllocated a j.backing) (right : MappedPagesAllocated b s.backing)
    (jointTask : j.currentTask? = some jt) (soloTask : s.currentTask? = some st)
    (jointSpace : j.space? jt.space = some a) (soloSpace : s.space? st.space = some b)
    (addr : Nat) (bytes : List UInt8) (privatePages : VM.NoFilePages a addr bytes.length) :
    Option.Rel (fun x y => x = {j with backing := x.backing} ∧ y = {s with backing := y.backing} ∧
      ChildSpace rho a b x.backing y.backing) (j.copyToUser addr bytes) (s.copyToUser addr bytes) := by
  rw [VM.copyToUser_of_noFile jointTask jointSpace privatePages,
    VM.copyToUser_of_noFile soloTask soloSpace (space.noFilePages privatePages)]
  have stores := space.writeBytes left right addr bytes
  generalize a.writeBytes j.backing addr bytes = xs at stores ⊢
  generalize b.writeBytes s.backing addr bytes = ys at stores ⊢
  cases stores with
  | none => exact .none
  | some rel => exact .some ⟨rfl, rfl, rel⟩

end LinuxUserProofs.EngineProjection
