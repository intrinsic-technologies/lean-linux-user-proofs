import LinuxUserProofs.Process.KernelAccessPair
import LinuxUserProofs.Memory.Regions

namespace LinuxUserProofs.EngineProjection

open LinuxUser

def PrivateFilesReadOnly (sp : AddressSpace) : Prop :=
  ∀ start region filePage, sp.regions.get? start = some region → region.kind = .privateFile filePage →
    region.permissions.write = false

theorem PrivateFilesReadOnly.noCopy {sp : AddressSpace} (files : PrivateFilesReadOnly sp)
    {v m} (mapped : sp.mapping? v = some m) (writable : m.permissions.write = true) : m.showsFile = false := by
  unfold AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at mapped
  obtain ⟨data, _, ⟨first, region⟩, found, rfl⟩ := mapped
  have entry : sp.regions.get? first = some region :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ found).1
  change region.permissions.write = true at writable
  cases kind : region.kind with
  | privateFile page => simp [files first region page entry kind] at writable
  | _ =>
    cases data.backing <;> simp [AddressSpace.Mapping.showsFile, AddressSpace.Region.mapping,
      AddressSpace.BackingKind.advance, *]

theorem PrivateFilesReadOnly.repairWrite {k : KernelData} {tid : Tid} {t : Task} {sp : AddressSpace}
    (files : PrivateFilesReadOnly sp) (task : k.task? tid = some t) (space : k.space? t.space = some sp) (trap : Trap) :
    Attempt.repairWrite? k tid trap = none := by
  simp only [Attempt.repairWrite?, guard, Option.bind_eq_bind, task, KernelData.mappingAt?, space,
    Option.bind_some, AddressSpace.mappingAt?]
  split
  · cases hm : sp.mapping? (trap.cr2.toNat / BackingStore.pageSize) with
    | none => rfl
    | some m =>
      simp only [Option.bind_some]
      split
      · rename_i ok
        have no := VM.copyFilePage_none space (page := trap.cr2.toNat / BackingStore.pageSize)
          (fun q hq => (Option.some.inj (hq.symm.trans hm)) ▸ files.noCopy hm ok)
        simp only [no, Option.bind_none]
        rfl
      · rfl
  · rfl

private theorem PrivateFilesReadOnly.copyPagesAux {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    (files : PrivateFilesReadOnly sp) (space : k.space? id = some sp) (n v : Nat) :
    KernelData.copyFilePages.go id k v n = k := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [KernelData.copyFilePages.go]
    split
    · rfl
    simp only [space, Option.bind_some]
    cases hm : sp.mapping? v with
    | none => rfl
    | some m =>
      cases ok : m.kernelAllows .write with
      | false => simp [ok]
      | true =>
        have writable : m.permissions.write = true := (Bool.and_eq_true_iff.mp ok).1
        have no := VM.copyFilePage_none space (page := v)
          (fun q hq => (Option.some.inj (hq.symm.trans hm)) ▸ files.noCopy hm writable)
        simp [ok, no, ih]

theorem PrivateFilesReadOnly.copyFilePages {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    (files : PrivateFilesReadOnly sp) (space : k.space? id = some sp) (addr len : Nat) :
    k.copyFilePages id addr len = k := by
  unfold KernelData.copyFilePages
  split
  · rfl
  · exact files.copyPagesAux space _ _

theorem PrivateFilesReadOnly.copyToUser {k : KernelData} {t : Task} {sp : AddressSpace}
    (files : PrivateFilesReadOnly sp) (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (addr : Nat) (bytes : List UInt8) :
    k.copyToUser addr bytes = (sp.writeBytes k.backing addr bytes).map (fun b => {k with backing := b}) := by
  have chosen : k.currentSpace? = some sp := by simp [KernelData.currentSpace?, task, space]
  simp only [KernelData.copyToUser, task, Option.bind_eq_bind, Option.bind_some,
    files.copyFilePages space, chosen]
  cases sp.writeBytes k.backing addr bytes <;> rfl

theorem PrivateFilesReadOnly.failedStore {k : KernelData} {t : Task} {sp : AddressSpace}
    (files : PrivateFilesReadOnly sp) (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (addr len : Nat) : k.failedStore addr len = k := by
  have test (v : Nat) : (sp.mapping? v).any (fun m => m.showsFile && m.permissions.write) = false := by
    cases hm : sp.mapping? v with
    | none => rfl
    | some m =>
      cases ok : m.permissions.write with
      | false => simp [ok]
      | true => simp [ok, files.noCopy hm ok]
  unfold KernelData.failedStore
  simp only [task, space, Option.bind_some, test, Bool.and_false]
  split
  · rfl
  · have empty (xs : List Nat) : xs.takeWhile (fun _ => false) = [] := by cases xs <;> rfl
    simp only [empty, List.foldl_nil, ite_self]

theorem ChildSpace.copyToUser {rho a b} {j s : KernelData} {jt st : Task}
    (paired : ChildSpace rho a b j.backing s.backing) (files : PrivateFilesReadOnly b)
    (left : MappedPagesAllocated a j.backing) (right : MappedPagesAllocated b s.backing)
    (jointTask : j.currentTask? = some jt) (soloTask : s.currentTask? = some st)
    (jointSpace : j.space? jt.space = some a) (soloSpace : s.space? st.space = some b)
    (addr : Nat) (bytes : List UInt8) :
    Option.Rel (fun x y => x = {j with backing := x.backing} ∧ y = {s with backing := y.backing} ∧
      ChildSpace rho a b x.backing y.backing) (j.copyToUser addr bytes) (s.copyToUser addr bytes) := by
  have jfiles : PrivateFilesReadOnly a := by simpa only [PrivateFilesReadOnly, paired.regions] using files
  rw [jfiles.copyToUser jointTask jointSpace, files.copyToUser soloTask soloSpace]
  have stored := paired.writeBytes left right addr bytes
  generalize a.writeBytes j.backing addr bytes = xs at stored ⊢
  generalize b.writeBytes s.backing addr bytes = ys at stored ⊢
  cases stored with
  | none => exact .none
  | some rel => exact .some ⟨rfl, rfl, rel⟩

end LinuxUserProofs.EngineProjection
