import LinuxUserProofs.Memory.Location

namespace LinuxUserProofs

open LinuxUser

theorem read_writeByte_of_location_ne (kernel : KernelData) (address : Nat) (value : UInt8)
    (page offset : Nat) (inside : offset < BackingStore.pageSize)
    (distinct : Memory.location (Memory.space kernel) address ≠ some (page, offset)) :
    (Machine.Platform.writeByte kernel address value).backing.read page offset =
      kernel.backing.read page offset := by
  rw [Memory.writeByte_backing]
  unfold Memory.writeByte
  cases located : Memory.location (Memory.space kernel) address with
  | none => rfl
  | some place =>
    obtain ⟨page', offset'⟩ := place
    simp only
    rw [Memory.read_write _ _ _ _ _ _ (Memory.location_offset _ _ _ _ located) inside]
    have different : ¬(page', offset') = (page, offset) := fun same =>
      distinct (located.trans (congrArg some same))
    simp only [different, ↓reduceIte]

theorem readByte_writeByte_self (kernel : KernelData) (address : Nat) (value : UInt8)
    (mapping : AddressSpace.Mapping)
    (mapped : (Memory.space kernel).mappingAt? address = some mapping)
    (allowed : mapping.pagePermissions.allows .write = true) :
    Machine.Platform.readByte (Machine.Platform.writeByte kernel address value) address =
      value := by
  obtain ⟨page, backed⟩ := Memory.backed_of_page_permissions allowed
  have located := Memory.location_of_mapping _ address mapping page mapped backed
  have inside : address % BackingStore.pageSize < BackingStore.pageSize :=
    Nat.mod_lt _ (by unfold BackingStore.pageSize; decide)
  rw [Memory.readByte_eq, Memory.writeByte_space, Memory.writeByte_backing]
  unfold Memory.byte Memory.writeByte
  rw [located]
  simp only
  rw [Memory.read_write _ _ _ _ _ _ inside inside]
  simp

theorem readByte_writeByte_of_offset_ne (kernel : KernelData) (address other : Nat)
    (value : UInt8)
    (different : address % BackingStore.pageSize ≠ other % BackingStore.pageSize) :
    Machine.Platform.readByte (Machine.Platform.writeByte kernel address value) other =
      Machine.Platform.readByte kernel other := by
  rw [Memory.readByte_eq, Memory.readByte_eq, Memory.writeByte_space, Memory.writeByte_backing]
  exact Memory.byte_writeByte_of_location_ne _ _ _ _ _
    (Memory.location_ne_of_offset_ne _ _ _ different)

theorem physicalRead_writeByte_of_offset_ne (kernel : KernelData) (address : Nat)
    (other : BitVec 64) (value : UInt8)
    (different : address % BackingStore.pageSize ≠ other.toNat % BackingStore.pageSize) :
    X86.Machine.PhysicalMemory.read (Machine.Platform.writeByte kernel address value) other =
      X86.Machine.PhysicalMemory.read kernel other := by
  rw [Memory.physicalRead_eq, Memory.physicalRead_eq,
    readByte_writeByte_of_offset_ne kernel address other.toNat value different]

end LinuxUserProofs
