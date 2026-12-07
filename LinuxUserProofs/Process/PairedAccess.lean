import LinuxUserProofs.Process.PairedMemory
import LinuxUserProofs.Step.MemoryModel

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUserProofs.Memory

def ExecutableAt (sp : AddressSpace) (x : Nat) : Prop :=
  ∃ mapping, sp.mappingAt? x = some mapping ∧ mapping.pagePermissions.execute = true

theorem executableAt_iff (sp : AddressSpace) (store : BackingStore) (addr : Nat) :
    ExecutableAt sp addr ↔ (sp.readByte? store .execute addr).isSome = true := by
  unfold ExecutableAt AddressSpace.readByte? AddressSpace.resolve
  cases mapped : sp.mappingAt? addr with
  | none => simp
  | some m =>
    cases page : m.backing with
    | none => simp [AddressSpace.Mapping.pagePermissions, page]
    | some id =>
      have permit : m.pagePermissions.execute = m.permissions.execute := by
        cases kind : m.kind <;> cases state : m.fileState <;>
          simp [AddressSpace.Mapping.pagePermissions, page, kind, state]
      cases ok : m.permissions.execute <;> simp [page, permit, ok, AddressSpace.Permissions.allows]

structure ExecutionMemory (a b : KernelData) : Prop where
  memory : MemoryAgrees (space a) (space b) a.backing b.backing
  execute : ∀ x, ExecutableAt (space a) x ↔ ExecutableAt (space b) x

theorem ExecutionMemory.symm {a b : KernelData} (rel : ExecutionMemory a b) : ExecutionMemory b a :=
  ⟨⟨fun x y => (rel.memory.aliases x y).symm, fun x => (rel.memory.bytes x).symm⟩,
    fun x => (rel.execute x).symm⟩

theorem ExecutionMemory.codeAt {a b : KernelData} (rel : ExecutionMemory a b)
    {rip : BitVec 64} {bytes : List UInt8} (code : CodeAt a rip bytes) : CodeAt b rip bytes := by
  intro i hi
  obtain ⟨m, mapped, ok, value⟩ := code i hi
  obtain ⟨m', mapped', ok'⟩ := (rel.execute _).mp ⟨m, mapped, ok⟩
  exact ⟨m', mapped', ok', (rel.memory.bytes _).symm.trans value⟩

private theorem fetch_none {k : KernelData} {x : Nat} (denied : ¬ ExecutableAt (space k) x) :
    Attempt.fetch k x = none := by
  unfold Attempt.fetch
  cases chosen : k.currentSpace? with
  | none => rfl
  | some sp =>
    have selected : space k = sp := by simp [space, chosen]
    cases got : sp.mappingAt? x with
    | none => simp [got]
    | some m =>
      have no : m.pagePermissions.execute = false := by
        cases yes : m.pagePermissions.execute with
        | false => rfl
        | true => exact False.elim (denied ⟨m, selected ▸ got, yes⟩)
      simp [got, no, guard]

theorem ExecutionMemory.fetch {a b : KernelData} (rel : ExecutionMemory a b) :
    Attempt.fetch a = Attempt.fetch b := by
  funext x
  by_cases ok : ExecutableAt (space a) x
  · obtain ⟨m', mapped', run'⟩ := (rel.execute x).mp ok
    obtain ⟨m, mapped, run⟩ := ok
    rw [fetch_of_mapping a x m mapped run, fetch_of_mapping b x m' mapped' run', rel.memory.bytes]
  · rw [fetch_none ok, fetch_none (fun h => ok ((rel.execute x).mpr h))]

theorem ExecutionMemory.memLoad {a b : KernelData} (rel : ExecutionMemory a b)
    (addr : BitVec 64) (width : Nat) :
    X86Proofs.memLoad a addr width = X86Proofs.memLoad b addr width := by
  have physical (atByte : BitVec 64) : X86.Machine.PhysicalMemory.read a atByte =
      X86.Machine.PhysicalMemory.read b atByte := by
    change (if _ then _ else _) = (if _ then _ else _)
    simp only [readByte_eq, rel.memory.bytes]
  simp only [X86Proofs.memLoad, X86Proofs.memByte, physical]

theorem ExecutionMemory.writeByte {a b : KernelData} (rel : ExecutionMemory a b)
    (x : Nat) (value : UInt8) :
    ExecutionMemory (Machine.Platform.writeByte a x value) (Machine.Platform.writeByte b x value) := by
  constructor
  · simpa only [writeByte_space, writeByte_backing] using rel.memory.write x value
  · simpa only [writeByte_space] using rel.execute

theorem ExecutionMemory.memStore {a b : KernelData} (rel : ExecutionMemory a b)
    (addr : BitVec 64) {n : Nat} (v : BitVec n) :
    ExecutionMemory (X86Proofs.memStore a addr v) (X86Proofs.memStore b addr v) := by
  let put (k : KernelData) (i : Nat) := Machine.Platform.writeByte k
    (addr + BitVec.ofNat 64 i).toNat (UInt8.ofNat (v.toNat >>> (8 * i)))
  suffices h : ∀ xs : List Nat, ∀ a b, ExecutionMemory a b →
      ExecutionMemory (xs.foldl put a) (xs.foldl put b) from h _ _ _ rel
  intro xs
  induction xs with
  | nil => exact fun _ _ h => h
  | cons i xs ih => exact fun a b h => ih (put a i) (put b i) (h.writeByte _ _)

end LinuxUserProofs.EngineProjection
