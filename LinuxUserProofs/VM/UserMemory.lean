import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.VM.SyscallCommon
import LinuxUserProofs.Step.DataModel

namespace LinuxUserProofs.VM

section

open X86Proofs LinuxUser LinuxUser.Machine LinuxUserProofs
open X86.Machine LinuxUserProofs.Platform
open X86.UserProcess (CodeMap)

theorem memByte_memStore_kernel (code : CodeMap) (mem : KernelData) (a : BitVec 64)
    {n : Nat} (v : BitVec n) (hn : n ≤ 128) (hw : Writable code mem a (n / 8))
    (i : Nat) (hi : i < n / 8) :
    memByte (memStore mem a v) (a + BitVec.ofNat 64 i) = storedByte v i := by
  letI : Bindings := Profile.bindings 0
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := true)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel 0 true
  letI := dataModel 0 true
  have h := memStore_read_self mem a v hn hw.2.1 hw.1 i hi
  simp only [memByte, h, Option.getD_some]

private theorem byte_writeByte_self (space : AddressSpace) (backing : BackingStore)
    (address : Nat) (value : UInt8) (located : ∃ page offset,
      Memory.location space address = some (page, offset)) :
    Memory.byte space (space.writeByte backing address value) address = value := by
  obtain ⟨page, offset, located⟩ := located
  unfold AddressSpace.writeByte
  cases resolved : space.resolve address with
  | none => simp [Memory.location, resolved] at located
  | some cell =>
    obtain ⟨mapping, page', offset'⟩ := cell
    have same : (page', offset') = (page, offset) := by
      simpa [Memory.location, resolved] using located
    cases same
    simp only [Memory.byte, located]
    rw [Memory.read_write _ _ _ _ _ _ (Memory.location_offset _ _ _ _ located)
      (Memory.location_offset _ _ _ _ located)]
    simp

private theorem byte_foldl_writeBytes_self (space : AddressSpace) (address : Nat)
    (bytes : List UInt8) : ∀ (start : Nat) (backing : BackingStore),
    (∀ i, i < bytes.length → ∃ page offset,
      Memory.location space (address + (start + i)) = some (page, offset)) →
    (∀ i, i < bytes.length → ∀ j, j < bytes.length → i ≠ j →
      ∀ cell, Memory.location space (address + (start + i)) = some cell →
        Memory.location space (address + (start + j)) ≠ some cell) →
    ∀ i (inside : i < bytes.length),
      Memory.byte space ((bytes.zipIdx start).foldl
        (fun b e => space.writeByte b (address + e.2) e.1) backing)
        (address + (start + i)) = bytes[i] := by
  induction bytes with
  | nil => intro start backing located injective i inside; simp at inside
  | cons head rest ih =>
    intro start backing located injective i inside
    simp only [List.zipIdx_cons, List.foldl_cons]
    cases i with
    | zero =>
      rw [LinuxUserProofs.VM.byte_foldl_writeByte space space address (address + (start + 0))
        (rest.zipIdx (start + 1)) _ ?_]
      · exact byte_writeByte_self space backing (address + start) head
          (by simpa using located 0 (by simp))
      · intro e member cell found
        have lower := List.le_snd_of_mem_zipIdx member
        have upper := List.snd_lt_of_mem_zipIdx member
        have bound : e.2 - start < (head :: rest).length := by simp only [List.length_cons]; omega
        have unequal : e.2 - start ≠ 0 := by omega
        have eq : start + (e.2 - start) = e.2 := by omega
        exact injective (e.2 - start) bound 0 (by simp) unequal cell (by simpa [eq] using found)
    | succ i =>
      have loc : ∀ j, j < rest.length → ∃ page offset,
          Memory.location space (address + (start + 1 + j)) = some (page, offset) := by
        intro j hj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using located (j+1) (by simpa using hj)
      have inj : ∀ j, j < rest.length → ∀ k, k < rest.length → j ≠ k →
          ∀ cell, Memory.location space (address + (start + 1 + j)) = some cell →
            Memory.location space (address + (start + 1 + k)) ≠ some cell := by
        intro j hj k hk ne cell found
        have h := injective (j+1) (by simpa using hj) (k+1) (by simpa using hk)
          (by omega) cell
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using found)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (start+1) (space.writeByte backing (address+start) head) loc inj i (by simpa using inside)

theorem byte_writeBytes_self {space : AddressSpace} {backing written : BackingStore}
    {address : Nat} {bytes : List UInt8}
    (stored : space.writeBytes backing address bytes = some written)
    (allocated : ∀ i, i < bytes.length → ∃ page offset,
      Memory.location space (address + i) = some (page, offset) ∧ page < backing.nextPage)
    (injective : ∀ i, i < bytes.length → ∀ j, j < bytes.length → i ≠ j →
      ∀ cell, Memory.location space (address + i) = some cell →
        Memory.location space (address + j) ≠ some cell)
    (i : Nat) (inside : i < bytes.length) :
    Memory.byte space written (address + i) = bytes[i] := by
  unfold AddressSpace.writeBytes at stored
  simp only [Option.bind_eq_bind, guard] at stored
  split at stored
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at stored
    subst written
    have located : ∀ j, j < bytes.length → ∃ page offset,
        Memory.location space (address + (0 + j)) = some (page, offset) := by
      intro j hj
      obtain ⟨page, offset, loc, _⟩ := allocated j hj
      exact ⟨page, offset, by simpa using loc⟩
    simpa using byte_foldl_writeBytes_self space address bytes 0 backing located
      (by simpa using injective) i inside
  · simp [failure] at stored

theorem memStore16_eq_writeBytes {k : KernelData} {space : AddressSpace}
    {a : BitVec 64} {r : BitVec 16} {backing : BackingStore}
    (selected : k.currentSpace? = some space)
    (bound : a.toNat + 2 ≤ Memory.userLimit)
    (stored : space.writeBytes k.backing a.toNat
      [UInt8.ofNat (r.toNat % 256), UInt8.ofNat (r.toNat / 256)] = some backing) :
    memStore k a r = {k with backing := backing} := by
  unfold AddressSpace.writeBytes at stored
  simp only [Option.bind_eq_bind, guard] at stored
  split at stored
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at stored
    subst backing
    have spaceEq : Memory.space k = space :=
      congrArg (fun o : Option AddressSpace => o.getD { }) selected
    have next : (a + 1).toNat = a.toNat + 1 := by
      rw [BitVec.toNat_add]
      change (a.toNat + 1) % 2^64 = a.toNat + 1
      apply Nat.mod_eq_of_lt
      have : Memory.userLimit < 2^64 := by decide
      omega
    have low : UInt8.ofNat r.toNat = UInt8.ofNat (r.toNat % 256) := by
      apply UInt8.toNat_inj.mp
      simp
    simp only [memStore, List.range_succ, List.range_zero, List.nil_append,
      List.foldl_cons, List.foldl_nil, List.foldl_append, BitVec.add_zero]
    change Machine.Platform.writeByte (Machine.Platform.writeByte k a.toNat
      (UInt8.ofNat (r.toNat >>> 0))) (a+1).toNat (UInt8.ofNat (r.toNat >>> 8)) = _
    rw [Memory.writeByte_eq, Memory.writeByte_eq]
    simp only [Nat.shiftRight_eq_div_pow, next]
    have same (b : BackingStore) : Memory.space ({k with backing := b} : KernelData) = space := by
      change Memory.space k = space
      exact spaceEq
    simp only [same]
    have writeEq (b : BackingStore) (x : Nat) (v : UInt8) :
        Memory.writeByte space b x v = space.writeByte b x v := by
      unfold Memory.writeByte Memory.location AddressSpace.writeByte
      cases space.resolve x with
      | none => rfl
      | some x => rcases x with ⟨_, _, _⟩; rfl
    simp only [writeEq, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    simp only [Nat.reducePow, Nat.div_one, low, Nat.add_zero, Nat.zero_add]
  · simp [failure] at stored

theorem extractLsb'_memLoad {σ : Type} [PhysicalMemory σ] (mem : σ) (a : BitVec 64) {n : Nat} (s w : Nat)
    (hs : s % 8 = 0) (hw : w % 8 = 0) (h : s + w ≤ n) :
    (memLoad mem a n).extractLsb' s w = memLoad mem (a + BitVec.ofNat 64 (s / 8)) w := by
  symm
  apply memLoad_eq_of_memByte hw
  intro i hi
  have hx : (memLoad mem a n).extractLsb' (8 * (s / 8 + i)) 8 =
      ((memLoad mem a n).extractLsb' s w).extractLsb' (8 * i) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb']
    simp [hk, show 8 * i + k < w by omega, show 8 * (s / 8 + i) + k = s + (8 * i + k) by omega]
  rw [storedByte_extractLsb', ← hx, ← storedByte_extractLsb',
    storedByte_memLoad mem a (s / 8 + i) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]

end

section

open X86 X86.Machine X86.Helpers LinuxUser LinuxUserProofs

private theorem go_end (space : AddressSpace) (backing : BackingStore)
    (access : AddressSpace.Access) (a len n : Nat) :
    AddressSpace.accessiblePrefix.go space backing access a len (a + len) n = a + len := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [AddressSpace.accessiblePrefix.go]
    split
    · split
      · have h : min (a + len) (( (a + len) / BackingStore.pageSize + 1) * BackingStore.pageSize) = a + len := by
          simp only [BackingStore.pageSize]
          omega
        rw [h]
        exact ih
      · rfl
    · rfl

private theorem go_full (space : AddressSpace) (backing : BackingStore)
    (access : AddressSpace.Access) (a len : Nat)
    (good : ∀ p, a ≤ p → p < a + len → ∃ m, space.mappingAt? p = some m ∧
      m.kernelAllows access = true ∧ m.backing.any backing.allocated = true)
    (n last : Nat) (lower : a ≤ last) (upper : last ≤ a + len)
    (enough : (a + len - 1) / BackingStore.pageSize < last / BackingStore.pageSize + n) :
    AddressSpace.accessiblePrefix.go space backing access a len last n = a + len := by
  induction n generalizing last with
  | zero =>
    have : last = a + len := by
      simp only [BackingStore.pageSize] at enough
      omega
    subst last
    rfl
  | succ n ih =>
    by_cases done : last = a + len
    · subst last
      exact go_end space backing access a len (n + 1)
    · obtain ⟨m, mapped, allows, allocated⟩ := good last lower (by omega)
      simp only [AddressSpace.mappingAt?] at mapped
      simp only [AddressSpace.accessiblePrefix.go, mapped, allows, allocated,
        Bool.true_and, ↓reduceIte]
      by_cases ended : min (a + len) ((last / BackingStore.pageSize + 1) * BackingStore.pageSize) = a + len
      · rw [ended]
        exact go_end space backing access a len n
      · apply ih
        · simp only [BackingStore.pageSize]
          omega
        · exact Nat.min_le_left _ _
        · simp only [BackingStore.pageSize] at enough ended ⊢
          omega

theorem accessiblePrefix_of_accessible (mem : KernelData) (a : BitVec 64) (len : Nat)
    (access : Memory_Access_Type)
    (mode : access = .Memory_Read ∨ access = .Memory_Write)
    (accessible : Accessible access mem a len)
    (bound : a.toNat + len ≤ Memory.userLimit)
    (allocated : ∀ address bp offset,
      Memory.location (Memory.space mem) address = some (bp, offset) → bp < mem.backing.nextPage) :
    (Memory.space mem).accessiblePrefix mem.backing (Machine.Platform.access access) a.toNat len = len := by
  by_cases empty : len = 0
  · subst len
    simp [AddressSpace.accessiblePrefix]
  · have good : ∀ p, a.toNat ≤ p → p < a.toNat + len → ∃ m,
        (Memory.space mem).mappingAt? p = some m ∧
        m.kernelAllows (Machine.Platform.access access) = true ∧
        m.backing.any mem.backing.allocated = true := by
      intro p lower upper
      obtain ⟨m, mapped, permitted⟩ := accessible (p - a.toNat) (by omega)
      have addr : a.toNat + (p - a.toNat) = p := by omega
      rw [addr] at mapped
      obtain ⟨bp, backed⟩ := Memory.backed_of_page_permissions permitted
      have located : Memory.location (Memory.space mem) p = some (bp, p % BackingStore.pageSize) := by
        simp [Memory.location, AddressSpace.resolve, mapped, backed]
      have alloc := allocated p bp _ located
      refine ⟨m, mapped, ?_, ?_⟩
      · rcases m with ⟨backing, ⟨r, w, e⟩, kind, grows, state⟩
        rcases mode with mode | mode <;> subst access <;>
          cases kind <;> cases state <;> cases r <;> cases w <;> cases e <;>
          simp_all [AddressSpace.Mapping.kernelAllows, AddressSpace.Mapping.pagePermissions,
            AddressSpace.Mapping.present, AddressSpace.Permissions.allows, Machine.Platform.access]
      · simp [backed, BackingStore.allocated, alloc]
    unfold AddressSpace.accessiblePrefix
    rw [ite_eq_right empty]
    rw [go_full (Memory.space mem) mem.backing (Machine.Platform.access access) a.toNat len good
      (BackingStore.pagesSpanned a.toNat len) a.toNat (Nat.le_refl _) (by omega) ?_]
    · omega
    · simp only [BackingStore.pagesSpanned, BackingStore.pageSize]
      omega

private theorem readPrefix_bytes_eq_map (space : AddressSpace) (backing : BackingStore)
    (a n : Nat) (bound : a + n ≤ AddressSpace.userAddressLimit)
    (reads : ∀ i, i < n → space.readByte? backing .read (a + i) =
      some (space.readByte backing (a + i))) :
    (space.readPrefix backing .read a n).bytes =
      (List.range n).map (fun i => space.readByte backing (a + i)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have user : AddressSpace.isUserAddress a = true := by
      simp only [AddressSpace.isUserAddress, decide_eq_true_eq]
      omega
    have head := reads 0 (by omega)
    simp only [Nat.add_zero] at head
    have tail := ih (a + 1) (by omega) (by
      intro i inside
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using reads (i + 1) (by omega))
    simp only [AddressSpace.readPrefix, user, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, head, tail, List.range_succ_eq_map, List.map_cons,
      List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i inside
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    congr 1
    omega

theorem readPrefix_bytes_of_readBytes {mem : KernelData} {space : AddressSpace}
    {a : BitVec 64} {n : Nat} {bytes : List UInt8}
    (selected : mem.currentSpace? = some space)
    (readable : Readable mem a n)
    (bound : a.toNat + n ≤ AddressSpace.userAddressLimit)
    (read : space.readBytes mem.backing a.toNat n = some bytes) :
    (space.readPrefix mem.backing .read a.toNat n).bytes = bytes := by
  have readableBytes : ∀ i, i < n →
      space.readByte? mem.backing .read (a.toNat + i) =
        some (space.readByte mem.backing (a.toNat + i)) := by
    intro i inside
    obtain ⟨mapping, mapped, permitted⟩ := readable.2 i inside
    have current : Memory.space mem = space :=
      congrArg (fun o : Option AddressSpace => o.getD { }) selected
    rw [current] at mapped
    obtain ⟨page, backed⟩ := Memory.backed_of_page_permissions permitted
    have allows : mapping.permissions.allows .read = true := by
      cases kind : mapping.kind <;> cases state : mapping.fileState <;>
        simpa [AddressSpace.Mapping.pagePermissions, backed, kind, state,
          Machine.Platform.access, AddressSpace.Permissions.allows, Bool.or_assoc] using permitted
    simp [AddressSpace.readByte?, AddressSpace.readByte, AddressSpace.resolve,
      mapped, backed, allows]
  have prefixBytes := readPrefix_bytes_eq_map space mem.backing a.toNat n bound readableBytes
  have full : space.accessiblePrefix mem.backing .read a.toNat n = n := by
    by_cases full : space.accessiblePrefix mem.backing .read a.toNat n = n
    · exact full
    · simp [AddressSpace.readBytes, full, guard, failure] at read
  simp [AddressSpace.readBytes, full, guard] at read
  exact prefixBytes.trans read

theorem readPrefix_of_memLoad {mem : KernelData} {space : AddressSpace} {a : BitVec 64}
    {bytes : List UInt8} (hspace : mem.currentSpace? = some space)
    (bound : a.toNat + bytes.length ≤ AddressSpace.userAddressLimit)
    (mapped : ∀ i, i < bytes.length → ∃ mapping, space.mappingAt? (a.toNat + i) = some mapping ∧
      mapping.pagePermissions.allows .read = true ∧
        mapping.backing.any mem.backing.allocated = true)
    (holds : ∀ i (h : i < bytes.length),
      X86Proofs.memLoad mem (a + BitVec.ofNat 64 i) 8 = bytes[i].toBitVec) :
    space.accessiblePrefix mem.backing .read a.toNat bytes.length = bytes.length ∧
      (space.readPrefix mem.backing .read a.toNat bytes.length).bytes = bytes := by
  have same : Memory.space mem = space := by simp only [Memory.space, hspace, Option.getD_some]
  have limit : AddressSpace.userAddressLimit ≤ Memory.userLimit := by
    simp only [AddressSpace.userAddressLimit, Memory.userLimit, BackingStore.pageSize]; omega
  have full : space.accessiblePrefix mem.backing .read a.toNat bytes.length = bytes.length := by
    by_cases empty : bytes.length = 0
    · rw [empty]
      simp [AddressSpace.accessiblePrefix]
    · have good : ∀ p, a.toNat ≤ p → p < a.toNat + bytes.length → ∃ m,
          space.mappingAt? p = some m ∧ m.kernelAllows .read = true ∧
          m.backing.any mem.backing.allocated = true := by
        intro p lower upper
        obtain ⟨m, found, permitted, alloc⟩ := mapped (p - a.toNat) (by omega)
        rw [show a.toNat + (p - a.toNat) = p by omega] at found
        refine ⟨m, found, ?_, alloc⟩
        obtain ⟨bp, backed⟩ := Memory.backed_of_page_permissions permitted
        rcases m with ⟨backing, ⟨r, w, e⟩, kind, grows, state⟩
        cases kind <;> cases state <;> cases r <;> cases w <;> cases e <;>
          simp_all [AddressSpace.Mapping.kernelAllows, AddressSpace.Mapping.pagePermissions,
            AddressSpace.Mapping.present, AddressSpace.Permissions.allows]
      unfold AddressSpace.accessiblePrefix
      rw [ite_eq_right empty]
      rw [go_full space mem.backing .read a.toNat bytes.length good
        (BackingStore.pagesSpanned a.toNat bytes.length) a.toNat (Nat.le_refl _) (by omega) ?_]
      · omega
      · simp only [BackingStore.pagesSpanned, BackingStore.pageSize]
        omega
  refine ⟨full, ?_⟩
  have reads : ∀ i, i < bytes.length → space.readByte? mem.backing .read (a.toNat + i) =
      some (space.readByte mem.backing (a.toNat + i)) := by
    intro i inside
    obtain ⟨mapping, found, permitted, -⟩ := mapped i inside
    obtain ⟨page, backed⟩ := Memory.backed_of_page_permissions permitted
    have allows : mapping.permissions.allows .read = true := by
      cases kind : mapping.kind <;> cases state : mapping.fileState <;>
        simpa [AddressSpace.Mapping.pagePermissions, backed, kind, state,
          AddressSpace.Permissions.allows, Bool.or_assoc] using permitted
    simp [AddressSpace.readByte?, AddressSpace.readByte, AddressSpace.resolve, found, backed,
      allows]
  rw [readPrefix_bytes_eq_map space mem.backing a.toNat bytes.length bound reads]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i _ inside
    rw [List.getElem_map, List.getElem_range]
    have atAddr : (a + BitVec.ofNat 64 i).toNat = a.toNat + i :=
      toNat_add_ofNat (n := bytes.length) (by omega) inside
    have low : (a + BitVec.ofNat 64 i).toNat < Memory.userLimit := by omega
    have eq := holds i inside
    simp only [X86Proofs.memLoad, show (8 : Nat) / 8 = 1 from rfl, List.range_one, List.foldl_cons,
      List.foldl_nil, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.zero_or,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero] at eq
    have raw := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _), UInt8.toNat_toBitVec]
      at raw
    have result := UInt8.toNat_inj.mp raw
    rw [memByte_kernel _ _ low, atAddr, ← Memory.readByte_eq] at result
    simpa only [Machine.Platform.readByte, hspace] using result

end

section

open X86Proofs LinuxUser LinuxUserProofs

theorem currentSpace_setTask (k : KernelData) (tid : Tid) (old new : Task)
    (current : k.current = some tid) (found : k.task? tid = some old)
    (space : new.space = old.space) :
    (k.setTask tid new).currentSpace? = k.currentSpace? := by
  simp only [KernelData.currentSpace?, KernelData.currentTask?, setTask_current,
    current, Option.bind_some, task?_setTask, ↓reduceIte, found, space]
  rfl

theorem currentSpace_setTask_of_found (k : KernelData) (t : Tid) (old new : Task)
    (found : k.task? t = some old) (space : new.space = old.space) :
    (k.setTask t new).currentSpace? = k.currentSpace? := by
  cases hc : k.current with
  | none =>
    simp only [KernelData.currentSpace?, KernelData.currentTask?, setTask_current, hc,
      Option.bind_none]
  | some t' =>
    by_cases e : t' = t
    · subst e
      exact currentSpace_setTask k t' old new hc found space
    · have e' : ¬t = t' := fun h => e h.symm
      simp only [KernelData.currentSpace?, KernelData.currentTask?, setTask_current, hc,
        Option.bind_some, task?_setTask, e', ↓reduceIte]
      rfl

theorem memLoad_setTask (k : KernelData) (tid : Tid) (old new : Task)
    (current : k.current = some tid) (found : k.task? tid = some old)
    (space : new.space = old.space) (a : BitVec 64) (n : Nat) :
    memLoad (k.setTask tid new) a n = memLoad k a n := by
  apply memLoad_congr
  intro i hi
  have read (q : Nat) : Machine.Platform.readByte (k.setTask tid new) q =
      Machine.Platform.readByte k q := by
    unfold Machine.Platform.readByte
    rw [currentSpace_setTask k tid old new current found space]
    rfl
  simp only [memByte, X86.Machine.PhysicalMemory.read, read]

theorem memStore_setTask (k : KernelData) (tid : Tid) (old new : Task)
    (current : k.current = some tid) (found : k.task? tid = some old)
    (space : new.space = old.space) (a : BitVec 64) {n : Nat} (value : BitVec n) :
    memStore (k.setTask tid new) a value = (memStore k a value).setTask tid new := by
  unfold memStore
  generalize List.range (n / 8) = indices
  induction indices generalizing k with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    have write : X86.Machine.PhysicalMemory.write (k.setTask tid new)
        (a + BitVec.ofNat 64 i) (UInt8.ofNat (value.toNat >>> (8 * i))) =
        (X86.Machine.PhysicalMemory.write k (a + BitVec.ofNat 64 i)
          (UInt8.ofNat (value.toNat >>> (8 * i)))).setTask tid new := by
      change Machine.Platform.writeByte (k.setTask tid new) _ _ =
        (Machine.Platform.writeByte k _ _).setTask tid new
      unfold Machine.Platform.writeByte
      rw [currentSpace_setTask k tid old new current found space]
      cases k.currentSpace? <;> rfl
    rw [write]
    apply ih
    · change (Machine.Platform.writeByte k _ _).current = some tid
      unfold Machine.Platform.writeByte
      cases k.currentSpace? <;> exact current
    · change (Machine.Platform.writeByte k _ _).task? tid = some old
      unfold Machine.Platform.writeByte
      cases k.currentSpace? <;> exact found

end

end LinuxUserProofs.VM
