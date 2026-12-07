import LinuxUserProofs.Memory.Location
import LinuxUserProofs.Step.Tasks
import X86Proofs.Core.Operand

namespace LinuxUserProofs.TwoProcessFrame

open LinuxUser
open LinuxUserProofs.Memory

def SeparatedAt (writer peer : AddressSpace) (address other : Nat) : Prop :=
  ∀ place, location writer address = some place → location peer other ≠ some place

theorem byte_writeByte (kernel : KernelData) (peer : AddressSpace) (address other : Nat)
    (value : UInt8) (separate : SeparatedAt (space kernel) peer address other) :
    byte peer (Machine.Platform.writeByte kernel address value).backing other =
      byte peer kernel.backing other := by
  rw [writeByte_backing]
  exact byte_writeByte_of_separate _ _ _ _ _ _ separate

theorem byte_fold_writes (peer : AddressSpace) (other : Nat) (stores : List (Nat × UInt8))
    (kernel : KernelData)
    (separate : ∀ w ∈ stores, SeparatedAt (space kernel) peer w.1 other) :
    byte peer (stores.foldl (fun k w => Machine.Platform.writeByte k w.1 w.2) kernel).backing other =
      byte peer kernel.backing other := by
  induction stores generalizing kernel with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih, byte_writeByte kernel peer w.1 other w.2
      (separate w List.mem_cons_self)]
    intro v hv
    simpa only [writeByte_space] using separate v (List.mem_cons_of_mem w hv)

theorem memStore_frame (kernel : KernelData) (addr : BitVec 64) {n : Nat} (value : BitVec n)
    (peer : AddressSpace) (other : Nat)
    (separate : ∀ i < n / 8,
      SeparatedAt (space kernel) peer (addr + BitVec.ofNat 64 i).toNat other) :
    let after := X86Proofs.memStore kernel addr value
    after = { kernel with backing := after.backing } ∧
      byte peer after.backing other = byte peer kernel.backing other := by
  let write (k : KernelData) (i : Nat) := Machine.Platform.writeByte k
    (addr + BitVec.ofNat 64 i).toNat (UInt8.ofNat (value.toNat >>> (8 * i)))
  suffices h : ∀ (xs : List Nat) (k : KernelData),
      (∀ i ∈ xs, SeparatedAt (space k) peer (addr + BitVec.ofNat 64 i).toNat other) →
      xs.foldl write k = { k with backing := (xs.foldl write k).backing } ∧
        byte peer (xs.foldl write k).backing other = byte peer k.backing other from
    h _ kernel (fun i hi => separate i (List.mem_range.mp hi))
  intro xs
  induction xs with
  | nil => exact fun _ _ => ⟨rfl, rfl⟩
  | cons i xs ih =>
    intro k apart
    have next := ih (write k i) (fun j hj => by
      simpa only [write, writeByte_space] using apart j (List.mem_cons_of_mem i hj))
    refine ⟨next.1.trans ?_, next.2.trans (byte_writeByte _ _ _ _ _ (apart _ List.mem_cons_self))⟩
    simp only [write, writeByte_eq]
    rfl

theorem enterSyscall_frame {s : KernelState} {tid peer : Tid} (different : tid ≠ peer)
    (caller : KernelData.UserExecution s.external tid) :
    ∃ u, Engine.enterSyscall s caller = .next u [] ∧
      u.external.task? peer = s.external.task? peer ∧
      u = { s with external.tasks := u.external.tasks } := by
  refine ⟨_, rfl, ?_, rfl⟩
  exact (task?_setTask _ _ _ _).trans (ite_eq_right different)

theorem input_visible_before_parent_close :
    ∃ p : Pipe, p.valid = true ∧ p.peek 2 = [10, 10] ∧ (p.consume 1).peek 2 = [10] :=
  ⟨{ buffers := [⟨0, [10, 10]⟩] }, by decide, by decide, by decide⟩

end LinuxUserProofs.TwoProcessFrame
