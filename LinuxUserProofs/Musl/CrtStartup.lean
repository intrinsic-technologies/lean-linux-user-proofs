import LinuxUserProofs.VM.UserMemory

namespace LinuxUserProofs.Musl.CrtStartup

open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs.VM

structure KeepsWord (before after : KernelData) (writes : List (BitVec 64 × Nat))
    (address : BitVec 64) : Prop where
  frame : ∀ p : BitVec 64, p.toNat + 8 ≤ Memory.userLimit →
    (∀ w ∈ writes, Apart before p 8 w.1 w.2) → memLoad after p 64 = memLoad before p 64
  inUserRange : address.toNat + 8 ≤ Memory.userLimit
  apart : ∀ w ∈ writes, Apart before address 8 w.1 w.2

private theorem KeepsWord.byte {before after writes address} (h : KeepsWord before after writes address)
    (i : Nat) (hi : i < 8) :
    memLoad after (address + BitVec.ofNat 64 i) 8 =
      memLoad before (address + BitVec.ofNat 64 i) 8 := by
  have word := h.frame address h.inUserRange h.apart
  have byte := congrArg (fun x : BitVec 64 => x.extractLsb' (8 * i) 8) word
  simpa only [extractLsb'_memLoad _ _ _ _ (by omega : 8 * i % 8 = 0) (by decide)
    (by omega : 8 * i + 8 ≤ 64), Nat.mul_div_cancel_left _ (by decide : 0 < 8)] using byte

theorem libcLockFlags_atMain {loaded beforeTls afterTls atMain : KernelData}
    {libc : BitVec 64} {beforeWrites tlsWrites afterWrites : List (BitVec 64 × Nat)}
    (before : KeepsWord loaded beforeTls beforeWrites libc)
    (tls : KeepsWord beforeTls afterTls tlsWrites (libc + 1))
    (threaded : KeepsWord afterTls atMain afterWrites (libc - 6))
    (needLocks : KeepsWord afterTls atMain afterWrites (libc + 3)) :
    memLoad atMain (libc + 1) 8 = memLoad loaded (libc + 1) 8 ∧
      memLoad atMain (libc + 3) 8 = memLoad loaded (libc + 3) 8 := by
  have threadAddr : libc - 6 + 7 = libc + 1 := by bv_omega
  have locksAddr : libc + 1 + 2 = libc + 3 := by bv_omega
  refine ⟨?_, ?_⟩
  · have first := before.byte 1 (by decide)
    have second := tls.byte 0 (by decide)
    have third := threaded.byte 7 (by decide)
    rw [show BitVec.ofNat 64 7 = 7 from rfl, threadAddr] at third
    rw [show libc + 1 + BitVec.ofNat 64 0 = libc + 1 by bv_omega] at second
    exact third.trans (second.trans first)
  · have first := before.byte 3 (by decide)
    have second := tls.byte 2 (by decide)
    have third := needLocks.byte 0 (by decide)
    rw [show BitVec.ofNat 64 2 = 2 from rfl, locksAddr] at second
    rw [show libc + 3 + BitVec.ofNat 64 0 = libc + 3 by bv_omega] at third
    exact third.trans (second.trans first)

theorem libcLockFlags_atMain_zero {loaded beforeTls afterTls atMain : KernelData}
    {libc : BitVec 64} {beforeWrites tlsWrites afterWrites : List (BitVec 64 × Nat)}
    (before : KeepsWord loaded beforeTls beforeWrites libc)
    (tls : KeepsWord beforeTls afterTls tlsWrites (libc + 1))
    (threaded : KeepsWord afterTls atMain afterWrites (libc - 6))
    (needLocks : KeepsWord afterTls atMain afterWrites (libc + 3))
    (threadedZero : memLoad loaded (libc + 1) 8 = 0)
    (needLocksZero : memLoad loaded (libc + 3) 8 = 0) :
    memLoad atMain (libc + 1) 8 = 0 ∧ memLoad atMain (libc + 3) 8 = 0 := by
  have keep := libcLockFlags_atMain before tls threaded needLocks
  exact ⟨keep.1.trans threadedZero, keep.2.trans needLocksZero⟩

end LinuxUserProofs.Musl.CrtStartup
