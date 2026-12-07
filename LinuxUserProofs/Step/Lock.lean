import LinuxUserProofs.Step.DataModel

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

theorem profile_cacheLineSize (tsc : BitVec 64) :
    (Profile.bindings tsc).processor.config.Cache_Line_Size = 64 := by
  with_unfolding_all rfl

theorem profile_busLock (tsc : BitVec 64) (s : KernelState) :
    Prelude.ReportsCPUFeature (Profile.bindings tsc).processor s CPUID_BUS_LOCK_DETECT_Encoding
      false := by
  with_unfolding_all rfl

theorem lockReady_of_aligned (tsc : BitVec 64) (s : KernelState) (lin : BitVec 64) (len : Nat)
    (hlen : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8) (haligned : lin.toNat % len = 0) :
    letI : Bindings := Profile.bindings tsc
    LockReady s lin len := by
  letI : Bindings := Profile.bindings tsc
  refine ⟨InCacheLine.of_aligned 64 (profile_cacheLineSize tsc) (by decide) (by decide)
    (by omega) (by rcases hlen with rfl | rfl | rfl | rfl <;> decide) haligned,
    ⟨false, profile_busLock tsc s⟩⟩

end LinuxUserProofs
