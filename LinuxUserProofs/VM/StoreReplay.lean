import LinuxUserProofs.VM.StoreMov
import LinuxUserProofs.VM.StoreString
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Movs.RepIter
import X86Proofs.Instructions.Movs.Triple

namespace LinuxUserProofs.VM
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

class StoreReplay (f : StoreForm) where
  flags : BitVec 64 → Prop
  execute {K th} (operands : f.facts K th) (tsc : BitVec 64) (pf : Bool) (s : KernelState)
      (regs : At (K th) th.cursor.scope s) (store : th.cursor.store = s.external)
      (ready : ReadyToStepAt tsc pf s) (direction : flags s.RFLAGS)
      (code : CodeIn (codeRange s.RIP f.bytes) s) {imageCode : CodeMap}
      (write : Writable imageCode s.external f.addr f.width) :
      ∃ u, StepAt tsc pf s u ∧ ReadyMidRepAt tsc pf u ∧ SameTasks s.external u.external

private theorem replay_effect (tsc : BitVec 64) (pf : Bool)
    (s : KernelState) (ready : ReadyToStepAt tsc pf s)
    {pre : KernelState → Prop} {bytes : CodeMap} {effect : KernelState → Effect}
    (step : StepEffectAt tsc pf pre bytes effect) (code : CodeIn bytes s) (ok : pre s) :
    ∃ u, StepAt tsc pf s u ∧ ReadyMidRepAt tsc pf u ∧ SameTasks s.external u.external := by
  letI := Profile.bindings tsc
  letI := Attempt.translation pf
  letI := Attempt.delivery
  letI := memoryModel tsc pf
  obtain ⟨u,raw,h,holds⟩ := step s ready code ok
  obtain ⟨_,changed⟩ := holds.agrees.grow
  exact ⟨u,raw,ReadyToStepAt.readyMidRepAt h,SameTasks.of_backing changed⟩

instance StoreReplay.dtv (rbp : BitVec 64) : StoreReplay (StoreForm.dtv rbp) where
  flags _ := True
  execute operands tsc pf s regs _ ready _ code _ write := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    let am : AddrMode := .base 5 (.d8 0xf8)
    apply replay_effect tsc pf s ready (mov_m64_r64_effect_step_data s.RIP 0x48 (by decide +kernel) 0 am
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · rw [show (0x48 :: 0x89 :: am.modrm 0 :: am.tail) = [0x48,0x89,0x45,0xf8] by decide +kernel]
      exact code
    · refine ⟨rfl,?_⟩
      have hrbp : AddrMode.reg64 5 s = rbp := Thread.RegWordIs.gpr (b := 0) (r := 5) operands regs
      change DataWritable s (AddrMode.reg64 5 s + 0xfffffffffffffff8) 8
      rw [show AddrMode.reg64 5 s + 0xfffffffffffffff8 = rbp - 8 by rw [hrbp] <;> bv_omega]
      exact ⟨write.1,write.2.1,trivial⟩

instance StoreReplay.movR14 (r14 : BitVec 64) : StoreReplay (StoreForm.movR14 r14) where
  flags _ := True
  execute operands tsc pf s regs _ ready _ code _ write := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    let am : AddrMode := .base 14 .none
    apply replay_effect tsc pf s ready (mov_m64_r64_effect_step_data s.RIP 0x49 (by decide +kernel) 0 am
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · rw [show (0x49 :: 0x89 :: am.modrm 0 :: am.tail) = [0x49,0x89,0x06] by decide +kernel]
      exact code
    · refine ⟨rfl,?_⟩
      have hr14 : AddrMode.reg64 14 s = r14 := Thread.RegWordIs.gpr (b := 1) (r := 6) operands regs
      change DataWritable s (AddrMode.reg64 14 s + 0) 8
      rw [show AddrMode.reg64 14 s + 0 = r14 by rw [hr14] <;> bv_omega]
      exact ⟨write.1,write.2.1,trivial⟩

instance StoreReplay.movEdxDisp8 (rdx : BitVec 64) : StoreReplay (StoreForm.movEdxDisp8 rdx) where
  flags _ := True
  execute operands tsc pf s regs _ ready _ code _ write := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    let am : AddrMode := .base 2 (.d8 8)
    apply replay_effect tsc pf s ready (mov_m32_r32_low_effect_step_data s.RIP 0 am
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · rw [show (0x89 :: am.modrm 0 :: am.tail) = [0x89,0x42,0x08] by decide +kernel]
      exact code
    · refine ⟨rfl,?_⟩
      have hrdx : AddrMode.reg64 2 s = rdx := Thread.RegWordIs.gpr (b := 0) (r := 2) operands regs
      change DataWritable s (AddrMode.reg64 2 s + 8) 4
      rw [show AddrMode.reg64 2 s + 8 = rdx + 8 by rw [hrdx] <;> bv_omega]
      exact ⟨write.1,write.2.1,trivial⟩

instance StoreReplay.movByteRdx (rdx : BitVec 64) : StoreReplay (StoreForm.movByteRdx rdx) where
  flags _ := True
  execute operands tsc pf s regs _ ready _ code _ write := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    let am : AddrMode := .base 2 .none
    apply replay_effect tsc pf s ready (mov_m8_r8_effect_step_data s.RIP 0 (by decide) am
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · rw [show (0x88 :: am.modrm 0 :: am.tail) = [0x88,0x02] by decide +kernel]
      exact code
    · refine ⟨rfl,?_⟩
      have hrdx : AddrMode.reg64 2 s = rdx := Thread.RegWordIs.gpr (b := 0) (r := 2) operands regs
      change DataWritable s (AddrMode.reg64 2 s + 0) 1
      rw [show AddrMode.reg64 2 s + 0 = rdx by rw [hrdx] <;> bv_omega]
      exact ⟨write.1,write.2.1,trivial⟩

instance StoreReplay.movSibByte (r12 rbp : BitVec 64) : StoreReplay (StoreForm.movSibByte r12 rbp) where
  flags _ := True
  execute operands tsc pf s regs _ ready _ code _ write := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    let am : AddrMode := .sib 12 (some 5) 0 (.d8 0xff)
    apply replay_effect tsc pf s ready (mov_m8_r8_rex_effect_step_data s.RIP 0x41 (by decide +kernel) 0 am
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · rw [show (0x41 :: 0x88 :: am.modrm 0 :: am.tail) = [0x41,0x88,0x44,0x2c,0xff] by decide +kernel]
      exact code
    · refine ⟨rfl,?_⟩
      have hr12 : AddrMode.reg64 12 s = r12 := Thread.RegWordIs.gpr (b := 1) (r := 4) operands.1 regs
      have hrbp : AddrMode.reg64 5 s = rbp := Thread.RegWordIs.gpr (b := 0) (r := 5) operands.2 regs
      change DataWritable s (AddrMode.reg64 12 s + (AddrMode.reg64 5 s <<< (0 : Nat)) + 0xffffffffffffffff) 1
      rw [show AddrMode.reg64 12 s + (AddrMode.reg64 5 s <<< (0 : Nat)) + 0xffffffffffffffff = r12 + rbp - 1 by rw [hr12, hrbp] <;> bv_omega]
      exact ⟨write.1,write.2.1,trivial⟩

instance StoreReplay.movImmRbp (rbp : BitVec 64) : StoreReplay (StoreForm.movImmRbp rbp) where
  flags _ := True
  execute operands tsc pf s regs _ ready _ code _ write := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    let am : AddrMode := .base 5 (.d8 0)
    apply replay_effect tsc pf s ready (mov_m32_imm32_effect_step_data s.RIP am
      (by decide +kernel) (by decide +kernel) (by decide +kernel) 1)
    · rw [show (0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 1)) = [0xc7,0x45,0,1,0,0,0] by decide +kernel]
      exact code
    · refine ⟨rfl,?_⟩
      have hrbp : AddrMode.reg64 5 s = rbp := Thread.RegWordIs.gpr (b := 0) (r := 5) operands regs
      change DataWritable s (AddrMode.reg64 5 s + 0) 4
      rw [show AddrMode.reg64 5 s + 0 = rbp by rw [hrbp] <;> bv_omega]
      exact ⟨write.1,write.2.1,trivial⟩

instance StoreReplay.movsb (src dst : BitVec 64) : StoreReplay (StoreForm.movsb src dst) where
  flags := DirectionFlagClear
  execute operands tsc pf s regs store ready df code _ write := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    letI := stringModel tsc pf
    obtain ⟨source,dest,rd⟩ := operands
    have hs : rsi.read s = src := Thread.RegWordIs.gpr (b := 0) (r := 6) source regs
    have hd : rdi.read s = dst := Thread.RegWordIs.gpr (b := 0) (r := 7) dest regs
    have pre : DataMovsPre s.RIP 1 s :=
      ⟨rfl,df,hs ▸ ⟨rd.1,store ▸ rd.2⟩,hd ▸ ⟨write.1,write.2.1,trivial⟩⟩
    exact replay_effect tsc pf s ready (movsb_effect_step_data s.RIP) code pre

instance StoreReplay.repMovsq (src dst count : BitVec 64) : StoreReplay (StoreForm.repMovsq src dst count) where
  flags := DirectionFlagClear
  execute operands tsc pf s regs store ready df code _ write := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    letI := stringModel tsc pf
    obtain ⟨⟨source,dest,rd⟩,counter,pos⟩ := operands
    have hs : rsi.read s = src := Thread.RegWordIs.gpr (b := 0) (r := 6) source regs
    have hd : rdi.read s = dst := Thread.RegWordIs.gpr (b := 0) (r := 7) dest regs
    have pre : DataMovsPre s.RIP 8 s :=
      ⟨rfl,df,hs ▸ ⟨rd.1,store ▸ rd.2⟩,hd ▸ ⟨write.1,write.2.1,trivial⟩⟩
    have hc : rcx.read s = count := Thread.RegWordIs.gpr (b := 0) (r := 1) counter regs
    obtain ⟨u,raw,h,_,holds⟩ := rep_movsq_iter_effect_step_data (unitStringStride tsc) s.RIP 0x48
      (by decide +kernel) s (ReadyToStepAt.readyMidRepAt ready) code ⟨pre,hc ▸ pos⟩
    obtain ⟨_,changed⟩ := holds.agrees.grow
    exact ⟨u,raw,h,SameTasks.of_backing changed⟩

end LinuxUserProofs.VM
