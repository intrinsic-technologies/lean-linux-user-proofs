import LinuxUserProofs.VM.StoreDecode
import LinuxUserProofs.Instructions.Sse
import X86Proofs.Instructions.Movss.Generated.MX.Decode
import X86Proofs.Instructions.Movss.Generated.MX.Form

namespace LinuxUserProofs.VM
open X86 X86.Runtime X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

def StoreForm.movssSib (rdi rcx : BitVec 64) : StoreForm :=
  .ofDecode [0xf3,0x0f,0x11,0x04,0x8f] (by decide) (by decide +kernel)
    32 (by decide) (rdi + rcx * 4) false
    (fun K th => Thread.RegWordIs K th 7 rdi ∧ Thread.RegWordIs K th 1 rcx) (by
    intro K th facts tsc pf s regs _ mid plain code low e u write
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    have h : ReadyToStep s := mid.ready (plain (by decide +kernel))
    let am : AddrMode := .sib 7 (some 1) 2 .none
    let pre : List UInt8 := [0xf3]
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let a := afterFetches (beforeFetch s) 6
    have hctx : AddrContext ctx am := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hc : BytesAt s s.RIP (pre ++ 0x0f :: 0x11 :: am.modrm 0 :: am.tail) := by
      rw [show pre ++ 0x0f :: 0x11 :: am.modrm 0 :: am.tail = [0xf3,0x0f,0x11,0x04,0x8f] by decide +kernel]
      exact code.bytesAt
    have lim : s.RIP.toNat + (pre ++ 0x0f :: 0x11 :: am.modrm 0 :: am.tail).length ≤ memoryLimit KernelData := low
    have decoded := decodeLegacy1_run_of_11_f3_memory s h (LinuxUserProofs.profile_sse tsc s)
      _ 2 (am.modrm 0) (by decide +kernel) hc lim rfl rfl (by decide) ctx rfl rfl
    simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at decoded
    have hea := memAlu_ea_seg_data s h [0xf3,0x0f] 0x11 0 am (by decide +kernel) []
      ctx hctx.toSeg (by exact hc) (by exact lim) (by decide)
    have base : AddrMode.reg64 7 s = rdi := facts.1.gpr (b := 0) (r := 7) regs
    have idx : AddrMode.reg64 1 s = rcx := facts.2.gpr (b := 0) (r := 1) regs
    have addr : am.offset (beforeFetch s) = rdi + rcx * 4 := by
      change AddrMode.reg64 7 s + (AddrMode.reg64 1 s <<< (2 : Nat)) + 0 = _
      rw [base, idx, BitVec.shiftLeft_eq_mul_twoPow]
      change rdi + rcx * 4 + (0 : BitVec 64) = _
      bv_omega
    have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s) (BitVec.add s.RIP 5#64)
    change _ = Except.ok (am.offset (beforeFetch s)) at hrip
    have resolved := hrip.trans (congrArg Except.ok addr)
    have seg := SegAccess.eff_ready h hctx.toSeg.seg am.isStack (rdi + rcx * 4)
    rw [segAddr_of_not hctx.seg] at seg
    have mode : In64BitMode a := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
    have hsse : Prelude.SupportedSSE Bindings.processor a :=
      SupportedSSE.of_sameControls (s := s) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
        (LinuxUserProofs.ReadyToStepAt.sse (tsc := tsc) (pageFaultPresent := pf) h)
    have form : (X86.Instructions.MOVSS_MEMss_XMMss_1 (BitVec.add s.RIP 4#64)
          ctx am.mod 0 am.rm).run (afterFetches (beforeFetch s) 5) = (.error e, u) := by
      unfold X86.Instructions.MOVSS_MEMss_XMMss_1
      refine (specM_bind_run _ _ hea).trans ?_
      refine (specM_bind_run _ _ (readXMM128_run a _ mode)).trans ?_
      refine (specM_bind_run _ _ (s := a) (value := rdi + rcx * 4) (by rw [show ctx.address_size = 64 from rfl]; erw [resolved]; rfl)).trans ?_
      spec_run [
        X86.CR4.OSFXSR => cr4OSFXSR_run hsse,
        X86.CR0.EM => cr0EM_run hsse,
        X86.CR0.TS => cr0TS_run hsse,
        liftM => liftM_run_of_ok (movs_store_operation 32 (by decide) _) _]
      exact write _ _ seg _
    rw [form] at decoded
    rw [fetchAndExecute_scan_legacy1 s h pre 0x11 _ (by simp [pre, ScanPrefix])
      (by decide) (by decide) hc lim]
    exact completeDecoded_run_error _ _ decoded)

end LinuxUserProofs.VM
