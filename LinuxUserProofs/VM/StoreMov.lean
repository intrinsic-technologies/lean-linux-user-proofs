import LinuxUserProofs.VM.StoreDecode
import X86Proofs.Instructions.Mov.Generated.M8R8.Step
import X86Proofs.Instructions.Mov.Generated.MR.Step

namespace LinuxUserProofs.VM
open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

section Forms
variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]

private theorem mov_m32_r32_form_error {asz : Int} (s t : X86.State σ) (ip : BitVec 64) (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) (hsize : ctx.operand_size = 32)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (hmode : In64BitMode t) (e : Runtime.Error X86.Exception) (u : X86.State σ)
    (hwrite : (Logical_Mem_Write (size := 32) seg addr
      ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 32).read t)
      .Normal_Alignment false false .Memory_Type_Unknown false).run (withNextIP t next) = (.error e, u)) :
    (X86.Instructions.MOV_MEMv_GPRv_1 ip ctx mod reg rm).run s = (.error e, u) := by
  have hcontext :
      {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.MOV_MEMv_GPRv_1
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with (readGPR32_run _ _ hmode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Write => hwrite]

private theorem mov_m8_r8_form_error {asz : Int} (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hreg : ctx.rex_prefix_present = true ∨ (gprNumber ctx.rex_r4 ctx.rex_r3 reg).toNat < 4)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (hmode : In64BitMode t) (e : Error Exception) (u : X86.State σ)
    (hwrite : (Logical_Mem_Write (size := 8) seg addr
      ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 8).read t)
      .Normal_Alignment false false .Memory_Type_Unknown false).run (withNextIP t next) = (.error e,u)) :
    (X86.Instructions.MOV_MEMb_GPR8_1 ip ctx mod reg rm).run s = (.error e,u) := by
  have hcontext :
      {ctx with address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.MOV_MEMb_GPR8_1
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with (readGPR8_run_of_lowByte _ _ _ (lowByte_of_rex hreg) hmode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Write => hwrite]

private theorem mov_m32_imm32_form_error {asz : Int} (s t u : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3)
    (hsize : ctx.operand_size = 32) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 32)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 32).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 4#64) = .ok addr)
    (e : Error Exception) (dst : X86.State σ)
    (hwrite : (Logical_Mem_Write (size := 32) seg addr (imm.signExtend 32) .Normal_Alignment false false .Memory_Type_Unknown false).run
      (withNextIP u (BitVec.add next 4#64)) = (.error e,dst)) :
    (X86.Instructions.MOV_MEMv_IMMz_1 ip ctx mod rm).run s = (.error e,dst) := by
  have hcontext : {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.MOV_MEMv_IMMz_1
  have hrip' : ∀ X, X = BitVec.add next 4#64 →
      Handle_RIP_Relative_Address asz isRip off X = .ok addr := fun X hX => hX ▸ hrip
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with hfetch
  iterate 3 spec_bind_rfl
  refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
  spec_run [Logical_Mem_Write => hwrite]

end Forms

theorem StoreWriteDecode.movReg (bytes pre : List UInt8) (op : UInt8) (am : AddrMode) (src : BitVec 3) (n : Nat)
    (addr : BitVec 64) (facts : Knows → Thread KernelData → Prop)
    (ea : ∀ {K th}, facts K th → ∀ (s : KernelState), At (K th) th.cursor.scope s →
      am.addrAt s bytes.length = addr)
    (plain : notRepString bytes = true) (prefixes : ∀ b ∈ pre, ScanPrefix b)
    (length : pre.length + 2 + am.tail.length ≤ 15) (valid : am.Valid)
    (enc : bytes = pre ++ op :: am.modrm src :: am.tail)
    (context : ∀ s : KernelState, AddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (form : ∀ s : KernelState, let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
      ctx.rex2_prefix_present = false ∧ ctx.address_size = 64 ∧ ctx.lock_prefix_present = false ∧
      ((op = 0x89 ∧ (n = 64 ∨ n = 32) ∧ ctx.operand_size = n) ∨
        (op = 0x88 ∧ n = 8 ∧ (ctx.rex_prefix_present = true ∨ (gprNumber ctx.rex_r4 ctx.rex_r3 src).toNat < 4)))) :
    StoreWriteDecode bytes n addr false facts := by
  intro K th operands tsc pf s regs _ mid clear code low e u write
  letI := Profile.bindings tsc
  letI := Attempt.translation pf
  letI := Attempt.delivery
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  have h : ReadyToStep s := mid.ready (clear plain)
  let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
  have context' := context s
  obtain ⟨rex2,asz,lock,kind⟩ := form s
  have len : bytes.length = pre.length + 2 + am.tail.length := by rw [enc]; simp; omega
  have hc : BytesAt s s.RIP bytes := code.bytesAt
  change s.RIP.toNat + bytes.length ≤ memoryLimit KernelData at low
  rw [enc] at hc low
  have hea := memAlu_ea_seg_data s h pre op src am valid [] ctx context'.toSeg
    (by simpa using hc) (by simpa using low) length
  rw [show pre.length + 3 + am.tail.length = bytes.length + 1 by omega] at hea
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr (s := s) (t := beforeFetch s) rfl, ← len] at hrip
  change _ = Except.ok (am.addrAt s bytes.length) at hrip
  rw [ea operands s regs] at hrip
  rw [← len] at hea
  have segment := SegAccess.eff_ready h context'.toSeg.seg am.isStack addr
  rw [segAddr_of_not context'.seg] at segment
  have hw := write _ addr segment
  have mode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rcases kind with ⟨rfl, sizes, size⟩ | ⟨rfl,rfl,reg⟩
  · have decoded := decodeLegacy0_run_of_89_memory s h ctx rex2 (am.modrm src)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ pre.length (by omega)
      (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) hc low
    simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at decoded
    rw [fetchAndExecute_scan_legacy0 s h pre 0x89 _ prefixes
      (legacyOpcode_of_check _ ⟨by decide,by decide⟩) (by omega) hc low]
    apply completeDecoded_run_error
    rcases sizes with rfl | rfl
    · erw [mov_m64_r64_form_error _ _ _ _ _ _ _ size asz lock _ _ _ _ _ hea hrip (mode _) e u (hw _)] at decoded
      exact decoded
    · erw [mov_m32_r32_form_error _ _ _ _ _ _ _ size asz lock _ _ _ _ _ hea hrip (mode _) e u (hw _)] at decoded
      exact decoded
  · have decoded := decodeLegacy0_run_of_88_memory s h ctx rex2 (am.modrm src)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ pre.length (by omega)
      (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) hc low
    simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at decoded
    erw [mov_m8_r8_form_error _ _ _ _ _ _ _ reg asz lock _ _ _ _ _ hea hrip (mode _) e u (hw _)] at decoded
    rw [fetchAndExecute_scan_legacy0 s h pre 0x88 _ prefixes
      (legacyOpcode_of_check _ ⟨by decide,by decide⟩) (by omega) hc low]
    exact completeDecoded_run_error _ _ decoded

def StoreForm.movBase64 (base src : BitVec 4) (word : BitVec 64)
    (valid : (AddrMode.base base .none).Valid) : StoreForm :=
  let am := AddrMode.base base .none
  let rex := am.rexByte true src
  let bytes := [rex, 0x89, am.modrm (regLow src)]
  .ofDecode bytes (by change 3 < 2^32; decide) (by
    have free : ∀ b r : BitVec 4, let m := AddrMode.base b .none
        refusalFree [m.rexByte true r, 0x89, m.modrm (regLow r)] = true := by decide +kernel
    exact free base src) 64 (by decide) word false (fun K th => Thread.RegWordIs K th base.toNat word) (by
    obtain ⟨rexW, _, hx, hb⟩ := am.rexByte_true_spec src
    apply StoreWriteDecode.movReg bytes [rex] 0x89 am (regLow src)
    · intro K th operand s regs
      have number : (gprNumber 0 (regHigh base) (regLow base)).toNat = base.toNat := by
        rw [gprNumber_reg, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := base.isLt; omega)
      have eq := Thread.RegWordIs.gpr (b := regHigh base) (r := regLow base) (number ▸ operand) regs
      rw [gprNumber_reg] at eq
      change AddrMode.reg64 base s + 0 = word
      change AddrMode.reg64 base s = word at eq
      rw [eq]; bv_omega
    · have plain : ∀ b r : BitVec 4, let m := AddrMode.base b .none
          notRepString [m.rexByte true r, 0x89, m.modrm (regLow r)] = true := by decide +kernel
      exact plain base src
    · simpa using rexW.rexPrefix.scanPrefix
    · change 3 ≤ 15; decide
    · exact valid
    · rfl
    · intro s
      rw [scanContext_rex _ _ rexW.rexPrefix]
      exact AddrContext.rex _ _ _ hx hb
    · intro s
      dsimp only
      rw [scanContext_rex _ _ rexW.rexPrefix]
      exact ⟨rfl,rfl,rfl,Or.inl ⟨rfl,Or.inl rfl,rexW.operand_size _⟩⟩)

def StoreForm.movR14 (r14 : BitVec 64) : StoreForm :=
  .ofDecode [0x49,0x89,0x06] (by decide) (by decide +kernel) 64 (by decide) r14 false
    (fun K th => Thread.RegWordIs K th 14 r14) (by
      apply StoreWriteDecode.movReg _ [0x49] 0x89 (.base 14 .none) 0
      · intro K th base s regs
        have hr14 : AddrMode.reg64 14 s = r14 := Thread.RegWordIs.gpr (b := 1) (r := 6) base regs
        change AddrMode.reg64 14 s + 0 = _
        rw [hr14]
        bv_omega
      · decide +kernel
      · simp [ScanPrefix] <;> decide
      · decide
      · decide +kernel
      · rfl
      · intro s; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      · intro s; exact ⟨rfl,rfl,rfl,Or.inl ⟨rfl,by decide,rfl⟩⟩)

def StoreForm.movEdxDisp8 (rdx : BitVec 64) : StoreForm :=
  .ofDecode [0x89,0x42,0x08] (by decide) (by decide +kernel) 32 (by decide) (rdx + 8) false
    (fun K th => Thread.RegWordIs K th 2 rdx) (by
      apply StoreWriteDecode.movReg _ [] 0x89 (.base 2 (.d8 8)) 0
      · intro K th base s regs
        have hrdx : AddrMode.reg64 2 s = rdx := Thread.RegWordIs.gpr (b := 0) (r := 2) base regs
        change AddrMode.reg64 2 s + 8 = _
        rw [hrdx]
      · decide +kernel
      · simp [ScanPrefix] <;> decide
      · decide
      · decide +kernel
      · rfl
      · intro s; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      · intro s; exact ⟨rfl,rfl,rfl,Or.inl ⟨rfl,by decide,rfl⟩⟩)

def StoreForm.movByteRdx (rdx : BitVec 64) : StoreForm :=
  .ofDecode [0x88,0x02] (by decide) (by decide +kernel) 8 (by decide) rdx false
    (fun K th => Thread.RegWordIs K th 2 rdx) (by
      apply StoreWriteDecode.movReg _ [] 0x88 (.base 2 .none) 0
      · intro K th base s regs
        have hrdx : AddrMode.reg64 2 s = rdx := Thread.RegWordIs.gpr (b := 0) (r := 2) base regs
        change AddrMode.reg64 2 s + 0 = _
        rw [hrdx]
        bv_omega
      · decide +kernel
      · simp [ScanPrefix] <;> decide
      · decide
      · decide +kernel
      · rfl
      · intro s; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      · intro s; exact ⟨rfl,rfl,rfl,Or.inr ⟨rfl,rfl,Or.inr (show (0 : Nat) < 4 by decide)⟩⟩)

def StoreForm.movSibByte (r12 rbp : BitVec 64) : StoreForm :=
  .ofDecode [0x41,0x88,0x44,0x2c,0xff] (by decide) (by decide +kernel) 8 (by decide) (r12 + rbp - 1) false
    (fun K th => Thread.RegWordIs K th 12 r12 ∧ Thread.RegWordIs K th 5 rbp) (by
      apply StoreWriteDecode.movReg _ [0x41] 0x88 (.sib 12 (some 5) 0 (.d8 0xff)) 0
      · intro K th base s regs
        have hr12 : AddrMode.reg64 12 s = r12 := Thread.RegWordIs.gpr (b := 1) (r := 4) base.1 regs
        have hrbp : AddrMode.reg64 5 s = rbp := Thread.RegWordIs.gpr (b := 0) (r := 5) base.2 regs
        change AddrMode.reg64 12 s + (AddrMode.reg64 5 s <<< (0 : Nat)) + 0xffffffffffffffff = _
        rw [hr12, hrbp]
        bv_omega
      · decide +kernel
      · simp [ScanPrefix] <;> decide
      · decide
      · decide +kernel
      · rfl
      · intro s; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      · intro s; exact ⟨rfl,rfl,rfl,Or.inr ⟨rfl,rfl,Or.inl rfl⟩⟩)

def StoreForm.movImmRbp (rbp : BitVec 64) : StoreForm :=
  .ofDecode [0xc7,0x45,0,1,0,0,0] (by decide) (by decide +kernel) 32 (by decide) rbp false
    (fun K th => Thread.RegWordIs K th 5 rbp) (by
    intro K th base tsc pf s regs _ mid plain code low e u write
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    have h : ReadyToStep s := mid.ready (plain (by decide +kernel))
    let am : AddrMode := .base 5 (.d8 0)
    let ctx := scanContext s.DS (PrefixSegments.ofState s) []
    have enc : ([] ++ 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 1)) = [0xc7,0x45,0,1,0,0,0] := by decide +kernel
    have hc : BytesAt s s.RIP ([] ++ 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 1)) := by rw [enc]; exact code.bytesAt
    have lim : s.RIP.toNat + ([] ++ 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 1)).length ≤ memoryLimit KernelData := by rw [enc]; exact low
    have hctx : AddrContext ctx am := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    have decoded := decodeLegacy0_run_of_C7_memory s h _ 0 (am.modrm 0) (by decide +kernel)
      (AddrMode.modrmReg_modrm _ _) hc lim rfl rfl (by decide) ctx rfl
    have hea := memAlu_ea_seg_data s h [] 0xc7 0 am (by decide +kernel) (immBytes 32 1)
      ctx hctx.toSeg hc lim (by decide)
    have imm := memFetch_run_of_bytesAt_imm (beforeFetch s) 4 h.fetchReady
      (show BytesAt (beforeFetch s) (beforeFetch s).RIP _ from hc)
      lim 32 (by decide) 1 3 (getElem?_pre_imm [] 0xc7 (am.modrm 0) am.tail 1) (by decide) (by decide)
    have eq : AddrMode.reg64 5 s = rbp := base.gpr (b := 0) (r := 5) regs
    have hrip : Handle_RIP_Relative_Address 64 am.isRip (am.offset (beforeFetch s))
        (BitVec.add (BitVec.add s.RIP 3#64) 4#64) = .ok rbp := by
      rw [handleRIPRelativeAddress_addrMode_run am (beforeFetch s)]
      change Except.ok (AddrMode.reg64 5 s + 0) = Except.ok rbp
      rw [eq]; congr 1; bv_omega
    have seg := SegAccess.eff_ready h hctx.toSeg.seg am.isStack rbp
    rw [segAddr_of_not hctx.seg] at seg
    have next : BitVec.add (BitVec.add s.RIP 3#64) 4#64 = BitVec.add s.RIP 7#64 := add_ofNat_add s.RIP 3 4
    have w := write _ rbp seg ((1 : BitVec 32).signExtend 32)
    have form := mov_m32_imm32_form_error _ _ _ _ ctx _ _ rfl rfl rfl _ _ _ _ _ _ hea imm hrip e u
      (by rw [show BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (([] : List UInt8).length + 2 + am.tail.length))) 4#64 =
        BitVec.add s.RIP 7#64 from next]; exact w)
    simp only [AddrMode.modrmMod_modrm,AddrMode.modrmRm_modrm] at decoded
    erw [form] at decoded
    rw [fetchAndExecute_scan_legacy0 s h [] 0xc7 _ (by simp)
      (legacyOpcode_of_check _ ⟨by decide,by decide⟩) (by decide) hc lim]
    exact completeDecoded_run_error _ _ decoded)

end LinuxUserProofs.VM
