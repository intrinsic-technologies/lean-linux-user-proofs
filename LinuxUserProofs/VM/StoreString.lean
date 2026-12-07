import LinuxUserProofs.VM.StoreDecode
import X86Proofs.Instructions.Movs.RepStep
import X86Proofs.Instructions.Movs.Step

namespace LinuxUserProofs.VM
open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

private theorem mov_string_write_error {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (t : X86.State σ) (h : DataModel.DataReady t)
    (hmode : In64BitMode t) (n : Nat) (hn : n = 8 ∨ n = 64)
    (ctx : Instruction_Context) (hseg : ctx.seg_prefix_present = false)
    (hm64 : ctx.is_mode64 = true)
    (hds : t.DS.is_code.isSome ∧ t.DS.is_64bit_mode_data_segment.isSome)
    (hrd : DataReadable t (rsi.read t) (n / 8)) (e : Error Exception) (u : X86.State σ)
    (write : ∀ v : Bits n, (Logical_Mem_Write (nullDataSegment t.ES) (rdi.read t) v
      .Normal_Alignment false false .Memory_Type_Unknown false).run (dataAccess t "load") = (.error e,u)) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t = (.error e,u) := by
  have hread := logicalMemRead_run_seg t h _ _ _ (SegAccess.nullData t.DS hds.1 hds.2 (rsi.read t))
    n (by omega) .Memory_Read (.inl rfl) hrd.low hrd.mem
  have hges : ∀ seg, Get_Effective_Segment ctx seg = .ok (nullDataSegment seg) :=
    fun seg => getEffectiveSegment_run ctx seg hseg hm64
  unfold X86.Instructions.Operations.MOV_STRING
  simp only [hges]
  have hg (u : X86.State σ) : (get : X86.Runtime.SpecM X86.Exception (X86.State σ)
      (X86.State σ)).run u = (.ok u, u) := rfl
  rcases hn with rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind, bitSlice_get_bits_self]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    rw [specM_bind_run _ _ hmode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rsi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ hread).trans ?_
    exact specM_bind_run_error _ _ (write _)

private theorem rep_movsq_write_error {σ : Type} [PhysicalMemory σ] [inst : Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (hstride : Prelude.UnitStringStride inst)
    (t : X86.State σ) (ip : BitVec 64) (ctx : Instruction_Context)
    (haddr : ctx.address_size = 64) (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (hw : ctx.rex_w = 1)
    (hcount : rcx.read t ≠ 0) (e : Error Exception) (u : X86.State σ)
    (hop : (X86.Instructions.Operations.MOV_STRING 64 64 ctx).run {t with Next_IP := ip} = (.error e,u)) :
    (X86.Instructions.REP_MOVSQ_0 ip ctx).run t = (.error e,u) := by
  have hc : { ctx with address_size := 64 } = ctx := by cases ctx; simp_all
  rw [← hc] at hop ⊢
  unfold X86.Instructions.REP_MOVSQ_0
  simp only [hrex2, hlock, hw, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show ((1 : BitVec 1) == 0) = false from rfl]
  rw [specM_bind_run (modify (fun a : X86.State σ => { a with Next_IP := ip })) _ (s := t) rfl]
  simp only [show decide ((64 : Int) ≤ 64) = true from rfl,
    show decide ((0 : Int) ≤ 64) = true from rfl, assert_of_true, pure_bind, bind_assoc,
    bitSlice_get_bits_self]
  rw [specM_bind_run _ _ (rcx_run _)]
  simp only [hlock, hrex2, hw] at hop
  have hnz : (X86.Runtime.Unsigned (rcx.read { t with Next_IP := ip }) == (0 : Int)) = false := by
    simp only [x86_runtime, beq_eq_false_iff_ne]
    intro he
    exact hcount (BitVec.eq_of_toNat_eq (by simpa using he))
  rw [hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run _ _ (getRepeatStringStride_run hstride _ 64 _ (by
    simp only [X86.Runtime.Unsigned]; have := BitVec.toNat_ne_iff_ne.mpr hcount; simp at this ⊢; omega))]
  simp only [show X86.Runtime.intRange 0 ((1 : Int) - 1) = [0] from rfl, List.forIn_cons,
    List.forIn_nil, bind_assoc]
  exact specM_bind_run_error _ _ hop

private def stringFacts (src dst : BitVec 64) (width : Nat) (K : Knows) (th : Thread KernelData) :=
  Thread.RegWordIs K th 6 src ∧ Thread.RegWordIs K th 7 dst ∧ Readable th.cursor.store src width

def StoreForm.movsb (src dst : BitVec 64) : StoreForm :=
  .ofDecode [0xa4] (by decide) (by decide +kernel) 8 (by decide) dst true (stringFacts src dst 1) (by
    intro K th facts tsc pf s regs store ready plain code low e u write
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    letI := stringModel tsc pf
    have h : ReadyToStep s := ready.ready (plain (by decide +kernel))
    obtain ⟨source,dest,readable⟩ := facts
    have hs : rsi.read s = src := source.gpr (b := 0) (r := 6) regs
    have hd : rdi.read s = dst := dest.gpr (b := 0) (r := 7) regs
    have rd : DataReadable s (rsi.read s) 1 := by rw [hs]; exact ⟨readable.1,store ▸ readable.2⟩
    let a := accessState s 1
    have ha : DataModel.DataReady a := dataReady_withNextIP (h.dataReadyAt 2) _
    have ds := DataModel.modelReady_segments h.model false
    have seg := SegAccess.nullData s.ES h.es.1 h.es.2 (rdi.read s)
    have operation := mov_string_write_error a ha (in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma)
      8 (.inl rfl) (legacyContext s.DS) rfl rfl ds (rd.of_external_eq rfl) e u
      (fun v => write _ _ (hd ▸ seg) v)
    have decoded := decodeLegacy0_run_of_A4 s h code.bytesAt low
    have form : (X86.Instructions.MOVSB (BitVec.add s.RIP 1#64) (legacyContext s.DS)).run
        (afterFetches (beforeFetch s) 2) = (.error e,u) := by
      unfold X86.Instructions.MOVSB
      exact (specM_bind_run (modify (fun a : KernelState => {a with Next_IP := BitVec.add s.RIP 1#64}))
        _ (s := afterFetches (beforeFetch s) 2) rfl).trans operation
    rw [form] at decoded
    rw [fetchAndExecute_none s h 0xa4 [] (legacyOpcode_of_check _ ⟨by decide,by decide⟩) code.bytesAt low]
    exact completeDecoded_run_error _ _ decoded)

def StoreForm.repMovsq (src dst count : BitVec 64) : StoreForm :=
  .ofDecode [0xf3,0x48,0xa5] (by decide) (by decide +kernel) 64 (by decide) dst true
    (fun K th => stringFacts src dst 8 K th ∧ Thread.RegWordIs K th 1 count ∧ count ≠ 0) (by
    intro K th facts tsc pf s regs store ready _ code low e u write
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    letI := stringModel tsc pf
    have h : ReadyMidRep s := ready
    obtain ⟨⟨source,dest,readable⟩,counter,pos⟩ := facts
    have hs : rsi.read s = src := source.gpr (b := 0) (r := 6) regs
    have hd : rdi.read s = dst := dest.gpr (b := 0) (r := 7) regs
    have hc : rcx.read s = count := counter.gpr (b := 0) (r := 1) regs
    have rd : DataReadable s (rsi.read s) 8 := by rw [hs]; exact ⟨readable.1,store ▸ readable.2⟩
    let a := accessState s 3
    have ha : DataModel.DataReady a := DataModel.dataReady_of_fixedPart h.modelDataReady
      (by simp only [a,accessState,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]) rfl
    have ds := DataModel.modelReady_segments h.modelReady false
    have seg := SegAccess.nullData s.ES h.es.1 h.es.2 (rdi.read s)
    have operation := mov_string_write_error a ha (in64BitMode_of_flatCode64 h.readyToStepCore.cs h.readyToStepCore.lma)
      64 (.inr rfl) (repRexContext s.DS 0x48) rfl rfl ds (rd.of_external_eq rfl) e u
      (fun v => write _ _ (hd ▸ seg) v)
    have rex : RexWPrefix (0x48 : UInt8).toBitVec := by decide +kernel
    have decoded := decodeLegacy0_run_of_F3_rex_A5_model s h.modelFetchReady h.features 0x48 rex code.bytesAt low
    erw [rep_movsq_write_error (unitStringStride tsc) _ _ _ rfl rfl rfl rfl
      (show rcx.read (afterFetches (beforeFetch s) 4) ≠ 0 from hc ▸ pos) e u operation] at decoded
    rw [← scanContext_f3_rex s.DS (PrefixSegments.ofState s) rex.rexPrefix] at decoded
    rw [fetchAndExecute_scan_legacy0_of_fetchReady (beforeFetch s) h.modelFetchReady [0xf3,0x48] 0xa5 []
      (by simp [scanPrefix_f3, rex.rexPrefix.scanPrefix])
      (legacyOpcode_of_check _ ⟨by decide,by decide⟩) (by decide) code.bytesAt low]
    exact completeDecoded_run_error _ _ decoded)

end LinuxUserProofs.VM
