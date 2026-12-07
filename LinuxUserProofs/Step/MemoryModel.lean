import X86Proofs.Step.MemoryModel
import LinuxUserProofs.Step.CodeSegment
import LinuxUserProofs.Platform.Translation
import LinuxUserProofs.Step.Write

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86Proofs
open LinuxUser
open LinuxUserProofs.Platform

theorem afterFetches_succ {σ : Type} (s : X86.State σ) (k : Nat) :
    { afterFetches s k with
        oracle := { (afterFetches s k).oracle with
          position := (afterFetches s k).oracle.position + 464 } } =
      afterFetches s (k + 1) := by
  simp [afterFetches, oracleSkip, Nat.mul_succ, Nat.add_assoc]

def CodeByte (memory : KernelData) (address : BitVec 64) (byte : UInt8) : Prop :=
  ∃ mapping, (Memory.space memory).mappingAt? address.toNat = some mapping ∧
    mapping.pagePermissions.execute = true ∧
    Memory.byte (Memory.space memory) memory.backing address.toNat = byte

instance : MemoryLayout KernelData where
  limit := Memory.userLimit
  limit_le := by unfold Memory.userLimit; omega
  limit_room := by unfold Memory.userLimit; omega
  CodeByte := CodeByte
  write_present := fun _ _ _ _ _ => by rw [Memory.physicalRead_eq]; split <;> rfl
  Cell := BackingStore.PageId × Fin BackingStore.pageSize
  cellByte memory cell := some (memory.backing.read cell.1 cell.2)
  Touches memory addresses cell :=
    ∃ x, addresses x ∧ Memory.location (Memory.space memory) x.toNat = some (cell.1, cell.2.val)
  Grows m m' := ∃ backing, m' = { m with backing := backing }
  grows_refl m := ⟨m.backing, rfl⟩
  grows_trans := by
    rintro a b c ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
    exact ⟨b₂, rfl⟩
  touches_of_grows := by
    rintro m m' ⟨b, rfl⟩ addresses cell ⟨x, hx, hloc⟩
    exact ⟨x, hx, hloc⟩
  touches_mono := by
    rintro m P Q cell hPQ ⟨x, hx, hloc⟩
    exact ⟨x, hPQ x hx, hloc⟩
  grows_write m a b := ⟨_, Memory.writeByte_eq m a.toNat b⟩
  cellByte_write m a b cell h := by
    change some ((Machine.Platform.writeByte m a.toNat b).backing.read cell.1 cell.2) =
      some (m.backing.read cell.1 cell.2)
    rw [read_writeByte_of_location_ne m a.toNat b cell.1 cell.2 cell.2.isLt
      fun hloc => h ⟨a, rfl, hloc⟩]
  touches_empty := fun ⟨_, h, _⟩ => h
  codeByte_of_cells := by
    rintro m m' a b ⟨backing, rfl⟩ hcells ⟨mapping, mapped, execute, hbyte⟩
    refine ⟨mapping, mapped, execute, ?_⟩
    rw [← hbyte]
    change Memory.byte (Memory.space m) backing a.toNat =
      Memory.byte (Memory.space m) m.backing a.toNat
    unfold Memory.byte
    cases located : Memory.location (Memory.space m) a.toNat with
    | none => rfl
    | some place =>
      obtain ⟨page, offset⟩ := place
      have inside := Memory.location_offset _ _ _ _ located
      exact Option.some.inj (hcells (page, ⟨offset, inside⟩) ⟨a, rfl, located⟩)

def CodeAt (memory : KernelData) (addr : BitVec 64) (bytes : List UInt8) : Prop :=
  ∀ i (hi : i < bytes.length), CodeByte memory (BitVec.add addr (BitVec.ofNat 64 i)) bytes[i]

theorem userModeReady_of_fixedPart {s t : KernelState} (h : Translation.UserModeReady s)
    (hfixed : fixedPart t = fixedPart s) : Translation.UserModeReady t := by
  have hcs : t.CS = s.CS := congrArg (·.CS) hfixed
  have hss : t.SS = s.SS := congrArg (·.SS) hfixed
  have hds : t.DS = s.DS := congrArg (·.DS) hfixed
  have hes : t.ES = s.ES := congrArg (·.ES) hfixed
  have hfs : t.FS = s.FS := congrArg (·.FS) hfixed
  have hgs : t.GS = s.GS := congrArg (·.GS) hfixed
  have hefer : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) hfixed
  have hcr0 : t.CR0 = s.CR0 := congrArg (·.CR0) hfixed
  have hcr4 : t.CR4 = s.CR4 := congrArg (·.CR4) hfixed
  have hcpl : t.CPL = s.CPL := congrArg (·.CPL) hfixed
  have hdr7 : t.DR7 = s.DR7 := congrArg (·.DR7) hfixed
  have hvmx : t.VMX_Operation_Mode = s.VMX_Operation_Mode :=
    congrArg (·.VMX_Operation_Mode) hfixed
  have hsmm : t.«SMM::In_SMM» = s.«SMM::In_SMM» := congrArg (·.«SMM::In_SMM») hfixed
  have hvalid : Profile.validState t = Profile.validState s := by
    simp only [Profile.validState, LinuxUser.Machine.Profile.validSegments,
      LinuxUser.Machine.ThreadContext.capture, hcs, hss, hds, hes, hfs, hgs]
  have hsupported : LinuxUser.Machine.Platform.supported t =
      LinuxUser.Machine.Platform.supported s := by
    simp only [LinuxUser.Machine.Platform.supported, hcpl, hcr0, hcr4, hefer, hvmx, hsmm]
  exact ⟨hvalid.trans h.valid, hefer ▸ h.lma, hefer ▸ h.lme,
    (extractLsb'_rflags_of_fixedPart hfixed 18 (by decide) (by decide) (by decide)).trans h.ac,
    hcr0.trans h.cr0, hcr4.trans h.cr4, hcpl.trans h.cpl, hdr7.trans h.control,
    hsupported.trans h.supported⟩

@[reducible] def memoryModel (tsc : BitVec 64) (pageFaultPresent : Bool) :
    @MemoryModel KernelData _ (Profile.bindings tsc)
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      ⟨LinuxUser.Machine.Platform.deliver⟩ :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  { toMemoryLayout := inferInstance
    ModelReady := Translation.UserModeReady
    FetchReady := Translation.UserModeReady
    modelReady_of_fixedPart := fun h hfixed _ => userModeReady_of_fixedPart h hfixed
    modelReady_fetchReady := fun h =>
      ⟨h.valid, h.lma, h.lme, h.ac, h.cr0, h.cr4, h.cpl, h.control, h.supported⟩
    fetchReady_afterFetches := fun h _ => Translation.userModeReady_oracle _ _ h
    fetchReady_cs := fun h => flatCode64_of_validSegments _ h.valid
    fetchReady_lma := fun h => h.lma
    fetchReady_cr0 := fun h => ⟨by rw [h.cr0]; rfl, by rw [h.cr0]; rfl⟩
    fetchSegment := fun h => ⟨BaselineFetch.nullCode, Profile.valid_null_code _ h.valid⟩
    fetchByte := by
      intro s k ip byte h bound hmem segment hsegment
      obtain ⟨mapping, mapped, execute, hbyte⟩ : CodeByte s.external ip byte := hmem
      have hnull : Null_Segment s.CS = .ok BaselineFetch.nullCode :=
        Profile.valid_null_code s h.valid
      have hseg : segment = BaselineFetch.nullCode :=
        (Except.ok.inj (hsegment.symm.trans hnull))
      subst hseg
      have parts :=
        Translation.fetch_parts (pageFaultPresent := pageFaultPresent) tsc (afterFetches s k) ip
          mapping (Translation.userModeReady_oracle _ _ h) bound mapped execute
      simp only [afterFetches_succ] at parts
      rw [← hbyte]
      exact ⟨_, _, _, parts.1, parts.2.1, parts.2.2.1, parts.2.2.2⟩ }

theorem CodeAt.bytesAt {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    {addr : BitVec 64} {bytes : List UInt8} (h : CodeAt s.external addr bytes) :
    letI : Bindings := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel tsc pageFaultPresent
    BytesAt s addr bytes :=
  h

theorem memFetch_run_of_bytesAt (tsc : BitVec 64) (pageFaultPresent : Bool) (s : KernelState)
    (k : Nat) (h : Translation.UserModeReady s) {bytes : List UInt8}
    (hcode : ∀ i (hi : i < bytes.length),
      CodeByte s.external (BitVec.add s.RIP (BitVec.ofNat 64 i)) bytes[i])
    (hlow : s.RIP.toNat + bytes.length ≤ Memory.userLimit) (i : Nat) (hi : i < bytes.length)
    (h15 : i < 15) :
    letI : Bindings := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
    (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 i)) 8).run (afterFetches s k) =
      (.ok bytes[i].toBitVec, afterFetches s (k + 1)) :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  X86Proofs.memFetch_run_of_bytesAt s k h hcode hlow i hi h15

end LinuxUserProofs
