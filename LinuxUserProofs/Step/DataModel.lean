import X86Proofs.Step.DataAccess
import X86Proofs.Step.Memory
import X86Proofs.Step.Canonical
import LinuxUserProofs.Step.MemoryModel

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86Proofs
open LinuxUser
open LinuxUserProofs.Platform
open X86.Machine.Bindings.PhysicalAccess

variable {pageFaultPresent : Bool}

def Accessible (access : Memory_Access_Type) (memory : KernelData) (lin : BitVec 64) (len : Nat) :
    Prop :=
  ∀ i, i < len → ∃ mapping,
    (Memory.space memory).mappingAt? (lin.toNat + i) = some mapping ∧
      mapping.pagePermissions.allows (LinuxUser.Machine.Platform.access access) = true

theorem Accessible.of_space {m₀ m : KernelData}
    (hs : Memory.space m = Memory.space m₀)
    {access : X86.Helpers.Memory_Access_Type} {a : BitVec 64} {n : Nat}
    (h : Accessible access m₀ a n) : Accessible access m a n := by
  intro i hi
  rw [hs]
  exact h i hi

theorem fragment_run (state : KernelState) (linear : Address_Translation)
    (mode : Memory_Access_Type) (mapping : AddressSpace.Mapping)
    (bound : linear.linear_address.toNat + linear.num_bytes.toNat ≤ Memory.userLimit)
    (mapped : (Memory.space state.external).mappingAt? linear.linear_address.toNat = some mapping)
    (permitted : mapping.pagePermissions.allows (LinuxUser.Machine.Platform.access mode) = true) :
    (LinuxUser.Machine.Platform.fragment linear mode pageFaultPresent).run state =
      (.ok (Translation.translation linear mapping).translation1, state) := by
  have small : ¬linear.linear_address.toNat + linear.num_bytes.toNat > 2 ^ 47 := by
    unfold Memory.userLimit at bound
    omega
  have present := Memory.space_present state.external _ mapping mapped
  simp [LinuxUser.Machine.Platform.fragment, LinuxUserProofs.SpecMRun.run_bind,
    Fetch.run_get, small, present, mapped, permitted, Translation.translation]

open X86.Runtime LinuxUserProofs.SpecMRun in
theorem fragment_unmapped (state : KernelState) (linear : Address_Translation)
    (mode : Memory_Access_Type) (pageFaultPresent : Bool) (space : AddressSpace)
    (hspace : state.external.currentSpace? = some space)
    (hbound : linear.linear_address.toNat + linear.num_bytes.toNat ≤ 2 ^ 47)
    (hunmapped : space.mappingAt? linear.linear_address.toNat = none) :
    (Machine.Platform.fragment linear mode pageFaultPresent).run state =
      (Machine.Platform.pageFault linear mode true).run state := by
  simp [Machine.Platform.fragment, run_bind, LinuxUserProofs.Platform.Fetch.run_get, hspace, hunmapped, Nat.not_lt.mpr hbound]

open X86.Runtime LinuxUserProofs.SpecMRun in
theorem fragment_write_denied (state : KernelState) (linear : Address_Translation) (pf : Bool)
    {space : AddressSpace} {mapping : AddressSpace.Mapping} (hspace : state.external.currentSpace? = some space)
    (hbound : linear.linear_address.toNat + linear.num_bytes.toNat ≤ 2 ^ 47)
    (mapped : space.mappingAt? linear.linear_address.toNat = some mapping)
    (denied : mapping.pagePermissions.write = false) :
    (Machine.Platform.fragment linear .Memory_Write pf).run state =
      (Machine.Platform.pageFault linear .Memory_Write
        (!(mapping.present && mapping.pagePermissions.allows .read && pf))).run state := by
  simp [Machine.Platform.fragment,run_bind,LinuxUserProofs.Platform.Fetch.run_get,hspace,
    Nat.not_lt.mpr hbound,mapped,Machine.Platform.access,AddressSpace.Permissions.allows,denied]

def pageRest (address : BitVec 64) : Nat :=
  BackingStore.pageSize - address.toNat % BackingStore.pageSize

theorem pageRest_pos (address : BitVec 64) : 0 < pageRest address := by
  have := Nat.mod_lt address.toNat (show 0 < BackingStore.pageSize by
    unfold BackingStore.pageSize; omega)
  unfold pageRest
  omega

theorem pageRest_le (address : BitVec 64) : pageRest address ≤ 4096 := by
  unfold pageRest BackingStore.pageSize
  omega

theorem translate_crossing (state : KernelState) (linear : Address_Translation)
    (mode : Memory_Access_Type) (first second : AddressSpace.Mapping)
    (supportedState : LinuxUser.Machine.Platform.supported state = true)
    (cpl3 : linear.translation_cpl = 3)
    (implicitAccess : linear.is_implicit_supervisor_mode_access = false)
    (shadow : linear.is_shadow_stack_access = false)
    (crosses : pageRest linear.linear_address < linear.num_bytes.toNat)
    (short : linear.num_bytes.toNat ≤ 4096)
    (bound : linear.linear_address.toNat + linear.num_bytes.toNat ≤ Memory.userLimit)
    (mapped₁ : (Memory.space state.external).mappingAt? linear.linear_address.toNat = some first)
    (permitted₁ : first.pagePermissions.allows (LinuxUser.Machine.Platform.access mode) = true)
    (mapped₂ : (Memory.space state.external).mappingAt?
      (linear.linear_address.toNat + pageRest linear.linear_address) = some second)
    (permitted₂ : second.pagePermissions.allows (LinuxUser.Machine.Platform.access mode) = true) :
    ∃ p, (LinuxUser.Machine.Platform.translate linear mode pageFaultPresent).run state =
        (.ok p, state) ∧
      p.translation_cpl = linear.translation_cpl ∧ p.is_split_access = true ∧
      p.translation1.size_in_bytes = (pageRest linear.linear_address : Int) ∧
      p.translation1.physical_address = linear.linear_address ∧
      p.translation1.memory_type = .Memory_Type_Write_Back ∧
      p.translation2.physical_address =
        BitVec.ofNat 64 (linear.linear_address.toNat + pageRest linear.linear_address) := by
  have hlimit : Memory.userLimit = 2 ^ 47 := rfl
  have hrest := pageRest_pos linear.linear_address
  have hrest_le := pageRest_le linear.linear_address
  have positive : 0 < linear.num_bytes := by omega
  have hsecond : (BitVec.ofNat 64
      (linear.linear_address.toNat + pageRest linear.linear_address)).toNat =
      linear.linear_address.toNat + pageRest linear.linear_address := by
    rw [BitVec.toNat_ofNat]
    omega
  have hf₁ := fragment_run (pageFaultPresent := pageFaultPresent) state
    { linear with num_bytes := Int.ofNat (pageRest linear.linear_address) } mode first
    (by simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]; omega) mapped₁ permitted₁
  have hf₂ := fragment_run (pageFaultPresent := pageFaultPresent) state
    { linear with
      linear_address := BitVec.ofNat 64
        (linear.linear_address.toNat + pageRest linear.linear_address)
      num_bytes := linear.num_bytes - Int.ofNat (pageRest linear.linear_address) } mode second
    (by
      show (BitVec.ofNat 64 (linear.linear_address.toNat + pageRest linear.linear_address)).toNat +
        (linear.num_bytes - Int.ofNat (pageRest linear.linear_address)).toNat ≤ Memory.userLimit
      rw [hsecond, Int.ofNat_eq_natCast]
      omega)
    (by
      show (Memory.space state.external).mappingAt? (BitVec.ofNat 64
        (linear.linear_address.toNat + pageRest linear.linear_address)).toNat = some second
      rw [hsecond]
      exact mapped₂) permitted₂
  have key : ∀ r, (LinuxUser.Machine.Platform.translate linear mode pageFaultPresent).run state =
      r → ∃ p, r = (.ok p, state) ∧
      p.translation_cpl = linear.translation_cpl ∧ p.is_split_access = true ∧
      p.translation1.size_in_bytes = (pageRest linear.linear_address : Int) ∧
      p.translation1.physical_address = linear.linear_address ∧
      p.translation1.memory_type = .Memory_Type_Write_Back ∧
      p.translation2.physical_address =
        BitVec.ofNat 64 (linear.linear_address.toNat + pageRest linear.linear_address) := by
    intro r hr
    have long : ¬linear.num_bytes.toNat > pageRest linear.linear_address +
        BackingStore.pageSize := by
      unfold BackingStore.pageSize
      omega
    have notFits : ¬linear.num_bytes.toNat ≤ pageRest linear.linear_address := by omega
    unfold pageRest at long notFits hf₁ hf₂
    simp only [cpl3, implicitAccess, shadow] at hf₁ hf₂
    simp only [LinuxUser.Machine.Platform.translate, LinuxUserProofs.SpecMRun.run_bind, Bool.false_and,
      Fetch.run_get, Fetch.run_pure, supportedState, cpl3, implicitAccess, shadow,
      Int.not_le.mpr positive, long, notFits, hf₁, hf₂, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, bne_self_eq_false, Bool.or_self, decide_false] at hr
    subst hr
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Translation.translation, pageRest, cpl3]
  obtain ⟨p, hp, props⟩ := key _ rfl
  exact ⟨p, hp, props⟩

theorem translate_identity (state : KernelState) (h : Translation.UserModeReady state)
    (linear : Address_Translation) (mode : Memory_Access_Type) (count : Nat)
    (hnum : linear.num_bytes = count) (hpos : 0 < count) (hsize : count ≤ 4096)
    (shadow : linear.is_shadow_stack_access = false)
    (implicitAccess : linear.is_implicit_supervisor_mode_access = false)
    (hcpl : linear.translation_cpl = state.CPL)
    (bound : linear.linear_address.toNat + count ≤ Memory.userLimit)
    (hmem : Accessible mode state.external linear.linear_address count) :
    ∃ p, (LinuxUser.Machine.Platform.translate linear mode pageFaultPresent).run state =
        (.ok p, state) ∧
      IdentityAccess p linear.linear_address count := by
  have cpl3 : linear.translation_cpl = 3 := hcpl.trans h.cpl
  have hlimit : Memory.userLimit = 2 ^ 47 := rfl
  have hcount : linear.num_bytes.toNat = count := by rw [hnum]; exact Int.toNat_natCast count
  obtain ⟨first, mapped₁, permitted₁⟩ := hmem 0 hpos
  rw [Nat.add_zero] at mapped₁
  by_cases hfits : count ≤ pageRest linear.linear_address
  · refine ⟨Translation.translation linear first,
      Translation.translate_single (pageFaultPresent := pageFaultPresent) state linear mode
        first h.supported cpl3 implicitAccess shadow (by rw [hnum]; omega)
        (by rw [hcount]; exact hfits) (by rw [hcount]; exact bound) mapped₁ permitted₁,
      ⟨by rw [show (Translation.translation linear first).translation_cpl = 3 from cpl3]; decide,
        fun hsplit => Bool.noConfusion hsplit, fun i => rfl, rfl⟩⟩
  · have hcross : pageRest linear.linear_address < count := by omega
    obtain ⟨second, mapped₂, permitted₂⟩ := hmem (pageRest linear.linear_address) hcross
    obtain ⟨p, hp, hpcpl, hsplit, hsize₁, hphys₁, hwb, hphys₂⟩ :=
      translate_crossing (pageFaultPresent := pageFaultPresent) state linear mode first second
        h.supported cpl3 implicitAccess shadow (by rw [hcount]; exact hcross)
        (by rw [hcount]; exact hsize) (by rw [hcount]; exact bound) mapped₁ permitted₁ mapped₂
        permitted₂
    refine ⟨p, hp, ⟨by rw [hpcpl, cpl3]; decide, fun _ => ?_, fun i => ?_, hwb⟩⟩
    · rw [hsize₁]
      have := pageRest_pos linear.linear_address
      omega
    · unfold physicalByteAddress
      rw [hsplit, hsize₁, hphys₁, hphys₂, Int.toNat_natCast]
      simp only [Bool.true_and, ge_iff_le, decide_eq_true_eq, BitVec.add_eq]
      split
      · rename_i hi
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rfl

theorem canonical_run (tsc : BitVec 64) (state : KernelState)
    (h : Translation.UserModeReady state) (lin : BitVec 64) (count : Nat) (hpos : 0 < count)
    (bound : lin.toNat + count ≤ Memory.userLimit) (ignoreLAM : Bool := false) :
    letI : Bindings := Profile.bindings tsc
    (Is_Canonical_Wrt_Paging_Mode lin ((count : Int) * 8) ignoreLAM).run state =
      (.ok true, state) := by
  letI : Bindings := Profile.bindings tsc
  have hlimit : Memory.userLimit = 2 ^ 47 := rfl
  refine isCanonicalWrtPagingMode_run_of_position state lin count (by rw [h.cr0]; decide)
    (by rw [h.cr4]; decide) (by rw [h.cr4]; decide) h.lme (BaselineFetch.lam_false tsc state)
    hpos (Fetch.canonical_user lin (by omega)) (Fetch.canonical_user _ ?_) ignoreLAM
  have ha : (lin + BitVec.ofNat 64 count).toNat = lin.toNat + count := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := count) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega), ha]
  show lin.toNat + count - 1 < 2 ^ 47
  omega

theorem smrrUnblocked (tsc : BitVec 64) {σ : Type} (state : X86.State σ) :
    Prelude.SMRRUnblocked (Profile.bindings tsc) state := by
  intro address
  have inactive : (Profile.bindings tsc).memoryType.mtrrCap.extractLsb' 11 1 = 0 := by
    change (0 : BitVec 64).extractLsb' 11 1 = 0
    rfl
  unfold Emulate_Memory.SMRR_Matches
  simp [x86_runtime, inactive, pure, Except.pure,
    HOr.hOr, OrOp.or, strictOr]

theorem valid_stack_metadata {σ : Type} (state : X86.State σ)
    (valid : Profile.validState state = true) :
    state.SS.is_code = some false ∧ state.SS.is_stack = some true ∧
      state.SS.is_64bit_mode_data_segment = some false := by
  simp only [Profile.validState, LinuxUser.Machine.Profile.validSegments,
    LinuxUser.Machine.ThreadContext.capture, Bool.and_eq_true, and_assoc] at valid
  have segment := valid.2.1
  simp only [LinuxUser.Machine.Profile.validSegment, Bool.and_eq_true, beq_iff_eq] at segment
  exact ⟨segment.1.1.2, segment.1.2, segment.2⟩

@[reducible] def dataModel (tsc : BitVec 64) (pageFaultPresent : Bool) :
    @DataModel KernelData _ (Profile.bindings tsc)
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      ⟨LinuxUser.Machine.Platform.deliver⟩ (memoryModel tsc pageFaultPresent) :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  { DataReady := Translation.UserModeReady
    Accessible := Accessible
    dataReady_cs := fun h => flatCode64_of_validSegments _ h.valid
    dataReady_lma := fun h => h.lma
    dataReady_debug := fun h => ⟨h.control⟩
    dataReady_cpl := fun h => by rw [h.cpl]; decide
    dataReady_smrr := fun _ => smrrUnblocked tsc _
    dataReady_oracle := fun h o => Translation.userModeReady_oracle _ o h
    modelReady_dataReady := fun h => h
    dataReady_of_fixedPart := fun h hfixed _ => userModeReady_of_fixedPart h hfixed
    modelReady_segments := fun h b => by
      cases b
      · have hds := Profile.valid_data_metadata _ h.valid _ List.mem_cons_self
        simp only [Bool.false_eq_true, ↓reduceIte, hds.1, hds.2.2, Option.isSome_some, and_self]
      · have hss := valid_stack_metadata _ h.valid
        simp only [↓reduceIte, hss.1, hss.2.2, Option.isSome_some, and_self]
    StoreSafe := fun _ _ => True
    modelReady_memStore := fun _ _ _ h _ _ hfixed _ => userModeReady_of_fixedPart h hfixed
    alignmentOff := fun h => Fetch.alignment_disabled _ h.ac
    canonical := fun h lin count hpos bound ignoreLAM =>
      canonical_run tsc _ h lin count hpos bound ignoreLAM
    lass := fun _ linear => Fetch.lass_disabled _ linear (BaselineFetch.lass_false tsc _)
    accessible_present := fun _ _ _ => by rw [Memory.physicalRead_eq]; split <;> rfl
    accessible_write := fun a b h => by
      intro i hi
      change ∃ mapping, (Memory.space (Machine.Platform.writeByte _ a.toNat b)).mappingAt? _ =
        some mapping ∧ _
      rw [Memory.writeByte_space]
      exact h i hi
    read_write_self := fun m lin len b h bound i hi => by
      obtain ⟨mapping, mapped, allowed⟩ := h i hi
      have hlimit : Memory.userLimit < 2 ^ 64 := by unfold Memory.userLimit; omega
      have hnat : (lin + BitVec.ofNat 64 i).toNat = lin.toNat + i := by
        change lin.toNat + len ≤ Memory.userLimit at bound
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
      change X86.Machine.PhysicalMemory.read
        (Machine.Platform.writeByte m (lin + BitVec.ofNat 64 i).toNat b)
        (lin + BitVec.ofNat 64 i) = some b
      rw [Memory.physicalRead_of_lt _ _ (by
          change lin.toNat + len ≤ Memory.userLimit at bound; unfold Memory.userLimit at bound
          omega), hnat,
        readByte_writeByte_self m _ b mapping mapped allowed]
    read_write_offset := fun m a a' b h => by
      exact physicalRead_writeByte_of_offset_ne m a.toNat a' b h
    translate := fun h linear access count hnum hpos hsize shadow implicitAccess hcpl bound hmem =>
      translate_identity (pageFaultPresent := pageFaultPresent) _ h linear access count hnum hpos
        hsize shadow implicitAccess hcpl bound hmem }

theorem logicalMemRead_run (tsc : BitVec 64) (pageFaultPresent : Bool) (s : KernelState)
    (h : Translation.UserModeReady s) (seg : Segment) (off lin : BitVec 64)
    (hseg : SegAccess seg off lin) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128)
    (access : Memory_Access_Type)
    (haccess : access = .Memory_Read ∨ access = .Memory_Read_Modify_Write)
    (align : Memory_Alignment_Type) (halign : AlignmentOk align lin (n / 8))
    (hlow : lin.toNat + n / 8 ≤ Memory.userLimit)
    (hmem : Accessible access s.external lin (n / 8)) :
    letI : Bindings := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
    (Logical_Mem_Read seg off n access align false).run s =
      (.ok ((Operand.mem lin : Operand n).read s), dataAccess s "load") :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  logicalMemRead_run_seg_align s h seg off lin hseg n hn access haccess align halign hlow hmem

theorem logicalMemWrite_run (tsc : BitVec 64) (pageFaultPresent : Bool) (s : KernelState)
    (h : Translation.UserModeReady s) (seg : Segment) (off lin : BitVec 64)
    (hseg : SegAccess seg off lin) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128)
    (v : BitVec n) (align : Memory_Alignment_Type) (halign : AlignmentOk align lin (n / 8))
    (hlow : lin.toNat + n / 8 ≤ Memory.userLimit)
    (hmem : Accessible .Memory_Write s.external lin (n / 8)) :
    letI : Bindings := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
    (Logical_Mem_Write (size := n) seg off v align false false .Memory_Type_Unknown false).run s =
      (.ok (), (Operand.mem lin : Operand n).write (dataAccess s "store") v) :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  letI := dataModel tsc pageFaultPresent
  logicalMemWrite_run_seg_align s h seg off lin hseg n hn v align halign hlow hmem

end LinuxUserProofs
