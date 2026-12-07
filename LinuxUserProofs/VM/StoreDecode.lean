import LinuxUserProofs.VM.StoreForm

namespace LinuxUserProofs.VM
open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

def beforeStoreWrite (s : KernelState) (len : Nat) (load : Bool) :=
  let a := accessState s len
  { a with oracle := if load then oracleSkip a.oracle 464 else a.oracle,
           traceEventsRev := if load then ("isa.memory", "load") :: a.traceEventsRev else a.traceEventsRev }

def StoreWriteDecode (bytes : List UInt8) (n : Nat) (addr : BitVec 64) (load : Bool)
    (facts : Knows → Thread KernelData → Prop) : Prop :=
  ∀ {K th}, facts K th → ∀ tsc pf (s : KernelState), At (K th) th.cursor.scope s →
    th.cursor.store = s.external → ReadyMidRepAt tsc pf s →
    (notRepString bytes = true → s.Repeat_String_Operation = false) →
    CodeAt s.external s.RIP bytes → s.RIP.toNat + bytes.length ≤ Memory.userLimit →
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    ∀ (e : Error Exception) (u : KernelState),
    (∀ seg off, SegAccess seg off addr → ∀ v : Bits n,
      (Logical_Mem_Write seg off v .Normal_Alignment false false .Memory_Type_Unknown false).run
        (beforeStoreWrite s bytes.length load) = (.error e, u)) →
    Fetch_And_Execute.run (beforeFetch s) = some (.error e, u)

set_option maxRecDepth 4096

private theorem canonical_last (a : BitVec 64) (n : Nat) (pos : 0 < n) (small : n ≤ 8)
    (high : 0xfffffffffffff000#64 ≤ a) :
    Is_Canonical_Wrt_Position a 48 = .ok true ∧
    Is_Canonical_Wrt_Position (a + BitVec.ofNat 64 n - 1#64) 48 = .ok true := by
  have upper (x : BitVec 64) (h : 0xfffffffffffff000 ≤ x.toNat) :
      Is_Canonical_Wrt_Position x 48 = .ok true := by
    have bound := x.isLt
    have bit : BitVec.extractLsb' 47 1 x = 1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.toNat >>> 47) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow]
      omega
    have bits : BitVec.extractLsb' 48 16 x = BitVec.allOnes 16 := by
      apply BitVec.eq_of_toNat_eq
      change (x.toNat >>> 48) % 2^16 = 65535
      rw [Nat.shiftRight_eq_div_pow]
      omega
    change (if BitVec.extractLsb' 47 1 x == 0#1 then Except.ok _ else Except.ok _) = Except.ok true
    simp [bit, bits]
  change 0xfffffffffffff000 ≤ a.toNat at high
  refine ⟨upper a high, ?_⟩
  by_cases low : (a + BitVec.ofNat 64 n - 1#64).toNat < 2^32
  · exact isCanonicalWrtPosition48_run_of_low32 _ low
  · apply upper
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at low ⊢
    omega

private theorem translate_high (m : KernelState) (hmode : Machine.Platform.supported m = true)
    (linear : Address_Translation) (pf : Bool) (user : linear.translation_cpl = 3)
    (supervisor : linear.is_implicit_supervisor_mode_access = false)
    (shadow : linear.is_shadow_stack_access = false) (n : Nat) (pos : 0 < n) (small : n ≤ 8)
    (width : linear.num_bytes = n) (high : 2 ^ 47 ≤ linear.linear_address.toNat) :
    (Machine.Platform.translate linear .Memory_Write pf).run m =
      (.error (.externalFailure "linux-user: address outside the lower canonical range"), m) := by
  let available := BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize
  have positive : 0 < available := Nat.sub_pos_of_lt (Nat.mod_lt _ (by decide))
  have length : ¬ (n > available + BackingStore.pageSize) := by change ¬ (n > available + 4096); omega
  have whole : 2 ^ 47 < linear.linear_address.toNat + n := by omega
  have first : 2 ^ 47 < linear.linear_address.toNat + available := by omega
  have nonzero : n ≠ 0 := by omega
  by_cases fits : n ≤ available <;>
    dsimp only [available] at length fits first <;>
    simp [Machine.Platform.translate, SpecMRun.run_bind, Platform.Fetch.run_get, hmode, supervisor,
      shadow, user, width, nonzero, length, fits, Machine.Platform.fragment, whole, first] <;> rfl

private theorem beforeStoreWrite_ready (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (h : ReadyMidRepAt tsc pf s) (len : Nat) (load : Bool) :
    Translation.UserModeReady (beforeStoreWrite s len load) := by
  letI := Profile.bindings tsc
  letI := Attempt.translation pf
  letI := Attempt.delivery
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stringModel tsc pf
  have mid : ReadyMidRep s := h
  change DataModel.DataReady (beforeStoreWrite s len load)
  apply DataModel.dataReady_of_fixedPart (t := beforeStoreWrite s len load) mid.modelDataReady _ rfl
  simp only [beforeStoreWrite, accessState, withNextIP, fixedPart, afterFetches, beforeFetch, resetStepFields]

private theorem StoreWriteDecode.fetchFault {bytes n addr load facts}
    (decode : StoreWriteDecode bytes n addr load facts)
    (size : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128)
    {K th} (operands : facts K th) (tsc : Bits 64) (pf : Bool) (s : KernelState)
    (regs : At (K th) th.cursor.scope s) (store : th.cursor.store = s.external)
    (h : ReadyMidRepAt tsc pf s) (plain : notRepString bytes = true → s.Repeat_String_Operation = false)
    (code : CodeAt s.external s.RIP bytes) (low : s.RIP.toNat + bytes.length ≤ Memory.userLimit)
    (sp : AddressSpace) (bound : addr.toNat + n / 8 ≤ Memory.userLimit)
    (page : n / 8 ≤ BackingStore.pageSize - addr.toNat % BackingStore.pageSize)
    (selected : s.external.currentSpace? = some sp) {present : Bool}
    (failure : StorePageFault sp addr pf present) :
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    Fetch_And_Execute.run (beforeFetch s) = some (.error (.raised (.Exception_Info (writePageFaultAt addr present))),
      storeAccessFaultState s bytes.length (if load then 928 else 464) (if load then [("isa.memory","load")] else [])) := by
  letI := Profile.bindings tsc
  letI := Attempt.translation pf
  letI := Attempt.delivery
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  let a := beforeStoreWrite s bytes.length load
  let u := storeAccessFaultState s bytes.length (if load then 928 else 464)
    (if load then [("isa.memory","load")] else [])
  have ready := beforeStoreWrite_ready tsc pf s h bytes.length load
  apply decode operands tsc pf s regs store h plain code low
  intro seg off segment v
  have state : {a with oracle := oracleSkip a.oracle 464} = u := by cases load <;> rfl
  change _ = (_, u)
  rw [← state]
  apply logicalMemWrite_translation_error a ready seg off addr segment n size v _
    (AlignmentOk.normal _ _) bound
  let z : KernelState := {a with oracle := oracleSkip a.oracle 464}
  let linear := accessLinear a seg off addr n
  have positive : 0 < linear.num_bytes := by change 0 < ((n / 8 : Nat) : Int); omega
  have fits : linear.num_bytes.toNat ≤ BackingStore.pageSize - linear.linear_address.toNat % BackingStore.pageSize := page
  have below : linear.linear_address.toNat + linear.num_bytes.toNat ≤ 2^47 := bound
  cases failure with
  | unmapped hole =>
    exact translate_write_unmapped z linear pf sp ready.supported ready.cpl rfl rfl
      positive fits below selected hole
  | denied m mapped denied =>
    exact translate_write_denied z linear pf sp m ready.supported ready.cpl rfl rfl
      positive fits below selected mapped denied

theorem StoreWriteDecode.unmappedFetch (f : StoreShape) {n : Nat} {load : Bool}
    (decode : StoreWriteDecode f.bytes n f.addr load f.facts)
    (size : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128)
    (width : f.width = n / 8) (skip : f.skip = if load then 928 else 464)
    (trace : f.trace = if load then [("isa.memory","load")] else []) : f.UnmappedFetch := by
  intro K th operands tsc pf s regs store h plain code low sp bound page selected hole
  rw [skip, trace]
  exact decode.fetchFault size operands tsc pf s regs store h plain code low sp (width ▸ bound)
    (width ▸ page) selected (.unmapped hole)

def StoreForm.ofDecode (bytes : List UInt8) (short : bytes.length < 2^32)
    (accepted : refusalFree bytes = true) (n : Nat) (size : n = 8 ∨ n = 32 ∨ n = 64)
    (addr : BitVec 64) (load : Bool) (facts : Knows → Thread KernelData → Prop)
    (decode : StoreWriteDecode bytes n addr load facts) : StoreForm where
  bytes := bytes
  short := short
  accepted := accepted
  width := n / 8
  positive := by omega
  addr := addr
  facts := facts
  skip := if load then 928 else 464
  trace := if load then [("isa.memory", "load")] else []
  fault operands tsc pf s regs store h plain code low t task sp cur found user bound page selected present failure := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    have mid : ReadyMidRep s := h
    have core := mid.readyToStepCore
    let u := storeAccessFaultState s bytes.length (if load then 928 else 464)
      (if load then [("isa.memory","load")] else [])
    have atFault : ReadyToStepCore u :=
      ⟨core.cs,core.lma,core.cr4,core.debug,core.aet,core.event,core.active,core.sti,core.movss,
        core.singleStep,core.taskSwitch,core.breakpoint,core.busLock,core.tf,core.rf⟩
    have ready := beforeStoreWrite_ready tsc pf s h bytes.length load
    apply step_of_fetchAndExecute_fault s u _ core (writePageFaultAt addr present)
    · exact decode.fetchFault (by omega) operands tsc pf s regs store h plain code low sp bound page selected failure
    · exact handle_pf_linuxUser tsc _ t task _ (if present then 7 else 6) atFault rfl ready.cr0 ready.cpl cur found user
  high operands tsc pf s regs store h plain code low last := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    have mid : ReadyMidRep s := h
    let a := beforeStoreWrite s bytes.length load
    let u : KernelState := {a with oracle := oracleSkip a.oracle 464}
    have ready := beforeStoreWrite_ready tsc pf s h bytes.length load
    have hu : Translation.UserModeReady u := Translation.userModeReady_oracle a _ ready
    refine ⟨u, step_of_fetchAndExecute_externalFailure s u mid.readyToStepCore _ ?_⟩
    apply decode operands tsc pf s regs store h plain code low
    intro seg off segment v
    apply logicalMemWrite_translation_error_of_canonical a ready seg off addr segment n (by omega) v _
      (AlignmentOk.normal _ _)
    · have ends := canonical_last addr (n / 8) (by omega) (by omega) last
      exact isCanonicalWrtPagingMode_run_of_position u _ (n / 8) (by rw [hu.cr0]; decide)
        (by rw [hu.cr4]; decide) (by rw [hu.cr4]; decide) hu.lme (BaselineFetch.lam_false tsc u)
        (by omega) ends.1 ends.2 false
    · apply translate_high u hu.supported _ pf hu.cpl rfl rfl (n / 8) (by omega) (by omega) rfl
      change 2^47 ≤ addr.toNat
      change 0xfffffffffffff000 ≤ addr.toNat at last
      omega

end LinuxUserProofs.VM
