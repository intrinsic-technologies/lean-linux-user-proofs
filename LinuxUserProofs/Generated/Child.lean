import LinuxUserProofs.Generated.Unary
import LinuxUserProofs.Process.ProfileStepHooks
import LinuxUserProofs.Process.ProfileRepair
import LinuxUserProofs.Process.TranslationPair
import LinuxUserProofs.Process.ChildSpace
import LinuxUserProofs.Memory.Location

namespace LinuxUserProofs.Generated

open LinuxUser LinuxUser.Machine LinuxUserProofs.EngineProjection
open X86 X86.Runtime X86.Helpers X86.Machine X86.Machine.Bindings.PhysicalAccess
  X86.Machine.Bindings.MemoryType

variable {tid : Tid} {left right : PipeId} {facts : KernelData → KernelData → Prop}

def FactsTrap (tid : Tid) (left right : PipeId) (facts : KernelData → KernelData → Prop) : Prop :=
  ∀ {j s : KernelData} {jt st : Task} (trap : Trap), ChildExternal tid left right facts j s →
    j.task? tid = some jt → s.task? tid = some st → jt.phase = .user → st.phase = .user →
    facts (j.setTask tid {jt with phase := .trapped trap}) (s.setTask tid {st with phase := .trapped trap})

def FactsWrite (tid : Tid) (left right : PipeId) (facts : KernelData → KernelData → Prop) : Prop :=
  ∀ {j s : KernelData} (x : BitVec 64) (v : UInt8), ChildExternal tid left right facts j s →
    facts (PhysicalMemory.write j x v) (PhysicalMemory.write s x v)

theorem ChildExternal.laws (keep : FactsTrap tid left right facts) :
    DeliveryLaws (ChildExternal tid left right facts) where
  current h := h.jointSelected.trans h.soloSelected.symm
  phase h hc := by
    obtain rfl := Option.some.inj (hc.symm.trans h.jointSelected)
    exact h.phase
  fault h hc := by
    obtain rfl := Option.some.inj (hc.symm.trans h.jointSelected)
    exact h.faultAddress
  trap := by
    intro x y tid' xt yt h hc hx hy hxu hyu trap
    obtain rfl := Option.some.inj (hc.symm.trans h.jointSelected)
    have fa := h.faultAddress
    rw [hx, hy] at fa
    obtain ⟨a, b, rho, ha, hb, sp⟩ := h.pages
    refine ⟨keep trap h hx hy hxu hyu, h.jointSelected, h.soloSelected, ?_, ?_, h.sink,
      ⟨a, b, rho, ?_, ?_, sp⟩⟩
    · simp only [task?_setTask, ↓reduceIte, Option.map_some]
    · simpa only [task?_setTask, ↓reduceIte, Option.map_some] using fa
    · rw [VM.currentSpace_setTask _ tid' xt {xt with phase := .trapped trap} h.jointSelected hx rfl]
      exact ha
    · rw [VM.currentSpace_setTask _ tid' yt {yt with phase := .trapped trap} h.soloSelected hy rfl]
      exact hb

private theorem space_eq {k : KernelData} {a : AddressSpace} (h : k.currentSpace? = some a) :
    Memory.space k = a := by
  simp only [Memory.space, h, Option.getD_some]

theorem ChildExternal.physicalRead {j s : KernelData} (h : ChildExternal tid left right facts j s)
    (x : BitVec 64) : PhysicalMemory.read j x = PhysicalMemory.read s x := by
  obtain ⟨a, b, rho, ha, hb, sp⟩ := h.pages
  rw [← space_eq ha, ← space_eq hb] at sp
  exact sp.physicalRead x

theorem ChildExternal.physicalWrite (keep : FactsWrite tid left right facts) {j s : KernelData}
    (h : ChildExternal tid left right facts j s) (x : BitVec 64) (v : UInt8) :
    ChildExternal tid left right facts (PhysicalMemory.write j x v) (PhysicalMemory.write s x v) := by
  obtain ⟨a, b, rho, ha, hb, sp⟩ := h.pages
  have sp0 := sp
  rw [← space_eq ha, ← space_eq hb] at sp0
  have sp' := sp0.physicalWrite x v
  have wj : PhysicalMemory.write j x v =
      {j with backing := Memory.writeByte (Memory.space j) j.backing x.toNat v} :=
    Memory.writeByte_eq j x.toNat v
  have ws : PhysicalMemory.write s x v =
      {s with backing := Memory.writeByte (Memory.space s) s.backing x.toNat v} :=
    Memory.writeByte_eq s x.toNat v
  have spj : Memory.space (PhysicalMemory.write j x v) = a := by
    rw [wj]; exact space_eq ha
  have sps : Memory.space (PhysicalMemory.write s x v) = b := by
    rw [ws]; exact space_eq hb
  dsimp only at sp'
  rw [spj, sps] at sp'
  refine ⟨keep x v h, ?_, ?_, ?_, ?_, ?_, ⟨a, b, rho, ?_, ?_, sp'⟩⟩
  · rw [wj]; exact h.jointSelected
  · rw [ws]; exact h.soloSelected
  · rw [wj, ws]; exact h.phase
  · rw [wj, ws]; exact h.faultAddress
  · rw [wj, ws]; exact h.sink
  · rw [wj]; exact ha
  · rw [ws]; exact hb

private theorem translate_unsupported {k : KernelState} (h : Machine.Platform.supported k = false)
    (linear : Address_Translation) (mode : Memory_Access_Type) (bit : Bool) :
    Machine.Platform.translate linear mode bit k =
      (.error (.externalFailure "linux-user: unsupported processor mode"), k) := by
  change (Machine.Platform.translate linear mode bit).run k = _
  simp only [Machine.Platform.translate, SpecMRun.run_bind, Platform.Fetch.run_get, h,
    Bool.not_false, ↓reduceIte]
  rfl

theorem translate_child (linear : Address_Translation) (mode : Memory_Access_Type) (bit : Bool) :
    SRel (ChildExternal tid left right facts) Flags.none Flags.none
      (Machine.Platform.translate linear mode bit) := by
  intro F a b _ rel
  have hsup : Machine.Platform.supported a = Machine.Platform.supported b := by
    have v := rel.view
    have e1 : a.CPL = b.CPL := congrArg (·.CPL) v
    have e2 : a.CR0 = b.CR0 := congrArg (·.CR0) v
    have e3 : a.CR4 = b.CR4 := congrArg (·.CR4) v
    have e4 : a.IA32_EFER = b.IA32_EFER := congrArg (·.IA32_EFER) v
    have e5 : a.VMX_Operation_Mode = b.VMX_Operation_Mode := congrArg (·.VMX_Operation_Mode) v
    have e6 : a.«SMM::In_SMM» = b.«SMM::In_SMM» := congrArg (·.«SMM::In_SMM») v
    simp only [Machine.Platform.supported, e1, e2, e3, e4, e5, e6]
  cases hs : Machine.Platform.supported a
  · rw [translate_unsupported hs, translate_unsupported (hsup ▸ hs)]
    exact ⟨rfl, rel.mono (okF_none _ F)⟩
  · obtain ⟨ja, sb, rho, ha, hb, sp⟩ := rel.ext.pages
    obtain ⟨r, jr, sr⟩ := paired_translate sp ha hb hs (hsup ▸ hs) linear mode bit
    have jr' : Machine.Platform.translate linear mode bit a = (r, a) := jr
    have sr' : Machine.Platform.translate linear mode bit b = (r, b) := sr
    rw [jr', sr']
    exact ⟨rfl, rel.mono (okF_none _ F)⟩

set_option Elab.async false

theorem profileStepHooks_child (keepWrite : FactsWrite tid left right facts)
    (keepTrap : FactsTrap tid left right facts) (tsc : BitVec 64) (present : Bool) :
    ProfileStepHooks Machine.Profile.platform tsc present (ChildExternal tid left right facts) := by
  have L := ChildExternal.laws keepTrap
  have hR : ∀ a b : KernelData, ChildExternal tid left right facts a b → ∀ x,
      PhysicalMemory.read a x = PhysicalMemory.read b x := fun _ _ h x => ChildExternal.physicalRead h x
  have hW : ∀ a b : KernelData, ChildExternal tid left right facts a b → ∀ x v,
      ChildExternal tid left right facts (PhysicalMemory.write a x v) (PhysicalMemory.write b x v) :=
    fun _ _ h x v => ChildExternal.physicalWrite keepWrite h x v
  have hrd : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64),
      SRel (ChildExternal tid left right facts) Flags.none Flags.none
        (readPhysicalByte (exception := ε) addr : SpecM ε (X86.State KernelData) UInt8) :=
    fun addr => readPhysicalByte_rel hR addr
  have hwr : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64) (byte : UInt8),
      SRel (ChildExternal tid left right facts) Flags.none Flags.none
        (writePhysicalByte (exception := ε) addr byte : SpecM ε (X86.State KernelData) Unit) :=
    fun addr byte => writePhysicalByte_rel hR hW addr byte
  have htr : ∀ (linear : Address_Translation) (mode : Memory_Access_Type),
      SRel (ChildExternal tid left right facts) Flags.none Flags.none
        (Machine.Platform.translate linear mode present) :=
    fun linear mode => translate_child linear mode present
  unfold ProfileStepHooks
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | exact deliver_rel L
    | exact unimplemented_rel
    | exact htr
    | genpair_hook

private theorem memWrite_nextPage (sp : AddressSpace) (b : BackingStore) (x : Nat) (v : UInt8) :
    (Memory.writeByte sp b x v).nextPage = b.nextPage := by
  unfold Memory.writeByte
  split <;> rfl

theorem repair_write : FactsWrite tid left right (RepairResources tid) := by
  intro j s x v h
  have wj : PhysicalMemory.write j x v =
      {j with backing := Memory.writeByte (Memory.space j) j.backing x.toNat v} :=
    Memory.writeByte_eq j x.toNat v
  have ws : PhysicalMemory.write s x v =
      {s with backing := Memory.writeByte (Memory.space s) s.backing x.toNat v} :=
    Memory.writeByte_eq s x.toNat v
  rw [wj, ws]
  obtain ⟨minimum, guardGap, selected⟩ := h.extra
  refine ⟨minimum, guardGap, ?_⟩
  intro jt st a b hj hs ha hb
  obtain ⟨files, pa, pb, lim⟩ := selected jt st a b hj hs ha hb
  refine ⟨files, ?_, ?_, lim⟩
  · intro v p id hp hid
    show id < (Memory.writeByte _ _ _ _).nextPage
    rw [memWrite_nextPage]
    exact pa v p id hp hid
  · intro v p id hp hid
    show id < (Memory.writeByte _ _ _ _).nextPage
    rw [memWrite_nextPage]
    exact pb v p id hp hid

theorem repair_trap : FactsTrap tid left right (RepairResources tid) := by
  intro j s jt st trap h hj hs _ _
  obtain ⟨minimum, guardGap, selected⟩ := h.extra
  refine ⟨minimum, guardGap, ?_⟩
  intro jt' st' a b hj' hs' ha hb
  simp only [task?_setTask, ↓reduceIte, Option.some.injEq] at hj' hs'
  subst hj' hs'
  exact selected jt st a b hj hs ha hb

theorem profileStepHooks_repair (tsc : BitVec 64) (present : Bool) :
    ProfileStepHooks Machine.Profile.platform tsc present
      (ChildExternal tid left right (RepairResources tid)) :=
  profileStepHooks_child repair_write repair_trap tsc present

end LinuxUserProofs.Generated
