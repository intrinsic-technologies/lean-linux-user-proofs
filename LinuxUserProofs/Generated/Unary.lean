import LinuxUserProofs.Generated.Apply
import LinuxUserProofs.Generated.Delivery
import LinuxUserProofs.Generated.Hooks
import LinuxUserProofs.Generated.Step
import LinuxUserProofs.Process.GeneratedStep
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.Generated
open LinuxUser LinuxUser.Machine

structure ExternalFrame (k u : KernelData) : Prop where
  changes : ∃ b : BackingStore,
    let next := {k with backing := b}
    u = next ∨ ∃ (tid : Tid) (t : Task) (trap : Trap),
      next.current = some tid ∧ next.task? tid = some t ∧ t.phase = .user ∧
      u = next.setTask tid {t with phase := .trapped trap}
  cursor : k.backing.nextPage ≤ u.backing.nextPage

theorem ExternalFrame.refl (k : KernelData) : ExternalFrame k k :=
  ⟨⟨k.backing, .inl rfl⟩, Nat.le_refl _⟩

private theorem writeByte_nextPage (sp : AddressSpace) (b : BackingStore) (x : Nat) (v : UInt8) :
    (sp.writeByte b x v).nextPage = b.nextPage := by
  unfold AddressSpace.writeByte
  split <;> rfl

theorem ExternalFrame.writeByte {k u : KernelData} (h : ExternalFrame k u) (x : Nat) (v : UInt8) :
    ExternalFrame k (Platform.writeByte u x v) := by
  obtain ⟨⟨b, hc⟩, hcur⟩ := h
  rcases hc with rfl | ⟨tid, t, trap, hcu, hfound, huser, rfl⟩
  · unfold Platform.writeByte
    split
    · exact ⟨⟨b, .inl rfl⟩, hcur⟩
    · rename_i sp _
      refine ⟨⟨_, .inl rfl⟩, ?_⟩
      show k.backing.nextPage ≤ (sp.writeByte b x v).nextPage
      rw [writeByte_nextPage]; exact hcur
  · have space : ({k with backing := b}.setTask tid {t with phase := .trapped trap}).currentSpace? =
        ({k with backing := b}).currentSpace? :=
      VM.currentSpace_setTask _ tid t _ hcu hfound rfl
    unfold Platform.writeByte
    rw [space]
    split
    · exact ⟨⟨b, .inr ⟨tid, t, trap, hcu, hfound, huser, rfl⟩⟩, hcur⟩
    · rename_i sp _
      refine ⟨⟨sp.writeByte b x v, .inr ⟨tid, t, trap, hcu, hfound, huser, rfl⟩⟩, ?_⟩
      show k.backing.nextPage ≤ (sp.writeByte b x v).nextPage
      rw [writeByte_nextPage]; exact hcur

def Eu (k₀ : KernelData) (a b : KernelData) : Prop := a = b ∧ ExternalFrame k₀ a

open X86.Runtime X86.Helpers

theorem ExternalFrame.trap {k₀ k : KernelData} (h : ExternalFrame k₀ k) {tid : Tid} {task : Task}
    (hc : k.current = some tid) (hf : k.task? tid = some task) (hu : task.phase = .user)
    (trap : Trap) : ExternalFrame k₀ (k.setTask tid {task with phase := .trapped trap}) := by
  obtain ⟨⟨b, hb⟩, hcur⟩ := h
  rcases hb with rfl | ⟨tid', t', trap', hc', hf', hu', rfl⟩
  · exact ⟨⟨b, .inr ⟨tid, task, trap, hc, hf, hu, rfl⟩⟩, hcur⟩
  · exfalso
    rw [setTask_current, hc'] at hc
    cases hc
    simp only [task?_setTask, ↓reduceIte] at hf
    cases hf
    cases hu

theorem Eu.laws (k₀ : KernelData) : DeliveryLaws (Eu k₀) where
  current h := h.1 ▸ rfl
  phase h _ := h.1 ▸ rfl
  fault h _ := h.1 ▸ rfl
  trap := by
    rintro x y tid xt yt ⟨rfl, hfr⟩ hc hx hy hu _ trap
    rw [hx] at hy
    cases hy
    exact ⟨rfl, hfr.trap hc hx hu trap⟩

theorem deliver_unary (k₀ : KernelData) (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32)
    (ip : BitVec 64) :
    SRel (Eu k₀) (deliverReq ev v) Flags.none (Machine.Platform.deliver ev v err ip) :=
  deliver_rel (Eu.laws k₀) ev v err ip

section Profile

open LinuxUserProofs.EngineProjection
open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType

set_option Elab.async false

theorem profile_unary (tsc : BitVec 64) (present : Bool) (k₀ : KernelData) :
    PRel (Eu k₀) ⟨false, true, false⟩ ⟨false, false, true⟩
      (profileSource Machine.Profile.platform tsc present) := by
  have hEq : ∀ x y : KernelData, Eu k₀ x y → x = y := fun _ _ h => h.1
  have hR : ∀ a b : KernelData, Eu k₀ a b → ∀ x,
      PhysicalMemory.read a x = PhysicalMemory.read b x := fun _ _ h _ => h.1 ▸ rfl
  have hW : ∀ a b : KernelData, Eu k₀ a b → ∀ x v,
      Eu k₀ (PhysicalMemory.write a x v) (PhysicalMemory.write b x v) := by
    rintro a b ⟨rfl, h⟩ x v
    exact ⟨rfl, h.writeByte x.toNat v⟩
  have hrd : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64),
      SRel (Eu k₀) Flags.none Flags.none
        (readPhysicalByte (exception := ε) addr : SpecM ε (X86.State KernelData) UInt8) :=
    fun addr => readPhysicalByte_rel hR addr
  have hwr : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64) (byte : UInt8),
      SRel (Eu k₀) Flags.none Flags.none
        (writePhysicalByte (exception := ε) addr byte : SpecM ε (X86.State KernelData) Unit) :=
    fun addr byte => writePhysicalByte_rel hR hW addr byte
  genpair_apply PairD.X86.Helpers.Step
  case h_X86_Helpers_Handle_Vectored_Event_Semantics_call => exact deliver_unary k₀
  case h_X86_Helpers_Unimplemented_Feature_Binding_call => exact unimplemented_rel
  all_goals genpair_hook

theorem Rel.diag (s : KernelState) : Rel (Eu s.external) ⟨false, true, false⟩ s s :=
  ⟨rfl, ⟨rfl, ExternalFrame.refl _⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun h => by cases h⟩

theorem generated_platform_frame (s u : KernelState) (tsc : BitVec 64) (fault : Bool)
    (h : (letI : X86.Machine.Bindings := attemptBindings Machine.Profile.platform tsc
      X86.Machine.step s (Attempt.translation fault) Attempt.delivery) = some (.next u)) :
    ExternalFrame s.external u.external := by
  rw [model_step_eq] at h
  have hp := profile_unary tsc fault s.external ⟨false, true, false⟩ s s (Flags.le_refl _)
    (Rel.diag s)
  change Option.map _ (profileSource Machine.Profile.platform tsc fault s) = _ at h
  rcases hx : profileSource Machine.Profile.platform tsc fault s with _ | ⟨r, u'⟩
  · rw [hx] at h
    cases h
  · rw [hx] at h hp
    obtain ⟨_, rel⟩ := hp
    rcases r with e | ⟨⟩
    · cases e <;> cases h
    · cases h
      exact rel.ext.2

end Profile

end LinuxUserProofs.Generated
