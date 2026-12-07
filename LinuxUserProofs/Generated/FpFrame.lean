import LinuxUserProofs.Generated.Apply
import LinuxUserProofs.Generated.Unary
import X86Proofs.Core.Oracle

namespace LinuxUserProofs.Generated.XFrame

open X86 X86.Runtime X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType

variable {σ : Type}

theorem unspecified {exception : Type} {size : Int} (E : σ → Prop) :
    SRel E Flags.none Flags.none (@X86.UNSPECIFIED σ exception size) := by
  intro F a _ inv
  have run : (@X86.UNSPECIFIED σ exception size) a =
      if 0 ≤ size then (Except.ok (a.oracle.take size.toNat).1, { a with oracle := (a.oracle.take size.toNat).2 })
      else (Except.error X86.Runtime.Error.assertionFailed, a) :=
    X86Proofs.unspecified_run a size
  rw [run]
  by_cases h : 0 ≤ size
  · simp only [h, ite_true]
    exact inv.mono (okF_none _ F)
  · simp only [h, ite_false]
    exact inv.mono (okF_none _ F)

theorem of_rel {ε α : Type} {E : σ → Prop} {r t : Flags} {x : M ε σ α}
    (h : LinuxUserProofs.Generated.SRel (fun a b => a = b ∧ E a) r t x) : SRel E r t x := by
  intro F a le inv
  have rel : Rel (fun a b => a = b ∧ E a) F a a :=
    ⟨rfl, ⟨rfl, inv.1⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, inv.2⟩
  obtain ⟨_, post⟩ := h F a a le rel
  exact ⟨post.ext.2, post.user⟩

theorem writePhysicalByte_rel [MemoryType.Config] [PhysicalMemory σ] {ε : Type} {E : σ → Prop}
    (hW : ∀ k x v, E k → E (PhysicalMemory.write k x v)) (addr : BitVec 64) (byte : UInt8) :
    SRel E Flags.none Flags.none (writePhysicalByte (exception := ε) addr byte : M ε σ Unit) :=
  of_rel (LinuxUserProofs.Generated.writePhysicalByte_rel
    (fun a b h x => by rw [h.1]) (fun a b h x v => ⟨by rw [h.1], hW _ x v h.2⟩) addr byte)

theorem readPhysicalByte_rel [MemoryType.Config] [PhysicalMemory σ] {ε : Type} {E : σ → Prop}
    (addr : BitVec 64) :
    SRel E Flags.none Flags.none (readPhysicalByte (exception := ε) addr : M ε σ UInt8) :=
  of_rel (LinuxUserProofs.Generated.readPhysicalByte_rel (fun a b h x => by rw [h.1]) addr)

end LinuxUserProofs.Generated.XFrame

namespace LinuxUserProofs.Generated

theorem XF.X86.UNSPECIFIED {σ exception : Type} {size : Int} (E : σ → Prop) :
    XFrame.SRel E Flags.none Flags.none (@_root_.X86.UNSPECIFIED σ exception size) :=
  XFrame.unspecified E

end LinuxUserProofs.Generated

set_option Elab.async false
#genpair_xframe LinuxUserProofs.Generated.XF
#genpair X86.Instructions.Operations.FXSAVE
#genpair_frame_off

namespace LinuxUserProofs.Generated

open LinuxUser LinuxUser.Machine X86 X86.Runtime X86.Machine X86.Machine.Bindings.PhysicalAccess
  X86.Machine.Bindings.MemoryType

set_option Elab.async false
#genpair_xframe LinuxUserProofs.Generated.XF

theorem ExternalFrame.spaces {k u : KernelData} (h : ExternalFrame k u) : u.spaces = k.spaces := by
  obtain ⟨⟨b, hc⟩, _⟩ := h
  rcases hc with rfl | ⟨tid, t, trap, _, _, _, rfl⟩ <;> rfl

theorem ExternalFrame.taskSpace {k u : KernelData} (h : ExternalFrame k u) :
    ∀ tid t, u.task? tid = some t → ∃ old, k.task? tid = some old ∧ old.space = t.space := by
  obtain ⟨⟨b, hc⟩, _⟩ := h
  rcases hc with rfl | ⟨tid, t, trap, _, found, _, rfl⟩
  · exact fun tid t ht => ⟨t, ht, rfl⟩
  · intro tid' t' ht'
    rw [task?_setTask] at ht'
    by_cases e : tid = tid'
    · subst e
      simp only [↓reduceIte] at ht'
      cases ht'
      exact ⟨t, found, rfl⟩
    · rw [if_neg e] at ht'
      exact ⟨t', ht', rfl⟩

theorem generated_fp_frame (p : Machine.Platform) (s u : KernelState) (address : BitVec 64)
    (h : (letI : X86.Machine.Bindings := p.bindings
      letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
      (X86.Instructions.Operations.FXSAVE true s.DS address 64).run s) = (.ok (), u)) :
    ExternalFrame s.external u.external := by
  letI : X86.Machine.Bindings := p.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
  let E : KernelData → Prop := ExternalFrame s.external
  have hW : ∀ k x v, E k → E (PhysicalMemory.write k x v) := fun k x v hk => hk.writeByte x.toNat v
  have hrd : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64),
      XFrame.SRel E Flags.none Flags.none
        (readPhysicalByte (exception := ε) addr : SpecM ε (X86.State KernelData) UInt8) :=
    fun addr => XFrame.readPhysicalByte_rel addr
  have hwr : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64) (byte : UInt8),
      XFrame.SRel E Flags.none Flags.none
        (writePhysicalByte (exception := ε) addr byte : SpecM ε (X86.State KernelData) Unit) :=
    fun addr byte => XFrame.writePhysicalByte_rel hW addr byte
  have frame : XFrame.SRel E ⟨false, false, false⟩ ⟨false, false, true⟩
      (X86.Instructions.Operations.FXSAVE true s.DS address 64) := by
    genpair_apply XF.X86.Instructions.Operations.FXSAVE
    case h_X86_Helpers_Unimplemented_Feature_Binding_call =>
      exact fun name c fuzz => XFrame.of_rel (unimplemented_rel name c fuzz)
    all_goals genpair_hook
  have post := frame Flags.none s (Flags.none_le _) ⟨ExternalFrame.refl _, fun h => nomatch h⟩
  have h' : X86.Instructions.Operations.FXSAVE true s.DS address 64 s = (.ok (), u) := h
  rw [h'] at post
  exact post.1

#genpair_frame_off

end LinuxUserProofs.Generated
