import LinuxUserProofs.Generated.Rules

namespace LinuxUserProofs.Generated

open X86 X86.Runtime X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType

section

variable {σ ε β : Type} {E : σ → σ → Prop}

theorem forIn_range_rel {r t : Flags} (rg : Std.Legacy.Range) (init : β)
    {f : Nat → β → M ε σ (ForInStep β)} (hf : ∀ a b, SRel E r t (f a b))
    (hn : Flags.needb r r t = true) : SRel E r t.loop (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_rel _ _ hf hn

theorem pforIn_range_rel {r t : Flags} (rg : Std.Legacy.Range) (init : β)
    {f : Nat → β → PM ε σ (ForInStep β)} (hf : ∀ a b, PRel E r t (f a b))
    (hn : Flags.needb r r t = true) : PRel E r t.loop (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact pforIn_rel _ _ hf hn

theorem get_bind_exteq {r t : Flags} {k : X86.State σ → M ε σ β}
    (hEq : ∀ x y, E x y → x = y)
    (h1 : ∀ a, k a = k (merge (norm a) a.external))
    (hk : ∀ a, SRel E r t (k a)) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have same : k a = k b := by
    rw [h1 a, h1 b, rel.view, hEq _ _ rel.ext]
  have run : ∀ c, ((get : M ε σ (X86.State σ)) >>= k) c = k c c := fun c => by rw [run_bind]; rfl
  rw [run a, run b, same]
  exact hk b F a b le rel

theorem pget_bind_exteq {r t : Flags} {k : X86.State σ → PM ε σ β}
    (hEq : ∀ x y, E x y → x = y)
    (h1 : ∀ a, k a = k (merge (norm a) a.external))
    (hk : ∀ a, PRel E r t (k a)) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have same : k a = k b := by
    rw [h1 a, h1 b, rel.view, hEq _ _ rel.ext]
  have run : ∀ c, ((get : PM ε σ (X86.State σ)) >>= k) c = k c c := fun c => by rw [prun_bind]; rfl
  rw [run a, run b, same]
  exact hk b F a b le rel

end

section Physical

variable {σ ε : Type} [MemoryType.Config] [PhysicalMemory σ] {E : σ → σ → Prop}

omit [PhysicalMemory σ] in
theorem smrr_view {a b : X86.State σ} (h : norm a = norm b) (x : BitVec 64) :
    smrrBlocked a x = smrrBlocked b x := by
  have h1 : a.IA32_SMRR_PHYSBASE = b.IA32_SMRR_PHYSBASE :=
    congrArg (fun p : X86.State Unit => p.IA32_SMRR_PHYSBASE) h
  have h2 : a.IA32_SMRR_PHYSMASK = b.IA32_SMRR_PHYSMASK :=
    congrArg (fun p : X86.State Unit => p.IA32_SMRR_PHYSMASK) h
  have h3 : a.«SMM::In_SMM» = b.«SMM::In_SMM» := congrArg (fun p : X86.State Unit => p.«SMM::In_SMM») h
  simp only [smrrBlocked, h1, h2, h3]

theorem readPhysicalByte_rel
    (hR : ∀ a b, E a b → ∀ x, PhysicalMemory.read a x = PhysicalMemory.read b x) (addr : BitVec 64) :
    SRel E Flags.none Flags.none (readPhysicalByte (exception := ε) addr : M ε σ UInt8) := by
  intro F a b _ rel
  have hs := smrr_view rel.view addr
  have hr := hR _ _ rel.ext addr
  unfold readPhysicalByte
  simp only [run_bind]
  show _ ∧ _
  rw [show (get : M ε σ (X86.State σ)) a = (.ok a, a) from rfl,
    show (get : M ε σ (X86.State σ)) b = (.ok b, b) from rfl]
  simp only
  rw [hs, hr]
  rcases h1 : smrrBlocked b addr with e | blk
  · exact ⟨rfl, rel.mono (Flags.err_le _)⟩
  · cases blk
    · rcases h2 : PhysicalMemory.read b.external addr with _ | v
      · exact ⟨rfl, rel.mono (Flags.err_le _)⟩
      · exact ⟨rfl, rel.mono (by rw [Flags.union_none]; exact Flags.le_refl _)⟩
    · exact ⟨rfl, rel.mono (by rw [Flags.union_none]; exact Flags.le_refl _)⟩

theorem writePhysicalByte_rel
    (hR : ∀ a b, E a b → ∀ x, PhysicalMemory.read a x = PhysicalMemory.read b x)
    (hW : ∀ a b, E a b → ∀ x v, E (PhysicalMemory.write a x v) (PhysicalMemory.write b x v))
    (addr : BitVec 64) (byte : UInt8) :
    SRel E Flags.none Flags.none (writePhysicalByte (exception := ε) addr byte : M ε σ Unit) := by
  intro F a b _ rel
  have hs := smrr_view rel.view addr
  have hr := hR _ _ rel.ext addr
  unfold writePhysicalByte
  simp only [run_bind]
  show _ ∧ _
  rw [show (get : M ε σ (X86.State σ)) a = (.ok a, a) from rfl,
    show (get : M ε σ (X86.State σ)) b = (.ok b, b) from rfl]
  simp only
  rw [hs, hr]
  rcases h1 : smrrBlocked b addr with e | blk
  · exact ⟨rfl, rel.mono (Flags.err_le _)⟩
  · cases blk
    · rcases h2 : PhysicalMemory.read b.external addr with _ | v
      · exact ⟨rfl, rel.mono (Flags.err_le _)⟩
      · have r' : Rel E F { a with external := PhysicalMemory.write a.external addr byte }
            { b with external := PhysicalMemory.write b.external addr byte } :=
          ⟨rel.view, hW _ _ rel.ext addr byte, rel.nip, rel.cr2, rel.ce, rel.user⟩
        exact ⟨rfl, r'.mono (by rw [Flags.union_none]; exact Flags.le_refl _)⟩
    · exact ⟨rfl, rel.mono (by rw [Flags.union_none]; exact Flags.le_refl _)⟩

end Physical

end LinuxUserProofs.Generated
