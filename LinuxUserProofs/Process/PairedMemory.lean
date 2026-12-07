import LinuxUserProofs.Step.TwoProcessFrame

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUserProofs.Memory

def Aliases (s : AddressSpace) (x y : Nat) : Prop :=
  ∃ loc, location s x = some loc ∧ location s y = some loc

private theorem byte_write_alias {s : AddressSpace} {x y : Nat} (store : BackingStore)
    (v : UInt8) (aliases : Aliases s x y) :
    byte s (writeByte s store x v) y = v := by
  obtain ⟨⟨page, off⟩, wx, ry⟩ := aliases
  simp only [byte, writeByte, wx, ry]
  rw [read_write _ _ _ _ _ _ (location_offset _ _ _ _ wx) (location_offset _ _ _ _ ry)]
  simp

private theorem byte_write_other {s : AddressSpace} {x y : Nat} (store : BackingStore)
    (v : UInt8) (diff : ¬ Aliases s x y) :
    byte s (writeByte s store x v) y = byte s store y :=
  byte_writeByte_of_location_ne _ _ _ _ _ (fun p wx ry => diff ⟨p, wx, ry⟩)

structure MemoryAgrees (a b : AddressSpace) (m n : BackingStore) : Prop where
  aliases : ∀ x y, Aliases a x y ↔ Aliases b x y
  bytes : ∀ x, byte a m x = byte b n x

theorem MemoryAgrees.refl (s : AddressSpace) (m : BackingStore) : MemoryAgrees s s m m :=
  ⟨fun _ _ => Iff.rfl, fun _ => rfl⟩

theorem MemoryAgrees.write {a b m n} (h : MemoryAgrees a b m n) (x : Nat) (v : UInt8) :
    MemoryAgrees a b (writeByte a m x v) (writeByte b n x v) := by
  refine ⟨h.aliases, fun y => ?_⟩
  by_cases same : Aliases a x y
  · rw [byte_write_alias _ _ same, byte_write_alias _ _ ((h.aliases x y).mp same)]
  · rw [byte_write_other _ _ same, byte_write_other _ _ (fun eq => same ((h.aliases x y).mpr eq))]
    exact h.bytes y

theorem MemoryAgrees.peerWrite {a b m n} (h : MemoryAgrees a b m n) (gate : AddressSpace)
    (x : Nat) (v : UInt8) (disjoint : ∀ y, TwoProcessFrame.SeparatedAt gate a x y) :
    MemoryAgrees a b (writeByte gate m x v) n :=
  ⟨h.aliases, fun y => (byte_writeByte_of_separate _ _ _ _ _ _ (disjoint y)).trans (h.bytes y)⟩

end LinuxUserProofs.EngineProjection
