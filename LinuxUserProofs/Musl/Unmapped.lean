import LinuxUserProofs.Musl.Program

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs.VM

theorem UnmappedKept.of_memory {a b : KernelData} (space : Memory.space b = Memory.space a)
    (backing : b.backing = a.backing) : UnmappedKept a b :=
  ⟨space, congrArg BackingStore.nextPage backing, fun page off _ _ =>
    congrArg (fun store : BackingStore => store.read page off) backing⟩

theorem UnmappedKept.store (m : KernelData) (addr : BitVec 64) {n} (v : BitVec n) :
    UnmappedKept m (memStore m addr v) := by
  refine ⟨space_memStore .., nextPage_memStore .., ?_⟩
  intro page off bound unreachable
  exact Option.some.inj (memStore_cellByte m addr v
    (⟨page, ⟨off, bound⟩⟩ : BackingStore.PageId × Fin BackingStore.pageSize)
    (fun ⟨x, _, hit⟩ => unreachable x.toNat hit))

private theorem writes_unmapped (s : KernelState) (writes : List Write) :
    UnmappedKept s.external (applyWrites s writes).external := by
  induction writes generalizing s with
  | nil => exact .refl _
  | cons w ws ih =>
    rw [applyWrites_cons]
    apply UnmappedKept.trans _ (ih _)
    rcases w with @⟨n, op, v⟩
    cases op <;> first | exact .refl _ | exact .store ..

theorem opsKeep_unmapped (m : KernelData) (code : CodeMap) : OpsKeep (UnmappedKept m) code := by
  intro n op args k k' v h hk
  cases op with
  | const | pure | out => cases h; exact hk
  | cut => cases h
  | expect =>
    simp only [OpOn.eval] at h
    split at h <;> cases h
    exact hk
  | exec p pre e reads =>
    simp only [OpOn.eval] at h
    split at h <;> cases h
    apply hk.trans
    simpa only [Op.state, stateOf_external] using
      (writes_unmapped (Op.state p reads args k) (e (Op.state p reads args k)).writes)

theorem UnmappedKept.of_steps {img : Image KernelData} {n t u} (h : StepsN img n t u) :
    UnmappedKept t.cursor.store u.cursor.store := by
  induction h with
  | zero => exact .refl _
  | succ step _ ih => exact (step_store (opsKeep_unmapped _ _) step (.refl _)).trans ih

end LinuxUserProofs.Musl
