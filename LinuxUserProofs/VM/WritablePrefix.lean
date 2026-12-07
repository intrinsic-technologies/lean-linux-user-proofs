import LinuxUserProofs.VM.UserCopy

namespace LinuxUserProofs.VM

open LinuxUser

theorem noFile_showsFileIn {sp : AddressSpace} {p n}
    (noFile : NoFilePages sp p n) : sp.showsFileIn p n = false := by
  by_cases zero : n = 0
  · subst n; rfl
  have scan (count page : Nat)
      (lo : p / BackingStore.pageSize ≤ page)
      (hi : page + count ≤ (p+n-1) / BackingStore.pageSize + 1) :
      AddressSpace.showsFileIn.go sp page count = false := by
    induction count generalizing page with
    | zero => rfl
    | succ count ih =>
      have hmap : (sp.mapping? page).any (·.showsFile) = false := by
        cases hm : sp.mapping? page with
        | none => rfl
        | some m => exact noFile page lo (by omega) m hm
      rw [AddressSpace.showsFileIn.go, hmap, Bool.false_or, ih (page+1) (by omega) (by omega)]
  have endPage := Nat.div_le_div_right (c := BackingStore.pageSize) (show p ≤ p+n-1 by omega)
  simp only [AddressSpace.showsFileIn, scan (BackingStore.pagesSpanned p n) _ (Nat.le_refl _)
    (by unfold BackingStore.pagesSpanned; omega), Bool.and_false]

def WritablePrefixAllocated (k : KernelData) (address length : Nat) : Prop :=
  ∀ space, k.currentSpace? = some space → ∀ m, m ≤ length →
    m ≤ (space.readPrefix k.backing .write address length).bytes.length →
    space.accessiblePrefix k.backing .write address m = m

theorem WritablePrefixAllocated.of_space {k k' : KernelData} {address length : Nat}
    (h : WritablePrefixAllocated k address length) (space : k'.currentSpace? = k.currentSpace?)
    (backing : k'.backing = k.backing) : WritablePrefixAllocated k' address length := by
  intro sp found
  rw [backing]
  exact h sp (space.symm.trans found)

theorem writeBytes_isSome_of_writable {k : KernelData} {space : AddressSpace}
    {address length : Nat} {bytes : List UInt8} (hspace : k.currentSpace? = some space)
    (allocated : WritablePrefixAllocated k address length) (noFile : NoFilePages space address length)
    (hlength : bytes.length ≤ length)
    (hprefix : bytes.length ≤ (space.readPrefix k.backing .write address length).bytes.length) :
    (space.writeBytes k.backing address bytes).isSome = true := by
  have full := allocated space hspace bytes.length hlength hprefix
  have shows := noFile_showsFileIn (noFile.sub (a := address) (l := bytes.length) (Nat.le_refl _)
    (by omega))
  simp [AddressSpace.writeBytes, full, shows, guard]

end LinuxUserProofs.VM
