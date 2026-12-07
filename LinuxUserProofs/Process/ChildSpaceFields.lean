import LinuxUserProofs.Process.ChildSpace
import LinuxUserProofs.Memory.Location

namespace LinuxUserProofs.EngineProjection

open LinuxUser

theorem ChildSpace.rebackVirtual {rho a b real stand} (h : ChildSpace rho a b real stand)
    (valid : a.valid = true) (next : BackingStore)
    (unchanged : ∀ x, Memory.byte a next x = Memory.byte a real x) : ChildSpace rho a b next stand := by
  apply h.reback
  intro v p pa atPage backed off
  have covered := (Bool.and_eq_true_iff.mp valid).2
  have member : (v, p) ∈ a.pages.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atPage
  obtain ⟨⟨start, region⟩, inside, _⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp covered _ member)
  let addr := v * BackingStore.pageSize + off.val
  have div : addr / BackingStore.pageSize = v :=
    LinuxUserProofs.Memory.pageOf_eq_of_lt _ _ off.isLt
  have mod : addr % BackingStore.pageSize = off.val :=
    LinuxUserProofs.Memory.val_offsetOf_of_lt _ _ off.isLt
  have mapped : a.mappingAt? addr = some (region.mapping (v - start) p) := by
    simp only [AddressSpace.mappingAt?, div, AddressSpace.mapping?, Std.TreeMap.get?_eq_getElem?,
      atPage, inside, Option.bind_eq_bind, Option.bind_some]
    rfl
  have loc := Memory.location_of_mapping a addr _ pa mapped (show _ from backed)
  simpa only [Memory.byte, loc, mod] using unchanged addr

end LinuxUserProofs.EngineProjection
