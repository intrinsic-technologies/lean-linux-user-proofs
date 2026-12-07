import LinuxUser.BackingStore

open LinuxUser
open LinuxUser.BackingStore (pageSize PageBytes pageOf offsetOf erasePages)

namespace LinuxUserProofs.BackingStore

theorem PageBytes.get_set (bytes : PageBytes) (offset offset' : Fin pageSize) (value : UInt8) :
    (bytes.set offset value).get offset' = if offset = offset' then value else bytes.get offset' := by
  simp only [PageBytes.get, PageBytes.set, ByteArray.getElem_eq_getElem_data, ByteArray.data_set,
    Array.getElem_set, Fin.val_inj]

theorem PageBytes.get_zeros (offset : Fin pageSize) : PageBytes.zeros.get offset = 0 := by
  simp [PageBytes.get, PageBytes.zeros, ByteArray.getElem_eq_getElem_data]

theorem backingAddress_eq_iff (page offset page' offset' : Nat) :
    page * pageSize + offset = page' * pageSize + offset' ↔
      pageOf page offset = pageOf page' offset' ∧ offsetOf page offset = offsetOf page' offset' := by
  simp only [pageOf, offsetOf, Fin.ext_iff]
  constructor
  · intro same
    rw [same]
    exact ⟨rfl, rfl⟩
  · intro ⟨pages, offsets⟩
    rw [← Nat.div_add_mod (page * pageSize + offset) pageSize,
      ← Nat.div_add_mod (page' * pageSize + offset') pageSize, pages, offsets]

theorem read_allocate (store : BackingStore) (n page offset : Nat) :
    (store.allocate n).2.read page offset = store.read page offset := rfl

theorem read_write (store : BackingStore) (page offset page' offset' : Nat) (value : UInt8) :
    (store.write page offset value).read page' offset' =
      if page * pageSize + offset = page' * pageSize + offset' then value
      else store.read page' offset' := by
  unfold BackingStore.read BackingStore.write
  simp only [Std.TreeMap.getElem?_alter, Std.compare_eq_iff_eq, backingAddress_eq_iff]
  by_cases samePage : pageOf page offset = pageOf page' offset'
  · rw [samePage]
    cases store.pages[pageOf page' offset']? <;> simp [PageBytes.get_set, PageBytes.get_zeros]
  · simp [samePage]

end LinuxUserProofs.BackingStore
