import LinuxUserProofs.Memory.Location
import LinuxUser.Memory.UserCopy

namespace LinuxUserProofs.VM

open LinuxUser

def NoFilePages (space : AddressSpace) (address length : Nat) : Prop :=
  ∀ page, address / BackingStore.pageSize ≤ page →
    page ≤ (address + length - 1) / BackingStore.pageSize →
    ∀ m, space.mapping? page = some m → m.showsFile = false

theorem NoFilePages.sub {space : AddressSpace} {address length a l : Nat}
    (h : NoFilePages space address length) (h1 : address ≤ a) (h2 : a + l ≤ address + length) :
    NoFilePages space a l := by
  intro page hlo hhi m hm
  exact h page (Nat.le_trans (Nat.div_le_div_right h1) hlo)
    (Nat.le_trans hhi (Nat.div_le_div_right (by omega))) m hm

theorem copyFilePage_none {s : KernelData} {id : AddressSpaceId} {space : AddressSpace}
    {page : Nat} (hspace : s.space? id = some space)
    (h : ∀ m, space.mapping? page = some m → m.showsFile = false) :
    s.copyFilePage id page = none := by
  unfold KernelData.copyFilePage AddressSpace.copyFilePage
  cases hm : space.mapping? page with
  | none => simp [hspace, hm]
  | some m =>
    have hs := h m hm
    simp only [AddressSpace.Mapping.showsFile] at hs
    simp only [hspace, hm, Option.bind_eq_bind, Option.bind_some]
    split <;> simp_all

theorem copyFilePages_go_self {s : KernelData} {id : AddressSpaceId} {space : AddressSpace}
    (hspace : s.space? id = some space) : ∀ (pages page : Nat),
    (∀ p, page ≤ p → p < page + pages → ∀ m, space.mapping? p = some m → m.showsFile = false) →
    KernelData.copyFilePages.go id s page pages = s
  | 0, page, _ => by simp [KernelData.copyFilePages.go]
  | pages + 1, page, h => by
    have hnone := copyFilePage_none (page := page) hspace (h page (Nat.le_refl _) (by omega))
    have ih := copyFilePages_go_self hspace pages (page + 1)
      (fun p hp1 hp2 => h p (by omega) (by omega))
    simp only [KernelData.copyFilePages.go, hnone, Option.getD_none, ih]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl

theorem copyToUser_of_noFile {s : KernelData} {task : Task} {space : AddressSpace}
    {address : Nat} {bytes : List UInt8} (htask : s.currentTask? = some task)
    (hspace : s.space? task.space = some space) (h : NoFilePages space address bytes.length) :
    s.copyToUser address bytes =
      (space.writeBytes s.backing address bytes).map fun b => { s with backing := b } := by
  have hcopy : s.copyFilePages task.space address bytes.length = s := by
    have hps : KernelData.pageSize = BackingStore.pageSize := rfl
    unfold KernelData.copyFilePages
    split
    · rfl
    · exact copyFilePages_go_self hspace _ _ (fun p hp1 hp2 m hm => h p (by rw [← hps]; exact hp1)
        (by
          simp only [hps, BackingStore.pagesSpanned] at hp1 hp2
          have := Nat.div_le_div_right (c := BackingStore.pageSize)
            (show address ≤ address + bytes.length - 1 by omega)
          omega) m hm)
  have hcur : s.currentSpace? = some space := by
    simp [KernelData.currentSpace?, htask, hspace]
  simp only [KernelData.copyToUser, htask, hcopy, hcur, Option.bind_eq_bind, Option.bind_some]
  cases space.writeBytes s.backing address bytes <;> rfl


theorem NoFilePages.showsFileIn {sp : AddressSpace} {p n}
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

theorem writeBytes_nextPage {space : AddressSpace} {backing written : BackingStore} {a : Nat}
    {bytes : List UInt8} (store : space.writeBytes backing a bytes = some written) :
    written.nextPage = backing.nextPage := by
  have one (b : BackingStore) (addr : Nat) (v : UInt8) :
      (space.writeByte b addr v).nextPage = b.nextPage := by
    unfold AddressSpace.writeByte
    split <;> rfl
  have many (xs : List (UInt8 × Nat)) (b : BackingStore) :
      (xs.foldl (fun acc e => space.writeByte acc (a + e.2) e.1) b).nextPage = b.nextPage := by
    induction xs generalizing b with
    | nil => rfl
    | cons e xs ih => exact (ih _).trans (one b (a + e.2) e.1)
  unfold AddressSpace.writeBytes at store
  simp only [Option.bind_eq_bind, guard] at store
  split at store
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at store
    subst written
    exact many bytes.zipIdx backing
  · simp [failure] at store

end LinuxUserProofs.VM
