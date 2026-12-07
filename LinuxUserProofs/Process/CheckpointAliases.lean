import LinuxUserProofs.Process.FileMmapPair

namespace LinuxUserProofs.EngineProjection
open LinuxUser

def PtePair (a b : AddressSpace) (p q : Nat) : Prop :=
  ∃ v : Nat, ∃ x y : AddressSpace.Page,
    a.pages[v]? = some x ∧ b.pages[v]? = some y ∧ x.backing = some p ∧ y.backing = some q

private def atIndex (size : Nat) (left right : Std.TreeMap Nat BackingStore.PageId) (p q : Nat) :=
  ∃ i < BackingStore.pageCount size, left[i]? = some p ∧ right[i]? = some q

def FileAliases (a b : AddressSpace) (size : Nat) (left right : Std.TreeMap Nat BackingStore.PageId) : Prop :=
  ∀ {p q i fp fq : Nat}, PtePair a b p q → i < BackingStore.pageCount size →
    left[i]? = some fp → right[i]? = some fq → (p = fp ↔ q = fq)

theorem FileAliases.of_disjoint {a b size left right}
    (j : ∀ {p q i fp : Nat}, PtePair a b p q → i < BackingStore.pageCount size → (left : Std.TreeMap Nat Nat)[i]? = some fp → p ≠ fp)
    (s : ∀ {p q i fq : Nat}, PtePair a b p q → i < BackingStore.pageCount size → (right : Std.TreeMap Nat Nat)[i]? = some fq → q ≠ fq) :
    FileAliases a b size left right := fun hit n jl sl => ⟨fun h => (j hit n jl h).elim,fun h => (s hit n sl h).elim⟩

private theorem pte_pair_maps {a b rho j s p q} (space : ChildSpace rho a b j s) (h : PtePair a b p q) :
    rho.maps p q := by
  obtain ⟨v,x,y,l,r,px,qy⟩ := h
  exact (space.backed v x y p q l r px qy).1

private theorem file_pair_maps {size left right rho j s p q}
    (file : FilePagesMatch rho size left right j s) (h : atIndex size left right p q) : rho.maps p q := by
  obtain ⟨i,n,l,r⟩ := h
  obtain ⟨p',q',l',r',m,_⟩ := file.populated i n
  cases Option.some.inj (l.symm.trans l')
  cases Option.some.inj (r.symm.trans r')
  exact m

theorem FileAliases.of_common {a b rho j s size left right} (space : ChildSpace rho a b j s)
    (file : FilePagesMatch rho size left right j s) : FileAliases a b size left right := by
  intro p q i fp fq h n jl sl
  have ptes := pte_pair_maps space h
  have pages := file_pair_maps file ⟨i,n,jl,sl⟩
  exact ⟨fun eq => rho.uniqueRight (eq ▸ ptes) pages,fun eq => rho.uniqueLeft (eq ▸ ptes) pages⟩

theorem ChildSpace.withFile {a b j s size left right spaceRen fileRen}
    (space : ChildSpace spaceRen a b j s) (file : FilePagesMatch fileRen size left right j s)
    (overlap : FileAliases a b size left right) :
    ∃ rho, ChildSpace rho a b j s ∧ FilePagesMatch rho size left right j s := by
  have cross {p q fp fq} (h : PtePair a b p q) (f : atIndex size left right fp fq) : p = fp ↔ q = fq := by
    obtain ⟨i,n,jl,sl⟩ := f
    exact overlap h n jl sl
  let rho : PageRenaming := {
    maps := fun p q => PtePair a b p q ∨ atIndex size left right p q
    uniqueRight := by
      rintro p q r (u|u) (v|v)
      · exact spaceRen.uniqueRight (pte_pair_maps space u) (pte_pair_maps space v)
      · exact (cross u v).mp rfl
      · exact ((cross v u).mp rfl).symm
      · exact fileRen.uniqueRight (file_pair_maps file u) (file_pair_maps file v)
    uniqueLeft := by
      rintro p q r (u|u) (v|v)
      · exact spaceRen.uniqueLeft (pte_pair_maps space u) (pte_pair_maps space v)
      · exact (cross u v).mpr rfl
      · exact ((cross v u).mpr rfl).symm
      · exact fileRen.uniqueLeft (file_pair_maps file u) (file_pair_maps file v) }
  refine ⟨rho,{space with backed := ?_},⟨?_⟩⟩
  · intro v x y p q l r px qy
    exact ⟨Or.inl ⟨v,x,y,l,r,px,qy⟩,(space.backed v x y p q l r px qy).2⟩
  · intro i n
    obtain ⟨p,q,l,r,_,bytes⟩ := file.populated i n
    exact ⟨p,q,l,r,Or.inr ⟨i,n,l,r⟩,bytes⟩

end LinuxUserProofs.EngineProjection
