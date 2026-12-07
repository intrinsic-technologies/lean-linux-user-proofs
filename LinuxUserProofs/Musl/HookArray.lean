import LinuxUserProofs.Musl.Program
import LinuxUserProofs.VM.CallCompose
import LinuxUserProofs.VM.PureCallBound

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM

def HookArraySegment : Prop :=
  ∀ {img : Image KernelData} {K : Knows} (L : Lifting img K) (tid : Tid)
    {α : Type} (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (acc : List α) (b : Nat) (backwards : Bool) (m₀ : KernelData) (first last : BitVec 64)
    (entries : List (BitVec 64)) (h : HookFootprint) (E : HookEffects)
    (setupCost cost : BitVec 64 → Nat) (writes : List Range)
    (I : List (BitVec 64) → Nat → Thread KernelData → Prop),
    let ordered := if backwards then entries.reverse else entries
    let At := fun rest z (t : Thread KernelData) => I rest z t ∧ KeptApart m₀ t.cursor.store writes
    (if backwards then FiniArrayAt img img.code m₀ first last entries h
      else InitArrayAt img img.code m₀ first last entries h) →
    (∀ a ∈ entries, ∀ g, img.fnAt a = some g → Satisfies img g (arrayFnSpec img.code h) →
      Satisfies img g (E.spec a img.code h) ∧
      PureCallBound img g (E.spec a img.code h) (fun _ => cost a)) →
    (∀ a ∈ entries, ∀ rest z t, At (a :: rest) z t →
      (ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body) ∧
      ∀ g, img.fnAt a = some g →
        ∃ n u args m frames, n ≤ setupCost a ∧ StepsN img n t u ∧
          E.observe m = z ∧ (E.spec a img.code h).pre (args, m) args m ∧
          Thread.enterFn img g args m frames = some u ∧
          ∀ o, (E.spec a img.code h).post (args, m) o →
            ∃ v, Thread.ret img frames o = .next v ∧ At rest (E.observe o.store) v) →
    ∀ z t, At ordered z t →
      (∀ v, At [] (ordered.foldl (fun st a => E.applyHook a st) z) v →
        CallsSegment L tid obs Q b acc v) →
      CallsSegment L tid obs Q ((ordered.map (fun a => setupCost a + cost a + 1)).sum + b) acc t

theorem hookArray_fnAt {img : Image KernelData} {backwards : Bool} {m₀ : KernelData}
    {first last : BitVec 64} {entries : List (BitVec 64)} {h : HookFootprint}
    (harr : if backwards then FiniArrayAt img img.code m₀ first last entries h
      else InitArrayAt img img.code m₀ first last entries h) :
    ∀ a ∈ entries, ∃ g, img.fnAt a = some g ∧ Satisfies img g (arrayFnSpec img.code h) := by
  have hinit : InitArrayAt img img.code m₀ first last entries h := by
    cases backwards
    · exact harr
    · exact harr
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact (hinit.2.2 i hi).2.2

private theorem mem_ordered {backwards : Bool} {entries : List (BitVec 64)} {a : BitVec 64}
    (ha : a ∈ (if backwards then entries.reverse else entries)) : a ∈ entries := by
  cases backwards
  · exact ha
  · exact List.mem_reverse.mp ha

private theorem segment_walk {img : Image KernelData} {K : Knows} {L : Lifting img K} {tid : Tid}
    {α : Type} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc : List α} {b : Nat} {h : HookFootprint} {E : HookEffects}
    {setupCost cost : BitVec 64 → Nat} {At : List (BitVec 64) → Nat → Thread KernelData → Prop}
    (S : List (BitVec 64) → Prop)
    (callee : ∀ a, S [a] → ∃ g, img.fnAt a = some g ∧ Satisfies img g (E.spec a img.code h) ∧
      PureCallBound img g (E.spec a img.code h) (fun _ => cost a))
    (prefix_ : ∀ a rest z t, S [a] → At (a :: rest) z t →
      (ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body) ∧
      ∀ g, img.fnAt a = some g →
        ∃ n u args m frames, n ≤ setupCost a ∧ StepsN img n t u ∧
          E.observe m = z ∧ (E.spec a img.code h).pre (args, m) args m ∧
          Thread.enterFn img g args m frames = some u ∧
          ∀ o, (E.spec a img.code h).post (args, m) o →
            ∃ v, Thread.ret img frames o = .next v ∧ At rest (E.observe o.store) v) :
    ∀ (l : List (BitVec 64)), (∀ a ∈ l, S [a]) → ∀ z t, At l z t →
      (∀ v, At [] (l.foldl (fun st a => E.applyHook a st) z) v →
        CallsSegment L tid obs Q b acc v) →
      CallsSegment L tid obs Q ((l.map (fun a => setupCost a + cost a + 1)).sum + b) acc t := by
  intro l
  induction l with
  | nil =>
    intro _ z t ht tail
    simpa using tail t ht
  | cons a rest ih =>
    intro hl z t ht tail
    have ha : S [a] := hl a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, S [x] := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨g, hg, sat, bound⟩ := callee a ha
    obtain ⟨locality, enter⟩ := prefix_ a rest z t ha ht
    obtain ⟨n, u, args, m, frames, hn, path, hobs, pre, he, ret⟩ := enter g hg
    have called := CallsInvariant.of_satisfies (L := L) (tid := tid) (obs := obs) (Q := Q)
      (acc := acc) (b := (rest.map (fun a => setupCost a + cost a + 1)).sum + b) sat bound pre he
      (fun o post => by
        obtain ⟨v, hv, hat⟩ := ret o post
        refine ⟨v, hv, ih hrest _ v hat ?_⟩
        rw [post.2, hobs]
        exact tail)
    refine (CallsInvariant.steps locality path called).mono ?_
    simp only [List.map_cons, List.sum_cons]
    omega

theorem hookArray_segment : HookArraySegment := by
  intro img K L tid α obs Q acc b backwards m₀ first last entries h E setupCost cost writes I
    ordered At harr callbacks prefix_ z t ht tail
  have fns := hookArray_fnAt harr
  exact segment_walk (fun l => ∀ a ∈ l, a ∈ entries)
    (fun a ha => by
      have hmem : a ∈ entries := ha a (List.mem_singleton_self a)
      obtain ⟨g, hg, sat⟩ := fns a hmem
      exact ⟨g, hg, callbacks a hmem g hg sat⟩)
    (fun a rest z t ha hat => prefix_ a (ha a (List.mem_singleton_self a)) rest z t hat)
    ordered
    (fun a ha x hx => by
      rw [List.mem_singleton.mp hx]
      exact mem_ordered ha)
    z t ht tail

theorem hookArray_reaches {img : Image KernelData} {backwards : Bool} {m₀ : KernelData}
    {first last : BitVec 64} {entries : List (BitVec 64)} {h : HookFootprint} {E : HookEffects}
    {At : List (BitVec 64) → Nat → Thread KernelData → Prop}
    (harr : if backwards then FiniArrayAt img img.code m₀ first last entries h
      else InitArrayAt img img.code m₀ first last entries h)
    (callbacks : ∀ a ∈ entries, ∀ g, img.fnAt a = some g →
      Satisfies img g (arrayFnSpec img.code h) → Satisfies img g (E.spec a img.code h))
    (prefix_ : ∀ a ∈ entries, ∀ rest z t, At (a :: rest) z t → ∀ g, img.fnAt a = some g →
      ∃ u args m frames, Thread.Reaches img t u ∧
        E.observe m = z ∧ (E.spec a img.code h).pre (args, m) args m ∧
        Thread.enterFn img g args m frames = some u ∧
        ∀ o, (E.spec a img.code h).post (args, m) o →
          ∃ v, Thread.ret img frames o = .next v ∧ At rest (E.observe o.store) v) :
    ∀ z t, At (if backwards then entries.reverse else entries) z t →
      ∃ v, Thread.Reaches img t v ∧
        At [] ((if backwards then entries.reverse else entries).foldl
          (fun st a => E.applyHook a st) z) v := by
  have fns := hookArray_fnAt harr
  suffices walk : ∀ l : List (BitVec 64), (∀ a ∈ l, a ∈ entries) → ∀ z t, At l z t →
      ∃ v, Thread.Reaches img t v ∧ At [] (l.foldl (fun st a => E.applyHook a st) z) v from
    walk _ (fun _ ha => mem_ordered ha)
  intro l
  induction l with
  | nil => exact fun _ z t ht => ⟨t, .refl t, ht⟩
  | cons a rest ih =>
    intro hl z t ht
    have ha : a ∈ entries := hl a (List.mem_cons_self ..)
    obtain ⟨g, hg, sat₀⟩ := fns a ha
    have sat := callbacks a ha g hg sat₀
    obtain ⟨u, args, m, frames, reach, hobs, pre, he, ret⟩ := prefix_ a ha rest z t ht g hg
    obtain ⟨o, post, u', w, he', run, hw⟩ := sat.under pre frames
    rw [he] at he'
    cases he'
    obtain ⟨v, hv, hat⟩ := ret o post
    rw [post.2, hobs] at hat
    obtain ⟨x, hx, hend⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ v hat
    refine ⟨x, (reach.trans run).trans (.step ?_ hx), hend⟩
    show w.blockStep img = .next v
    rw [hw, hv]

theorem hookArray_prefixBound {img : Image KernelData} {backwards : Bool} {m₀ : KernelData}
    {first last : BitVec 64} {entries : List (BitVec 64)} {h : HookFootprint} {E : HookEffects}
    {setupCost cost : BitVec 64 → Nat} {b : Nat}
    {At : List (BitVec 64) → Thread KernelData → Prop}
    (harr : if backwards then FiniArrayAt img img.code m₀ first last entries h
      else InitArrayAt img img.code m₀ first last entries h)
    (callbacks : ∀ a ∈ entries, ∀ g, img.fnAt a = some g →
      Satisfies img g (arrayFnSpec img.code h) →
      Satisfies img g (E.spec a img.code h) ∧
      PureCallBound img g (E.spec a img.code h) (fun _ => cost a))
    (prefix_ : ∀ a ∈ entries, ∀ rest t, At (a :: rest) t → ∀ g, img.fnAt a = some g →
      ∃ n u args m frames, n ≤ setupCost a ∧ StepsN img n t u ∧
        (E.spec a img.code h).pre (args, m) args m ∧
        Thread.enterFn img g args m frames = some u ∧
        ∀ o, (E.spec a img.code h).post (args, m) o → ∀ v, Thread.ret img frames o = .next v →
          At rest v)
    (tail : ∀ v, At [] v → PrefixBound img v b) :
    ∀ t, At (if backwards then entries.reverse else entries) t →
      PrefixBound img t
        (((if backwards then entries.reverse else entries).map
          (fun a => setupCost a + cost a + 1)).sum + b) := by
  have fns := hookArray_fnAt harr
  suffices walk : ∀ l : List (BitVec 64), (∀ a ∈ l, a ∈ entries) → ∀ t, At l t →
      PrefixBound img t ((l.map (fun a => setupCost a + cost a + 1)).sum + b) from
    walk _ (fun _ ha => by
      cases backwards
      · exact ha
      · exact List.mem_reverse.mp ha)
  intro l
  induction l with
  | nil => exact fun _ t ht => by simpa using tail t ht
  | cons a rest ih =>
    intro hl t ht
    have ha : a ∈ entries := hl a (List.mem_cons_self ..)
    obtain ⟨g, hg, sat₀⟩ := fns a ha
    obtain ⟨sat, bound⟩ := callbacks a ha g hg sat₀
    obtain ⟨n, u, args, m, frames, hn, path, pre, he, ret⟩ := prefix_ a ha rest t ht g hg
    have called := PureCallBound.call sat bound pre he fun o post v hv =>
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) v (ret o post v hv)
    refine (PrefixBound.of_steps path called).mono ?_
    simp only [List.map_cons, List.sum_cons]
    omega

end LinuxUserProofs.Musl
