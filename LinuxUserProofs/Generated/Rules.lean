import LinuxUserProofs.Generated.Basic

namespace LinuxUserProofs.Generated

open X86 X86.Runtime

variable {σ ε α β : Type} {E : σ → σ → Prop}

abbrev M (ε σ α : Type) := SpecM ε (X86.State σ) α
abbrev PM (ε σ α : Type) := PartialSpecM ε (X86.State σ) α

theorem run_bind (x : M ε σ α) (k : α → M ε σ β) (a : X86.State σ) :
    (x >>= k) a = match x a with
      | (.ok v, a') => k v a'
      | (.error e, a') => (.error e, a') := by
  show (do let r ← (x : StateM (X86.State σ) _); ExceptT.bindCont k r : StateM (X86.State σ) _) a = _
  rcases h : x a with ⟨r, a'⟩
  cases r <;> simp [bind, StateT.bind, h, ExceptT.bindCont, pure, StateT.pure]

theorem prun_bind (x : PM ε σ α) (k : α → PM ε σ β) (a : X86.State σ) :
    (x >>= k) a = (x a).bind fun p => match p with
      | (.ok v, a') => k v a'
      | (.error e, a') => some (.error e, a') := by
  show (do let r ← (x : StateT (X86.State σ) Option _); ExceptT.bindCont k r : StateT (X86.State σ) Option _) a = _
  rcases h : x a with _ | ⟨r, a'⟩
  · simp [bind, StateT.bind, h]
  · cases r <;> simp [bind, StateT.bind, h, ExceptT.bindCont, pure, StateT.pure]

theorem run_try (x : M ε σ α) (h : Error ε → M ε σ α) (c : X86.State σ) :
    (tryCatch x h : M ε σ α) c = match x c with
      | (.ok v, c') => (.ok v, c')
      | (.error e, c') => h e c' := by
  show (ExceptT.tryCatch x h) c = _
  simp only [ExceptT.tryCatch, ExceptT.mk]
  rcases hx : x c with ⟨r, c'⟩
  cases r <;> simp [bind, StateT.bind, hx, pure, StateT.pure]

theorem prun_try (x : PM ε σ α) (h : Error ε → PM ε σ α) (c : X86.State σ) :
    (tryCatch x h : PM ε σ α) c = (x c).bind fun p => match p with
      | (.ok v, c') => some (.ok v, c')
      | (.error e, c') => h e c' := by
  show (ExceptT.tryCatch x h) c = _
  simp only [ExceptT.tryCatch, ExceptT.mk]
  rcases hx : x c with _ | ⟨r, c'⟩
  · simp [bind, StateT.bind, hx]
  · cases r <;> simp [bind, StateT.bind, hx, pure, StateT.pure]

theorem run_adapt {ε' : Type} (f : Error ε → Error ε') (x : M ε σ α) (c : X86.State σ) :
    (ExceptT.adapt f x : M ε' σ α) c = ((x c).1.mapError f, (x c).2) := by
  show (ExceptT.mk (Except.mapError f <$> (x : StateM (X86.State σ) _))) c = _
  simp only [ExceptT.mk]
  rcases hx : x c with ⟨r, c'⟩
  simp [Functor.map, StateT.map, hx]

def Flags.needb (r r2 t : Flags) : Bool :=
  (!r2.nip || t.nip || r.nip) && (!r2.cr2 || t.cr2 || r.cr2) && (!r2.user || (r.user && !t.user))

theorem Flags.need {r r2 t : Flags} (h : Flags.needb r r2 t = true) {F : Flags}
    (hr : Flags.le r F) : Flags.le r2 (F.union t) := by
  obtain ⟨a, b, c⟩ := r
  obtain ⟨d, e, f⟩ := r2
  obtain ⟨g, h', i⟩ := t
  obtain ⟨j, k, l⟩ := F
  obtain ⟨h1, h2, h3⟩ := hr
  simp only [needb, Flags.union, Flags.le, Bool.and_eq_true] at *
  obtain ⟨⟨h4, h5⟩, h6⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · revert a d g j h1 h4; decide
  · revert b e h' k h2 h5; decide
  · revert c f i l h3 h6; decide

theorem Flags.leb_cr2 (c : Bool) : Flags.leb ⟨false, c, false⟩ ⟨false, true, false⟩ = true := by
  cases c <;> rfl

theorem Flags.err_mono (F t : Flags) : Flags.le F.err (F.union t).err := by
  obtain ⟨a, b, c⟩ := F
  obtain ⟨d, e, f⟩ := t
  simp only [Flags.le, Flags.err, Flags.union]
  refine ⟨?_, ?_, fun h => (nomatch h)⟩
  · revert a d; decide
  · revert b e; decide

theorem Flags.err_err (F : Flags) : F.err.err = F.err := rfl

theorem okF_none {ε α : Type} (r : Except ε α) (F : Flags) :
    Flags.le (okF r (F.union Flags.none) F.err) F := by
  cases r
  · exact Flags.err_le F
  · rw [Flags.union_none]; exact Flags.le_refl F

theorem SRel.weaken {r r' t t' : Flags} {x : M ε σ α} (h : SRel E r t x)
    (hr : Flags.leb r r' = true) (ht : Flags.weakerb t' t = true) : SRel E r' t' x := by
  intro F a b le rel
  obtain ⟨eq, post⟩ := h F a b (Flags.le_trans (Flags.le_of_leb hr) le) rel
  exact ⟨eq, post.mono (okF_le _ (Flags.union_mono (Flags.le_refl F) ht) (Flags.le_refl _))⟩

theorem const_rel2 {x : M ε σ α} (h : ∀ a b, x a = ((x b).1, a)) :
    SRel E Flags.none Flags.none x := by
  intro F a b _ rel
  rw [h a b, h b b]
  exact ⟨rfl, rel.mono (okF_none _ F)⟩

theorem err_rel {x : M ε σ α} (t : Flags) (e : Error ε) (h : ∀ a, x a = (.error e, a)) :
    SRel E Flags.none t x := by
  intro F a b _ rel
  rw [h a, h b]
  exact ⟨rfl, rel.mono (Flags.err_le F)⟩

theorem perr_rel {x : PM ε σ α} (t : Flags) (e : Error ε) (h : ∀ a, x a = some (.error e, a)) :
    PRel E Flags.none t x := by
  intro F a b _ rel
  rw [h a, h b]
  exact ⟨rfl, rel.mono (Flags.err_le F)⟩

theorem ndrec_rel {γ : Sort _} {u v : γ} (h : u = v) {r t : Flags} {x : M ε σ α}
    (hx : SRel E r t x) : SRel E r t (@Eq.ndrec γ u (fun _ => M ε σ α) x v h) := by
  cases h; exact hx

theorem bind_rel {r1 r2 r t1 t2 : Flags} {x : M ε σ α} {k : α → M ε σ β}
    (hx : SRel E r1 t1 x) (hk : ∀ v, SRel E r2 t2 (k v))
    (h1 : Flags.leb r1 r = true) (h2 : Flags.needb r r2 t1 = true) :
    SRel E r (t1.seq t2) (x >>= k) := by
  intro F a b le rel
  obtain ⟨eq, post⟩ := hx F a b (Flags.le_trans (Flags.le_of_leb h1) le) rel
  rw [run_bind, run_bind]
  rcases ha : x a with ⟨ra, a'⟩
  rcases hb : x b with ⟨rb, b'⟩
  rw [ha, hb] at eq post
  simp only at eq post
  subst eq
  cases ra with
  | error e => exact ⟨rfl, post⟩
  | ok v =>
    simp only
    obtain ⟨eq', post'⟩ := hk v (F.union t1) a' b' (Flags.need h2 le) post
    refine ⟨eq', post'.mono (okF_le _ ?_ (Flags.err_mono F t1))⟩
    rw [Flags.union_seq]
    exact Flags.le_refl _

def Flags.tryJoin (s t : Flags) : Flags := ⟨s.nip && t.nip, s.cr2 && t.cr2, true⟩

theorem Flags.tryJoin_left (s t : Flags) : Flags.weakerb (s.tryJoin t) s = true := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨d, e, f⟩ := t; revert a b c d e f; decide

theorem Flags.tryJoin_right (F s t : Flags) : Flags.le (F.union (s.tryJoin t)) (F.err.union t) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := s; obtain ⟨g, h, i⟩ := t
  simp only [Flags.le, Flags.union, Flags.err, Flags.tryJoin]
  refine ⟨?_, ?_, ?_⟩
  · revert a d g; decide
  · revert b e h; decide
  · revert c f i; decide

theorem tryCatch_rel {r1 r2 t1 t2 : Flags} {x : M ε σ α}
    {h : Error ε → M ε σ α} (hx : SRel E r1 t1 x)
    (hh : ∀ e, SRel E r2 t2 (h e)) (h1 : Flags.leb r2 r1.err = true) :
    SRel E r1 (t1.tryJoin t2) (tryCatch x h) := by
  intro F a b le rel
  obtain ⟨eq, post⟩ := hx F a b le rel
  rw [run_try, run_try]
  rcases ha : x a with ⟨ra, a'⟩
  rcases hb : x b with ⟨rb, b'⟩
  rw [ha, hb] at eq post
  simp only at eq post
  subst eq
  have lerr : Flags.le r1.err F.err :=
    ⟨fun h => le.1 h, fun h => le.2.1 h, fun h => (nomatch h)⟩
  cases ra with
  | ok v =>
    exact ⟨rfl, post.mono (Flags.union_mono (Flags.le_refl F) (Flags.tryJoin_left t1 t2))⟩
  | error e =>
    simp only
    obtain ⟨eq', post'⟩ := hh e F.err a' b' (Flags.le_trans (Flags.le_of_leb h1) lerr) post
    exact ⟨eq', post'.mono (okF_le _ (Flags.tryJoin_right F t1 t2) ⟨id, id, id⟩)⟩

theorem get_bind {r t : Flags} {k : X86.State σ → M ε σ β}
    (h1 : ∀ a, k a = k (merge (norm a) a.external))
    (h2 : ∀ p e1 e2, k (merge p e1) = k (merge (σ := σ) p e2))
    (hk : ∀ a, SRel E r t (k a)) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have same : k a = k b := by
    rw [h1 a, h1 b, rel.view, h2]
  have run : ∀ c, ((get : M ε σ (X86.State σ)) >>= k) c = k c c := fun c => by rw [run_bind]; rfl
  rw [run a, run b, same]
  exact hk b F a b le rel

theorem get_bind_nip {r t : Flags} {k : X86.State σ → M ε σ β}
    (h1 : ∀ a, k a = k (mergeN (norm a) a.Next_IP a.external))
    (h2 : ∀ p n e1 e2, k (mergeN p n e1) = k (mergeN (σ := σ) p n e2))
    (hr : r.nip = true)
    (hk : ∀ a, SRel E r t (k a)) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have same : k a = k b := by
    rw [h1 a, h1 b, rel.view, rel.nip (le.1 hr), h2]
  have run : ∀ c, ((get : M ε σ (X86.State σ)) >>= k) c = k c c := fun c => by rw [run_bind]; rfl
  rw [run a, run b, same]
  exact hk b F a b le rel

theorem get_bind_cr2 {r t : Flags} {k : X86.State σ → M ε σ β}
    (h1 : ∀ a, k a = k (mergeC (norm a) a.CR2 a.external))
    (h2 : ∀ p c e1 e2, k (mergeC p c e1) = k (mergeC (σ := σ) p c e2))
    (hr : r.cr2 = true)
    (hk : ∀ a, SRel E r t (k a)) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have same : k a = k b := by
    rw [h1 a, h1 b, rel.view, rel.cr2 (le.2.1 hr), h2]
  have run : ∀ c, ((get : M ε σ (X86.State σ)) >>= k) c = k c c := fun c => by rw [run_bind]; rfl
  rw [run a, run b, same]
  exact hk b F a b le rel

theorem get_bind_nc {r t : Flags} {k : X86.State σ → M ε σ β}
    (h1 : ∀ a, k a = k (mergeNC (norm a) a.Next_IP a.CR2 a.external))
    (h2 : ∀ p n c e1 e2, k (mergeNC p n c e1) = k (mergeNC (σ := σ) p n c e2))
    (hn : r.nip = true) (hc : r.cr2 = true)
    (hk : ∀ a, SRel E r t (k a)) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have same : k a = k b := by
    rw [h1 a, h1 b, rel.view, rel.nip (le.1 hn), rel.cr2 (le.2.1 hc), h2]
  have run : ∀ c, ((get : M ε σ (X86.State σ)) >>= k) c = k c c := fun c => by rw [run_bind]; rfl
  rw [run a, run b, same]
  exact hk b F a b le rel

theorem get_bind_user {r t : Flags} {k k' : X86.State σ → M ε σ β}
    (hk : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event → k a = k' a) (hr : r.user = true)
    (h : SRel E r t ((get : M ε σ (X86.State σ)) >>= k')) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have run : ∀ (k : X86.State σ → M ε σ β) c, ((get : M ε σ (X86.State σ)) >>= k) c = k c c :=
    fun k c => by rw [run_bind]; rfl
  have ua := rel.user (le.2.2 hr)
  have same : norm a = norm b := rel.view
  have ub : b.CPL = 3 ∧ b.Current_Event = .No_Event := by
    have h1 : a.CPL = b.CPL := congrArg (fun p : X86.State Unit => p.CPL) same
    have h2 : a.Current_Event = b.Current_Event := congrArg (fun p : X86.State Unit => p.Current_Event) same
    exact ⟨h1 ▸ ua.1, h2 ▸ ua.2⟩
  have := h F a b le rel
  rw [run, run] at this ⊢
  rw [hk a ua.1 ua.2, hk b ub.1 ub.2]
  exact this

theorem pget_bind_user {r t : Flags} {k k' : X86.State σ → PM ε σ β}
    (hk : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event → k a = k' a) (hr : r.user = true)
    (h : PRel E r t ((get : PM ε σ (X86.State σ)) >>= k')) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have run : ∀ (k : X86.State σ → PM ε σ β) c, ((get : PM ε σ (X86.State σ)) >>= k) c = k c c :=
    fun k c => by rw [prun_bind]; rfl
  have ua := rel.user (le.2.2 hr)
  have same : norm a = norm b := rel.view
  have ub : b.CPL = 3 ∧ b.Current_Event = .No_Event := by
    have h1 : a.CPL = b.CPL := congrArg (fun p : X86.State Unit => p.CPL) same
    have h2 : a.Current_Event = b.Current_Event := congrArg (fun p : X86.State Unit => p.Current_Event) same
    exact ⟨h1 ▸ ua.1, h2 ▸ ua.2⟩
  have := h F a b le rel
  rw [run, run] at this ⊢
  rw [hk a ua.1 ua.2, hk b ub.1 ub.2]
  exact this

def Keeps (f : X86.State σ → X86.State σ) (g : X86.State σ → BitVec 64) : Prop := ∀ a, g (f a) = g a

def Writes (f : X86.State σ → X86.State σ) (g : X86.State σ → BitVec 64) : Prop :=
  (∀ a, g (f a) = g (f (merge (norm a) a.external))) ∧ ∀ p e1 e2, g (f (merge p e1)) = g (f (merge (σ := σ) p e2))

def Mode (b : Bool) (f : X86.State σ → X86.State σ) (g : X86.State σ → BitVec 64) : Prop :=
  if b then Writes f g else Keeps f g

theorem Mode.keep {f : X86.State σ → X86.State σ} {g : X86.State σ → BitVec 64}
    (h : ∀ a, g (f a) = g a) : Mode false f g := h

theorem Mode.write {f : X86.State σ → X86.State σ} {g : X86.State σ → BitVec 64}
    (h1 : ∀ a, g (f a) = g (f (merge (norm a) a.external)))
    (h2 : ∀ p e1 e2, g (f (merge p e1)) = g (f (merge (σ := σ) p e2))) : Mode true f g := ⟨h1, h2⟩

def CPLMode (b : Bool) (f : X86.State σ → X86.State σ) : Prop :=
  if b then True else ∀ a, a.CPL = 3 → a.Current_Event = .No_Event →
    (f a).CPL = 3 ∧ (f a).Current_Event = .No_Event

theorem CPLMode.keep {f : X86.State σ → X86.State σ}
    (h : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event → (f a).CPL = 3 ∧ (f a).Current_Event = .No_Event) :
    CPLMode false f := h

theorem CPLMode.change {f : X86.State σ → X86.State σ} : CPLMode true f := trivial

def CEMode (f : X86.State σ → X86.State σ) : Prop :=
  ∀ a b : X86.State σ, norm a = norm b →
    (a.Concurrent_Exception.valid = true → a.Concurrent_Exception.vector = b.Concurrent_Exception.vector) →
    (f a).Concurrent_Exception.valid = true → (f a).Concurrent_Exception.vector = (f b).Concurrent_Exception.vector

theorem CEMode.keep {f : X86.State σ → X86.State σ}
    (h : ∀ a, (f a).Concurrent_Exception = a.Concurrent_Exception) : CEMode f := by
  intro a b _ ce v
  rw [h a] at v
  rw [h a, h b]
  exact ce v

theorem CEMode.vec {f : X86.State σ → X86.State σ}
    (h1 : ∀ a, (f a).Concurrent_Exception.vector = (f (merge (norm a) a.external)).Concurrent_Exception.vector)
    (h2 : ∀ p e1 e2, (f (merge p e1)).Concurrent_Exception.vector =
      (f (merge (σ := σ) p e2)).Concurrent_Exception.vector) : CEMode f := by
  intro a b equalView _ _
  rw [h1 a, h1 b, equalView, h2]

theorem CEMode.invalid {f : X86.State σ → X86.State σ}
    (h : ∀ a, (f a).Concurrent_Exception.valid = false) : CEMode f := by
  intro a _ _ _ v
  rw [h a] at v
  cases v

def deliverReq (event : X86.Helpers.Vectored_Event_Type) (vector : Int) : Flags :=
  ⟨false, match event with
    | .Hardware_Exception | .Software_Exception_INT3_Or_INTO => decide (vector = X86.Helpers.PF_Exception)
    | _ => false, false⟩

def unimplSet (continueWithStep : Bool) : Flags :=
  if continueWithStep then Flags.none else ⟨true, true, false⟩

theorem modify_rel {f : X86.State σ → X86.State σ} (wn wc wu : Bool)
    (hv : ∀ a, norm (f a) = norm (f (merge (norm a) a.external)))
    (hv2 : ∀ p e1 e2, norm (f (merge p e1)) = norm (f (merge (σ := σ) p e2)))
    (he : ∀ a, (f a).external = a.external)
    (hn : Mode wn f X86.State.Next_IP) (hc : Mode wc f X86.State.CR2) (hce : CEMode f)
    (hu : CPLMode wu f) :
    SRel E Flags.none ⟨wn, wc, wu⟩ (modify f : M ε σ PUnit) := by
  intro F a b _ rel
  have run : ∀ c, (modify f : M ε σ PUnit) c = (.ok ⟨⟩, f c) := fun c => rfl
  rw [run a, run b]
  refine ⟨rfl, ?_⟩
  simp only [okF]
  refine ⟨?_, ?_, ?_, ?_, hce a b rel.view rel.ce, ?_⟩
  · rw [hv a, hv b, rel.view, hv2]
  · rw [he, he]; exact rel.ext
  · intro n
    cases wn
    · have k : Keeps f X86.State.Next_IP := hn
      rw [k a, k b]
      exact rel.nip (by simpa [Flags.union] using n)
    · have w : Writes f X86.State.Next_IP := hn
      rw [w.1 a, w.1 b, rel.view, w.2]
  · intro c
    cases wc
    · have k : Keeps f X86.State.CR2 := hc
      rw [k a, k b]
      exact rel.cr2 (by simpa [Flags.union] using c)
    · have w : Writes f X86.State.CR2 := hc
      rw [w.1 a, w.1 b, rel.view, w.2]
  · intro u
    cases wu
    · have k : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event →
          (f a).CPL = 3 ∧ (f a).Current_Event = .No_Event := hu
      have h := rel.user (by simpa [Flags.union] using u)
      exact k a h.1 h.2
    · simp [Flags.union] at u

theorem ite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x y : M ε σ α}
    (hx : SRel E r t x) (hy : SRel E r t y) : SRel E r t (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem dite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x : c → M ε σ α}
    {y : ¬ c → M ε σ α} (hx : ∀ h, SRel E r t (x h)) (hy : ∀ h, SRel E r t (y h)) :
    SRel E r t (dite c x y) := by
  split
  · exact hx _
  · exact hy _

theorem adapt_rel {ε' : Type} {r t : Flags} {x : M ε σ α} (f : Error ε → Error ε')
    (hx : SRel E r t x) : SRel E r t (ExceptT.adapt f x : M ε' σ α) := by
  intro F a b le rel
  obtain ⟨eq, post⟩ := hx F a b le rel
  rw [run_adapt, run_adapt, eq]
  refine ⟨rfl, ?_⟩
  rw [← eq]
  cases h : (x a).1 <;> rw [h] at post <;> exact post

theorem PRel.weaken {r r' t t' : Flags} {x : PM ε σ α} (h : PRel E r t x)
    (hr : Flags.leb r r' = true) (ht : Flags.weakerb t' t = true) : PRel E r' t' x := by
  intro F a b le rel
  exact (h F a b (Flags.le_trans (Flags.le_of_leb hr) le) rel).mono
    (Flags.union_mono (Flags.le_refl F) ht) (Flags.le_refl _)

theorem pconst_rel2 {x : PM ε σ α} (h : ∀ a b, x a = (x b).map (fun p => (p.1, a))) :
    PRel E Flags.none Flags.none x := by
  intro F a b _ rel
  rw [h a b, h b b]
  rcases x b with _ | ⟨r, c⟩
  · trivial
  · exact ⟨rfl, rel.mono (okF_none _ F)⟩

theorem pconst_rel3 {x : PM ε σ α} (o : Option (Except (Error ε) α))
    (h : ∀ a, x a = o.map (fun r => (r, a))) : PRel E Flags.none Flags.none x := by
  intro F a b _ rel
  rw [h a, h b]
  rcases o with _ | r
  · trivial
  · exact ⟨rfl, rel.mono (okF_none _ F)⟩

theorem pndrec_rel {γ : Sort _} {u v : γ} (h : u = v) {r t : Flags} {x : PM ε σ α}
    (hx : PRel E r t x) : PRel E r t (@Eq.ndrec γ u (fun _ => PM ε σ α) x v h) := by
  cases h; exact hx

theorem liftTotal_rel {r t : Flags} {x : M ε σ α} (hx : SRel E r t x) :
    PRel E r t (liftTotal x) := by
  intro F a b le rel
  exact hx F a b le rel

theorem pbind_rel {r1 r2 r t1 t2 : Flags} {x : PM ε σ α} {k : α → PM ε σ β}
    (hx : PRel E r1 t1 x) (hk : ∀ v, PRel E r2 t2 (k v))
    (h1 : Flags.leb r1 r = true) (h2 : Flags.needb r r2 t1 = true) :
    PRel E r (t1.seq t2) (x >>= k) := by
  intro F a b le rel
  have out := hx F a b (Flags.le_trans (Flags.le_of_leb h1) le) rel
  rw [prun_bind, prun_bind]
  rcases ha : x a with _ | ⟨ra, a'⟩ <;> rcases hb : x b with _ | ⟨rb, b'⟩ <;> rw [ha, hb] at out
  · trivial
  · exact out.elim
  · exact out.elim
  obtain ⟨eq, post⟩ := out
  simp only at eq post
  subst eq
  cases ra with
  | error e => exact ⟨rfl, post⟩
  | ok v =>
    simp only [Option.bind]
    have := hk v (F.union t1) a' b' (Flags.need h2 le) post
    refine this.mono ?_ (Flags.err_mono F t1)
    rw [Flags.union_seq]
    exact Flags.le_refl _

theorem ptryCatch_rel {r1 r2 t1 t2 : Flags} {x : PM ε σ α}
    {h : Error ε → PM ε σ α} (hx : PRel E r1 t1 x)
    (hh : ∀ e, PRel E r2 t2 (h e)) (h1 : Flags.leb r2 r1.err = true) :
    PRel E r1 (t1.tryJoin t2) (tryCatch x h) := by
  intro F a b le rel
  have out := hx F a b le rel
  rw [prun_try, prun_try]
  rcases ha : x a with _ | ⟨ra, a'⟩ <;> rcases hb : x b with _ | ⟨rb, b'⟩ <;> rw [ha, hb] at out
  · trivial
  · exact out.elim
  · exact out.elim
  obtain ⟨eq, post⟩ := out
  simp only at eq post
  subst eq
  have lerr : Flags.le r1.err F.err :=
    ⟨fun h => le.1 h, fun h => le.2.1 h, fun h => (nomatch h)⟩
  cases ra with
  | ok v => exact ⟨rfl, post.mono (Flags.union_mono (Flags.le_refl F) (Flags.tryJoin_left t1 t2))⟩
  | error e =>
    simp only [Option.bind]
    exact (hh e F.err a' b' (Flags.le_trans (Flags.le_of_leb h1) lerr) post).mono
      (Flags.tryJoin_right F t1 t2) ⟨id, id, id⟩

theorem pget_bind {r t : Flags} {k : X86.State σ → PM ε σ β}
    (h1 : ∀ a, k a = k (merge (norm a) a.external))
    (h2 : ∀ p e1 e2, k (merge p e1) = k (merge (σ := σ) p e2))
    (hk : ∀ a, PRel E r t (k a)) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have same : k a = k b := by
    rw [h1 a, h1 b, rel.view, h2]
  have run : ∀ c, ((get : PM ε σ (X86.State σ)) >>= k) c = k c c := fun c => by rw [prun_bind]; rfl
  rw [run a, run b, same]
  exact hk b F a b le rel

theorem pget_bind_nip {r t : Flags} {k : X86.State σ → PM ε σ β}
    (h1 : ∀ a, k a = k (mergeN (norm a) a.Next_IP a.external))
    (h2 : ∀ p n e1 e2, k (mergeN p n e1) = k (mergeN (σ := σ) p n e2))
    (hr : r.nip = true)
    (hk : ∀ a, PRel E r t (k a)) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a b le rel
  have same : k a = k b := by
    rw [h1 a, h1 b, rel.view, rel.nip (le.1 hr), h2]
  have run : ∀ c, ((get : PM ε σ (X86.State σ)) >>= k) c = k c c := fun c => by rw [prun_bind]; rfl
  rw [run a, run b, same]
  exact hk b F a b le rel

theorem pmodify_rel {f : X86.State σ → X86.State σ} (wn wc wu : Bool)
    (hv : ∀ a, norm (f a) = norm (f (merge (norm a) a.external)))
    (hv2 : ∀ p e1 e2, norm (f (merge p e1)) = norm (f (merge (σ := σ) p e2)))
    (he : ∀ a, (f a).external = a.external)
    (hn : Mode wn f X86.State.Next_IP) (hc : Mode wc f X86.State.CR2) (hce : CEMode f)
    (hu : CPLMode wu f) :
    PRel E Flags.none ⟨wn, wc, wu⟩ (modify f : PM ε σ PUnit) := by
  intro F a b le rel
  exact (modify_rel (E := E) (ε := ε) wn wc wu hv hv2 he hn hc hce hu) F a b le rel

theorem pite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x y : PM ε σ α}
    (hx : PRel E r t x) (hy : PRel E r t y) : PRel E r t (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem pdite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x : c → PM ε σ α}
    {y : ¬ c → PM ε σ α} (hx : ∀ h, PRel E r t (x h)) (hy : ∀ h, PRel E r t (y h)) :
    PRel E r t (dite c x y) := by
  split
  · exact hx _
  · exact hy _

def Flags.loop (t : Flags) : Flags := ⟨false, false, t.user⟩

theorem Flags.loop_zero (F t : Flags) : Flags.le (F.union t.loop) F := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.le, Flags.union, Flags.loop]
  refine ⟨?_, ?_, ?_⟩
  · revert a; decide
  · revert b; decide
  · revert c f; decide

theorem Flags.loop_step (F t : Flags) : Flags.le (F.union t.loop) ((F.union t).union t.loop) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.le, Flags.union, Flags.loop]
  refine ⟨?_, ?_, ?_⟩
  · revert a d; decide
  · revert b e; decide
  · revert c f; decide

theorem Flags.loop_done (F t : Flags) : Flags.le (F.union t.loop) (F.union t) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.le, Flags.union, Flags.loop]
  refine ⟨?_, ?_, ?_⟩
  · revert a d; decide
  · revert b e; decide
  · revert c f; decide

theorem forIn_rel {γ : Type} {r t : Flags} (xs : List γ) (init : β)
    {f : γ → β → M ε σ (ForInStep β)} (hf : ∀ a b, SRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    SRel E r t.loop (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    intro F a b _ rel
    exact ⟨rfl, rel.mono (Flags.loop_zero F t)⟩
  | cons x xs ih =>
    intro F a b le rel
    rw [List.forIn_cons, run_bind, run_bind]
    obtain ⟨eq, post⟩ := hf x init F a b le rel
    rcases ha : f x init a with ⟨ra, a'⟩
    rcases hb : f x init b with ⟨rb, b'⟩
    rw [ha, hb] at eq post
    simp only at eq post
    subst eq
    cases ra with
    | error e => exact ⟨rfl, post⟩
    | ok step =>
      simp only
      cases step with
      | done v => exact ⟨rfl, post.mono (Flags.loop_done F t)⟩
      | yield v =>
        obtain ⟨eq', post'⟩ := ih v (F.union t) a' b' (Flags.need hn le) post
        exact ⟨eq', post'.mono (okF_le _ (Flags.loop_step F t) (Flags.err_mono F t))⟩

theorem pforIn_rel {γ : Type} {r t : Flags} (xs : List γ) (init : β)
    {f : γ → β → PM ε σ (ForInStep β)} (hf : ∀ a b, PRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    PRel E r t.loop (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    intro F a b _ rel
    exact ⟨rfl, rel.mono (Flags.loop_zero F t)⟩
  | cons x xs ih =>
    intro F a b le rel
    rw [List.forIn_cons, prun_bind, prun_bind]
    have out := hf x init F a b le rel
    rcases ha : f x init a with _ | ⟨ra, a'⟩ <;> rcases hb : f x init b with _ | ⟨rb, b'⟩ <;>
      rw [ha, hb] at out
    · trivial
    · exact out.elim
    · exact out.elim
    obtain ⟨eq, post⟩ := out
    simp only at eq post
    subst eq
    cases ra with
    | error e => exact ⟨rfl, post⟩
    | ok step =>
      simp only [Option.bind]
      cases step with
      | done v => exact ⟨rfl, post.mono (Flags.loop_done F t)⟩
      | yield v =>
        exact (ih v (F.union t) a' b' (Flags.need hn le) post).mono (Flags.loop_step F t)
          (Flags.err_mono F t)

section Loops
open Lean.Order

private theorem flat_cases {T : Type} {x y : Option T} (h : x ⊑ y) : x = none ∨ x = y := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

theorem admissible_two {γ : Type} (i : γ) (a b : X86.State σ)
    (Q : Option (Except (Error ε) β × X86.State σ) → Option (Except (Error ε) β × X86.State σ) → Prop)
    (h1 : ∀ p, ¬ Q (some p) none) (h2 : ∀ q, ¬ Q none (some q)) (h0 : Q none none) :
    admissible (fun g : γ → PM ε σ β => Q (g i a) (g i b)) := by
  intro c hc hall
  let s := CCPO.csup hc
  have below : ∀ g, c g → ∀ j st, g j st ⊑ s j st := fun g hg j st => le_csup hc hg j st
  have witness : ∀ st p, s i st = some p → ∃ g, c g ∧ g i st = some p := by
    intro st p hp
    apply Classical.byContradiction
    intro none_
    have nonesome : ∀ g, c g → g i st = none := by
      intro g hg
      rcases flat_cases (below g hg i st) with h | h
      · exact h
      · exact False.elim (none_ ⟨g, hg, h.trans hp⟩)
    open Classical in
    let s' : γ → PM ε σ β := fun j st' => if j = i ∧ st' = st then none else s j st'
    have ub : s ⊑ s' := by
      apply csup_le hc
      intro g hg j st'
      by_cases hj : j = i ∧ st' = st
      · obtain ⟨rfl, rfl⟩ := hj
        have : g j st' = none := nonesome g hg
        show g j st' ⊑ (if j = j ∧ st' = st' then none else s j st')
        simp only [this, and_self, ite_true]
        exact FlatOrder.rel.bot
      · show g j st' ⊑ (if j = i ∧ st' = st then none else s j st')
        simp only [hj, ite_false]
        exact below g hg j st'
    have := ub i st
    change s i st ⊑ (if i = i ∧ st = st then none else s i st) at this
    simp only [and_self, ite_true, hp] at this
    cases this
  show Q (s i a) (s i b)
  cases hsa : s i a with
  | none =>
    cases hsb : s i b with
    | none => exact h0
    | some q =>
      obtain ⟨g, hg, hgb⟩ := witness b q hsb
      have hga : g i a = none := by
        rcases flat_cases (below g hg i a) with h | h
        · exact h
        · exact h.trans hsa
      have := hall g hg
      simp only [hga, hgb] at this
      exact (h2 q this).elim
  | some p =>
    obtain ⟨g1, hg1, hg1a⟩ := witness a p hsa
    cases hsb : s i b with
    | none =>
      have hg1b : g1 i b = none := by
        rcases flat_cases (below g1 hg1 i b) with h | h
        · exact h
        · exact h.trans hsb
      have := hall g1 hg1
      simp only [hg1a, hg1b] at this
      exact (h1 p this).elim
    | some q =>
      obtain ⟨g2, hg2, hg2b⟩ := witness b q hsb
      rcases hc g1 g2 hg1 hg2 with le | le
      · have : g2 i a = some p := by
          rcases flat_cases (le i a) with h | h
          · rw [hg1a] at h; cases h
          · exact h ▸ hg1a
        have q2 := hall g2 hg2
        simp only [this, hg2b] at q2
        exact q2
      · have : g1 i b = some q := by
          rcases flat_cases (le i b) with h | h
          · rw [hg2b] at h; cases h
          · exact h ▸ hg2b
        have q1 := hall g1 hg1
        simp only [hg1a, this] at q1
        exact q1


theorem Flags.leb_refl (r : Flags) : Flags.leb r r = true := by
  obtain ⟨a, b, c⟩ := r; revert a b c; decide

theorem Flags.leb_none (t : Flags) : Flags.leb Flags.none t = true := by
  obtain ⟨a, b, c⟩ := t; revert a b c; decide

theorem Flags.weakerb_none_of_user (t : Flags) : Flags.weakerb ⟨false, false, t.user⟩ t = true := by
  obtain ⟨a, b, c⟩ := t; revert a b c; decide

theorem ploop_rel {r t : Flags} (init : β) {body : Unit → β → PM ε σ (ForInStep β)}
    (hb : ∀ b, PRel E r t (body () b)) (hn : Flags.needb r r t = true) :
    PRel E r t.loop (X86.Runtime.PartialLoop.forIn init body) := by
  have adm : admissible (fun g : β → PM ε σ β => ∀ i, PRel E r t.loop (g i)) := by
    apply admissible_pi; intro i
    apply admissible_pi; intro F
    apply admissible_pi; intro a
    apply admissible_pi; intro b
    apply admissible_pi; intro _
    apply admissible_pi; intro _
    exact admissible_two (Q := POut E (F.union t.loop) F.err) i a b
      (fun _ h => h) (fun _ h => h) trivial
  refine X86.Runtime.PartialLoop.forIn.fixpoint_induct body
    (fun g => ∀ i, PRel E r t.loop (g i)) adm ?_ init
  intro g ih i
  intro F a b le rel
  have out := hb i F a b le rel
  dsimp only
  rw [prun_bind, prun_bind]
  rcases ha : body () i a with _ | ⟨ra, a'⟩ <;> rcases hb' : body () i b with _ | ⟨rb, b'⟩ <;>
    rw [ha, hb'] at out
  · trivial
  · exact out.elim
  · exact out.elim
  obtain ⟨eq, post⟩ := out
  simp only at eq post
  subst eq
  cases ra with
  | error e => exact ⟨rfl, post⟩
  | ok step =>
    simp only [Option.bind]
    cases step with
    | done v => exact ⟨rfl, post.mono (Flags.loop_done F t)⟩
    | yield v =>
      exact (ih v (F.union t) a' b' (Flags.need hn le) post).mono (Flags.loop_step F t)
        (Flags.err_mono F t)

theorem prun_adapt {ε' : Type} (f : Error ε → Error ε') (x : PM ε σ α) (c : X86.State σ) :
    (ExceptT.adapt f x : PM ε' σ α) c = (x c).map (fun p => (p.1.mapError f, p.2)) := by
  show (ExceptT.mk (Except.mapError f <$> (x : StateT (X86.State σ) Option _))) c = _
  simp only [ExceptT.mk]
  rcases hx : x c with _ | ⟨r, c'⟩
  · simp [Functor.map, StateT.map, hx]
  · simp [Functor.map, StateT.map, hx]

theorem padapt_rel {ε' : Type} {r t : Flags} {x : PM ε σ α} (f : Error ε → Error ε')
    (hx : PRel E r t x) : PRel E r t (ExceptT.adapt f x : PM ε' σ α) := by
  intro F a b le rel
  have out := hx F a b le rel
  rw [prun_adapt, prun_adapt]
  rcases ha : x a with _ | ⟨ra, a'⟩ <;> rcases hb : x b with _ | ⟨rb, b'⟩ <;> rw [ha, hb] at out
  · trivial
  · exact out.elim
  · exact out.elim
  obtain ⟨eq, post⟩ := out
  simp only at eq post
  subst eq
  refine ⟨rfl, ?_⟩
  cases ra <;> exact post

end Loops

end LinuxUserProofs.Generated
