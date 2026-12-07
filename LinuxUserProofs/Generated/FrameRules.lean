import LinuxUserProofs.Generated.Hooks
import LinuxUserProofs.Generated.Manual
import LinuxUser.Machine.ThreadContext

namespace LinuxUserProofs.Generated.Frame

open X86 X86.Runtime LinuxUserProofs.Generated LinuxUser.Machine

variable {σ ε α β : Type}

structure Param where
  tmpl : ThreadContext
  withCE : Bool
  c : X86.State Unit

def ctl (E : Param) (s : X86.State σ) : X86.State Unit :=
  let u := norm { E.tmpl.installUser s with oracle := .ofList [] }
  if E.withCE then u
  else { u with Concurrent_Exception := { u.Concurrent_Exception with valid := false } }

def fixC (E : Param) (a : X86.State σ) : X86.State σ :=
  { a with
    Committed_To_Task_Switch := E.c.Committed_To_Task_Switch,
    Current_Event := E.c.Current_Event,
    Current_VMCS_Pointer := E.c.Current_VMCS_Pointer,
    Default_Error_Code := E.c.Default_Error_Code,
    «FRED::Event_Delivery_In_Progress» := E.c.«FRED::Event_Delivery_In_Progress»,
    GDTR := E.c.GDTR,
    IDTR := E.c.IDTR,
    Interrupt_Vector := E.c.Interrupt_Vector,
    LDTR := E.c.LDTR,
    «MSRLIST::In_Process» := E.c.«MSRLIST::In_Process»,
    Saving_Task_State_During_Task_Switch := E.c.Saving_Task_State_During_Task_Switch,
    TR := E.c.TR,
    Thread_Status := E.c.Thread_Status,
    VMX_On_Pointer := E.c.VMX_On_Pointer,
    VMX_Operation_Mode := E.c.VMX_Operation_Mode,
    CR0 := E.c.CR0,
    CR3 := E.c.CR3,
    APIC_TPR := E.c.APIC_TPR,
    CR4 := E.c.CR4,
    IA32_EFER := E.c.IA32_EFER,
    XCR0 := E.c.XCR0,
    AET_EVENT_CTRL := E.c.AET_EVENT_CTRL,
    DR6 := E.c.DR6,
    IA32_INTERRUPT_SSP_TABLE_ADDR := E.c.IA32_INTERRUPT_SSP_TABLE_ADDR,
    IA32_KERNEL_GS_BASE := E.c.IA32_KERNEL_GS_BASE,
    IA32_STAR := E.c.IA32_STAR,
    IA32_LSTAR := E.c.IA32_LSTAR,
    IA32_FMASK := E.c.IA32_FMASK,
    IA32_PL0_SSP := E.c.IA32_PL0_SSP,
    IA32_PL1_SSP := E.c.IA32_PL1_SSP,
    IA32_PL2_SSP := E.c.IA32_PL2_SSP,
    IA32_PL3_SSP := E.c.IA32_PL3_SSP,
    «SMM::In_SMM» := E.c.«SMM::In_SMM»,
    «SMX::In_Measured_Environment» := E.c.«SMX::In_Measured_Environment»,
    «TSX::MAX_HLE_NEST_COUNT» := E.c.«TSX::MAX_HLE_NEST_COUNT»,
    «TSX::MAX_RTM_NEST_COUNT» := E.c.«TSX::MAX_RTM_NEST_COUNT»,
    «VMCS::Pin_Based_VM_Exec_Controls» := E.c.«VMCS::Pin_Based_VM_Exec_Controls»,
    IA32_VMX_CR0_FIXED0 := E.c.IA32_VMX_CR0_FIXED0,
    IA32_VMX_CR0_FIXED1 := E.c.IA32_VMX_CR0_FIXED1,
    IA32_VMX_CR4_FIXED0 := E.c.IA32_VMX_CR4_FIXED0,
    IA32_VMX_CR4_FIXED1 := E.c.IA32_VMX_CR4_FIXED1,
    PLATFORM_INFO := E.c.PLATFORM_INFO,
    FEATURE_ENABLES := E.c.FEATURE_ENABLES,
    IA32_MISC_ENABLE := E.c.IA32_MISC_ENABLE,
    PRMRR_PHYS_MASK := E.c.PRMRR_PHYS_MASK,
    BIOS_DONE := E.c.BIOS_DONE,
    «VMCS::Address_Of_MSR_Bitmaps» := E.c.«VMCS::Address_Of_MSR_Bitmaps»,
    FXSAVE_MXCSR_Mask := E.c.FXSAVE_MXCSR_Mask,
    Execution_Debug_Cause := E.c.Execution_Debug_Cause,
    IA32_DEBUGCTL := E.c.IA32_DEBUGCTL,
    MEMORY_CONTROL := E.c.MEMORY_CONTROL,
    DR7 := E.c.DR7,
    DR0 := E.c.DR0,
    DR1 := E.c.DR1,
    DR2 := E.c.DR2,
    DR3 := E.c.DR3,
    IA32_PKRS := E.c.IA32_PKRS,
    IA32_VMX_EPT_VPID_CAP := E.c.IA32_VMX_EPT_VPID_CAP,
    «VMCS::EPTP» := E.c.«VMCS::EPTP»,
    «VMCS::HLATP» := E.c.«VMCS::HLATP»,
    IA32_U_CET := E.c.IA32_U_CET,
    IA32_S_CET := E.c.IA32_S_CET,
    «VMCS::Primary_VM_Exec_Controls» := E.c.«VMCS::Primary_VM_Exec_Controls»,
    «VMCS::Secondary_VM_Exec_Controls» := E.c.«VMCS::Secondary_VM_Exec_Controls»,
    «VMCS::Tertiary_VM_Exec_Controls» := E.c.«VMCS::Tertiary_VM_Exec_Controls»,
    IA32_PAT := E.c.IA32_PAT,
    IA32_MTRR_DEF_TYPE := E.c.IA32_MTRR_DEF_TYPE,
    MTRR_Fixed := E.c.MTRR_Fixed,
    MTRR_Base := E.c.MTRR_Base,
    MTRR_Mask := E.c.MTRR_Mask,
    IA32_SMRR_PHYSBASE := E.c.IA32_SMRR_PHYSBASE,
    IA32_SMRR_PHYSMASK := E.c.IA32_SMRR_PHYSMASK,
    Concurrent_Exception :=
      { a.Concurrent_Exception with
        valid := if E.withCE then E.c.Concurrent_Exception.valid else a.Concurrent_Exception.valid } }

theorem fix_eq (E : Param) (a : X86.State σ) (h : ctl E a = E.c) : fixC E a = a := by
  obtain ⟨tmpl, w, c⟩ := E
  cases w <;> (dsimp only [ctl] at h; rw [← h]; cases a; rfl)

def Inv (E : Param) (F : Flags) (a : X86.State σ) : Prop :=
  ctl E a = E.c ∧ (F.user = true → a.CPL = 3 ∧ a.Current_Event = .No_Event)

theorem Inv.mono {E : Param} {F G : Flags} {a : X86.State σ} (h : Inv E F a) (le : Flags.le G F) :
    Inv E G a :=
  ⟨h.1, fun g => h.2 (le.2.2 g)⟩

def SRel (E : Param) (r t : Flags) (x : M ε σ α) : Prop :=
  ∀ (F : Flags) (a : X86.State σ), Flags.le r F → Inv E F a →
    Inv E (okF (x a).1 (F.union t) F.err) (x a).2

def POut (E : Param) (G F : Flags) : Option (Except (Error ε) α × X86.State σ) → Prop
  | none => True
  | some p => Inv E (okF p.1 G F) p.2

theorem POut.mono {E : Param} {G F G' F' : Flags} {u : Option (Except (Error ε) α × X86.State σ)}
    (h : POut E G F u) (hg : Flags.le G' G) (hf : Flags.le F' F) : POut E G' F' u := by
  cases u with
  | none => trivial
  | some p => exact Inv.mono h (okF_le _ hg hf)

def PRel (E : Param) (r t : Flags) (x : PM ε σ α) : Prop :=
  ∀ (F : Flags) (a : X86.State σ), Flags.le r F → Inv E F a → POut E (F.union t) F.err (x a)

variable {E : Param}

theorem SRel.weaken {r r' t t' : Flags} {x : M ε σ α} (h : SRel E r t x)
    (hr : Flags.leb r r' = true) (ht : Flags.weakerb t' t = true) : SRel E r' t' x := by
  intro F a le inv
  exact (h F a (Flags.le_trans (Flags.le_of_leb hr) le) inv).mono
    (okF_le _ (Flags.union_mono (Flags.le_refl F) ht) (Flags.le_refl _))

theorem PRel.weaken {r r' t t' : Flags} {x : PM ε σ α} (h : PRel E r t x)
    (hr : Flags.leb r r' = true) (ht : Flags.weakerb t' t = true) : PRel E r' t' x := by
  intro F a le inv
  exact (h F a (Flags.le_trans (Flags.le_of_leb hr) le) inv).mono
    (Flags.union_mono (Flags.le_refl F) ht) (Flags.le_refl _)

theorem const_rel2 {x : M ε σ α} (h : ∀ a b, x a = ((x b).1, a)) :
    SRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a a]
  exact inv.mono (okF_none _ F)

theorem err_rel {x : M ε σ α} (t : Flags) (e : Error ε) (h : ∀ a, x a = (.error e, a)) :
    SRel E Flags.none t x := by
  intro F a _ inv
  rw [h a]
  exact inv.mono (Flags.err_le F)

theorem perr_rel {x : PM ε σ α} (t : Flags) (e : Error ε) (h : ∀ a, x a = some (.error e, a)) :
    PRel E Flags.none t x := by
  intro F a _ inv
  rw [h a]
  exact inv.mono (Flags.err_le F)

theorem ndrec_rel {γ : Sort _} {u v : γ} (h : u = v) {r t : Flags} {x : M ε σ α}
    (hx : SRel E r t x) : SRel E r t (@Eq.ndrec γ u (fun _ => M ε σ α) x v h) := by
  cases h; exact hx

theorem pndrec_rel {γ : Sort _} {u v : γ} (h : u = v) {r t : Flags} {x : PM ε σ α}
    (hx : PRel E r t x) : PRel E r t (@Eq.ndrec γ u (fun _ => PM ε σ α) x v h) := by
  cases h; exact hx

theorem bind_rel {r1 r2 r t1 t2 : Flags} {x : M ε σ α} {k : α → M ε σ β}
    (hx : SRel E r1 t1 x) (hk : ∀ v, SRel E r2 t2 (k v))
    (h1 : Flags.leb r1 r = true) (h2 : Flags.needb r r2 t1 = true) :
    SRel E r (t1.seq t2) (x >>= k) := by
  intro F a le inv
  have post := hx F a (Flags.le_trans (Flags.le_of_leb h1) le) inv
  rw [run_bind]
  rcases ha : x a with ⟨ra, a'⟩
  rw [ha] at post
  cases ra with
  | error e => exact post
  | ok v =>
    have post' := hk v (F.union t1) a' (Flags.need h2 le) post
    refine post'.mono (okF_le _ ?_ (Flags.err_mono F t1))
    rw [Flags.union_seq]
    exact Flags.le_refl _

theorem pbind_rel {r1 r2 r t1 t2 : Flags} {x : PM ε σ α} {k : α → PM ε σ β}
    (hx : PRel E r1 t1 x) (hk : ∀ v, PRel E r2 t2 (k v))
    (h1 : Flags.leb r1 r = true) (h2 : Flags.needb r r2 t1 = true) :
    PRel E r (t1.seq t2) (x >>= k) := by
  intro F a le inv
  have out := hx F a (Flags.le_trans (Flags.le_of_leb h1) le) inv
  rw [prun_bind]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra with
  | error e => exact out
  | ok v =>
    simp only [Option.bind]
    refine (hk v (F.union t1) a' (Flags.need h2 le) out).mono ?_ (Flags.err_mono F t1)
    rw [Flags.union_seq]
    exact Flags.le_refl _

theorem tryCatch_rel {r1 r2 t1 t2 : Flags} {x : M ε σ α}
    {h : Error ε → M ε σ α} (hx : SRel E r1 t1 x)
    (hh : ∀ e, SRel E r2 t2 (h e)) (h1 : Flags.leb r2 r1.err = true) :
    SRel E r1 (t1.tryJoin t2) (tryCatch x h) := by
  intro F a le inv
  have post := hx F a le inv
  rw [run_try]
  rcases ha : x a with ⟨ra, a'⟩
  rw [ha] at post
  have lerr : Flags.le r1.err F.err :=
    ⟨fun h => le.1 h, fun h => le.2.1 h, fun h => (nomatch h)⟩
  cases ra with
  | ok v => exact post.mono (Flags.union_mono (Flags.le_refl F) (Flags.tryJoin_left t1 t2))
  | error e =>
    exact (hh e F.err a' (Flags.le_trans (Flags.le_of_leb h1) lerr) post).mono
      (okF_le _ (Flags.tryJoin_right F t1 t2) ⟨id, id, id⟩)

theorem ptryCatch_rel {r1 r2 t1 t2 : Flags} {x : PM ε σ α}
    {h : Error ε → PM ε σ α} (hx : PRel E r1 t1 x)
    (hh : ∀ e, PRel E r2 t2 (h e)) (h1 : Flags.leb r2 r1.err = true) :
    PRel E r1 (t1.tryJoin t2) (tryCatch x h) := by
  intro F a le inv
  have out := hx F a le inv
  rw [prun_try]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  have lerr : Flags.le r1.err F.err :=
    ⟨fun h => le.1 h, fun h => le.2.1 h, fun h => (nomatch h)⟩
  cases ra with
  | ok v => exact Inv.mono out (Flags.union_mono (Flags.le_refl F) (Flags.tryJoin_left t1 t2))
  | error e =>
    simp only [Option.bind]
    exact (hh e F.err a' (Flags.le_trans (Flags.le_of_leb h1) lerr) out).mono
      (Flags.tryJoin_right F t1 t2) ⟨id, id, id⟩

theorem get_bind {r t : Flags} {k : X86.State σ → M ε σ β}
    (hk : ∀ a, SRel E r t (k (fixC E a))) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ((get : M ε σ (X86.State σ)) >>= k) a = k a a := by rw [run_bind]; rfl
  have e : k a = k (fixC E a) := by rw [fix_eq E a inv.1]
  rw [run, e]
  exact hk a F a le inv

theorem pget_bind {r t : Flags} {k : X86.State σ → PM ε σ β}
    (hk : ∀ a, PRel E r t (k (fixC E a))) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ((get : PM ε σ (X86.State σ)) >>= k) a = k a a := by rw [prun_bind]; rfl
  have e : k a = k (fixC E a) := by rw [fix_eq E a inv.1]
  rw [run, e]
  exact hk a F a le inv

theorem get_bind_user {r t : Flags} {k k' : X86.State σ → M ε σ β}
    (hk : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event → k a = k' a) (hr : r.user = true)
    (h : SRel E r t ((get : M ε σ (X86.State σ)) >>= k')) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ∀ (k : X86.State σ → M ε σ β), ((get : M ε σ (X86.State σ)) >>= k) a = k a a :=
    fun k => by rw [run_bind]; rfl
  have ua := inv.2 (le.2.2 hr)
  have := h F a le inv
  rw [run] at this ⊢
  rw [hk a ua.1 ua.2]
  exact this

theorem pget_bind_user {r t : Flags} {k k' : X86.State σ → PM ε σ β}
    (hk : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event → k a = k' a) (hr : r.user = true)
    (h : PRel E r t ((get : PM ε σ (X86.State σ)) >>= k')) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ∀ (k : X86.State σ → PM ε σ β), ((get : PM ε σ (X86.State σ)) >>= k) a = k a a :=
    fun k => by rw [prun_bind]; rfl
  have ua := inv.2 (le.2.2 hr)
  have := h F a le inv
  rw [run] at this ⊢
  rw [hk a ua.1 ua.2]
  exact this

theorem modify_rel {f : X86.State σ → X86.State σ} (wn wc wu : Bool)
    (hctl : ∀ a, ctl E (f (fixC E a)) = E.c) (hu : CPLMode wu f) :
    SRel E Flags.none ⟨wn, wc, wu⟩ (modify f : M ε σ PUnit) := by
  intro F a _ inv
  have run : (modify f : M ε σ PUnit) a = (.ok ⟨⟩, f a) := rfl
  rw [run]
  refine ⟨?_, ?_⟩
  · have := hctl a
    rw [fix_eq E a inv.1] at this
    exact this
  · intro u
    cases wu
    · have k : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event →
          (f a).CPL = 3 ∧ (f a).Current_Event = .No_Event := hu
      have h := inv.2 (by simpa [Flags.union, okF] using u)
      exact k a h.1 h.2
    · simp [Flags.union, okF] at u

theorem pmodify_rel {f : X86.State σ → X86.State σ} (wn wc wu : Bool)
    (hctl : ∀ a, ctl E (f (fixC E a)) = E.c) (hu : CPLMode wu f) :
    PRel E Flags.none ⟨wn, wc, wu⟩ (modify f : PM ε σ PUnit) := by
  intro F a le inv
  exact (modify_rel (E := E) (ε := ε) wn wc wu hctl hu) F a le inv

theorem ite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x y : M ε σ α}
    (hx : SRel E r t x) (hy : SRel E r t y) : SRel E r t (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem pite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x y : PM ε σ α}
    (hx : PRel E r t x) (hy : PRel E r t y) : PRel E r t (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem dite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x : c → M ε σ α}
    {y : ¬ c → M ε σ α} (hx : ∀ h, SRel E r t (x h)) (hy : ∀ h, SRel E r t (y h)) :
    SRel E r t (dite c x y) := by
  split
  · exact hx _
  · exact hy _

theorem pdite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x : c → PM ε σ α}
    {y : ¬ c → PM ε σ α} (hx : ∀ h, PRel E r t (x h)) (hy : ∀ h, PRel E r t (y h)) :
    PRel E r t (dite c x y) := by
  split
  · exact hx _
  · exact hy _

theorem ite_pos_rel {c : Prop} [inst : Decidable c] (hc : c) {r t : Flags} {x y : M ε σ α}
    (hx : SRel E r t x) : SRel E r t (if c then x else y) := by
  rw [ite_eq_left hc]; exact hx

theorem ite_neg_rel {c : Prop} [inst : Decidable c] (hc : ¬ c) {r t : Flags} {x y : M ε σ α}
    (hy : SRel E r t y) : SRel E r t (if c then x else y) := by
  rw [ite_eq_right hc]; exact hy

theorem pite_pos_rel {c : Prop} [inst : Decidable c] (hc : c) {r t : Flags} {x y : PM ε σ α}
    (hx : PRel E r t x) : PRel E r t (if c then x else y) := by
  rw [ite_eq_left hc]; exact hx

theorem pite_neg_rel {c : Prop} [inst : Decidable c] (hc : ¬ c) {r t : Flags} {x y : PM ε σ α}
    (hy : PRel E r t y) : PRel E r t (if c then x else y) := by
  rw [ite_eq_right hc]; exact hy

theorem adapt_rel {ε' : Type} {r t : Flags} {x : M ε σ α} (f : Error ε → Error ε')
    (hx : SRel E r t x) : SRel E r t (ExceptT.adapt f x : M ε' σ α) := by
  intro F a le inv
  have post := hx F a le inv
  rw [run_adapt]
  cases h : (x a).1 <;> rw [h] at post <;> exact post

theorem padapt_rel {ε' : Type} {r t : Flags} {x : PM ε σ α} (f : Error ε → Error ε')
    (hx : PRel E r t x) : PRel E r t (ExceptT.adapt f x : PM ε' σ α) := by
  intro F a le inv
  have out := hx F a le inv
  rw [prun_adapt]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra <;> exact out

theorem pconst_rel2 {x : PM ε σ α} (h : ∀ a b, x a = (x b).map (fun p => (p.1, a))) :
    PRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a a]
  rcases x a with _ | ⟨r, c⟩
  · trivial
  · exact inv.mono (okF_none _ F)

theorem pconst_rel3 {x : PM ε σ α} (o : Option (Except (Error ε) α))
    (h : ∀ a, x a = o.map (fun r => (r, a))) : PRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a]
  rcases o with _ | r
  · trivial
  · exact inv.mono (okF_none _ F)

theorem liftTotal_rel {r t : Flags} {x : M ε σ α} (hx : SRel E r t x) :
    PRel E r t (liftTotal x) := by
  intro F a le inv
  exact hx F a le inv

theorem forIn_rel {γ : Type} {r t : Flags} (xs : List γ) (init : β)
    {f : γ → β → M ε σ (ForInStep β)} (hf : ∀ a b, SRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    SRel E r t.loop (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    intro F a _ inv
    exact inv.mono (Flags.loop_zero F t)
  | cons x xs ih =>
    intro F a le inv
    rw [List.forIn_cons, run_bind]
    have post := hf x init F a le inv
    rcases ha : f x init a with ⟨ra, a'⟩
    rw [ha] at post
    cases ra with
    | error e => exact post
    | ok step =>
      cases step with
      | done v => exact post.mono (Flags.loop_done F t)
      | yield v =>
        exact (ih v (F.union t) a' (Flags.need hn le) post).mono
          (okF_le _ (Flags.loop_step F t) (Flags.err_mono F t))

theorem pforIn_rel {γ : Type} {r t : Flags} (xs : List γ) (init : β)
    {f : γ → β → PM ε σ (ForInStep β)} (hf : ∀ a b, PRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    PRel E r t.loop (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    intro F a _ inv
    exact Inv.mono inv (Flags.loop_zero F t)
  | cons x xs ih =>
    intro F a le inv
    rw [List.forIn_cons, prun_bind]
    have out := hf x init F a le inv
    rcases ha : f x init a with _ | ⟨ra, a'⟩
    · trivial
    rw [ha] at out
    cases ra with
    | error e => exact out
    | ok step =>
      simp only [Option.bind]
      cases step with
      | done v => exact Inv.mono out (Flags.loop_done F t)
      | yield v =>
        exact (ih v (F.union t) a' (Flags.need hn le) out).mono (Flags.loop_step F t)
          (Flags.err_mono F t)

theorem forIn_range_rel {r t : Flags} (rg : Std.Legacy.Range) (init : β)
    {f : Nat → β → M ε σ (ForInStep β)} (hf : ∀ a b, SRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    SRel E r t.loop (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_rel _ init hf hn

theorem pforIn_range_rel {r t : Flags} (rg : Std.Legacy.Range) (init : β)
    {f : Nat → β → PM ε σ (ForInStep β)} (hf : ∀ a b, PRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    PRel E r t.loop (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact pforIn_rel _ init hf hn

section Loops
open Lean.Order

private theorem flat_cases {T : Type} {x y : Option T} (h : x ⊑ y) : x = none ∨ x = y := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

theorem admissible_one {γ : Type} (i : γ) (a : X86.State σ)
    (Q : Option (Except (Error ε) β × X86.State σ) → Prop) (h0 : Q none) :
    admissible (fun g : γ → PM ε σ β => Q (g i a)) := by
  intro c hc hall
  let s := CCPO.csup hc
  have below : ∀ g, c g → ∀ j st, g j st ⊑ s j st := fun g hg j st => le_csup hc hg j st
  show Q (s i a)
  cases hsa : s i a with
  | none => exact h0
  | some p =>
    apply Classical.byContradiction
    intro bad
    have nonesome : ∀ g, c g → g i a = none := by
      intro g hg
      rcases flat_cases (below g hg i a) with h | h
      · exact h
      · exfalso
        have this : Q (g i a) := hall g hg
        rw [h, hsa] at this
        exact bad this
    open Classical in
    let s' : γ → PM ε σ β := fun j st' => if j = i ∧ st' = a then none else s j st'
    have ub : s ⊑ s' := by
      apply csup_le hc
      intro g hg j st'
      by_cases hj : j = i ∧ st' = a
      · obtain ⟨rfl, rfl⟩ := hj
        have : g j st' = none := nonesome g hg
        show g j st' ⊑ (if j = j ∧ st' = st' then none else s j st')
        simp only [this, and_self, ite_true]
        exact FlatOrder.rel.bot
      · show g j st' ⊑ (if j = i ∧ st' = a then none else s j st')
        simp only [hj, ite_false]
        exact below g hg j st'
    have := ub i a
    change s i a ⊑ (if i = i ∧ a = a then none else s i a) at this
    simp only [and_self, ite_true, hsa] at this
    cases this

theorem ploop_rel {r t : Flags} (init : β) {body : Unit → β → PM ε σ (ForInStep β)}
    (hb : ∀ b, PRel E r t (body () b)) (hn : Flags.needb r r t = true) :
    PRel E r t.loop (X86.Runtime.PartialLoop.forIn init body) := by
  have adm : admissible (fun g : β → PM ε σ β => ∀ i, PRel E r t.loop (g i)) := by
    apply admissible_pi; intro i
    apply admissible_pi; intro F
    apply admissible_pi; intro a
    apply admissible_pi; intro _
    apply admissible_pi; intro _
    exact admissible_one (Q := POut E (F.union t.loop) F.err) i a trivial
  refine X86.Runtime.PartialLoop.forIn.fixpoint_induct body
    (fun g => ∀ i, PRel E r t.loop (g i)) adm ?_ init
  intro g ih i
  intro F a le inv
  have out := hb i F a le inv
  dsimp only
  rw [prun_bind]
  rcases ha : body () i a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra with
  | error e => exact out
  | ok step =>
    simp only [Option.bind]
    cases step with
    | done v => exact Inv.mono out (Flags.loop_done F t)
    | yield v =>
      exact (ih v (F.union t) a' (Flags.need hn le) out).mono (Flags.loop_step F t)
        (Flags.err_mono F t)

theorem admissible_rel3 {γ1 γ2 γ3 : Type} {r t : Flags} :
    admissible (fun g : γ1 → γ2 → γ3 → PM ε σ β => ∀ x y z, PRel E r t (g x y z)) := by
  apply admissible_pi; intro x
  apply admissible_pi; intro y
  apply admissible_pi; intro z
  apply admissible_pi; intro F
  apply admissible_pi; intro a
  apply admissible_pi; intro _
  apply admissible_pi; intro _
  exact admissible_apply (β := fun _ : γ1 => γ2 → γ3 → PM ε σ β)
    (fun _ (h : γ2 → γ3 → PM ε σ β) => POut E (F.union t) F.err (h y z a)) x
    (admissible_apply (β := fun _ : γ2 => γ3 → PM ε σ β)
      (fun _ (h : γ3 → PM ε σ β) => POut E (F.union t) F.err (h z a)) y
      (admissible_one (Q := POut E (F.union t) F.err) z a trivial))

end Loops

theorem srel_of_user_eq {x y : M ε σ α} {r t : Flags}
    (hr : r.user = true) (h : ∀ c : X86.State σ, c.CPL = 3 → x c = y c)
    (hy : SRel E r t y) : SRel E r t x := by
  intro F a le inv
  rw [h a (inv.2 (le.2.2 hr)).1]
  exact hy F a le inv

end LinuxUserProofs.Generated.Frame
