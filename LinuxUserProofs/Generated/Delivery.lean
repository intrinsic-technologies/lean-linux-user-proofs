import LinuxUserProofs.Generated.Walk
import LinuxUserProofs.Step.Tasks
import LinuxUser.Machine.Platform
import X86.Machine.Bindings.UnimplementedFeature
import X86Proofs.Core.Runtime

namespace LinuxUserProofs.Generated

open LinuxUser LinuxUser.Machine X86.Runtime X86.Helpers

def deliverBody (event : Vectored_Event_Type) (vector : Int) (error : BitVec 32)
    (returnIp : BitVec 64) (cpl : Int) (kernel : KernelData) (cr2 : BitVec 64) :
    SpecM X86.Exception KernelState Unit := do
  if cpl != 3 then throw (.externalFailure "linux-user: exception outside user mode")
  if event != .Hardware_Exception && event != .Software_Exception_INT3_Or_INTO then
    throw (.externalFailure "linux-user: unsupported interrupt")
  let some tid := kernel.current
    | throw (.externalFailure "linux-user: exception without a current task")
  let some task := kernel.task? tid
    | throw (.externalFailure "linux-user: exception for a missing task")
  let .user := task.phase
    | throw (.externalFailure "linux-user: exception outside an active user task")
  let flags ← Flags_To_Save_On_Exception event vector
  let hasCode ← Should_Push_Error_Code event vector
  let trap : Trap := {
    vector := vector.toNat, errorCode := if hasCode then some (error.setWidth 64) else none
    cr2 := if vector == PF_Exception then cr2 else task.signalFault.cr2 }
  modify fun state => { state with
    RIP := returnIp, RFLAGS := flags, Branch_Taken := true
    external := state.external.setTask tid { task with phase := .trapped trap } }

theorem deliver_eq (event : Vectored_Event_Type) (vector : Int) (error : BitVec 32)
    (returnIp : BitVec 64) :
    Platform.deliver event vector error returnIp =
      (X86.Runtime.assert (0 ≤ vector && vector < 256) >>= fun _ =>
        (get : SpecM X86.Exception KernelState KernelState) >>= fun cpu =>
          deliverBody event vector error returnIp cpu.CPL cpu.external cpu.CR2) := rfl

theorem deliverReq_cr2 {event : Vectored_Event_Type} {vector : Int}
    (h2 : ¬(event != .Hardware_Exception && event != .Software_Exception_INT3_Or_INTO) = true)
    (hv : (vector == PF_Exception) = true) : (deliverReq event vector).cr2 = true := by
  have hv' : vector = PF_Exception := beq_iff_eq.mp hv
  cases event <;> simp_all [deliverReq]

theorem Flags.le_union_none2 (F : Flags) :
    Flags.le F ((F.union ⟨false, false, false⟩).union ⟨false, false, false⟩) := by
  obtain ⟨a, b, c⟩ := F
  refine ⟨?_, ?_, ?_⟩ <;> simp [Flags.union]

theorem Flags.le_union_none_err (F : Flags) :
    Flags.le F.err (F.union ⟨false, false, false⟩).err := by
  obtain ⟨a, b, c⟩ := F
  refine ⟨?_, ?_, ?_⟩ <;> simp [Flags.union, Flags.err]

#genpair X86.Helpers.Flags_To_Save_On_Exception X86.Helpers.Should_Push_Error_Code

structure DeliveryLaws (E : KernelData → KernelData → Prop) : Prop where
  current : ∀ {x y}, E x y → x.current = y.current
  phase : ∀ {x y tid}, E x y → x.current = some tid →
    (x.task? tid).map Task.phase = (y.task? tid).map Task.phase
  fault : ∀ {x y tid}, E x y → x.current = some tid →
    (x.task? tid).map (·.signalFault.cr2) = (y.task? tid).map (·.signalFault.cr2)
  trap : ∀ {x y tid xt yt}, E x y → x.current = some tid → x.task? tid = some xt →
    y.task? tid = some yt → xt.phase = .user → yt.phase = .user → ∀ trap : Trap,
    E (x.setTask tid {xt with phase := .trapped trap}) (y.setTask tid {yt with phase := .trapped trap})

def Efix (E : KernelData → KernelData → Prop) (kj ks : KernelData) (x y : KernelData) : Prop :=
  E x y ∧ x = kj ∧ y = ks

theorem deliverBody_rel {E : KernelData → KernelData → Prop} (L : DeliveryLaws E)
    {event : Vectored_Event_Type} {vector : Int} {error : BitVec 32} {returnIp : BitVec 64}
    (cpl : Int) (kj ks : KernelData) (c1 c2 : BitVec 64) (hE : E kj ks)
    (hcr : (deliverReq event vector).cr2 = true → c1 = c2)
    (F : Flags) (a b : KernelState) (rel : Rel E F a b) (ha : a.external = kj)
    (hb : b.external = ks) :
    (deliverBody event vector error returnIp cpl kj c1 a).1 =
      (deliverBody event vector error returnIp cpl ks c2 b).1 ∧
    Rel E (okF (deliverBody event vector error returnIp cpl kj c1 a).1 F F.err)
      (deliverBody event vector error returnIp cpl kj c1 a).2
      (deliverBody event vector error returnIp cpl ks c2 b).2 := by
  have thr : Rel E F.err a b := rel.mono (Flags.err_le F)
  simp only [deliverBody]
  by_cases h1 : (cpl != 3) = true
  · simp only [h1, ↓reduceIte]
    exact ⟨rfl, thr⟩
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : (event != .Hardware_Exception && event != .Software_Exception_INT3_Or_INTO) = true
  · simp only [h2, ↓reduceIte]
    exact ⟨rfl, thr⟩
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  have hcur := L.current hE
  cases hc : kj.current with
  | none =>
    rw [hc] at hcur
    rw [← hcur]
    exact ⟨rfl, thr⟩
  | some tid =>
  rw [hc] at hcur
  rw [← hcur]
  dsimp only
  have hph := L.phase hE hc
  have hfa := L.fault hE hc
  cases hf : kj.task? tid with
  | none =>
    cases hg : ks.task? tid with
    | none => exact ⟨rfl, thr⟩
    | some st => rw [hf, hg] at hph; cases hph
  | some jt =>
  cases hg : ks.task? tid with
  | none => rw [hf, hg] at hph; cases hph
  | some st =>
  rw [hf, hg] at hph hfa
  have hpeq : jt.phase = st.phase := Option.some.inj hph
  have hfeq : jt.signalFault.cr2 = st.signalFault.cr2 := Option.some.inj hfa
  dsimp only
  rw [← hpeq]
  cases hp : jt.phase
  case user =>
    have hp' : st.phase = .user := hpeq ▸ hp
    have hcr' : (vector == PF_Exception) = true → c1 = c2 := fun hv => hcr (deliverReq_cr2 h2 hv)
    obtain ⟨c, e1, e2⟩ : ∃ c, (if (vector == PF_Exception) = true then c1 else jt.signalFault.cr2) = c ∧
        (if (vector == PF_Exception) = true then c2 else st.signalFault.cr2) = c := by
      by_cases hv : (vector == PF_Exception) = true
      · exact ⟨c1, by simp only [hv, ↓reduceIte], by simp only [hv, ↓reduceIte, hcr' hv]⟩
      · exact ⟨_, rfl, by simp only [hv, Bool.false_eq_true, ↓reduceIte, hfeq]⟩
    rw [e1, e2]
    have rel2 : Rel (Efix E kj ks) F a b :=
      ⟨rel.view, ⟨rel.ext, ha, hb⟩, rel.nip, rel.cr2, rel.ce, rel.user⟩
    have back : ∀ {G : Flags} {x y : KernelState}, Rel (Efix E kj ks) G x y → Rel E G x y :=
      fun r => ⟨r.view, r.ext.1, r.nip, r.cr2, r.ce, r.user⟩
    dsimp only
    rw [run_bind, run_bind]
    have h3 := Pair.X86.Helpers.Flags_To_Save_On_Exception (σ := KernelData) event vector
      (Efix E kj ks) F a b (Flags.none_le F) rel2
    rcases ea : Flags_To_Save_On_Exception event vector a with ⟨x1, a1⟩
    rcases eb : Flags_To_Save_On_Exception event vector b with ⟨y1, b1⟩
    rw [ea, eb] at h3
    obtain ⟨r1, rel3⟩ := h3
    dsimp only at r1
    subst r1
    cases x1 with
    | error e => exact ⟨rfl, back rel3⟩
    | ok flags =>
    dsimp only
    rw [run_bind, run_bind]
    have h4 := Pair.X86.Helpers.Should_Push_Error_Code (σ := KernelData) event vector
      (Efix E kj ks) _ a1 b1 (Flags.none_le _) rel3
    rcases ea2 : Should_Push_Error_Code event vector a1 with ⟨x2, a2⟩
    rcases eb2 : Should_Push_Error_Code event vector b1 with ⟨y2, b2⟩
    rw [ea2, eb2] at h4
    obtain ⟨r2, rel4⟩ := h4
    dsimp only at r2
    subst r2
    cases x2 with
    | error e => exact ⟨rfl, back (rel4.mono (Flags.le_union_none_err F))⟩
    | ok hasCode =>
    dsimp only
    have rel5 : Rel (Efix E kj ks) F a2 b2 := rel4.mono (Flags.le_union_none2 F)
    refine ⟨rfl, ?_⟩
    refine ⟨?_, ?_, rel5.nip, rel5.cr2, rel5.ce, rel5.user⟩
    · exact congrArg (fun p : X86.State Unit =>
        {p with RIP := returnIp, RFLAGS := flags, Branch_Taken := true}) rel5.view
    · obtain ⟨_, x2, x3⟩ := rel5.ext
      change E (a2.external.setTask tid _) (b2.external.setTask tid _)
      rw [x2, x3]
      exact L.trap hE hc hf hg hp hp' _
  all_goals exact ⟨rfl, thr⟩

theorem deliver_rel {E : KernelData → KernelData → Prop} (L : DeliveryLaws E)
    (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32) (ip : BitVec 64) :
    SRel E (deliverReq ev v) Flags.none (Machine.Platform.deliver ev v err ip) := by
  intro F a b le rel
  rw [Flags.union_none, deliver_eq, run_bind, run_bind]
  by_cases hr : (decide (0 ≤ v) && decide (v < 256)) = true
  · have pa : ∀ s : KernelState,
        (X86.Runtime.assert (decide (0 ≤ v) && decide (v < 256)) :
          SpecM X86.Exception KernelState Unit) s = (.ok (), s) := by
      intro s
      simp only [X86Proofs.assert_eq_ite, hr, ↓reduceIte]
      rfl
    rw [pa, pa]
    dsimp only
    rw [run_bind, run_bind]
    have ga : ∀ s : KernelState, (get : SpecM X86.Exception KernelState KernelState) s = (.ok s, s) :=
      fun _ => rfl
    rw [ga, ga]
    dsimp only
    have cpl : b.CPL = a.CPL := (congrArg (fun p : X86.State Unit => p.CPL) rel.view).symm
    rw [cpl]
    exact deliverBody_rel (error := err) (returnIp := ip) L a.CPL a.external b.external a.CR2 b.CR2
      rel.ext (fun h => rel.cr2 (le.2.1 h)) F a b rel rfl rfl
  · have pa : ∀ s : KernelState,
        (X86.Runtime.assert (decide (0 ≤ v) && decide (v < 256)) :
          SpecM X86.Exception KernelState Unit) s = (.error .assertionFailed, s) := by
      intro s
      simp only [X86Proofs.assert_eq_ite, hr, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [pa, pa]
    exact ⟨rfl, rel.mono (Flags.err_le F)⟩

theorem unimplemented_rel {E : KernelData → KernelData → Prop} (name : String) (c fuzz : Bool) :
    SRel E Flags.none (unimplSet c)
      (Unimplemented_Feature.Binding.call (σ := KernelData) name c fuzz) := by
  cases c
  · exact err_rel _ _ (fun _ => rfl)
  · refine const_rel2 (fun a b => ?_)
    dsimp only [Unimplemented_Feature.Binding.call]
    split <;> rfl


end LinuxUserProofs.Generated
