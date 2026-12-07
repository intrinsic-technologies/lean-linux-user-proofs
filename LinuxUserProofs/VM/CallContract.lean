import LinuxUserProofs.VM.CallSteps
import LinuxUserProofs.VM.StoreFaultThread

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine

structure CallsSpec (mayFault : Bool := false) where
  Ctx : Type
  pre : Ctx → CFG.Values Value Reg.count → KernelData → Prop
  post : Ctx → CFG.Output Value KernelData Reg.count → List (KernelState × Decision) → Prop
  exit : Ctx → Tid → Thread KernelData → List (KernelState × Decision) → Prop :=
    fun _ _ _ _ => False
  size : Ctx → Nat := fun _ => 0
  fault : Knows → Ctx → Tid → Thread KernelData → List (KernelState × Decision) → Prop :=
    fun _ _ _ _ _ => False
  faultMap : Option Knows := none

def CallsSpec.StoreFaultEvidence {mayFault : Bool} (S : CallsSpec mayFault) (K : Knows) (img : Image KernelData)
    (tid : Tid) (u : Thread KernelData) : Prop :=
  match S.faultMap with
  | none => Nonempty (StoreFaultThread K img tid u)
  | some R => Nonempty (StoreFaultThread K img tid u) ∨ Nonempty (StoreFaultThread R img tid u)

theorem CallsSpec.StoreFaultEvidence.of_current {S : CallsSpec true} {K img tid u}
    (h : Nonempty (StoreFaultThread K img tid u)) : S.StoreFaultEvidence K img tid u := by
  unfold CallsSpec.StoreFaultEvidence
  split
  · exact h
  · exact .inl h

theorem CallsSpec.StoreFaultEvidence.resolve {S : CallsSpec true} {K img tid u}
    (h : S.StoreFaultEvidence K img tid u) (represented : ∀ R, S.faultMap = some R → R = K) :
    Nonempty (StoreFaultThread K img tid u) := by
  unfold CallsSpec.StoreFaultEvidence at h
  split at h
  · exact h
  · rename_i R selected
    obtain rfl := represented R selected
    exact h.elim id id

def callsObserved {α : Type} (obs : KernelState → Decision → List α)
    (rs : List (KernelState × Decision)) : List α :=
  rs.flatMap fun r => obs r.1 r.2

def CallsEnd {mayFault : Bool} (img : Image KernelData) (S : CallsSpec mayFault) (c : S.Ctx) (s : List (Frame KernelData))
    (tid : Tid) {α : Type} (obs : KernelState → Decision → List α) (acc acc' : List α)
    (u : Thread KernelData) (K : Knows := fun _ => []) : Prop :=
  let ordinary :=
    (∃ F o rs, img.func u.fn = some F ∧ ¬ (u.index + 1 < (F.counts u.label).length) ∧
      u.stack = s ∧ u.cursor.finish (dialect img.code) = .returned o ∧ S.post c o rs ∧
      acc' = acc ++ callsObserved obs rs) ∨
    ((ExitThread img tid (fun _ _ => True) u ∨ HltThread img tid (fun _ => True) u) ∧
      ∃ rs, S.exit c tid u rs ∧ acc' = acc ++ callsObserved obs rs)
  bif mayFault then
    ordinary ∨ (S.StoreFaultEvidence K img tid u ∧
      ∃ rs, S.fault K c tid u rs ∧ acc' = acc ++ callsObserved obs rs)
  else ordinary

theorem CallsEnd.of_storeFault {K : Knows} {img : Image KernelData} {S : CallsSpec true} {c : S.Ctx}
    {s : List (Frame KernelData)} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc acc' : List α} {u : Thread KernelData} {rs}
    (h : StoreFaultThread K img tid u) (fault : S.fault K c tid u rs)
    (observed : acc' = acc ++ callsObserved obs rs) : CallsEnd img S c s tid obs acc acc' u K :=
  .inr ⟨.of_current ⟨h⟩, rs, fault, observed⟩

theorem CallsEnd.of_representedStoreFault {K R : Knows} {img : Image KernelData} {S : CallsSpec true}
    {c : S.Ctx} {s : List (Frame KernelData)} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc acc' : List α} {u : Thread KernelData} {rs}
    (represented : S.faultMap = some R) (h : StoreFaultThread R img tid u)
    (fault : S.fault K c tid u rs) (observed : acc' = acc ++ callsObserved obs rs) :
    CallsEnd img S c s tid obs acc acc' u K := by
  refine .inr ⟨?_, rs, fault, observed⟩
  unfold CallsSpec.StoreFaultEvidence
  rw [represented]
  exact .inr ⟨h⟩

theorem CallsEnd.of_returnThread {K : Knows} {mayFault : Bool} {img : Image KernelData}
    {S : CallsSpec mayFault} {c : S.Ctx} {s : List (Frame KernelData)} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc acc' : List α} {u : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count} {rs}
    (h : ReturnThread img s o u) (post : S.post c o rs)
    (observed : acc' = acc ++ callsObserved obs rs) : CallsEnd img S c s tid obs acc acc' u K := by
  obtain ⟨F, hf, last, hs, hout⟩ := h
  cases mayFault
  · exact .inl ⟨F, o, rs, hf, last, hs, hout, post, observed⟩
  · exact .inl (.inl ⟨F, o, rs, hf, last, hs, hout, post, observed⟩)

private theorem stuck_finish_ne_kernel {img : Image KernelData} {t : Thread KernelData}
    (hf : t.cursor.finish (dialect img.code) = .stuck) {a m r} :
    t.step img ≠ .kernel a m r := by
  intro h
  obtain ⟨F, hF⟩ := Thread.step_func h (by simp)
  by_cases hl : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hF hl] at h
    split at h <;> contradiction
  · rw [Thread.step_last hF hl, hf, Thread.transfer_stuck] at h
    contradiction

theorem CallsEnd.not_callSteps_of_stuck {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {tid : Tid} {α : Type} {obs : KernelState → Decision → List α} {S : CallsSpec} {c : S.Ctx}
    {s : List (Frame KernelData)} {base acc : List α} {n} {t : Thread KernelData}
    (hf : t.cursor.finish (dialect img.code) = .stuck) :
    ¬CallSteps L tid obs ExpiryKeeps (CallsEnd (K := K) img S c s tid obs base) n acc t := by
  intro h
  induction h with
  | stop he =>
    rcases he with ⟨_, _, _, _, _, _, ret, _⟩ | ⟨exit | hlt, _⟩
    · rw [hf] at ret
      contradiction
    · obtain ⟨_, _, _, _, _, _, _, kernel, _⟩ := exit
      exact stuck_finish_ne_kernel hf kernel
    · obtain ⟨_, _, _, _, _, _, kernel, _⟩ := hlt
      exact stuck_finish_ne_kernel hf kernel
  | @step _ _ u v step _ ih =>
    obtain ⟨F, hF⟩ := Thread.step_func step (by simp)
    by_cases hl : u.index + 1 < (F.counts u.label).length
    · rw [Thread.step_inside hF hl] at step
      split at step
      · rename_i cur hadv
        cases step
        exact ih ((CFG.Cursor.finish_of_advance hadv).trans hf)
      · contradiction
    · rw [Thread.step_last hF hl, hf, Thread.transfer_stuck] at step
      contradiction
  | call _ _ hs _ _ _ _ _ => exact stuck_finish_ne_kernel hf hs

theorem CallsEnd.returnOrStop {img : Image KernelData} {S : CallsSpec} {c : S.Ctx}
    {s : List (Frame KernelData)} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {acc acc' : List α} {u : Thread KernelData} (h : CallsEnd img S c s tid obs acc acc' u) :
    (∃ o rs, ReturnThread img s o u ∧ S.post c o rs ∧ acc' = acc ++ callsObserved obs rs) ∨
      ((ExitThread img tid (fun _ _ => True) u ∨ HltThread img tid (fun _ => True) u) ∧
        ∃ rs, S.exit c tid u rs ∧ acc' = acc ++ callsObserved obs rs) := by
  rcases h with ⟨F, o, rs, hf, last, hs, hout, post, observed⟩ | stop
  · exact .inl ⟨o, rs, ⟨F, hf, last, hs, hout⟩, post, observed⟩
  · exact .inr stop

theorem TaskAlone.enterFn {img : Image KernelData} {tid : Tid} {f : Sym} {args : CFG.Values Value Reg.count}
    {m : KernelData} {s : List (Frame KernelData)} {t : Thread KernelData}
    (h : Thread.enterFn img f args m s = some t) (alone : TaskAlone m tid) :
    TaskAlone t.cursor.store tid := by
  obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some h
  exact alone

def CallsSegment {img : Image KernelData} {K : Knows} {α : Type} (L : Lifting img K) (tid : Tid)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (n : Nat)
    (acc : List α) (t : Thread KernelData) : Prop :=
  ∃ Inv, CallsProgress L tid obs Q Inv ∧ (ExpiryLocalImage img → CallsExpiryKept Inv) ∧ Inv n acc t

def CallsBudgetAt {mayFault : Bool} (img : Image KernelData) (f : Sym) (S : CallsSpec mayFault) (limit N : Nat) : Prop :=
  ∀ c args m, S.size c ≤ limit → S.pre c args m → ∀ s : List (Frame KernelData),
    ∃ t : Thread KernelData, Thread.enterFn img f args m s = some t ∧
      ∀ (K : Knows) (L : Lifting img K) (tid : Tid), m.current = some tid → TaskAlone m tid →
        ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
          CallsSegment L tid obs (CallsEnd (K := K) img S c s tid obs acc) N acc t

structure CallsTaskEntry (m : KernelData) (tid : Tid) : Prop where
  current : m.current = some tid
  alone : TaskAlone m tid

theorem CallsTaskEntry.of_tasks {m m' : KernelData} {tid : Tid} (h : CallsTaskEntry m tid)
    (current : m'.current = m.current) (tasks : m'.tasks = m.tasks) : CallsTaskEntry m' tid :=
  ⟨current.trans h.current, h.alone.of_tasks tasks⟩

theorem CallsBudgetAt.of_entry {img : Image KernelData} {m : KernelData}
    {P : ∀ K, Lifting img K → Tid → Prop}
    (run : ∀ K L tid, CallsTaskEntry m tid → P K L tid) :
    ∀ K L tid, m.current = some tid → TaskAlone m tid → P K L tid :=
  fun K L tid current alone => run K L tid ⟨current, alone⟩

def SatisfiesCalls {mayFault : Bool} (img : Image KernelData) (f : Sym) (S : CallsSpec mayFault) : Prop :=
  ∀ limit, ∃ N, CallsBudgetAt img f S limit N

noncomputable def callsBudget {mayFault : Bool} (img : Image KernelData) (f : Sym) (S : CallsSpec mayFault) (limit : Nat) :
    Nat := by
  classical
  exact if h : SatisfiesCalls img f S then (h limit).choose else 0

theorem SatisfiesCalls.budget {img : Image KernelData} {f : Sym} {S : CallsSpec}
    (h : SatisfiesCalls img f S) (limit : Nat) :
    CallsBudgetAt img f S limit (callsBudget img f S limit) := by
  classical
  simpa only [callsBudget, dite_eq_left h] using (h limit).choose_spec

theorem SatisfiesCalls.callSteps_mayFault {mayFault : Bool} {img : Image KernelData} {f : Sym}
    {S : CallsSpec mayFault}
    (h : SatisfiesCalls img f S) {c : S.Ctx} {args : CFG.Values Value Reg.count} {m : KernelData}
    (hpre : S.pre c args m) {s : List (Frame KernelData)} {t : Thread KernelData}
    (ht : Thread.enterFn img f args m s = some t) :
    ∃ N, ∀ (K : Knows) (L : Lifting img K) (tid : Tid), m.current = some tid → TaskAlone m tid →
      ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
        CallSteps L tid obs ExpiryKeeps (CallsEnd (K := K) img S c s tid obs acc) N acc t := by
  obtain ⟨N, hb⟩ := h (S.size c)
  obtain ⟨u, hu, hN⟩ := hb c args m (Nat.le_refl _) hpre s
  have eq : u = t := Option.some.inj (hu.symm.trans ht)
  subst u
  refine ⟨N, fun K L tid hcur halone α obs acc => ?_⟩
  obtain ⟨Inv, hprogress, _, hstart⟩ := hN K L tid hcur halone α obs acc
  exact hprogress.callSteps N acc t hstart

theorem SatisfiesCalls.callSteps {img : Image KernelData} {f : Sym} {S : CallsSpec}
    (h : SatisfiesCalls img f S) {c : S.Ctx} {args : CFG.Values Value Reg.count} {m : KernelData}
    (hpre : S.pre c args m) {s : List (Frame KernelData)} {t : Thread KernelData}
    (ht : Thread.enterFn img f args m s = some t) :
    ∃ N, ∀ (K : Knows) (L : Lifting img K) (tid : Tid), m.current = some tid → TaskAlone m tid →
      ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
        CallSteps L tid obs ExpiryKeeps (CallsEnd (K := K) img S c s tid obs acc) N acc t :=
  h.callSteps_mayFault hpre ht

def LeadInvariantHolds {img : Image KernelData} {G : Image.Instrs engineMachine img} {α : Type}
    {obs : KernelState → Decision → List α} (C : ProcessControl G.lifting programDecision obs)
    (tid : Tid) (Inv : List Event → Nat → Nat → List α → Thread KernelData → Prop)
    (x : State img) (evs : List Event) (acc : List α) (budget : Nat) : Prop :=
  C.Holds x evs acc budget ∨ NoExternalZombie x.machine.external ∧
    ((∃ th b n, budget = b + n ∧ Running x tid th ∧ OnlyTask x.machine tid ∧ Inv evs b n acc th) ∨
     ∃ b n, budget = b + (n + 1) ∧ PendingCalls G.lifting tid obs ExpiryKeeps (Inv evs b n) acc x)

section LeadInvariantHolds

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {α : Type}
  {obs : KernelState → Decision → List α} {C : ProcessControl G.lifting programDecision obs}
  {tid : Tid} {Inv : List Event → Nat → Nat → List α → Thread KernelData → Prop}
  {x : State img} {evs : List Event} {acc : List α}

theorem LeadInvariantHolds.control {budget : Nat} (h : C.Holds x evs acc budget) :
    LeadInvariantHolds C tid Inv x evs acc budget :=
  .inl h

theorem LeadInvariantHolds.running {th : Thread KernelData} {b n : Nat}
    (zombie : NoExternalZombie x.machine.external) (running : Running x tid th)
    (only : OnlyTask x.machine tid) (inv : Inv evs b n acc th) :
    LeadInvariantHolds C tid Inv x evs acc (b + n) :=
  .inr ⟨zombie, .inl ⟨th, b, n, rfl, running, only, inv⟩⟩

theorem LeadInvariantHolds.pending {b n : Nat} (zombie : NoExternalZombie x.machine.external)
    (pending : PendingCalls G.lifting tid obs ExpiryKeeps (Inv evs b n) acc x) :
    LeadInvariantHolds C tid Inv x evs acc (b + (n + 1)) :=
  .inr ⟨zombie, .inr ⟨b, n, rfl, pending⟩⟩

theorem LeadInvariantHolds.cases {budget : Nat} {motive : Prop}
    (h : LeadInvariantHolds C tid Inv x evs acc budget)
    (control : C.Holds x evs acc budget → motive)
    (running : ∀ th b n, budget = b + n → NoExternalZombie x.machine.external →
      Running x tid th → OnlyTask x.machine tid → Inv evs b n acc th → motive)
    (pending : ∀ b n, budget = b + (n + 1) → NoExternalZombie x.machine.external →
      PendingCalls G.lifting tid obs ExpiryKeeps (Inv evs b n) acc x → motive) : motive := by
  rcases h with hc | ⟨hz, ⟨th, b, n, eq, hr, ho, hi⟩ | ⟨b, n, eq, hp⟩⟩
  · exact control hc
  · exact running th b n eq hz hr ho hi
  · exact pending b n eq hz hp

end LeadInvariantHolds

def LeadInvariantWithTimers : Prop :=
  ∀ {img : Image KernelData} (G : Image.Instrs engineMachine img) {α : Type}
    {obs : KernelState → Decision → List α} (C : ProcessControl G.lifting programDecision obs)
    (tid : Tid) (Q : List Event → Nat → List α → Thread KernelData → Prop)
    (Inv : List Event → Nat → Nat → List α → Thread KernelData → Prop),
    (∀ evs b, CallsInvariant G.lifting tid obs (Q evs b) (Inv evs b)) →
    (∀ x evs acc b th, Agrees G.lifting x → Running x tid th → OnlyTask x.machine tid →
      Q evs b acc th → C.Holds x evs acc b) →
    (∀ s inputs, obs s (.run inputs) = []) →
    (∀ s t, obs s (.schedule t) = []) →
    C.CountKept → C.ExpiryKept →
    ∃ D : ProcessControl G.lifting programDecision obs,
      D.Done = C.Done ∧ D.CountKept ∧ D.ExpiryKept ∧
      ∀ x evs acc budget, D.Holds x evs acc budget ↔ LeadInvariantHolds C tid Inv x evs acc budget

namespace Sanity

def armedDeadline : Deadline := ⟨.monotonic, 1⟩

def armedState : Timerfd.State := { timer := .armed armedDeadline }

def armedTimer : OpenFile := ⟨.timerfd armedState, 0, 0⟩

def armedTimerKernel : KernelData :=
  { openFiles := { openFiles := (∅ : Std.TreeMap OpenFileId OpenFile compare).insert 0 armedTimer,
                   nextOpenFile := 1 } }

theorem armedTimerKernel_get : armedTimerKernel.openFiles.openFiles.get? 0 = some armedTimer := by
  simp [armedTimerKernel]

end Sanity

open Sanity

theorem armedTimerKernel_armed : ¬ NoArmedTimer armedTimerKernel :=
  fun h => h 0 armedTimer armedState armedDeadline armedTimerKernel_get rfl rfl

theorem expiryKeeps_currentQuiet : ExpiryKeeps CurrentQuiet :=
  fun _ file _ state deadline time _ _ _ h => currentQuiet_expiredKernel h file state deadline time

namespace Sanity

def monotonicReadState : TimeState :=
  { observations := (∅ : Std.TreeMap Clock TimeSpec compare).insert .monotonic ⟨0, 0⟩ }

end Sanity

theorem not_expiryKeeps_clockUnread :
    ¬ ExpiryKeeps fun k => k.time.observations.isEmpty = true := by
  intro h
  have := h armedTimerKernel 0 armedTimer armedState armedDeadline monotonicReadState
    armedTimerKernel_get rfl rfl (by simp [armedTimerKernel])
  change (expiredKernel armedTimerKernel 0 armedState armedDeadline
    monotonicReadState).time.observations.isEmpty = true at this
  rw [(expiredKernel_kept armedTimerKernel 0 armedState armedDeadline monotonicReadState).2.2.2.2.2.2.2.2]
    at this
  exact absurd this (by decide)

namespace Sanity

def userTask : Task := { process := ⟨1⟩, phase := .user }

def loneTaskKernel : KernelData :=
  { tasks := Std.TreeMap.empty.insert ⟨1⟩ userTask, current := some ⟨1⟩ }

def twoTaskKernel : KernelData :=
  { loneTaskKernel with tasks := loneTaskKernel.tasks.insert ⟨2⟩ userTask }

end Sanity

theorem taskAlone_loneTaskKernel : TaskAlone loneTaskKernel ⟨1⟩ := by
  intro t' task found
  revert found
  by_cases e : t' = ⟨1⟩
  · exact fun _ => e
  · simp [loneTaskKernel, KernelData.task?, Std.TreeMap.getElem?_insert, e]
    exact fun same => absurd same.symm e

theorem not_taskAlone_twoTaskKernel (tid : Tid) : ¬ TaskAlone twoTaskKernel tid := by
  intro h
  have one := h ⟨1⟩ userTask rfl
  have two := h ⟨2⟩ userTask rfl
  exact absurd (one.trans two.symm) (by decide)

theorem callsEntry_loneTaskKernel : CallsTaskEntry loneTaskKernel ⟨1⟩ :=
  ⟨rfl, taskAlone_loneTaskKernel⟩

theorem not_callsEntry_twoTaskKernel (tid : Tid) : ¬ CallsTaskEntry twoTaskKernel tid :=
  fun h => not_taskAlone_twoTaskKernel tid h.alone

end LinuxUserProofs.VM
