import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.Timer
import LinuxUserProofs.VM.TimerExpiry

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs

variable {α : Type}

theorem _root_.X86Proofs.DecisionSemantics.StepOk.mono {Decision Event : Type}
    {L : DecisionSemantics Decision Event} {stop : List Event → Bool}
    {productive : Decision → Bool} {obs : L.State → Decision → List α}
    {Holds Holds' : L.State → List Event → List α → Nat → Prop}
    {Done : L.State → List Event → List α → Prop}
    {x : L.State} {evs : List Event} {acc : List α} {b : Nat} {d : Decision}
    (h : L.StepOk stop productive obs Holds Done x evs acc b d)
    (hmono : ∀ y evs acc b, Holds y evs acc b → Holds' y evs acc b) :
    L.StepOk stop productive obs Holds' Done x evs acc b d := by
  unfold DecisionSemantics.StepOk at h ⊢
  split at h
  · trivial
  · exact h
  · rename_i y events _
    cases hs : stop events with
    | true => simp only [hs, ↓reduceIte] at h ⊢; exact h
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨b', hb', hcost⟩ := h
      exact ⟨b', hmono _ _ _ _ hb', hcost⟩

variable {img : Image KernelData} {Allowed : Decision → Prop}
    {obs : KernelState → Decision → List α}

def withTimers (C : Control machine exitStops programDecision productive obs)
    (hcount : ∀ s evs acc n d y events, C.Holds s evs acc n → programDecision d →
      machine.step s d = .next y events → armedCount y.external ≤ armedCount s.external)
    (hstable : ∀ s evs acc n file opened state deadline time,
      C.Holds s evs acc n → s.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds { s with external := expiredKernel s.external file state deadline time }
        evs acc n)
    (hobs : ∀ s file answers, obs s (.trigger file answers) = []) :
    Control machine exitStops NonNetwork productive obs where
  Holds s evs acc b := ∃ n, C.Holds s evs acc n ∧ n + armedCount s.external ≤ b
  Done := C.Done
  step s evs acc b d h nonNetwork := by
    obtain ⟨n, hn, hb⟩ := h
    by_cases hp : programDecision d
    · have hc := C.step s evs acc n d hn hp
      unfold DecisionSemantics.StepOk at hc ⊢
      cases hs : machine.step s d with
      | reject => trivial
      | stuck => rw [hs] at hc; exact hc
      | next y events =>
        rw [hs] at hc
        cases he : exitStops events with
        | true => simpa only [he, ↓reduceIte] using hc
        | false =>
          simp only [he, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          obtain ⟨n', hnext, hcost⟩ := hc
          have hm := hcount s evs acc n d y events hn hp hs
          exact ⟨n' + armedCount y.external, ⟨n', hnext, Nat.le_refl _⟩, by omega⟩
    · have hd : ∃ file answers, d = .trigger file answers := by
        cases d <;> simp_all [programDecision, NonNetwork]
      obtain ⟨file, answers, rfl⟩ := hd
      rcases engine_trigger_every Machine.Profile.platform s file answers with
        hr | ⟨opened, state, deadline, time, hf, ht, hs, hy, hm⟩
      · have hr := machine_step_reject.mpr hr
        simp only [DecisionSemantics.StepOk, hr]
      · have hy := machine_step_next.mpr hy
        have hn' := hstable s evs acc n file opened state deadline time hn hf ht hs
        let y := { s with external := expiredKernel s.external file state deadline time }
        simp only [DecisionSemantics.StepOk, hy, exitStops, List.any_nil,
          Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ⟨n + armedCount y.external, ⟨n, by
          rw [hobs s file answers, List.append_nil]
          exact hn', Nat.le_refl _⟩, by
          simp only [costOf, productive, ↓reduceIte, y]
          omega⟩
  advance s evs acc b h := by
    obtain ⟨n, hn, -⟩ := h
    obtain ⟨decisions, allowed, advances⟩ := C.advance s evs acc n hn
    exact ⟨decisions, fun d mem => (allowed d mem).nonNetwork, advances⟩

theorem agrees_expiredKernel (G : Image.Instrs engineMachine img)
    {x : State img} (ha : Agrees G.lifting x) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    Agrees G.lifting ⟨{ x.machine with external := expiredKernel x.machine.external file state deadline time },
      refreshAll (expiredKernel x.machine.external file state deadline time) x.positions⟩ :=
  ha.expired file state deadline time

theorem agrees_unexpiredKernel {img : Image KernelData} (G : Image.Instrs engineMachine img)
    {s : KernelState} {positions : Tid → Option (Position img)}
    (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) (time : TimeState)
    (ha : Agrees G.lifting ⟨{s with external := expiredKernel s.external file state deadline time}, positions⟩) :
    Agrees G.lifting ⟨s, refreshAll s.external positions⟩ := by
  refine ⟨?_, ?_⟩
  · intro hlift
    have oldLift : Lifted positions := by
      obtain ⟨t, pos, hp⟩ := hlift
      change (positions t).map _ = some pos at hp
      obtain ⟨old, ho, _⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨t, old, ho⟩
    obtain ⟨⟨sid, hcode, htasks⟩, hproc, hsetup⟩ := ha.machine oldLift
    refine ⟨⟨sid, hcode, ?_⟩, hproc.external s.external, hsetup.external s.external⟩
    intro t pos hp
    change (positions t).map _ = some pos at hp
    obtain ⟨old, ho, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact htasks t old ho
  · intro t pos hp
    change (positions t).map _ = some pos at hp
    obtain ⟨old, ho, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hold := ha.tasks t old ho
    cases old with
    | user v =>
      obtain ⟨task, c, htask, hc, hready, hb, hsig, _, hcpl⟩ := hold
      exact ⟨task, c, htask, hc, hready, G.lifting.store s.external hb, hsig, rfl, hcpl⟩
    | kernel r => exact hold

theorem leadEngineFamilyProgram_step (G : Image.Instrs engineMachine img)
    (Holds : KernelState → List Event → List α → Nat → Prop)
    (Done : KernelState → List Event → List α → Prop) (tid : Tid)
    (family : Nat → List Event → List α → Nat → KernelData → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th.cursor.store th →
      ∀ d, programDecision d → machine.StepOk exitStops productive obs Holds Done x.machine evs acc b d)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th.cursor.store th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th'.cursor.store th')
    (hinclude : ∀ x evs acc b th k, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → NoExternalZombie x.machine.external → k ≤ b →
      family k evs acc (b-k) th.cursor.store th → Holds x.machine evs acc b)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (x : State img) (evs : List Event) (acc : List α) (b : Nat)
    (th : Thread KernelData) (k : Nat) (ha : Agrees G.lifting x)
    (hrun : Running x tid th) (halone : OnlyTask x.machine tid)
    (hzombies : NoExternalZombie x.machine.external) (hk : k ≤ b)
    (hfam : family k evs acc (b-k) th.cursor.store th)
    (d : Decision) (hd : programDecision d) :
    machine.StepOk exitStops productive obs Holds Done x.machine evs acc b d := by
  cases k with
    | zero =>
      exact hterminal x evs acc b th ha hrun halone hfam d hd
    | succ k =>
      obtain ⟨th', hs, hrest⟩ := hnext k evs acc (b-(k+1)) th hfam
      unfold DecisionSemantics.StepOk
      rcases ha.lone_running G hrun halone hs d with hrej | ⟨rfl, hvm⟩ |
        ⟨inputs, y, rfl, hvm, hrun', hy, halone', same⟩ | ⟨file, answers, rfl, -⟩ |
        ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [machine_step_reject.mpr (step_reject.mp hrej)]; trivial
      · rw [advance_of_vm hvm]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte,
          List.append_nil, hschedObs]
        exact ⟨b, hinclude x evs acc b th (k+1) ha hrun halone hzombies hk hfam,
          by simp [costOf, productive]⟩
      · rw [advance_of_vm hvm]
        simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte,
          List.append_nil, hrunObs]
        refine ⟨b-1, hinclude y evs acc (b-1) th' k hy hrun' halone'
          (hzombies.of_processes same.processes) (by omega) ?_, ?_⟩
        · rwa [show b-1-k=b-(k+1) by omega]
        · simp only [costOf, productive, ↓reduceIte]; omega
      · exact hd.elim
      · rw [machine_step_reject.mpr (engine_reap_noExternalZombie pid hzombies)]; trivial
      · exact hd.elim
      · exact hd.elim

def leadEngineFamilyProgram (G : Image.Instrs engineMachine img)
    (C : Control machine exitStops programDecision productive obs) (tid : Tid)
    (family : Nat → List Event → List α → Nat → KernelData → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th.cursor.store th →
      C.Holds x.machine evs acc b)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th.cursor.store th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th'.cursor.store th')
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
 :
    Control machine exitStops programDecision productive obs :=
  {
    Holds s evs acc b := C.Holds s evs acc b ∨
      ∃ x : State img, x.machine = s ∧ Agrees G.lifting x ∧
        ∃ th k, Running x tid th ∧ OnlyTask x.machine tid ∧
          NoExternalZombie x.machine.external ∧ k ≤ b ∧
          family k evs acc (b-k) th.cursor.store th
    Done := C.Done
    step s evs acc b d hx hd := by
      rcases hx with hc | ⟨x, rfl, ha, th, k, hrun, halone, hzombies, hk, hfam⟩
      · exact DecisionSemantics.StepOk.mono (C.step s evs acc b d hc hd) fun _ _ _ _ h => .inl h
      · exact leadEngineFamilyProgram_step G _ C.Done tid family
          (fun x evs acc b th ha hrun halone hf d hd =>
            DecisionSemantics.StepOk.mono (C.step _ _ _ _ _ (hterminal x evs acc b th ha hrun halone hf) hd)
              (fun _ _ _ _ h => .inl h))
          hnext
          (fun x evs acc b th k ha hrun halone hzombies hk hf =>
            .inr ⟨x, rfl, ha, th, k, hrun, halone, hzombies, hk, hf⟩)
          hrunObs hschedObs x evs acc b th k ha hrun halone hzombies hk hfam d hd
    advance s evs acc b hx := by
      rcases hx with hc | ⟨x, rfl, ha, th, k, hrun, halone, -, hk, hfam⟩
      · exact C.advance _ _ _ _ hc
      · cases k with
        | zero => exact C.advance _ _ _ _ (hterminal x evs acc b th ha hrun halone hfam)
        | succ k =>
          obtain ⟨th', hs, -⟩ := hnext k evs acc (b-(k+1)) th hfam
          obtain ⟨y, hvm, -, -⟩ := G.run_step hs ha hrun {}
          exact DecisionSemantics.advancesFrom_step _ _ _ (d := .run {}) trivial (advance_of_vm hvm)
            (.inl rfl) }

theorem leadEngineFamilyProgram_count (G : Image.Instrs engineMachine img)
    (C : Control machine exitStops programDecision productive obs) (tid : Tid)
    (family : Nat → List Event → List α → Nat → KernelData → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th.cursor.store th →
      C.Holds x.machine evs acc b)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th.cursor.store th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th'.cursor.store th')
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (hcount : ∀ s evs acc n d y events, C.Holds s evs acc n → programDecision d →
      machine.step s d = .next y events → armedCount y.external ≤ armedCount s.external)
 :
    ∀ s evs acc n d y events, (leadEngineFamilyProgram G C tid family hterminal hnext hrunObs hschedObs).Holds s evs acc n →
      programDecision d → machine.step s d = .next y events →
      armedCount y.external ≤ armedCount s.external := by
  intro s evs acc b d y events hx hd hengine
  rcases hx with hc | ⟨x, rfl, ha, th, k, hrun, halone, hzombies, hk, hfam⟩
  · exact hcount s evs acc b d y events hc hd hengine
  · cases k with
    | zero =>
      exact hcount _ _ _ _ _ _ _ (hterminal x evs acc b th ha hrun halone hfam) hd hengine
    | succ k =>
      obtain ⟨th', hs, -⟩ := hnext k evs acc (b-(k+1)) th hfam
      rcases ha.lone_running G hrun halone hs d with hr | ⟨rfl, hvm⟩ |
        ⟨inputs, z, rfl, hvm, -, -, -, same⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
      · rw [machine_step_reject.mpr (step_reject.mp hr)] at hengine
        cases hengine
      · rw [advance_of_vm hvm] at hengine
        cases hengine
        exact Nat.le_refl _
      · rw [advance_of_vm hvm] at hengine
        cases hengine
        unfold armedCount armedTimers
        rw [same.openFiles]
        exact Nat.le_refl _
      · exact hd.elim
      · rw [machine_step_reject.mpr (engine_reap_noExternalZombie pid hzombies)] at hengine
        cases hengine
      · exact hd.elim
      · exact hd.elim

theorem leadEngineFamilyProgram_stable (G : Image.Instrs engineMachine img)
    (C : Control machine exitStops programDecision productive obs) (tid : Tid)
    (family : Nat → List Event → List α → Nat → KernelData → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th.cursor.store th →
      C.Holds x.machine evs acc b)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th.cursor.store th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th'.cursor.store th')
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (hstable : ∀ s evs acc n file opened state deadline time,
      C.Holds s evs acc n → s.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds { s with external := expiredKernel s.external file state deadline time } evs acc n)
    (hsegment : ∀ k evs acc b th file opened state deadline time,
      family k evs acc b th.cursor.store th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      family k evs acc b (expiredKernel th.cursor.store file state deadline time)
        (th.withStore (expiredKernel th.cursor.store file state deadline time)))
 :
    ∀ s evs acc n file opened state deadline time,
      (leadEngineFamilyProgram G C tid family hterminal hnext hrunObs hschedObs).Holds s evs acc n →
      s.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      (leadEngineFamilyProgram G C tid family hterminal hnext hrunObs hschedObs).Holds
        { s with external := expiredKernel s.external file state deadline time } evs acc n := by
  intro s evs acc b file opened state deadline time hx hf ht hs
  rcases hx with hc | ⟨x, rfl, ha, th, k, hrun, halone, hzombies, hk, hfam⟩
  · exact Or.inl (hstable s evs acc b file opened state deadline time hc hf ht hs)
  · let mem := expiredKernel x.machine.external file state deadline time
    let y : State img := ⟨{ x.machine with external := mem }, refreshAll mem x.positions⟩
    have hstore : th.cursor.store = x.machine.external := by
      obtain ⟨task, htask, huser⟩ := hrun.user
      exact ((ha.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
    have hfam' := hsegment k evs acc (b-k) th file opened state deadline time hfam
      (by rw [hstore]; exact hf) ht hs
    rw [hstore] at hfam'
    have hy : Agrees G.lifting y := agrees_expiredKernel G ha file state deadline time
    have hrun' : Running y tid (th.withStore mem) :=
      ⟨hrun.current, by simp only [y, refreshAll, hrun.position, Option.map_some,
        Position.refresh_user], hrun.user⟩
    exact Or.inr ⟨y, rfl, hy, th.withStore mem, k, hrun', halone, hzombies.of_processes rfl, hk,
      hfam'⟩

def leadEngineFamily (G : Image.Instrs engineMachine img)
    (C : Control machine exitStops programDecision productive obs) (tid : Tid)
    (family : Nat → List Event → List α → Nat → KernelData → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th.cursor.store th →
      C.Holds x.machine evs acc b)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th.cursor.store th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th'.cursor.store th')
    (hcount : ∀ s evs acc n d y events, C.Holds s evs acc n → programDecision d →
      machine.step s d = .next y events → armedCount y.external ≤ armedCount s.external)
    (hstable : ∀ s evs acc n file opened state deadline time,
      C.Holds s evs acc n → s.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds { s with external := expiredKernel s.external file state deadline time } evs acc n)
    (hsegment : ∀ k evs acc b th file opened state deadline time,
      family k evs acc b th.cursor.store th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      family k evs acc b (expiredKernel th.cursor.store file state deadline time)
        (th.withStore (expiredKernel th.cursor.store file state deadline time)))
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (htriggerObs : ∀ s file answers, obs s (.trigger file answers) = []) :
    Control machine exitStops NonNetwork productive obs :=
  withTimers (leadEngineFamilyProgram G C tid family hterminal hnext hrunObs hschedObs)
    (leadEngineFamilyProgram_count G C tid family hterminal hnext hrunObs hschedObs hcount)
    (leadEngineFamilyProgram_stable G C tid family hterminal hnext hrunObs hschedObs hstable hsegment) htriggerObs

theorem leadEngineFamilyProgram_steps (G : Image.Instrs engineMachine img)
    (C : Control machine exitStops programDecision productive obs) (tid : Tid)
    (himage : ∀ f F label body, img.func f = some F → F.blocks label = some body →
      ExpiryLocal img.code body)
    (Target : List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Target evs acc b th → C.Holds x.machine evs acc b)
    (htarget : ∀ evs acc b th file state deadline time, Target evs acc b th →
      Target evs acc b (th.withStore (expiredKernel th.cursor.store file state deadline time)))
    (hcount : ∀ s evs acc n d y events, C.Holds s evs acc n → programDecision d →
      machine.step s d = .next y events → armedCount y.external ≤ armedCount s.external)
    (hstable : ∀ s evs acc n file opened state deadline time,
      C.Holds s evs acc n → s.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds { s with external := expiredKernel s.external file state deadline time } evs acc n)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
 :
    ∃ D : Control machine exitStops programDecision productive obs,
      D.Done = C.Done ∧
      (∀ s evs acc n d y events, D.Holds s evs acc n → programDecision d →
        machine.step s d = .next y events → armedCount y.external ≤ armedCount s.external) ∧
      (∀ s evs acc n file opened state deadline time,
        D.Holds s evs acc n → s.external.openFiles.openFiles.get? file = some opened →
        opened.target = .timerfd state → state.timer = .armed deadline →
        D.Holds { s with external := expiredKernel s.external file state deadline time } evs acc n) ∧
      ∀ x evs acc b th u k, Agrees G.lifting x → Running x tid th →
        OnlyTask x.machine tid → NoExternalZombie x.machine.external →
        ExpiryLocal img.code th.cursor.body → StepsN img k th u → Target evs acc b u →
        D.Holds x.machine evs acc (b + k) := by
  let family := fun k evs acc b (_ : KernelData) (th : Thread KernelData) =>
    ExpiryLocal img.code th.cursor.body ∧ ∃ u, StepsN img k th u ∧ Target evs acc b u
  have terminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th.cursor.store th →
      C.Holds x.machine evs acc b := by
    intro x evs acc b th ha hr ho h
    obtain ⟨_, u, hs, ht⟩ := h
    cases hs
    exact hterminal x evs acc b th ha hr ho ht
  have next : ∀ k evs acc b th, family (k+1) evs acc b th.cursor.store th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th'.cursor.store th' := by
    intro k evs acc b th h
    obtain ⟨hl, u, hs, ht⟩ := h
    cases hs with
    | @succ _ _ mid _ step rest =>
      have keep := (thread_step_expiredKernel himage hl step 0 {}
        ⟨.monotonic, 0⟩ default).2.1
      exact ⟨mid, step, keep, u, rest, ht⟩
  have expire : ∀ k evs acc b th file opened state deadline time,
      family k evs acc b th.cursor.store th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      family k evs acc b (expiredKernel th.cursor.store file state deadline time)
        (th.withStore (expiredKernel th.cursor.store file state deadline time)) := by
    intro k evs acc b th file opened state deadline time h _ _ _
    obtain ⟨hl, u, hs, ht⟩ := h
    exact ⟨hl, _, (stepsN_expiredKernel himage hl hs file state deadline time).1,
      htarget evs acc b u file state deadline time ht⟩
  refine ⟨leadEngineFamilyProgram G C tid family terminal next hrunObs hschedObs, rfl,
    leadEngineFamilyProgram_count G C tid family terminal next hrunObs hschedObs hcount,
    leadEngineFamilyProgram_stable G C tid family terminal next hrunObs hschedObs hstable expire, ?_⟩
  intro x evs acc b th u k ha hr ho hz hl hs ht
  refine .inr ⟨x, rfl, ha, th, k, hr, ho, hz, by omega, hl, u, hs, ?_⟩
  simpa only [Nat.add_sub_cancel] using ht

theorem leadEngineFamily_steps (G : Image.Instrs engineMachine img)
    (C : Control machine exitStops programDecision productive obs) (tid : Tid)
    (himage : ∀ f F label body, img.func f = some F → F.blocks label = some body →
      ExpiryLocal img.code body)
    (Target : List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Target evs acc b th → C.Holds x.machine evs acc b)
    (htarget : ∀ evs acc b th file state deadline time, Target evs acc b th →
      Target evs acc b (th.withStore (expiredKernel th.cursor.store file state deadline time)))
    (hcount : ∀ s evs acc n d y events, C.Holds s evs acc n → programDecision d →
      machine.step s d = .next y events → armedCount y.external ≤ armedCount s.external)
    (hstable : ∀ s evs acc n file opened state deadline time,
      C.Holds s evs acc n → s.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds { s with external := expiredKernel s.external file state deadline time } evs acc n)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (htriggerObs : ∀ s file answers, obs s (.trigger file answers) = []) :
    ∃ D : Control machine exitStops NonNetwork productive obs,
      D.Done = C.Done ∧
      ∀ x evs acc b th u k, Agrees G.lifting x → Running x tid th →
        OnlyTask x.machine tid → NoExternalZombie x.machine.external →
        ExpiryLocal img.code th.cursor.body → StepsN img k th u → Target evs acc b u →
        D.Holds x.machine evs acc (b + k + armedCount x.machine.external) := by
  obtain ⟨D, hd, hc, he, hi⟩ := leadEngineFamilyProgram_steps G C tid himage Target
    hterminal htarget hcount hstable hrunObs hschedObs
  refine ⟨withTimers D hc he htriggerObs, hd, ?_⟩
  intro x evs acc b th u k ha hr ho hz hl hs ht
  exact ⟨b+k, hi x evs acc b th u k ha hr ho hz hl hs ht, Nat.le_refl _⟩

end LinuxUserProofs.VM
