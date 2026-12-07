import LinuxUserProofs.VM.TimerControl

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs

variable {α : Type} {img : Image KernelData} {K : Knows} {L : Lifting img K}
  {obs : KernelState → Decision → List α}

def ExpiryLocalImage (img : Image KernelData) : Prop :=
  ∀ f F b body, img.func f = some F → F.blocks b = some body → ExpiryLocal img.code body

theorem ExpiryLocalImage.enterFn (h : ExpiryLocalImage img) {f args m s t}
    (ht : Thread.enterFn img f args m s = some t) : ExpiryLocal img.code t.cursor.body := by
  obtain ⟨F, body, hf, hb, rfl⟩ := Thread.enterFn_eq_some ht
  exact h f F F.entry body hf hb

def ProcessControl.CountKept (C : ProcessControl L programDecision obs) : Prop :=
  ∀ x evs acc n d y events, Agrees L x → C.Holds x evs acc n → programDecision d →
    (linuxUserVM img K).step x d = .next y events →
    armedCount y.machine.external ≤ armedCount x.machine.external

def ArmedTimer (k : KernelData) (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline) :
    Prop :=
  ∃ opened : OpenFile, k.openFiles.openFiles.get? file = some opened ∧
    opened.target = .timerfd state ∧ state.timer = .armed deadline

theorem ArmedTimer.intro {k : KernelData} {file : OpenFileId} {opened : OpenFile}
    {state : Timerfd.State} {deadline : Deadline} (found : k.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd state) (armed : state.timer = .armed deadline) :
    ArmedTimer k file state deadline :=
  ⟨opened, found, target, armed⟩

theorem ArmedTimer.timersExpired {k k' : KernelData} {file : OpenFileId} {state : Timerfd.State}
    {deadline : Deadline} (h : ArmedTimer k file state deadline) (time : TimeState)
    (rest : TimersExpired (expiredKernel k file state deadline time) k') : TimersExpired k k' := by
  obtain ⟨_, found, target, armed⟩ := h
  exact .expire time found target armed rest

def ProcessControl.ExpiryKept (C : ProcessControl L programDecision obs) : Prop :=
  ∀ x evs acc n file opened state deadline time, Agrees L x → C.Holds x evs acc n →
    x.machine.external.openFiles.openFiles.get? file = some opened →
    opened.target = .timerfd state → state.timer = .armed deadline →
    C.Holds (expiredState x file state deadline time) evs acc n

theorem ProcessControl.ExpiryKept.armed {C : ProcessControl L programDecision obs}
    (h : C.ExpiryKept) {x : State img} {evs acc n} (ha : Agrees L x) (hc : C.Holds x evs acc n)
    {file state deadline} (armed : ArmedTimer x.machine.external file state deadline)
    (time : TimeState) : C.Holds (expiredState x file state deadline time) evs acc n := by
  obtain ⟨opened, found, target, harmed⟩ := armed
  exact h x evs acc n file opened state deadline time ha hc found target harmed

theorem ProcessControl.ExpiryKept.of_armed {C : ProcessControl L programDecision obs}
    (h : ∀ (x : State img) evs acc n file state deadline time, Agrees L x → C.Holds x evs acc n →
      ArmedTimer x.machine.external file state deadline →
      C.Holds (expiredState x file state deadline time) evs acc n) :
    C.ExpiryKept :=
  fun x evs acc n file _ state deadline time ha hc found target armed =>
    h x evs acc n file state deadline time ha hc (.intro found target armed)

def ProcessControl.withTimers (C : ProcessControl L programDecision obs)
    (hcount : ∀ x evs acc n d y events, Agrees L x → C.Holds x evs acc n → programDecision d →
      (linuxUserVM img K).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external)
    (hstable : ∀ x evs acc n file opened state deadline time, Agrees L x → C.Holds x evs acc n →
      x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds (expiredState x file state deadline time) evs acc n)
    (hobs : ∀ s file answers, obs s (.trigger file answers) = []) :
    ProcessControl L NonNetwork obs where
  Holds x evs acc b := ∃ n, C.Holds x evs acc n ∧ n + armedCount x.machine.external ≤ b
  Done := C.Done
  step x evs acc b d ha h nonNetwork := by
    obtain ⟨n, hn, hb⟩ := h
    by_cases hp : programDecision d
    · have hc := C.step x evs acc n d ha hn hp
      unfold DecisionSemantics.StepOk at hc ⊢
      cases hs : (linuxUserVM img K).step x d with
      | reject => trivial
      | stuck => rw [hs] at hc; exact hc
      | next y events =>
        rw [hs] at hc
        cases he : exitStops events with
        | true => simpa only [he, ↓reduceIte] using hc
        | false =>
          simp only [he, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          obtain ⟨n', hnext, hcost⟩ := hc
          have hm := hcount x evs acc n d y events ha hn hp hs
          exact ⟨n' + armedCount y.machine.external, ⟨n', hnext, Nat.le_refl _⟩, by omega⟩
    · obtain ⟨file, answers, rfl⟩ : ∃ file answers, d = .trigger file answers := by
        cases d <;> simp_all [programDecision, NonNetwork]
      rcases ha.trigger_every file answers with
        hr | ⟨opened, state, deadline, time, hf, ht, hs, hy, hm⟩
      · simp only [DecisionSemantics.StepOk, hr]
      · have hn' := hstable x evs acc n file opened state deadline time ha hn hf ht hs
        simp only [DecisionSemantics.StepOk, hy, exitStops, List.any_nil, Bool.false_eq_true,
          ↓reduceIte, List.append_nil, hobs]
        exact ⟨n + armedCount (expiredState x file state deadline time).machine.external,
          ⟨n, hn', Nat.le_refl _⟩, by simp only [costOf, productive, ↓reduceIte]; omega⟩
  advance x evs acc b ha h := by
    obtain ⟨n, hn, -⟩ := h
    obtain ⟨decisions, allowed, advances⟩ := C.advance x evs acc n ha hn
    exact ⟨decisions, fun d mem => (allowed d mem).nonNetwork, advances⟩

section WithTimers

variable {C : ProcessControl L programDecision obs}
  {hcount : ∀ x evs acc n d y events, Agrees L x → C.Holds x evs acc n → programDecision d →
    (linuxUserVM img K).step x d = .next y events →
    armedCount y.machine.external ≤ armedCount x.machine.external}
  {hstable : ∀ x evs acc n file opened state deadline time, Agrees L x → C.Holds x evs acc n →
    x.machine.external.openFiles.openFiles.get? file = some opened →
    opened.target = .timerfd state → state.timer = .armed deadline →
    C.Holds (expiredState x file state deadline time) evs acc n}
  {hobs : ∀ s file answers, obs s (.trigger file answers) = []}

theorem ProcessControl.withTimers_holds {x : State img} {evs : List Event} {acc : List α}
    {n : Nat} (h : C.Holds x evs acc n) :
    (C.withTimers hcount hstable hobs).Holds x evs acc (n + armedCount x.machine.external) :=
  ⟨n, h, Nat.le_refl _⟩

end WithTimers

theorem ProcessControl.statement_withTimers (C : ProcessControl L programDecision obs)
    (hcount : ∀ x evs acc n d y events, Agrees L x → C.Holds x evs acc n → programDecision d →
      (linuxUserVM img K).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external)
    (hstable : ∀ x evs acc n file opened state deadline time, Agrees L x → C.Holds x evs acc n →
      x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds (expiredState x file state deadline time) evs acc n)
    (hobs : ∀ s file answers, obs s (.trigger file answers) = [])
    (network : C.RejectsNetwork) (hrun : RunRule L)
    {x : State img} {b : Nat} (h : Agrees L x) (hx : C.Holds x [] [] b) :
    CanAdvanceFromAllowed x.machine NoOutsidePipeActions ∧
    ∀ decisions : Nat → Decision, (∀ i, NoOutsidePipeActions (decisions i)) →
      Fair decisions →
      (∀ n, (machine.trace exitStops x.machine (prefixOf decisions n)).ending ≠ .rejected) →
      ∃ n y, (machine.trace exitStops x.machine (prefixOf decisions n)).ending = .stopped ∧
        y.machine = (machine.trace exitStops x.machine (prefixOf decisions n)).state ∧
        Agrees L y ∧
        C.Done y (machine.trace exitStops x.machine (prefixOf decisions n)).events
          (machine.records exitStops obs x.machine (prefixOf decisions n)) :=
  ((C.withTimers hcount hstable hobs).withNetwork
    (fun x evs acc _ ha ⟨n, hn, _⟩ => network x evs acc n ha hn)).statement_allowed hrun h (ProcessControl.withTimers_holds (hcount := hcount) (hstable := hstable) (hobs := hobs) hx)

section Lead

variable (G : Image.Instrs engineMachine img)

theorem Agrees.lone_running_armedCount {x : State img} (h : Agrees G.lifting x) {t : Tid}
    {th th' : Thread KernelData} (hrun : Running x t th) (halone : OnlyTask x.machine t)
    (hs : th.step img = .next th') {d : Decision} (hd : programDecision d) {y : State img}
    {events : List Event} (hstep : (linuxUserVM img G.knows).step x d = .next y events) :
    armedCount y.machine.external ≤ armedCount x.machine.external := by
  rcases h.lone_running G hrun halone hs d with hr | ⟨rfl, hvm⟩ |
    ⟨inputs, z, rfl, hvm, -, -, -, same⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
  · rw [hr] at hstep
    cases hstep
  · rw [hvm] at hstep
    cases hstep
    exact Nat.le_refl _
  · rw [hvm] at hstep
    cases hstep
    unfold armedCount armedTimers
    rw [same.openFiles]
    exact Nat.le_refl _
  · exact hd.elim
  · obtain ⟨hengine, -⟩ := step_next hstep
    have hfiles : y.machine.external.openFiles = x.machine.external.openFiles := by
      cases hr : x.machine.external.reapExternal pid with
      | none =>
        have rejected : Engine.step Machine.Profile.platform x.machine (.reapExternal pid) =
            .reject := by
          simp [Engine.step, hr]
        rw [rejected] at hengine
        cases hengine
      | some next =>
        have kept : next.openFiles = x.machine.external.openFiles := by
          simp only [KernelData.reapExternal, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at hr
          obtain ⟨_, _, _, _, rfl⟩ := hr
          rfl
        by_cases notifying :
            (x.machine.external.current.isNone && x.machine.external.notifyingChild.isSome) = true
        · simp [Engine.step, notifying] at hengine
        · simp only [Engine.step, notifying, Bool.false_eq_true, ↓reduceIte, hr,
            Step.Result.next.injEq] at hengine
          rw [← hengine.1]
          exact kept
    unfold armedCount armedTimers
    rw [hfiles]
    exact Nat.le_refl _
  · exact hd.elim
  · exact hd.elim

theorem ProcessControl.leadFamilyProgram_step
    (Holds : State img → List Event → List α → Nat → Prop)
    (Done : State img → List Event → List α → Prop) (tid : Tid)
    (family : Nat → List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th → ∀ d, programDecision d →
      (linuxUserVM img G.knows).StepOk exitStops productive (fun x d => obs x.machine d) Holds
        Done x evs acc b d)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th')
    (hinclude : ∀ x evs acc b th k, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → NoExternalZombie x.machine.external → k ≤ b →
      family k evs acc (b-k) th → Holds x evs acc b)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (x : State img) (evs : List Event) (acc : List α) (b : Nat)
    (th : Thread KernelData) (k : Nat) (ha : Agrees G.lifting x)
    (hrun : Running x tid th) (halone : OnlyTask x.machine tid)
    (hzombies : NoExternalZombie x.machine.external) (hk : k ≤ b)
    (hfam : family k evs acc (b-k) th) (d : Decision) (hd : programDecision d) :
    (linuxUserVM img G.knows).StepOk exitStops productive (fun x d => obs x.machine d) Holds Done
      x evs acc b d := by
  cases k with
  | zero => exact hterminal x evs acc b th ha hrun halone hfam d hd
  | succ k =>
    obtain ⟨th', hs, hrest⟩ := hnext k evs acc (b-(k+1)) th hfam
    unfold DecisionSemantics.StepOk
    rcases ha.lone_running G hrun halone hs d with hrej | ⟨rfl, hvm⟩ |
      ⟨inputs, y, rfl, hvm, hrun', hy, halone', same⟩ | ⟨file, answers, rfl, -⟩ | ⟨pid, rfl, -⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, -⟩
    · rw [hrej]; trivial
    · rw [hvm]
      simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        hschedObs]
      exact ⟨b, hinclude x evs acc b th (k+1) ha hrun halone hzombies hk hfam,
        by simp [costOf, productive]⟩
    · rw [hvm]
      simp only [exitStops, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        hrunObs]
      refine ⟨b-1, hinclude y evs acc (b-1) th' k hy hrun' halone'
        (hzombies.of_processes same.processes) (by omega) ?_, ?_⟩
      · rwa [show b-1-k = b-(k+1) by omega]
      · simp only [costOf, productive, ↓reduceIte]; omega
    · exact hd.elim
    · rw [vm_reject (engine_reap_noExternalZombie pid hzombies)]; trivial
    · exact hd.elim
    · exact hd.elim

def ProcessControl.leadFamilyProgram (C : ProcessControl G.lifting programDecision obs) (tid : Tid)
    (family : Nat → List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th → C.Holds x evs acc b)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th')
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = []) :
    ProcessControl G.lifting programDecision obs where
  Holds x evs acc b := C.Holds x evs acc b ∨
    ∃ th k, Running x tid th ∧ OnlyTask x.machine tid ∧ NoExternalZombie x.machine.external ∧
      k ≤ b ∧ family k evs acc (b-k) th
  Done := C.Done
  step x evs acc b d ha hx hd := by
    rcases hx with hc | ⟨th, k, hrun, halone, hzombies, hk, hfam⟩
    · exact StepOk.mono (C.step x evs acc b d ha hc hd) fun _ _ _ _ h => .inl h
    · exact ProcessControl.leadFamilyProgram_step G _ C.Done tid family
        (fun x evs acc b th ha hrun halone hf d hd =>
          StepOk.mono (C.step _ _ _ _ _ ha (hterminal x evs acc b th ha hrun halone hf) hd)
            fun _ _ _ _ h => .inl h)
        hnext
        (fun _ _ _ _ th k _ hrun halone hzombies hk hf =>
          .inr ⟨th, k, hrun, halone, hzombies, hk, hf⟩)
        hrunObs hschedObs x evs acc b th k ha hrun halone hzombies hk hfam d hd
  advance x evs acc b ha hx := by
    rcases hx with hc | ⟨th, k, hrun, halone, -, hk, hfam⟩
    · exact C.advance _ _ _ _ ha hc
    · cases k with
      | zero => exact C.advance _ _ _ _ ha (hterminal x evs acc b th ha hrun halone hfam)
      | succ k =>
        obtain ⟨th', hs, -⟩ := hnext k evs acc (b-(k+1)) th hfam
        obtain ⟨y, hvm, -, -⟩ := G.run_step hs ha hrun {}
        exact DecisionSemantics.advancesFrom_step _ _ _ (d := .run {}) trivial hvm (.inl rfl)

theorem ProcessControl.leadFamilyProgram_count
    (C : ProcessControl G.lifting programDecision obs) (tid : Tid)
    (family : Nat → List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th → C.Holds x evs acc b)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th')
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (hcount : ∀ x evs acc n d y events, Agrees G.lifting x → C.Holds x evs acc n →
      programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external) :
    ∀ x evs acc n d y events, Agrees G.lifting x →
      (C.leadFamilyProgram G tid family hterminal hnext hrunObs hschedObs).Holds x evs acc n →
      programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external := by
  intro x evs acc b d y events ha hx hd hstep
  rcases hx with hc | ⟨th, k, hrun, halone, hzombies, hk, hfam⟩
  · exact hcount x evs acc b d y events ha hc hd hstep
  · cases k with
    | zero =>
      exact hcount _ _ _ _ _ _ _ ha (hterminal x evs acc b th ha hrun halone hfam) hd hstep
    | succ k =>
      obtain ⟨th', hs, -⟩ := hnext k evs acc (b-(k+1)) th hfam
      exact ha.lone_running_armedCount G hrun halone hs hd hstep

theorem ProcessControl.leadFamilyProgram_stable
    (C : ProcessControl G.lifting programDecision obs) (tid : Tid)
    (family : Nat → List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th → C.Holds x evs acc b)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th')
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (hstable : ∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
      C.Holds x evs acc n → x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds (expiredState x file state deadline time) evs acc n)
    (hsegment : ∀ k evs acc b th file opened state deadline time, family k evs acc b th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      family k evs acc b (th.withStore (expiredKernel th.cursor.store file state deadline time))) :
    ∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
      (C.leadFamilyProgram G tid family hterminal hnext hrunObs hschedObs).Holds x evs acc n →
      x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      (C.leadFamilyProgram G tid family hterminal hnext hrunObs hschedObs).Holds
        (expiredState x file state deadline time) evs acc n := by
  intro x evs acc b file opened state deadline time ha hx hf ht hs
  rcases hx with hc | ⟨th, k, hrun, halone, hzombies, hk, hfam⟩
  · exact .inl (hstable x evs acc b file opened state deadline time ha hc hf ht hs)
  · have hstore : th.cursor.store = x.machine.external := by
      obtain ⟨task, htask, huser⟩ := hrun.user
      exact ((ha.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
    have hfam' := hsegment k evs acc (b-k) th file opened state deadline time hfam
      (by rw [hstore]; exact hf) ht hs
    rw [hstore] at hfam'
    exact .inr ⟨_, k, hrun.expired file state deadline time, halone, hzombies.of_processes rfl,
      hk, hfam'⟩

def ProcessControl.leadFamily (C : ProcessControl G.lifting programDecision obs) (tid : Tid)
    (family : Nat → List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th → C.Holds x evs acc b)
    (hnext : ∀ k evs acc b th, family (k+1) evs acc b th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th')
    (hcount : ∀ x evs acc n d y events, Agrees G.lifting x → C.Holds x evs acc n →
      programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external)
    (hstable : ∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
      C.Holds x evs acc n → x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds (expiredState x file state deadline time) evs acc n)
    (hsegment : ∀ k evs acc b th file opened state deadline time, family k evs acc b th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      family k evs acc b (th.withStore (expiredKernel th.cursor.store file state deadline time)))
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (htriggerObs : ∀ s file answers, obs s (.trigger file answers) = []) :
    ProcessControl G.lifting NonNetwork obs :=
  (C.leadFamilyProgram G tid family hterminal hnext hrunObs hschedObs).withTimers
    (ProcessControl.leadFamilyProgram_count G C tid family hterminal hnext hrunObs hschedObs hcount)
    (ProcessControl.leadFamilyProgram_stable G C tid family hterminal hnext hrunObs hschedObs
      hstable hsegment) htriggerObs

theorem ProcessControl.leadFamilyProgram_steps (C : ProcessControl G.lifting programDecision obs)
    (tid : Tid)
    (himage : ∀ f F label body, img.func f = some F → F.blocks label = some body →
      ExpiryLocal img.code body)
    (Target : List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Target evs acc b th → C.Holds x evs acc b)
    (htarget : ∀ evs acc b th file opened state deadline time, Target evs acc b th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      Target evs acc b (th.withStore (expiredKernel th.cursor.store file state deadline time)))
    (hcount : ∀ x evs acc n d y events, Agrees G.lifting x → C.Holds x evs acc n →
      programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external)
    (hstable : ∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
      C.Holds x evs acc n → x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds (expiredState x file state deadline time) evs acc n)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = []) :
    ∃ D : ProcessControl G.lifting programDecision obs,
      D.Done = C.Done ∧
      (∀ x evs acc n d y events, Agrees G.lifting x → D.Holds x evs acc n →
        programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
        armedCount y.machine.external ≤ armedCount x.machine.external) ∧
      (∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
        D.Holds x evs acc n → x.machine.external.openFiles.openFiles.get? file = some opened →
        opened.target = .timerfd state → state.timer = .armed deadline →
        D.Holds (expiredState x file state deadline time) evs acc n) ∧
      ∀ x evs acc b th u k, Agrees G.lifting x → Running x tid th →
        OnlyTask x.machine tid → NoExternalZombie x.machine.external →
        ExpiryLocal img.code th.cursor.body → StepsN img k th u → Target evs acc b u →
        D.Holds x evs acc (b + k) := by
  let family := fun k evs acc b (th : Thread KernelData) =>
    ExpiryLocal img.code th.cursor.body ∧ ∃ u, StepsN img k th u ∧ Target evs acc b u
  have terminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → family 0 evs acc b th → C.Holds x evs acc b := by
    intro x evs acc b th ha hr ho h
    obtain ⟨_, u, hs, ht⟩ := h
    cases hs
    exact hterminal x evs acc b th ha hr ho ht
  have next : ∀ k evs acc b th, family (k+1) evs acc b th →
      ∃ th', th.step img = .next th' ∧ family k evs acc b th' := by
    intro k evs acc b th h
    obtain ⟨hl, u, hs, ht⟩ := h
    cases hs with
    | @succ _ _ mid _ step rest =>
      have keep := (thread_step_expiredKernel himage hl step 0 {}
        ⟨.monotonic, 0⟩ default).2.1
      exact ⟨mid, step, keep, u, rest, ht⟩
  have expire : ∀ k evs acc b th file opened state deadline time, family k evs acc b th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      family k evs acc b
        (th.withStore (expiredKernel th.cursor.store file state deadline time)) := by
    intro k evs acc b th file opened state deadline time h hf ht hs
    obtain ⟨hl, u, hsteps, hu⟩ := h
    have moved := stepsN_expiredKernel himage hl hsteps file state deadline time
    refine ⟨hl, _, moved.1, htarget evs acc b u file opened state deadline time hu ?_ ht hs⟩
    rw [moved.2.2]
    exact hf
  refine ⟨C.leadFamilyProgram G tid family terminal next hrunObs hschedObs, rfl,
    ProcessControl.leadFamilyProgram_count G C tid family terminal next hrunObs hschedObs hcount,
    ProcessControl.leadFamilyProgram_stable G C tid family terminal next hrunObs hschedObs hstable
      expire, ?_⟩
  intro x evs acc b th u k ha hr ho hz hl hs ht
  refine .inr ⟨th, k, hr, ho, hz, by omega, hl, u, hs, ?_⟩
  simpa only [Nat.add_sub_cancel] using ht

theorem ProcessControl.leadFamily_steps (C : ProcessControl G.lifting programDecision obs)
    (tid : Tid)
    (himage : ∀ f F label body, img.func f = some F → F.blocks label = some body →
      ExpiryLocal img.code body)
    (Target : List Event → List α → Nat → Thread KernelData → Prop)
    (hterminal : ∀ x evs acc b th, Agrees G.lifting x → Running x tid th →
      OnlyTask x.machine tid → Target evs acc b th → C.Holds x evs acc b)
    (htarget : ∀ evs acc b th file opened state deadline time, Target evs acc b th →
      th.cursor.store.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      Target evs acc b (th.withStore (expiredKernel th.cursor.store file state deadline time)))
    (hcount : ∀ x evs acc n d y events, Agrees G.lifting x → C.Holds x evs acc n →
      programDecision d → (linuxUserVM img G.knows).step x d = .next y events →
      armedCount y.machine.external ≤ armedCount x.machine.external)
    (hstable : ∀ x evs acc n file opened state deadline time, Agrees G.lifting x →
      C.Holds x evs acc n → x.machine.external.openFiles.openFiles.get? file = some opened →
      opened.target = .timerfd state → state.timer = .armed deadline →
      C.Holds (expiredState x file state deadline time) evs acc n)
    (hrunObs : ∀ s inputs, obs s (.run inputs) = [])
    (hschedObs : ∀ s t, obs s (.schedule t) = [])
    (htriggerObs : ∀ s file answers, obs s (.trigger file answers) = []) :
    ∃ D : ProcessControl G.lifting NonNetwork obs,
      D.Done = C.Done ∧
      ∀ x evs acc b th u k, Agrees G.lifting x → Running x tid th →
        OnlyTask x.machine tid → NoExternalZombie x.machine.external →
        ExpiryLocal img.code th.cursor.body → StepsN img k th u → Target evs acc b u →
        D.Holds x evs acc (b + k + armedCount x.machine.external) := by
  obtain ⟨D, hd, hc, he, hi⟩ := C.leadFamilyProgram_steps G tid himage Target hterminal htarget
    hcount hstable hrunObs hschedObs
  refine ⟨D.withTimers hc he htriggerObs, hd, ?_⟩
  intro x evs acc b th u k ha hr ho hz hl hs ht
  exact ProcessControl.withTimers_holds (hi x evs acc b th u k ha hr ho hz hl hs ht)

end Lead

end LinuxUserProofs.VM
