import LinuxUserProofs.VM.Schedule

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {k₀ : KernelData}

theorem Resume.settle_handler_block {mem : KernelData} {c : ThreadContext} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} (hcont : img.blockAddr f cont ≠ some c.RIP)
    (hsite : img.blockAddr f site ≠ some c.RIP) :
    Resume.settle img K mem c (.block f site cont s) =
      Resume.handler img mem c (.block f site cont s) := by
  simp [Resume.settle, hcont, hsite]

theorem Resume.settle_handler_thread {mem : KernelData} {c : ThreadContext}
    {t : Thread KernelData} (h : ¬ Thread.resumes img K t c) :
    Resume.settle img K mem c (.thread t) = Resume.handler img mem c (.thread t) := by
  simp [Resume.settle, h]

theorem Resume.handler_eq {mem : KernelData} {c : ThreadContext} {r : Resume KernelData} {h : Sym}
    {F : Func KernelData} {body : Body KernelData} (hfn : img.fnAt c.RIP = some h)
    (hF : img.func h = some F) (hb : F.blocks F.entry = some body) :
    Resume.handler img mem c r =
      some ⟨h, F.entry, 0, ⟨argsOf c, body, mem⟩, [.restorer, .signal r]⟩ := by
  simp only [Resume.handler, Thread.enterAt_of_fnAt hfn, Thread.enterFn_of_func hF]
  exact Thread.enter_of_blocks hF hb _ _ _

theorem Agrees.run_kernel_user {x : State img} (h : Agrees L x) {t : Tid}
    {th th' : Thread KernelData} {task task' : Task} {args : CFG.Values Value Reg.count}
    {mem : KernelData}
    {r : Resume KernelData} {inputs : StepInputs} {m : KernelState} {events : List Event}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem r)
    (hengine : Engine.step Machine.Profile.platform x.machine (.run inputs) = .next m events)
    (hmcurrent : m.external.current = some t) (hmtask : m.external.task? t = some task')
    (hmuser : task'.phase = .user) (hmspace : task'.space = task.space)
    (hready : ThreadReadyIn img.code (ThreadContext.capture m)) (hcpl : m.CPL = 3)
    (hothers : ∀ t', t' ≠ t → m.external.task? t' = x.machine.external.task? t')
    (hcode : ∀ sid, CodeInSpace img x.machine.external sid → CodeInSpace img m.external sid)
    (hproc : ProcessorReady m) (hsetup : SyscallSetup m)
    (hsettle : Resume.settle img K m.external (ThreadContext.capture m) r = some th')
    (hamb : ¬(Resume.atBlock img r (ThreadContext.capture m).RIP ∧
      HandlerEvidence x.machine.external m.external t r (ThreadContext.capture m))) :
    step img K x (.run inputs) =
        .next ⟨m, setPosition (refreshAll m.external x.positions) t (some (.user th'))⟩ events ∧
      Agrees L ⟨m, setPosition (refreshAll m.external x.positions) t (some (.user th'))⟩ := by
  obtain ⟨-, -, -, hb, hsig, -⟩ := (h.tasks t _ hpos).user htask huser
  have hres : ResumeOk L r := ResumeOk.of_kernel (L.store x.machine.external hb) hsig hstep
  have hsettles : ∀ t', settleTask img K x.machine.external m t'
      (setPosition x.positions t (some (.kernel r)) t') =
      some (setPosition (refreshAll m.external x.positions) t (some (.user th')) t') := by
    intro t'
    by_cases ht : t' = t
    · subst ht
      simp only [setPosition_same]
      rw [settleTask_user (pos := .kernel r) hmtask
        (by rw [hmuser]; exact userContext?_user hmcurrent) hready (fun _ => hcpl) hamb]
      simp [hsettle]
    · rw [setPosition_other _ _ ht, setPosition_other _ _ ht]
      exact settleTask_others h ht hcurrent hmcurrent (hothers t' ht)
  have hok : MachineOk img m (setPosition (refreshAll m.external x.positions) t
      (some (.user th'))) := by
    refine MachineOk.of_agrees h (setPosition_refreshAll_dom ⟨_, hpos⟩)
      (fun t' task₀ _ _ htask₀ => ?_) (fun sid hc _ => hcode sid hc) (fun _ => hproc)
      (fun _ => hsetup)
    by_cases ht : t' = t
    · subst ht
      rw [htask] at htask₀
      cases htask₀
      exact ⟨task', hmtask, hmspace⟩
    · exact ⟨task₀, (hothers t' ht).trans htask₀, rfl⟩
  have hvm : step img K x (.run inputs) =
      .next ⟨m, setPosition (refreshAll m.external x.positions) t (some (.user th'))⟩ events := by
    simp only [step, hengine, nextPositions, ownPositions, hcurrent, hpos, hstep, runPositions,
      Option.bind_some]
    rw [settle_eq hsettles hok]
  exact ⟨hvm, Agrees.settle (base := setPosition x.positions t (some (.kernel r)))
    (resumeOk_setPosition h.tasks hres) (settle_eq hsettles hok)⟩

theorem Agrees.settle_one {x : State img} (h : Agrees L x) {d : Decision} {m : KernelState}
    {events : List Event} (hd : ownPositions img x d m = some x.positions)
    (hengine : Engine.step Machine.Profile.platform x.machine d = .next m events) {u : Tid}
    {pos : Position img} {task task' : Task} {c : ThreadContext} {th' : Thread KernelData}
    (hpos : x.positions u = some pos) (htask : x.machine.external.task? u = some task)
    (hmtask : m.external.task? u = some task') (hmspace : task'.space = task.space)
    (hc : userContext? m u task'.phase = some c) (hready : ThreadReadyIn img.code c)
    (hcpl : task'.phase = .user → m.CPL = 3)
    (hsettle : Resume.settle img K m.external c pos.resume = some th')
    (hamb : ¬(Resume.atBlock img pos.resume c.RIP ∧
      HandlerEvidence x.machine.external m.external u pos.resume c))
    (hothers : ∀ t pos', t ≠ u → x.positions t = some pos' → ∃ tk tk',
      x.machine.external.task? t = some tk ∧ m.external.task? t = some tk' ∧
      tk'.space = tk.space ∧ userContext? m t tk'.phase = userContext? x.machine t tk.phase ∧
      ∀ th, pos' = .user th → tk'.phase = .user → m.CPL = 3)
    (hcode : ∀ sid, CodeInSpace img x.machine.external sid → CodeInSpace img m.external sid)
    (hproc : ProcessorReady m) (hsetup : SyscallSetup m) :
    step img K x d =
        .next ⟨m, setPosition (refreshAll m.external x.positions) u (some (.user th'))⟩ events ∧
      Agrees L ⟨m, setPosition (refreshAll m.external x.positions) u (some (.user th'))⟩ := by
  have hsettles : ∀ t, settleTask img K x.machine.external m t (x.positions t) =
      some (setPosition (refreshAll m.external x.positions) u (some (.user th')) t) := by
    intro t
    by_cases ht : t = u
    · subst ht
      rw [setPosition_same, hpos, settleTask_user hmtask hc hready hcpl hamb]
      simp [hsettle]
    · rw [setPosition_other _ _ ht]
      cases hp : x.positions t with
      | none => simp only [refreshAll, hp, Option.map_none]; rfl
      | some pos' =>
        obtain ⟨tk, tk', htk, htk', -, hctx, hcpl'⟩ := hothers t pos' ht hp
        simp only [refreshAll, hp, Option.map_some]
        exact settleTask_kept (h.tasks t pos' hp) htk htk' hctx hcpl'
  have hok : MachineOk img m (setPosition (refreshAll m.external x.positions) u
      (some (.user th'))) := by
    refine MachineOk.of_agrees h (setPosition_refreshAll_dom ⟨_, hpos⟩)
      (fun t task₀ pos₀ hpos₀ htask₀ => ?_) (fun sid hc _ => hcode sid hc) (fun _ => hproc)
      (fun _ => hsetup)
    by_cases ht : t = u
    · subst ht
      rw [htask] at htask₀
      cases htask₀
      exact ⟨task', hmtask, hmspace⟩
    · obtain ⟨tk, tk', htk, htk', hspace, -⟩ := hothers t pos₀ ht hpos₀
      rw [htask₀] at htk
      cases htk
      exact ⟨tk', htk', hspace⟩
  have hvm : step img K x d =
      .next ⟨m, setPosition (refreshAll m.external x.positions) u (some (.user th'))⟩ events := by
    simp only [step, hengine, nextPositions, hd, Option.bind_some]
    rw [settle_eq hsettles hok]
  exact ⟨hvm, Agrees.settle (fun t pos' hpos' => (h.tasks t pos' hpos').resumeOk)
    (settle_eq hsettles hok)⟩

end LinuxUserProofs.VM
