import LinuxUserProofs.VM.Engine
import LinuxUserProofs.VM.Schedule
import LinuxUserProofs.VM.Decisions
import X86Proofs.VM.Diverge

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform
open DecisionSemantics (take)

variable {img : Image KernelData} {k₀ : KernelData}

theorem RunsAgree.forever {K : Knows} {L : Lifting img K} (h : RunsAgree img K L) {x : State img}
    (hx : Agrees L x) {ds : Nat → Decision} (hf : (linuxUserVM img K).Forever x ds) :
    machine.Forever x.machine ds ∧ ∀ n,
      (machine.run x.machine (take ds n)).events =
          ((linuxUserVM img K).run x (take ds n)).events ∧
        ((linuxUserVM img K).run x (take ds n)).state.machine =
          (machine.run x.machine (take ds n)).state ∧
        Agrees L ((linuxUserVM img K).run x (take ds n)).state := by
  have hrun := fun n => h x hx (take ds n) (by rw [hf n]; nofun)
  exact ⟨fun n => (hrun n).1.trans (hf n), fun n => (hrun n).2⟩

theorem _root_.X86Proofs.VM.Image.Instrs.forever (G : Image.Instrs engineMachine img)
    {x : State img} (hx : Agrees G.lifting x) {ds : Nat → Decision}
    (hf : (linuxUserVM img G.knows).Forever x ds) :
    machine.Forever x.machine ds ∧ ∀ n,
      (machine.run x.machine (take ds n)).events =
          ((linuxUserVM img G.knows).run x (take ds n)).events ∧
        ((linuxUserVM img G.knows).run x (take ds n)).state.machine =
          (machine.run x.machine (take ds n)).state ∧
        Agrees G.lifting ((linuxUserVM img G.knows).run x (take ds n)).state :=
  G.run_agrees.forever hx hf

theorem Agrees.schedule_running {K : Knows} {L : Lifting img K} {x : State img} (h : Agrees L x)
    {tid : Tid} {th : Thread KernelData} (hrun : Running x tid th) :
    step img K x (.schedule tid) = .next ⟨x.machine, refreshAll x.machine.external x.positions⟩ [] ∧
      Agrees L ⟨x.machine, refreshAll x.machine.external x.positions⟩ ∧
      Running ⟨x.machine, refreshAll x.machine.external x.positions⟩ tid th := by
  obtain ⟨task, htask, huser⟩ := hrun.user
  have hengine := engine_schedule_current (p := Machine.Profile.platform) hrun.current htask
    (.inl huser)
  have hsettle : ∀ t, settleTask img K x.machine.external x.machine t (x.positions t) =
      some (refreshAll x.machine.external x.positions t) := by
    intro t
    cases hp : x.positions t with
    | none => simp only [refreshAll, hp, Option.map_none]; rfl
    | some pos =>
      simp only [refreshAll, hp, Option.map_some]
      have hagree := h.tasks t pos hp
      obtain ⟨task', htask'⟩ : ∃ task', x.machine.external.task? t = some task' := by
        cases pos with
        | user th' => obtain ⟨task', -, htask', -⟩ := hagree; exact ⟨task', htask'⟩
        | kernel r => obtain ⟨task', htask', -⟩ := hagree; exact ⟨task', htask'⟩
      refine settleTask_kept hagree htask' htask' rfl fun th' hth huser' => ?_
      subst hth
      obtain ⟨task'', -, htask'', -, -, -, -, -, hcpl⟩ := hagree
      rw [htask'] at htask''
      cases htask''
      exact hcpl huser'
  have hok : MachineOk img x.machine (refreshAll x.machine.external x.positions) := by
    refine MachineOk.of_agrees h (fun t pos hpos => ?_) (fun t task pos₀ _ htask => ⟨task, htask, rfl⟩)
      (fun _ hc _ => hc) id id
    simp only [refreshAll, Option.map_eq_some_iff] at hpos
    obtain ⟨pos₀, hpos₀, -⟩ := hpos
    exact ⟨pos₀, hpos₀⟩
  have hstep : step img K x (.schedule tid) =
      .next ⟨x.machine, refreshAll x.machine.external x.positions⟩ [] := by
    simp only [step, hengine, nextPositions, ownPositions, Option.bind_some, settle_eq hsettle hok]
  have hstore : th.cursor.store = x.machine.external :=
    ((h.tasks tid _ hrun.position).user htask huser).2.2.2.2.2
  refine ⟨hstep, h.schedule hstep, hrun.current, ?_, task, htask, huser⟩
  show (x.positions tid).map (Position.refresh x.machine.external) = some (.user th)
  rw [hrun.position, Option.map_some, Position.refresh_user, Thread.withStore_eq_self hstore]

def KeepsRunning (tid : Tid) : Decision → Prop
  | .run _ => True
  | .schedule u => u = tid
  | _ => False

theorem _root_.X86Proofs.VM.Image.Instrs.run_forever (G : Image.Instrs engineMachine img)
    {th : Thread KernelData} (hd : (Thread.instrSem img).Diverges th) {x : State img}
    (h : Agrees G.lifting x) {tid : Tid} (hrun : Running x tid th) {ds : Nat → Decision}
    (hds : ∀ k, KeepsRunning tid (ds k)) (n : Nat) :
    ∃ y, (linuxUserVM img G.knows).run x (take ds n) = ⟨y, [], .exhausted⟩ ∧
      Agrees G.lifting y ∧ ∃ th', Running y tid th' ∧ (Thread.instrSem img).Diverges th' := by
  refine DecisionSemantics.run_take_quiet (L := linuxUserVM img G.knows) (x := x)
    (fun _ y => Agrees G.lifting y ∧ ∃ th', Running y tid th' ∧ (Thread.instrSem img).Diverges th')
    ⟨h, th, hrun, hd⟩ ?_ n
  rintro k y ⟨hy, th', hrun', hd'⟩
  have hk := hds k
  generalize ds k = d at hk ⊢
  cases d with
  | run i =>
    obtain ⟨th'', hs, hd''⟩ := hd'.step
    obtain ⟨z, hz, hrunz, hagz⟩ := G.run_step hs hy hrun' i
    exact ⟨z, hz, hagz, th'', hrunz, hd''⟩
  | schedule u =>
    subst hk
    obtain ⟨hz, hagz, hrunz⟩ := hy.schedule_running hrun'
    exact ⟨_, hz, hagz, th', hrunz, hd'⟩
  | reply _ => exact hk.elim
  | resume _ _ => exact hk.elim
  | trigger _ _ | network _ _ | externalPipeEnd _ | reapExternal _ => exact hk.elim

theorem _root_.X86Proofs.VM.Image.Instrs.machine_run_forever (G : Image.Instrs engineMachine img)
    {th : Thread KernelData} (hd : (Thread.instrSem img).Diverges th) {x : State img}
    (h : Agrees G.lifting x) {tid : Tid} (hrun : Running x tid th) {ds : Nat → Decision}
    (hds : ∀ k, KeepsRunning tid (ds k)) :
    machine.Forever x.machine ds ∧ ∀ n, (machine.run x.machine (take ds n)).events = [] := by
  have hvm := G.run_forever hd h hrun hds
  have hf : (linuxUserVM img G.knows).Forever x ds := fun n => by
    obtain ⟨y, hy, -⟩ := hvm n
    rw [hy]
  obtain ⟨hforever, hevents⟩ := G.forever h hf
  refine ⟨hforever, fun n => ?_⟩
  obtain ⟨y, hy, -⟩ := hvm n
  rw [(hevents n).1, hy]

end LinuxUserProofs.VM
