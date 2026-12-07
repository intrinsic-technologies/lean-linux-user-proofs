import LinuxUserProofs.VM.CallCompose
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.Musl.Program

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM

def NoSignalHandlers (m : KernelData) : Prop :=
  ∀ t a, ¬HandlerAt m t a

structure CallsReady (m : KernelData) : Prop where
  quiet : CurrentQuiet m
  kvm : NoKvm m
  noHandler : NoSignalHandlers m

export LinuxUserProofs.VM (TimersExpired)
namespace TimersExpired
export LinuxUserProofs.VM.TimersExpired (refl expire rec recOn casesOn)
end TimersExpired

theorem CallsReady.withBacking {m : KernelData} (r : CallsReady m) {backing : BackingStore} :
    CallsReady { m with backing } :=
  ⟨r.quiet, ⟨r.kvm.files, r.kvm.vms⟩, r.noHandler⟩

theorem CallsReady.expiryKeeps : ExpiryKeeps CallsReady := by
  intro k file opened state deadline time _ _ _ h
  exact ⟨currentQuiet_expiredKernel h.quiet _ _ _ _, noKvm_expiredKernel h.kvm _ _ _ _,
    fun t a hit => h.noHandler t a ((handlerAt_expiredKernel file state deadline time).mp hit)⟩

theorem CallsReady.phase {a b : KernelData} {tid} (p : PhaseChanged a b tid) (r : CallsReady a) :
    CallsReady b := by
  refine ⟨p.currentQuiet r.quiet, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := p
    exact ⟨r.kvm.files, r.kvm.vms⟩
  · intro t addr hit
    by_cases same : t = tid
    · subst t
      exact r.noHandler _ _ (p.handlerAt.mp hit)
    · have processes : b.processes = a.processes := by
        obtain ⟨_, _, _, _, _, rfl⟩ := p
        rfl
      exact r.noHandler _ _ ((HandlerAt.congr
        (congrArg (Option.map Task.process) (p.task?_other same)) processes).mp hit)

theorem KeptApart.AfterTimers.ready {m₀ m ws} (h : KeptApart.AfterTimers m₀ m ws) (r : CallsReady m₀) :
    CallsReady m := by
  obtain ⟨b, ⟨⟨backing, rfl⟩, _⟩, times⟩ := h
  exact CallsReady.expiryKeeps.along times r.withBacking

def CallsKeptApart (m₀ m : KernelData) (t : Tid) (update : Task → Task) (writes : List Range) :
    Prop :=
  (∃ task phase k, m₀.task? t = some task ∧
      TimersExpired (m₀.setTask t { update task with phase }) k ∧ m = { k with backing := m.backing }) ∧
    ∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit → (∀ w ∈ writes, Apart m₀ a 8 w.1 w.2) →
      memLoad m a 64 = memLoad m₀ a 64

theorem CallsKeptApart.space {a b : KernelData} {t : Tid} {u : Task → Task} {w : List Range}
    (h : CallsKeptApart a b t u w) (space : ∀ task, (u task).space = task.space) :
    Memory.space b = Memory.space a := by
  obtain ⟨⟨task, p, k, found, times, back⟩, _⟩ := h
  rw [back]
  exact congrArg (fun x => x.getD {}) ((TimersExpired.memory times).1.trans
    (currentSpace_setTask_of_found _ t task _ found (space task)))

theorem CallsKeptApart.taskAlone {a b : KernelData} {t : Tid} {u w} (h : CallsKeptApart a b t u w)
    (alone : TaskAlone a t) : TaskAlone b t := by
  obtain ⟨⟨task, phase, k, found, times, back⟩, _⟩ := h
  refine TaskAlone.of_tasks (k := k) ?_ (show b.tasks = k.tasks by rw [back])
  refine TaskAlone.of_tasks ?_ (TimersExpired.memory times).2.2.2
  intro t' task' f'
  by_cases e : t = t'
  · exact e.symm
  · simp only [LinuxUserProofs.task?_setTask, e, ↓reduceIte] at f'
    exact alone t' task' f'

export LinuxUserProofs.VM (MadeCall)

def calleeSavedButFs : List (Fin Reg.count) := [3, 5, 12, 13, 14, 15, 22, 39, 50, 51]

end LinuxUserProofs.Musl
