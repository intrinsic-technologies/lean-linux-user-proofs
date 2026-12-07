import LinuxUserProofs.VM.Engine
import LinuxUserProofs.VM.Quiet
import X86Proofs.VM.Compose

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser

def _root_.X86Proofs.VM.KernelAnswer.ForNumber (K : KernelAnswer KernelData) (n : BitVec 64) :
    Prop :=
  ∀ args m r t', K args m r t' → (args[0]'(by decide)).get 64 &&& 0xffffffff = n

theorem _root_.X86Proofs.VM.KernelAnswer.disjoint_of_number
    {K₁ K₂ : KernelAnswer KernelData} {n₁ n₂ : BitVec 64} (h₁ : K₁.ForNumber n₁)
    (h₂ : K₂.ForNumber n₂) (hne : n₁ ≠ n₂) : K₁.Disjoint K₂ := by
  intro args m r ⟨t₁, ht₁⟩ t₂ ht₂
  exact hne ((h₁ _ _ _ _ ht₁).symm.trans (h₂ _ _ _ _ ht₂))

theorem _root_.X86Proofs.VM.KernelAnswer.ForNumber.or
    {K₁ K₂ : KernelAnswer KernelData} {n : BitVec 64} (h₁ : K₁.ForNumber n)
    (h₂ : K₂.ForNumber n) : (K₁.or K₂).ForNumber n := by
  intro args m r t' h
  rcases h with h | h
  · exact h₁ _ _ _ _ h
  · exact h₂ _ _ _ _ h

variable {img : Image KernelData} (G : Image.Instrs engineMachine img)

theorem Answers.or {K₁ K₂ : KernelAnswer KernelData} {tid : Tid} (h₁ : Answers G K₁ tid)
    (h₂ : Answers G K₂ tid) : Answers G (K₁.or K₂) tid := by
  intro x th args m r hag hrun hstep hK
  obtain ⟨t', ht'⟩ := hK
  rcases ht' with ht' | ht'
  · obtain ⟨ds, y, events, u, hy, hrun', hu, hagy⟩ := h₁ x th args m r hag hrun hstep ⟨t', ht'⟩
    exact ⟨ds, y, events, u, hy, hrun', Or.inl hu, hagy⟩
  · obtain ⟨ds, y, events, u, hy, hrun', hu, hagy⟩ := h₂ x th args m r hag hrun hstep ⟨t', ht'⟩
    exact ⟨ds, y, events, u, hy, hrun', Or.inr hu, hagy⟩

theorem Answers.any {Ks : List (KernelAnswer KernelData)} {tid : Tid}
    (h : ∀ K ∈ Ks, Answers G K tid) :
    Answers G (KernelAnswer.any Ks) tid := by
  intro x th args m r hag hrun hstep hK
  obtain ⟨t', K, hmem, ht'⟩ := hK
  obtain ⟨ds, y, events, u, hy, hrun', hu, hagy⟩ := h K hmem x th args m r hag hrun hstep ⟨t', ht'⟩
  exact ⟨ds, y, events, u, hy, hrun', ⟨K, hmem, hu⟩, hagy⟩

theorem Answers.none {tid : Tid} : Answers G (KernelAnswer.none (σ := KernelData)) tid := by
  intro x th args m r _ _ _ hK
  obtain ⟨_, ht'⟩ := hK
  exact ht'.elim

theorem Answers.mono {K K' : KernelAnswer KernelData} {tid : Tid} (h : Answers G K tid)
    (hsub : ∀ args m r t', K args m r t' → K' args m r t')
    (hwhere : ∀ args m r, (∃ t', K' args m r t') → ∃ t', K args m r t') :
    Answers G K' tid := by
  intro x th args m r hag hrun hstep hK
  obtain ⟨ds, y, events, u, hy, hrun', hu, hagy⟩ := h x th args m r hag hrun hstep (hwhere _ _ _ hK)
  exact ⟨ds, y, events, u, hy, hrun', hsub _ _ _ _ hu, hagy⟩

def SysSite (img : Image KernelData) (f : Sym) (site : Nat) : Prop :=
  ∃ F body, img.func f = some F ∧ F.blocks site = some body ∧ Body.callsSys body = true

theorem Agrees.kernel_rax {img : Image KernelData} {Kn : Knows} {L : Lifting img Kn}
    {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData} {task : Task}
    {args : CFG.Values Value Reg.count} {m : KernelData} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstep : (th.withStore x.machine.external).step img = .kernel args m (.block f site cont s))
    (hsite : SysSite img f site) :
    (args[0]'(by decide)).get 64 = (Machine.ThreadContext.capture x.machine).get .rax := by
  have hrel := h.instrRel hcurrent hpos htask huser
  rcases Thread.step_kernel hstep with ⟨k, hr⟩ | ⟨r', hr, -⟩
  · injection hr with hf hsite' _ _
    obtain ⟨F, body, hF, hb, hsys⟩ := hsite
    rw [hf] at hF
    rw [hsite'] at hb
    rw [L.sysNumber hrel.boundary hstep hF hb hsys, Reg.ofContext_capture]
    rfl
  · cases hr

theorem _root_.X86Proofs.VM.KernelAnswer.ForNumber.engine {img : Image KernelData} {Kn : Knows}
    {L : Lifting img Kn} {K : KernelAnswer KernelData} {n : BitVec 64} (hK : K.ForNumber n)
    {x : State img} (h : Agrees L x) {t : Tid} {th : Thread KernelData} {task : Task}
    {args : CFG.Values Value Reg.count} {m : KernelData} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {t' : Thread KernelData}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hstep : (th.withStore x.machine.external).step img = .kernel args m (.block f site cont s))
    (hsite : SysSite img f site) (hallow : K args m (.block f site cont s) t') :
    (Machine.ThreadContext.capture x.machine).get .rax &&& 0xffffffff = n := by
  rw [← h.kernel_rax hcurrent hpos htask huser hstep hsite]
  exact hK _ _ _ _ hallow

end LinuxUserProofs.VM
