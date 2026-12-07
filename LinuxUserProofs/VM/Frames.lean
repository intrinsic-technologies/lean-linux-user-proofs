import LinuxUserProofs.VM.Engine

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine

theorem _root_.X86Proofs.VM.ThreadAt.withStack {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    [WriteGuard σ] {M : InstrMachine σ} {img : Image σ} {G : Image.Instrs M img} {base : Nat}
    {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s) {e : Entry σ}
    (he : img.entry t.fn = some e) {stack : List (Frame σ)}
    (hstack : X86Proofs.VM.StackOk img base e.func.sig.ret stack) :
    ThreadAt G base (t.withStack stack) s := by
  obtain ⟨e', he', hblk, is, blockCode, hfrom, hbody, hcounts, hlock, hrip, hat, hbytes, hblock,
    -⟩ := h
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  exact ⟨e, he', hblk, is, blockCode, hfrom, hbody, hcounts, hlock, hrip, hat, hbytes, hblock,
    hstack⟩

variable {img : Image KernelData} {K : Knows}

theorem MachineOk.setPosition {m : KernelState} {positions : Tid → Option (Position img)}
    {t : Tid} {p p' : Position img} (h : MachineOk img m positions) (hp : positions t = some p) :
    MachineOk img m (LinuxUserProofs.VM.setPosition positions t (some p')) := by
  intro _
  obtain ⟨⟨sid, hcode, hspaces⟩, hproc, hsetup⟩ := h ⟨t, p, hp⟩
  refine ⟨⟨sid, hcode, fun t' pos hpos => ?_⟩, hproc, hsetup⟩
  by_cases ht : t' = t
  · subst ht
    exact hspaces t' p hp
  · rw [setPosition_other _ _ ht] at hpos
    exact hspaces t' pos hpos

theorem Agrees.setPosition {L : Lifting img K} {x : State img} (h : Agrees L x) {t : Tid}
    {p p' : Position img} (hp : x.positions t = some p) (hp' : TaskAgrees L x.machine t p') :
    Agrees L ⟨x.machine, LinuxUserProofs.VM.setPosition x.positions t (some p')⟩ := by
  refine ⟨h.machine.setPosition hp, fun t' pos hpos => ?_⟩
  by_cases ht : t' = t
  · subst ht
    dsimp only at hpos
    rw [setPosition_same] at hpos
    cases hpos
    exact hp'
  · dsimp only at hpos
    rw [setPosition_other _ _ ht] at hpos
    exact h.tasks t' pos hpos

theorem Agrees.withResume {L : Lifting img K} {x : State img} (h : Agrees L x) {t : Tid}
    {r r' : Resume KernelData} (hpos : x.positions t = some (.kernel r)) (hr' : ResumeOk L r') :
    Agrees L ⟨x.machine, LinuxUserProofs.VM.setPosition x.positions t (some (.kernel r'))⟩ := by
  obtain ⟨task, htask, hc, -⟩ := h.tasks t _ hpos
  exact h.setPosition hpos ⟨task, htask, hc, hr'⟩

variable (G : Image.Instrs engineMachine img)

theorem _root_.X86Proofs.VM.Image.Instrs.stackOk_nil {f : Sym} {e : Entry KernelData}
    (he : img.entry f = some e) : G.lifting.StackOk f [] :=
  ⟨e, he, .nil (by simp [maskLe])⟩

theorem Agrees.withStack {x : State img} (h : Agrees G.lifting x) {t : Tid}
    {th : Thread KernelData} (hpos : x.positions t = some (.user th))
    {s : List (Frame KernelData)} (hs : G.lifting.StackOk th.fn s) (hsig : SignalsOk G.lifting s) :
    Agrees G.lifting ⟨x.machine,
      LinuxUserProofs.VM.setPosition x.positions t (some (.user (th.withStack s)))⟩ := by
  obtain ⟨task, c, htask, hc, hready, hb, -, hstore, hcpl⟩ := h.tasks t _ hpos
  obtain ⟨e, he, hstack⟩ := hs
  exact h.setPosition hpos
    ⟨task, c, htask, hc, hready, ThreadAt.withStack hb he hstack, hsig, hstore, hcpl⟩

theorem Agrees.withoutFrames {x : State img} (h : Agrees G.lifting x) {t : Tid}
    {th : Thread KernelData} (hpos : x.positions t = some (.user th)) :
    ∃ y : State img, y.machine = x.machine ∧ Agrees G.lifting y ∧
      y.positions t = some (.user (th.withStack [])) := by
  obtain ⟨task, c, -, -, -, hb, -⟩ := h.tasks t _ hpos
  obtain ⟨e, he, -⟩ := hb
  exact ⟨⟨x.machine,
    LinuxUserProofs.VM.setPosition x.positions t (some (.user (th.withStack [])))⟩, rfl,
    h.withStack G hpos (G.stackOk_nil he) (fun _ hr => nomatch hr), setPosition_same _ _ _⟩

theorem frames_not_determined
    (hdet : ∀ x y : State img, Agrees G.lifting x → Agrees G.lifting y →
      x.machine = y.machine → ∀ (t : Tid) (th th' : Thread KernelData),
        x.positions t = some (.user th) → y.positions t = some (.user th') →
        th.stack = th'.stack)
    {x : State img} (h : Agrees G.lifting x) {t : Tid} {th : Thread KernelData}
    (hpos : x.positions t = some (.user th)) : th.stack = [] := by
  obtain ⟨y, hmachine, hy, hypos⟩ := h.withoutFrames G hpos
  exact hdet x y h hy hmachine.symm t th _ hpos hypos

end LinuxUserProofs.VM
