import LinuxUserProofs.Step.Attempt

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86Proofs
open LinuxUser LinuxUser.Machine

theorem growStack?_eq_some {kernel k : KernelData} {tid : Tid} {trap : Trap} {fails : Bool}
    (h : Attempt.growStack? kernel tid trap fails = some k) :
    trap.is PF_Exception = true ∧ fails = false ∧
      ∃ task start count permissions kind, kernel.task? tid = some task ∧
        StackGrowth.outcome kernel task.space ((kernel.limits? task).getD {}) trap.cr2.toNat =
          .grows start count permissions kind ∧
        k = (StackGrowth.grow kernel task.space start count permissions kind).modifyTask tid
          fun task => { task with phase := .user } := by
  unfold Attempt.growStack? at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hg, task, htask, hm⟩ := h
  have hcond : (trap.is PF_Exception && !fails) = true := by
    cases hc : (trap.is PF_Exception && !fails)
    · simp [guard, hc] at hg
    · rfl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
  split at hm
  · rename_i start count permissions kind hout
    exact ⟨hcond.1, hcond.2, task, start, count, permissions, kind, htask, hout,
      (Option.some.inj hm).symm⟩
  · exact nomatch hm

theorem runRestarting_grows (p : Machine.Platform) (tid : Tid) (tsc : BitVec 64)
    (pageFaultPresent : Bool) (failingStackGrowth : Option Nat) (fuel : Nat) (bits : List Bool)
    (s after stopped : KernelState) (trap : Trap) (k : KernelData)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hstep :
      letI : Bindings := attemptBindings p tsc
      X86.Machine.step (attemptState s bits)
          ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩ ⟨Platform.deliver⟩ =
        some (.next after))
    (hclassify : Attempt.classify tid after = .trap trap stopped)
    (hrepair : Attempt.repairWrite? stopped.external tid trap = none)
    (hgrow : Attempt.growStack? stopped.external tid trap (failingStackGrowth == some 0) =
      some k) :
    Attempt.runRestarting p tid tsc pageFaultPresent failingStackGrowth (fun _ _ => {}) (fuel + 1)
        bits s =
      Attempt.runRestarting p tid tsc pageFaultPresent (failingStackGrowth.map (· - 1))
        (fun _ _ => {}) fuel (bits.drop stopped.oracle.position) { stopped with external := k } := by
  conv => lhs; unfold Attempt.runRestarting
  simp only [hrefusal]
  rw [hstep]
  simp only [hclassify, hrepair, hgrow]

theorem growStack?_of_grows {kernel : KernelData} {tid : Tid} {trap : Trap}
    {task : Task} {start count : Nat} {permissions : AddressSpace.Permissions}
    {kind : AddressSpace.BackingKind}
    (hpf : trap.is PF_Exception = true) (htask : kernel.task? tid = some task)
    (hgrow : StackGrowth.outcome kernel task.space ((kernel.limits? task).getD {})
      trap.cr2.toNat = .grows start count permissions kind) :
    Attempt.growStack? kernel tid trap false =
      some ((StackGrowth.grow kernel task.space start count permissions kind).modifyTask tid
        fun t => { t with phase := .user }) := by
  simp [Attempt.growStack?, hpf, htask, hgrow, guard]

theorem growStack?_failed (kernel : KernelData) (tid : Tid) (trap : Trap) :
    Attempt.growStack? kernel tid trap true = none := by
  simp [Attempt.growStack?, guard]

theorem runRestarting_stackFailure (p : Machine.Platform) (tid : Tid) (tsc : BitVec 64)
    (pageFaultPresent : Bool) (fuel : Nat) (bits : List Bool)
    (s after stopped : KernelState) (trap : Trap)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hstep :
      letI : Bindings := attemptBindings p tsc
      X86.Machine.step (attemptState s bits)
          ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩ ⟨Platform.deliver⟩ =
        some (.next after))
    (hclassify : Attempt.classify tid after = .trap trap stopped)
    (hrepair : Attempt.repairWrite? stopped.external tid trap = none) :
    Attempt.runRestarting p tid tsc pageFaultPresent (some 0) (fun _ _ => {}) (fuel + 1)
        bits s = .trap trap stopped := by
  conv => lhs; unfold Attempt.runRestarting
  simp only [hrefusal]
  rw [hstep]
  simp only [hclassify, hrepair]
  change (match Attempt.growStack? stopped.external tid trap true with
    | some repaired => _
    | none => _) = _
  rw [growStack?_failed]

theorem runRestarting_unrepaired (p : Machine.Platform) (tid : Tid) (tsc : BitVec 64)
    (pageFaultPresent : Bool) (failingStackGrowth : Option Nat) (fuel : Nat) (bits : List Bool)
    (s after stopped : KernelState) (trap : Trap)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hstep :
      letI : Bindings := attemptBindings p tsc
      X86.Machine.step (attemptState s bits)
          ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩ ⟨Platform.deliver⟩ =
        some (.next after))
    (hclassify : Attempt.classify tid after = .trap trap stopped)
    (hrepair : Attempt.repairWrite? stopped.external tid trap = none)
    (hgrow : Attempt.growStack? stopped.external tid trap (failingStackGrowth == some 0) = none) :
    Attempt.runRestarting p tid tsc pageFaultPresent failingStackGrowth (fun _ _ => {}) (fuel + 1)
        bits s = .trap trap stopped := by
  conv => lhs; unfold Attempt.runRestarting
  simp only [hrefusal]
  rw [hstep]
  simp only [hclassify, hrepair, hgrow]

private theorem classify_completed_user {tid : Tid} {state after : KernelState}
    (done : Attempt.classify tid state = .completed after) :
    (after.external.task? tid).map Task.phase = some .user ∧ after.CPL = 3 := by
  unfold Attempt.classify at done
  split at done
  · contradiction
  · split at done
    · contradiction
    · rename_i t found
      cases phase : t.phase <;> simp only [phase] at done <;>
        repeat' first | split at done | contradiction
      all_goals
        cases done
        exact ⟨by simp [found,phase],by assumption⟩

theorem run_completed_user {p : Machine.Platform} {s after : KernelState} {tid : Tid}
    {task : KernelData.UserExecution s.external tid} {inputs : StepInputs}
    (done : Attempt.run p s task inputs = .completed after) :
    (after.external.task? tid).map Task.phase = some .user ∧ after.CPL = 3 := by
  have restart {fuel failing bits t} (h : Attempt.runRestarting p tid inputs.tsc inputs.pageFaultPresent
      failing (fun _ _ => {}) fuel bits t = .completed after) :
      (after.external.task? tid).map Task.phase = some .user ∧ after.CPL = 3 := by
    induction fuel generalizing failing bits t with
    | zero => contradiction
    | succ fuel ih =>
      unfold Attempt.runRestarting at h
      split at h
      · contradiction
      · split at h
        all_goals first | (cases h; done) | skip
        split at h
        · split at h
          · exact ih h
          · split at h
            · exact ih h
            · contradiction
        · exact classify_completed_user h
  unfold Attempt.run at done
  split at done
  · contradiction
  · exact restart done

theorem classify_trap {tid : Tid} {state stopped : KernelState} {trap : Trap}
    (h : Attempt.classify tid state = .trap trap stopped) :
    stopped = state ∧ state.external.current = some tid := by
  unfold Attempt.classify at h
  split at h
  · exact nomatch h
  · rename_i hc
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc
    split at h
    · exact nomatch h
    · split at h
      · cases h; exact ⟨rfl, hc⟩
      all_goals (try split at h) <;> (try split at h) <;> (try split at h) <;> exact nomatch h

theorem runRestarting_trap_current {p : Machine.Platform} {tid : Tid} {tsc : BitVec 64}
    {pageFaultPresent : Bool} {failingStackGrowth : Option Nat}
    {accelerators : Attempt.Accelerators} {fuel : Nat} {bits : List Bool} {s stopped : KernelState}
    {trap : Trap}
    (h : Attempt.runRestarting p tid tsc pageFaultPresent failingStackGrowth accelerators fuel bits
      s = .trap trap stopped) :
    stopped.external.current = some tid := by
  induction fuel generalizing failingStackGrowth bits s with
  | zero => simp [Attempt.runRestarting] at h
  | succ fuel ih =>
    unfold Attempt.runRestarting at h
    split at h
    · exact nomatch h
    · split at h
      all_goals first
        | (cases h; done)
        | skip
      split at h
      · rename_i trap' stopped' hcl
        split at h
        · exact ih h
        · split at h
          · exact ih h
          · cases h
            obtain ⟨rfl, hc⟩ := classify_trap hcl
            exact hc
      · obtain ⟨rfl, hc⟩ := classify_trap h
        exact hc

theorem run_trap_current {p : Machine.Platform} {s stopped : KernelState} {tid : Tid}
    {task : KernelData.UserExecution s.external tid} {inputs : StepInputs} {trap : Trap}
    (h : Attempt.run p s task inputs = .trap trap stopped) :
    stopped.external.current = some tid := by
  unfold Attempt.run at h
  split at h
  · exact nomatch h
  · exact runRestarting_trap_current h

end LinuxUserProofs
