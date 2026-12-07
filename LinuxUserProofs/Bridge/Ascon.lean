import LinuxUserProofs.Bridge.Call
import LinuxUserProofs.Bridge.Memory
import LinuxUserProofs.Step.Engine
import LinuxUserProofs.Step.StackModel
import X86Proofs.Instructions.Call.Step
import X86Proofs.Program.Execution

namespace LinuxUserProofs.Bridge.Ascon

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs LinuxUser
open LinuxUserProofs.Platform

abbrev entry : BitVec 64 := 0x101120

def Form (r : RamState) : Prop := r.RIP = entry ∧ PhysicalMemory.read r.external (r.RIP : BitVec 64) = some 0xc3

private def popped {σ : Type} [PhysicalMemory σ] (s : X86.State σ) : X86.State σ :=
  afterStep s 1 fun t => retState (withNextIP t (BitVec.add s.RIP 1#64))

private theorem popped_gpr {σ : Type} [PhysicalMemory σ] (s : X86.State σ) :
    (popped s).GPR = Vector.set s.GPR (gprIndex 4) (BitVec.add (stackPtr s) 8#64) := by
  simp only [popped, afterStep, finishStep, retState, Operand.write_reg64]
  rfl

structure RamEntry [Bindings] (r : RamState) : Prop where
  form : Form r
  ready : ReadyToStep r
  slot : MemReadable r (stackPtr r) 8
  target : (stackTop r).toNat < memoryLimit Ram
  stackSegment : r.SS = userStackSegment

private theorem ram_return [Bindings] {r : RamState} (h : RamEntry r) :
    Runner.step (returnBoundary r) r = some (.returned (popped r)) := by
  have code : BytesAt r r.RIP [0xc3] := by
    intro j hj
    have : j = 0 := by simpa using hj
    subst j
    change PhysicalMemory.read r.external (BitVec.add r.RIP 0#64) = some 0xc3
    have zero : BitVec.add r.RIP 0#64 = r.RIP := BitVec.add_zero (r.RIP : BitVec 64)
    rw [zero]
    exact h.form.2
  have step : Machine.step r = some (.next (popped r)) :=
    ret_step r h.ready code (by change r.RIP.toNat + 1 ≤ 2^32; rw [h.form.1]; decide) h.slot.readable h.target
  have ip : (popped r).RIP = (returnBoundary r).rip := afterStep_ret_rip _ _
  have sp : (popped r).GPR[4] = (returnBoundary r).rsp :=
    Operand.read_afterStep_ret_rsp r _ _
  exact X86Proofs.step_return_of_boundary step ip sp

structure Observes (watch : BitVec 64 → Prop) (r : RamState)
    (ctx : LinuxUser.Machine.ThreadContext) (space : AddressSpace) (backing : BackingStore) : Prop where
  rip : r.RIP = ctx.RIP
  regs : r.GPR = ctx.GPR
  direction : r.RFLAGS.DF = ctx.RFLAGS.DF
  bytes : Bytes watch r.external space backing

abbrev AtCPU (watch : BitVec 64 → Prop) (r : RamState) (k : KernelState) : Prop :=
  Observes watch r (.capture k) (Memory.space k.external) k.external.backing

structure Returned (tid : Tid) (watch : BitVec 64 → Prop) (r : RamState) (k : KernelState) :
    Prop extends AtCPU watch r k where
  selected : k.external.current = some tid
  ready : ReadyToStepAt 0 false k

structure Running (tid : Tid) (watch : BitVec 64 → Prop) (r : RamState) (k : KernelState) : Prop where
  task : ∃ t : KernelData.UserExecution k.external tid, k.external.userExecution? tid = some t
  observes : AtCPU watch r k
  code : CodeAt k.external k.RIP [0xc3]
  ready : ReadyToStepAt 0 false k
  stackLow : (stackPtr k).toNat + 8 ≤ Memory.userLimit
  stackRead : Accessible .Memory_Read k.external (stackPtr k) 8
  stackObserved : ∀ i < 8, watch (stackPtr k + BitVec.ofNat 64 i)

inductive Waiting (tid : Tid) (watch : BitVec 64 → Prop) (r : RamState) (k : KernelState) : Prop where
  | running (h : Running tid watch r k)
  | parked (away : k.external.current ≠ some tid)
      (task : k.external.task? tid = some t) (phase : t.phase = .parked ctx)
      (mapped : k.external.space? t.space = some space)
      (observes : Observes watch r ctx space k.external.backing)

private theorem selected_return {tid watch r k} (bare : Form r)
    (low : (stackTop r).toNat < memoryLimit Ram) (h : Running tid watch r k) (i : StepInputs) :
    ∃ u, Ordinary tid k i u ∧ Returned tid watch (popped r) u ∧ u.external = k.external := by
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate
    (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  obtain ⟨t, ht⟩ := h.task
  let s := attemptState k i.bits
  have ready : ReadyToStepAt i.tsc i.pageFaultPresent k := h.ready.of_inputs
  have start : ReadyToStep s := ready.attemptState i.bits
  have pc : k.RIP = entry := h.observes.rip.symm.trans bare.1
  have bound : k.RIP.toNat + 1 ≤ Memory.userLimit := by rw [pc]; decide
  have ptr : stackPtr r = stackPtr k := congrArg (fun g => g[gprIndex 4]) h.observes.regs
  have word : stackTop k = stackTop r := by
    change memLoad k.external (stackPtr k) 64 = memLoad r.external (stackPtr r) 64
    rw [ptr]
    exact (h.observes.bytes.load _ _ h.stackObserved).symm
  have goalLow : (stackTop s).toNat < memoryLimit KernelData := by
    change (stackTop k).toNat < 2^47
    rw [word]
    change (stackTop r).toNat < 2^32 at low
    omega
  have hs : StepAt i.tsc i.pageFaultPresent s (popped s) :=
    ret_step s start h.code bound ⟨h.stackLow, h.stackRead⟩ goalLow
  have hready : ReadyToStepAt i.tsc i.pageFaultPresent (popped s) :=
    start.afterStep_ret 1 _
  have refusal := refusal_of_codeAt_legacy0 k [] 0xc3 [] (by simp)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by decide) h.code bound
  have ordinary : Ordinary tid k i (popped s) := ⟨t, ht,
    run_of_step _ _ _ t i ready.model.cpl refusal hs
      (classify_of_ready t hready (SameTasks.of_eq rfl))⟩
  refine ⟨popped s, ordinary, ⟨⟨?_, ?_, h.observes.direction, h.observes.bytes⟩, t.selected,
    hready.of_inputs⟩, rfl⟩
  · exact (afterStep_ret_rip _ _).trans
      (word.symm.trans (afterStep_ret_rip (s := s) 1 _).symm)
  · change (popped r).GPR = (popped s).GPR
    rw [popped_gpr, popped_gpr]
    have he : r.GPR = s.GPR := h.observes.regs
    simp only [stackPtr, he]

theorem certificate [Bindings] {tid watch initial Allow} (bare : RamEntry initial)
    (frame : ∀ {k d u events}, Waiting tid watch initial k →
      (∀ i, d = .run i → k.external.current ≠ some tid) →
      Engine.step Machine.Profile.platform k d = .next u events →
      Allow k d u → Waiting tid watch initial u) :
    Certificate tid (returnBoundary initial) Allow Form
      (fun r k => r = initial ∧ Waiting tid watch initial k) (Returned tid watch) where
  covered := by
    rintro _ _ ⟨rfl, _⟩ _
    exact bare.form
  frame := fun ⟨eq, hw⟩ other step ok => ⟨eq, frame hw other step ok⟩
  advance := by
    rintro _ _ _ ⟨rfl, _⟩ _ _ hs
    rw [ram_return bare] at hs
    cases hs
  finish := by
    rintro _ _ _ ⟨rfl, hw⟩ on _ hs i
    rw [ram_return bare] at hs
    cases hs
    cases hw with
    | parked away _ _ _ _ => exact (away on).elim
    | running h =>
      obtain ⟨u, step, obs, _⟩ := selected_return bare.form bare.target h i
      exact ⟨u, step, obs⟩

theorem wrapper_prefix [Bindings] {tid watch initial Allow k ds n v} {post : RamState → Prop}
    (bare : RamEntry initial) (waiting : Waiting tid watch initial k)
    (frame : ∀ {k d u events}, Waiting tid watch initial k →
      (∀ i, d = .run i → k.external.current ≠ some tid) →
      Engine.step Machine.Profile.platform k d = .next u events →
      Allow k d u → Waiting tid watch initial u)
    (contract : ∃ fuel f, Prelude.UniqueExecution initial fuel f ∧ post f)
    (trace : Trace tid Allow k ds n v) :
    (n = 0 ∧ Waiting tid watch initial v) ∨
    ∃ before after u f, ds = before ++ after ∧ Trace tid Allow k before 1 u ∧
      post f ∧ Returned tid watch f u := by
  obtain ⟨_, f, ⟨b, boundary, _, minimal⟩, hf⟩ := contract
  have computed := nearReturn64Boundary_eq initial
    (DataModel.modelReady_dataReady bare.ready.model) bare.stackSegment bare.slot
  rw [computed] at boundary
  cases boundary
  have p : Path (returnBoundary initial) 1 initial (popped initial) := .last (ram_return bare)
  have ef := (minimal 1 _ p.run).2
  rcases (certificate bare frame).prefix p ⟨rfl, waiting⟩ trace with
    ⟨lt, t, _, _, wait⟩ | ⟨pre, rest, u, split, steps, obs⟩
  · exact .inl ⟨by omega, wait⟩
  · exact .inr ⟨pre, rest, u, _, split, steps, ef.symm ▸ hf, obs⟩

theorem zero_rounds [Bindings] {tid watch initial Allow k ds n v}
    (bare : RamEntry initial) (waiting : Waiting tid watch initial k)
    (frame : ∀ {k d u events}, Waiting tid watch initial k →
      (∀ i, d = .run i → k.external.current ≠ some tid) →
      Engine.step Machine.Profile.platform k d = .next u events →
      Allow k d u → Waiting tid watch initial u)
    (trace : Trace tid Allow k ds n v) :
    (n = 0 ∧ Waiting tid watch initial v) ∨
    ∃ before after u, ds = before ++ after ∧ Trace tid Allow k before 1 u ∧
      u.external.current = some tid ∧ ReadyToStepAt 0 false u ∧
      u.RIP = stackTop initial ∧ u.GPR = Vector.set initial.GPR (gprIndex 4) (BitVec.add (stackPtr initial) 8#64) ∧
      u.RFLAGS.DF = initial.RFLAGS.DF ∧ Bytes watch initial.external (Memory.space u.external)
        u.external.backing := by
  have boundary := nearReturn64Boundary_eq initial
    (DataModel.modelReady_dataReady bare.ready.model) bare.stackSegment bare.slot
  have path : Path (returnBoundary initial) 1 initial (popped initial) := .last (ram_return bare)
  obtain ⟨fuel, unique⟩ := Returns.unique_of_boundary boundary path.run
  rcases wrapper_prefix bare waiting frame
      (post := fun f => f = popped initial) ⟨fuel, _, unique, rfl⟩ trace with
    h | ⟨pre, rest, u, _, split, tr, rfl, obs⟩
  · exact .inl h
  · exact .inr ⟨pre, rest, u, split, tr, obs.selected, obs.ready, obs.rip.symm.trans (afterStep_ret_rip _ _),
      obs.regs.symm.trans (popped_gpr initial), obs.direction.symm, obs.bytes⟩

end LinuxUserProofs.Bridge.Ascon
