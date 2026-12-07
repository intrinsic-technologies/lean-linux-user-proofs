import LinuxUserProofs.Generated.Unary
import LinuxUserProofs.Instructions.Syscall
import LinuxUserProofs.Process.BlockFrame
import LinuxUserProofs.Process.InstructionFrame
import LinuxUserProofs.Process.NetworkFrame
import LinuxUserProofs.Process.ScheduleFrame
import LinuxUserProofs.Process.SleepFrame

namespace LinuxUserProofs.KernelGrowth

open LinuxUser LinuxUser.Syscalls LinuxUserProofs.EngineProjection LinuxUserProofs.TwoProcessFrame

structure KernelGrows (before after : KernelData) : Prop where
  hostFacts : after.hostFacts = before.hostFacts
  cursor : before.backing.nextPage ≤ after.backing.nextPage

namespace KernelGrows

theorem refl (k : KernelData) : KernelGrows k k :=
  ⟨rfl, Nat.le_refl _⟩

theorem trans {a b c : KernelData} (first : KernelGrows a b) (second : KernelGrows b c) :
    KernelGrows a c :=
  ⟨second.hostFacts.trans first.hostFacts, Nat.le_trans first.cursor second.cursor⟩

theorem mmapMinAddr {a b : KernelData} (step : KernelGrows a b) : b.mmapMinAddr = a.mmapMinAddr := by
  simp only [KernelData.mmapMinAddr, step.hostFacts]

theorem mmapMinAddrAtLeast {a b : KernelData} (step : KernelGrows a b) :
    b.mmapMinAddrAtLeast = a.mmapMinAddrAtLeast := by
  simp only [KernelData.mmapMinAddrAtLeast, step.mmapMinAddr, KernelData.dacMmapMinAddr,
    step.hostFacts]

theorem placementFloor {a b : KernelData} (step : KernelGrows a b) :
    b.placementFloor = a.placementFloor :=
  congrArg (max BackingStore.pageSize) step.mmapMinAddrAtLeast

theorem stackGuardGap {a b : KernelData} (step : KernelGrows a b) :
    b.stackGuardGap = a.stackGuardGap := by
  simp only [KernelData.stackGuardGap, step.hostFacts]

end KernelGrows

theorem network_grows {p : LinuxUser.Machine.Platform} {s u : KernelState}
    {id : SocketId} {event : LinuxUser.Socket.NetworkEvent} {events : List Event}
    (step : Engine.step p s (.network id event) = .next u events) :
    KernelGrows s.external u.external := by
  obtain ⟨_, found, enabled⟩ := network_enabled_of_step step
  obtain ⟨rfl, _⟩ := network_step found enabled step
  exact ⟨rfl, Nat.le_refl _⟩

theorem userSwitch_grows {s u : KernelState} {fromTid toTid : Tid} {outgoing incoming : Task}
    {saved : LinuxUser.Machine.ThreadContext} {events : List Event}
    (step : UserSwitch s u fromTid toTid outgoing incoming saved events) :
    KernelGrows s.external u.external := by
  rw [step.tables]
  exact ⟨rfl, Nat.le_refl _⟩

theorem sleep_resume_grows {p : LinuxUser.Machine.Platform} {s u : KernelState} {tid : Tid}
    {task : Task} {entry : SyscallEntry} {sleep : Sleep} {sec ns : Nat} {time : TimeState}
    {events : List Event}
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (other : s.external.current ≠ some tid) (range : sec < 2^64)
    (observed : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (reached : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (noKvm : VM.NoKvm s.external)
    (step : Engine.step p s (.resume tid [.value sec, .value ns]) = .next u events) :
    KernelGrows s.external u.external := by
  obtain ⟨rfl, _⟩ := sleep_resume_frame found blocked other range observed reached noKvm step
  exact ⟨rfl, Nat.le_refl _⟩

theorem sleep_interrupt_grows {p : LinuxUser.Machine.Platform} {s u : KernelState} {tid : Tid}
    {task : Task} {entry : SyscallEntry} {sleep : Sleep} {events : List Event}
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (other : s.external.current ≠ some tid) (signal : task.signalPending = true)
    (absolute : sleep.remainder = none) (noKvm : VM.NoKvm s.external)
    (step : Engine.step p s (.resume tid [.interrupt]) = .next u events) :
    KernelGrows s.external u.external := by
  obtain ⟨rfl, _⟩ := sleep_interrupt_frame found blocked other signal absolute noKvm step
  exact ⟨rfl, Nat.le_refl _⟩

theorem wait4_block_grows {p : LinuxUser.Machine.Platform} {s u : KernelState} {tid : Tid}
    {task : Task} {entry : SyscallEntry} {proc : Process} {answers : List Answer} {events : List Event}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .syscall entry) (unfiltered : task.seccompFilters = [])
    (number : Engine.syscallNumber entry.context = Wait4.number)
    (options : (Engine.syscallArguments entry.context).arg3.setWidth 32 = 0)
    (positive : 0 < ((Engine.syscallArguments entry.context).arg1.setWidth 32).toInt)
    (group : s.external.process? ⟨((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat⟩ =
      some proc)
    (parent : proc.parentThread = some tid) (live : proc.exitStatus = none)
    (step : Engine.step p s (.reply answers) = .next u events) : KernelGrows s.external u.external := by
  rw [(wait4_block_frame current found phase unfiltered number options positive group parent live step).2.2]
  simp only [afterBlock]
  split <;> exact ⟨rfl, Nat.le_refl _⟩

theorem syscall_entry_grows (s : KernelState) (tid : Tid) (task : Task) (bits : List Bool) :
    KernelGrows s.external (Syscall.pending s tid task bits).external :=
  ⟨rfl, Nat.le_refl _⟩

theorem certifiedRun_grows {s u : KernelState} {tid : Tid} {inputs : StepInputs}
    {cs : List X86Proofs.Component} {events : List Event} (cert : CertifiedRun s tid inputs cs)
    (actual : Engine.step LinuxUser.Machine.Profile.platform s (.run inputs) = .next u events) :
    KernelGrows s.external u.external := by
  cases cert with
  | @ofStepEffect task pre code effect selected ready certificate image guard form =>
    letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings inputs.tsc
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
    letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel inputs.tsc inputs.pageFaultPresent
    have before := ready.attemptState inputs.bits
    obtain ⟨v, next, after, holds⟩ := certificate (attemptState s inputs.bits) before image guard
    obtain ⟨_, backing⟩ := holds.agrees.grow
    have tasks : SameTasks s.external v.external := SameTasks.of_backing backing
    have step := engineStep_of_ready s v tid task inputs selected ready form next after tasks
    have frame := Generated.generated_platform_frame (attemptState s inputs.bits) v inputs.tsc
      inputs.pageFaultPresent next
    have host := congrArg KernelData.hostFacts backing
    rw [← (Step.Result.next.inj (step.symm.trans actual)).1]
    exact ⟨host, frame.cursor⟩

end LinuxUserProofs.KernelGrowth
