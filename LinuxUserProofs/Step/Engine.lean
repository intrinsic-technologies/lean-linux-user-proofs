import X86Proofs.Step.AfterStep
import LinuxUserProofs.Step.Attempt
import LinuxUserProofs.Step.MemoryModel
import LinuxUserProofs.Step.Refusal

namespace LinuxUserProofs

open X86 X86.Machine X86.Helpers X86Proofs
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

abbrev ReadyToStepAt (tsc : BitVec 64) (pageFaultPresent : Bool) (s : KernelState) : Prop :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  ReadyToStep s

abbrev StepAt (tsc : BitVec 64) (pageFaultPresent : Bool) (s u : KernelState) : Prop :=
  letI : Bindings := Profile.bindings tsc
  X86.Machine.step s ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
      ⟨Platform.deliver⟩ =
    some (.next u)

theorem ReadyToStepAt.of_inputs {tsc tsc' : BitVec 64} {pageFaultPresent pageFaultPresent' : Bool}
    {s : KernelState} (h : ReadyToStepAt tsc pageFaultPresent s) :
    ReadyToStepAt tsc' pageFaultPresent' s := by
  obtain ⟨hcpu, hready, ⟨lzcnt, mmx, sse, sse2, cetSS, cmpxchg16b⟩, hmodel⟩ := h
  exact @ReadyToStep.mk KernelData _ (Profile.bindings tsc')
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent')⟩ ⟨Platform.deliver⟩
    (memoryModel tsc' pageFaultPresent') s hcpu hready
    (@DecoderFeatures.mk (Profile.bindings tsc') KernelData s lzcnt mmx sse sse2 cetSS
      cmpxchg16b) hmodel

theorem ReadyToStepAt.attemptState {tsc : BitVec 64} {pageFaultPresent : Bool} {s : KernelState}
    (h : ReadyToStepAt tsc pageFaultPresent s) (bits : List Bool) :
    ReadyToStepAt tsc pageFaultPresent (attemptState s bits) :=
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  ReadyToStep.of_fixedPart (s := s) h rfl rfl

structure SameTasks (s u : KernelData) : Prop where
  current : u.current = s.current
  tasks : u.tasks = s.tasks
  openFiles : u.openFiles = s.openFiles
  processes : u.processes = s.processes

theorem SameTasks.of_eq {s u : KernelData} (h : u = s) : SameTasks s u := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem SameTasks.of_backing {s u : KernelData} {backing : BackingStore}
    (h : u = { s with backing }) : SameTasks s u := by
  subst u
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem SameTasks.trans {s u v : KernelData} (h : SameTasks s u) (h' : SameTasks u v) :
    SameTasks s v :=
  ⟨h'.current.trans h.current, h'.tasks.trans h.tasks, h'.openFiles.trans h.openFiles,
    h'.processes.trans h.processes⟩

theorem SameTasks.write {s u : KernelData} (h : SameTasks s u) (address : BitVec 64)
    (byte : UInt8) : SameTasks s (PhysicalMemory.write u address byte) := by
  change SameTasks s (LinuxUser.Machine.Platform.writeByte u address.toNat byte)
  unfold LinuxUser.Machine.Platform.writeByte
  cases u.currentSpace? with
  | none => exact h
  | some space => exact h.trans (.of_backing rfl)

theorem SameTasks.memStore (kernel : KernelData) (lin : BitVec 64) {n : Nat} (v : BitVec n) :
    SameTasks kernel (memStore kernel lin v) := by
  unfold X86Proofs.memStore
  generalize List.range (n / 8) = items
  suffices h : ∀ u, SameTasks kernel u → SameTasks kernel (items.foldl (fun m i =>
      PhysicalMemory.write m (lin + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8 * i)))) u) from
    h kernel (SameTasks.of_eq rfl)
  induction items with
  | nil => exact fun _ hu => hu
  | cons i items ih => exact fun u hu => ih _ (hu.write _ _)

theorem classify_of_ready {tsc : BitVec 64} {pageFaultPresent : Bool} {s u : KernelState}
    {tid : Tid} (task : KernelData.UserExecution s.external tid)
    (hready : ReadyToStepAt tsc pageFaultPresent u) (hsame : SameTasks s.external u.external) :
    Attempt.classify tid u = .completed u := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel tsc pageFaultPresent
  have hready : ReadyToStep u := hready
  have hfound : u.external.task? tid = some task.task := by
    unfold KernelData.task?
    rw [hsame.tasks]
    exact (Option.some_get task.present).symm
  have huser : task.task.phase = .user := by
    have := task.user
    change task.task.phase.isUser = true at this
    revert this
    cases task.task.phase <;> simp [Task.Phase.isUser]
  exact classify_completed tid u task.task (hsame.current.trans task.selected) hfound huser
    hready.model.cpl
    (in64BitMode_of_flatCode64 hready.cpu.cs hready.cpu.efer.lma)
    (by simp only [debugPending, hready.ready.singleStep, hready.ready.breakpoint,
      hready.ready.busLock, hready.ready.taskSwitch, Bool.or_self])

theorem engineStep_of_ready (s u : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    (hrefusal : refusal (Attempt.fetch s.external) s.RIP = none)
    (hstep : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits) u)
    (hready : ReadyToStepAt inputs.tsc inputs.pageFaultPresent u)
    (hsame : SameTasks s.external u.external) :
    Engine.step Machine.Profile.platform s (.run inputs) = .next u [] := by
  have hcpl : s.CPL = 3 :=
    letI : Bindings := Profile.bindings inputs.tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel inputs.tsc inputs.pageFaultPresent
    (ReadyToStep.model (s := s) h).cpl
  exact engineStep_of_step Machine.Profile.platform s u tid task inputs task.selected hexecution
    hcpl hrefusal hstep (classify_of_ready task hready hsame)

theorem engineStep_legacy0 (s u : KernelState) (tid : Tid)
    (task : KernelData.UserExecution s.external tid) (inputs : StepInputs)
    (hexecution : s.external.userExecution? tid = some task)
    (h : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    (pre : List UInt8) (op : UInt8) (rest : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p)
    (hop : LegacyOpcode op.toBitVec) (hlen : pre.length < 15)
    (hcode : CodeAt s.external s.RIP (pre ++ op :: rest))
    (hlow : s.RIP.toNat + (pre ++ op :: rest).length ≤ Memory.userLimit)
    (hstep : StepAt inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits) u)
    (hready : ReadyToStepAt inputs.tsc inputs.pageFaultPresent u)
    (hsame : SameTasks s.external u.external) :
    Engine.step Machine.Profile.platform s (.run inputs) = .next u [] :=
  engineStep_of_ready s u tid task inputs hexecution h
    (refusal_of_codeAt_legacy0 s pre op rest hpre hop hlen hcode hlow) hstep hready hsame

end LinuxUserProofs
