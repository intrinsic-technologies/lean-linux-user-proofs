import LinuxUserProofs.VM.Engine
import X86Proofs.Core.Float
import X86Proofs.Core.X87
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.VM.Quiet
import LinuxUserPrelude.Entry.Load

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Platform

noncomputable def environmentState : KernelState :=
  Machine.initialState Machine.Profile.platform default

private theorem reports_environment (f : CPUID_Feature)
    (h : (letI := (Profile.bindings 0).processor.cpuidBinding (σ := KernelData)
      ((Read_CPUID_Feature f).run environmentState).1.toOption).isSome = true) :
    ∃ b, @Prelude.ReportsCPUFeature KernelData (Profile.bindings 0).processor environmentState f b :=
  Option.isSome_iff_exists.mp h

theorem processorReady_environment : ProcessorReady environmentState where
  efer := ⟨by decide, by decide⟩
  cr4 := ⟨by decide, by decide⟩
  debug := ⟨by decide⟩
  aet := by decide
  event := by decide
  active := by decide
  msr := by decide
  features := @DecoderFeatures.mk (Profile.bindings 0) KernelData environmentState
    (reports_environment _ (by decide +kernel)) (reports_environment _ (by decide +kernel))
    (reports_environment _ (by decide +kernel)) (reports_environment _ (by decide +kernel))
    (reports_environment _ (by decide +kernel)) (reports_environment _ (by decide +kernel))
  cr0Value := by decide
  cr4Value := by decide
  supported := by decide

theorem syscallSetup_environment : SyscallSetup environmentState :=
  ⟨by decide, by decide⟩

theorem startThread_ready (entry stackPointer : Nat) :
    ThreadReady (Loader.startThread Machine.Profile.platform entry stackPointer) := by
  let c₀ := Loader.startThread Machine.Profile.platform 0 0
  have hvalid : Profile.validSegments
      (Loader.startThread Machine.Profile.platform entry stackPointer) = true := by
    change Profile.validSegments c₀ = true
    decide
  exact {
    cs := flatCode64_of_validSegments _ hvalid
    sti := by change c₀.Event_Blocked.STI_BLOCKING = false; decide
    movss := by change c₀.Event_Blocked.MOVSS_BLOCKING = false; decide
    singleStep := by change c₀.Debug_Single_Step_Trap_Detected = false; decide
    taskSwitch := by change c₀.Debug_Task_Switch_Trap_Detected = false; decide
    breakpoint := by change c₀.Debug_Breakpoint_Trap_Detected = false; decide
    busLock := by change c₀.Debug_Bus_Lock_Trap_Detected = false; decide
    tf := ⟨by change c₀.RFLAGS.TF = 0; decide⟩
    rf := ⟨by change c₀.RFLAGS.RF = 0; decide⟩
    ac := by change c₀.RFLAGS.AC = 0; decide
    repeatClear := by change c₀.Repeat_String_Operation = false; decide
    valid := hvalid
    fsgs := ⟨fsgsReady_startThread _ entry stackPointer, rfl⟩ }

section Build

variable (program : Loader.Executable) (input : Loader.Input) (launch : Loader.Launch)
  (choice : Loader.Choice) (tid : Tid) (interpreter : Option Loader.Interpreter)

def buildContext : ThreadContext :=
  Loader.startThread Machine.Profile.platform
    (Loader.entryPoint program choice interpreter)
    (Loader.layout program input launch choice).stackPointer

theorem build_eq :
    Loader.build Machine.Profile.platform program input launch choice tid interpreter =
      (buildContext program input launch choice interpreter).installUser
        (Machine.initialState Machine.Profile.platform
          (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external) :=
  rfl

theorem build_capture :
    ThreadContext.capture (Loader.build Machine.Profile.platform program input launch choice tid interpreter) =
      buildContext program input launch choice interpreter :=
  rfl

theorem build_CPL : (Loader.build Machine.Profile.platform program input launch choice tid interpreter).CPL = 3 :=
  rfl

theorem build_RIP :
    (Loader.build Machine.Profile.platform program input launch choice tid interpreter).RIP =
      BitVec.ofNat 64 (Loader.entryPoint program choice interpreter) :=
  rfl

theorem build_current :
    (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external.current =
      some tid :=
  rfl

theorem build_only (t : Tid) (task : Task)
    (h : (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external.task? t =
      some task) : t = tid := by
  by_cases hne : t = tid
  · exact hne
  have : compare tid t ≠ .eq := fun he => hne (Std.LawfulEqCmp.eq_of_compare he).symm
  simp [Loader.build, ThreadContext.installUser, ThreadContext.install, Machine.initialState,
    KernelData.setTask, KernelData.task?, this] at h

theorem build_process_live {pid : ProcessId} {process : Process}
    (found : (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external.process? pid =
      some process) : process.exitStatus = none := by
  let group : Process := { Process.afterExec launch.keptLimits launch.inherited.ignoredSignals with
    externalParent := launch.inherited.parentTgid.map .pid, childSubreaper := launch.inherited.childSubreaper
    unkillableCleared := launch.inherited.unkillableCleared && tid.toProcessId == ProcessId.namespaceInit }
  change ((∅ : Std.TreeMap ProcessId Process).insert tid.toProcessId group).get? pid = some process at found
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · rw [← Option.some.inj found]
    rfl
  · contradiction

theorem build_task : ∃ task,
    (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external.task? tid =
      some task ∧ task.phase = .user ∧ task.space = ⟨0⟩ ∧ task.process = tid.toProcessId ∧
      task.pendingSignals = [] ∧ task.signalPending = false ∧ task.seccompFilters = [] ∧ task.robustHead = 0 := by
  simp [Loader.build, ThreadContext.installUser, ThreadContext.install, Machine.initialState,
    KernelData.setTask, KernelData.task?, Task.signalPending, Task.unblockedSignals]

theorem build_processorReady :
    ProcessorReady (Loader.build Machine.Profile.platform program input launch choice tid interpreter) :=
  processorReady_environment.install (buildContext program input launch choice interpreter) 3
    (buildContext program input launch choice interpreter).RIP
    (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external

theorem build_syscallSetup :
    SyscallSetup (Loader.build Machine.Profile.platform program input launch choice tid interpreter) :=
  syscallSetup_environment.install (buildContext program input launch choice interpreter) 3
    (buildContext program input launch choice interpreter).RIP
    (Loader.build Machine.Profile.platform program input launch choice tid interpreter).external

theorem build_ready :
    ThreadReady (ThreadContext.capture
      (Loader.build Machine.Profile.platform program input launch choice tid interpreter)) :=
  startThread_ready _ _

theorem load_eq_build {s : KernelState}
    (h : Loader.load Machine.Profile.platform program input launch choice tid = .ok s) :
    ∃ interpreter, s = Loader.build Machine.Profile.platform program input launch choice tid
      interpreter :=
  load_ok_build h

end Build

def OnlyTask (s : KernelState) (t : Tid) : Prop :=
  ∀ t' task, s.external.task? t' = some task → t' = t

theorem OnlyTask.toList {s : KernelState} {t : Tid} {task : Task}
    (only : OnlyTask s t) (found : s.external.task? t = some task) :
    s.external.tasks.toList = [(t,task)] := by
  let single : Std.TreeMap Tid Task := (∅ : Std.TreeMap Tid Task).insert t task
  have eq : s.external.tasks.Equiv single := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro id
    by_cases same : id = t
    · subst id; change s.external.tasks[t]? = some task at found; simpa [single] using found
    · have absent : s.external.task? id = none := by
        cases h : s.external.task? id with
        | none => rfl
        | some other => exact (same (only _ _ h)).elim
      change s.external.tasks[id]? = none at absent
      rw [absent]
      simp [single,show compare t id ≠ .eq from
        fun h => same (Std.LawfulEqCmp.eq_of_compare h).symm]
  exact eq.toList_eq.trans rfl

def EntersAt {σ : Type} (img : Image σ) (a : BitVec 64) : Prop :=
  ∃ f F body, img.fnAt a = some f ∧ img.func f = some F ∧ F.blocks F.entry = some body

theorem EntersAt.enterAt {σ : Type} {img : Image σ} {a : BitVec 64} (h : EntersAt img a)
    (args : CFG.Values Value Reg.count) (m : σ) (stack : List (Frame σ)) :
    ∃ t, Thread.enterAt img a args m stack = some t := by
  obtain ⟨f, F, body, hfn, hF, hb⟩ := h
  refine ⟨⟨f, F.entry, 0, ⟨args, body, m⟩, stack⟩, ?_⟩
  simp only [Thread.enterAt, hfn, Thread.enterFn, hF]
  exact Thread.enter_of_blocks hF hb _ _ _

noncomputable def launchThread (img : Image KernelData) (s : KernelState) (tid : Tid)
    (thread : Option (Thread KernelData)) : State img where
  machine := s
  positions t := if t = tid then thread.map .user else none

noncomputable def launchState (img : Image KernelData) (s : KernelState) (tid : Tid) : State img :=
  launchThread img s tid (Thread.enterAt img s.RIP (argsOf (ThreadContext.capture s)) s.external [])

variable {img : Image KernelData}

theorem stackOk_nil (ret : Nat) : X86Proofs.VM.StackOk img 0 ret ([] : List (Frame KernelData)) :=
  .nil (by simp [maskLe])

private theorem agrees_launchThread (G : Image.Instrs engineMachine img) {s : KernelState} {tid : Tid}
    {task : Task} (hcurrent : s.external.current = some tid)
    (htask : s.external.task? tid = some task) (huser : task.phase = .user) (hcpl : s.CPL = 3)
    (hready : ThreadReady (ThreadContext.capture s)) (hproc : ProcessorReady s)
    (hsetup : SyscallSetup s) (hcode : CodeInSpace img s.external task.space)
    {th : Thread KernelData}
    (hb : G.lifting.Boundary th (ThreadContext.capture s))
    (hstore : th.cursor.store = s.external) (hstack : th.stack = []) :
    Agrees G.lifting (launchThread img s tid (some th)) ∧
      Running (launchThread img s tid (some th)) tid th := by
  have hpos : (launchThread img s tid (some th)).positions tid = some (.user th) := by
    simp [launchThread]
  have hpos' : ∀ t pos, (launchThread img s tid (some th)).positions t = some pos →
      t = tid ∧ pos = .user th := by
    intro t pos h
    by_cases ht : t = tid
    · subst ht
      rw [hpos] at h
      exact ⟨rfl, (Option.some.inj h).symm⟩
    · simp [launchThread, ht] at h
  refine ⟨⟨fun _ => ⟨⟨task.space, hcode, fun t pos h => ?_⟩, hproc, hsetup⟩,
    fun t pos h => ?_⟩, ⟨hcurrent, hpos, task, htask, huser⟩⟩
  · obtain ⟨rfl, -⟩ := hpos' t pos h
    exact ⟨task, htask, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hpos' t pos h
    refine ⟨task, ThreadContext.capture s, htask, ?_, hready.readyIn img.code, hb, ?_, hstore,
      fun _ => hcpl⟩
    · rw [huser]
      exact userContext?_user hcurrent
    · intro r hr
      rw [hstack] at hr
      exact nomatch hr

theorem Agrees.launch (G : Image.Instrs engineMachine img) {s : KernelState} {tid : Tid}
    {task : Task} (hcurrent : s.external.current = some tid)
    (htask : s.external.task? tid = some task) (huser : task.phase = .user) (hcpl : s.CPL = 3)
    (hready : ThreadReady (ThreadContext.capture s)) (hproc : ProcessorReady s)
    (hsetup : SyscallSetup s) (hcode : CodeInSpace img s.external task.space)
    {th : Thread KernelData}
    (hth : Thread.enterAt img s.RIP (argsOf (ThreadContext.capture s)) s.external [] = some th) :
    Agrees G.lifting (launchState img s tid) ∧ Running (launchState img s tid) tid th := by
  have hb : G.lifting.Boundary th (ThreadContext.capture s) := by
    unfold Thread.enterAt at hth
    split at hth
    · exact nomatch hth
    · rename_i f hfnAt
      unfold Thread.enterFn at hth
      split at hth
      · exact nomatch hth
      · rename_i F hF
        obtain ⟨F', hF', haddr⟩ := G.lifting.fnAt hfnAt
        rw [hF] at hF'
        obtain rfl := Option.some.inj hF'
        obtain ⟨e, he, -⟩ := Image.func_eq_some hF
        exact G.lifting.enter s.external (hready.readyIn img.code) haddr
          ⟨e, he, stackOk_nil _⟩ hth
  have hstore : th.cursor.store = s.external := by
    unfold Thread.enterAt at hth
    split at hth
    · exact nomatch hth
    · obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some hth
      rfl
  have hstack : th.stack = [] := by
    unfold Thread.enterAt at hth
    split at hth
    · exact nomatch hth
    · exact Thread.enterFn_stack_eq hth
  unfold launchState
  rw [hth]
  exact agrees_launchThread G hcurrent htask huser hcpl hready hproc hsetup hcode hb hstore hstack

theorem Agrees.load (G : Image.Instrs engineMachine img) {program : Loader.Executable}
    {input : Loader.Input} {launch : Loader.Launch} {choice : Loader.Choice} {tid : Tid}
    {s : KernelState}
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (hcode : CodeInSpace img s.external ⟨0⟩) (hentry : EntersAt img s.RIP) :
    ∃ th, Thread.enterAt img s.RIP (argsOf (ThreadContext.capture s)) s.external [] = some th ∧
      Agrees G.lifting (launchState img s tid) ∧ Running (launchState img s tid) tid th := by
  obtain ⟨th, hth⟩ := hentry.enterAt (argsOf (ThreadContext.capture s)) s.external []
  obtain ⟨interpreter, hs⟩ := load_eq_build program input launch choice tid hload
  subst hs
  obtain ⟨task, htask, huser, hspace, -⟩ := build_task program input launch choice tid interpreter
  refine ⟨th, hth, Agrees.launch G (build_current program input launch choice tid interpreter)
    htask huser (build_CPL program input launch choice tid interpreter)
    (build_ready program input launch choice tid interpreter)
    (build_processorReady program input launch choice tid interpreter)
    (build_syscallSetup program input launch choice tid interpreter) (by rw [hspace]; exact hcode)
    hth⟩

theorem loadedWith_build {α : Type} [Elf.ByteSource α] {file : α} {input : Loader.Input}
    {launch : Loader.Launch} {s : KernelState} {tid : Tid} {a : BitVec 64}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid)
    (hentry : EntryOf file a = true) :
    ∃ program choice, LinuxUserPrelude.readExecutable file = .ok program ∧
      program.type ≠ Loader.ET_DYN ∧
      s = Loader.build Machine.Profile.platform program input launch choice tid none ∧
        s.RIP = a := by
  obtain ⟨program, choice, hread, -, hload⟩ := h
  simp only [EntryOf, hread, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Option.isNone_iff_eq_none] at hentry
  obtain ⟨⟨htype, hstatic⟩, hrip⟩ := hentry
  have hs := load_ok_eq_build hload hstatic
  refine ⟨program, choice, hread, htype, hs, ?_⟩
  rw [hs, build_RIP, ← hrip]
  simp only [Loader.entryPoint, Option.elim, bias_eq_zero htype choice, Loader.add64,
    Nat.add_zero, Loader.wordModulus]
  apply BitVec.eq_of_toNat_eq
  simp

theorem loadedWith_mxcsrPre {α : Type} [Elf.ByteSource α] {file : α} {input : Loader.Input}
    {launch : Loader.Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid) :
    MxcsrPre s := by
  obtain ⟨program, choice, _, _, hload⟩ := h
  obtain ⟨interpreter, hs⟩ := load_eq_build program input launch choice tid hload
  rw [hs]
  change (0x1f80 : BitVec 32).extractLsb' 7 6 = 63
  decide

theorem loadedWith_x87Reset {α : Type} [Elf.ByteSource α] {file : α} {input : Loader.Input}
    {launch : Loader.Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid) :
    s.FP87_Control = 0x37f ∧ FcwMasked s.FP87_Control ∧ fswTop s.FP87_Status = 0 ∧
      fswES s.FP87_Status = 0 ∧ s.FP87_Tag_Word = 0xffff := by
  obtain ⟨program, choice, _, _, hload⟩ := h
  obtain ⟨interpreter, hs⟩ := load_eq_build program input launch choice tid hload
  rw [hs]
  change (0x37f : BitVec 16) = 0x37f ∧ FcwMasked 0x37f ∧ fswTop 0 = 0 ∧
    fswES 0 = 0 ∧ (0xffff : BitVec 16) = 0xffff
  unfold FcwMasked fswTop fswES
  decide

theorem mxcsrPre_installUser (c : ThreadContext) (t : KernelState) :
    MxcsrPre (c.installUser t) ↔ c.MXCSR.extractLsb' 7 6 = 63 := Iff.rfl

theorem mxcsrPre_install_capture (s t : KernelState) :
    MxcsrPre ((ThreadContext.capture s).install t) ↔ MxcsrPre s := Iff.rfl

theorem mxcsrPre_syscallReturn (e : SyscallEntry) (value : BitVec 64) (s : KernelState) :
    MxcsrPre ((e.complete value).installUser s) ↔ e.context.MXCSR.extractLsb' 7 6 = 63 := Iff.rfl

theorem Agrees.loadedWith (G : Image.Instrs engineMachine img) {α : Type} [Elf.ByteSource α]
    {file : α} {input : Loader.Input} {launch : Loader.Launch} {s : KernelState} {tid : Tid}
    {a : BitVec 64}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid)
    (hentry : EntryOf file a = true) (hcode : CodeInSpace img s.external ⟨0⟩)
    (hat : EntersAt img a) :
    ∃ th, Thread.enterAt img a (argsOf (ThreadContext.capture s)) s.external [] = some th ∧
      Agrees G.lifting (launchState img s tid) ∧ Running (launchState img s tid) tid th := by
  obtain ⟨-, -, -, -, -, hrip⟩ := loadedWith_build h hentry
  obtain ⟨_, _, -, -, hload⟩ := h
  have := Agrees.load G hload hcode (hrip ▸ hat)
  rw [hrip] at this
  exact this

theorem Agrees.launchFile (G : Image.Instrs engineMachine img) {α : Type} [Elf.ByteSource α]
    {file : α} {a : BitVec 64} (hcode : CodeLoaded file img.code = true)
    (hentry : EntryOf file a = true) (hat : EntersAt img a) {input : Loader.Input}
    {launch : Loader.Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid) :
    ∃ th, Thread.enterAt img a (argsOf (ThreadContext.capture s)) s.external [] = some th ∧
      Agrees G.lifting (launchState img s tid) ∧ Running (launchState img s tid) tid th :=
  Agrees.loadedWith G h hentry (codeInSpace_of_loadedWith h hcode) hat

theorem Agrees.launchFileNamed (G : Image.Instrs engineMachine img) {α : Type} [Elf.ByteSource α]
    {file : α} {a : BitVec 64} {f : Sym} {F : Func KernelData} {body : Body KernelData}
    (hcode : CodeLoaded file img.code = true) (hentry : EntryOf file a = true)
    (hF : img.func f = some F) (hb : F.blocks F.entry = some body)
    (haddr : img.blockAddr f F.entry = some a) {input : Loader.Input}
    {launch : Loader.Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid) :
    ∃ th, Thread.enterFn img f (argsOf (ThreadContext.capture s)) s.external [] = some th ∧
      Agrees G.lifting (launchThread img s tid (some th)) ∧
      Running (launchThread img s tid (some th)) tid th := by
  obtain ⟨_, _, _, _, _, hrip⟩ := loadedWith_build h hentry
  have hspace := codeInSpace_of_loadedWith h hcode
  obtain ⟨program, choice, _, _, hload⟩ := h
  obtain ⟨interpreter, hs⟩ := load_eq_build program input launch choice tid hload
  subst hs
  obtain ⟨task, htask, huser, hspaceId, _⟩ := build_task program input launch choice tid interpreter
  have hready := build_ready program input launch choice tid interpreter
  let initial := Loader.build Machine.Profile.platform program input launch choice tid interpreter
  let args := argsOf (ThreadContext.capture initial)
  have hth := Thread.enter_of_blocks hF hb args initial.external []
  have hfn : Thread.enterFn img f args initial.external [] =
      some ⟨f, F.entry, 0, ⟨args, body, initial.external⟩, []⟩ := by
    simpa only [Thread.enterFn, hF] using hth
  refine ⟨_, hfn, agrees_launchThread G (build_current program input launch choice tid interpreter) htask huser
    (build_CPL program input launch choice tid interpreter) hready (build_processorReady program input launch choice tid interpreter)
    (build_syscallSetup program input launch choice tid interpreter) (hspaceId ▸ hspace) ?_ rfl rfl⟩
  obtain ⟨e, he, _⟩ := Image.func_eq_some hF
  exact G.lifting.enter _ (hready.readyIn img.code) (haddr.trans (congrArg some hrip.symm))
    ⟨e, he, stackOk_nil _⟩ hth

theorem launchFile_task {α : Type} [Elf.ByteSource α] {file : α} {input : Loader.Input}
    {launch : Loader.Launch} {s : KernelState} {tid : Tid}
    (h : LinuxUserPrelude.LoadedWith Machine.Profile.platform file input launch s tid) :
    s.external.current = some tid ∧ OnlyTask s tid ∧ Quiet s.external ∧
      ∃ task, s.external.task? tid = some task ∧ task.phase = .user ∧ task.pendingSignals = [] ∧ task.signalPending = false ∧
        task.seccompFilters = [] ∧ task.robustHead = 0 := by
  obtain ⟨program, choice, -, -, hload⟩ := h
  have hquiet := Quiet.of_load hload
  obtain ⟨interpreter, hs⟩ := load_eq_build program input launch choice tid hload
  subst hs
  obtain ⟨task, htask, huser, -, -, hsignals, hpending, hfilters, hrobust⟩ :=
    build_task program input launch choice tid interpreter
  exact ⟨build_current program input launch choice tid interpreter,
    fun t task' ht => build_only program input launch choice tid interpreter t task' ht, hquiet,
    task, htask, huser, hsignals, hpending, hfilters, hrobust⟩

end LinuxUserProofs.VM
