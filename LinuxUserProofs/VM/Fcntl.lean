import LinuxUserProofs.VM.Close
import LinuxUserProofs.VM.Timer

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

variable {cpu : CpuInfo}

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}

theorem fcntl_absent_exact (k : KernelData) (args : RawArguments) (answers : List Answer)
    {table : FileTable} (htable : k.currentFileTable? = some table)
    (absent : table.descriptors.get? (args.arg1.setWidth 32).toNat = none)
    (present : k.currentTask?.isSome = true) (hkvm : NoKvm k) :
    Syscalls.execute k Fcntl.number args answers cpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result, k, []⟩ else .error (.input .extra) := by
  have ran : (Outcome.returns <$> Fcntl.execute (Fcntl.Arguments.decode args)).run
      ⟨k, answers, [], none, cpu⟩ =
      .ok (.returns Errno.EBADF.result, ⟨k, answers, [], none, cpu⟩) := by
    simp only [Fcntl.execute, Fcntl.Arguments.decode, getFileTable, StateT.run_map, StateT.run_bind,
    StateT.run_get, pure_bind, htable, StateT.run_pure, descriptorContext_run_none k table _ _ absent]
    rfl
  exact runOutcome_release_rest k k answers answers _ _ ran hkvm.allKvmReferenced present

theorem fcntl_descriptorFlags_exact (k : KernelData) (args : RawArguments) (answers : List Answer)
    (task : Task) (process : Process) (table : FileTable) (c : DescriptorContext k table)
    (htask : k.currentTask? = some task) (hprocess : k.currentProcess? = some process)
    (htable : k.currentFileTable? = some table) (hfd : (args.arg1.setWidth 32).toNat = c.descriptor)
    (setFlag : Bool) (hcmd : args.arg2.setWidth 32 = if setFlag then 2 else 1) (hkvm : NoKvm k) :
    let value : BitVec 64 := if setFlag then 0 else BitVec.ofNat 64 (if c.entry.closeOnExec then 1 else 0)
    let changed := k.modifyFileTable task.fileTable (·.insert c.descriptor
      {c.entry with closeOnExec := args.arg3.setWidth 32 &&& Fcntl.Arguments.FD_CLOEXEC != 0})
    let final := if setFlag then changed else k
    Syscalls.execute k Fcntl.number args answers cpu =
      if answers = [] then .ok ⟨.returns value, final, []⟩ else .error (.input .extra) := by
  intro value changed final
  have ran : (Outcome.returns <$> Fcntl.execute (Fcntl.Arguments.decode args)).run
      ⟨k, answers, [], none, cpu⟩ =
      .ok (.returns value, ⟨final, answers, [], none, cpu⟩) := by
    have hctx := descriptorContext_run k table c.descriptor c.entry c.openFile
      ⟨k, answers, [], none, cpu⟩ c.descriptorPresent c.openFilePresent
    cases setFlag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmd <;>
      simp only [Fcntl.execute, Fcntl.Arguments.decode, getFileTable, StateT.run_map,
        StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hfd, hctx, hcmd] <;>
      (split
       · rename_i hp
         change (c.openFile.hasFlag OpenFlags.O_PATH && false) = true at hp
         rw [Bool.and_false] at hp
         cases hp
       · simp only [getCurrentTask, getProcess, StateT.run_bind,
           StateT.run_get, pure_bind, htask, hprocess, StateT.run_pure]
         rfl)
  have noKvm : NoKvm final := by cases setFlag <;> exact ⟨hkvm.files, hkvm.vms⟩
  have present : final.currentTask?.isSome = true := by
    cases setFlag <;> change k.currentTask?.isSome = true <;> rw [htask] <;> rfl
  exact runOutcome_release_rest k final answers answers _ _ ran noKvm.allKvmReferenced present

theorem fcntl_getfl_exact (k : KernelData) (args : RawArguments) (answers : List Answer)
    (task : Task) (process : Process) (table : FileTable)
    (c : DescriptorContext k table)
    (htask : k.currentTask? = some task) (hprocess : k.currentProcess? = some process)
    (htable : k.currentFileTable? = some table)
    (hfd : (args.arg1.setWidth 32).toNat = c.descriptor)
    (hcmd : args.arg2.setWidth 32 = 3) (hkvm : NoKvm k) :
    Syscalls.execute k Fcntl.number args answers cpu =
      if answers = [] then .ok ⟨.returns (c.openFile.status.setWidth 64), k, []⟩
      else .error (.input .extra) := by
  have ran : (Outcome.returns <$> Fcntl.execute (Fcntl.Arguments.decode args)).run
      ⟨k, answers, [], none, cpu⟩ =
      .ok (.returns (c.openFile.status.setWidth 64), ⟨k, answers, [], none, cpu⟩) := by
    have hctx := descriptorContext_run k table c.descriptor c.entry c.openFile
      ⟨k, answers, [], none, cpu⟩ c.descriptorPresent c.openFilePresent
    simp only [Fcntl.execute, Fcntl.Arguments.decode, getFileTable, StateT.run_map,
      StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hfd, hctx, hcmd]
    have path : (c.openFile.hasFlag OpenFlags.O_PATH && false) = false := Bool.and_false _
    split
    · rename_i hp
      change (c.openFile.hasFlag OpenFlags.O_PATH && false) = true at hp
      rw [path] at hp
      cases hp
    · change (Outcome.returns <$> (do
        let _ ← getCurrentTask
        let _ ← getProcess
        applyEffect (.returning (c.openFile.status.setWidth 64) k))).run
          ⟨k, answers, [], none, cpu⟩ = _
      simp only [getCurrentTask, getProcess, StateT.run_map, StateT.run_bind, StateT.run_get,
        pure_bind, htask, hprocess, StateT.run_pure]
      rfl
  have present : k.currentTask?.isSome = true := by rw [htask]; rfl
  exact runOutcome_release_rest k k answers answers _ _ ran hkvm.allKvmReferenced present

theorem fcntl_getfl_every (k : KernelData) (args : RawArguments) (answers : List Answer)
    (task : Task) (process : Process) (table : FileTable)
    (c : DescriptorContext k table)
    (htask : k.currentTask? = some task) (hprocess : k.currentProcess? = some process)
    (htable : k.currentFileTable? = some table)
    (hfd : (args.arg1.setWidth 32).toNat = c.descriptor)
    (hcmd : args.arg2.setWidth 32 = 3) (hkvm : NoKvm k) :
    (∃ err, Syscalls.execute k Fcntl.number args answers cpu = .error (.input err)) ∨
      Syscalls.execute k Fcntl.number args answers cpu =
        .ok ⟨.returns (c.openFile.status.setWidth 64), k, []⟩ := by
  have result := fcntl_getfl_exact (cpu := cpu) k args answers task process table c htask hprocess htable hfd hcmd hkvm
  by_cases empty : answers = []
  · exact Or.inr (by simpa only [empty, ↓reduceIte] using result)
  · exact Or.inl ⟨.extra, by simpa only [empty, ↓reduceIte] using result⟩

def fcntlSetflKernel (k : KernelData) {table : FileTable}
    (c : DescriptorContext k table) (requested : BitVec 32) : KernelData :=
  { k with openFiles := (k.openFiles.insert c.entry.openFileId
      { (c.openFile) with status :=
          (c.openFile.status &&& ~~~(OpenFlags.O_APPEND ||| OpenFlags.O_NONBLOCK)) |||
          (requested &&& (OpenFlags.O_APPEND ||| OpenFlags.O_NONBLOCK)) }) }

theorem fcntlSetflKernel_noKvm (k : KernelData) {table : FileTable}
    (c : DescriptorContext k table) (requested : BitVec 32) (h : NoKvm k) :
    NoKvm (fcntlSetflKernel k c requested) := by
  refine ⟨?_, h.vms⟩
  intro id file found object
  simp only [fcntlSetflKernel, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact h.files _ _ c.openFilePresent object
  · exact h.files _ _ (by rw [Std.TreeMap.get?_eq_getElem?]; exact found) object

theorem fcntl_setfl_exact (k : KernelData) (args : RawArguments) (answers : List Answer)
    (task : Task) (process : Process) (table : FileTable)
    (c : DescriptorContext k table)
    (htask : k.currentTask? = some task) (hprocess : k.currentProcess? = some process)
    (htable : k.currentFileTable? = some table)
    (hfd : (args.arg1.setWidth 32).toNat = c.descriptor)
    (hcmd : args.arg2.setWidth 32 = 4) (hkvm : NoKvm k)
    (hpath : c.openFile.hasFlag OpenFlags.O_PATH = false)
    (hflags : (c.openFile.status ^^^ args.arg3.setWidth 32) &&&
      (OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME) = 0)
    (hpermitted : Fcntl.setflNotPermitted k c (args.arg3.setWidth 32) = false) :
    Syscalls.execute k Fcntl.number args answers cpu =
      if answers = [] then .ok ⟨.returns 0, fcntlSetflKernel k c (args.arg3.setWidth 32), []⟩
      else .error (.input .extra) := by
  have ran : (Outcome.returns <$> Fcntl.execute (Fcntl.Arguments.decode args)).run
      ⟨k, answers, [], none, cpu⟩ =
      .ok (.returns 0, ⟨fcntlSetflKernel k c (args.arg3.setWidth 32), answers, [], none, cpu⟩) := by
    have hctx := descriptorContext_run k table c.descriptor c.entry c.openFile
      ⟨k, answers, [], none, cpu⟩ c.descriptorPresent c.openFilePresent
    simp only [Fcntl.execute, Fcntl.Arguments.decode, getFileTable, StateT.run_map,
      StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hfd, hctx, hcmd,
      hpath, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [getCurrentTask, getProcess, StateT.run_bind, StateT.run_get,
      pure_bind, htask, hprocess, StateT.run_pure]
    run_tac
      let n := Lean.Name.str (Lean.Name.num `_private.LinuxUser.Syscalls.Files.Fcntl 0) "LinuxUser"
      let n := ["Syscalls", "Files", "Fcntl", "validate"].foldl Lean.Name.str n
      Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent n)))
    simp only [Fcntl.Arguments.F_DUPFD, Fcntl.Arguments.F_DUPFD_CLOEXEC,
      Fcntl.Arguments.F_GETFD, Fcntl.Arguments.F_SETFD, Fcntl.Arguments.F_GETFL,
      Fcntl.Arguments.F_GET_SEALS, Fcntl.Arguments.F_ADD_SEALS, Fcntl.Arguments.F_SETFL,
      BitVec.reduceBEq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have changed : ((c.openFile.status ^^^ args.arg3.setWidth 32) &&&
        (OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME) != 0) = false := by
      rw [hflags]; rfl
    run_tac
      for suffix in ["unsupportedChange", "unsupportedStatus"] do
        let n := Lean.Name.str (Lean.Name.num `_private.LinuxUser.Syscalls.Files.Fcntl 0) "LinuxUser"
        let n := ["Syscalls", "Files", "Fcntl", suffix].foldl Lean.Name.str n
        Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent n)))
    simp only [changed, hpermitted, Bool.false_eq_true, ↓reduceIte]
    rfl
  have present : (fcntlSetflKernel k c (args.arg3.setWidth 32)).currentTask?.isSome = true := by
    change k.currentTask?.isSome = true
    rw [htask]; rfl
  exact runOutcome_release_rest k _ answers answers _ _ ran (fcntlSetflKernel_noKvm k c _ hkvm).allKvmReferenced present

theorem fcntl_setfl_every (k : KernelData) (args : RawArguments) (answers : List Answer)
    (task : Task) (process : Process) (table : FileTable)
    (c : DescriptorContext k table)
    (htask : k.currentTask? = some task) (hprocess : k.currentProcess? = some process)
    (htable : k.currentFileTable? = some table)
    (hfd : (args.arg1.setWidth 32).toNat = c.descriptor)
    (hcmd : args.arg2.setWidth 32 = 4) (hkvm : NoKvm k)
    (hpath : c.openFile.hasFlag OpenFlags.O_PATH = false)
    (hflags : (c.openFile.status ^^^ args.arg3.setWidth 32) &&&
      (OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME) = 0)
    (hpermitted : Fcntl.setflNotPermitted k c (args.arg3.setWidth 32) = false) :
    (∃ err, Syscalls.execute k Fcntl.number args answers cpu = .error (.input err)) ∨
      Syscalls.execute k Fcntl.number args answers cpu =
        .ok ⟨.returns 0, fcntlSetflKernel k c (args.arg3.setWidth 32), []⟩ := by
  have result := fcntl_setfl_exact (cpu := cpu) k args answers task process table c htask hprocess htable hfd hcmd hkvm hpath hflags hpermitted
  by_cases empty : answers = []
  · exact Or.inr (by simpa only [empty, ↓reduceIte] using result)
  · exact Or.inl ⟨.extra, by simpa only [empty, ↓reduceIte] using result⟩

theorem fcntlSetflKernel_kept (k : KernelData) {table : FileTable}
    (c : DescriptorContext k table) (requested : BitVec 32) :
    let k' := fcntlSetflKernel k c requested
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.processes = k.processes ∧
    k'.spaces = k.spaces ∧ k'.backing = k.backing ∧ k'.fileSystem = k.fileSystem ∧
    k'.ttys = k.ttys ∧ k'.fileTables = k.fileTables ∧ k'.time = k.time := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fcntl_setfl_error_exact {k : KernelData} {a : RawArguments} {task proc table}
    (c : DescriptorContext k table) (ht : k.currentTask? = some task)
    (hp : k.currentProcess? = some proc) (htab : k.currentFileTable? = some table)
    (fd : (a.arg1.setWidth 32).toNat = c.descriptor) (cmd : a.arg2.setWidth 32 = 4)
    (noKvm : NoKvm k) (flags : (c.openFile.status ^^^ a.arg3.setWidth 32) &&&
      (OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME) = 0)
    (bad : c.openFile.hasFlag OpenFlags.O_PATH = true ∨ Fcntl.setflNotPermitted k c (a.arg3.setWidth 32) = true)
    (answers : List Answer) (cpu : CpuInfo) :
    let err := if c.openFile.hasFlag OpenFlags.O_PATH then Errno.EBADF else Errno.EPERM
    Syscalls.execute k Fcntl.number a answers cpu =
      if answers = [] then .ok ⟨.returns err.result, k, []⟩ else .error (.input .extra) := by
  intro err
  have ran : (Outcome.returns <$> Fcntl.execute (Fcntl.Arguments.decode a)).run
      ⟨k, answers, [], none, cpu⟩ = .ok (.returns err.result, ⟨k, answers, [], none, cpu⟩) := by
    have desc := descriptorContext_run k table c.descriptor c.entry c.openFile
      ⟨k,answers,[],none,cpu⟩ c.descriptorPresent c.openFilePresent
    simp only [Fcntl.execute, Fcntl.Arguments.decode, getFileTable, StateT.run_map, StateT.run_bind,
      StateT.run_get, pure_bind, htab, StateT.run_pure, fd, desc, cmd]
    cases path : c.openFile.hasFlag OpenFlags.O_PATH with
    | true =>
      simp only [err, path, ↓reduceIte]
      rfl
    | false =>
      obtain perm := bad.resolve_left (by simp [path])
      simp only [err, path, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        getCurrentTask, getProcess, StateT.run_bind, StateT.run_get, pure_bind, ht, hp, StateT.run_pure]
      run_tac
        let n := Lean.Name.str (Lean.Name.num `_private.LinuxUser.Syscalls.Files.Fcntl 0) "LinuxUser"
        for suffix in ["validate", "unsupportedChange", "unsupportedStatus"] do
          let decl := ["Syscalls", "Files", "Fcntl", suffix].foldl Lean.Name.str n
          Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent decl)))
      simp only [Fcntl.Arguments.F_DUPFD, Fcntl.Arguments.F_DUPFD_CLOEXEC, Fcntl.Arguments.F_GETFD,
        Fcntl.Arguments.F_SETFD, Fcntl.Arguments.F_GETFL, Fcntl.Arguments.F_GET_SEALS,
        Fcntl.Arguments.F_ADD_SEALS, Fcntl.Arguments.F_SETFL, BitVec.reduceBEq, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, flags, perm]
      rfl
  exact runOutcome_release_rest k k answers answers _ _ ran noKvm.allKvmReferenced (by rw [ht]; rfl)

theorem fcntlSetflKernel_armedCount_eq {k : KernelData} {table}
    (c : DescriptorContext k table) (flags) :
    armedCount (fcntlSetflKernel k c flags) = armedCount k := by
  let keys := fun (t : Std.TreeMap OpenFileId OpenFile) => t.map fun _ _ => ()
  have equiv : (keys (armedTimers (fcntlSetflKernel k c flags))).Equiv (keys (armedTimers k)) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro id
    simp only [keys, Std.TreeMap.getElem?_map, armedTimers, fcntlSetflKernel, OpenFileTable.insert,
      Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_insert]
    by_cases eq : c.entry.openFileId = id
    · subst id
      have hf := c.openFilePresent
      rw [Std.TreeMap.get?_eq_getElem?] at hf
      have cmp : compare c.entry.openFileId c.entry.openFileId = .eq := by simp
      simp only [cmp, ↓reduceIte, hf, Option.filter]
      split <;> rename_i h
      · change isArmed c.openFile = true at h
        rw [ite_eq_left h]; rfl
      · change ¬ isArmed c.openFile = true at h
        rw [ite_eq_right h]
    · have cmp : compare c.entry.openFileId id ≠ .eq := by simpa using eq
      simp only [cmp, ↓reduceIte]
  simpa only [keys, Std.TreeMap.size_map, armedCount] using equiv.size_eq

set_option linter.unusedVariables false in
theorem fcntlSetflKernel_armedCount (k : KernelData) {table : FileTable}
    (c : DescriptorContext k table) (requested : BitVec 32)
    (hnotarmed : isArmed c.openFile = false) :
    armedCount (fcntlSetflKernel k c requested) = armedCount k :=
  fcntlSetflKernel_armedCount_eq c requested

theorem Agrees.reply_fcntl_getfl_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hquiet : CallerQuiet x.machine.external task)
    (hnumber : e.context.get .rax &&& 0xffffffff = Fcntl.number)
    (process : Process) (table : FileTable) (c : DescriptorContext x.machine.external table)
    (hprocess : x.machine.external.currentProcess? = some process)
    (htable : x.machine.external.currentFileTable? = some table)
    (hfd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = c.descriptor)
    (hcmd : (Engine.syscallArguments e.context).arg2.setWidth 32 = 3)
    (hkvm : NoKvm x.machine.external)
    (haddr : img.blockAddr f cont = some (e.complete 0).RIP)
    (hthread : ∀ value, ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (hhandler : ¬HandlerAt x.machine.external t (e.complete 0).RIP)
    (answers : List Syscalls.Answer) :
    step img K x (.reply answers) = .reject ∨
      ReplyReturns L x answers t f cont s body task e (c.openFile.status.setWidth 64) x.machine.external := by
  have hc : x.machine.external.currentTask? = some task := by
    simp only [KernelData.currentTask?, hcurrent, Option.bind_some, htask]
  have hr := h.reply_memory_every
    (fun value k' => value = (c.openFile.status.setWidth 64) ∧ k' = x.machine.external) hcurrent hpos htask hphase hquiet
    (fun answers => by
      rw [hnumber]
      rcases fcntl_getfl_every _ _ answers task process table c hc hprocess htable hfd hcmd hkvm with bad | good
      · exact Or.inl bad
      · exact Or.inr ⟨_, _, ⟨rfl, rfl⟩, good⟩)
    (fun _ _ hout => by
      rcases hout with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, CodeKept.of_backing rfl⟩)
    (fun _ _ hout => by rcases hout with ⟨rfl, rfl⟩; rfl)
    (fun _ _ hout => by
      rcases hout with ⟨rfl, rfl⟩
      apply restartCode?_eq_none_of_lt
      rw [BitVec.toNat_setWidth]
      have := c.openFile.status.isLt
      omega)
    (fun _ => haddr) hthread hF hb (fun _ => hhandler) answers
  rcases hr with bad | ⟨_, _, ⟨rfl, rfl⟩, good⟩
  · exact Or.inl bad
  · exact Or.inr good

theorem Agrees.reply_fcntl_setfl_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hquiet : CallerQuiet x.machine.external task)
    (hnumber : e.context.get .rax &&& 0xffffffff = Fcntl.number)
    (process : Process) (table : FileTable) (c : DescriptorContext x.machine.external table)
    (hprocess : x.machine.external.currentProcess? = some process)
    (htable : x.machine.external.currentFileTable? = some table)
    (hfd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = c.descriptor)
    (hcmd : (Engine.syscallArguments e.context).arg2.setWidth 32 = 4)
    (hkvm : NoKvm x.machine.external)
    (hpath : c.openFile.hasFlag OpenFlags.O_PATH = false)
    (hflags : (c.openFile.status ^^^ (Engine.syscallArguments e.context).arg3.setWidth 32) &&&
      (OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME) = 0)
    (hpermitted : Fcntl.setflNotPermitted x.machine.external c
      ((Engine.syscallArguments e.context).arg3.setWidth 32) = false)
    (haddr : img.blockAddr f cont = some (e.complete 0).RIP)
    (hthread : ∀ value, ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (hhandler : ¬HandlerAt x.machine.external t (e.complete 0).RIP)
    (answers : List Syscalls.Answer) :
    step img K x (.reply answers) = .reject ∨
      ReplyReturns L x answers t f cont s body task e 0 (fcntlSetflKernel x.machine.external c ((Engine.syscallArguments e.context).arg3.setWidth 32)) := by
  have hc : x.machine.external.currentTask? = some task := by
    simp only [KernelData.currentTask?, hcurrent, Option.bind_some, htask]
  have hr := h.reply_memory_every
    (fun value k' => value = 0 ∧ k' = (fcntlSetflKernel x.machine.external c ((Engine.syscallArguments e.context).arg3.setWidth 32))) hcurrent hpos htask hphase hquiet
    (fun answers => by
      rw [hnumber]
      rcases fcntl_setfl_every _ _ answers task process table c hc hprocess htable hfd hcmd hkvm hpath hflags hpermitted with bad | good
      · exact Or.inl bad
      · exact Or.inr ⟨_, _, ⟨rfl, rfl⟩, good⟩)
    (fun _ _ hout => by
      rcases hout with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, CodeKept.of_backing rfl⟩)
    (fun _ _ hout => by rcases hout with ⟨rfl, rfl⟩; rfl)
    (fun _ _ hout => by rcases hout with ⟨rfl, rfl⟩; decide)
    (fun _ => haddr) hthread hF hb (fun _ => hhandler) answers
  rcases hr with bad | ⟨_, _, ⟨rfl, rfl⟩, good⟩
  · exact Or.inl bad
  · exact Or.inr good

end LinuxUserProofs.VM
