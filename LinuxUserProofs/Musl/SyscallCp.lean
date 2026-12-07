import LinuxUserProofs.VM.CallCompose
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.Musl.CopyTls
import LinuxUserProofs.Musl.SetThreadArea
import LinuxUserProofs.Musl.SyscallCp.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open LinuxUserProofs.Musl.SyscallCp.Generated

def CallReplied (s : KernelState) (d : Decision) (number : BitVec 64) (P : RawArguments → Prop)
    (value : BitVec 64) (k : KernelData) : Prop :=
  ∃ a, P a ∧ MadeCall s number (· = a) ∧ ∃ answers, d = .reply answers ∧
    Syscalls.execute s.external number a answers profileCpu = .ok ⟨.returns value, k, []⟩

structure SyscallCpCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  Ready : KernelData → Prop
  Outcome : KernelData → BitVec 64 → KernelData → Prop

namespace SyscallCpCall

variable (c : SyscallCpCall)

abbrev rsp : BitVec 64 := c.args[4].get 64

abbrev number : BitVec 64 := c.args[7].get 64 &&& 0xffffffff

noncomputable def arguments : RawArguments where
  arg1 := c.args[6].get 64
  arg2 := c.args[2].get 64
  arg3 := c.args[1].get 64
  arg4 := c.args[8].get 64
  arg5 := c.args[9].get 64
  arg6 := memLoad c.mem (c.rsp + 8) 64

def Returned (t : Tid) (s : KernelState) (answers : List Answer) (value : BitVec 64)
    (k : KernelData) : Prop :=
  MadeCall s c.number (· = c.arguments) ∧
    (∃ k₀, TimersExpired c.mem k₀ ∧ c.Ready k₀ ∧ PhaseChanged k₀ s.external t) ∧
    c.Outcome s.external value k ∧
    Syscalls.execute s.external c.number c.arguments answers profileCpu =
      .ok ⟨.returns value, k, []⟩

theorem Returned.replied {c : SyscallCpCall} {t s answers value k}
    (h : c.Returned t s answers value k) :
    CallReplied s (.reply answers) c.number (· = c.arguments) value k :=
  ⟨c.arguments, rfl, h.1, answers, rfl, h.2.2.2⟩

end SyscallCpCall

structure SyscallCpOk (code : CodeMap) (c : SyscallCpCall) : Prop where
  ready : c.Ready c.mem
  calls : CallsReady c.mem
  expiry : ExpiryKeeps c.Ready
  every : ∀ k k' t, k.current = some t → c.Ready k → CallsReady k → PhaseChanged k k' t →
    ∀ answers,
      (∃ err, Syscalls.execute k' c.number c.arguments answers profileCpu = .error (.input err)) ∨
        ∃ value k'', c.Outcome k' value k'' ∧ Syscalls.execute k' c.number c.arguments answers
          profileCpu = .ok ⟨.returns value, k'', []⟩
  some : ∀ k k' t, k.current = some t → c.Ready k → CallsReady k → PhaseChanged k k' t →
    ∃ answers value k'', c.Outcome k' value k'' ∧
      Syscalls.execute k' c.number c.arguments answers profileCpu = .ok ⟨.returns value, k'', []⟩
  memory : ∀ k value k', c.Outcome k value k' → k'.current = k.current ∧ k'.tasks = k.tasks ∧
    k'.spaces = k.spaces ∧ CodeKept k k' code
  processes : ∀ k value k', c.Outcome k value k' → k'.processes = k.processes
  restart : ∀ k value k', c.Outcome k value k' → Syscalls.Errno.restartCode? value = none
  armed : ∀ k value k', c.Outcome k value k' → armedCount k' ≤ armedCount k
  retKept : ∀ k value k', c.Outcome k value k' → memLoad k' c.rsp 64 = memLoad k c.rsp 64
  arg : Readable c.mem (c.rsp + 8) 8
  ret : Readable c.mem c.rsp 8
  retLow : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit

def syscallCpSpec (code : CodeMap) : VM.CallsSpec where
  Ctx := SyscallCpCall
  pre c args m := args = c.args ∧ m = c.mem ∧ SyscallCpOk code c
  post c o rs := ∃ t s answers value k, c.mem.current = some t ∧ rs = [(s, .reply answers)] ∧
    c.Returned t s answers value k ∧
    o.values[0] = ⟨64, value⟩ ∧ o.values[4] = ⟨64, c.rsp + 8⟩ ∧
    VM.RegistersPreserved calleeSaved c.args o.values ∧
    o.tag = some ⟨64, memLoad c.mem c.rsp 64⟩ ∧
    ∃ k₁, PhaseChanged k k₁ t ∧ TimersExpired k₁ o.store

def SyscallCpContract : Prop :=
  ∀ (img : Image KernelData) (π π' : Placement),
    img.entry "__syscall_cp" = some ⟨Fn.__syscall_cp.fn, π⟩ →
    img.entry "__syscall_cp_c" = some ⟨Fn.__syscall_cp_c.fn, π'⟩ →
    SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code)

namespace SyscallCpCall

private abbrev blockThread (f : Sym) (label : Nat) (body : Body KernelData)
    (args : CFG.Values Value Reg.count) (m : KernelData) (s : List (Frame KernelData)) :
    Thread KernelData := ⟨f, label, 0, ⟨args, body, m⟩, s⟩

variable {img : Image KernelData} {π π' : Placement} {c : SyscallCpCall}
variable (hf : img.func "__syscall_cp" = some (Fn.__syscall_cp.ir π))
  (hc : img.func "__syscall_cp_c" = some (Fn.__syscall_cp_c.ir π'))

include hf hc in
private theorem setup (pre : SyscallCpOk img.code c) (s : List (Frame KernelData)) :
    ∃ v, StepsN img 8 (blockThread "__syscall_cp" 0 (Fn.__syscall_cp.b0 π) c.args c.mem s)
      (blockThread "__syscall_cp_c" 1 (Fn.__syscall_cp_c.b1 π') v c.mem s) ∧
      callNumber v = c.number ∧ callArguments v = c.arguments ∧
      RegistersPreserved (4 :: calleeSaved) c.args v := by
  have hbody : Thread.enterFn img "__syscall_cp_c" c.args c.mem s =
      some (blockThread "__syscall_cp_c" 0 (Fn.__syscall_cp_c.b0 π') c.args c.mem s) := by
    rw [Thread.enterFn_of_func hc, Thread.enter_of_blocks hc (body := Fn.__syscall_cp_c.b0 π') rfl]
    rfl
  have jump : (blockThread "__syscall_cp" 0 (Fn.__syscall_cp.b0 π) c.args c.mem s).blockStep img =
      .next (blockThread "__syscall_cp_c" 0 (Fn.__syscall_cp_c.b0 π') c.args c.mem s) := by
    rw [Thread.blockStep_enter hf, Fn.__syscall_cp.b0_eval, Thread.transfer_jump_fn]
    rw [← Thread.Outcome.ofOption_some, ← hbody]
    congr 2
    apply Vector.ext
    intro i hi
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | skip)
    omega
  obtain ⟨v, move, num, args, regs⟩ : ∃ v,
      (blockThread "__syscall_cp_c" 0 (Fn.__syscall_cp_c.b0 π') c.args c.mem s).blockStep img =
        .next (blockThread "__syscall_cp_c" 1 (Fn.__syscall_cp_c.b1 π') v c.mem s) ∧
      callNumber v = c.number ∧ callArguments v = c.arguments ∧
      RegistersPreserved (4 :: calleeSaved) c.args v := by
    refine ⟨?_, ?move, ?_, ?_, ?_⟩
    case move =>
      rw [Thread.blockStep_enter hc, Fn.__syscall_cp_c.b0_eval, ite_eq_left pre.arg,
        Thread.transfer_jump_local, Thread.enter_of_blocks hc (body := Fn.__syscall_cp_c.b1 π') rfl]
      rfl
    · rfl
    · rfl
    · change RegistersPreserved (4 :: [3, 5, 12, 13, 14, 15, 22, 39, 50, 51, 53]) _ _
      program_keep <;> subst_vars <;> rfl
  exact ⟨v, (StepsN.of_blockStep (F := Fn.__syscall_cp.ir π) hf jump).trans (StepsN.of_blockStep hc move),
    num, args, regs⟩

include hc in
private theorem kernelStep (v : CFG.Values Value Reg.count) (m : KernelData)
    (s : List (Frame KernelData)) :
    ∃ raw, (blockThread "__syscall_cp_c" 1 (Fn.__syscall_cp_c.b1 π') v m s).step img =
      .kernel raw m (.block "__syscall_cp_c" 1 2 s) ∧
      callNumber raw = callNumber v ∧ callArguments raw = callArguments v ∧
      RegistersPreserved (4 :: calleeSaved) v raw := by
  refine ⟨?_, ?step, ?_, ?_, ?_⟩
  case step =>
    rw [Thread.step_last (t := blockThread "__syscall_cp_c" 1 (Fn.__syscall_cp_c.b1 π') v m s)
      hc (by change ¬ 1 < 1; decide)]
    change Thread.transfer img _ _ _ ((Fn.__syscall_cp_c.b1 π').eval _ v m) = _
    rw [Fn.__syscall_cp_c.b1_eval]
    rfl
  · rfl
  · rfl
  · change RegistersPreserved (4 :: [3, 5, 12, 13, 14, 15, 22, 39, 50, 51, 53]) _ _
    program_keep <;> subst_vars <;> rfl

private theorem site (entry : img.entry "__syscall_cp_c" = some ⟨Fn.__syscall_cp_c.fn, π'⟩) :
    SysCall img "__syscall_cp_c" (Fn.__syscall_cp_c.ir π') 1 2 := by
  refine ⟨Image.func_of_entry entry, ⟨rfl, _, rfl, rfl⟩, _, Image.blockAddr_of_entry entry 1, ?_⟩
  rw [Image.blockAddr_of_entry entry 2]
  change some (π'.base + 25) = some ((π'.base + 23) + 2)
  rw [BitVec.add_assoc]
  rfl

private theorem timersSlot {a b : KernelData} (h : VM.TimersExpired a b) (p : BitVec 64) :
    b.currentSpace? = a.currentSpace? ∧ memLoad b p 64 = memLoad a p 64 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | expire _ _ _ _ _ ih => exact ih

private theorem phaseSlot {a b : KernelData} {tid} (h : PhaseChanged a b tid)
    (cur : a.current = some tid) (p : BitVec 64) :
    b.currentSpace? = a.currentSpace? ∧ memLoad b p 64 = memLoad a p 64 := by
  obtain ⟨task, phase, found, _, _, rfl⟩ := h.setPhase
  exact ⟨currentSpace_setTask a tid task {task with phase} cur found rfl,
    memLoad_setTask a tid task {task with phase} cur found rfl p 64⟩

private theorem returnedSlot (pre : SyscallCpOk img.code c) {tid pending answers value k base mem}
    (ret : c.Returned tid pending answers value k) (cur : pending.external.current = some tid)
    (phase : PhaseChanged k base tid) (later : VM.TimersExpired base mem) :
    Readable mem c.rsp 8 ∧ memLoad mem c.rsp 64 = memLoad c.mem c.rsp 64 := by
  obtain ⟨_, ⟨k₀, early, _, before⟩, out, _⟩ := ret
  obtain ⟨curr, tasks, spaces, _⟩ := pre.memory _ _ _ out
  have sameSpace : k.currentSpace? = pending.external.currentSpace? := by
    generalize he : pending.external = p at *
    cases k
    cases p
    simp only at curr tasks spaces
    subst_vars
    rfl
  have h₀ := timersSlot early c.rsp
  have h₁ := phaseSlot before (before.current.symm.trans cur) c.rsp
  have h₂ := phaseSlot phase (curr.trans cur) c.rsp
  have h₃ := timersSlot later c.rsp
  have sp := h₃.1.trans (h₂.1.trans (sameSpace.trans (h₁.1.trans h₀.1)))
  exact ⟨⟨pre.ret.1, Accessible.of_space (congrArg (fun z => z.getD {}) sp) pre.ret.2⟩,
    h₃.2.trans (h₂.2.trans ((pre.retKept _ _ _ out).trans (h₁.2.trans h₀.2)))⟩

variable {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α} {acc : List α} {s : List (Frame KernelData)}

include hc in
private theorem returnedSegment (pre : SyscallCpOk img.code c) (cur : c.mem.current = some tid)
    {pending answers value k base scope}
    (ret : c.Returned tid pending answers value k) (pcur : pending.external.current = some tid)
    (rax : scope[0] = (⟨64, value⟩ : Value))
    (saved : RegistersPreserved (4 :: calleeSaved) c.args scope) (phase : PhaseChanged k base tid) :
    CallsSegment L tid obs (CallsEnd img (syscallCpSpec img.code) c s tid obs acc) 0
      (acc ++ obs pending (.reply answers))
      (blockThread "__syscall_cp_c" 2 (Fn.__syscall_cp_c.b2 π') scope base s) := by
  let I := fun (_ : Nat) a u => a = acc ++ obs pending (.reply answers) ∧ ∃ m,
    VM.TimersExpired base m ∧ u = blockThread "__syscall_cp_c" 2 (Fn.__syscall_cp_c.b2 π') scope m s
  refine ⟨I, ?_, ?_, rfl, base, .refl _, rfl⟩
  · rintro _ _ _ ⟨rfl, m, later, rfl⟩
    obtain ⟨read, word⟩ := returnedSlot pre ret pcur phase later
    have rsp : scope[4].get 64 = c.rsp := congrArg (Value.get 64) (saved 4 (by decide))
    have guard : Readable m (scope[4].get 64) 8 ∧
        (memLoad m (scope[4].get 64) 64).toNat < Memory.userLimit := by
      rw [rsp, word]
      exact ⟨read, pre.retLow⟩
    refine .inl (.inl ⟨Fn.__syscall_cp_c.ir π', ?_, [(pending, .reply answers)], hc,
      by change ¬1 < 1; decide, rfl, ?finish, ?post, ?trace⟩)
    case finish =>
      change (Fn.__syscall_cp_c.b2 π').eval (dialect img.code) scope m = _
      rw [Fn.__syscall_cp_c.b2_eval, ite_eq_left guard]
    case post =>
      refine ⟨tid, pending, answers, value, k, cur, rfl, ret, rax, ?_, ?_, ?_, base, phase, later⟩
      · change (⟨64, scope[4].get 64 + 8⟩ : Value) = _
        rw [rsp]
      · apply (saved.mono (by intro i h; exact List.mem_cons_of_mem _ h)).trans
        change RegistersPreserved [3, 5, 12, 13, 14, 15, 22, 39, 50, 51, 53] scope _
        program_keep <;> subst_vars <;> rfl
      · change some (⟨64, memLoad m (scope[4].get 64) 64⟩ : Value) = _
        rw [rsp, word]
    case trace => simp [callsObserved]
  · rintro loc n a u file opened state dl tm ⟨ha, m, hm, rfl⟩ hf ht hs
    exact ⟨ha, _, hm.appendExpiry tm hf ht hs, rfl⟩

private theorem pendingSegment
    (entry : img.entry "__syscall_cp_c" = some ⟨Fn.__syscall_cp_c.fn, π'⟩)
    (pre : SyscallCpOk img.code c) (cur : c.mem.current = some tid)
    {raw y regs k₀} (num : callNumber raw = c.number) (args : callArguments raw = c.arguments)
    (kept : RegistersPreserved (4 :: calleeSaved) c.args raw)
    (atCall : CallAt L tid raw (Fn.__syscall_cp_c.ir π') "__syscall_cp_c" 1 2 s
      (VM.TimersExpired c.mem) y regs k₀) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM img K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd img (syscallCpSpec img.code) c s tid obs acc)
        0 (acc ++ obs y.machine (.reply answers)) u := by
  have num' := atCall.number.trans num
  have live : ArgsLive (Fn.__syscall_cp_c.live 1) := by decide
  have args' := (callArguments_of_live atCall.live live).trans args
  have cur₀ := atCall.phase.current.symm.trans atCall.pending.current
  have ready := pre.expiry.along atCall.ready pre.ready
  have calls := CallsReady.expiryKeeps.along atCall.ready pre.calls
  have quiet := atCall.phase.currentQuiet calls.quiet
  have noHandler (a) : ¬HandlerAt y.machine.external tid a :=
    fun h => calls.noHandler tid a (atCall.phase.handlerAt.mp h)
  have every := pre.every _ _ _ cur₀ ready calls atCall.phase
  have someReply := pre.some _ _ _ cur₀ ready calls atCall.phase
  have hc := Image.func_of_entry entry
  have block : (Fn.__syscall_cp_c.ir π').blocks 2 = some (Fn.__syscall_cp_c.b2 π') := rfl
  have addr := Image.blockAddr_of_entry entry 2
  constructor
  · exact replyEvery_of_memory atCall.agrees atCall.pending atCall.alone (c.Outcome y.machine.external)
      quiet num' (by rw [args']; exact every) (pre.memory _) (pre.processes _) (pre.restart _)
      (pre.armed _)
      (by rw [args']; exact someReply) hc block addr (noHandler _)
  · intro answers z u step running
    rcases every answers with ⟨err, refused⟩ | ⟨value, k, outcome, accepted⟩
    · have rejected := atCall.pending.reply_input (K := K) quiet (by rw [num', args']; exact refused)
      rw [rejected] at step
      contradiction
    · obtain ⟨scope, z', registers, returned⟩ := atCall.pending.reply_memory_ok atCall.agrees quiet
        num' (by rw [args']; exact accepted) (pre.memory _ _ _ outcome) (pre.processes _ _ _ outcome)
        (pre.restart _ _ _ outcome) hc block addr (noHandler _)
      rw [returned.step] at step
      cases step
      rw [← returned.running.thread_eq running]
      have saved : RegistersPreserved (4 :: calleeSaved) c.args scope := by
        intro i hi
        have allSaved : ∀ i : Fin Reg.count, i ∈ 4 :: calleeSaved →
            Live (Fn.__syscall_cp_c.live 1) i.val ∧ i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 11 := by
          decide +kernel
        obtain ⟨live', hn, hc', hf'⟩ := allSaved i hi
        exact (registers.2 i.val i.isLt hn hc' hf').trans
          ((atCall.live i.val i.isLt live').trans (kept i hi))
      refine returnedSegment hc pre cur ⟨?_, ⟨k₀, atCall.ready, ready, atCall.phase⟩,
        outcome, accepted⟩ atCall.pending.current registers.1 saved returned.store
      rw [← num', ← args']
      exact atCall.pending.madeCall

private theorem syscallSegment
    (entry : img.entry "__syscall_cp_c" = some ⟨Fn.__syscall_cp_c.fn, π'⟩)
    (pre : SyscallCpOk img.code c) (cur : c.mem.current = some tid)
    {v} (num : callNumber v = c.number) (args : callArguments v = c.arguments)
    (saved : RegistersPreserved (4 :: calleeSaved) c.args v) :
    CallsSegment L tid obs (CallsEnd img (syscallCpSpec img.code) c s tid obs acc) 2 acc
      (blockThread "__syscall_cp_c" 1 (Fn.__syscall_cp_c.b1 π') v c.mem s) := by
  let At := fun a u => a = acc ∧ ∃ m, VM.TimersExpired c.mem m ∧
    u = blockThread "__syscall_cp_c" 1 (Fn.__syscall_cp_c.b1 π') v m s
  apply CallsInvariant.syscallSite (b := 0) At _ ⟨rfl, c.mem, .refl _, rfl⟩
  · rintro a _ ⟨ha, m, times, rfl⟩
    subst a
    obtain ⟨raw, step, nr, ar, regs⟩ := kernelStep (Image.func_of_entry entry) v m s
    refine ⟨raw, m, _, _, 1, 2, s, VM.TimersExpired c.mem, ?_, step, site entry, times, ?_, ?_⟩
    · intro k file opened state dl tm hf ht hs h
      exact h.appendExpiry tm hf ht hs
    · intro y regs' k₀ atCall
      exact (pendingSegment (obs := obs) (acc := acc) entry pre cur (nr.trans num)
        (ar.trans args) (saved.trans regs) atCall).1
    · intro y regs' k₀ answers z u atCall
      exact (pendingSegment entry pre cur (nr.trans num) (ar.trans args)
        (saved.trans regs) atCall).2 answers z u
  · rintro loc n a u file opened state dl tm ⟨ha, m, hm, rfl⟩ hf ht hs
    exact ⟨ha, _, hm.appendExpiry tm hf ht hs, rfl⟩

end SyscallCpCall

@[vm_spec "__syscall_cp"]
theorem syscallCp_satisfies (img : Image KernelData) (π π' : Placement)
    (entry : img.entry "__syscall_cp" = some ⟨Fn.__syscall_cp.fn, π⟩)
    (body : img.entry "__syscall_cp_c" = some ⟨Fn.__syscall_cp_c.fn, π'⟩) :
    SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code) := by
  intro limit
  refine ⟨10, ?_⟩
  rintro c _ _ _ ⟨rfl, rfl, pre⟩ s
  have hf := Image.func_of_entry entry
  have hc := Image.func_of_entry body
  have entered : Thread.enterFn img "__syscall_cp" c.args c.mem s = some
      (SyscallCpCall.blockThread "__syscall_cp" 0 (Fn.__syscall_cp.b0 π) c.args c.mem s) := by
    rw [Thread.enterFn_of_func hf, Thread.enter_of_blocks hf (body := Fn.__syscall_cp.b0 π) rfl]
    rfl
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨v, path, num, args, saved⟩ := SyscallCpCall.setup hf hc pre s
  exact CallsInvariant.steps (fun loc => loc.enterFn entered) path
    (SyscallCpCall.syscallSegment body pre taskEntry.current num args saved)

example : Fn.__syscall_cp.code.relocs.map (·.sym) = ["__syscall_cp_c"] ∧
    Fn.__syscall_cp_c.code.relocs = [] := by decide

example : Fn.__syscall_cp_c.code.instrs[7]? = some (0x17, 2) ∧
    Fn.__syscall_cp_c.code.instrs[8]? = some (0x19, 1) := by decide

namespace Sanity

open LinuxUserProofs.VM.Sanity

def armedWriteMap : AddressSpace.Mapping :=
  { backing := some 0, permissions := { read := true, write := true } }

def armedWriteSpace : AddressSpace where
  regions := (∅ : Std.TreeMap Nat AddressSpace.Region).insert 16
    { pageCount := 1, permissions := armedWriteMap.permissions }
  pages := (∅ : Std.TreeMap Nat AddressSpace.Page).insert 16 { backing := some 0 }

def armedWriteTable : FileTable :=
  { descriptors := ((∅ : Std.TreeMap Nat DescriptorEntry).insert 1 ⟨1, false⟩).insert 3 ⟨0, false⟩,
    highWaterMark := 4 }

def armedWriteTty : OpenFile := ⟨.tty 0, 0, 1⟩

def armedWritePage : BackingStore.PageBytes :=
  (BackingStore.PageBytes.zeros.set ⟨257, by decide⟩ 0x10).set ⟨258, by decide⟩ 0x40

def armedWriteMem : KernelData :=
  { armedTimerKernel with
    current := some ⟨2⟩
    tasks := (∅ : Std.TreeMap Tid Task compare).insert ⟨2⟩ { process := ⟨2⟩, phase := .user }
    processes := (∅ : Std.TreeMap ProcessId LinuxUser.Process compare).insert ⟨2⟩ {}
    fileTables := (∅ : Std.TreeMap FileTableId FileTable compare).insert ⟨0⟩ armedWriteTable
    spaces := (∅ : Std.TreeMap AddressSpaceId AddressSpace compare).insert ⟨0⟩ armedWriteSpace
    openFiles := { openFiles := ((∅ : Std.TreeMap OpenFileId OpenFile compare).insert 0
      armedTimer).insert 1 armedWriteTty, nextOpenFile := 2 }
    ttys := (∅ : Std.TreeMap TtyId Tty compare).insert 0 {}
    backing := { nextPage := 1, pages := Std.TreeMap.ofList [(0, armedWritePage)] } }

def armedWriteArgs : CFG.Values Value Reg.count := Vector.ofFn fun i =>
  ⟨64, match i.val with
  | 1 => 1 | 2 => 0x10200 | 4 => 0x10100 | 6 => 1 | 7 => 1 | _ => 0⟩

def armedWriteCall : SyscallCpCall where
  args := armedWriteArgs
  mem := armedWriteMem
  Ready k := WriteReady k ⟨1, 0x10200, 1, 0, 0, 0⟩ ∧ TimersExpired armedWriteMem k
  Outcome k v k' := WriteOutcome k ⟨1, 0x10200, 1, 0, 0, 0⟩ v k'

theorem armedWriteCall_number : armedWriteCall.number = Files.Write.number := by decide +kernel

theorem armedWriteCall_arguments : armedWriteCall.arguments = ⟨1, 0x10200, 1, 0, 0, 0⟩ := by
  have word : memLoad armedWriteMem (0x10100 + 8) 64 = 0 := by decide +kernel
  change Syscalls.RawArguments.mk _ _ _ _ _ (memLoad armedWriteMem (0x10100 + 8) 64) = _
  rw [word]
  rfl

private theorem armedWrite_mapped {n : Nat} (lo : 65536 ≤ n) (hn : n < 69632) :
    (Memory.space armedWriteMem).mappingAt? n = some armedWriteMap := by
  change armedWriteSpace.mapping? (n / 4096) = some armedWriteMap
  rw [show n / 4096 = 16 by omega]
  decide +kernel

private theorem armedWrite_readable {a : BitVec 64} {n : Nat} (lo : 65536 ≤ a.toNat)
    (h : a.toNat + n ≤ 69632) : Readable armedWriteMem a n :=
  ⟨Nat.le_trans h (by decide), fun _ _ => ⟨_, armedWrite_mapped (by omega) (by omega), rfl⟩⟩

private theorem armedWrite_callsReady : CallsReady armedWriteMem where
  quiet := by
    intro u h
    refine ⟨?_, fun t task found => ?_⟩
    · have ht : armedWriteMem.currentTask? = some { process := ⟨2⟩, phase := .user } := by
        decide +kernel
      obtain rfl := Option.some.inj (ht.symm.trans h)
      exact ⟨rfl, rfl, rfl, rfl⟩
    · change ((∅ : Std.TreeMap Tid Task compare).insert ⟨2⟩
        { process := ⟨2⟩, phase := .user }).get? t = some task at found
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found; rfl
      · simp at found
  kvm := ⟨fun id file h o => by
    change (((∅ : Std.TreeMap OpenFileId OpenFile compare).insert 0 armedTimer).insert 1
      armedWriteTty).get? id = some file at h
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at h
    split at h
    · cases h; intro e; cases e
    · split at h
      · cases h; simp [armedTimer]
      · simp at h, rfl⟩
  noHandler t a := by
    rintro ⟨u, p, sig, _, hp, hn, _⟩
    simp only [KernelData.process?, armedWriteMem, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at hp
    split at hp
    · cases hp
      exact hn rfl
    · simp at hp

private theorem armedWrite_writeReady : WriteReady armedWriteMem ⟨1, 0x10200, 1, 0, 0, 0⟩ := by
  refine ⟨⟨armedWriteTable, rfl, ?_⟩, ⟨armedWriteSpace, rfl⟩, fun space found _ => ?_,
    armedWrite_callsReady.kvm.allKvmReferenced⟩
  · intro e he
    have h1 : armedWriteTable.descriptors.get? 1 = some ⟨1, false⟩ := by decide +kernel
    change armedWriteTable.descriptors.get? 1 = some e at he
    rw [h1] at he
    cases he
    have hf : armedWriteMem.openFiles.openFiles.get? 1 = some armedWriteTty := by decide +kernel
    have htty : armedWriteMem.tty? 0 = some {} := rfl
    exact ⟨armedWriteTty, hf, fun _ => ⟨0, rfl, ⟨{}, htty, rfl⟩, by decide⟩⟩
  · obtain rfl : space = armedWriteSpace := Option.some.inj found.symm
    refine AccessOk.of_full (k := armedWriteMem) (space := armedWriteSpace) rfl ?_
    decide +kernel

private theorem armedWriteCall_ready : armedWriteCall.Ready armedWriteMem :=
  ⟨armedWrite_writeReady, .refl _⟩

private theorem armedWriteCall_expiry : ExpiryKeeps armedWriteCall.Ready := by
  intro k file opened state deadline time found target armed ⟨h, times⟩
  obtain ⟨table, ht, hr⟩ := h.table
  exact ⟨⟨⟨table, ht, writeTable_expiredKernel deadline time found target hr⟩, h.space,
    fun space hs range => accessOk_expiredKernel (h.access space hs range) _ _ _ _,
    allKvmReferenced_expiredKernel deadline time found target h.kvm⟩,
    times.appendExpiry time found target armed⟩

private theorem writeOutcome_memLoad {k k' : KernelData} {a v} (h : WriteOutcome k a v k')
    (p : BitVec 64) (n : Nat) : memLoad k' p n = memLoad k p n := by
  obtain ⟨hc, ht, hs, hb⟩ := h.kept
  have space : k'.currentSpace? = k.currentSpace? := by
    cases k; cases k'
    simp only at hc ht hs
    subst_vars
    rfl
  apply memLoad_congr
  intro i _
  simp only [memByte, X86.Machine.PhysicalMemory.read, Machine.Platform.readByte, space, hb]

theorem armedWriteCall_pre (code : CodeMap) :
    (syscallCpSpec code).pre armedWriteCall armedWriteCall.args armedWriteCall.mem ∧
      armedWriteMem.current = some ⟨2⟩ ∧ ¬NoArmedTimer armedWriteMem := by
  have timer : armedWriteMem.openFiles.openFiles.get? 0 = some armedTimer := by decide +kernel
  refine ⟨⟨rfl, rfl, ?_⟩, rfl, fun h => h 0 armedTimer armedState armedDeadline timer rfl rfl⟩
  have moved {k k' t} (hc : k.current = some t) (r : armedWriteCall.Ready k)
      (phase : PhaseChanged k k' t) : WriteReady k' ⟨1, 0x10200, 1, 0, 0, 0⟩ := by
    obtain ⟨task, ph, found, h1, h2, rfl⟩ := phase
    exact WriteReady.setPhase r.1 hc found h1 ph h2
  have retWord : memLoad armedWriteMem 0x10100 64 = 0x401000 := by decide +kernel
  refine ⟨armedWriteCall_ready, armedWrite_callsReady, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    armedWrite_readable (by decide) (by decide), armedWrite_readable (by decide) (by decide), ?_⟩
  · exact armedWriteCall_expiry
  · intro k k' t hc r _ ph answers
    rw [armedWriteCall_number, armedWriteCall_arguments]
    exact write_every _ _ answers (moved hc r ph)
  · intro k k' t hc r _ ph
    rw [armedWriteCall_number, armedWriteCall_arguments]
    obtain ⟨value, next, out, ex⟩ := write_reply_exists _ _ (moved hc r ph) profileCpu
    exact ⟨[], value, next, out, ex⟩
  · exact fun _ _ _ out => WriteOutcome.memory out
  · exact fun _ _ _ out => WriteOutcome.processes out
  · exact fun _ _ _ out => WriteOutcome.restart out
  · exact fun _ _ _ out => Nat.le_of_eq (WriteOutcome.armedCount out)
  · exact fun _ _ _ out => writeOutcome_memLoad out _ _
  · change (memLoad armedWriteMem 0x10100 64).toNat < Memory.userLimit
    rw [retWord]
    decide

theorem armedWriteCall_trigger :
    (∃ r, triggerResult armedWriteMem 0 [.value 0, .value 1] = .ok r ∧
      armedWriteCall.Ready r.kernel) ∧
    triggerResult armedWriteMem 0 [.value 0, .value 0] = .error (.input .invalid) := by
  refine ⟨⟨_, rfl, ?_⟩, rfl⟩
  exact armedWriteCall_expiry _ 0 armedTimer armedState armedDeadline _ (by decide +kernel) rfl rfl
    armedWriteCall_ready

theorem armedWriteCall_returns :
    ∃ k, Syscalls.execute armedWriteMem armedWriteCall.number armedWriteCall.arguments []
      profileCpu = .ok ⟨.returns 1, k, []⟩ ∧ armedWriteCall.Outcome armedWriteMem 1 k := by
  rw [armedWriteCall_number, armedWriteCall_arguments]
  obtain ⟨k, hk⟩ : ∃ k, Syscalls.execute armedWriteMem Files.Write.number ⟨1, 0x10200, 1, 0, 0, 0⟩
      [] profileCpu = .ok ⟨.returns 1, k, []⟩ := ⟨_, rfl⟩
  rcases write_every armedWriteMem _ [] armedWrite_writeReady with ⟨err, h⟩ | ⟨v, k', out, h⟩
  · rw [hk] at h
    cases h
  · rw [hk] at h
    cases h
    exact ⟨k, hk, out⟩

end Sanity

example (code : CodeMap) (c : SyscallCpCall) (hn : c.number = Files.Write.number)
    (hR : c.Ready = fun k => WriteReady k c.arguments)
    (hO : c.Outcome = fun k v k' => WriteOutcome k c.arguments v k') :
    (∀ k k' t, k.current = some t → c.Ready k → CallsReady k → PhaseChanged k k' t →
      ∀ answers,
        (∃ err, Syscalls.execute k' c.number c.arguments answers profileCpu = .error (.input err)) ∨
          ∃ value k'', c.Outcome k' value k'' ∧ Syscalls.execute k' c.number c.arguments answers
            profileCpu = .ok ⟨.returns value, k'', []⟩) ∧
    (∀ k k' t, k.current = some t → c.Ready k → CallsReady k → PhaseChanged k k' t →
      ∃ answers value k'', c.Outcome k' value k'' ∧
        Syscalls.execute k' c.number c.arguments answers profileCpu = .ok ⟨.returns value, k'', []⟩) ∧
    (∀ k value k', c.Outcome k value k' → k'.current = k.current ∧ k'.tasks = k.tasks ∧
      k'.spaces = k.spaces ∧ CodeKept k k' code) ∧
    (∀ k value k', c.Outcome k value k' → k'.processes = k.processes) ∧
    (∀ k value k', c.Outcome k value k' → armedCount k' ≤ armedCount k) := by
  have hready : ∀ k k' t, k.current = some t → c.Ready k → PhaseChanged k k' t → c.Ready k' := by
    rintro k k' t hcur hr ⟨task, phase, htask, hruns, hruns', rfl⟩
    rw [hR] at hr ⊢
    exact WriteReady.setPhase hr hcur htask hruns phase hruns'
  rw [hn]
  refine ⟨fun k k' t hcur hr _ hp answers => ?_, fun k k' t hcur hr _ hp => ?_,
    fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
  · have := hready k k' t hcur hr hp
    rw [hR] at this; rw [hO]
    exact write_every _ _ answers this
  · have := hready k k' t hcur hr hp
    rw [hR] at this; rw [hO]
    obtain ⟨value, k'', hout, hok⟩ := write_reply_exists _ _ this profileCpu
    exact ⟨[], value, k'', hout, hok⟩
  · rw [hO] at h; exact h.memory
  · rw [hO] at h; exact h.processes
  · rw [hO] at h; exact Nat.le_of_eq h.armedCount

example (code : CodeMap) (c : SyscallCpCall) (o : CFG.Output Value KernelData Reg.count)
    (s : KernelState) (answers : List Answer) :
    ¬(syscallCpSpec code).post c o [] ∧
      ¬(syscallCpSpec code).post c o [(s, .reply answers), (s, .reply answers)] := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨t, s', answers', value, k, -, h, -⟩ <;> simp at h

example (code : CodeMap) (c : SyscallCpCall) (o : CFG.Output Value KernelData Reg.count)
    (s : KernelState) (answers : List Answer)
    (hdet : ∀ t value k, c.Returned t s answers value k → value = 0)
    (hrax : o.values[0] = ⟨64, 1⟩) :
    ¬(syscallCpSpec code).post c o [(s, .reply answers)] := by
  rintro ⟨t, s', answers', value, k, -, hrs, hret, h0, -⟩
  simp only [List.cons.injEq, Prod.mk.injEq, Decision.reply.injEq, and_true] at hrs
  obtain ⟨rfl, rfl⟩ := hrs
  rw [hdet t value k hret, hrax] at h0
  simp at h0

end LinuxUserProofs.Musl
