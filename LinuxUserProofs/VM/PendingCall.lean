import X86Proofs.VM.SysCall
import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.Answers
import LinuxUserProofs.VM.BlockTactics
import LinuxUserProofs.VM.WriteEvery
import LinuxUserProofs.VM.Read
import LinuxUserProofs.VM.Close
import LinuxUserProofs.VM.Fcntl
import LinuxUserProofs.VM.Poll
import LinuxUserProofs.VM.ExitGroup
import LinuxUserProofs.VM.ArchPrctl
import LinuxUserProofs.VM.SetTidAddress
import LinuxUserProofs.VM.Timer
import LinuxUserProofs.VM.UserMemory

namespace LinuxUserProofs.VM

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine
open LinuxUserProofs.Syscall

def callNumber (regs : CFG.Values Value Reg.count) : BitVec 64 :=
  (regs[0]'(by decide)).get 64 &&& 0xffffffff

def callArguments (regs : CFG.Values Value Reg.count) : Syscalls.RawArguments where
  arg1 := (regs[7]'(by decide)).get 64
  arg2 := (regs[6]'(by decide)).get 64
  arg3 := (regs[2]'(by decide)).get 64
  arg4 := (regs[10]'(by decide)).get 64
  arg5 := (regs[8]'(by decide)).get 64
  arg6 := (regs[9]'(by decide)).get 64

def MadeCall (s : KernelState) (number : BitVec 64) (P : Syscalls.RawArguments → Prop) : Prop :=
  ∃ (t : Tid) (ref : KernelData.PendingSyscall s.external t), s.external.pendingSyscall? t = some ref ∧
    Engine.syscallNumber ref.entry.context = number ∧ P (Engine.syscallArguments ref.entry.context)

def ReturnedRegs (regs : CFG.Values Value Reg.count) (value : BitVec 64)
    (scope : CFG.Values Value Reg.count) : Prop :=
  scope[0]'(by decide) = ⟨64, value⟩ ∧
    ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 11 → scope[i] = regs[i]

def ArgsLive (m : Nat) : Prop :=
  Live m 7 ∧ Live m 6 ∧ Live m 2 ∧ Live m 10 ∧ Live m 8 ∧ Live m 9

instance (m : Nat) : Decidable (ArgsLive m) := inferInstanceAs (Decidable (_ ∧ _))

theorem callArguments_congr {regs regs' : CFG.Values Value Reg.count}
    (h : ∀ i (hi : i < Reg.count), (i = 7 ∨ i = 6 ∨ i = 2 ∨ i = 10 ∨ i = 8 ∨ i = 9) →
      regs[i] = regs'[i]) :
    callArguments regs = callArguments regs' := by
  simp only [callArguments, h 7 (by decide) (by decide), h 6 (by decide) (by decide),
    h 2 (by decide) (by decide), h 10 (by decide) (by decide), h 8 (by decide) (by decide),
    h 9 (by decide) (by decide)]

theorem callArguments_of_live {m : Nat} {regs regs' : CFG.Values Value Reg.count}
    (h : ∀ i (hi : i < Reg.count), Live m i → regs[i] = regs'[i]) (hlive : ArgsLive m) :
    callArguments regs = callArguments regs' := by
  obtain ⟨h7, h6, h2, h10, h8, h9⟩ := hlive
  refine callArguments_congr fun i hi hi' => h i hi ?_
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem argsOf_get64 (c : ThreadContext) (i : Nat) (hi : i < 16) :
    ((argsOf c)[i]'(by unfold Reg.count; omega)).get 64 = c.GPR[i]'(by omega) := by
  simp only [argsOf_gpr c i hi, Value.get_mk]

theorem callNumber_argsOf (c : ThreadContext) :
    callNumber (argsOf c) = c.get .rax &&& 0xffffffff := by
  simp only [callNumber, argsOf_get64 c 0 (by decide)]
  rfl

theorem callArguments_argsOf (c : ThreadContext) :
    callArguments (argsOf c) = Engine.syscallArguments c := by
  simp only [callArguments, argsOf_get64 c 7 (by decide), argsOf_get64 c 6 (by decide),
    argsOf_get64 c 2 (by decide), argsOf_get64 c 10 (by decide), argsOf_get64 c 8 (by decide),
    argsOf_get64 c 9 (by decide)]
  rfl

theorem entryOf_rax (s : KernelState) (bits : List Bool) :
    (entryOf (attemptState s bits)).context.get .rax = (ThreadContext.capture s).get .rax := by
  change (ThreadContext.capture (afterSyscall (attemptState s bits))).get .rax = _
  rw [afterSyscall_rax]
  rfl

theorem getLsbD_and_not_rf (x : BitVec 64) {j : Nat} (hj : j ≠ 16) :
    (BitVec.and x (~~~(0x10000 : BitVec 64))).getLsbD j = x.getLsbD j := by
  by_cases hlt : j < 64
  · change (x &&& ~~~(0x10000 : BitVec 64)).getLsbD j = _
    have hrf : (0x10000 : BitVec 64).getLsbD j = false := by
      rw [show (0x10000 : BitVec 64) = BitVec.twoPow 64 16 by decide, BitVec.getLsbD_twoPow]
      simp [Ne.symm hj]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hrf]
    simp [hlt]
  · rw [BitVec.getLsbD_of_ge _ j (by omega), BitVec.getLsbD_of_ge _ j (by omega)]

theorem complete_rflags (s : KernelState) (bits : List Bool) (value : BitVec 64) :
    ((entryOf (attemptState s bits)).complete value).RFLAGS =
      BitVec.and s.RFLAGS (~~~(0x10000 : BitVec 64)) := by
  change (entryOf (attemptState s bits)).returnPoint.rflags &&& _ = _
  rw [entryOf_returnPoint]
  rfl

theorem Reg.ofContext_complete (s : KernelState) (bits : List Bool) (value : BitVec 64) (r : Reg)
    (h0 : r ≠ .gpr 0) (h1 : r ≠ .gpr 1) (h11 : r ≠ .gpr 11) :
    Reg.ofContext r ((entryOf (attemptState s bits)).complete value) = r.read s := by
  cases r with
  | gpr k =>
    change (⟨64, (Vector.set (afterSyscall (attemptState s bits)).GPR 0 value
      (by decide))[(gprIndex k).val]⟩ : Value) = ⟨64, s.GPR[(gprIndex k).val]⟩
    rw [afterSyscall_gpr]
    have hk0 : (gprIndex k).val ≠ 0 := fun h => h0 (congrArg Reg.gpr (BitVec.eq_of_toNat_eq h))
    have hk1 : (gprIndex k).val ≠ 1 := fun h => h1 (congrArg Reg.gpr (BitVec.eq_of_toNat_eq h))
    have hk11 : (gprIndex k).val ≠ 11 := fun h =>
      h11 (congrArg Reg.gpr (BitVec.eq_of_toNat_eq h))
    rw [Vector.getElem_set_ne _ _ (Ne.symm hk0), Vector.getElem_set_ne _ _ (Ne.symm hk11),
      Vector.getElem_set_ne _ _ (Ne.symm hk1)]
  | flag f =>
    change Value.ofBool ((StatusFlags.ofRFLAGS
      ((entryOf (attemptState s bits)).complete value).RFLAGS).get f) =
        Value.ofBool ((StatusFlags.ofRFLAGS s.RFLAGS).get f)
    rw [complete_rflags]
    simp only [StatusFlags.ofRFLAGS, getLsbD_and_not_rf _ (show (0 : Nat) ≠ 16 by decide),
      getLsbD_and_not_rf _ (show (2 : Nat) ≠ 16 by decide),
      getLsbD_and_not_rf _ (show (4 : Nat) ≠ 16 by decide),
      getLsbD_and_not_rf _ (show (6 : Nat) ≠ 16 by decide),
      getLsbD_and_not_rf _ (show (7 : Nat) ≠ 16 by decide),
      getLsbD_and_not_rf _ (show (11 : Nat) ≠ 16 by decide)]
  | df =>
    change (⟨1, dfBit ((entryOf (attemptState s bits)).complete value).RFLAGS⟩ : Value) =
      ⟨1, dfBit s.RFLAGS⟩
    rw [complete_rflags]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i = 0 := by omega
    simp only [dfBit, BitVec.getLsbD_extractLsb']
    simp only [show 0 < 1 from by decide, decide_true, Bool.true_and, Nat.add_zero]
    exact getLsbD_and_not_rf _ (by decide)
  | xmm k => rfl
  | mxcsr => rfl
  | fpr k => rfl
  | fsw => rfl
  | fcc => rfl
  | ftw => rfl
  | fcw => rfl
  | fpuPtr => rfl
  | fsBase => rfl
  | gsBase => rfl

theorem Reg.index_ofIndex : ∀ i, i < Reg.count → (Reg.ofIndex i).index = i := by
  decide

theorem returnedRegs_complete (s : KernelState) (bits : List Bool) (value : BitVec 64) :
    ReturnedRegs (argsOf (ThreadContext.capture s)) value
      (argsOf ((entryOf (attemptState s bits)).complete value)) := by
  refine ⟨?_, fun i hi h0 h1 h11 => ?_⟩
  · rw [argsOf_get]
    change (⟨64, (Vector.set (afterSyscall (attemptState s bits)).GPR 0 value
      (by decide))[0]⟩ : Value) = _
    rw [Vector.getElem_set_self]
  · rw [argsOf_get, argsOf_get, Reg.ofContext_capture]
    have hindex : ∀ k : BitVec 5, k.toNat < 16 → Reg.ofIndex i = .gpr k → i = k.toNat := by
      intro k hk h
      have := congrArg Reg.index h
      rwa [Reg.index_ofIndex i hi] at this
    refine Reg.ofContext_complete s bits value _ (fun h => h0 ?_) (fun h => h1 ?_)
      (fun h => h11 ?_) <;> exact hindex _ (by decide) h

def withFsBase (regs : CFG.Values Value Reg.count) (base : BitVec 64) :
    CFG.Values Value Reg.count :=
  regs.set 53 ⟨64, base⟩ (by decide)

@[simp] theorem withFsBase_fsBase (regs : CFG.Values Value Reg.count) (base : BitVec 64) :
    (withFsBase regs base)[53]'(by decide) = ⟨64, base⟩ := by
  simp only [withFsBase, Vector.getElem_set_self]

theorem withFsBase_ne (regs : CFG.Values Value Reg.count) (base : BitVec 64) {i : Nat}
    (hi : i < Reg.count) (h : i ≠ 53) : (withFsBase regs base)[i] = regs[i] :=
  Vector.getElem_set_ne _ _ (Ne.symm h)

theorem Reg.ofContext_withFS (r : Reg) (hr : r ≠ .fsBase) (c : ThreadContext)
    (fs : X86.Helpers.Segment) :
    Reg.ofContext r { c with FS := fs } = Reg.ofContext r c := by
  cases r <;> first | rfl | exact absurd rfl hr

theorem ReturnedRegs.withFS {regs : CFG.Values Value Reg.count} {value : BitVec 64}
    {c : ThreadContext} (h : ReturnedRegs regs value (argsOf c)) (fs : X86.Helpers.Segment) :
    ReturnedRegs (withFsBase regs (segBase fs)) value (argsOf { c with FS := fs }) := by
  refine ⟨?_, fun i hi h0 h1 h11 => ?_⟩
  · rw [argsOf_get, Reg.ofContext_withFS _ (by decide) c fs, ← argsOf_get c 0 (by decide)]
    exact h.1
  · by_cases h53 : i = 53
    · subst h53
      rw [withFsBase_fsBase, argsOf_get]
      rfl
    · have hr : Reg.ofIndex i ≠ .fsBase := fun heq => h53 (by
        have := congrArg Reg.index heq
        rwa [Reg.index_ofIndex i hi] at this)
      rw [withFsBase_ne regs _ hi h53, argsOf_get, Reg.ofContext_withFS _ hr c fs,
        ← argsOf_get c i hi]
      exact h.2 i hi h0 h1 h11

theorem ReturnedRegs.fsBase {regs scope : CFG.Values Value Reg.count} {value base : BitVec 64}
    (h : ReturnedRegs (withFsBase regs base) value scope) :
    scope[53]'(by decide) = ⟨64, base⟩ :=
  (h.2 53 (by decide) (by decide) (by decide) (by decide)).trans (withFsBase_fsBase regs base)

theorem ReturnedRegs.withFsBase_kept {regs scope : CFG.Values Value Reg.count}
    {value base : BitVec 64} (h : ReturnedRegs (withFsBase regs base) value scope) {i : Nat}
    (hi : i < Reg.count) (h0 : i ≠ 0) (h1 : i ≠ 1) (h11 : i ≠ 11) (h53 : i ≠ 53) :
    scope[i] = regs[i] :=
  (h.2 i hi h0 h1 h11).trans (withFsBase_ne regs base hi h53)

def PhaseChanged (k k' : KernelData) (t : Tid) : Prop :=
  ∃ task phase, k.task? t = some task ∧ task.heldWait = none ∧
    ({ task with phase } : Task).heldWait = none ∧ k' = k.setTask t { task with phase }

theorem PhaseChanged.memory {a b : KernelData} {tid}
    (h : PhaseChanged a b tid) (cur : a.current = some tid) :
    b.currentSpace? = a.currentSpace? ∧ b.backing = a.backing := by
  obtain ⟨task, phase, found, _, _, rfl⟩ := h
  exact ⟨currentSpace_setTask a tid task {task with phase} cur found rfl, rfl⟩

theorem PhaseChanged.trans {a b c : KernelData} {tid : Tid}
    (ab : PhaseChanged a b tid) (bc : PhaseChanged b c tid) : PhaseChanged a c tid := by
  obtain ⟨task, p, found, before, _, rfl⟩ := ab
  obtain ⟨next, q, lookup, _, after, rfl⟩ := bc
  rw [task?_setTask, ite_eq_left rfl] at lookup
  cases lookup
  exact ⟨task, q, found, before, after, setTask_setTask_of_present found _ _⟩

theorem PhaseChanged.setPhase {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t) :
    ∃ task phase, k.task? t = some task ∧ task.heldWait = none ∧
      ({ task with phase } : Task).heldWait = none ∧ k' = k.setTask t { task with phase } :=
  h

theorem PhaseChanged.current {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t) :
    k'.current = k.current := by
  obtain ⟨task, phase, -, -, -, rfl⟩ := h
  rfl

theorem PhaseChanged.task?_other {k k' : KernelData} {t t' : Tid} (h : PhaseChanged k k' t)
    (hne : t' ≠ t) : k'.task? t' = k.task? t' := by
  obtain ⟨task, phase, -, -, -, rfl⟩ := h
  rw [task?_setTask]
  simp [Ne.symm hne]

theorem PhaseChanged.task? {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t) :
    ∃ task task', k.task? t = some task ∧ k'.task? t = some task' ∧
      task'.process = task.process ∧ task'.seccompFilters = task.seccompFilters ∧
      task'.pendingSignals = task.pendingSignals := by
  obtain ⟨task, phase, htask, -, -, rfl⟩ := h
  exact ⟨task, { task with phase }, htask, by rw [task?_setTask]; simp, rfl, rfl, rfl⟩

theorem PhaseChanged.eq_tasks {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t) :
    { k' with tasks := k.tasks } = k := by
  obtain ⟨task, phase, -, -, -, rfl⟩ := h
  rfl

theorem PhaseChanged.currentQuiet {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t)
    (hq : CurrentQuiet k) : CurrentQuiet k' := by
  obtain ⟨task, phase, htask, -, -, rfl⟩ := h
  exact hq.updateTask htask rfl (·.withPhase phase)

theorem PhaseChanged.quiet {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t) (hq : Quiet k) :
    Quiet k' := by
  obtain ⟨task, phase, htask, -, -, rfl⟩ := h
  exact hq.setTask t ((hq t task htask).withPhase phase)

theorem PhaseChanged.handlerAt {k k' : KernelData} {t : Tid} {a : BitVec 64}
    (h : PhaseChanged k k' t) : HandlerAt k' t a ↔ HandlerAt k t a := by
  obtain ⟨task, phase, htask, -, -, rfl⟩ := h
  exact HandlerAt.congr (by rw [task?_setTask, htask]; simp) rfl

theorem PhaseChanged.onlyTask {m m' : KernelState} {t : Tid}
    (h : PhaseChanged m.external m'.external t) (halone : OnlyTask m t) : OnlyTask m' t := by
  obtain ⟨task, phase, -, -, -, heq⟩ := h
  intro t' task' ht'
  rw [heq, task?_setTask] at ht'
  split at ht'
  · rename_i hsame
    exact hsame.symm
  · exact halone t' task' ht'

theorem PhaseChanged.noArmedTimer {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t)
    (hn : NoArmedTimer k) : NoArmedTimer k' := by
  obtain ⟨task, phase, -, -, -, rfl⟩ := h
  exact hn.of_openFiles rfl

theorem PhaseChanged.noKvm {k k' : KernelData} {t : Tid} (h : PhaseChanged k k' t)
    (hn : NoKvm k) : NoKvm k' := by
  obtain ⟨task, phase, -, -, -, rfl⟩ := h
  exact ⟨hn.files, hn.vms⟩

def ClearChildTidSet (k k' : KernelData) (t : Tid) (address : BitVec 64) : Prop :=
  ∃ task, k.task? t = some task ∧ k' = k.setTask t { task with clearChildTid := address }

section ClearChildTidSet

variable {k k' : KernelData} {t : Tid} {address : BitVec 64}

theorem ClearChildTidSet.current (h : ClearChildTidSet k k' t address) :
    k'.current = k.current := by
  obtain ⟨task, -, rfl⟩ := h
  rfl

theorem ClearChildTidSet.task?_other {t' : Tid} (h : ClearChildTidSet k k' t address)
    (hne : t' ≠ t) : k'.task? t' = k.task? t' := by
  obtain ⟨task, -, rfl⟩ := h
  rw [task?_setTask]
  simp [Ne.symm hne]

theorem ClearChildTidSet.task? (h : ClearChildTidSet k k' t address) :
    ∃ task, k.task? t = some task ∧
      k'.task? t = some { task with clearChildTid := address } := by
  obtain ⟨task, htask, rfl⟩ := h
  exact ⟨task, htask, by rw [task?_setTask]; simp⟩

theorem ClearChildTidSet.eq_tasks (h : ClearChildTidSet k k' t address) :
    { k' with tasks := k.tasks } = k := by
  obtain ⟨task, -, rfl⟩ := h
  rfl

theorem ClearChildTidSet.currentQuiet (h : ClearChildTidSet k k' t address)
    (hq : CurrentQuiet k) : CurrentQuiet k' := by
  obtain ⟨task, htask, rfl⟩ := h
  exact hq.updateTask htask rfl fun q => ⟨q.filters, q.signals, q.registration, q.notify⟩

theorem ClearChildTidSet.quiet (h : ClearChildTidSet k k' t address) (hq : Quiet k) : Quiet k' := by
  obtain ⟨task, htask, rfl⟩ := h
  have q := hq t task htask
  exact hq.setTask t ⟨q.filters, q.signals, q.registration, q.notify⟩

theorem ClearChildTidSet.handlerAt {t' : Tid} {a : BitVec 64}
    (h : ClearChildTidSet k k' t address) : HandlerAt k' t' a ↔ HandlerAt k t' a := by
  obtain ⟨task, htask, rfl⟩ := h
  refine HandlerAt.congr ?_ rfl
  rw [task?_setTask]
  split
  · rename_i heq
    subst heq
    rw [htask]
    rfl
  · rfl

theorem ClearChildTidSet.onlyTask {m m' : KernelState}
    (h : ClearChildTidSet m.external m'.external t address) (halone : OnlyTask m t) :
    OnlyTask m' t := by
  obtain ⟨task, -, heq⟩ := h
  intro t' task' ht'
  rw [heq, task?_setTask] at ht'
  split at ht'
  · rename_i hsame
    exact hsame.symm
  · exact halone t' task' ht'

theorem ClearChildTidSet.noArmedTimer (h : ClearChildTidSet k k' t address)
    (hn : NoArmedTimer k) : NoArmedTimer k' := by
  obtain ⟨task, -, rfl⟩ := h
  exact hn.of_openFiles rfl

theorem ClearChildTidSet.noKvm (h : ClearChildTidSet k k' t address) (hn : NoKvm k) :
    NoKvm k' := by
  obtain ⟨task, -, rfl⟩ := h
  exact ⟨hn.files, hn.vms⟩

end ClearChildTidSet

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}

structure PendingCall (x : State img) (t : Tid) (f : Sym) (site cont : Nat)
    (s : List (Frame KernelData)) (regs : CFG.Values Value Reg.count) : Prop where
  current : x.machine.external.current = some t
  position : x.positions t = some (.kernel (.block f site cont s))
  entry : ∃ task e, x.machine.external.task? t = some task ∧ task.phase = .syscall e ∧
    e.context.get .rax &&& 0xffffffff = callNumber regs ∧
    Engine.syscallArguments e.context = callArguments regs ∧
    ∀ value, img.blockAddr f cont = some (e.complete value).RIP ∧ ThreadReady (e.complete value) ∧
      ReturnedRegs regs value (argsOf (e.complete value))
  held : ∀ task e, x.machine.external.task? t = some task → task.phase = .syscall e →
    ThreadContext.capture x.machine = e.context ∧
      e.context.get .rax = (regs[0]'(by decide)).get 64

theorem PendingCall.madeCall {x : State img} {t f site cont s regs}
    (h : PendingCall x t f site cont s regs) :
    MadeCall x.machine (callNumber regs) (· = callArguments regs) := by
  obtain ⟨task, e, ht, hp, hn, ha, _⟩ := h.entry
  obtain ⟨ref, hr, _, he⟩ := pendingSyscall?_of h.current ht hp
  refine ⟨t, ref, hr, ?_, ?_⟩
  · rw [he, syscallNumber_eq]
    exact hn
  · rw [he]
    exact ha

structure SysCall (img : Image KernelData) (f : Sym) (F : Func KernelData) (site cont : Nat) :
    Prop where
  func : img.func f = some F
  block : F.SysBlock site
  cont : ∃ a, img.blockAddr f site = some a ∧ img.blockAddr f cont = some (BitVec.add a 2#64)

theorem SysCall.sysSite {f : Sym} {F : Func KernelData} {site cont : Nat}
    (h : SysCall img f F site cont) : SysSite img f site := by
  obtain ⟨body, hb, hsys⟩ := h.block.callsSys
  exact ⟨F, body, h.func, hb, hsys⟩

theorem Agrees.run_call (G : Image.Instrs engineMachine img) {x : State img}
    (h : Agrees G.lifting x) {t : Tid} {th : Thread KernelData}
    {args : CFG.Values Value Reg.count} {mem : KernelData} {f : Sym} {F : Func KernelData}
    {site cont : Nat} {s : List (Frame KernelData)} (hrun : Running x t th)
    (hs : th.step img = .kernel args mem (.block f site cont s)) (hsite : SysCall img f F site cont)
    (inputs : StepInputs) :
    ∃ y, (linuxUserVM img G.knows).step x (.run inputs) = .next y [] ∧ Agrees G.lifting y ∧
      PhaseChanged x.machine.external y.machine.external t ∧
      ∃ regs, PendingCall y t f site cont s regs ∧ callNumber regs = callNumber args ∧
        ∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = args[i] := by
  obtain ⟨task, htask, huser⟩ := hrun.user
  obtain ⟨-, -, -, hb, -, hstore⟩ := (h.tasks t _ hrun.position).user htask huser
  have hs' : (th.withStore x.machine.external).step img = .kernel args mem (.block f site cont s) := by
    rw [Thread.withStore_eq_self hstore]; exact hs
  obtain ⟨hfn, hlabel, -⟩ : f = th.fn ∧ site = th.label ∧ s = th.stack := by
    rcases Thread.step_kernel hs with ⟨k, hr⟩ | ⟨r', hr, -⟩
    · injection hr with h1 h2 _ h4
      exact ⟨h1, h2, h4⟩
    · cases hr
  have hF : img.func th.fn = some F := hfn ▸ hsite.func
  have hblock : F.SysBlock th.label := hlabel ▸ hsite.block
  have hat : ThreadAt G 0 th ((ThreadContext.capture x.machine).install default) := hb
  have hindex := hat.index_eq_zero hF hblock.1
  have hsys : KernelAt img.code x.machine.RIP .syscall := by
    obtain ⟨body, hbody, hcalls⟩ := hblock.callsSys
    have := hat.kernel_sys_code hs (hat.callsSys_body hF hbody hcalls)
    rw [install_rip] at this
    exact this
  obtain ⟨hvm, hy⟩ := h.run_syscall hrun.current hrun.position htask huser hs' hsys inputs
  obtain ⟨hytask, hcomplete⟩ := h.syscall_entered hrun.current hrun.position htask huser hsys inputs
  refine ⟨_, hvm, hy, ⟨task, .syscall (entryOf (attemptState x.machine inputs.bits)), htask,
    by simp [Task.heldWait, huser], rfl, rfl⟩,
    argsOf (ThreadContext.capture x.machine), ⟨hrun.current, setPosition_same _ _ _,
    ⟨_, _, hytask, rfl, ?_, ?_, fun value =>
      ⟨?_, (hcomplete value).2, returnedRegs_complete _ _ _⟩⟩, fun task' e' htask' hphase' => ?_⟩,
    ?_, fun i hi hlive => ?_⟩
  · rw [entryOf_number, callNumber_argsOf]
  · rw [entryOf_arguments, callArguments_argsOf]
  ·
    obtain ⟨a, hsiteAddr, hcontAddr⟩ := hsite.cont
    have hpc := (G.lifting.resumes hb).1
    rw [Thread.pc_entry img th hindex, ← hfn, ← hlabel, hsiteAddr, Option.some.injEq] at hpc
    rw [(hcomplete value).1, hcontAddr, hpc]
    rfl
  ·
    rw [hytask, Option.some.injEq] at htask'
    subst htask'
    cases hphase'
    exact ⟨rfl, by rw [entryOf_rax, argsOf_get64 _ 0 (by decide)]; rfl⟩
  · rw [callNumber_argsOf]
    have hrax := G.lifting.sysNumber hb hs hF (hblock.callsSys.choose_spec.1)
      hblock.callsSys.choose_spec.2
    simp only [callNumber, hrax, Reg.ofContext_capture]
    rfl
  · rw [argsOf_get, Reg.ofContext_capture, hat.kernel_sys_args hs hF hblock hi (hlabel ▸ hlive),
      Reg.read_install]

theorem Agrees.lone_call (G : Image.Instrs engineMachine img) {x : State img}
    (h : Agrees G.lifting x) {t : Tid} {th : Thread KernelData}
    {args : CFG.Values Value Reg.count} {mem : KernelData} {f : Sym} {F : Func KernelData}
    {site cont : Nat} {s : List (Frame KernelData)} (hrun : Running x t th)
    (halone : OnlyTask x.machine t) (hs : th.step img = .kernel args mem (.block f site cont s))
    (hsite : SysCall img f F site cont) (d : Decision) :
    (linuxUserVM img G.knows).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img G.knows).step x d = .next x []) ∨
      (∃ inputs y, d = .run inputs ∧ (linuxUserVM img G.knows).step x d = .next y [] ∧
        Agrees G.lifting y ∧ OnlyTask y.machine t ∧
        PhaseChanged x.machine.external y.machine.external t ∧
        ∃ regs, PendingCall y t f site cont s regs ∧ callNumber regs = callNumber args ∧
          ∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = args[i]) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img G.knows).step x d = .next y events → Agrees G.lifting y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img G.knows).step x d = .next y events → Agrees G.lifting y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img G.knows).step x d = .next y events → Agrees G.lifting y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img G.knows).step x d ≠ .next y events) := by
  obtain ⟨task, htask, huser⟩ := hrun.user
  cases d with
  | run inputs =>
    obtain ⟨y, hvm, hy, hphase, hcall⟩ := h.run_call G hrun hs hsite inputs
    exact .inr (.inr (.inl ⟨inputs, y, rfl, hvm, hy, hphase.onlyTask halone, hphase, hcall⟩))
  | schedule u =>
    by_cases hu : u = t
    · subst hu
      exact .inr (.inl ⟨rfl, h.schedule_current hrun.current htask (.inl huser)⟩)
    · refine .inl (vm_reject (engine_schedule_absent ?_))
      cases hu' : x.machine.external.task? u with
      | none => rfl
      | some task' => exact absurd (halone u task' hu') hu
  | reply answers =>
    exact .inl (vm_reject (engine_reply_user answers hrun.current htask huser))
  | resume u answers =>
    refine .inl (vm_reject (engine_resume_notBlocked u answers ?_))
    intro task' htask' entry wait hblocked
    obtain rfl := halone u task' htask'
    rw [htask] at htask'
    cases htask'
    rw [huser] at hblocked
    exact nomatch hblocked
  | trigger file answers =>
    exact .inr (.inr (.inr (.inl ⟨file, answers, rfl, fun _ _ hstep => h.trigger hstep⟩)))
  | reapExternal pid =>
    exact .inr (.inr (.inr (.inr (.inl ⟨pid, rfl, fun _ _ hstep => h.reapExternal hstep⟩))))
  | network id event =>
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨id, event, rfl, fun _ _ hstep => h.network hstep⟩)))))
  | externalPipeEnd id =>
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨id, rfl, fun _ _ => externalPipeEnd_ne_next⟩)))))

structure CallReturns (L : Lifting img K) (x : State img) (answers : List Syscalls.Answer) (t : Tid)
    (f : Sym) (cont : Nat) (s : List (Frame KernelData)) (body : Body KernelData) (k' : KernelData)
    (scope : CFG.Values Value Reg.count) (z : State img) : Prop where
  step : (linuxUserVM img K).step x (.reply answers) = .next z []
  agrees : Agrees L z
  running : Running z t ⟨f, cont, 0, ⟨scope, body, z.machine.external⟩, s⟩
  store : PhaseChanged k' z.machine.external t
  others : ∀ t', t' ≠ t → z.positions t' = (x.positions t').map (Position.refresh z.machine.external)

theorem CallReturns.onlyTask {x : State img} {answers : List Syscalls.Answer} {t : Tid} {f : Sym}
    {cont : Nat} {s : List (Frame KernelData)} {body : Body KernelData} {k' : KernelData}
    {scope : CFG.Values Value Reg.count} {z : State img}
    (h : CallReturns L x answers t f cont s body k' scope z)
    (htasks : k'.tasks = x.machine.external.tasks) (halone : OnlyTask x.machine t) :
    OnlyTask z.machine t := by
  intro t' task' ht'
  by_cases hne : t' = t
  · exact hne
  · rw [h.store.task?_other hne] at ht'
    exact halone t' task' (by unfold KernelData.task? at ht' ⊢; rw [← htasks]; exact ht')

theorem ReplyReturns.callReturns {x : State img} {answers : List Syscalls.Answer} {t : Tid}
    {f : Sym} {cont : Nat} {s : List (Frame KernelData)} {body : Body KernelData} {task' : Task}
    {e' : SyscallEntry} {value : BitVec 64} {k' : KernelData}
    (h : ReplyReturns L x answers t f cont s body task' e' value k')
    (hcurrent : k'.current = some t) (htask : k'.task? t = some task')
    (hphase : task'.phase = .syscall e') :
    ∃ z, CallReturns L x answers t f cont s body k' (argsOf (e'.complete value)) z := by
  obtain ⟨hstep, hagrees⟩ := h
  refine ⟨_, ⟨hstep, hagrees, ⟨hcurrent, setPosition_same _ _ _, { task' with phase := .user },
    by change (k'.setTask t _).task? t = _; rw [task?_setTask]; simp, rfl⟩,
    ⟨task', .user, htask, by simp [Task.heldWait, hphase], rfl, rfl⟩,
    fun t' ht' => setPosition_other _ _ ht'⟩⟩

theorem PendingCall.engine {x : State img} {t : Tid} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    (hp : PendingCall x t f site cont s regs) :
    ∃ task e, x.machine.external.task? t = some task ∧ task.phase = .syscall e ∧
      e.context.get .rax &&& 0xffffffff = callNumber regs ∧
      Engine.syscallArguments e.context = callArguments regs ∧
      ∀ value, img.blockAddr f cont = some (e.complete value).RIP ∧
        ThreadReady (e.complete value) ∧ ReturnedRegs regs value (argsOf (e.complete value)) :=
  hp.entry

theorem PendingCall.reply_input {x : State img} {t : Tid} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {answers : List Syscalls.Answer} {err : Syscalls.ReplyError}
    (hp : PendingCall x t f site cont s regs) (hquiet : CurrentQuiet x.machine.external)
    (hexec : Syscalls.execute x.machine.external (callNumber regs) (callArguments regs) answers
      profileCpu = .error (.input err)) :
    (linuxUserVM img K).step x (.reply answers) = .reject := by
  obtain ⟨task, e, htask, hphase, hnum, hargs, -⟩ := hp.entry
  exact Agrees.reply_input hp.current htask hphase (hquiet.task hp.current htask).filters
    (by rw [hnum, hargs]; exact hexec)

theorem PendingCall.reply_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (hp : PendingCall x t f site cont s regs) (R : BitVec 64 → KernelData → Prop)
    (hquiet : CurrentQuiet x.machine.external)
    (hexec : ∀ answers, (∃ err, Syscalls.execute x.machine.external (callNumber regs)
        (callArguments regs) answers profileCpu = .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute x.machine.external (callNumber regs)
        (callArguments regs) answers profileCpu = .ok ⟨.returns value, k', []⟩)
    (heffect : ∀ value k', R value k' → ReturnsToCaller img x.machine.external k' t value a)
    (haddr : img.blockAddr f cont = some a) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (answers : List Syscalls.Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      ∃ value k', R value k' ∧ ∃ scope z, CallReturns L x answers t f cont s body k' scope z := by
  obtain ⟨task, e, htask, hphase, hnumber, hargs, -⟩ := hp.entry
  rcases h.reply_every R hp.current hp.position htask hphase (hquiet.task hp.current htask).filters
    (by rw [hnumber, hargs]; exact hexec) heffect haddr hF hb answers with
    hr | ⟨value, k', task', e', hR, hktask, hkphase, hret⟩
  · exact .inl hr
  · obtain ⟨z, hz⟩ := hret.callReturns (heffect value k' hR).current hktask hkphase
    exact .inr ⟨value, k', hR, _, z, hz⟩

theorem PendingCall.reply_memory_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {n a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (hp : PendingCall x t f site cont s regs) (R : BitVec 64 → KernelData → Prop)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = n)
    (hexec : ∀ answers, (∃ err, Syscalls.execute x.machine.external n (callArguments regs) answers
        profileCpu = .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute x.machine.external n (callArguments regs) answers
        profileCpu = .ok ⟨.returns value, k', []⟩)
    (hmemory : ∀ value k', R value k' → k'.current = x.machine.external.current ∧
      k'.tasks = x.machine.external.tasks ∧ k'.spaces = x.machine.external.spaces ∧
      CodeKept x.machine.external k' img.code)
    (hprocesses : ∀ value k', R value k' → k'.processes = x.machine.external.processes)
    (hrestart : ∀ value k', R value k' → Syscalls.Errno.restartCode? value = none)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a)
    (answers : List Syscalls.Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      ∃ value k', R value k' ∧ ∃ scope z, ReturnedRegs regs value scope ∧
        CallReturns L x answers t f cont s body k' scope z := by
  obtain ⟨task, e, htask, hphase, hnum, hargs, hcont⟩ := hp.entry
  have hrip : ∀ value, (e.complete value).RIP = a := fun value => by
    have := (hcont value).1
    rw [haddr, Option.some.injEq] at this
    exact this.symm
  rcases h.reply_memory_every R hp.current hp.position htask hphase (hquiet.task hp.current htask)
    (by rw [hnum, hargs, hnumber]; exact hexec) hmemory hprocesses hrestart
    (fun value => (hcont value).1)
    (fun value => (hcont value).2.1) hF hb (fun value => by rw [hrip]; exact hhandler) answers with
    hr | ⟨value, k', hR, hret⟩
  · exact .inl hr
  · obtain ⟨hkcurrent, hktasks, -⟩ := hmemory value k' hR
    have hktask : k'.task? t = some task := by
      unfold KernelData.task?; rw [hktasks]; exact htask
    obtain ⟨z, hz⟩ := hret.callReturns (hkcurrent.trans hp.current) hktask hphase
    exact .inr ⟨value, k', hR, _, z, (hcont value).2.2, hz⟩

theorem PendingCall.any {x : State img} (h : Agrees L x) {t : Tid} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    (hp : PendingCall x t f site cont s regs) (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img K).step x d = .next x []) ∨
      (∃ answers, d = .reply answers) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) := by
  obtain ⟨task, e, htask, hphase, -⟩ := hp.entry
  exact h.pending_any hp.current htask hphase d

theorem PendingCall.every_of {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    (hp : PendingCall x t f site cont s regs) {Q : List Syscalls.Answer → Prop}
    (hreply : ∀ answers, (linuxUserVM img K).step x (.reply answers) = .reject ∨ Q answers)
    (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img K).step x d = .next x []) ∨
      (∃ answers, d = .reply answers ∧ Q answers) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) := by
  rcases hp.any h d with hr | hs | ⟨answers, rfl⟩ | htrigger | houtside
  · exact .inl hr
  · exact .inr (.inl hs)
  · rcases hreply answers with hr | hq
    · exact .inl hr
    · exact .inr (.inr (.inl ⟨answers, rfl, hq⟩))
  · exact .inr (.inr (.inr (.inl htrigger)))
  · exact .inr (.inr (.inr (.inr houtside)))

theorem PendingCall.every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (hp : PendingCall x t f site cont s regs) (R : BitVec 64 → KernelData → Prop)
    (hquiet : CurrentQuiet x.machine.external)
    (hexec : ∀ answers, (∃ err, Syscalls.execute x.machine.external (callNumber regs)
        (callArguments regs) answers profileCpu = .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute x.machine.external (callNumber regs)
        (callArguments regs) answers profileCpu = .ok ⟨.returns value, k', []⟩)
    (heffect : ∀ value k', R value k' → ReturnsToCaller img x.machine.external k' t value a)
    (haddr : img.blockAddr f cont = some a) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img K).step x d = .next x []) ∨
      (∃ answers, d = .reply answers ∧
        ∃ value k', R value k' ∧ ∃ scope z, CallReturns L x answers t f cont s body k' scope z) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) :=
  hp.every_of h (hp.reply_every h R hquiet hexec heffect haddr hF hb) d

theorem PendingCall.every_memory {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {n a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (hp : PendingCall x t f site cont s regs) (R : BitVec 64 → KernelData → Prop)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = n)
    (hexec : ∀ answers, (∃ err, Syscalls.execute x.machine.external n (callArguments regs) answers
        profileCpu = .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute x.machine.external n (callArguments regs) answers
        profileCpu = .ok ⟨.returns value, k', []⟩)
    (hmemory : ∀ value k', R value k' → k'.current = x.machine.external.current ∧
      k'.tasks = x.machine.external.tasks ∧ k'.spaces = x.machine.external.spaces ∧
      CodeKept x.machine.external k' img.code)
    (hprocesses : ∀ value k', R value k' → k'.processes = x.machine.external.processes)
    (hrestart : ∀ value k', R value k' → Syscalls.Errno.restartCode? value = none)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a)
    (d : Decision) :
    (linuxUserVM img K).step x d = .reject ∨
      (d = .schedule t ∧ (linuxUserVM img K).step x d = .next x []) ∨
      (∃ answers, d = .reply answers ∧ ∃ value k', R value k' ∧ ∃ scope z,
        ReturnedRegs regs value scope ∧ CallReturns L x answers t f cont s body k' scope z) ∨
      (∃ file answers, d = .trigger file answers ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ pid, d = .reapExternal pid ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id event, d = .network id event ∧ ∀ y events,
        (linuxUserVM img K).step x d = .next y events → Agrees L y) ∨
      (∃ id, d = .externalPipeEnd id ∧ ∀ y events,
        (linuxUserVM img K).step x d ≠ .next y events) :=
  hp.every_of h (hp.reply_memory_every h R hquiet hnumber hexec hmemory hprocesses hrestart hF hb
    haddr hhandler) d

section Syscalls

open LinuxUser.Syscalls LinuxUser.Syscalls.Files

variable {x : State img} {t : Tid} {f : Sym} {site cont : Nat} {s : List (Frame KernelData)}
  {regs : CFG.Values Value Reg.count} {a : BitVec 64} {F : Func KernelData}
  {body : Body KernelData}

theorem PendingCall.reply_write_every (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = Write.number)
    (hready : WriteReady x.machine.external (callArguments regs)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (haddr : img.blockAddr f cont = some a)
    (hhandler : ¬HandlerAt x.machine.external t a) (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      ∃ value k', WriteOutcome x.machine.external (callArguments regs) value k' ∧ ∃ scope z,
        ReturnedRegs regs value scope ∧ CallReturns L x answers t f cont s body k' scope z :=
  hp.reply_memory_every h _ hquiet hnumber (fun answers => write_every _ _ answers hready)
    (fun _ _ hout => hout.memory) (fun _ _ hout => hout.processes) (fun _ _ hout => hout.restart)
    hF hb haddr hhandler answers

theorem PendingCall.reply_read_every {space : AddressSpace} (h : Agrees L x)
    (hp : PendingCall x t f site cont s regs) (hquiet : CurrentQuiet x.machine.external)
    (hnumber : callNumber regs = Read.number)
    (hready : ReadReady x.machine.external (callArguments regs))
    (allocated : WritablePrefixAllocated x.machine.external (callArguments regs).arg2.toNat
      (callArguments regs).arg3.toNat)
    (hspace : x.machine.external.currentSpace? = some space)
    (hcode : CodeApart x.machine.external img.code space (callArguments regs).arg2.toNat
      (callArguments regs).arg3.toNat)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      ∃ value k', ReadOutcome x.machine.external (callArguments regs) value k' ∧ ∃ scope z,
        ReturnedRegs regs value scope ∧ CallReturns L x answers t f cont s body k' scope z := by
  have hnofile : NoFilePages space (callArguments regs).arg2.toNat
      (callArguments regs).arg3.toNat := by
    obtain ⟨space', hspace', hnf⟩ := hready.space
    rw [hspace] at hspace'
    cases hspace'
    exact hnf
  exact hp.reply_memory_every h _ hquiet hnumber (fun answers => read_every _ _ answers hready allocated)
    (fun _ _ hout => hout.memory hspace hnofile hcode) (fun _ _ hout => hout.processes hspace hnofile)
    (fun _ _ hout => hout.restart) hF hb haddr hhandler answers

theorem PendingCall.reply_close_every (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = Close.number)
    (hready : CloseReady x.machine.external (callArguments regs)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (haddr : img.blockAddr f cont = some a)
    (hhandler : ¬HandlerAt x.machine.external t a) (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      ∃ value k', CloseOutcome x.machine.external (callArguments regs) value k' ∧ ∃ scope z,
        ReturnedRegs regs value scope ∧ CallReturns L x answers t f cont s body k' scope z :=
  hp.reply_memory_every h _ hquiet hnumber
    (fun answers => close_every_of_ready _ _ answers hready)
    (fun _ _ hout => hout.memory hready.kvm) (fun _ _ hout => hout.processes hready.kvm)
    (fun _ _ hout => hout.restart) hF hb haddr hhandler answers

theorem PendingCall.reply_poll_every {space : AddressSpace} {limit : ResourceLimit}
    {bytes : List UInt8} {rd : LinuxUser.Poll.Entry → Files.FileOperations.PollReadiness} (h : Agrees L x)
    (hp : PendingCall x t f site cont s regs) (hquiet : CurrentQuiet x.machine.external)
    (hnumber : callNumber regs = Poll.number)
    (hready : PollReady x.machine.external (callArguments regs) space limit bytes rd)
    (hcode : CodeApart x.machine.external img.code space (callArguments regs).arg1.toNat
      (8 * ((callArguments regs).arg2.setWidth 32).toNat))
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      ∃ value k', PollOutcome x.machine.external space (callArguments regs).arg1.toNat
          limit.soft.toNat ((pollEntryList bytes
            ((callArguments regs).arg2.setWidth 32).toNat).map rd) value k' ∧ ∃ scope z,
        ReturnedRegs regs value scope ∧ CallReturns L x answers t f cont s body k' scope z :=
  hp.reply_memory_every h _ hquiet hnumber (fun answers => poll_every _ _ answers hready)
    (fun _ _ hout => hout.memory (by rwa [List.length_map, pollEntryList_length]))
    (fun _ _ hout => hout.processes)
    (fun _ _ hout => hout.restart (by
      rw [List.length_map, pollEntryList_length]; exact BitVec.isLt _))
    hF hb haddr hhandler answers

theorem PendingCall.reply_fcntl_getfl_every {task : Task} {process : Process} {table : FileTable}
    (c : DescriptorContext x.machine.external table) (h : Agrees L x)
    (hp : PendingCall x t f site cont s regs) (hquiet : CurrentQuiet x.machine.external)
    (hnumber : callNumber regs = Fcntl.number)
    (htask : x.machine.external.currentTask? = some task)
    (hprocess : x.machine.external.currentProcess? = some process)
    (htable : x.machine.external.currentFileTable? = some table)
    (hfd : ((callArguments regs).arg1.setWidth 32).toNat = c.descriptor)
    (hcmd : (callArguments regs).arg2.setWidth 32 = 3) (hkvm : NoKvm x.machine.external)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      ∃ scope z, ReturnedRegs regs (c.openFile.status.setWidth 64) scope ∧
        CallReturns L x answers t f cont s body x.machine.external scope z := by
  rcases hp.reply_memory_every h
    (fun value k' => value = c.openFile.status.setWidth 64 ∧ k' = x.machine.external) hquiet
    hnumber (fun answers => by
      rcases fcntl_getfl_every _ _ answers task process table c htask hprocess htable hfd hcmd
        hkvm with bad | good
      · exact .inl bad
      · exact .inr ⟨_, _, ⟨rfl, rfl⟩, good⟩)
    (fun _ _ hout => by
      obtain ⟨rfl, rfl⟩ := hout
      exact ⟨rfl, rfl, rfl, CodeKept.of_backing rfl⟩)
    (fun _ _ hout => by obtain ⟨rfl, rfl⟩ := hout; rfl)
    (fun _ _ hout => by
      obtain ⟨rfl, rfl⟩ := hout
      apply restartCode?_eq_none_of_lt
      rw [BitVec.toNat_setWidth]
      have := c.openFile.status.isLt
      omega) hF hb haddr hhandler answers with
    hr | ⟨_, _, ⟨rfl, rfl⟩, hret⟩
  · exact .inl hr
  · exact .inr hret

theorem PendingCall.reply_fcntl_setfl_every {task : Task} {process : Process} {table : FileTable}
    (c : DescriptorContext x.machine.external table) (h : Agrees L x)
    (hp : PendingCall x t f site cont s regs) (hquiet : CurrentQuiet x.machine.external)
    (hnumber : callNumber regs = Fcntl.number)
    (htask : x.machine.external.currentTask? = some task)
    (hprocess : x.machine.external.currentProcess? = some process)
    (htable : x.machine.external.currentFileTable? = some table)
    (hfd : ((callArguments regs).arg1.setWidth 32).toNat = c.descriptor)
    (hcmd : (callArguments regs).arg2.setWidth 32 = 4) (hkvm : NoKvm x.machine.external)
    (hpath : c.openFile.hasFlag OpenFlags.O_PATH = false)
    (hflags : (c.openFile.status ^^^ (callArguments regs).arg3.setWidth 32) &&&
      (OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME) = 0)
    (hpermitted : Fcntl.setflNotPermitted x.machine.external c
      ((callArguments regs).arg3.setWidth 32) = false)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      ∃ scope z, ReturnedRegs regs 0 scope ∧
        CallReturns L x answers t f cont s body
          (fcntlSetflKernel x.machine.external c ((callArguments regs).arg3.setWidth 32)) scope z := by
  rcases hp.reply_memory_every h
    (fun value k' => value = 0 ∧
      k' = fcntlSetflKernel x.machine.external c ((callArguments regs).arg3.setWidth 32)) hquiet
    hnumber (fun answers => by
      rcases fcntl_setfl_every _ _ answers task process table c htask hprocess htable hfd hcmd
        hkvm hpath hflags hpermitted with bad | good
      · exact .inl bad
      · exact .inr ⟨_, _, ⟨rfl, rfl⟩, good⟩)
    (fun _ _ hout => by
      obtain ⟨rfl, rfl⟩ := hout
      exact ⟨rfl, rfl, rfl, CodeKept.of_backing rfl⟩)
    (fun _ _ hout => by obtain ⟨rfl, rfl⟩ := hout; rfl)
    (fun _ _ hout => by obtain ⟨rfl, rfl⟩ := hout; decide) hF hb haddr hhandler answers with
    hr | ⟨_, _, ⟨rfl, rfl⟩, hret⟩
  · exact .inl hr
  · exact .inr hret

theorem PendingCall.reply_exitGroup {task : Task} {proc : LinuxUser.Process}
    (_h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = ExitGroup.number)
    (htask : x.machine.external.task? t = some task)
    (hproc : x.machine.external.process? task.process = some proc)
    (halone : x.machine.external.tasks.toList = [(t, task)]) (hpositive : 0 < t.val)
    (hrobust : task.robustHead = 0) (hinit : ExitNamespaceReady x.machine.external task.process)
    (hchildren : x.machine.external.childrenOf t = []) (hmodeled : proc.parentThread = none) :
    let status := ExitStatus.exited (((callArguments regs).arg1.setWidth 32).setWidth 8).toNat
    ∃ z, (linuxUserVM img K).step x (.reply [.value t.val]) =
        .next z [.exit task.process (proc.groupExit.getD status)] ∧
      Agrees L z ∧ z.positions = (fun _ => none) ∧
      z.machine.external = exitGroupKernel x.machine.external t task proc status := by
  intro status
  obtain ⟨task', e, htask', hphase, hnum, hargs, -⟩ := hp.entry
  rw [htask] at htask'
  cases htask'
  have quiet := hquiet.task hp.current htask
  obtain ⟨hstep, hagrees⟩ := Agrees.reply_exitGroup_value (L := L) t task proc e hp.current htask
    hphase quiet.signals quiet.filters hproc halone hpositive hrobust hinit hchildren hmodeled
    (by rw [syscallNumber_eq, hnum, hnumber])
  rw [hargs] at hstep hagrees
  exact ⟨_, hstep, hagrees, rfl, rfl⟩

theorem PendingCall.reply_exitGroup_every {task : Task} {proc : LinuxUser.Process}
    (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = ExitGroup.number)
    (htask : x.machine.external.task? t = some task)
    (hproc : x.machine.external.process? task.process = some proc)
    (halone : x.machine.external.tasks.toList = [(t, task)]) (hpositive : 0 < t.val)
    (hrobust : task.robustHead = 0) (hinit : ExitNamespaceReady x.machine.external task.process)
    (hchildren : x.machine.external.childrenOf t = []) (hmodeled : proc.parentThread = none)
    (answers : List Answer) :
    let status := ExitStatus.exited (((callArguments regs).arg1.setWidth 32).setWidth 8).toNat
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      (answers = [.yield] ∧ ∃ z, (linuxUserVM img K).step x (.reply answers) = .next z [] ∧
        Agrees L z ∧ z.positions = x.positions ∧
        z.machine.external = startGroupExit x.machine.external t task proc status) ∨
      (answers = [.value t.val] ∧ ∃ z, (linuxUserVM img K).step x (.reply answers) =
          .next z [.exit task.process (proc.groupExit.getD status)] ∧
        Agrees L z ∧ z.positions = (fun _ => none) ∧
        z.machine.external = exitGroupKernel x.machine.external t task proc status) := by
  intro status
  obtain ⟨task', e, htask', hphase, hnum, hargs, -⟩ := hp.entry
  rw [htask] at htask'
  cases htask'
  have quiet := hquiet.task hp.current htask
  rcases exitGroup_answers x.machine.external (callArguments regs) t task proc e hp.current htask
    hphase quiet.signals hproc halone hpositive hrobust hinit hchildren hmodeled answers
    profileCpu with rfl | rfl | ⟨err, hrej⟩
  · obtain ⟨hstep, hagrees⟩ := Agrees.reply_exitGroup (L := L) h t task proc e
      (.block f site cont s) hp.current htask hphase quiet.signals quiet.filters hproc halone
      (by rw [syscallNumber_eq, hnum, hnumber]) hp.position
      hinit.notGlobal
    rw [hargs] at hstep hagrees
    exact .inr (.inl ⟨rfl, _, hstep, hagrees, rfl, rfl⟩)
  · obtain ⟨z, hstep, hagrees, hpositions, hkernel⟩ := hp.reply_exitGroup h hquiet hnumber htask
      hproc halone hpositive hrobust hinit hchildren hmodeled
    exact .inr (.inr ⟨rfl, z, hstep, hagrees, hpositions, hkernel⟩)
  · exact .inl (Agrees.reply_input hp.current htask hphase quiet.filters
      (by rw [hnum, hargs, hnumber]; exact hrej))

theorem PendingCall.reply_archPrctl (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = ArchPrctl.number)
    (hoption : (callArguments regs).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (hbound : (callArguments regs).arg2.toNat < Syscalls.Memory.Range.taskSize)
    (hkvm : x.machine.external.allKvmReferenced = true) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (haddr : img.blockAddr f cont = some a)
    (hhandler : ¬HandlerAt x.machine.external t a) :
    ∃ k' scope z, PhaseChanged x.machine.external k' t ∧
      ReturnedRegs (withFsBase regs (callArguments regs).arg2) 0 scope ∧
      CallReturns L x [] t f cont s body k' scope z := by
  obtain ⟨task, e, htask, hphase, hnum, hargs, hcont⟩ := hp.entry
  have hq := hquiet.task hp.current htask
  have hrip : (e.complete 0).RIP = a := by
    have := (hcont 0).1
    rw [haddr, Option.some.injEq] at this
    exact this.symm
  have hret := h.reply_archPrctl hp.current hp.position htask hphase hq.filters hq.signals hq.notify hkvm
    (hnum.trans hnumber) (by rw [hargs]; exact hoption) (by rw [hargs]; exact hbound) (hcont 0).1
    (hcont 0).2.1 hF hb (by rw [hrip]; exact hhandler)
  let e' := withFS e (Engine.syscallArguments e.context).arg2
  let task' : Task := { task with phase := .syscall e' }
  obtain ⟨z, hz⟩ := ReplyReturns.callReturns (L := L) (x := x) (answers := []) (t := t) (f := f)
    (cont := cont) (s := s) (body := body) (task' := task') (e' := e') (value := 0)
    (k' := x.machine.external.setTask t task') hret hp.current (by rw [task?_setTask]; simp) rfl
  refine ⟨_, _, z, ⟨task, .syscall e', htask, by simp [Task.heldWait, hphase], rfl, rfl⟩, ?_,
    hz⟩
  have hbase : segBase (ArchPrctl.loadedNullWithBase e.context.FS
      (Engine.syscallArguments e.context).arg2) = (callArguments regs).arg2 := by
    rw [segBase_loadedNullWithBase, hargs]
  have hw := (hcont 0).2.2.withFS
    (ArchPrctl.loadedNullWithBase e.context.FS (Engine.syscallArguments e.context).arg2)
  rw [hbase] at hw
  exact hw

theorem PendingCall.reply_archPrctl_every (h : Agrees L x)
    (hp : PendingCall x t f site cont s regs) (hquiet : CurrentQuiet x.machine.external)
    (hnumber : callNumber regs = ArchPrctl.number)
    (hoption : (callArguments regs).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (hbound : (callArguments regs).arg2.toNat < Syscalls.Memory.Range.taskSize)
    (hkvm : NoKvm x.machine.external) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (haddr : img.blockAddr f cont = some a)
    (hhandler : ¬HandlerAt x.machine.external t a) (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      answers = [] ∧ ∃ k' scope z, PhaseChanged x.machine.external k' t ∧
        ReturnedRegs (withFsBase regs (callArguments regs).arg2) 0 scope ∧
        CallReturns L x answers t f cont s body k' scope z := by
  by_cases hnil : answers = []
  · subst hnil
    exact .inr ⟨rfl, hp.reply_archPrctl h hquiet hnumber hoption hbound hkvm.allKvmReferenced hF
      hb haddr hhandler⟩
  · obtain ⟨task, e, htask, hphase, -⟩ := hp.entry
    refine .inl (hp.reply_input hquiet (err := .extra) ?_)
    rw [hnumber, archPrctl_setFS_exact _ t task e _ answers hp.current htask hphase hoption hbound
      hkvm]
    simp only [hnil, ↓reduceIte]

theorem PendingCall.reply_setTidAddress (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = SetTidAddress.number)
    (hkvm : x.machine.external.allKvmReferenced = true) (htid : t.val ≤ pidMaxLimit)
    (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (haddr : img.blockAddr f cont = some a)
    (hhandler : ¬HandlerAt x.machine.external t a) :
    ∃ k' scope z, ClearChildTidSet x.machine.external k' t (callArguments regs).arg1 ∧
      ReturnedRegs regs (BitVec.ofNat 64 t.val) scope ∧
      CallReturns L x [] t f cont s body k' scope z := by
  obtain ⟨task, e, htask, hphase, hnum, hargs, hcont⟩ := hp.entry
  have hq := hquiet.task hp.current htask
  have hrip : (e.complete (BitVec.ofNat 64 t.val)).RIP = a := by
    have := (hcont (BitVec.ofNat 64 t.val)).1
    rw [haddr, Option.some.injEq] at this
    exact this.symm
  have hret := h.reply_setTidAddress hp.current hp.position htask hphase hq.filters hq.signals hq.notify hkvm
    (hnum.trans hnumber) htid (hcont _).1 (hcont _).2.1 hF hb (by rw [hrip]; exact hhandler)
  let task' : Task := { task with clearChildTid := (Engine.syscallArguments e.context).arg1 }
  obtain ⟨z, hz⟩ := ReplyReturns.callReturns (L := L) (x := x) (answers := []) (t := t) (f := f)
    (cont := cont) (s := s) (body := body) (task' := task') (e' := e)
    (value := BitVec.ofNat 64 t.val) (k' := x.machine.external.setTask t task') hret hp.current
    (by rw [task?_setTask]; simp) hphase
  exact ⟨_, _, z, ⟨task, htask, by rw [← hargs]⟩, (hcont _).2.2, hz⟩

theorem PendingCall.reply_setTidAddress_every (h : Agrees L x)
    (hp : PendingCall x t f site cont s regs) (hquiet : CurrentQuiet x.machine.external)
    (hnumber : callNumber regs = SetTidAddress.number) (hkvm : NoKvm x.machine.external)
    (htid : t.val ≤ pidMaxLimit) (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨
      answers = [] ∧ ∃ k' scope z,
        ClearChildTidSet x.machine.external k' t (callArguments regs).arg1 ∧
        ReturnedRegs regs (BitVec.ofNat 64 t.val) scope ∧
        CallReturns L x answers t f cont s body k' scope z := by
  by_cases hnil : answers = []
  · subst hnil
    exact .inr ⟨rfl, hp.reply_setTidAddress h hquiet hnumber hkvm.allKvmReferenced htid hF hb
      haddr hhandler⟩
  · obtain ⟨task, -, htask, -⟩ := hp.entry
    refine .inl (hp.reply_input hquiet (err := .extra) ?_)
    rw [hnumber, setTidAddress_exact _ t task _ answers hp.current htask hkvm]
    simp only [hnil, ↓reduceIte]

end Syscalls

theorem PendingCall.expired {x : State img} {t : Tid} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    (hp : PendingCall x t f site cont s regs) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    PendingCall (expiredState x file state deadline time) t f site cont s regs where
  current := hp.current
  position := by
    simp only [expiredState, refreshAll, hp.position, Option.map_some, Position.refresh_kernel]
  entry := hp.entry
  held := hp.held

end LinuxUserProofs.VM
