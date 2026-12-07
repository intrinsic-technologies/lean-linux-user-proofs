import LinuxUserProofs.Musl.Calls
import LinuxUserProofs.Musl.SetThreadArea.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.SetThreadArea.Generated

def SetFsReturned (args result : CFG.Values Value Reg.count) : Prop :=
  if (args[7].get 64).toNat < Syscalls.Memory.Range.taskSize then
    result[0] = ⟨64, 0⟩ ∧ result[53] = ⟨64, args[7].get 64⟩
  else result[0] = ⟨64, Errno.EPERM.result⟩ ∧ result[53] = args[53]

def setThreadAreaSpec : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ CallsReady m ∧
    Readable m (args[4].get 64) 8 ∧ (memLoad m (args[4].get 64) 64).toNat < Memory.userLimit
  post c o rs := SetFsReturned c.1 o.values ∧
    o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    VM.RegistersPreserved calleeSavedButFs c.1 o.values ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    (∃ t, c.2.current = some t ∧ CallsKeptApart c.2 o.store t id []) ∧
    ∃ s, rs = [(s, .reply [])] ∧
      MadeCall s ArchPrctl.number fun a => a.arg1 = 0x1002 ∧ a.arg2 = c.1[7].get 64

def SetThreadAreaContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "__set_thread_area" = some ⟨Fn.__set_thread_area.fn, π⟩ →
    SatisfiesCalls img "__set_thread_area" setThreadAreaSpec

namespace SetThreadArea

private abbrev atBlock (label : Nat) (body : Body KernelData)
    (args : CFG.Values Value Reg.count) (m : KernelData) (s : List (Frame KernelData)) :
    Thread KernelData := ⟨"__set_thread_area", label, 0, ⟨args, body, m⟩, s⟩

variable {img : Image KernelData} {π : Placement}
    (entry : img.entry "__set_thread_area" = some ⟨Fn.__set_thread_area.fn, π⟩)
    {v : Values Value Reg.count} {m : KernelData} {s : List (Frame KernelData)}

include entry in
private theorem setup :
    ∃ w, StepsN img 3 (atBlock 0 (Fn.__set_thread_area.b0 π) v m s)
      (atBlock 1 (Fn.__set_thread_area.b1 π) w m s) ∧
      callNumber w = ArchPrctl.number ∧ (callArguments w).arg1 = 0x1002 ∧
      (callArguments w).arg2 = v[7].get 64 ∧ RegistersPreserved (4 :: calleeSaved) v w := by
  have hf := Image.func_of_entry entry
  refine ⟨?_, StepsN.of_blockStep (t := atBlock 0 (Fn.__set_thread_area.b0 π) v m s) (F := Fn.__set_thread_area.ir π) hf ?move, ?_, ?_, ?_, ?_⟩
  case move =>
    rw [Thread.blockStep_enter hf, Fn.__set_thread_area.b0_eval, Thread.transfer_jump_local,
      Thread.enter_of_blocks hf (body := Fn.__set_thread_area.b1 π) rfl]
    rfl
  · change ((158 : BitVec 64) &&& 0xffffffff) = 158
    decide +kernel
  · rfl
  · rfl
  · change RegistersPreserved (4 :: [3, 5, 12, 13, 14, 15, 22, 39, 50, 51, 53]) _ _
    program_keep <;> subst_vars <;> rfl

include entry in
private theorem kernelStep :
    ∃ raw, (atBlock 1 (Fn.__set_thread_area.b1 π) v m s).step img =
      .kernel raw m (.block "__set_thread_area" 1 2 s) ∧
      callNumber raw = callNumber v ∧ (callArguments raw).arg1 = (callArguments v).arg1 ∧
      (callArguments raw).arg2 = (callArguments v).arg2 ∧
      RegistersPreserved (4 :: calleeSaved) v raw := by
  refine ⟨?_, ?step, ?_, ?_, ?_, ?_⟩
  case step =>
    rw [Thread.step_last (t := atBlock 1 (Fn.__set_thread_area.b1 π) v m s)
      (Image.func_of_entry entry) (by change ¬ 1 < 1; decide)]
    change Thread.transfer img _ _ _ ((Fn.__set_thread_area.b1 π).eval _ v m) = _
    rw [Fn.__set_thread_area.b1_eval]
    rfl
  · rfl
  · rfl
  · rfl
  · change RegistersPreserved (4 :: [3, 5, 12, 13, 14, 15, 22, 39, 50, 51, 53]) _ _
    program_keep <;> subst_vars <;> rfl

include entry in
private theorem site : SysCall img "__set_thread_area" (Fn.__set_thread_area.ir π) 1 2 := by
  refine ⟨Image.func_of_entry entry, ⟨rfl, _, rfl, rfl⟩, _, Image.blockAddr_of_entry entry 1, ?_⟩
  rw [Image.blockAddr_of_entry entry 2]
  change some (π.base + 15) = some ((π.base + 13) + 2)
  rw [BitVec.add_assoc]
  rfl

private theorem returnedStore {start before after last : KernelData} {tid : Tid}
    (early : VM.TimersExpired start before) (phase : PhaseChanged before after tid)
    (late : VM.TimersExpired after last) (cur : start.current = some tid) :
    CallsKeptApart start last tid id [] ∧ last.currentSpace? = start.currentSpace? ∧
    ∀ p n, memLoad last p n = memLoad start p n := by
  have memory {a b : KernelData} (e : VM.TimersExpired a b) :
      b.tasks = a.tasks ∧ b.current = a.current ∧ b.currentSpace? = a.currentSpace? ∧
      ∀ p n, memLoad b p n = memLoad a p n := by
    induction e with
    | refl => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | expire tm _ _ _ _ ih => exact ih
  obtain ⟨task, q, found, _, _, rfl⟩ := phase
  have h := memory early
  have l := memory late
  have cur' := h.2.1.trans cur
  have eqFound : start.task? tid = some task :=
    (congrArg (fun tbl => tbl.get? tid) h.1).symm.trans found
  have loads (p : BitVec 64) (n : Nat) : memLoad last p n = memLoad start p n :=
    (l.2.2.2 p n).trans ((memLoad_setTask _ _ _ {task with phase := q} cur' found rfl p n).trans (h.2.2.2 p n))
  refine ⟨⟨⟨task, q, last, eqFound, ?_, rfl⟩, fun p _ _ => loads p 64⟩,
    l.2.2.1.trans ((currentSpace_setTask _ _ _ {task with phase := q} cur' found rfl).trans h.2.2.1), loads⟩
  have shifted := early.mapKernel (fun k => k.setTask tid {task with phase := q})
    (fun _ => rfl) (fun k file st dl tm => ⟨tm, (expiredKernel_setTask ..).symm⟩)
  have compose {x y z} (xy : VM.TimersExpired x y) (yz : VM.TimersExpired y z) :
      VM.TimersExpired x z := by
    induction xy with
    | refl => exact yz
    | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih yz)
  exact compose shifted late

variable {K : Knows} {L : Lifting img K} {tid : Tid} {α : Type}
  {obs : KernelState → Decision → List α} {acc : List α}

include entry in
private theorem returnedSegment {args scope : Values Value Reg.count} {start before base : KernelData}
    {pending : KernelState} (cur : start.current = some tid) (early : VM.TimersExpired start before)
    (phase : PhaseChanged before base tid) (read : Readable start (args[4].get 64) 8)
    (low : (memLoad start (args[4].get 64) 64).toNat < Memory.userLimit)
    (saved : RegistersPreserved (4 :: calleeSavedButFs) args scope) (fs : SetFsReturned args scope)
    (made : MadeCall pending ArchPrctl.number fun a => a.arg1 = 0x1002 ∧ a.arg2 = args[7].get 64) :
    CallsSegment L tid obs (CallsEnd img setThreadAreaSpec (args, start) s tid obs acc) 0
      (acc ++ obs pending (.reply [])) (atBlock 2 (Fn.__set_thread_area.b2 π) scope base s) := by
  let I := fun (_ : Nat) a u => a = acc ++ obs pending (.reply []) ∧ ∃ k,
    VM.TimersExpired base k ∧ u = atBlock 2 (Fn.__set_thread_area.b2 π) scope k s
  refine ⟨I, ?_, ?_, rfl, base, .refl _, rfl⟩
  · rintro _ _ _ ⟨rfl, k, late, rfl⟩
    obtain ⟨frame, space, load⟩ := returnedStore early phase late cur
    have rsp : scope[4].get 64 = args[4].get 64 := congrArg (Value.get 64) (saved 4 (by decide))
    have ok : Readable k (scope[4].get 64) 8 ∧
        (memLoad k (scope[4].get 64) 64).toNat < Memory.userLimit := by
      rw [rsp, load]
      exact ⟨⟨read.1, Accessible.of_space (congrArg (fun x => x.getD {}) space) read.2⟩, low⟩
    refine .inl (.inl ⟨Fn.__set_thread_area.ir π, ?_, [(pending, .reply [])], Image.func_of_entry entry,
      by change ¬1 < 1; decide, rfl, ?finish, ?post, ?trace⟩)
    case finish =>
      change (Fn.__set_thread_area.b2 π).eval (dialect img.code) scope k = _
      rw [Fn.__set_thread_area.b2_eval, ite_eq_left ok]
    case post =>
      refine ⟨fs, ?_, ?_, ?_, ⟨tid, cur, frame⟩, pending, rfl, made⟩
      · change (⟨64, scope[4].get 64 + 8⟩ : Value) = _
        rw [rsp]
      · apply (saved.mono (by intro i h; exact List.mem_cons_of_mem _ h)).trans
        change RegistersPreserved [3, 5, 12, 13, 14, 15, 22, 39, 50, 51] scope _
        program_keep <;> subst_vars <;> rfl
      · change some (⟨64, memLoad k (scope[4].get 64) 64⟩ : Value) = _
        rw [rsp, load]
    case trace => simp [callsObserved]
  · rintro _ _ _ _ file opened state dl tm ⟨ha, k, h, rfl⟩ hf ht hs
    exact ⟨ha, _, h.appendExpiry tm hf ht hs, rfl⟩

include entry in
private theorem pendingSegment {args raw : Values Value Reg.count} {start : KernelData}
    (cur : start.current = some tid) (pre : CallsReady start) (read : Readable start (args[4].get 64) 8)
    (low : (memLoad start (args[4].get 64) 64).toNat < Memory.userLimit)
    (num : callNumber raw = ArchPrctl.number) (opt : (callArguments raw).arg1 = 0x1002)
    (arg : (callArguments raw).arg2 = args[7].get 64) (saved : RegistersPreserved (4 :: calleeSaved) args raw)
    {y regs k} (atCall : CallAt L tid raw (Fn.__set_thread_area.ir π) "__set_thread_area"
      1 2 s (VM.TimersExpired start) y regs k) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM img K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd img setThreadAreaSpec (args, start) s tid obs acc)
        0 (acc ++ obs y.machine (.reply answers)) u := by
  have op : (callArguments regs).arg1 = 0x1002 :=
    (congrArg (Value.get 64) (atCall.live 7 (by decide) (by change Live (Fn.__set_thread_area.live 1) 7; decide))).trans opt
  have base : (callArguments regs).arg2 = args[7].get 64 :=
    (congrArg (Value.get 64) (atCall.live 6 (by decide) (by change Live (Fn.__set_thread_area.live 1) 6; decide))).trans arg
  have ready := CallsReady.expiryKeeps.along atCall.ready pre
  obtain ⟨⟨scope, z, ret, changed, step, run⟩, refused⟩ :=
    atCall.pending.reply_archPrctl_setFs_every atCall.agrees (atCall.phase.currentQuiet ready.quiet)
      (atCall.number.trans num) (by rw [op]; rfl) (atCall.phase.noKvm ready.kvm)
      (Image.func_of_entry entry) (body := Fn.__set_thread_area.b2 π) rfl
      (Image.blockAddr_of_entry entry 2) (fun h => ready.noHandler tid _ (atCall.phase.handlerAt.mp h))
  refine ⟨⟨⟨[], z, step⟩, ?_⟩, ?_⟩
  · intro ans
    by_cases eq : ans = []
    · subst ans
      exact .inr ⟨_, _, step, run, changed.onlyTask atCall.alone, Nat.le_of_eq changed.armedCount,
        changed.processes⟩
    · exact .inl (refused ans eq)
  · intro ans z' u next running
    have eq : ans = [] := by
      by_cases ne : ans = []
      · exact ne
      · rw [refused ans ne] at next
        contradiction
    subst ans
    rw [step] at next
    cases next
    rw [← run.thread_eq running]
    have allLive : ∀ i : Fin Reg.count, i ∈ 4 :: calleeSaved →
        Live (Fn.__set_thread_area.live 1) i.val ∧ i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 11 := by
      decide +kernel
    have kept (i : Fin Reg.count) (hi : i ∈ 4 :: calleeSaved) :
        regs[i] = args[i] :=
      (atCall.live i.val i.isLt (allLive i hi).1).trans (saved i hi)
    rw [base] at ret
    have abi : RegistersPreserved (4 :: calleeSavedButFs) args scope := by
      intro i hi
      have incl : ∀ j : Fin Reg.count, j ∈ 4 :: calleeSavedButFs → j ∈ 4 :: calleeSaved ∧ j.val ≠ 53 := by
        decide +kernel
      obtain ⟨mem, notFs⟩ := incl i hi
      obtain ⟨_, n0, n1, n11⟩ := allLive i mem
      have hv := ret.2 i.val i.isLt n0 n1 n11
      split at hv
      · exact hv.trans ((withFsBase_ne _ _ i.isLt notFs).trans (kept _ mem))
      · exact hv.trans (kept _ mem)
    have result : SetFsReturned args scope := by
      change (if _ then _ else _)
      split <;> rename_i bound
      · rw [ite_eq_left bound, ite_eq_left bound] at ret
        exact ⟨ret.1, (ret.2 53 (by decide) (by decide) (by decide) (by decide)).trans
          (withFsBase_fsBase ..)⟩
      · rw [ite_eq_right bound, ite_eq_right bound] at ret
        exact ⟨ret.1, (ret.2 53 (by decide) (by decide) (by decide) (by decide)).trans
          (kept 53 (by decide))⟩
    apply returnedSegment entry cur atCall.ready (atCall.phase.trans changed) read low abi result
    obtain ⟨t, ref, found, number, hargs⟩ := atCall.pending.madeCall
    exact ⟨t, ref, found, number.trans (atCall.number.trans num), by rw [hargs]; exact ⟨op, base⟩⟩

include entry in
private theorem syscallSegment {args w : Values Value Reg.count} {start : KernelData}
    (cur : start.current = some tid) (pre : CallsReady start) (read : Readable start (args[4].get 64) 8)
    (low : (memLoad start (args[4].get 64) 64).toNat < Memory.userLimit)
    (num : callNumber w = ArchPrctl.number) (opt : (callArguments w).arg1 = 0x1002)
    (arg : (callArguments w).arg2 = args[7].get 64) (saved : RegistersPreserved (4 :: calleeSaved) args w) :
    CallsSegment L tid obs (CallsEnd img setThreadAreaSpec (args, start) s tid obs acc) 2 acc
      (atBlock 1 (Fn.__set_thread_area.b1 π) w start s) := by
  let At := fun a u => a = acc ∧ ∃ k, VM.TimersExpired start k ∧
    u = atBlock 1 (Fn.__set_thread_area.b1 π) w k s
  apply CallsInvariant.syscallSite (b := 0) At _ ⟨rfl, start, .refl _, rfl⟩
  · rintro a _ ⟨ha, k, hist, rfl⟩
    subst a
    obtain ⟨raw, step, nr, op, ar, regs⟩ := kernelStep (v := w) (m := k) (s := s) entry
    refine ⟨raw, k, _, _, 1, 2, s, VM.TimersExpired start, ?_, step, site entry, hist, ?_, ?_⟩
    · intro k file opened state dl tm hf ht hs h
      exact h.appendExpiry tm hf ht hs
    · intro y regs' k₀ atCall
      exact (pendingSegment (obs := obs) (acc := acc) entry cur pre read low (nr.trans num)
        (op.trans opt) (ar.trans arg) (saved.trans regs) atCall).1
    · intro y regs' k₀ answers z u atCall
      exact (pendingSegment entry cur pre read low (nr.trans num) (op.trans opt) (ar.trans arg)
        (saved.trans regs) atCall).2 answers z u
  · rintro _ _ _ _ file opened state dl tm ⟨ha, k, h, rfl⟩ hf ht hs
    exact ⟨ha, _, h.appendExpiry tm hf ht hs, rfl⟩

end SetThreadArea
@[vm_spec "__set_thread_area"]
theorem setThreadArea_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "__set_thread_area" = some ⟨Fn.__set_thread_area.fn, π⟩) :
    SatisfiesCalls img "__set_thread_area" setThreadAreaSpec := by
  intro limit
  refine ⟨5, ?_⟩
  rintro ⟨args, start⟩ incoming mem _ ⟨ha, hm, pre, read, low⟩ s
  change incoming = args at ha
  change mem = start at hm
  subst incoming mem
  have hf := Image.func_of_entry entry
  have entered : Thread.enterFn img "__set_thread_area" args start s =
      some (SetThreadArea.atBlock 0 (Fn.__set_thread_area.b0 π) args start s) := by
    rw [Thread.enterFn_of_func hf, Thread.enter_of_blocks hf rfl]
    rfl
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨w, path, num, op, arg, saved⟩ := SetThreadArea.setup (v := args) (m := start) (s := s) entry
  exact CallsInvariant.steps (fun loc => loc.enterFn entered) path
    (SetThreadArea.syscallSegment entry taskEntry.current pre read low num op arg saved)

example : Fn.__set_thread_area.code.instrs[4]? = some (0xf, 1) := by decide

example (s : KernelState) :
    ¬∃ s', [(s, (.reply [Syscalls.Answer.yield] : Decision)), (s, .reply [])] = [(s', .reply [])] := by
  rintro ⟨s', h⟩
  simp at h

end LinuxUserProofs.Musl
