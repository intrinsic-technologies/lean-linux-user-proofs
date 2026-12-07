import LinuxUserProofs.Memory.AddressSpace
import LinuxUserProofs.Memory
import LinuxUserProofs.Musl.Read
import LinuxUserProofs.Musl.Readv
import LinuxUserProofs.Musl.Writev
import LinuxUserProofs.VM.CallCompose
import LinuxUserProofs.VM.ReadFile
import LinuxUserProofs.VM.UserMemory

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.VM

theorem syscallCpRet_segment_local {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {tid : Tid} {acc : List α}
    {t : Thread KernelData} {c : SyscallCpCall} {cont guard}
    {Q : List α → Thread KernelData → Prop} {prep retBudget tail : Nat}
    (cp : SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code))
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => retBudget))
    (pre : SyscallCpOk img.code c) (cur : c.mem.current = some tid)
    (alone : TaskAlone c.mem tid)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (call : t.step img = .ofOption
      (Thread.enterFn img "__syscall_cp" c.args c.mem (.call t.fn cont guard :: t.stack)))
    (connect : ∀ o rs, (syscallCpSpec img.code).post c o rs →
      ∃ v k a m s e, Thread.ret img (.call t.fn cont guard :: t.stack) o = .next v ∧
        (ExpiryLocalImage img → ExpiryLocal img.code v.cursor.body) ∧
        k ≤ prep ∧ StepsN img k v e ∧ Thread.enterFn img "__syscall_ret" a m s = some e ∧
        (syscallRetSpec img.code).pre (a, m) a m ∧
        ∀ (u : Thread KernelData) F out, img.func u.fn = some F → ¬ u.index + 1 < (F.counts u.label).length →
          (ExpiryLocalImage img → ExpiryLocal img.code u.cursor.body) →
          u.stack = s → u.cursor.finish (dialect img.code) = .returned out →
          (syscallRetSpec img.code).post (a, m) out →
          CallsSegment L tid obs Q tail (acc ++ callsObserved obs rs) u) :
    CallsSegment L tid obs Q
      (1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 +
        (prep + retBudget + tail)) acc t := by
  apply SatisfiesCalls.call_cont cp (c := c) (by exact Nat.zero_le _) ⟨rfl, rfl, pre⟩ cur alone locality call
  · intro o rs post
    obtain ⟨v, k, a, m, s, e, hret, loc, hk, between, entry, hp, next⟩ := connect o rs post
    refine ⟨v, hret, ?_⟩
    have empty : Thread.enterFn img "__syscall_ret" a m [] = some (e.withStack []) := by
      rw [Thread.enterFn_stack (stack := s) [], entry]
      rfl
    obtain ⟨out, hout, j, u, path, done⟩ := ret.steps hp empty
    obtain ⟨hj, liftedEntry, under⟩ := bounded.under hp empty path s
    rw [entry] at liftedEntry
    rw [← Option.some.inj liftedEntry] at under
    obtain ⟨F, hf⟩ := Thread.step_func done (by simp)
    by_cases inside : u.index + 1 < (F.counts u.label).length
    · rw [Thread.step_inside hf inside] at done
      split at done <;> contradiction
    · rw [Thread.step_last hf inside] at done
      obtain ⟨hs, transfer⟩ := Thread.transfer_eq_done done
      have ending := next (u.withStack (u.stack ++ s)) F out hf inside
        (fun h => (stepsN_expiredKernel h (h.enterFn entry) under 0 {} ⟨.monotonic, 0⟩ default).2.1)
        (by rw [Thread.withStack_stack, hs, List.nil_append]) transfer hout
      exact (CallsInvariant.steps loc (between.trans under) ending).mono (by omega)
  · intro v rs endpoint impossible
    exact False.elim impossible

theorem syscallCpRet_segment {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {tid : Tid} {acc : List α}
    {t : Thread KernelData} {c : SyscallCpCall} {cont guard}
    {Q : List α → Thread KernelData → Prop} {prep retBudget tail : Nat}
    (cp : SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code))
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => retBudget))
    (pre : SyscallCpOk img.code c) (cur : c.mem.current = some tid)
    (alone : TaskAlone c.mem tid)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (call : t.step img = .ofOption
      (Thread.enterFn img "__syscall_cp" c.args c.mem (.call t.fn cont guard :: t.stack)))
    (connect : ∀ o rs, (syscallCpSpec img.code).post c o rs →
      ∃ v k a m s e, Thread.ret img (.call t.fn cont guard :: t.stack) o = .next v ∧
        (ExpiryLocalImage img → ExpiryLocal img.code v.cursor.body) ∧
        k ≤ prep ∧ StepsN img k v e ∧ Thread.enterFn img "__syscall_ret" a m s = some e ∧
        (syscallRetSpec img.code).pre (a, m) a m ∧
        ∀ (u : Thread KernelData) F out, img.func u.fn = some F → ¬ u.index + 1 < (F.counts u.label).length →
          u.stack = s → u.cursor.finish (dialect img.code) = .returned out →
          (syscallRetSpec img.code).post (a, m) out →
          CallsSegment L tid obs Q tail (acc ++ callsObserved obs rs) u) :
    CallsSegment L tid obs Q
      (1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 +
        (prep + retBudget + tail)) acc t := by
  apply syscallCpRet_segment_local cp ret bounded pre cur alone locality call
  intro o rs post
  obtain ⟨v, k, a, m, s, e, hret, loc, hk, between, entry, hp, next⟩ := connect o rs post
  exact ⟨v, k, a, m, s, e, hret, loc, hk, between, entry, hp, fun u F out hf last _ =>
    next u F out hf last⟩

private theorem finish_returned_expiredKernel {code : X86.UserProcess.CodeMap} {n}
    {body : X86Proofs.VM.Body KernelData n} (hl : ExpiryLocal code body)
    {args : Values Value n} {m : KernelData} {o : Output Value KernelData Reg.count}
    (h : body.eval (dialect code) args m = .returned o) (file state deadline time) :
    body.eval (dialect code) args (expiredKernel m file state deadline time) =
      .returned {o with store := expiredKernel o.store file state deadline time} ∧
    o.store = {m with backing := o.store.backing} := by
  induction body generalizing m with
  | terminate term =>
    cases term with
    | br => contradiction
    | call => contradiction
    | condBr =>
      simp only [Block.eval, Terminator.eval] at h
      split at h <;> contradiction
    | switchBr | switchCall =>
      simp only [Block.eval, Terminator.eval] at h
      split at h <;> contradiction
    | ret =>
      cases h
      exact ⟨rfl, rfl⟩
  | letOp op operands next ih =>
    obtain ⟨comm, kept, localNext⟩ := hl
    simp only [Block.eval, dialect] at h ⊢
    cases he : op.eval code (args.select operands) m with
    | none => rw [he] at h; contradiction
    | some result =>
      obtain ⟨val, m'⟩ := result
      simp only [he] at h
      rw [comm, he]
      obtain ⟨shift, eq⟩ := ih localNext h
      exact ⟨shift, eq.trans (by rw [kept _ _ _ _ he])⟩

theorem segment_returned {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {S : CallsSpec} {c : S.Ctx} {s : List (Frame KernelData)} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {rs}
    {u : Thread KernelData} {F : Func KernelData} {o : Output Value KernelData Reg.count}
    (hf : img.func u.fn = some F) (last : ¬u.index + 1 < (F.counts u.label).length)
    (loc : ExpiryLocalImage img → ExpiryLocal img.code u.cursor.body) (hs : u.stack = s)
    (hout : u.cursor.finish (dialect img.code) = .returned o) (post : S.post c o rs)
    (kept : ∀ out : Output Value KernelData Reg.count,
      ExpiryKeeps (fun k => S.post c {out with store := k} rs)) :
    CallsSegment L tid obs (CallsEnd img S c s tid obs acc) 0 (acc ++ callsObserved obs rs) u := by
  let I := fun (_ : Nat) (a : List α) (v : Thread KernelData) =>
    img.func v.fn = some F ∧ ¬v.index + 1 < (F.counts v.label).length ∧ v.stack = s ∧
    (ExpiryLocalImage img → ExpiryLocal img.code v.cursor.body) ∧
    a = acc ++ callsObserved obs rs ∧ ∃ out, v.cursor.finish (dialect img.code) = .returned out ∧
      S.post c out rs
  refine ⟨I, ?_, ?_, hf, last, hs, loc, rfl, o, hout, post⟩
  · rintro n a v ⟨hF, hlast, hstack, _, ha, out, hret, hp⟩
    exact .inl (.inl ⟨F, out, rs, hF, hlast, hstack, hret, hp, ha⟩)
  · rintro hi n a v file opened state deadline time ⟨hF, hlast, hstack, hl, ha, out, hret, hp⟩ hfile ht hd
    obtain ⟨shift, backing⟩ := finish_returned_expiredKernel (hl hi) hret file state deadline time
    refine ⟨hF, hlast, hstack, hl, ha, _, shift, kept out _ _ _ _ _ _ ?_ ht hd hp⟩
    exact (congrArg (fun k : KernelData => k.openFiles.openFiles.get? file) backing).trans hfile

theorem CallsKeptApart.expiredKernel {m m' t update writes} (h : CallsKeptApart m m' t update writes)
    (file opened state deadline time) (hf : m'.openFiles.openFiles.get? file = some opened)
    (ht : opened.target = .timerfd state) (hd : state.timer = .armed deadline) :
    CallsKeptApart m (expiredKernel m' file state deadline time) t update writes := by
  obtain ⟨⟨task, phase, k, htask, timers, back⟩, bytes⟩ := h
  have appendExpiry {a b : KernelData} (exp : VM.TimersExpired a b)
      (hb : b.openFiles.openFiles.get? file = some opened) :
      VM.TimersExpired a (VM.expiredKernel b file state deadline time) := by
    induction exp with
    | refl => exact .expire time hb ht hd (.refl _)
    | expire tm found target armed _ ih => exact .expire tm found target armed (ih hb)
  have eq := congrArg (fun k : KernelData => k.openFiles.openFiles.get? file) back
  refine ⟨⟨task, phase, _, htask, appendExpiry timers (eq.symm.trans hf), ?_⟩,
    fun a low apart => (memLoad_expiredKernel ..).trans (bytes a low apart)⟩
  rw [back]
  rfl

private theorem writePost_expiredKernel {code c rs} (out : Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (writeSpec code).post c {out with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨t, s, d, value, k', cur, hrs, before, backing, reply,
    outcome, returned, result, rsp, saved, tag, after⟩
  exact ⟨t, s, d, value, k', cur, hrs, before, backing, reply, outcome, returned, result, rsp, saved, tag,
    CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd⟩

def syscallRetArgs (v : Values Value Reg.count) : Values Value Reg.count :=
  #v[v[0], v[1], v[2], v[3], ⟨64, v[4].get 64 + 24⟩, v[5], v[6], ⟨64, v[0].get 64⟩, v[8], v[9],
    v[10], v[11], v[12], v[13], v[14], v[15], v[16], v[17], v[18], v[19],
    v[20], v[21], v[22], v[23], v[24], v[25], v[26], v[27], v[28], v[29],
    v[30], v[31], v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
    v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47], v[48], v[49],
    v[50], v[51], v[52], v[53], v[54]]

def SyscallRetTail (code : X86.UserProcess.CodeMap) (F : Func KernelData) : Prop :=
  ∃ body, F.blocks 1 = some body ∧ (F.counts 1).length = 3 ∧
    ∀ v m, body.eval (dialect code) v m =
      .jump ⟨.fn "__syscall_ret", syscallRetArgs v, m⟩

open Write.Generated.Fn.write in
theorem write_syscallRetTail (code : X86.UserProcess.CodeMap) (π : Placement) : SyscallRetTail code (ir π) :=
  ⟨b1 π, rfl, rfl, fun v m => b1_eval code m π v⟩

open Read.Generated.Fn.read in
theorem read_syscallRetTail (code : X86.UserProcess.CodeMap) (π : Placement) : SyscallRetTail code (ir π) :=
  ⟨b1 π, rfl, rfl, fun v m => b1_eval code m π v⟩

open Writev.Generated.Fn.writev in
theorem writev_syscallRetTail (code : X86.UserProcess.CodeMap) (π : Placement) : SyscallRetTail code (ir π) :=
  ⟨b1 π, rfl, rfl, fun v m => b1_eval code m π v⟩

open Readv.Generated.Fn.readv in
theorem readv_syscallRetTail (code : X86.UserProcess.CodeMap) (π : Placement) : SyscallRetTail code (ir π) :=
  ⟨b1 π, rfl, rfl, fun v m => b1_eval code m π v⟩

theorem syscallCpRet_tail_segment {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {tid : Tid} {acc : List α}
    {t : Thread KernelData} {c : SyscallCpCall} {guard} {S : CallsSpec} {ctx : S.Ctx}
    {F : Func KernelData} (hf : img.func t.fn = some F) (tail : SyscallRetTail img.code F)
    (cp : SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code))
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code)) {n : Nat}
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => n))
    (pre : SyscallCpOk img.code c) (cur : c.mem.current = some tid)
    (alone : TaskAlone c.mem tid)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (call : t.step img = .ofOption
      (Thread.enterFn img "__syscall_cp" c.args c.mem (.call t.fn 1 guard :: t.stack)))
    (guardOk : Frame.accepts guard (some ⟨64, memLoad c.mem c.rsp 64⟩) = true)
    (ready : ∀ o rs, (syscallCpSpec img.code).post c o rs →
      (syscallRetSpec img.code).pre (syscallRetArgs o.values, o.store) (syscallRetArgs o.values) o.store)
    (returned : ∀ o rs, (syscallCpSpec img.code).post c o rs → ∀ out,
      (syscallRetSpec img.code).post (syscallRetArgs o.values, o.store) out →
      S.post ctx out rs)
    (stable : ∀ rs (out : Output Value KernelData Reg.count),
      ExpiryKeeps (fun k => S.post ctx {out with store := k} rs)) :
    CallsSegment L tid obs (CallsEnd img S ctx t.stack tid obs acc)
        (1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 + (3 + n + 0)) acc t := by
  obtain ⟨body, block, count, jump⟩ := tail
  apply syscallCpRet_segment_local cp ret bounded pre cur alone locality call
  intro o rs post
  have post' := post
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, tag, _⟩ := post'
  have accepts : Frame.accepts guard o.tag = true := tag ▸ guardOk
  let v : Thread KernelData := ⟨t.fn, 1, 0, ⟨o.values, body, o.store⟩, t.stack⟩
  have enters : Thread.enter img t.fn 1 o.values o.store t.stack = some v :=
    Thread.enter_of_blocks hf block ..
  have hp := ready o rs post
  obtain ⟨e₀, _, he₀, _⟩ := ret _ _ _ hp
  change Thread.enterFn img "__syscall_ret" (syscallRetArgs o.values) o.store [] = some e₀ at he₀
  let e := e₀.withStack t.stack
  have he : Thread.enterFn img "__syscall_ret" (syscallRetArgs o.values) o.store t.stack = some e := by
    rw [Thread.enterFn_stack (stack := []) t.stack, he₀]
    rfl
  have step : v.blockStep img = .next e := by
    rw [Thread.blockStep_enter hf, jump, Thread.transfer_jump_fn]
    change Thread.Outcome.ofOption (Thread.enterFn img "__syscall_ret" (syscallRetArgs o.values) o.store t.stack) = _
    rw [he]
    rfl
  refine ⟨v, 3, _, _, t.stack, e, ?_, ?_, Nat.le_refl _, ?path, he, hp, ?_⟩
  · rw [Thread.ret_call_of_accepts accepts, enters]
    rfl
  · exact fun h => h t.fn F 1 body hf block
  · have path := StepsN.of_blockStep (F := F) (t := v) hf step
    change StepsN img (max 1 ((F.counts 1).length - 0)) v e at path
    rw [count] at path; exact path
  · intro u F out hF last hl hs hret hpost
    exact segment_returned hF last hl hs hret (returned o rs post out hpost) (stable rs)

open Write.Generated.Fn.write in
theorem write_syscallCpRet_segment {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {tid : Tid} {acc : List α}
    {t : Thread KernelData} {c : SyscallCpCall} {guard} {ctx : (writeSpec img.code).Ctx}
    {π : Placement} (hf : img.func "write" = some (ir π)) (caller : t.fn = "write")
    (env : writeEnv.HoldsCalls img π)
    (pre : SyscallCpOk img.code c) (cur : c.mem.current = some tid)
    (alone : TaskAlone c.mem tid)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (call : t.step img = .ofOption
      (Thread.enterFn img "__syscall_cp" c.args c.mem (.call t.fn 1 guard :: t.stack)))
    (guardOk : Frame.accepts guard (some ⟨64, memLoad c.mem c.rsp 64⟩) = true)
    (ready : ∀ o rs, (syscallCpSpec img.code).post c o rs →
      (syscallRetSpec img.code).pre (syscallRetArgs o.values, o.store) (syscallRetArgs o.values) o.store)
    (returned : ∀ o rs, (syscallCpSpec img.code).post c o rs → ∀ out,
      (syscallRetSpec img.code).post (syscallRetArgs o.values, o.store) out →
      (writeSpec img.code).post ctx out rs) :
    ∃ n, PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => n) ∧
      CallsSegment L tid obs (CallsEnd img (writeSpec img.code) ctx t.stack tid obs acc)
        (1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 + (3 + n + 0)) acc t := by
  have env' := env
  obtain ⟨⟨cp, ret, _⟩, cap, bounded⟩ := env'
  exact ⟨cap, bounded, syscallCpRet_tail_segment (caller ▸ hf) (write_syscallRetTail _ π) cp ret
    bounded pre cur alone locality call guardOk ready returned (fun _ => writePost_expiredKernel)⟩

private theorem write_memory {a b : KernelData} {args value} (h : WriteOutcome a args value b) :
    b.currentSpace? = a.currentSpace? ∧ b.backing = a.backing := by
  obtain ⟨hc, ht, hs, hb⟩ := h.kept
  refine ⟨?_, hb⟩
  cases a
  cases b
  simp only at hc ht hs
  subst_vars
  rfl

theorem memLoad_of_memory {a b : KernelData} (hs : b.currentSpace? = a.currentSpace?)
    (hb : b.backing = a.backing) (p : BitVec 64) (n : Nat) : memLoad b p n = memLoad a p n := by
  apply memLoad_congr
  intro i hi
  have read (q : Nat) : Machine.Platform.readByte b q = Machine.Platform.readByte a q := by
    simp only [Machine.Platform.readByte, hs, hb]
  simp only [memByte, X86.Machine.PhysicalMemory.read, read]

theorem wrapper_before_call {a b k m : KernelData} {writes tid}
    (bytes : KeptApart a b writes) (timers : VM.TimersExpired b k)
    (phase : PhaseChanged k m tid) (cur : b.current = some tid) :
    CallsKeptApart a m tid id writes := by
  have memory := TimersExpired.memory timers
  have after := PhaseChanged.memory phase (memory.2.2.1.trans cur)
  obtain ⟨task, p, found, _, _, rfl⟩ := phase
  obtain ⟨backing, rfl⟩ := bytes.1
  let f := fun z : KernelData => ({ z.setTask tid {task with phase := p} with backing := a.backing } : KernelData)
  have mapped := timers.mapKernel f (fun _ => rfl) (fun z file state deadline tm => by
    refine ⟨tm, Eq.symm ?_⟩
    change expiredKernel {z.setTask tid {task with phase := p} with backing := a.backing} file state deadline tm = _
    rw [show expiredKernel {z.setTask tid {task with phase := p} with backing := a.backing} file state deadline tm =
      {expiredKernel (z.setTask tid {task with phase := p}) file state deadline tm with backing := a.backing} from rfl,
      expiredKernel_setTask])
  have tasks := memory.2.2.2
  have htask : a.task? tid = some task := by
    change a.tasks.get? tid = some task
    change k.tasks.get? tid = some task at found
    exact (congrArg (fun tasks => tasks.get? tid) tasks).symm.trans found
  refine ⟨⟨task, p, f k, htask, mapped, rfl⟩, ?_⟩
  intro addr low apart
  exact (memLoad_of_memory (after.1.trans memory.1) (after.2.trans memory.2.1) addr 64).trans
    (bytes.2 addr low apart)

theorem wrapper_after_call {a b k m : KernelData} {writes tid}
    (phase : PhaseChanged a b tid) (timers : VM.TimersExpired b k)
    (bytes : KeptApart k m writes) (cur : a.current = some tid) :
    CallsKeptApart a m tid id writes := by
  have h := PhaseChanged.memory phase cur
  have memory := TimersExpired.memory timers
  have hs := memory.1.trans h.1
  have hb := memory.2.1.trans h.2
  obtain ⟨task, p, found, _, _, rfl⟩ := phase
  obtain ⟨backing, rfl⟩ := bytes.1
  refine ⟨⟨task, p, k, found, timers, rfl⟩, ?_⟩
  intro addr low apart
  exact (bytes.2 addr low (fun w hw => Apart.of_space (congrArg (fun o => o.getD {}) hs) (apart w hw))).trans
    (memLoad_of_memory hs hb addr 64)

private theorem frame_offset {p : BitVec 64} (low : (p - 32).toNat + 32 ≤ Memory.userLimit)
    (i : Nat) (hi : i ≤ 32) :
    (p - BitVec.ofNat 64 i).toNat = (p - 32).toNat + (32 - i) := by
  have eq : p - BitVec.ofNat 64 i = p - 32 + BitVec.ofNat 64 (32 - i) := by
    have h : (32 : BitVec 64) = BitVec.ofNat 64 (32 - i) + BitVec.ofNat 64 i := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel hi]
      rfl
    rw [h]
    rw [BitVec.add_comm (BitVec.ofNat 64 (32-i)), ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  change (p - 32).toNat + 32 ≤ 2 ^ 47 at low
  omega

theorem retErrorOk_of_wrapper {img : Image KernelData} {v a : Values Value Reg.count}
    {m k : KernelData} (w : WrapperEntry img.code v m writeDepth)
    (rsp : a[4].get 64 = v[4].get 64) (fs : a[53].get 64 = v[53].get 64)
    (hs : Memory.space k = Memory.space m)
    (slot : errnoSlot k (v[53].get 64) = errnoSlotOf v m) :
    SyscallRetErrorOk img.code (a, k) := by
  let p := v[4].get 64
  have bound : (p - 32).toNat + 32 ≤ Memory.userLimit := w.frame.1.1
  have at16 := frame_offset bound 16 (by decide)
  have at0 := frame_offset bound 0 (by decide)
  change (p - 16).toNat = (p - 32).toNat + 16 at at16
  change (p - 0).toNat = (p - 32).toNat + 32 at at0
  rw [show p - 0 = p from BitVec.sub_zero p] at at0
  have hw := w.frame.1
  have hr := w.frame.2
  change Writable img.code m (p - 32) 32 at hw
  change Readable m (p - 32) 32 at hr
  have retlow : p.toNat + 8 ≤ Memory.userLimit := w.ret.1
  have stack := w.stack
  change Injective m (fun x => (p - 32).toNat ≤ x ∧ x < (p - 32).toNat + 32 + 8) at stack
  have A {x y : BitVec 64} (hx : (p - 32).toNat ≤ x.toNat) (hy : (p - 32).toNat ≤ y.toNat)
      (hx' : x.toNat ≤ p.toNat) (hy' : y.toNat ≤ p.toNat)
      (hsep : x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat) : Apart k x 8 y 8 :=
    Apart.of_space hs (stack.apart (by omega) (by omega) (fun i hi => ⟨by omega, by omega⟩)
      (fun j hj => ⟨by omega, by omega⟩) hsep)
  have W {x : BitVec 64} (h : Writable img.code m x 8) : Writable img.code k x 8 :=
    ⟨h.1, Accessible.of_space hs h.2.1, fun q hq => Apart.of_space hs (h.2.2 q hq)⟩
  have R {x : BitVec 64} (h : Readable m x 8) : Readable k x 8 :=
    ⟨h.1, Accessible.of_space hs h.2⟩
  have fa := w.fsApart
  have ea := w.errnoApart
  change Apart m _ 8 (p - 32) 40 at fa
  change Apart m _ 4 (p - 32) 40 at ea
  have fsub {y : BitVec 64} (hy : (p - 32).toNat ≤ y.toNat) (hy' : y.toNat ≤ p.toNat) :
      Apart k (v[53].get 64) 8 y 8 :=
    Apart.of_space hs (fa.sub (by omega) hy (by omega))
  change a[4].get 64 = p at rsp
  constructor
  · exact w.codeLow
  · dsimp only; rw [rsp]; exact ⟨W (hw.sub (by omega) (by omega)), R (hr.sub (by omega) (by omega))⟩
  · dsimp only; rw [rsp]; exact ⟨W (hw.sub (by omega) (by omega)), R (hr.sub (by omega) (by omega))⟩
  · exact fs ▸ R w.fs
  · dsimp only; rw [fs, slot]
    exact ⟨w.errno.1, Accessible.of_space hs w.errno.2.1, fun q hq => Apart.of_space hs (w.errno.2.2 q hq)⟩
  · dsimp only; rw [rsp, fs]
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> subst y <;> dsimp only
    · exact fsub (by omega) (by omega)
    · exact A (by omega) (by omega) (by omega) (by omega) (by omega)
  · dsimp only; rw [rsp, fs]
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> subst y <;> dsimp only
    · exact fsub (by omega) (by omega)
    · exact A (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact A (by omega) (by omega) (by omega) (by omega) (by omega)
  · dsimp only; rw [rsp, fs, slot]
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    subst x; subst y; dsimp only
    exact (Apart.of_space hs (ea.sub (by omega) (by omega) (by omega))).symm

theorem WrapperReturned.errno_observed {args : CFG.Values Value Reg.count} {m : KernelData}
    {depth : Nat} {r : BitVec 64} {k' : KernelData} {t : Tid}
    {o : CFG.Output Value KernelData Reg.count}
    (ret : WrapperReturned args m depth r k' t o) (he : ErrorResult r)
    (fs : Readable k' (args[53].get 64) 8)
    (frame : Apart k' (args[53].get 64) 8 (wrapperFrame args depth).1 (wrapperFrame args depth).2)
    (slot : errnoSlot k' (args[53].get 64) = errnoSlotOf args m)
    (apart : ErrnoSlotApart k' (args[53].get 64)) :
    errnoSlot o.store (args[53].get 64) = errnoSlotOf args m ∧
      memLoad o.store (errnoSlot o.store (args[53].get 64)) 32 = (-r).setWidth 32 := by
  obtain ⟨value, -, -, -, kept⟩ := ret
  rw [ite_eq_left he] at value
  have word : memLoad o.store (args[53].get 64) 64 = memLoad k' (args[53].get 64) 64 := by
    apply kept.2 _ fs.1
    intro w hw
    simp only [errnoWrites, he, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact frame
    · rw [← slot]; exact apart
  have moved : errnoSlot o.store (args[53].get 64) = errnoSlotOf args m :=
    (congrArg (· + 0x34) word).trans slot
  refine ⟨moved, ?_⟩
  rw [moved]
  exact value.2

private theorem syscallCp_pending_backing {code : UserProcess.CodeMap} {c : SyscallCpCall} {o rs s d}
    (post : (syscallCpSpec code).post c o rs) (history : rs = [(s, d)]) :
    s.external.backing = c.mem.backing := by
  obtain ⟨t, z, ans, val, k, cur, rfl, ⟨_, ⟨_, earlier, _, before⟩, _, _⟩, _⟩ := post
  have same : z = s := congrArg Prod.fst (List.cons.inj history).1
  subst s
  have early := TimersExpired.memory earlier
  exact (PhaseChanged.memory before (early.2.2.1.trans cur)).2.trans early.2.1

theorem io_reply_handoff {img : Image KernelData} {v : Values Value Reg.count} {m}
    {c : SyscallCpCall} {o rs} (w : WrapperEntry img.code v m writeDepth)
    (preSaved : RegistersPreserved calleeSaved v c.args) (preRsp : c.rsp = v[4].get 64 - 32)
    (frame : KeptApart m c.mem [wrapperFrame v writeDepth])
    (kept : ∀ k value k', c.Outcome k value k' → k'.current = k.current ∧
      k'.currentSpace? = k.currentSpace? ∧ ∀ addr : BitVec 64,
      addr = v[4].get 64 ∨ addr = v[53].get 64 → memLoad k' addr 64 = memLoad k addr 64)
    (post : (syscallCpSpec img.code).post c o rs) :
    (syscallRetSpec img.code).pre (syscallRetArgs o.values, o.store) (syscallRetArgs o.values) o.store ∧
    ∀ out, (syscallRetSpec img.code).post (syscallRetArgs o.values, o.store) out →
      ∃ t s d value k', m.current = some t ∧ rs = [(s, d)] ∧
        CallsKeptApart m s.external t id [wrapperFrame v writeDepth] ∧
        CallReplied s d c.number (· = c.arguments) value k' ∧ c.Outcome s.external value k' ∧
        WrapperReturnBacking k' (v[4].get 64) value (errnoSlotOf v m) out.store.backing ∧
        WrapperReturned v m writeDepth value k' t out := by
  obtain ⟨t, s, ans, val, k, cur, rfl, ⟨made, ⟨k₀, earlier, _, before⟩, ho, exec⟩, rax, rsp,
    regs, tag, k₁, phase, timers⟩ := post
  let p := v[4].get 64
  have bound : (p - 32).toNat + 32 ≤ Memory.userLimit := w.frame.1.1
  have at16 := frame_offset bound 16 (by decide)
  have at0 := frame_offset bound 0 (by decide)
  change (p - 0).toNat = (p - 32).toNat + 32 at at0
  rw [show p - 0 = p from BitVec.sub_zero p] at at0
  change (p - 16).toNat = (p - 32).toNat + 16 at at16
  have low : p.toNat + 8 ≤ Memory.userLimit := w.ret.1
  have stack := w.stack
  change Injective m (fun x => (p - 32).toNat ≤ x ∧ x < (p - 32).toNat + 32 + 8) at stack
  have retApart : Apart m p 8 (p - 32) 32 :=
    stack.apart low bound (fun i hi => ⟨by omega, by omega⟩)
      (fun j hj => ⟨by omega, by omega⟩) (by omega)
  have hk := kept _ _ _ ho
  have cur₀ := (TimersExpired.memory earlier).2.2.1.trans cur
  have curK := hk.1.trans (before.current.trans cur₀)
  have tMem := TimersExpired.memory timers
  have pMem := PhaseChanged.memory phase curK
  have bMem := PhaseChanged.memory before cur₀
  have early := TimersExpired.memory earlier
  have sp := tMem.1.trans (pMem.1.trans (hk.2.1.trans (bMem.1.trans early.1)))
  have space := (congrArg (fun z => z.getD {}) sp).trans frame.space
  have same (addr : BitVec 64) (word : addr = p ∨ addr = v[53].get 64) (r : Readable m addr 8)
      (h : Apart m addr 8 (p - 32) 32) : memLoad o.store addr 64 = memLoad m addr 64 := calc
    _ = memLoad k addr 64 :=
      memLoad_of_memory (tMem.1.trans pMem.1) (tMem.2.1.trans pMem.2) _ _
    _ = memLoad s.external addr 64 := hk.2.2 addr word
    _ = memLoad c.mem addr 64 :=
      memLoad_of_memory (bMem.1.trans early.1) (bMem.2.trans early.2.1) _ _
    _ = _ := frame.load r (fun j hj => by
      simp only [List.mem_singleton] at hj; subst j; exact h)
  have fsApart := w.fsApart
  change Apart m _ 8 (p - 32) 40 at fsApart
  have word := same _ (.inr rfl) w.fs (fsApart.sub (by omega) (by omega) (by omega))
  have retWord := same _ (.inl rfl) w.ret retApart
  let a := syscallRetArgs o.values
  have aRsp : a[4].get 64 = p := by
    change o.values[4].get 64 + 24 = _
    rw [rsp, preRsp]
    change (p - 32 + 8) + 24 = p
    rw [BitVec.add_assoc]
    exact BitVec.sub_add_cancel p _
  have ar : a[7].get 64 = val := by change o.values[0].get 64 = _; rw [rax]; rfl
  have afterSaved : RegistersPreserved calleeSaved o.values a := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] o.values a
    program_keep <;> subst_vars <;> rfl
  have saved := (preSaved.trans regs).trans afterSaved
  have fs : a[53].get 64 = v[53].get 64 := congrArg (Value.get 64) (saved 53 (by decide))
  have errno : errnoSlot o.store (v[53].get 64) = errnoSlotOf v m :=
    congrArg (· + (0x34 : BitVec 64)) word
  refine ⟨⟨rfl, rfl, ?_, ?_, fun _ => retErrorOk_of_wrapper w aRsp fs space errno⟩, ?_⟩
  · change Readable o.store (a[4].get 64) 8
    rw [aRsp]
    exact ⟨low, Accessible.of_space space w.ret.2⟩
  · change (memLoad o.store (a[4].get 64) 64).toNat < _
    rw [aRsp, retWord]; exact w.retLow
  intro out hout
  obtain ⟨r4, rkeep, rtag, failure, success⟩ := hout
  change out.values[4] = ⟨64, a[4].get 64 + 8⟩ at r4
  change out.tag = some ⟨64, memLoad o.store (a[4].get 64) 64⟩ at rtag
  rw [aRsp] at r4 rtag; rw [retWord] at rtag
  have mc : m.current = some t := by obtain ⟨_, he⟩ := frame.1; rw [he] at cur; exact cur
  have callPre := wrapper_before_call frame earlier before cur
  refine ⟨t, s, .reply ans, val, k, mc, rfl, callPre, ⟨_, rfl, made, ans, rfl, exec⟩, ho, ?_⟩
  change (ErrorResult (a[7].get 64) → _) at failure
  change (¬ErrorResult (a[7].get 64) → _) at success
  by_cases er : ErrorResult val
  · obtain ⟨r0, err, stores, changes⟩ := failure (ar ▸ er)
    change SyscallErrorBacking o.store (a[4].get 64) (a[7].get 64)
      (errnoSlot o.store (a[53].get 64)) out.store.backing at stores
    rw [aRsp, ar, fs, errno] at stores
    refine ⟨?_, ?_⟩
    · rw [WrapperReturnBacking, ite_eq_left er]
      exact ⟨o.store, tMem.1.trans pMem.1, tMem.2.1.trans pMem.2, stores⟩
    change memLoad out.store (errnoSlot o.store (a[53].get 64)) 32 = (-a[7].get 64).setWidth 32 at err
    change KeptApart o.store out.store [(a[4].get 64 - 16,8), (a[4].get 64 - 32,8),
      (errnoSlot o.store (a[53].get 64),4)] at changes
    rw [fs, errno, ar] at err
    rw [aRsp, fs, errno] at changes
    refine ⟨by simpa only [er, ↓reduceIte] using And.intro r0 err, r4, saved.trans rkeep, rtag,
      wrapper_after_call phase timers ⟨changes.1, ?_⟩ curK⟩
    intro addr allowed apart
    have base := apart (wrapperFrame v writeDepth) (List.mem_cons_self)
    change Apart o.store addr 8 (p - 32) 32 at base
    apply changes.2 addr allowed
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> dsimp only
    · exact base.sub bound (by omega) (by omega)
    · exact base.sub bound (by omega) (by omega)
    · exact apart (errnoSlotOf v m, 4) (List.mem_cons_of_mem _ (by simp [errnoWrites, er]))
  · obtain ⟨r0, he⟩ := success (ar ▸ er)
    change out.values[0] = ⟨64, a[7].get 64⟩ at r0
    rw [ar] at r0
    refine ⟨?_, ?_⟩
    · rw [WrapperReturnBacking, ite_eq_right er, he]
      exact tMem.2.1.trans pMem.2
    exact ⟨by simpa only [er, ↓reduceIte] using r0, r4, saved.trans rkeep, rtag,
      wrapper_after_call phase timers (he ▸ KeptApart.refl _ _) curK⟩

theorem before_transfer {img : Image KernelData} {F : Func KernelData} (t : Thread KernelData)
    (hf : img.func t.fn = some F) :
    ∃ n u, n ≤ (F.counts t.label).length - t.index ∧ StepsN img n t u ∧
      u.fn = t.fn ∧ u.stack = t.stack ∧ u.step img = t.blockStep img := by
  generalize hy : (F.counts t.label).length - t.index = y
  induction y using Nat.strongRecOn generalizing t with
  | ind y ih =>
    by_cases inside : t.index + 1 < (F.counts t.label).length
    · have step := Thread.step_inside hf inside
      cases adv : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
      | none =>
        refine ⟨0, t, Nat.zero_le _, .zero _, rfl, rfl, ?_⟩
        rw [step, adv, Thread.blockStep_of_func hf, Cursor.finish_of_advance_none adv]
        rfl
      | some cursor =>
        let v := {t with index := t.index + 1, cursor}
        have eq : (F.counts v.label).length - v.index + 1 = y := by
          change (F.counts t.label).length - (t.index + 1) + 1 = y
          omega
        obtain ⟨n, u, hn, path, name, stack, transfer⟩ :=
          ih _ (show (F.counts v.label).length - v.index < y by omega) v hf rfl
        refine ⟨n + 1, u, by omega, .succ (by rw [step, adv]) path, name, stack, ?_⟩
        rw [transfer, Thread.blockStep_of_func (t := v) hf, Thread.blockStep_of_func hf]
        change Thread.transfer img t.fn t.label t.stack (cursor.finish _) = _
        rw [Cursor.finish_of_advance adv]
    · exact ⟨0, t, Nat.zero_le _, .zero _, rfl, rfl, by
        rw [Thread.step_last hf inside, Thread.blockStep_of_func hf]⟩

def ioCpArgs (nr : BitVec 64) (raw : Syscalls.RawArguments) (v : Values Value Reg.count) : Values Value Reg.count :=
  #v[⟨64, v[6].get 64⟩, ⟨64, raw.arg3⟩, ⟨64, v[6].get 64⟩, v[3],
    ⟨64, v[4].get 64 - 32⟩, v[5], ⟨64, raw.arg1⟩,
    ⟨64, nr⟩, ⟨64, 0⟩, ⟨64, 0⟩, v[10], v[11], v[12], v[13], v[14], v[15], v[16], v[17], v[18], v[19],
    v[20], v[21], v[22], v[23], v[24], v[25], v[26], v[27], v[28], v[29],
    v[30], v[31], v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
    v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47], v[48], v[49],
    v[50], v[51], v[52], v[53], v[54]]

def ioCpCall (v : Values Value Reg.count) (m : KernelData) (link nr : BitVec 64)
    (raw : Syscalls.RawArguments) (P : KernelData → Prop)
    (O : KernelData → BitVec 64 → KernelData → Prop) : SyscallCpCall :=
  ⟨ioCpArgs nr raw v, memStore (memStore m (v[4].get 64 - 24) (0 : BitVec 64))
    (v[4].get 64 - 32) link, P, O⟩

theorem ioCp_frame {img : Image KernelData} {v m} (w : WrapperEntry img.code v m writeDepth)
    (link nr : BitVec 64) (raw : Syscalls.RawArguments) (P O)
    (buffer : raw.arg2 = v[6].get 64) (zero : raw.arg4 = 0 ∧ raw.arg5 = 0 ∧ raw.arg6 = 0) :
    let c := ioCpCall v m link nr raw P O
    RegistersPreserved calleeSaved v c.args ∧ KeptApart m c.mem [wrapperFrame v writeDepth] ∧
    c.rsp = v[4].get 64 - 32 ∧ c.arguments = raw ∧ memLoad c.mem c.rsp 64 = link ∧
    Readable c.mem (c.rsp + 8) 8 ∧ Readable c.mem c.rsp 8 ∧
    Writable img.code m (v[4].get 64 - 24) 8 ∧
    Writable img.code (memStore m (v[4].get 64 - 24) (0 : BitVec 64)) (v[4].get 64 - 32) 8 := by
  dsimp only
  let p := v[4].get 64
  let m₁ := memStore m (p - 24) (0 : BitVec 64)
  let m₂ := memStore m₁ (p - 32) link
  let c := ioCpCall v m link nr raw P O
  have saved : RegistersPreserved calleeSaved v c.args := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] v (ioCpArgs nr raw v)
    program_keep <;> subst_vars <;> rfl
  have low : (p - 32).toNat + 32 ≤ Memory.userLimit := w.frame.1.1
  have at24 := frame_offset low 24 (by decide)
  change (p - 24).toNat = (p - 32).toNat + 8 at at24
  have hw := w.frame.1
  have hr := w.frame.2
  change Writable img.code m (p - 32) 32 at hw
  change Readable m (p - 32) 32 at hr
  have w24 : Writable img.code m (p - 24) 8 := hw.sub (by omega) (by omega)
  have w32 : Writable img.code m₁ (p - 32) 8 := (hw.sub (by omega) (by omega)).memStore ..
  have writes := (KeptApart.store m (p - 24) 0).trans (KeptApart.store m₁ (p - 32) link)
  have frame : KeptApart m m₂ [wrapperFrame v writeDepth] := by
    refine ⟨writes.1, ?_⟩
    intro addr below apart
    have region : Apart m addr 8 (p - 32) 32 := apart _ (List.mem_singleton_self _)
    apply writes.2 addr below
    intro j hj
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> dsimp only
    · exact region.sub low (by omega) (by omega)
    · exact region.sub low (by omega) (by omega)
  have cs : c.rsp = p - 32 := rfl
  have ca : c.rsp + 8 = p - 24 := by
    rw [cs]; change p - 32 + 8 = p - 24
    rw [show p - 32 = p - 24 - 8 from (BitVec.sub_sub p 24 8).symm, BitVec.sub_add_cancel]
  have pushed : memLoad c.mem c.rsp 64 = link := memLoad_memStore_kernel img.code m₁ _ (by decide) (by decide) _ w32
  have stk := w.stack
  change Injective m (fun i => (p - 32).toNat ≤ i ∧ i < (p - 32).toNat + 32 + 8) at stk
  have apart : Apart m (p - 24) 8 (p - 32) 8 := stk.apart (by omega) (by omega)
    (fun i hi => ⟨by omega, by omega⟩) (fun j hj => ⟨by omega, by omega⟩) (by omega)
  have arg6 : memLoad c.mem (c.rsp + 8) 64 = 0 := by
    rw [ca]
    exact (memLoad_memStore_apart_kernel m₁ (n := 64) link (by change (p - 24).toNat + 8 ≤ _; omega) (apart.memStore (p - 24) (0 : BitVec 64))).trans
      (memLoad_memStore_kernel img.code m _ (by decide) (by decide) _ w24)

  refine ⟨saved, frame, cs, ?_, pushed, ?_, ?_, w24, w32⟩
  · obtain ⟨fd, buf, count, a4, a5, a6⟩ := raw
    dsimp only at buffer zero
    obtain ⟨rfl,rfl,rfl⟩ := zero
    subst buf
    change Syscalls.RawArguments.mk _ _ _ _ _ (memLoad c.mem (c.rsp + 8) 64) = _
    rw [arg6]; rfl
  · rw [ca]; exact frame.readable (hr.sub (by omega) (by omega))
  · rw [cs]; exact frame.readable (hr.sub (by omega) (by omega))

open Write.Generated.Fn.write in
theorem writeContract_of_readyKept (expiry : WriteReadyKept) : WriteContract := by
  intro img π hfn placed _ env
  have hf : img.func "write" = some (ir π) := Image.func_of_entry hfn
  have env' := env
  obtain ⟨⟨cp, ret, _⟩, cap, bounded⟩ := env'
  let N := 10 + (1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 + (3 + cap + 0))
  refine fun _ => ⟨N, ?_⟩
  rintro ⟨_, _⟩ v m _ ⟨rfl, rfl, w, ready⟩ stack
  let start : Thread KernelData := ⟨"write", 0, 0, ⟨v, b0 π, m⟩, stack⟩
  have enter : Thread.enterFn img "write" v m stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start, enter, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let link := π.pc code 10
  let c := ioCpCall v m link 1 (writeArguments v) (WriteReady · (writeArguments v))
    (WriteOutcome · (writeArguments v) · ·)
  obtain ⟨saved, frame, cs, args, pushed, word, retSlot, w24, w32⟩ :=
    ioCp_frame w link 1 (writeArguments v) (WriteReady · (writeArguments v))
      (WriteOutcome · (writeArguments v) · ·) rfl ⟨rfl,rfl,rfl⟩
  have nr : c.number = Syscalls.Files.Write.number := by
    change (1 : BitVec 64) &&& 0xffffffff = Syscalls.Files.Write.number
    decide +kernel
  change KeptApart m c.mem [wrapperFrame v writeDepth] at frame
  have placedLow := w.codeLow _ (placed.instr_bytes (j := 10) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))
  have memCur : c.mem.current = some tid := by
    obtain ⟨b, eq⟩ := frame.1; change c.mem.current = _; rw [eq]; exact taskEntry.current
  have memAlone : TaskAlone c.mem tid := by
    obtain ⟨b, eq⟩ := frame.1; rw [eq]; exact taskEntry.alone
  have cpReady : SyscallCpOk img.code c := by
    have moved {k k' t} (hc : k.current = some t) (r : c.Ready k) (phase : PhaseChanged k k' t) : c.Ready k' := by
      obtain ⟨task, ph, found, h1, h2, rfl⟩ := phase
      exact WriteReady.setPhase r hc found h1 ph h2
    constructor
    · exact ready _ frame
    · obtain ⟨b, eq⟩ := frame.1
      change CallsReady c.mem; rw [eq]; exact w.ready.withBacking
    · exact expiry _
    · intro k k' t hc r _ ph answers
      rw [nr, args]; exact write_every _ _ answers (moved hc r ph)
    · intro k k' t hc r _ ph
      rw [nr, args]
      obtain ⟨value, next, out, ex⟩ := write_reply_exists _ _ (moved hc r ph) profileCpu
      exact ⟨[], value, next, out, ex⟩
    · exact fun _ _ _ out => WriteOutcome.memory out
    · exact fun _ _ _ out => WriteOutcome.processes out
    · exact fun _ _ _ out => WriteOutcome.restart out
    · exact fun _ _ _ out => Nat.le_of_eq (WriteOutcome.armedCount out)
    · intro k val k' out
      have kept := write_memory out
      exact memLoad_of_memory kept.1 kept.2 _ _
    · exact word
    · exact retSlot
    · rw [pushed]; simpa [link] using placedLow
  obtain ⟨j, u, hj, path, name, sameStack, transfer⟩ := before_transfer (F := ir π) start hf
  change j ≤ 10 at hj
  have block : start.blockStep img = .ofOption (Thread.enterFn img "__syscall_cp" c.args c.mem
      (.call "write" 1 (some ⟨64, link⟩) :: stack)) := by
    rw [Thread.blockStep_enter hf, b0_eval]
    dsimp only
    rw [ite_eq_left w24, ite_eq_left w32]
    rfl
  have hl (h : ExpiryLocalImage img) : ExpiryLocal img.code u.cursor.body :=
    (stepsN_expiredKernel h (h.enterFn enter) path 0 {} ⟨.monotonic, 0⟩ default).2.1
  have kept (k val k') (out : c.Outcome k val k') := by
    have h := write_memory out
    exact And.intro (WriteOutcome.kept out).1 (And.intro h.1 (fun (addr : BitVec 64)
      (_ : addr = v[4].get 64 ∨ addr = v[53].get 64) => memLoad_of_memory h.1 h.2 addr 64))
  have handoff := fun o rs (post : (syscallCpSpec img.code).post c o rs) =>
    io_reply_handoff w saved cs frame kept post
  have seg := syscallCpRet_tail_segment (L := L) (obs := obs) (acc := acc) (S := writeSpec img.code) (ctx := (v,m))
    (name ▸ hf) (write_syscallRetTail _ π) cp ret bounded
    cpReady memCur memAlone hl (transfer.trans (by simpa only [name, sameStack] using block))
    (by rw [pushed]; simp [Frame.accepts]) (fun o rs post => (handoff o rs post).1)
    (fun o rs post out hret => by
      obtain ⟨t,s,d,val,k',ht,hrs,hpre,answered,hout,returned,wrapped⟩ := (handoff o rs post).2 out hret
      rw [nr,args] at answered
      exact ⟨t,s,d,val,k',ht,hrs,hpre,⟨link,syscallCp_pending_backing (code := img.code) post hrs⟩,answered,hout,returned,wrapped⟩) (fun _ => writePost_expiredKernel)
  rw [sameStack] at seg
  exact (CallsInvariant.steps (fun h => h.enterFn enter) path seg).mono (by dsimp [N]; omega)

open Write.Generated.Fn.write in
@[vm_spec "write"]
theorem write_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "write" = some ⟨fn, π⟩) (placed : code.Placed π img.code)
    (linked : writeEnv.Linked π img.code) (holds : writeEnv.HoldsCalls img π) :
    SatisfiesCalls img "write" (writeSpec img.code) :=
  writeContract_of_readyKept writeReadyKept img π entry placed linked holds

open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.Syscall


private theorem read_copy_exists {k : KernelData} {sp : AddressSpace} {a n : Nat} {bytes : List UInt8}
    (hs : k.currentSpace? = some sp) (ha : ReadPrefixAllocated k a n)
    (nf : n ≠ 0 → NoFilePages sp a n) (le : bytes.length ≤ n)
    (lengthOk : bytes.length ≤ (sp.readPrefix k.backing .write a n).bytes.length) :
    ∃ b, k.copyToUser a bytes = some {k with backing := b} := by
  cases ht : k.currentTask? with
  | none => simp [KernelData.currentSpace?, ht] at hs
  | some task =>
    have hst : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?, ht, Option.bind_some] using hs
    cases bytes with
    | nil =>
      refine ⟨k.backing,?_⟩
      simp only [KernelData.copyToUser,ht,Option.bind_eq_bind,Option.bind_some,List.length_nil]
      have hcopies : k.copyFilePages task.space a 0 = k := rfl
      rw [hcopies,hs]
      rfl
    | cons x xs =>
      have noFile := (nf (by simp only [List.length_cons] at le; omega)).sub (a := a) (l := (x :: xs).length) (Nat.le_refl a) (by omega)
      rw [copyToUser_of_noFile ht hst noFile]
      have full := ha sp hs k.backing rfl _ lengthOk
      simp only [AddressSpace.writeBytes,full,beq_self_eq_true,noFile.showsFileIn,
        Bool.not_false,Bool.and_self,guard,↓reduceIte,Option.pure_def]
      exact ⟨_,rfl⟩


variable {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

private theorem read_execute_run_zero_tty (k : KernelData) (args : RawArguments) (answers : List Answer)
    (table : FileTable) (entry : DescriptorEntry) (file : OpenFile) (space : AddressSpace)
    (tty : TtyId) (terminal : Tty)
    (tableFound : k.currentFileTable? = some table)
    (entryFound : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (openFound : k.openFiles.openFiles.get? entry.openFileId = some file)
    (isTty : file.target = .tty tty) (readable : file.readable?.isSome = true)
    (ttyFound : k.tty? tty = some terminal) (mode : TtyReadMode terminal false)
    (spaceFound : k.currentSpace? = some space)
    (userRange : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (hcount : args.arg3.toNat = 0)
    (access : AccessOk k .write args.arg2.toNat
      (transferBound args.arg3.toNat 0 args.arg3.toNat)) :
    ∃ c : Read.TtyTarget.Context k table, c.ttyId = tty ∧ c.tty = terminal ∧
      c.buffer = args.arg2.toNat ∧ c.request = args.arg3.toNat ∧ c.line = [] ∧
      c.bound = 0 ∧
      (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
        (Outcome.returns <$> readTtyEffect k c).run ⟨k, answers, [], growths, cpu⟩ := by
  have past : (checkUserAccess .write args.arg2.toNat 0).run ⟨k, answers, [], growths, cpu⟩ = .ok ((), ⟨k, answers, [], growths, cpu⟩) := by
    simpa only [hcount,transferBound,Nat.zero_min,Nat.min_zero] using (checkUserAccess_run_of_ok (growths := growths) (cpu := cpu) k .write _ _ answers
      access)
  simp only [Read.execute, Read.Arguments.decode, getFileTable, getAddressSpace,
    StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure]
  simp only [spaceFound, StateT.run_pure, pure_bind,
    descriptorContext_run k table _ entry file _ entryFound openFound]
  cases hr : file.readable? with
  | none => simp [hr] at readable
  | some r =>
    simp only [checkRead, hr, transferSupport, isTty, OpenTarget.properties, userRange,
      dite_true, pure_bind]
    unfold FileOperations.read
    split <;> rename_i same <;> rw [isTty] at same <;> try (cases same; done)
    cases same
    let c : Read.TtyTarget.Context k table :=
      { descriptor := (args.arg1.setWidth 32).toNat
        entry := entry
        openFile := file
        descriptorPresent := entryFound
        openFilePresent := openFound
        space := space
        ttyId := tty
        tty := terminal
        targetIsTty := isTty
        readable := r.down
        buffer := args.arg2.toNat
        request := args.arg3.toNat
        line := []
        available_spec := .inl hcount
        writablePrefix := _
        writablePrefix_eq := rfl
        bound := _
        bound_eq := rfl }
    refine ⟨c, rfl, rfl, rfl, rfl, rfl, by simp [c, hcount, transferBound], ?_⟩
    obtain ⟨master, modes⟩ := mode
    have modesCanonical : terminal.termiosOrAssumed.canonical = terminal.canonical := rfl
    unfold Read.executeTty
    cases hc : terminal.canonical <;>
      first | (have good := (modes hc).1; clear modes; revert good) | skip
    all_goals
      try intro good
      simp only [Tty.role, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        bne_self_eq_false, Bool.false_and, ↓reduceIte, ↓reduceDIte, pure_bind,
        transferBound, Nat.zero_min, Nat.min_zero, Nat.lt_irrefl, decide_false, Bool.and_false,
        *] <;>
      change StateT.run (checkUserAccess .write args.arg2.toNat 0 >>= fun _ =>
        Outcome.returns <$> Read.effect k (.tty c) ()) ⟨k, answers, [], growths, cpu⟩ = _
    all_goals
      have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
          (Except.ok a >>= f) = f a := fun _ _ => rfl
      rw [StateT.run_bind, past, okBind]
      rfl

private theorem read_answer_run (k : KernelData) (args : RawArguments) (answers : List Answer) (cpu : CpuInfo)
    (ready : ReadReady k args ∨ ZeroReadReady k args)
    (allocated : ReadPrefixAllocated k args.arg2.toNat args.arg3.toNat) :
    ∃ value k', ReadOutcome k args value k' ∧ Syscalls.execute k Read.number args answers cpu =
      (if answers = [] then .ok ⟨.returns value,k',[]⟩ else .error (.input .extra)) := by
  have tables : ∃ table, k.currentFileTable? = some table ∧
      ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
        ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧ (file.readable?.isSome = true →
          ∃ tty terminal, file.target = .tty tty ∧ k.tty? tty = some terminal ∧
          TtyReadMode terminal false ∧ (args.arg3.toNat = 0 ∨ ∃ line, terminal.isPtyMaster = false ∧
            terminal.canonical = true ∧ terminal.availableInput? = some line ∧
            (AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true → AccessOk k .write args.arg2.toNat
              (transferBound args.arg3.toNat line.length args.arg3.toNat)))) := by
    rcases ready with pos | z
    · obtain ⟨tb, ht, files⟩ := pos.table
      refine ⟨tb, ht, fun e he => ?_⟩
      obtain ⟨f, hf, ok⟩ := files e he
      refine ⟨f, hf, fun readable => ?_⟩
      obtain ⟨tty, terminal, line, target, present, master, canonical, input, access⟩ := ok readable
      exact ⟨tty, terminal, target, present, ⟨master, fun hc => by simp [canonical] at hc⟩,
        .inr ⟨line, master, canonical, input, access⟩⟩
    · obtain ⟨tb,ht,files⟩ := z.table
      refine ⟨tb,ht,fun e he => ?_⟩
      obtain ⟨f,hf,ok⟩ := files e he
      refine ⟨f,hf,fun readable => ?_⟩
      obtain ⟨tty,terminal,tt,hh,mode⟩ := ok readable
      exact ⟨tty,terminal,tt,hh,mode,.inl (z.zero ▸ rfl)⟩
  obtain ⟨table,tableFound,files⟩ := tables
  obtain ⟨space,spaceFound,nofile⟩ : ∃ space, k.currentSpace? = some space ∧
      (args.arg3.toNat ≠ 0 → NoFilePages space args.arg2.toNat args.arg3.toNat) := by
    rcases ready with pos | z
    · obtain ⟨sp,hs,nf⟩ := pos.space; exact ⟨sp,hs,fun _ => nf⟩
    · obtain ⟨sp,hs⟩ := z.space
      exact ⟨sp,hs,fun ne => (ne (z.zero ▸ rfl)).elim⟩
  have referenced := ready.elim ReadReady.kvm ZeroReadReady.kvm
  have present : k.currentTask?.isSome = true := by
    cases ht : k.currentTask? with
    | none => simp [KernelData.currentSpace?,ht] at spaceFound
    | some _ => rfl
  have finish (k' : KernelData) (value : BitVec 64)
      (run : (Read.execute (Read.Arguments.decode args)).run ⟨k,answers,[],some [],cpu⟩ =
          .ok (.returns value,⟨k',answers,[],some [],cpu⟩))
      (ref : k'.allKvmReferenced = true) (cur : k'.currentTask?.isSome = true) (h : ReadOutcome k args value k') :
      ∃ v dst, ReadOutcome k args v dst ∧ Syscalls.execute k Read.number args answers cpu =
        (if answers = [] then .ok ⟨.returns v,dst,[]⟩ else .error (.input .extra)) :=
    ⟨_,_,h,runOutcome_release_rest _ _ _ _ _ _ (growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ run) ref cur⟩
  by_cases hr : ReadableDescriptor k args
  · obtain ⟨table', entry, file, tableFound', entryFound, openFound, readable⟩ := hr
    obtain rfl : table = table' := Option.some.inj (tableFound.symm.trans tableFound')
    obtain ⟨file', openFound', hfile⟩ := files entry entryFound
    obtain rfl : file = file' := Option.some.inj (openFound.symm.trans openFound')
    obtain ⟨tty, terminal, isTty, ttyFound, mode, input⟩ := hfile readable
    have selected : ReadTtyFile k args file tty :=
      ⟨table, entry, tableFound, entryFound, openFound, isTty, readable⟩
    have hfile' : ∃ table entry f, k.currentFileTable? = some table ∧
        table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
        k.openFiles.openFiles.get? entry.openFileId = some f ∧ f.target = .tty tty ∧
        f.readable?.isSome = true :=
      ⟨table, entry, file, tableFound, entryFound, openFound, isTty, readable⟩
    cases range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat with
    | false =>
      exact finish k _ (read_execute_run_outside k args answers table entry file space tty
        tableFound entryFound openFound isTty readable spaceFound range) referenced present
        (.ttyOutside selected ttyFound range)
    | true =>
      by_cases zero : args.arg3.toNat = 0
      · have ac0 : AccessOk k .write args.arg2.toNat (transferBound args.arg3.toNat 0 args.arg3.toNat) := by
          apply AccessOk.of_full (space := space) spaceFound
          simp only [zero, transferBound,Nat.zero_min]
          rfl
        obtain ⟨c,tidEq,termEq,bufEq,reqEq,lnEq,boundEq,run⟩ :=
          read_execute_run_zero_tty (growths := some []) (cpu := cpu) k args answers table entry file space tty terminal
            tableFound entryFound openFound isTty readable ttyFound mode spaceFound range zero ac0
        have hin : c.tty.readInput c.request (readDequeued c.request c.line.length c.bound) =
            some ([],terminal) := by rw [termEq,reqEq,zero]; rfl
        obtain ⟨task,ht⟩ := Option.isSome_iff_exists.mp present
        have copy : k.copyToUser c.buffer [] = some k := by
          simp only [KernelData.copyToUser,ht,Option.bind_eq_bind,Option.bind_some,List.length_nil,
            show k.copyFilePages task.space c.buffer 0 = k from rfl,spaceFound]
          rfl
        rw [readTtyEffect_run _ _ _ _ _ hin, List.take_nil, copy, tidEq, boundEq] at run
        exact finish _ _ run referenced present (.ttyZero selected ttyFound zero range)
      obtain ⟨line, master, canonical, hcur, access⟩ := input.resolve_left zero
      have transfer : ∃ (c : Read.TtyTarget.Context k table) (bytes : List UInt8) (terminal' : Tty),
          c.ttyId = tty ∧ c.buffer = args.arg2.toNat ∧ c.bound = readBound k space args line ∧
          terminal.readInput args.arg3.toNat (readDequeued args.arg3.toNat line.length c.bound) = some (bytes,terminal') ∧
          (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
            (match k.copyToUser c.buffer (bytes.take c.bound) with
            | some dst => .ok (.returns (readResult bytes c.bound), ⟨dst.modifyTty tty (fun _ => terminal'),answers,[],some [],cpu⟩)
            | none => .error .copyFaultWithinWritablePrefix) := by
        obtain ⟨c,tidEq,termEq,bufEq,reqEq,lineEq,boundEq,run⟩ :=
          read_execute_run_tty (growths := some []) (cpu := cpu) k args answers table entry file space tty terminal line
            tableFound entryFound openFound isTty readable ttyFound master canonical spaceFound range zero hcur (access range)
        obtain ⟨term',hin⟩ := readInput_of_line (terminal := terminal) args.arg3.toNat
          (readDequeued args.arg3.toNat line.length c.bound) zero hcur
        have hin' : c.tty.readInput c.request (readDequeued c.request c.line.length c.bound) = some (line.take (readDequeued args.arg3.toNat line.length c.bound),term') := by
          rw [termEq,reqEq,lineEq]; exact hin
        refine ⟨c,_,term',tidEq,bufEq,boundEq,hin,?_⟩
        rw [run,readTtyEffect_run _ _ _ _ _ hin',tidEq]
        cases k.copyToUser c.buffer _ <;> rfl
      obtain ⟨c,bytes,terminal',_,bufEq,boundEq,hin,run⟩ := transfer
      rw [bufEq,boundEq] at run
      rw [boundEq] at hin
      have lengths : (bytes.take (readBound k space args line)).length ≤ args.arg3.toNat ∧
          (bytes.take (readBound k space args line)).length ≤
            (space.readPrefix k.backing .write args.arg2.toNat args.arg3.toNat).bytes.length := by
        simp only [List.length_take,readBound,transferBound,readWritable]; omega
      obtain ⟨backing,copy⟩ := read_copy_exists spaceFound allocated nofile lengths.1 lengths.2
      rw [copy] at run
      exact finish _ _ run referenced present (.tty hfile' ttyFound hcur spaceFound (.read range _ _ _ hin copy))
  · have open_ : ∀ entry, table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
        ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.readable? = none := by
      intro entry entryFound
      obtain ⟨file, openFound, -⟩ := files entry entryFound
      refine ⟨file, openFound, ?_⟩
      cases hr' : file.readable? with
      | none => rfl
      | some _ => exact absurd ⟨table, entry, file, tableFound, entryFound, openFound,
          by rw [hr']; rfl⟩ hr
    exact finish k _ (read_execute_run_badf k args answers table space tableFound spaceFound open_)
      referenced present (.badf hr)

private structure ReadEffects (code : X86.UserProcess.CodeMap) (k : KernelData) (a : RawArguments)
    (next : KernelData) : Prop where
  memory : next.current = k.current ∧ next.tasks = k.tasks ∧ next.spaces = k.spaces ∧ CodeKept k next code
  space : next.currentSpace? = k.currentSpace?
  processes : next.processes = k.processes
  armed : armedCount next = armedCount k
  load : ∀ addr : BitVec 64, addr.toNat + 8 ≤ Memory.userLimit →
    Apart k a.arg2 a.arg3.toNat addr 8 → memLoad next addr 64 = memLoad k addr 64

private theorem read_write_effects {code : X86.UserProcess.CodeMap} {k : KernelData} {a : RawArguments}
    {sp : AddressSpace} {bytes : List UInt8} {written : BackingStore}
    (currentSpaceFound : k.currentSpace? = some sp)
    (codeSafe : CodeApart k code sp a.arg2.toNat a.arg3.toNat)
    (range : AddressSpace.isUserRange a.arg2.toNat a.arg3.toNat = true)
    (len : bytes.length ≤ a.arg3.toNat)
    (hw : sp.writeBytes k.backing a.arg2.toNat bytes = some written) :
    ReadEffects code k a {k with backing := written} := by
  refine ⟨⟨rfl,rfl,rfl,codeSafe.codeKept len hw⟩,rfl,rfl,rfl,?_⟩
  intro addr low apart
  apply memLoad_congr
  intro i hi
  change i < 8 at hi
  have cap : addr.toNat + 8 ≤ 2^47 := low
  have poi : (addr+BitVec.ofNat 64 i).toNat < Memory.userLimit := by
    change _ < 2^47; simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  rw [memByte_kernel _ _ poi,memByte_kernel _ _ poi]
  have user : a.arg2.toNat ≤ AddressSpace.userAddressLimit ∧ a.arg3.toNat ≤ AddressSpace.userAddressLimit - a.arg2.toNat := by
    simpa only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] using range
  have userLow : AddressSpace.userAddressLimit ≤ 2^63 := by decide
  have atSp : Memory.space k = sp := by change k.currentSpace?.getD {} = sp; rw [currentSpaceFound]; rfl
  apply byte_writeBytes_other hw
  intro j hj cell loc
  have lhs : (a.arg2 + BitVec.ofNat 64 j).toNat = a.arg2.toNat+j := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  apply apart j (by omega) i hi cell
  rw [lhs,atSp]; exact loc

private theorem readEffects_setOpenFileOffset {code : X86.UserProcess.CodeMap} {k next : KernelData}
    {a : RawArguments} (h : ReadEffects code k a next) {id : OpenFileId} {file : OpenFile}
    (offset : Nat) (found : next.openFiles.openFiles.get? id = some file)
    (notArmed : isArmed file = false) : ReadEffects code k a (next.setOpenFileOffset id file offset) :=
  ⟨h.memory,h.space,h.processes,
    (armedCount_setOpenFileOffset next id file offset found notArmed).trans h.armed,h.load⟩

private theorem read_effects {code k a value next}
    (ready : ReadCallReady code k a ∨ ZeroReadReady k a) (outcome : ReadOutcome k a value next) :
    ReadEffects code k a next := by
  have reflEffects (t : KernelData) : ReadEffects code t a t :=
    ⟨⟨rfl,rfl,rfl,.of_backing rfl⟩,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  cases outcome with
  | badf | ttyOutside | ttyAgain => exact reflEffects _
  | ttyZero => exact ⟨⟨rfl,rfl,rfl,.of_backing rfl⟩,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  | @tty tty terminal line sp _ _ _ _ _ currentSpaceFound hout =>
    cases hout with
    | outside => exact reflEffects _
    | read range bytes terminal' dst _ copy =>
      have len : (bytes.take (readBound k sp a line)).length ≤ a.arg3.toNat := by
        simp only [List.length_take,readBound,transferBound]; omega
      cases hbytes : bytes.take (readBound k sp a line) with
      | nil =>
        have present : k.currentTask?.isSome = true := by
          cases ht : k.currentTask? with
          | none => simp [KernelData.currentSpace?,ht] at currentSpaceFound
          | some _ => rfl
        obtain ⟨task,ht⟩ := Option.isSome_iff_exists.mp present
        rw [hbytes] at copy
        have noCopy : k.copyToUser a.arg2.toNat [] = some k := by
          simp only [KernelData.copyToUser,ht,Option.bind_eq_bind,Option.bind_some,List.length_nil,
            show k.copyFilePages task.space a.arg2.toNat 0 = k from rfl,currentSpaceFound]
          rfl
        rw [noCopy] at copy; cases copy
        exact ⟨⟨rfl,rfl,rfl,.of_backing rfl⟩,rfl,rfl,rfl,fun _ _ _ => rfl⟩
      | cons byte rest =>
        rw [hbytes] at len copy
        have nonzero : a.arg3.toNat ≠ 0 := by simp only [List.length_cons] at len; omega
        obtain ⟨r,other,hs,codeSafe⟩ := ready.resolve_right (fun z => nonzero (z.zero ▸ rfl))
        have same : other = sp := Option.some.inj (hs.symm.trans currentSpaceFound)
        subst other
        obtain ⟨other,hs0,nf⟩ := r.space
        have same : other = sp := Option.some.inj (hs0.symm.trans currentSpaceFound)
        subst other
        cases ht : k.currentTask? with
        | none => simp [KernelData.currentSpace?,ht] at currentSpaceFound
        | some task =>
          have hsp : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?,ht,Option.bind_some] using currentSpaceFound
          rw [copyToUser_of_noFile ht hsp (nf.sub (l := (byte::rest).length) (Nat.le_refl _) (by omega))] at copy
          cases hw : sp.writeBytes k.backing a.arg2.toNat (byte::rest) with
          | none => rw [hw] at copy; contradiction
          | some backing =>
            rw [hw,Option.map_some,Option.some.injEq] at copy
            subst dst
            have e := read_write_effects currentSpaceFound codeSafe range len hw
            exact ⟨e.memory,e.space,e.processes,e.armed,e.load⟩


private theorem read_ready_phase {code k k' t a} (hc : k.current = some t) (ph : PhaseChanged k k' t)
    (ready : ReadCallReady code k a ∨ ZeroReadReady k a) :
    ReadCallReady code k' a ∨ ZeroReadReady k' a := by
  have hs := (PhaseChanged.memory ph hc).1
  obtain ⟨task,phase,ht,old,new,rfl⟩ := ph
  rcases ready with ⟨r,sp,currentSpaceFound,apart⟩ | z
  · exact .inl ⟨r.setPhase hc ht old phase new,sp,hs.trans currentSpaceFound,apart⟩
  · have ct : k.currentTask? = some task := by simp [KernelData.currentTask?,hc,ht]
    have ct' : (k.setTask t {task with phase}).currentTask? = some {task with phase} := by
      simp [KernelData.currentTask?,hc,task?_setTask]
    have table : (k.setTask t {task with phase}).currentFileTable? = k.currentFileTable? := by
      simp only [KernelData.currentFileTable?,ct,ct']; rfl
    obtain ⟨tab,found,files⟩ := z.table
    obtain ⟨sp,currentSpaceFound⟩ := z.space
    exact .inr ⟨z.zero,⟨tab,table.trans found,files⟩,⟨sp,hs.trans currentSpaceFound⟩,
      (allKvmReferenced_setTask k t task _ ht old new).trans z.kvm⟩

private theorem read_file_ready_phase {code k k' t a} (hc : k.current = some t) (ph : PhaseChanged k k' t)
    (r : ReadFileReady code k a) : ReadFileReady code k' a := by
  have hs := (PhaseChanged.memory ph hc).1
  obtain ⟨task,phase,ht,_,_,rfl⟩ := ph
  have ct : k.currentTask? = some task := by simp [KernelData.currentTask?,hc,ht]
  have ct' : (k.setTask t {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?,hc,task?_setTask]
  have table : (k.setTask t {task with phase}).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?,ct,ct']; rfl
  obtain ⟨tab,found,files⟩ := r.table
  obtain ⟨sp,currentSpaceFound,safe⟩ := r.space
  refine ⟨⟨tab,table.trans found,?_⟩,⟨sp,hs.trans currentSpaceFound,safe⟩,
    (fun range => (r.buffer range).setPhase hc ht phase),⟨r.kvm.files,r.kvm.vms⟩⟩
  intro e he
  obtain ⟨f,hf,ok⟩ := files e he
  refine ⟨f,hf,fun readable => ?_⟩
  obtain ⟨id,md,target,mdFound,kind⟩ := ok readable
  refine ⟨id,md,target,mdFound,kind.imp_right ?_⟩
  rintro ⟨reg,fs,direct,size,pages,contents,sep⟩
  refine ⟨reg,fs,direct,size,pages,contents,?_⟩
  intro space hsp regular
  exact sep space (hs.symm.trans hsp) ⟨regular.size,regular.pages,rfl,regular.contentsPresent,_,rfl⟩

open LinuxUserProofs.Memory (accessiblePrefix_eq_accessiblePrefixScan accessiblePrefixScan getElem?_mappings) in
private theorem accessiblePrefix_min {sp : AddressSpace} {b : BackingStore} {access a n m}
    (le : m ≤ n) : sp.accessiblePrefix b access a m = min m (sp.accessiblePrefix b access a n) := by
  rw [accessiblePrefix_eq_accessiblePrefixScan, accessiblePrefix_eq_accessiblePrefixScan]
  let advance (endAt : Nat) (last : Nat) (e : Nat × AddressSpace.Mapping) :=
    if e.1 * BackingStore.pageSize ≤ last && last < e.1 * BackingStore.pageSize + BackingStore.pageSize &&
        e.2.kernelAllows access && e.2.backing.any b.allocated then
      min endAt (e.1 * BackingStore.pageSize + BackingStore.pageSize) else last
  have scan (es : List (Nat × AddressSpace.Mapping)) (v : Nat) :
      es.foldl (advance (a+m)) (min (a+m) v) = min (a+m) (es.foldl (advance (a+n)) v) := by
    induction es generalizing v with
    | nil => rfl
    | cons e es ih =>
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      simp only [advance,Bool.and_eq_true,decide_eq_true_eq]
      grind only [Nat.min_def]
  have done := scan sp.mappings.toList a
  rw [Nat.min_eq_right (Nat.le_add_right ..)] at done
  change sp.mappings.toList.foldl (advance (a+m)) a - a =
      min m (sp.mappings.toList.foldl (advance (a+n)) a - a)
  rw [done]; omega

private theorem accessOk_prefix {k : KernelData} {access a n m} (le : m ≤ n)
    (h : AccessOk k access a n) : AccessOk k access a m := by
  intro t ht
  obtain ⟨past,grow⟩ := h t ht
  cases hs : k.space? t.space with
  | none => exact ⟨by simp [KernelData.pastEndStop?,hs],fun _ eq => by contradiction⟩
  | some sp =>
    have same := accessiblePrefix_min (sp := sp) (b := k.backing) (a := a) (access := access) le
    by_cases reaches : m ≤ sp.accessiblePrefix k.backing access a n
    · have full := same.trans (Nat.min_eq_left reaches)
      exact ⟨by simp [KernelData.pastEndStop?,hs,full,guard],fun sp' eq => by
        cases eq; exact Or.inl full⟩
    · have short := same.trans (Nat.min_eq_right (by omega))
      have lt : sp.accessiblePrefix k.backing access a n < m := by omega
      have lt' : sp.accessiblePrefix k.backing access a n < n := by omega
      refine ⟨?_,?_⟩
      · simpa only [KernelData.pastEndStop?,hs,Option.bind_eq_bind,Option.bind_some,short,lt,lt'] using past
      · intro sp' eq
        cases eq
        obtain full | stopped := grow sp hs
        · omega
        · right
          simpa only [StackGrowth.accessOutcome,hs,short,lt,lt',↓reduceIte] using stopped

private theorem read_file_refusal_run (k : KernelData) (args : RawArguments) (cpu : CpuInfo)
    {table : FileTable} (c : FileContext k table) (space : AddressSpace)
    (tableFound : k.currentFileTable? = some table)
    (spaceFound : k.currentSpace? = some space)
    (descriptor : c.descriptor = (args.arg1.setWidth 32).toNat)
    (readable : OpenFile.Readable c.openFile)
    (notDevice : c.metadata.kind.specialDevice? = none)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (refused : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = false ∨
      ¬ TransferRangeValid c.openFile.offset args.arg3.toNat ∨ c.metadata.kind = .directory) :
    ∃ value, (value = Errno.EFAULT.result ∨ value = Errno.EINVAL.result ∨
        value = Errno.EISDIR.result) ∧ ∀ answers,
      (Read.execute (Read.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
        .ok (.returns value, ⟨k, answers, [], some [], cpu⟩) := by
  have desc (answers : List Answer) := descriptorContext_run k table c.descriptor c.entry c.openFile
    (⟨k, answers, [], some [], cpu⟩ : Context) c.descriptorPresent c.openFilePresent
  have file : fileContext? k c.toDescriptorContext = some c := by
    unfold fileContext?
    split
    · rename_i file' target
      rw [c.targetIsFile] at target
      cases target
      split
      · rename_i metadata found
        rw [c.metadataPresent] at found
        cases found
        rfl
      · rename_i found
        rw [c.metadataPresent] at found
        cases found
    all_goals
      rename_i impossible
      rw [c.targetIsFile] at impossible
      cases impossible
  have readableEq : c.openFile.readable? = some ⟨readable⟩ := by
    simp [OpenFile.readable?, readable]
  have notDevice' : c.metadata.kind.specialDevice?.isSome = false := by
    rw [notDevice]
    rfl
  cases range : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat with
  | false =>
    refine ⟨_, Or.inl rfl, fun answers => ?_⟩
    simp only [Read.execute, Read.Arguments.decode, getFileTable, getAddressSpace,
      StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure,
      spaceFound, ← descriptor, desc answers]
    simp only [checkRead, readableEq, transferSupport, c.targetIsFile, OpenTarget.properties,
      range, Bool.false_eq_true, dite_false, pure_bind, StateT.run_pure]
    rfl
  | true =>
    cases bounds : transferRange? c.openFile.offset args.arg3.toNat with
    | none =>
      refine ⟨_, Or.inr (Or.inl rfl), fun answers => ?_⟩
      simp only [Read.execute, Read.Arguments.decode, getFileTable, getAddressSpace,
        StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure,
        spaceFound, ← descriptor, desc answers]
      simp only [checkRead, readableEq, transferSupport, c.targetIsFile, OpenTarget.properties,
        range, dite_true, pure_bind]
      unfold FileOperations.read
      split <;> rename_i target <;> rw [c.targetIsFile] at target <;> try (cases target; done)
      cases target
      unfold Read.executeFile
      simp only [file, gapOnDeviceNodeOrDevtmpfsFile, notDevice', notDevtmpfs, Bool.false_eq_true,
        ↓reduceIte, pure_bind, readableEq]
      rw [bounds]
      rfl
    | some valid =>
      have dir : c.metadata.kind = .directory := by
        rcases refused with r | r | r
        · rw [range] at r; cases r
        · exact absurd valid.down r
        · exact r
      refine ⟨_, Or.inr (Or.inr rfl), fun answers => ?_⟩
      simp only [Read.execute, Read.Arguments.decode, getFileTable, getAddressSpace,
        StateT.run_bind, StateT.run_get, pure_bind, tableFound, StateT.run_pure,
        spaceFound, ← descriptor, desc answers]
      simp only [checkRead, readableEq, transferSupport, c.targetIsFile, OpenTarget.properties,
        range, dite_true, pure_bind]
      unfold FileOperations.read
      split <;> rename_i target <;> rw [c.targetIsFile] at target <;> try (cases target; done)
      cases target
      unfold Read.executeFile
      simp only [file, gapOnDeviceNodeOrDevtmpfsFile, notDevice', notDevtmpfs, Bool.false_eq_true,
        ↓reduceIte, pure_bind, readableEq]
      rw [bounds]
      simp only [gapOnDirectTransfer, dir]
      rfl

private theorem read_file_every (code : X86.UserProcess.CodeMap) (k : KernelData) (a : RawArguments)
    (ready : ReadFileReady code k a) (allocated : ReadPrefixAllocated k a.arg2.toNat a.arg3.toNat) :
    (∀ answers, (∃ err, Syscalls.execute k Read.number a answers profileCpu = .error (.input err)) ∨
      ∃ value dst, (ReadOutcome k a value dst ∨ ReadFileOutcome k a value dst) ∧
        ReadEffects code k a dst ∧
        Syscalls.execute k Read.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩) ∧
    ∃ answers value dst,
      Syscalls.execute k Read.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩ := by
  obtain ⟨table,tableFound,files⟩ := ready.table
  obtain ⟨sp,spaceFound,nofile,codeSafe⟩ := ready.space
  have present : k.currentTask?.isSome = true := by
    cases ht : k.currentTask? with
    | none => simp [KernelData.currentSpace?,ht] at spaceFound
    | some _ => rfl
  have refl_ : ReadEffects code k a k := ⟨⟨rfl,rfl,rfl,.of_backing rfl⟩,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  have unchanged (v : BitVec 64) (o : ReadOutcome k a v k ∨ ReadFileOutcome k a v k)
      (run : ∀ answers, (Read.execute (Read.Arguments.decode a)).run ⟨k,answers,[],some [],profileCpu⟩ =
        .ok (.returns v,⟨k,answers,[],some [],profileCpu⟩)) :
      (∀ answers, (∃ err, Syscalls.execute k Read.number a answers profileCpu = .error (.input err)) ∨
        ∃ value dst, (ReadOutcome k a value dst ∨ ReadFileOutcome k a value dst) ∧
          ReadEffects code k a dst ∧
          Syscalls.execute k Read.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩) ∧
      ∃ answers value dst,
        Syscalls.execute k Read.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩ := by
    have exec (answers : List Answer) : Syscalls.execute k Read.number a answers profileCpu =
        (if answers = [] then .ok ⟨.returns v,k,[]⟩ else .error (.input .extra)) :=
      runOutcome_release_rest _ _ _ _ _ _ (growingStacks_run_ok _ ⟨k,answers,[],none,profileCpu⟩ _ _ (run answers))
        ready.kvm.allKvmReferenced present
    refine ⟨fun answers => ?_,⟨[],v,k,by rw [exec,ite_eq_left rfl]⟩⟩
    by_cases e : answers = []
    · exact .inr ⟨v,k,o,refl_,by rw [exec,ite_eq_left e]⟩
    · exact .inl ⟨.extra,by rw [exec,ite_eq_right e]⟩
  by_cases hr : ReadableDescriptor k a
  rotate_left
  · have open_ : ∀ entry, table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry →
        ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.readable? = none := by
      intro entry entryFound
      obtain ⟨file, openFound, -⟩ := files entry entryFound
      refine ⟨file, openFound, ?_⟩
      cases hr' : file.readable? with
      | none => rfl
      | some _ => exact absurd ⟨table, entry, file, tableFound, entryFound, openFound,
          by rw [hr']; rfl⟩ hr
    exact unchanged _ (.inl (.badf hr))
      (fun answers => read_execute_run_badf k a answers table sp tableFound spaceFound open_)
  obtain ⟨table', entry, file, tableFound', entryFound, openFound, readable⟩ := hr
  obtain rfl : table = table' := Option.some.inj (tableFound.symm.trans tableFound')
  obtain ⟨file', openFound', ok⟩ := files entry entryFound
  obtain rfl : file = file' := Option.some.inj (openFound.symm.trans openFound')
  obtain ⟨fid,md,isFile,metadataFound,kind⟩ := ok readable
  obtain ⟨r,access⟩ := Option.isSome_iff_exists.mp readable
  let d : DescriptorContext k table := ⟨_,entry,file,entryFound,openFound⟩
  let fc : FileContext k table :=
    { d with file := fid, metadata := md, targetIsFile := isFile, metadataPresent := metadataFound }
  have notDevice : md.kind.specialDevice? = none := by
    rcases kind with dir | ⟨reg,_⟩
    · rw [dir]; rfl
    · rw [reg]; rfl
  have notDevtmpfs : reachesDevtmpfsFile md = false := by
    rcases kind with dir | ⟨_,notDev,_⟩
    · unfold reachesDevtmpfsFile
      rw [dir]
      cases md.fileSystemType.any (·.properties.modelsOnlyDeviceNodes) <;> rfl
    · exact notDev
  have refusal (refused : AddressSpace.isUserRange a.arg2.toNat a.arg3.toNat = false ∨
      ¬ TransferRangeValid file.offset a.arg3.toNat ∨ md.kind = .directory) :
      (∀ answers, (∃ err, Syscalls.execute k Read.number a answers profileCpu = .error (.input err)) ∨
        ∃ value dst, (ReadOutcome k a value dst ∨ ReadFileOutcome k a value dst) ∧
          ReadEffects code k a dst ∧
          Syscalls.execute k Read.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩) ∧
      ∃ answers value dst,
        Syscalls.execute k Read.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩ := by
    obtain ⟨v,errno,run⟩ := read_file_refusal_run k a profileCpu fc sp tableFound spaceFound rfl r.down
      notDevice notDevtmpfs refused
    exact unchanged v (.inr (.refused tableFound entryFound openFound isFile readable errno)) run
  cases range : AddressSpace.isUserRange a.arg2.toNat a.arg3.toNat with
  | false => exact refusal (.inl range)
  | true =>
    by_cases valid : TransferRangeValid file.offset a.arg3.toNat
    rotate_left
    · exact refusal (.inr (.inl valid))
    rcases kind with dir | ⟨reg,notDev,direct,size,pages,contents,sep⟩
    · exact refusal (.inr (.inr dir))
    let c : Read.FileTarget.Context k table :=
      { fc with space := sp, buffer := a.arg2.toNat, request := a.arg3.toNat, readable := r.down,
                rangeValid := valid }
    have reg' : c.toTransfer.kind = .regular := reg
    have contents' : k.fileSystem.contents.get? c.toTransfer.file = some (.known size pages) := contents
    let regular : ReadRegularContext k c.toTransfer := ⟨size,pages,reg',contents',_,rfl⟩
    have separate : regular.destinationFollowsSource = false :=
      sep sp spaceFound ⟨regular.size,regular.pages,rfl,regular.contentsPresent,_,rfl⟩
    have acc : AccessOk k .write c.buffer
        (transferBound c.request (regular.size - c.openFile.offset) c.request) :=
      accessOk_prefix (Nat.min_le_left _ _) (ready.buffer range)
    have notArmed : isArmed c.openFile = false := by rw [isArmed, c.targetIsFile]
    have len (r' : ReadRegularContext k c.toTransfer) (n : Nat) (hn : n ≤ r'.bound) :
        (readTransferBytes k r' n).length ≤ a.arg3.toNat := by
      simp only [readTransferBytes, FileContents.read, Option.getD_some, List.length_map,
        List.length_range]
      have bounded : r'.bound ≤ c.request := by rw [r'.bound_eq]; exact Nat.min_le_left _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hn bounded)
    have effects {choice : Read.FileTarget.Choice k c} {value : BitVec 64} {next : KernelData}
        (finished : (Read.effect k (.file c) choice).run ⟨k,[],[],some [],profileCpu⟩ =
          .ok (value,⟨next,[],[],some [],profileCpu⟩)) : ReadEffects code k a next := by
      have shape := read_regular_effect_shape k c choice spaceFound nofile finished
      cases choice with
      | failedBeforeTransfer failure =>
        obtain ⟨rfl,_⟩ := shape
        exact refl_
      | transferred success =>
        obtain ⟨written,hw,rfl,_⟩ := shape
        exact readEffects_setOpenFileOffset
          (read_write_effects spaceFound codeSafe range (len _ _ success.count.bounded) hw) _
          c.openFilePresent notArmed
      | stoppedDuringTransfer stopped =>
        obtain ⟨written,hw,rfl,_⟩ := shape
        have base := read_write_effects spaceFound codeSafe range (len _ _ stopped.copied.property) hw
        split
        · exact base
        · exact readEffects_setOpenFileOffset base _ c.openFilePresent notArmed
    refine ⟨fun answers => ?_,⟨_,_,_,read_regular_failure_reply k a c regular tableFound spaceFound
      rfl rfl rfl range notDev direct separate acc ready.kvm profileCpu⟩⟩
    rcases read_regular_every (cpu := profileCpu) k a answers c regular tableFound spaceFound rfl rfl rfl
        range notDev direct separate acc nofile allocated.writable ready.kvm with
      bad | ⟨choice,value,dst,rest,rfl,_,finished,exec⟩
    · exact .inl bad
    · exact .inr ⟨value,dst,.inr (.regular c regular tableFound spaceFound rfl rfl rfl choice finished),
        effects finished,exec⟩

private theorem empty_read_answer_run (k : KernelData) (a : RawArguments) (answers : List Answer)
    (h : EmptyReadReady k a) :
    ∃ value, ReadOutcome k a value k ∧ Syscalls.execute k Read.number a answers profileCpu =
      (if answers = [] then .ok ⟨.returns value,k,[]⟩ else .error (.input .extra)) := by
  obtain ⟨file, tty, term, selected, ttyFound, empty, mode, nonblock⟩ := h.selected
  obtain ⟨sp, hs⟩ := h.space
  have present : k.currentTask?.isSome = true := by
    cases ht : k.currentTask? with
    | none => simp [KernelData.currentSpace?, ht] at hs
    | some _ => rfl
  have finish (value : BitVec 64) (out : ReadOutcome k a value k)
      (run : (Read.execute (Read.Arguments.decode a)).run ⟨k,answers,[],some [],profileCpu⟩ =
        .ok (.returns value,⟨k,answers,[],some [],profileCpu⟩)) :
      ∃ v, ReadOutcome k a v k ∧ Syscalls.execute k Read.number a answers profileCpu =
        (if answers = [] then .ok ⟨.returns v,k,[]⟩ else .error (.input .extra)) :=
    ⟨_,out,runOutcome_release_rest _ _ _ _ _ _ (growingStacks_run_ok _ ⟨k,answers,[],none,profileCpu⟩ _ _ run) h.kvm present⟩
  cases range : AddressSpace.isUserRange a.arg2.toNat a.arg3.toNat with
  | false =>
    apply finish _ (.ttyOutside selected ttyFound range)
    obtain ⟨tb, ent, tableFound, entFound, opened, isTty, readable⟩ := selected
    exact read_execute_run_outside k a answers tb ent file sp tty tableFound entFound opened isTty readable hs range
  | true =>
    exact finish _ (.ttyAgain selected ttyFound h.positive empty nonblock range)
      (read_execute_run_again selected ttyFound hs range h.positive empty mode nonblock answers)

private theorem read_reply_every (code : X86.UserProcess.CodeMap) (k : KernelData) (a : RawArguments)
    (ready : ReadSyscallReady code k a)
    (allocated : ReadPrefixAllocated k a.arg2.toNat a.arg3.toNat) :
    (∀ answers, (∃ err, Syscalls.execute k Read.number a answers profileCpu = .error (.input err)) ∨
      ∃ value dst, (ReadOutcome k a value dst ∨ ReadFileOutcome k a value dst) ∧
        ReadEffects code k a dst ∧
        Syscalls.execute k Read.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩) ∧
    ∃ answers value dst,
      Syscalls.execute k Read.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩ := by
  have cases : (ReadCallReady code k a ∨ ZeroReadReady k a) ∨ EmptyReadReady k a ∨ ReadFileReady code k a := by
    rcases ready with r | (z | e) | f
    · exact .inl (.inl r)
    · exact .inl (.inr z)
    · exact .inr (.inl e)
    · exact .inr (.inr f)
  rcases cases with tz | e | file
  · refine ⟨fun answers => ?_,?_⟩
    · obtain ⟨val,dst,h,exec⟩ := read_answer_run k a answers profileCpu (tz.imp_left And.left) allocated
      by_cases e : answers = []
      · rw [ite_eq_left e] at exec
        exact .inr ⟨val,dst,.inl h,read_effects tz h,exec⟩
      · rw [ite_eq_right e] at exec
        exact .inl ⟨_,exec⟩
    · obtain ⟨val,dst,_,exec⟩ := read_answer_run k a [] profileCpu (tz.imp_left And.left) allocated
      exact ⟨[],val,dst,by rw [exec,ite_eq_left rfl]⟩
  · refine ⟨fun answers => ?_, ?_⟩
    · obtain ⟨val, out, exec⟩ := empty_read_answer_run k a answers e
      by_cases nil : answers = []
      · exact .inr ⟨val, k, .inl out, ⟨⟨rfl,rfl,rfl,.of_backing rfl⟩,rfl,rfl,rfl,fun _ _ _ => rfl⟩,
          exec.trans (ite_eq_left nil)⟩
      · exact .inl ⟨_,exec.trans (ite_eq_right nil)⟩
    · obtain ⟨val, _, exec⟩ := empty_read_answer_run k a [] e
      exact ⟨[], val, k, by simpa only [ite_true] using exec⟩
  · exact read_file_every code k a file allocated

open Read.Generated.Fn.read in
@[vm_spec "read"]
theorem read_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "read" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (_linked : readEnv.Linked π img.code) (holds : readEnv.HoldsCalls img π) :
    SatisfiesCalls img "read" (readSpec img.code) := by
  have hf : img.func "read" = some (ir π) := Image.func_of_entry entry
  obtain ⟨⟨cp,ret,_⟩,cap,bounded⟩ := holds
  let N := 10 + (1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 + (3 + cap + 0))
  refine fun _ => ⟨N,?_⟩
  rintro ⟨_,_⟩ v m _ ⟨rfl,rfl,w,ready,bufStack,bufFs,allocated⟩ stack
  let start : Thread KernelData := ⟨"read",0,0,⟨v,b0 π,m⟩,stack⟩
  have enter : Thread.enterFn img "read" v m stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start,enter,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let link := π.pc code 10
  let a := readArguments v
  let P := fun k => ReadSyscallReady img.code k a ∧
    ReadPrefixAllocated k a.arg2.toNat a.arg3.toNat ∧ Memory.space k = Memory.space m
  let O := fun k val dst => (ReadOutcome k a val dst ∨ ReadFileOutcome k a val dst) ∧
    ReadEffects img.code k a dst ∧ Memory.space k = Memory.space m
  let c := ioCpCall v m link 0 a P O
  obtain ⟨saved,frame,cs,args,pushed,word,retSlot,w24,w32⟩ := ioCp_frame w link 0 a P O rfl ⟨rfl,rfl,rfl⟩
  have nr : c.number = Syscalls.Files.Read.number := by
    change (0 : BitVec 64) &&& 0xffffffff = Syscalls.Files.Read.number
    decide +kernel
  change KeptApart m c.mem [wrapperFrame v writeDepth] at frame
  have placedLow := w.codeLow _ (placed.instr_bytes (j := 10) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))
  have memCur : c.mem.current = some tid := by obtain ⟨_,eq⟩ := frame.1; rw [eq]; exact taskEntry.current
  have memAlone : TaskAlone c.mem tid := by obtain ⟨_,eq⟩ := frame.1; rw [eq]; exact taskEntry.alone
  let ptr := v[4].get 64
  have frameLow : (ptr - 32).toNat + 32 ≤ Memory.userLimit := w.frame.1.1
  have at0 := frame_offset frameLow 0 (by decide)
  change (ptr - 0).toNat = (ptr - 32).toNat + 32 at at0
  rw [show ptr - 0 = ptr from BitVec.sub_zero ptr] at at0
  have retLow : (ptr).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have stackLow : (ptr - 32).toNat + 40 ≤ Memory.userLimit := by omega
  change Apart m a.arg2 a.arg3.toNat (ptr - 32) 40 at bufStack
  have cpLow : (ptr - 32).toNat + 8 ≤ Memory.userLimit := by omega
  have cpApart : Apart m a.arg2 a.arg3.toNat (ptr-32) 8 :=
    bufStack.sub stackLow (Nat.le_refl _) (by omega)
  have retApart : Apart m a.arg2 a.arg3.toNat ptr 8 :=
    bufStack.sub stackLow (by omega) (by omega)
  have moved {k k' t} (hc : k.current = some t) (r : P k) (ph : PhaseChanged k k' t) : P k' := by
    have ⟨sp,bk⟩ := PhaseChanged.memory ph hc
    refine ⟨?_,?_,(congrArg (fun z => z.getD {}) sp).trans r.2.2⟩
    · rcases r.1 with pos | (zero | e) | file
      · exact (read_ready_phase hc ph (.inl pos)).elim Or.inl (fun z => .inr (.inl (.inl z)))
      · exact (read_ready_phase hc ph (.inr zero)).elim Or.inl (fun z => .inr (.inl (.inl z)))
      · apply Or.inr ∘ Or.inl ∘ Or.inr
        obtain ⟨task, phase, ht, old, new, rfl⟩ := ph
        have ct : k.currentTask? = some task := by simp [KernelData.currentTask?,hc,ht]
        have ct' : (k.setTask t {task with phase}).currentTask? = some {task with phase} := by
          simp [KernelData.currentTask?,hc,task?_setTask]
        have table : (k.setTask t {task with phase}).currentFileTable? = k.currentFileTable? := by
          simp only [KernelData.currentFileTable?,ct,ct']; rfl
        obtain ⟨f,tty,term,⟨tb,ent,sel,look,opened,target,read⟩,present,empty,nb⟩ := e.selected
        obtain ⟨space,hs⟩ := e.space
        exact ⟨e.positive,⟨f,tty,term,⟨tb,ent,table.trans sel,look,opened,target,read⟩,
          present,empty,nb⟩,⟨space,sp.trans hs⟩,(allKvmReferenced_setTask k t task _ ht old new).trans e.kvm⟩
      · exact .inr (.inr (read_file_ready_phase hc ph file))
    · exact fun s hs store hn => r.2.1 s (sp.symm.trans hs) store (hn.trans (congrArg BackingStore.nextPage bk))
  have raw (k : KernelData) (r : P k) :
      (∀ answers, (∃ err, Syscalls.execute k c.number c.arguments answers profileCpu = .error (.input err)) ∨
        ∃ val dst, O k val dst ∧
          Syscalls.execute k c.number c.arguments answers profileCpu = .ok ⟨.returns val,dst,[]⟩) ∧
      ∃ answers val dst,
        Syscalls.execute k c.number c.arguments answers profileCpu = .ok ⟨.returns val,dst,[]⟩ := by
    rw [nr,args]
    obtain ⟨every,answers,val,dst,exec⟩ := read_reply_every img.code k a r.1 r.2.1
    refine ⟨fun answers => (every answers).imp_right ?_,answers,val,dst,exec⟩
    rintro ⟨val,dst,out,eff,exec⟩
    exact ⟨val,dst,⟨out,eff,r.2.2⟩,exec⟩
  have cpReady : SyscallCpOk img.code c := by
    constructor
    · exact ⟨ready _ frame,(allocated.memStore _ (0 : BitVec 64)).memStore _ link,frame.space⟩
    · obtain ⟨b,eq⟩ := frame.1
      change CallsReady c.mem; rw [eq]; exact w.ready.withBacking
    · rintro k file tim state deadline time found target due ⟨r,al,sp⟩
      have kept := readSyscallReadyKept img.code a k file tim state deadline time found target due ⟨r, al⟩
      exact ⟨kept.1, kept.2, sp⟩
    · intro k k' t hc r _ ph answers
      exact (raw k' (moved hc r ph)).1 answers
    · intro k k' t hc r _ ph
      obtain ⟨every,answers,val,dst,exec⟩ := raw k' (moved hc r ph)
      rcases every answers with ⟨err,bad⟩ | ⟨val',dst',out,exec'⟩
      · rw [exec] at bad; cases bad
      · exact ⟨answers,val',dst',out,exec'⟩
    · exact fun _ _ _ out => out.2.1.memory
    · exact fun _ _ _ out => out.2.1.processes
    · exact fun _ _ _ out => out.1.elim ReadOutcome.restart ReadFileOutcome.restart
    · exact fun _ _ _ out => Nat.le_of_eq out.2.1.armed
    · intro k val dst out
      rw [cs]
      exact out.2.1.load _ cpLow (Apart.of_space out.2.2 cpApart)
    · exact word
    · exact retSlot
    · rw [pushed]; simpa [link] using placedLow
  have kept (k val dst) (out : O k val dst) : dst.current = k.current ∧
      dst.currentSpace? = k.currentSpace? ∧ ∀ addr : BitVec 64,
      addr = v[4].get 64 ∨ addr = v[53].get 64 → memLoad dst addr 64 = memLoad k addr 64 := by
    refine ⟨out.2.1.memory.1,out.2.1.space,?_⟩
    rintro addr (rfl | rfl)
    · exact out.2.1.load _ retLow (Apart.of_space out.2.2 retApart)
    · exact out.2.1.load _ w.fs.1 (Apart.of_space out.2.2 bufFs)
  obtain ⟨j,u,hj,path,name,sameStack,transfer⟩ := before_transfer (F := ir π) start hf
  change j ≤ 10 at hj
  have block : start.blockStep img = .ofOption (Thread.enterFn img "__syscall_cp" c.args c.mem
      (.call "read" 1 (some ⟨64,link⟩) :: stack)) := by
    rw [Thread.blockStep_enter hf,b0_eval]; dsimp only
    rw [ite_eq_left w24,ite_eq_left w32]; rfl
  have hl (h : ExpiryLocalImage img) : ExpiryLocal img.code u.cursor.body :=
    (stepsN_expiredKernel h (h.enterFn enter) path 0 {} ⟨.monotonic,0⟩ default).2.1
  have handoff := fun o rs (post : (syscallCpSpec img.code).post c o rs) => io_reply_handoff w saved cs frame kept post
  have seg := syscallCpRet_tail_segment (L := L) (obs := obs) (acc := acc) (S := readSpec img.code) (ctx := (v,m))
    (name ▸ hf) (read_syscallRetTail _ π) cp ret bounded cpReady memCur memAlone hl
    (transfer.trans (by simpa only [name,sameStack] using block))
    (by rw [pushed]; simp [Frame.accepts]) (fun o rs post => (handoff o rs post).1)
    (fun o rs post out hret => by
      obtain ⟨t,s,d,val,dst,ht,hrs,hpre,answered,hout,returned,wrapped⟩ := (handoff o rs post).2 out hret
      rw [nr,args] at answered
      exact ⟨t,s,d,val,dst,ht,hrs,hpre,⟨link,syscallCp_pending_backing (code := img.code) post hrs⟩,answered,hout.1,returned,wrapped⟩)
    (fun rs out => by
      rintro k file opened state deadline time found target due
        ⟨t,s,d,val,dst,ht,hrs,hpre,backing,answered,hout,returned,result,rsp,regs,tag,after⟩
      exact ⟨t,s,d,val,dst,ht,hrs,hpre,backing,answered,hout,returned,result,rsp,regs,tag,
        CallsKeptApart.expiredKernel after file opened state deadline time found target due⟩)
  rw [sameStack] at seg
  exact (CallsInvariant.steps (fun h => h.enterFn enter) path seg).mono (by dsimp [N]; omega)

open LinuxUserProofs.Memory (accessiblePrefix_eq_accessiblePrefixScan accessiblePrefixScan getElem?_mappings)

private theorem accessOk_of_readable {k : KernelData} {p : BitVec 64} {n}
    (r : Readable k p n) : AccessOk k .read p.toNat n := by
  intro t ht
  cases hs : k.space? t.space with
  | none =>
    exact ⟨by simp [KernelData.pastEndStop?,hs],fun _ eq => by contradiction⟩
  | some sp =>
    have currentSpaceFound : k.currentSpace? = some sp := by simp [KernelData.currentSpace?,ht,hs]
    let reached := sp.accessiblePrefix k.backing .read p.toNat n
    by_cases lt : reached < n
    · obtain ⟨m,hm,allowed⟩ := r.2 reached lt
      have space : Memory.space k = sp := by simp only [Memory.space,currentSpaceFound,Option.getD_some]
      rw [space] at hm
      have backing : m.backing.isSome = true := by
        cases hb : m.backing with
        | none => simp [AddressSpace.Mapping.pagePermissions,hb,AddressSpace.Permissions.allows,
            LinuxUser.Machine.Platform.access] at allowed
        | some _ => rfl
      have noPast : k.pastEndMayBeMapped m = false := by
        obtain ⟨page,hpage⟩ := Option.isSome_iff_exists.mp backing
        simp [KernelData.pastEndMayBeMapped,AddressSpace.Mapping.pastEnd,hpage]
      have inMap : sp.mappings.contains ((p.toNat + reached)/BackingStore.pageSize) = true := by
        rw [Std.TreeMap.contains_eq_isSome_getElem?,getElem?_mappings]
        change (sp.mappingAt? (p.toNat + reached)).isSome = true
        rw [hm]; rfl
      dsimp only [reached] at hm inMap lt
      refine ⟨?_,fun sp' eq => ?_⟩
      · simp only [KernelData.pastEndStop?,hs,Option.bind_eq_bind,Option.bind_some,lt,guard,↓reduceIte,
          hm,noPast,Bool.and_false,Bool.false_eq_true,Option.pure_def]
        rfl
      · cases eq
        right
        intro start count perms kind grew
        simp only [StackGrowth.accessOutcome,StackGrowth.outcome,hs,lt,↓reduceIte,inMap] at grew
        cases grew
    · refine ⟨by simp only [KernelData.pastEndStop?,hs,Option.bind_eq_bind,Option.bind_some,guard,show ¬sp.accessiblePrefix k.backing .read p.toNat n < n from lt,↓reduceIte,failure,Option.bind_none],fun sp' eq => ?_⟩
      cases eq
      right
      intro start count perms kind grew
      change ¬sp.accessiblePrefix k.backing .read p.toNat n < n at lt
      simp only [StackGrowth.accessOutcome,hs,lt,↓reduceIte] at grew
      cases grew

private theorem memLoad_word_bytes (k : KernelData) (p : BitVec 64) :
    (memLoad k p 64).toNat = littleEndian ((List.range 8).map fun i => memByte k (p + BitVec.ofNat 64 i)) := by
  let byte := fun i => memByte k (p + BitVec.ofNat 64 i)
  have eq := LinuxUserProofs.Memory.byte_assembly byte 0 8 (by decide)
  have bound := LinuxUserProofs.Memory.byte_sum_bound byte 0 8
  simp only [Nat.zero_add] at eq bound
  change ((List.range 8).foldl _ (0 : BitVec 64)).toNat = _
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rfl

private theorem decodeIovec_readBytes {k : KernelData} {sp : AddressSpace} {p : BitVec 64} {bs}
    (currentSpaceFound : k.currentSpace? = some sp) (low : p.toNat + 16 ≤ Memory.userLimit)
    (copied : sp.readBytes k.backing p.toNat 16 = some bs) :
    decodeIovec bs = ⟨(memLoad k p 64).toNat,(memLoad k (p+8) 64).toNat⟩ := by
  have full : sp.accessiblePrefix k.backing .read p.toNat 16 = 16 := by
    by_cases notFull : sp.accessiblePrefix k.backing .read p.toNat 16 = 16
    · exact notFull
    simp [AddressSpace.readBytes,notFull,guard,failure] at copied
  have raw : (List.range 16).map (fun i => sp.readByte k.backing (p.toNat+i)) = bs := by
    simpa [AddressSpace.readBytes,full,guard] using copied
  have pull (base : BitVec 64) (i : Nat) (lo : base.toNat + i < 2^47) :
      memByte k (base+BitVec.ofNat 64 i) = sp.readByte k.backing (base.toNat+i) := by
    have eq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    simp only [memByte,Memory.physicalRead_of_lt _ _ (eq ▸ lo),Option.getD_some,
      LinuxUser.Machine.Platform.readByte,currentSpaceFound,eq]
  have cap : p.toNat + 16 ≤ 2^47 := low
  have add8 : (p+8).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add]; change (p.toNat+8) % 2^64 = p.toNat+8; omega
  have wordAt (base : BitVec 64) (bound : base.toNat+8 ≤ 2^47) :
      (memLoad k base 64).toNat = littleEndian ((List.range 8).map fun i => sp.readByte k.backing (base.toNat+i)) := by
    rw [memLoad_word_bytes]
    congr 1
    exact List.map_congr_left fun i hi => pull base i (by have := List.mem_range.mp hi; omega)
  rw [← raw,wordAt p (by omega), wordAt (p+8) (by omega),add8]
  let b := fun i => sp.readByte k.backing (p.toNat+i)
  have second : (List.range 8).map (fun i => sp.readByte k.backing (p.toNat+8+i)) =
      (List.range 8).map (fun i => b (8+i)) := by
    apply List.map_congr_left; intro i _; simp only [b,Nat.add_assoc]
  rw [second]
  change decodeIovec ((List.range 16).map b) = ⟨littleEndian ((List.range 8).map b),
    littleEndian ((List.range 8).map (fun i => b (8+i)))⟩
  rfl


variable {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

private theorem read_iovec_at {k : KernelData} {sp : AddressSpace} {p : BitVec 64} {iov}
    (h : IovecsAt k p iov) (currentSpaceFound : k.currentSpace? = some sp) (i : Nat) (hi : i < iov.length) :
    let addr := BitVec.ofNat 64 (p.toNat+16*i)
    IovecEntryAccessOk k (p.toNat + 16 * i) ∧
      ∀ bs, sp.readBytes k.backing addr.toNat 16 = some bs →
      decodeIovec bs = iov[i] := by
  dsimp only
  have cap : p.toNat+16*iov.length ≤ 2^47 := h.1.1
  have off : (BitVec.ofNat 64 (p.toNat+16*i)).toNat = p.toNat+16*i := by
    simp only [BitVec.toNat_ofNat]; omega
  have word := h.2 i hi
  have lo := h.1.sub (b := BitVec.ofNat 64 (p.toNat+16*i)) (k := 16) (by omega) (by omega)
  have lengthAddress :
      (BitVec.ofNat 64 (p.toNat + 16 * i + Iovec.lengthOffset)).toNat =
        p.toNat + 16 * i + Iovec.lengthOffset := by
    simp only [BitVec.toNat_ofNat, Iovec.lengthOffset]
    omega
  have lengthRead := h.1.sub
    (b := BitVec.ofNat 64 (p.toNat + 16 * i + Iovec.lengthOffset)) (k := wordSize)
    (by rw [lengthAddress]; simp only [Iovec.lengthOffset]; omega)
    (by rw [lengthAddress]; simp only [Iovec.lengthOffset, wordSize]; omega)
  refine ⟨⟨accessOk_of_readable lo, ?_⟩, fun bs read => ?_⟩
  · simpa only [lengthAddress] using accessOk_of_readable lengthRead
  rw [decodeIovec_readBytes currentSpaceFound lo.1 read]
  have ptr : BitVec.ofNat 64 (p.toNat+16*i) = p+BitVec.ofNat 64 (16*i) := by simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have next : BitVec.ofNat 64 (p.toNat+16*i) + 8 = p+BitVec.ofNat 64 (16*i+8) := by
    rw [ptr,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  rw [next,ptr,word.1,word.2]

private theorem copy_checked {k : KernelData} {sp : AddressSpace} {p : BitVec 64} {iov}
    (h : IovecsAt k p iov) (currentSpaceFound : k.currentSpace? = some sp)
    (done todo : List Iovec) (all : done.reverse ++ todo = iov) (answers : List Answer) :
    (∃ err, NotGrowth err ∧ (copyIovecs.loop p.toNat todo.length done).run
      ⟨k,answers,[],growths,cpu⟩ = .error (.input err)) ∨
    ∃ result rest, (∀ raw, result = Except.ok raw → raw = iov) ∧
      (∀ e, result = Except.error e → Errno.restartCode? e.result = none) ∧
      (copyIovecs.loop p.toNat todo.length done).run ⟨k,answers,[],growths,cpu⟩ =
        .ok (result,⟨k,rest,[],growths,cpu⟩) := by
  induction todo generalizing done answers with
  | nil => exact .inr ⟨.ok done.reverse,answers,(fun _ eq => by cases eq; simpa using all),
      (fun _ eq => nomatch eq),rfl⟩
  | cons b bs ih =>
    have len := congrArg List.length all
    simp only [List.length_append,List.length_reverse,List.length_cons] at len
    have lt : done.length < iov.length := by omega
    obtain ⟨access,decode⟩ := read_iovec_at h currentSpaceFound done.length lt
    have elem : iov[done.length] = b := by
      subst iov
      rw [List.getElem_append_right (by simp)]
      simp
    have okBind : ∀ {α β : Type} (v : α) (f : α → Except Stop β), (Except.ok v >>= f) = f v := fun _ _ => rfl
    have errBind : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β), (Except.error e >>= f) = .error e := fun _ _ => rfl
    have checked := copyIovecs_loop_run (growths := growths) (cpu := cpu) k sp p.toNat bs.length
      done answers currentSpaceFound access
    dsimp only at checked
    by_cases lengthReadable : (sp.readBytes k.backing
        (p.toNat + 16 * done.length + Iovec.lengthOffset) wordSize).isSome = true
    rotate_left
    · exact .inr ⟨.error .EFAULT, answers, (fun _ eq => nomatch eq),
        (fun _ eq => by cases eq; decide), by rwa [ite_eq_right lengthReadable] at checked⟩
    rw [ite_eq_left lengthReadable] at checked
    rcases readUserBytes_answers (growths := growths) (cpu := cpu) k sp _ 16 answers
        currentSpaceFound access.1 with ⟨err,refused,rejected⟩ | ⟨left,_,failed⟩ | ⟨left,bytes,(⟨_,_,someBytes⟩ | ⟨impossible,_⟩),succeeded⟩
    · exact .inl ⟨err,(by rcases refused with rfl | rfl <;> exact fun _ _ _ _ => nofun),by
        simp only [List.length_cons, checked, Iovec.size, StateT.run_bind, rejected, errBind]⟩
    · exact .inr ⟨.error .EFAULT,left,(fun _ eq => nomatch eq),(fun _ eq => by cases eq; decide),by
        simp only [List.length_cons, checked, Iovec.size, StateT.run_bind, failed, okBind]; rfl⟩
    · have same := (decode bytes someBytes).trans elem
      simp only [List.length_cons, checked, Iovec.size, StateT.run_bind, succeeded, okBind, same]
      split
      · exact .inr ⟨.error .EINVAL,left,(fun _ eq => nomatch eq),(fun _ eq => by cases eq; decide),rfl⟩
      · exact ih (b::done) (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using all) left
    · cases impossible

private inductive Clamped : List Iovec → Nat → List Iovec → Prop where
  | nil (left) : Clamped [] left []
  | cons {b rest left tail} (low : b.address + min left b.length ≤ 2^64) (more : Clamped rest (left-min left b.length) tail) :
      Clamped (b::rest) left (⟨b.address,min left b.length⟩::tail)

private theorem clamp_loop (f : List Iovec → Nat → List Iovec → Except Errno ImportedIovecs)
    (empty : ∀ total rev, f [] total rev = .ok ⟨rev.reverse,total⟩)
    (step : ∀ b bs total rev, f (b::bs) total rev =
      (do unless AddressSpace.isUserRange b.address b.length do throw Errno.EFAULT
          let n := min b.length (maxRwCount-total)
          f bs (total+n) (⟨b.address,n⟩::rev)))
    {bs total rev v} (h : f bs total rev = .ok v) (bounded : total ≤ maxRwCount) :
    ∃ tail, v.buffers = rev.reverse ++ tail ∧ Clamped bs (maxRwCount-total) tail ∧ v.request ≤ maxRwCount := by
  induction bs generalizing total rev with
  | nil => rw [empty] at h; cases h; exact ⟨[],by simp,.nil _,bounded⟩
  | cons b bs ih =>
    rw [step] at h
    cases cond : AddressSpace.isUserRange b.address b.length with
    | false => simp only [cond] at h; cases h
    | true =>
      simp only [cond] at h
      obtain ⟨tail,he,hc,lim⟩ := ih h (by omega)
      have cap : AddressSpace.userAddressLimit ≤ 2^64 := by decide
      have bounds : b.address ≤ AddressSpace.userAddressLimit ∧ b.length ≤ AddressSpace.userAddressLimit - b.address := by
        simpa only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] using cond
      refine ⟨_,?_,.cons (by omega) (by simpa only [Nat.sub_sub,Nat.min_comm] using hc),lim⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,Nat.min_comm] using he

private theorem clamp_loop_error (f : List Iovec → Nat → List Iovec → Except Errno ImportedIovecs)
    (empty : ∀ total rev, f [] total rev = .ok ⟨rev.reverse,total⟩)
    (step : ∀ b bs total rev, f (b::bs) total rev =
      (do unless AddressSpace.isUserRange b.address b.length do throw Errno.EFAULT
          let n := min b.length (maxRwCount-total)
          f bs (total+n) (⟨b.address,n⟩::rev)))
    {bs total rev e} (h : f bs total rev = .error e) : e = Errno.EFAULT := by
  induction bs generalizing total rev with
  | nil => rw [empty] at h; cases h
  | cons b bs ih =>
    rw [step] at h
    cases cond : AddressSpace.isUserRange b.address b.length with
    | false => simp only [cond] at h; cases h; rfl
    | true => simp only [cond] at h; exact ih h

private theorem import_error_restart {bs e} (h : importIovecs bs = .error e) :
    Errno.restartCode? e.result = none := by
  suffices e = Errno.EFAULT by subst this; decide
  cases bs with
  | nil => cases h
  | cons b bs =>
    cases bs with
    | nil =>
      simp only [importIovecs] at h
      by_cases valid : AddressSpace.isUserRange b.address (min b.length maxRwCount) = true
      · simp only [valid] at h; cases h
      · have no := Bool.eq_false_iff.mpr valid
        simp only [no] at h; cases h; rfl
    | cons b' bs =>
      simp only [importIovecs] at h
      exact clamp_loop_error _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) h

private theorem import_clamped {bs v} (h : importIovecs bs = .ok v) :
    Clamped bs maxRwCount v.buffers ∧ v.request ≤ maxRwCount := by
  cases bs with
  | nil => cases h; exact ⟨.nil _,by decide⟩
  | cons b bs =>
    cases bs with
    | nil =>
      simp only [importIovecs] at h
      by_cases valid : AddressSpace.isUserRange b.address (min b.length maxRwCount) = true
      · simp only [valid] at h
        cases h
        have cap : AddressSpace.userAddressLimit ≤ 2^64 := by decide
        have bounds : b.address ≤ AddressSpace.userAddressLimit ∧ min b.length maxRwCount ≤ AddressSpace.userAddressLimit - b.address := by
          simpa only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] using valid
        exact ⟨by simpa only [Nat.min_comm] using Clamped.cons (b := b) (left := maxRwCount) (by omega) (Clamped.nil (maxRwCount-min maxRwCount b.length)),
          Nat.min_le_right ..⟩
      · have no := Bool.eq_false_iff.mpr valid
        simp only [no] at h; cases h
    | cons b' bs =>
      simp only [importIovecs] at h
      obtain ⟨tail,he,hc,lim⟩ := clamp_loop _ (fun _ _ => rfl)
        (fun _ _ _ _ => rfl) h (Nat.zero_le _)
      simp only [List.reverse_nil,List.nil_append,Nat.sub_zero] at he hc
      exact ⟨he.symm ▸ hc,lim⟩


private theorem Clamped.buffers {k a iov bound imported n} (clamp : Clamped iov bound imported)
    (ok : IovecsAccessOk k a iov bound) (le : n ≤ bound) : IovecsAccessOk k a imported n := by
  induction clamp generalizing n with
  | nil => trivial
  | @cons b rest left tail _ more ih =>
    refine ⟨accessOk_prefix (by dsimp only; omega) ok.1, ih ok.2 (by dsimp only; omega)⟩

private theorem Clamped.source {iov budget imported b} (clamp : Clamped iov budget imported) (hb : b ∈ imported) :
    ∃ orig ∈ iov, orig.address = b.address ∧ b.length ≤ orig.length ∧ b.address+b.length ≤ 2^64 := by
  induction clamp with
  | nil => contradiction
  | @cons head rest left tail low _ ih =>
    rcases List.mem_cons.mp hb with rfl | ht
    · exact ⟨head,List.mem_cons_self,rfl,Nat.min_le_right ..,low⟩
    · obtain ⟨x,hx,eq,le⟩ := ih ht
      exact ⟨x,List.mem_cons_of_mem _ hx,eq,le⟩

private theorem vector_import_every {k : KernelData} {p : BitVec 64} {iov : List Iovec} {sp}
    (holds : IovecsAt k p iov) (currentSpaceFound : k.currentSpace? = some sp) (answers : List Answer) :
    (∃ err, NotGrowth err ∧ (importUserIovecs p iov.length).run ⟨k,answers,[],growths,cpu⟩ = .error (.input err)) ∨
    ∃ result rest, (∀ v, result = .imported v → importIovecs iov = .ok v ∧ v.request ≠ 0) ∧
      (∀ e, result = .failed e → Errno.restartCode? e.result = none) ∧
      (importUserIovecs p iov.length).run ⟨k,answers,[],growths,cpu⟩ = .ok (result,⟨k,rest,[],growths,cpu⟩) := by
  have okBind : ∀ {α β : Type} (v : α) (f : α → Except Stop β), (Except.ok v >>= f) = f v := fun _ _ => rfl
  have errBind : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β), (Except.error e >>= f) = .error e := fun _ _ => rfl
  by_cases big : maxIovCount < iov.length
  · right; exact ⟨.failed .EINVAL,answers,(fun _ e => nomatch e),(fun _ e => by cases e; decide),
      by simp only [importUserIovecs,big,↓reduceIte]; rfl⟩
  by_cases empty : iov.length = 0
  · right; exact ⟨.empty,answers,(fun _ e => nomatch e),(fun _ e => nomatch e),by simp only [importUserIovecs,empty,↓reduceIte]; rfl⟩
  rcases iovecAllocation_run (growths := growths) (cpu := cpu) iov.length k answers with
    ⟨_,rest,_,ran⟩ | ran
  · right
    refine ⟨.failed .ENOMEM,rest,(fun _ e => nomatch e),(fun _ e => by cases e; decide),?_⟩
    simp only [importUserIovecs,big,empty,↓reduceIte,StateT.run_bind,ran,okBind]; rfl
  have copy := copy_checked (growths := growths) (cpu := cpu) holds currentSpaceFound [] iov rfl answers
  by_cases inside : AddressSpace.isUserRange p.toNat (16*iov.length) = true
  · have copyEq : copyIovecs p.toNat iov.length = copyIovecs.loop p.toNat iov.length [] := by
      simp only [copyIovecs, Iovec.size, inside]; rfl
    rw [← copyEq] at copy
    rcases copy with ⟨err,ng,rejected⟩ | ⟨result,rest,decoded,copyRestart,copied⟩
    · exact .inl ⟨err,ng,by simp only [importUserIovecs,big,empty,↓reduceIte,StateT.run_bind,ran,okBind,rejected,errBind]⟩
    right
    simp only [importUserIovecs,big,empty,↓reduceIte,StateT.run_bind,ran,okBind,copied]
    cases result with
    | error e => exact ⟨.failed e,rest,(fun _ h => nomatch h),
        (fun _ h => by cases h; exact copyRestart e rfl),rfl⟩
    | ok raw =>
      have same := decoded raw rfl
      subst raw
      dsimp only
      cases himp : importIovecs iov with
      | error e => exact ⟨.failed e,rest,(fun _ h => nomatch h),
          (fun _ h => by cases h; exact import_error_restart himp),rfl⟩
      | ok v =>
        by_cases zero : v.request = 0
        · exact ⟨.empty,rest,(fun _ h => nomatch h),(fun _ h => nomatch h),
            by simp only [zero,↓reduceIte]; rfl⟩
        · exact ⟨.imported v,rest,(fun _ h => by cases h; exact ⟨rfl,zero⟩),(fun _ h => nomatch h),
            by simp only [zero,↓reduceIte]; rfl⟩

  · have outside : AddressSpace.isUserRange p.toNat (16*iov.length) = false := Bool.eq_false_iff.mpr inside
    exact .inr ⟨.failed .EFAULT,answers,(fun _ eq => nomatch eq),(fun _ e => by cases e; decide),by
      simp only [importUserIovecs,big,empty,↓reduceIte,StateT.run_bind,ran,okBind,copyIovecs, Iovec.size, outside]; rfl⟩

private theorem vector_import_short {k : KernelData} {p : BitVec 64} {iov : List Iovec} {sp}
    (holds : IovecsAt k p iov) (currentSpaceFound : k.currentSpace? = some sp) :
    ∃ answers result, (∀ v, result ≠ IovecImport.imported v) ∧
      (∀ e, result = .failed e → Errno.restartCode? e.result = none) ∧
      (importUserIovecs p iov.length).run ⟨k,answers,[],growths,cpu⟩ = .ok (result,⟨k,[],[],growths,cpu⟩) := by
  by_cases big : maxIovCount < iov.length
  · exact ⟨[],.failed .EINVAL,(fun _ e => nomatch e),(fun _ e => by cases e; decide),
      by simp only [importUserIovecs,big,↓reduceIte]; rfl⟩
  cases iov with
  | nil => exact ⟨[],.empty,(fun _ h => nomatch h),(fun _ h => nomatch h),rfl⟩
  | cons b bs =>
    let n := (b::bs).length
    have nz : n ≠ 0 := by simp [n]
    by_cases outside : AddressSpace.isUserRange p.toNat (16*n) = false
    · have all := iovecAllocation_run (growths := growths) (cpu := cpu) n k []
      rcases all with ⟨_,_,bad,_⟩ | ran
      · cases bad
      · refine ⟨[],.failed .EFAULT,(fun _ e => nomatch e),(fun _ e => by cases e; decide),?_⟩
        change (importUserIovecs p n).run _ = _
        have small : ¬maxIovCount < n := big
        simp only [importUserIovecs,small,nz,↓reduceIte,StateT.run_bind,ran,copyIovecs, Iovec.size, outside]
        rfl
    · let address := BitVec.ofNat 64 (p.toNat + 16 * 0)
      have access := (read_iovec_at holds currentSpaceFound 0 (by simp)).1
      have inside : AddressSpace.isUserRange p.toNat (16*n) = true := by
        cases h : AddressSpace.isUserRange p.toNat (16*n) <;> simp_all
      have small : ¬maxIovCount < n := big
      have okBind : ∀ {α β : Type} (v : α) (f : α → Except Stop β), (Except.ok v >>= f) = f v :=
        fun _ _ => rfl
      let lengthReadable := (sp.readBytes k.backing
        (p.toNat + 16 * 0 + Iovec.lengthOffset) wordSize).isSome = true
      have firstCopy (answers : List Answer) :=
        copyIovecs_loop_run (growths := growths) (cpu := cpu) k sp p.toNat bs.length
          [] answers currentSpaceFound access
      by_cases readLength : lengthReadable
      all_goals dsimp only [lengthReadable] at readLength
      rotate_left
      · obtain ⟨_, _, bad, _⟩ | ran :=
          iovecAllocation_run (growths := growths) (cpu := cpu) n k []
        · cases bad
        · have copied := firstCopy []
          simp only [List.length_nil, ite_eq_right readLength] at copied
          refine ⟨[], .failed .EFAULT, (fun _ e => nomatch e), (fun _ e => by cases e; decide), ?_⟩
          change (importUserIovecs p n).run _ = _
          simp only [importUserIovecs, small, nz, ↓reduceIte, StateT.run_bind, ran, okBind,
            copyIovecs, Iovec.size, inside]
          simp only [n, List.length_cons, copied, okBind]
          rfl
      let bytes := if AddressSpace.isUserRange address.toNat 16 then sp.readBytes k.backing address.toNat 16 else none
      let answers : List Answer := if bytes.isSome then [.error .EFAULT] else []
      have allocation := iovecAllocation_run (growths := growths) (cpu := cpu) n k answers
      rcases allocation with ⟨_,rest,bad,_⟩ | ran
      · cases hb : bytes <;> simp [answers, hb] at bad
        exact absurd bad.1 (by decide +kernel)
      · have first : (readUserBytes address 16).run ⟨k,answers,[],growths,cpu⟩ =
            .ok (none,⟨k,[],[],growths,cpu⟩) := by
          have passed := checkUserAccess_run_of_ok (growths := growths) (cpu := cpu) k .read
            address.toNat 16 answers access.1
          simp only [readUserBytes, StateT.run_bind, passed]
          cases hb : bytes <;> (have eq := hb; dsimp only [bytes] at eq
                                simp [answers, hb, getAddressSpace, currentSpaceFound, eq,
                                  StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
                                  StateT.get, pure, StateT.pure, Except.pure, Except.bind] <;> rfl)
        refine ⟨answers,.failed .EFAULT,(fun _ e => nomatch e),(fun _ e => by cases e; decide),?_⟩
        have copied := firstCopy answers
        simp only [List.length_nil, ite_eq_left readLength] at copied
        change (importUserIovecs p n).run _ = _
        simp only [importUserIovecs, small, nz, ↓reduceIte, StateT.run_bind, ran, okBind, copyIovecs, Iovec.size, inside]
        dsimp only [address] at first
        simp only [n, List.length_cons, copied, Iovec.size, StateT.run_bind, first, okBind]
        rfl

private def RunsVector (k : KernelData) (body : SysM Syscalls.Outcome) (demand : Option (List Answer))
    (effect : KernelData → Prop) (cpu : CpuInfo) : Prop :=
  ∃ answers, (∀ fixed, demand = some fixed → answers = fixed) ∧
    ((demand.isSome ∧ ∃ err, NotGrowth err ∧ body.run ⟨k,answers,[],some [],cpu⟩ = .error (.input err)) ∨
      ∃ value dst rest, Errno.restartCode? value = none ∧ effect dst ∧ (demand = none → rest = []) ∧
        body.run ⟨k,answers,[],some [],cpu⟩ = .ok (.returns value,⟨dst,rest,[],some [],cpu⟩))

private theorem runsVector_const {k demand cpu value E} {body : SysM Syscalls.Outcome} (good : E k)
    (restart : Errno.restartCode? value = none)
    (run : ∀ answers, body.run ⟨k,answers,[],some [],cpu⟩ = .ok (.returns value,⟨k,answers,[],some [],cpu⟩)) :
    RunsVector k body demand E cpu := by
  cases demand with
  | none => exact ⟨[],(fun _ h => nomatch h),.inr ⟨value,k,[],restart,good,(fun _ => rfl),run []⟩⟩
  | some answers => exact ⟨answers,(fun _ h => Option.some.inj h),.inr ⟨value,k,answers,restart,good,(fun h => nomatch h),run answers⟩⟩

private theorem vector_import_run {k : KernelData} {p iov sp} (holds : IovecsAt k p iov)
    (currentSpaceFound : k.currentSpace? = some sp) (demand : Option (List Answer)) (cpu : CpuInfo) :
    ∃ answers, (∀ fixed, demand = some fixed → answers = fixed) ∧
      ((demand.isSome ∧ ∃ err, NotGrowth err ∧ (importUserIovecs p iov.length).run
          ⟨k,answers,[],some [],cpu⟩ = .error (.input err)) ∨
        ∃ result rest, (∀ v, result = .imported v → importIovecs iov = .ok v ∧ v.request ≠ 0 ∧ demand.isSome) ∧
          (∀ e, result = .failed e → Errno.restartCode? e.result = none) ∧
          (demand = none → rest = []) ∧ (importUserIovecs p iov.length).run
            ⟨k,answers,[],some [],cpu⟩ = .ok (result,⟨k,rest,[],some [],cpu⟩)) := by
  cases demand with
  | none =>
    obtain ⟨answers,result,early,restart,ran⟩ := vector_import_short (growths := some []) (cpu := cpu) holds currentSpaceFound
    exact ⟨answers,(fun _ eq => nomatch eq),.inr ⟨result,[],(fun v e => (early v e).elim),restart,(fun _ => rfl),ran⟩⟩
  | some answers =>
    refine ⟨answers,(fun _ e => Option.some.inj e),?_⟩
    rcases vector_import_every (growths := some []) (cpu := cpu) holds currentSpaceFound answers with bad | ⟨res,rest,good,restart,ran⟩
    · exact .inl ⟨rfl,bad⟩
    · exact .inr ⟨res,rest,(fun v e => ⟨(good v e).1,(good v e).2,rfl⟩),restart,(fun e => nomatch e),ran⟩

private def WritevUnchanged (k dst : KernelData) : Prop :=
  dst.current = k.current ∧ dst.tasks = k.tasks ∧ dst.spaces = k.spaces ∧
    dst.currentSpace? = k.currentSpace? ∧ dst.backing = k.backing ∧ dst.processes = k.processes ∧
    armedCount dst = armedCount k ∧ dst.allKvmReferenced = k.allKvmReferenced

private theorem writev_raw (k : KernelData) (a : RawArguments) {iov} (ready : WritevReady k a iov)
    (atVector : IovecsAt k a.arg2 iov) (demand : Option (List Answer)) (cpu : CpuInfo) :
    RunsVector k (Writev.execute (Writev.Arguments.decode a)) demand (WritevUnchanged k) cpu := by
  obtain ⟨table,tableFound,files⟩ := ready.table
  obtain ⟨sp,spaceFound⟩ := ready.space
  have refl_ : WritevUnchanged k k := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases ent : table.descriptors.get? (a.arg1.setWidth 32).toNat with
  | none =>
    apply runsVector_const (value := Errno.EBADF.result) refl_ (by decide)
    intro answers
    simp only [Writev.execute,Writev.Arguments.decode,getFileTable,getAddressSpace,
      StateT.run_bind,StateT.run_get,pure_bind,tableFound,spaceFound,StateT.run_pure,
      descriptorContext_run_none k table _ _ ent]; rfl
  | some entry =>
    obtain ⟨file,openFound,ok⟩ := files entry ent
    cases access : file.writable? with
    | none =>
      apply runsVector_const (value := Errno.EBADF.result) refl_ (by decide)
      intro answers
      simp only [Writev.execute,Writev.Arguments.decode,getFileTable,getAddressSpace,
        StateT.run_bind,StateT.run_get,pure_bind,tableFound,spaceFound,StateT.run_pure,
        descriptorContext_run k table _ entry file _ ent openFound,checkWriteVector,access]; rfl
    | some writable =>
      obtain ⟨tty,isTty,found,noBlock⟩ := ok (by rw [access]; rfl)
      obtain ⟨term,ttyFound,notMaster⟩ := found
      let d : DescriptorContext k table := ⟨_,entry,file,ent,openFound⟩
      have check : checkWriteVector "writev" d = pure (.ok ⟨writable.down⟩) := by
        simp only [checkWriteVector,d,access,transferSupport,isTty]; rfl
      have dispatched : FileOperations.writev d sp a.arg2 (a.arg3.setWidth 32) ⟨writable.down⟩ =
          (Outcome.returns <$> Writev.executeTty d tty isTty ⟨writable.down⟩ sp a.arg2 (a.arg3.setWidth 32)) := by
        unfold FileOperations.writev
        split <;> rename_i h <;> try (rw [isTty] at h; contradiction)
        obtain rfl := OpenTarget.tty.inj (h.symm.trans isTty)
        rfl
      have dispatchedRun (answers : List Answer) :
          (Writev.execute (Writev.Arguments.decode a)).run ⟨k,answers,[],some [],cpu⟩ =
          (Outcome.returns <$> Writev.executeTty d tty isTty ⟨writable.down⟩ sp a.arg2 (a.arg3.setWidth 32)).run
            ⟨k,answers,[],some [],cpu⟩ := by
        simp only [Writev.execute,Writev.Arguments.decode,getFileTable,getAddressSpace,
          StateT.run_bind,StateT.run_get,pure_bind,tableFound,spaceFound,StateT.run_pure,
          descriptorContext_run k table _ entry file _ ent openFound]
        change ((checkWriteVector "writev" d).run _) >>= _ = _
        rw [check]; exact congrArg (fun body : SysM Syscalls.Outcome => body.run ⟨k,answers,[],some [],cpu⟩) dispatched
      obtain ⟨answers,asked,h⟩ := vector_import_run atVector spaceFound demand cpu
      refine ⟨answers,asked,?_⟩
      rw [dispatchedRun, StateT.run_map]
      have okBind : ∀ {α β : Type} (v : α) (f : α → Except Stop β), (Except.ok v >>= f) = f v := fun _ _ => rfl
      have errBind : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β), (Except.error e >>= f) = .error e := fun _ _ => rfl
      rcases h with ⟨fixed,err,ng,rejected⟩ | ⟨result,rest,good,importRestart,drained,ran⟩
      · exact .inl ⟨fixed,err,ng,by
          simp only [Writev.executeTty,ttyFound,Tty.role,notMaster,Bool.false_eq_true,↓reduceIte,
            ready.count,StateT.run_bind,rejected,errBind] <;> rfl⟩
      cases result with
      | failed e =>
        right
        exact ⟨e.result,k,rest,importRestart e rfl,refl_,drained,by simp only [Writev.executeTty,ttyFound,Tty.role,notMaster,Bool.false_eq_true,↓reduceIte,ready.count,StateT.run_bind,ran,okBind]; rfl⟩
      | empty =>
        right
        exact ⟨0,k,rest,by decide,refl_,drained,by simp only [Writev.executeTty,ttyFound,Tty.role,notMaster,Bool.false_eq_true,↓reduceIte,ready.count,StateT.run_bind,ran,okBind]; rfl⟩
      | imported imp =>
        obtain ⟨hi,_,fixed⟩ := good imp rfl
        let ctx : Writev.TtyTarget.Context k table := { d with
          space := sp, ttyId := tty, tty := term, targetIsTty := isTty, writable := writable.down
          iovecs := imp, readablePrefix := _, readablePrefix_eq := rfl, bound := _, bound_eq := rfl }
        let check := fun w => checkIovecsAccess .read imp.buffers (min w (ctx.readablePrefix + 1))
        obtain ⟨clamp, limit⟩ := import_clamped hi
        have checked := checkIovecsAccess_run_of_ok (growths := some []) (cpu := cpu) k .read imp.buffers
          (min (min imp.request maxRwCount) (ctx.readablePrefix + 1)) rest (clamp.buffers ready.buffers (by omega))
        have transfer (result : Except Stop (BitVec 64 × Context))
            (run : ((do
              let choice ← TtyWriteChoice.read (d.openFile.hasFlag OpenFlags.O_NONBLOCK) imp.request ctx.bound check
              applyEffect (Writev.effect k (.tty ctx) choice)) : SysM (BitVec 64)).run
                ⟨k,rest,[],some [],cpu⟩ = result) :
            (Writev.executeTty d tty isTty ⟨writable.down⟩ sp a.arg2 (a.arg3.setWidth 32)).run
              ⟨k,answers,[],some [],cpu⟩ = result := by
          simp only [Writev.executeTty, ttyFound, Tty.role, notMaster, Bool.false_eq_true, ↓reduceIte,
            ready.count, StateT.run_bind, ran, okBind, StateT.run_pure]
          exact run
        rcases writev_tty_transfer_answers (growths := some []) (cpu := cpu) k ctx noBlock rest check checked with
          refused | ⟨v,dst,left,out,run⟩
        · exact .inl ⟨fixed, .invalid, (fun _ _ _ _ => nofun), by rw [transfer _ refused] <;> rfl⟩
        · refine .inr ⟨v,dst,left,out.restart,?_,(fun eq => by simp [eq] at fixed), by rw [transfer _ run] <;> rfl⟩
          cases out <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem vector_completed {k : KernelData} {body : SysM Syscalls.Outcome} {demand E cpu}
    (h : RunsVector k body demand E cpu)
    (release : ∀ dst, E dst → dst.allKvmReferenced = true ∧ dst.currentTask?.isSome = true) :
    ∃ answers, (∀ fixed, demand = some fixed → answers = fixed) ∧
      ((demand.isSome ∧ ∃ err, runOutcome k answers
        (withDriverReleaseOnReturn (growingStacks body)) cpu = .error (.input err)) ∨
       ∃ value dst, (Errno.restartCode? value = none ∧ E dst) ∧ runOutcome k answers
        (withDriverReleaseOnReturn (growingStacks body)) cpu = .ok ⟨.returns value,dst,[]⟩) := by
  obtain ⟨answers,asked,bad | good⟩ := h
  · obtain ⟨fixed,err,ng,run⟩ := bad
    have refused := growingStacks_run_refused body ⟨k,answers,[],none,cpu⟩ err ng run
    exact ⟨answers,asked,.inl ⟨fixed,err,runOutcome_release_error _ _ _ _ refused⟩⟩
  · obtain ⟨v,dst,rest,restart,hd,drained,run⟩ := good
    obtain ⟨ref,task⟩ := release dst hd
    have grown := growingStacks_run_ok body ⟨k,answers,[],none,cpu⟩ _ _ run
    have done := runOutcome_release_rest _ _ _ _ _ _ grown ref task
    refine ⟨answers,asked,?_⟩
    split at done
    · exact .inr ⟨v,dst,⟨restart,hd⟩,done⟩
    · exact .inl ⟨by cases demand <;> simp_all, .extra,done⟩

private theorem iovecs_frame {k next p iov r n} (h : IovecsAt k p iov)
    (ap : Apart k p (16*iov.length) r n) (frame : KeptApart k next [(r,n)]) :
    IovecsAt next p iov := by
  refine ⟨frame.readable h.1,fun i hi => ?_⟩
  have word (off : Nat) (endAt : off + 8 ≤ 16*iov.length) :
      memLoad next (p + BitVec.ofNat 64 off) 64 = memLoad k (p + BitVec.ofNat 64 off) 64 := by
    have low := h.1.1
    have addr := toNat_add_ofNat low (show off < 16*iov.length by omega)
    apply frame.load (h.1.sub (by omega) (by omega))
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact (ap.symm.sub low (by omega) (by omega)).symm
  rw [word _ (by omega),word _ (by omega)]
  exact h.2 i hi

private theorem iovecs_memory {k next p iov} (h : IovecsAt k p iov)
    (same : next.currentSpace? = k.currentSpace?) (backing : next.backing = k.backing) :
    IovecsAt next p iov := by
  refine ⟨⟨h.1.1,Accessible.of_space (congrArg (fun z => z.getD {}) same) h.1.2⟩,fun i hi => ?_⟩
  rw [memLoad_of_memory same backing,memLoad_of_memory same backing]
  exact h.2 i hi

private theorem writev_ready_phase {k k' t a iov} (hc : k.current = some t) (ph : PhaseChanged k k' t)
    (r : WritevReady k a iov) : WritevReady k' a iov := by
  have hs := (PhaseChanged.memory ph hc).1
  obtain ⟨task,phase,ht,old,new,rfl⟩ := ph
  have ct : k.currentTask? = some task := by simp [KernelData.currentTask?,hc,ht]
  have ct' : (k.setTask t {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?,hc,task?_setTask]
  have table : (k.setTask t {task with phase}).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?,ct,ct']; rfl
  obtain ⟨tab,found,files⟩ := r.table
  obtain ⟨sp,currentSpaceFound⟩ := r.space
  exact ⟨⟨tab,table.trans found,files⟩,⟨sp,hs.trans currentSpaceFound⟩,r.count,
    (fun range => (r.vector range).setPhase hc ht phase),r.buffers.setPhase hc ht phase,
    (allKvmReferenced_setTask k t task _ ht old new).trans r.kvm⟩

private theorem vector_segment {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {tid : Tid} {α : Type} {obs : KernelState → Decision → List α} {acc : List α}
    {S : CallsSpec} {ctx : S.Ctx} {start : Thread KernelData} {F : Func KernelData}
    {v m c link cap} (w : WrapperEntry img.code v m writeDepth)
    (current : m.current = some tid) (alone : TaskAlone m tid)
    (entry : Thread.enterFn img start.fn v m start.stack = some start)
    (hf : img.func start.fn = some F) (count : (F.counts start.label).length ≤ 10)
    (tail : SyscallRetTail img.code F) (cp : SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code))
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => cap))
    (pre : SyscallCpOk img.code c) (saved : RegistersPreserved calleeSaved v c.args)
    (cs : c.rsp = v[4].get 64 - 32) (frame : KeptApart m c.mem [wrapperFrame v writeDepth])
    (backing : ∀ k : KernelData, k.backing = c.mem.backing → WrapperCallBacking m k (v[4].get 64))
    (pushed : memLoad c.mem c.rsp 64 = link)
    (block : start.blockStep img = .ofOption (Thread.enterFn img "__syscall_cp" c.args c.mem
      (.call start.fn 1 (some ⟨64,link⟩) :: start.stack)))
    (kept : ∀ k value k', c.Outcome k value k' → k'.current = k.current ∧
      k'.currentSpace? = k.currentSpace? ∧ ∀ addr : BitVec 64,
      addr = v[4].get 64 ∨ addr = v[53].get 64 → memLoad k' addr 64 = memLoad k addr 64)
    (postEq : ∀ out rs, S.post ctx out rs ↔ ∃ t s d value k', m.current = some t ∧ rs = [(s,d)] ∧
      CallsKeptApart m s.external t id [wrapperFrame v writeDepth] ∧
      WrapperCallBacking m s.external (v[4].get 64) ∧ CallReplied s d c.number (· = c.arguments) value k' ∧
      WrapperReturnBacking k' (v[4].get 64) value (errnoSlotOf v m) out.store.backing ∧ WrapperReturned v m writeDepth value k' t out) :
    CallsSegment L tid obs (CallsEnd img S ctx start.stack tid obs acc)
      (10 + (1 + callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0 + 1 + (3+cap+0))) acc start := by
  obtain ⟨_,eq⟩ := frame.1
  have memCur : c.mem.current = some tid := by rw [eq]; exact current
  have memAlone : TaskAlone c.mem tid := by rw [eq]; exact alone
  obtain ⟨j,u,hj,path,name,sameStack,transfer⟩ := before_transfer start hf
  have locality (h : ExpiryLocalImage img) : ExpiryLocal img.code u.cursor.body :=
    (stepsN_expiredKernel h (h.enterFn entry) path 0 {} ⟨.monotonic,0⟩ default).2.1
  have handoff := fun o rs (post : (syscallCpSpec img.code).post c o rs) => io_reply_handoff w saved cs frame kept post
  have seg := syscallCpRet_tail_segment (L := L) (obs := obs) (acc := acc) (S := S) (ctx := ctx)
    (name ▸ hf) tail cp ret bounded pre memCur memAlone locality
    (transfer.trans (by simpa only [name,sameStack] using block))
    (by rw [pushed]; simp [Frame.accepts]) (fun o rs h => (handoff o rs h).1)
    (fun o rs h out hret => by
      obtain ⟨t,s,d,val,dst,ht,hrs,hpre,answered,_,returned,wrap⟩ := (handoff o rs h).2 out hret
      exact (postEq out rs).2 ⟨t,s,d,val,dst,ht,hrs,hpre,backing _ (syscallCp_pending_backing h hrs),answered,returned,wrap⟩)
    (fun rs out => by
      intro k file opened state deadline time found target due h
      obtain ⟨t,s,d,val,dst,ht,hrs,hpre,bytes,answered,returned,result,rsp,regs,tag,after⟩ := (postEq _ _).1 h
      exact (postEq _ _).2 ⟨t,s,d,val,dst,ht,hrs,hpre,bytes,answered,returned,result,rsp,regs,tag,
        CallsKeptApart.expiredKernel after file opened state deadline time found target due⟩)
  rw [sameStack] at seg
  exact (CallsInvariant.steps (fun h => h.enterFn entry) path seg).mono (by omega)

private theorem importUserIovecs_early (k : KernelData) (p : BitVec 64) (n : Nat)
    (early : n = 0 ∨ maxIovCount < n ∨ AddressSpace.isUserRange p.toNat (16 * n) = false)
    (answers : List Answer) (cpu : CpuInfo) :
    ∃ (failure : Option Errno) (rest : List Answer),
      Errno.restartCode? (failure.elim 0 Errno.result) = none ∧ (answers = [] → rest = []) ∧
      (importUserIovecs p n).run ⟨k,answers,[],some [],cpu⟩ =
        .ok (failure.elim .empty .failed,⟨k,rest,[],some [],cpu⟩) := by
  by_cases big : maxIovCount < n
  · exact ⟨some .EINVAL,answers,by decide,id,by simp only [importUserIovecs,big,↓reduceIte]; rfl⟩
  by_cases zero : n = 0
  · exact ⟨none,answers,by decide,id,by simp only [importUserIovecs,zero,↓reduceIte]; rfl⟩
  have outside := (early.resolve_left zero).resolve_left big
  rcases iovecAllocation_run (growths := some []) (cpu := cpu) n k answers with
    ⟨_,rest,eq,ran⟩ | ran
  · refine ⟨some .ENOMEM,rest,by decide,(fun nil => by rw [nil] at eq; cases eq),?_⟩
    simp only [importUserIovecs,big,zero,↓reduceIte,StateT.run_bind,ran]; rfl
  · refine ⟨some .EFAULT,answers,by decide,id,?_⟩
    simp only [importUserIovecs,big,zero,↓reduceIte,StateT.run_bind,ran,copyIovecs, Iovec.size, outside]; rfl

private theorem readv_run_early (k : KernelData) (a : RawArguments) (h : VectorEarlyReady false k a)
    (answers : List Answer) (cpu : CpuInfo) :
    ∃ value rest, Errno.restartCode? value = none ∧ (answers = [] → rest = []) ∧
      (Readv.execute (Readv.Arguments.decode a)).run ⟨k,answers,[],some [],cpu⟩ =
        .ok (.returns value,⟨k,rest,[],some [],cpu⟩) := by
  obtain ⟨table,tableFound,files⟩ := h.table
  obtain ⟨sp,spaceFound⟩ := h.space
  cases ent : table.descriptors.get? (a.arg1.setWidth 32).toNat with
  | none =>
    refine ⟨Errno.EBADF.result, answers, by decide, id, ?_⟩
    simp only [Readv.execute, Readv.Arguments.decode, getFileTable, getAddressSpace,
      StateT.run_bind, StateT.run_get, pure_bind, tableFound, spaceFound, StateT.run_pure,
      descriptorContext_run_none k table _ _ ent]
    rfl
  | some entry =>
    obtain ⟨file,openFound,ok⟩ := files entry ent
    cases access : file.readable? with
    | none =>
      refine ⟨Errno.EBADF.result, answers, by decide, id, ?_⟩
      simp only [Readv.execute, Readv.Arguments.decode, getFileTable, getAddressSpace,
        StateT.run_bind, StateT.run_get, pure_bind, tableFound, spaceFound, StateT.run_pure,
        descriptorContext_run k table _ entry file _ ent openFound, checkReadVector, access]
      rfl
    | some readable =>
      obtain ⟨count, ⟨id,isFile⟩ | ⟨ne,_⟩⟩ := ok (by simp only [Bool.false_eq_true, ↓reduceIte, access]; rfl)
      · let d : DescriptorContext k table := ⟨_,entry,file,ent,openFound⟩
        have check : checkReadVector "readv" d = pure (.ok ⟨readable.down⟩) := by
          simp only [checkReadVector, d, access, transferSupport, isFile]; rfl
        obtain ⟨failure,rest,restart,drain,early⟩ := importUserIovecs_early k a.arg2 _ count answers cpu
        refine ⟨failure.elim 0 Errno.result,rest,restart,drain,?_⟩
        simp only [Readv.execute, Readv.Arguments.decode, getFileTable, getAddressSpace,
          StateT.run_bind, StateT.run_get, pure_bind, tableFound, spaceFound, StateT.run_pure,
          descriptorContext_run k table _ entry file _ ent openFound]
        change ((checkReadVector "readv" d).run _) >>= _ = _
        rw [check]
        have dispatch : FileOperations.readv d sp a.arg2 (a.arg3.setWidth 32) =
            (Outcome.returns <$> Readv.executeFile d sp a.arg2 (a.arg3.setWidth 32)) := by simp only [FileOperations.readv, d, isFile]
        change (FileOperations.readv d sp a.arg2 (a.arg3.setWidth 32)).run _ = _
        rw [dispatch, StateT.run_map]
        cases failure <;> simp only [Readv.executeFile, StateT.run_bind, early] <;> rfl
      · contradiction

private theorem writev_run_early (k : KernelData) (a : RawArguments) (h : VectorEarlyReady true k a)
    (answers : List Answer) (cpu : CpuInfo) :
    ∃ value rest, Errno.restartCode? value = none ∧ (answers = [] → rest = []) ∧
      (Writev.execute (Writev.Arguments.decode a)).run ⟨k,answers,[],some [],cpu⟩ =
        .ok (.returns value,⟨k,rest,[],some [],cpu⟩) := by
  obtain ⟨table,tableFound,files⟩ := h.table
  obtain ⟨sp,spaceFound⟩ := h.space
  cases ent : table.descriptors.get? (a.arg1.setWidth 32).toNat with
  | none =>
    refine ⟨Errno.EBADF.result, answers, by decide, id, ?_⟩
    simp only [Writev.execute, Writev.Arguments.decode, getFileTable, getAddressSpace,
      StateT.run_bind, StateT.run_get, pure_bind, tableFound, spaceFound, StateT.run_pure,
      descriptorContext_run_none k table _ _ ent]
    rfl
  | some entry =>
    obtain ⟨file,openFound,ok⟩ := files entry ent
    cases access : file.writable? with
    | none =>
      refine ⟨Errno.EBADF.result, answers, by decide, id, ?_⟩
      simp only [Writev.execute, Writev.Arguments.decode, getFileTable, getAddressSpace,
        StateT.run_bind, StateT.run_get, pure_bind, tableFound, spaceFound, StateT.run_pure,
        descriptorContext_run k table _ entry file _ ent openFound, checkWriteVector, access]
      rfl
    | some writable =>
      obtain ⟨count,target⟩ := ok (by simp only [↓reduceIte, access]; rfl)
      let d : DescriptorContext k table := ⟨_,entry,file,ent,openFound⟩
      have check : checkWriteVector "writev" d = pure (.ok ⟨writable.down⟩) := by
        rcases target with ⟨id,isFile⟩ | ⟨_,tty,isTty,_⟩
        · simp only [checkWriteVector, d, access, transferSupport, isFile]; rfl
        · simp only [checkWriteVector, d, access, transferSupport, isTty]; rfl
      obtain ⟨failure,rest,restart,drain,early⟩ := importUserIovecs_early k a.arg2 _ count answers cpu
      refine ⟨failure.elim 0 Errno.result,rest,restart,drain,?_⟩
      simp only [Writev.execute, Writev.Arguments.decode, getFileTable, getAddressSpace,
        StateT.run_bind, StateT.run_get, pure_bind, tableFound, spaceFound, StateT.run_pure,
        descriptorContext_run k table _ entry file _ ent openFound]
      change ((checkWriteVector "writev" d).run _) >>= _ = _
      rw [check]
      change (FileOperations.writev d sp a.arg2 (a.arg3.setWidth 32) ⟨writable.down⟩).run _ = _
      rcases target with ⟨id,isFile⟩ | ⟨_,tty,isTty,present⟩
      · have dispatch : FileOperations.writev d sp a.arg2 (a.arg3.setWidth 32) ⟨writable.down⟩ =
              (Outcome.returns <$> Writev.executeFile d sp a.arg2 (a.arg3.setWidth 32)) := by
          unfold FileOperations.writev
          split <;> rename_i h <;> try (rw [isFile] at h; contradiction)
          rfl
        rw [dispatch, StateT.run_map]
        cases failure <;> simp only [Writev.executeFile, StateT.run_bind, early] <;> rfl
      · obtain ⟨term,ttyFound,notMaster⟩ := present
        have dispatch : FileOperations.writev d sp a.arg2 (a.arg3.setWidth 32) ⟨writable.down⟩ =
              (Outcome.returns <$> Writev.executeTty d tty isTty ⟨writable.down⟩ sp a.arg2 (a.arg3.setWidth 32)) := by
          unfold FileOperations.writev
          split <;> rename_i h <;> try (rw [isTty] at h; contradiction)
          obtain rfl := OpenTarget.tty.inj (h.symm.trans isTty)
          rfl
        rw [dispatch, StateT.run_map]
        cases failure <;> simp only [Writev.executeTty, ttyFound, Tty.role, notMaster, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, early] <;> rfl

private theorem vectorEarly_expiry (write : Bool) (a : RawArguments) :
    ExpiryKeeps fun k => VectorEarlyReady write k a := by
  intro k file timer state deadline time found target _ h
  obtain ⟨tab, ht, files⟩ := h.table
  refine ⟨h.space, tab, ht, fun e he => ?_⟩
  apply expiredKernel_openFile_ready deadline time found target _ _ (files e he)
  · intro f g eq permitted
    cases write
    · exact (openFile_access_of_status eq).1.trans permitted
    · exact (openFile_access_of_status eq).2.trans permitted
  · rintro f ⟨_, ftarget | ⟨_, tty, ft, _⟩⟩
    · exact Or.inl ftarget
    · exact Or.inr (Or.inl ⟨tty, ft⟩)

private theorem vectorEarly_phase {write k k' t a} (hc : k.current = some t)
    (ph : PhaseChanged k k' t) (h : VectorEarlyReady write k a) : VectorEarlyReady write k' a := by
  have hs := (PhaseChanged.memory ph hc).1
  obtain ⟨task,phase,ht,_,_,rfl⟩ := ph
  have ct : k.currentTask? = some task := by simp [KernelData.currentTask?,hc,ht]
  have ct' : (k.setTask t {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?,hc,task?_setTask]
  obtain ⟨sp, hsp⟩ := h.space
  obtain ⟨tab, htab, files⟩ := h.table
  refine ⟨⟨sp, hs.trans hsp⟩, tab, ?_, files⟩
  exact Eq.trans (b := k.currentFileTable?) (by simp only [KernelData.currentFileTable?, ct, ct']; rfl) htab

private def VectorCallReady (img : Image KernelData) (v : Values Value Reg.count) (m : KernelData)
    (link nr : BitVec 64) (a : RawArguments) : Prop :=
  ∃ P O, SyscallCpOk img.code (ioCpCall v m link nr a P O) ∧
    ∀ k value dst, O k value dst → dst.current = k.current ∧ dst.currentSpace? = k.currentSpace? ∧
      ∀ addr : BitVec 64, addr = v[4].get 64 ∨ addr = v[53].get 64 →
        memLoad dst addr 64 = memLoad k addr 64

private theorem vectorEarly_callReady {img : Image KernelData} {v m link a} {write : Bool}
    (w : WrapperEntry img.code v m writeDepth) (early : VectorEarlyReady write m a)
    (low : link.toNat < Memory.userLimit) (buffer : a.arg2 = v[6].get 64)
    (zero : a.arg4 = 0 ∧ a.arg5 = 0 ∧ a.arg6 = 0) :
    VectorCallReady img v m link (if write then 20 else 19) a := by
  let nr : BitVec 64 := if write then 20 else 19
  let P := fun k => VectorEarlyReady write k a
  let O := fun (k : KernelData) (value : BitVec 64) (dst : KernelData) =>
    dst = k ∧ Errno.restartCode? value = none
  let c := ioCpCall v m link nr a P O
  obtain ⟨_,frame,_,args,pushed,word,retSlot,_⟩ := ioCp_frame w link nr a P O buffer zero
  have num : c.number = nr := by
    change nr &&& 0xffffffff = nr
    cases write <;> decide +kernel
  have raw {k k' t} (hc : k.current = some t) (r : P k) (calls : CallsReady k)
      (ph : PhaseChanged k k' t) (answers : List Answer) :
      ∃ (val : BitVec 64) (rest : List Answer), Errno.restartCode? val = none ∧
        (answers = [] → rest = []) ∧ Syscalls.execute k' nr a answers profileCpu =
        (if rest = [] then .ok ⟨.returns val,k',[]⟩ else .error (.input .extra)) := by
    have moved := vectorEarly_phase hc ph r
    obtain ⟨sp, hsp⟩ := moved.space
    have present : k'.currentTask?.isSome = true := by
      cases ht : k'.currentTask? with
      | none => simp [KernelData.currentSpace?,ht] at hsp
      | some _ => rfl
    let body := if write then Writev.execute (Writev.Arguments.decode a) else Readv.execute (Readv.Arguments.decode a)
    have ran : ∃ (val : BitVec 64) (rest : List Answer), Errno.restartCode? val = none ∧
        (answers = [] → rest = []) ∧ body.run ⟨k',answers,[],some [],profileCpu⟩ =
        .ok (.returns val,⟨k',rest,[],some [],profileCpu⟩) := by
      cases write
      · exact readv_run_early k' a moved answers profileCpu
      · exact writev_run_early k' a moved answers profileCpu
    obtain ⟨val,rest,restart,drain,run⟩ := ran
    have grown := growingStacks_run_ok body ⟨k',answers,[],none,profileCpu⟩ _ _ run
    have released := runOutcome_release_rest _ _ _ _ _ _ grown (ph.noKvm calls.kvm).allKvmReferenced present
    exact ⟨val,rest,restart,drain,by cases write <;> exact released⟩
  refine ⟨P,O,?_,by rintro _ _ _ ⟨rfl, -⟩; exact ⟨rfl,rfl,fun _ _ => rfl⟩⟩
  constructor
  · obtain ⟨b, eq⟩ := frame.1
    change VectorEarlyReady write c.mem a
    rw [eq]
    exact ⟨early.space,early.table⟩
  · obtain ⟨b,eq⟩ := frame.1
    change CallsReady c.mem
    rw [eq]; exact w.ready.withBacking
  · exact vectorEarly_expiry write a
  · intro k k' t hc r calls ph answers
    obtain ⟨val,rest,restart,_,ran⟩ := raw hc r calls ph answers
    rw [num,args]
    split at ran
    · exact .inr ⟨val,k',⟨rfl,restart⟩,ran⟩
    · exact .inl ⟨.extra,ran⟩
  · intro k k' t hc r calls ph
    obtain ⟨val,rest,restart,drain,ran⟩ := raw hc r calls ph []
    rw [ite_eq_left (drain rfl)] at ran
    rw [num,args]
    exact ⟨[],val,k',⟨rfl,restart⟩,ran⟩
  · rintro _ _ _ ⟨rfl, -⟩; exact ⟨rfl,rfl,rfl,.of_backing rfl⟩
  · rintro _ _ _ ⟨rfl, -⟩; rfl
  · rintro _ _ _ ⟨-, restart⟩; exact restart
  · rintro _ _ _ ⟨rfl, -⟩; exact Nat.le_refl _
  · rintro _ _ _ ⟨rfl, -⟩; rfl
  · exact word
  · exact retSlot
  · rw [pushed]; exact low

open Writev.Generated.Fn.writev in
@[vm_spec "writev"]
theorem writev_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "writev" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (_linked : writevEnv.Linked π img.code) (holds : writevEnv.HoldsCalls img π) :
    SatisfiesCalls img "writev" (writevSpec img.code) := by
  have hf : img.func "writev" = some (ir π) := Image.func_of_entry entry
  obtain ⟨⟨cp,ret,_⟩,cap,bounded⟩ := holds
  refine fun _ => ⟨10+(1+callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0+1+(3+cap+0)),?_⟩
  rintro ⟨_,_,iov⟩ v m _ ⟨rfl,rfl,w,paths⟩ stack
  let start : Thread KernelData := ⟨"writev",0,0,⟨v,b0 π,m⟩,stack⟩
  have enter : Thread.enterFn img "writev" v m stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start,enter,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let link := π.pc code 10
  let a := writevArguments v
  have placedLow := w.codeLow _ (placed.instr_bytes (j := 10) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))
  suffices ok : VectorCallReady img v m link 20 a by
    obtain ⟨P, O, admitted, kept⟩ := ok
    let c := ioCpCall v m link 20 a P O
    obtain ⟨saved,frame,cs,args,pushed,_,_,w24,w32⟩ := ioCp_frame w link 20 a P O rfl ⟨rfl,rfl,rfl⟩
    have nr : c.number = Syscalls.Files.Writev.number := by
      change (20 : BitVec 64) &&& 0xffffffff = Syscalls.Files.Writev.number
      decide +kernel
    apply vector_segment (L := L) (S := writevSpec img.code) (ctx := ⟨v,m,iov⟩) (start := start)
      w taskEntry.current taskEntry.alone enter hf (by change 10 ≤ 10; decide) (writev_syscallRetTail _ π) cp ret bounded admitted saved cs frame
      (fun _ h => ⟨link,h⟩) pushed
    · rw [Thread.blockStep_enter hf,b0_eval]; dsimp only
      rw [ite_eq_left w24,ite_eq_left w32]; rfl
    · exact kept
    · intro out rs; rw [nr,args]; rfl
  rcases paths with early | ⟨arr,ap,ready⟩
  · exact vectorEarly_callReady (write := true) w early (by simpa [link] using placedLow) rfl ⟨rfl,rfl,rfl⟩
  let P := fun k => WritevReady k a iov ∧ IovecsAt k a.arg2 iov
  let O := fun k (value : BitVec 64) dst => Errno.restartCode? value = none ∧ WritevUnchanged k dst
  let c := ioCpCall v m link 20 a P O
  obtain ⟨_,frame,_,args,pushed,word,retSlot,_,_⟩ := ioCp_frame w link 20 a P O rfl ⟨rfl,rfl,rfl⟩
  have nr : c.number = Syscalls.Files.Writev.number := by
    change (20 : BitVec 64) &&& 0xffffffff = Syscalls.Files.Writev.number
    decide +kernel
  have raw {k k' t} (hc : k.current = some t) (r : P k) (ph : PhaseChanged k k' t) (demand : Option (List Answer)) :
      ∃ answers, (∀ fixed, demand = some fixed → answers = fixed) ∧
        ((demand.isSome ∧ ∃ err, Syscalls.execute k' Writev.number a answers profileCpu = .error (.input err)) ∨
          ∃ val dst, O k' val dst ∧ Syscalls.execute k' Writev.number a answers profileCpu = .ok ⟨.returns val,dst,[]⟩) := by
    have moved := writev_ready_phase hc ph r.1
    have ⟨sp,bk⟩ := PhaseChanged.memory ph hc
    have ⟨space,found⟩ := moved.space
    have present : k'.currentTask?.isSome = true := by
      cases ht : k'.currentTask? with
      | none => simp [KernelData.currentSpace?,ht] at found
      | some _ => rfl
    exact vector_completed (writev_raw k' a moved (iovecs_memory r.2 sp bk) demand profileCpu) fun dst effects => by
      obtain ⟨curr,tasks,_,_,_,_,_,ref⟩ := effects
      have currTask : dst.currentTask? = k'.currentTask? := by
        have eq : dst.task? = k'.task? := funext fun _ => by simp only [KernelData.task?,tasks]
        rw [KernelData.currentTask?,KernelData.currentTask?,curr,eq]
      exact ⟨ref.trans moved.kvm,by rw [currTask]; exact present⟩
  have cpReady : SyscallCpOk img.code c := by
    constructor
    · exact ⟨ready _ frame,iovecs_frame arr ap frame⟩
    · obtain ⟨b,eq⟩ := frame.1
      change CallsReady c.mem; rw [eq]; exact w.ready.withBacking
    · intro k f tim st d time found target due h
      exact ⟨writevReadyKept _ _ _ _ _ _ _ _ found target due h.1,h.2⟩
    · intro k k' t hc r _ ph answers
      obtain ⟨_,asked,out⟩ := raw hc r ph (some answers)
      obtain rfl := asked answers rfl
      rw [nr,args]
      exact out.imp And.right id
    · intro k k' t hc r _ ph
      obtain ⟨answers,_,bad | ok⟩ := raw hc r ph none
      · cases bad.1
      · rw [nr,args]; exact ⟨answers,ok⟩
    · rintro _ _ _ ⟨-,h,t,s,_,b,_⟩; exact ⟨h,t,s,.of_backing b⟩
    · exact fun _ _ _ out => out.2.2.2.2.2.2.1
    · exact fun _ _ _ out => out.1
    · exact fun _ _ _ out => Nat.le_of_eq out.2.2.2.2.2.2.2.1
    · intro k val dst out
      exact memLoad_of_memory out.2.2.2.2.1 out.2.2.2.2.2.1 _ _
    · exact word
    · exact retSlot
    · rw [pushed]; simpa [link] using placedLow
  refine ⟨P,O,cpReady,?_⟩
  rintro k val dst ⟨-,curr,_,_,sp,bk,_⟩
  exact ⟨curr,sp,fun addr _ => memLoad_of_memory sp bk addr 64⟩

private structure VectorReadEffects (code : X86.UserProcess.CodeMap) (k : KernelData) (iov : List Iovec)
    (dst : KernelData) : Prop where
  memory : dst.current = k.current ∧ dst.tasks = k.tasks ∧ dst.spaces = k.spaces ∧ CodeKept k dst code
  space : dst.currentSpace? = k.currentSpace?
  processes : dst.processes = k.processes
  armed : armedCount dst = armedCount k
  kvm : NoKvm dst
  load : ∀ p : BitVec 64, p.toNat+8 ≤ Memory.userLimit →
    (∀ b ∈ iov, Apart k (BitVec.ofNat 64 b.address) b.length p 8) → memLoad dst p 64 = memLoad k p 64

private theorem scatter_keeps_word {k dst : KernelData} {sp : AddressSpace} {p : BitVec 64}
    {buffers bytes} (currentSpaceFound : k.currentSpace? = some sp)
    (low : p.toNat+8 ≤ Memory.userLimit)
    (nofile : ∀ b ∈ buffers, NoFilePages sp b.address b.length)
    (apart : ∀ b ∈ buffers, ∀ j < b.length, ∀ i < 8, ∀ cell,
      Memory.location sp (b.address+j) = some cell →
      Memory.location sp (p+BitVec.ofNat 64 i).toNat ≠ some cell)
    (copied : writeIovecBytes k buffers bytes = some dst) : memLoad dst p 64 = memLoad k p 64 := by
  induction buffers generalizing k bytes with
  | nil => cases copied; rfl
  | cons b bs ih =>
    cases bytes with
    | nil => cases copied; rfl
    | cons byte bytes =>
      obtain ⟨task,ht⟩ : ∃ task, k.currentTask? = some task := by
        cases h : k.currentTask? with
        | none => simp [KernelData.currentSpace?,h] at currentSpaceFound
        | some _ => exact ⟨_,rfl⟩
      have hs : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?,ht,Option.bind_some] using currentSpaceFound
      have len : ((byte::bytes).take b.length).length ≤ b.length := List.length_take_le ..
      have eq := copyToUser_of_noFile (bytes := (byte::bytes).take b.length) ht hs
        ((nofile b List.mem_cons_self).sub (Nat.le_refl _) (by omega))
      simp only [writeIovecBytes,eq] at copied
      cases wrote : sp.writeBytes k.backing b.address ((byte::bytes).take b.length) with
      | none => simp [wrote] at copied
      | some backing =>
        simp only [wrote,Option.map_some] at copied
        rw [ih (k := {k with backing}) currentSpaceFound (fun b hb => nofile b (List.mem_cons_of_mem _ hb))
          (fun b hb => apart b (List.mem_cons_of_mem _ hb)) copied]
        apply memLoad_congr
        intro i hi
        change i < 8 at hi
        have point : (p+BitVec.ofNat 64 i).toNat < Memory.userLimit := by rw [toNat_add_ofNat low hi]; omega
        rw [memByte_kernel _ _ point,memByte_kernel _ _ point]
        have place : Memory.space k = sp := by simp only [Memory.space,currentSpaceFound,Option.getD_some]
        change Memory.byte (Memory.space k) backing _ = Memory.byte (Memory.space k) k.backing _
        rw [place]
        exact byte_writeBytes_other wrote fun j hj => apart b List.mem_cons_self j (by omega) i hi

private theorem readv_effects {k dst : KernelData} {code : X86.UserProcess.CodeMap} {table : FileTable}
    {c : Readv.Context k table} {value iov}
    (hkvm : NoKvm k) (currentSpaceFound : k.currentSpace? = some c.space)
    (safe : ∀ b ∈ iov, NoFilePages c.space b.address b.length ∧ CodeApart k code c.space b.address b.length)
    (clamp : Clamped iov maxRwCount c.iovecs.buffers) (h : ReadvTransferOutcome k c value dst) :
    VectorReadEffects code k iov dst := by
  have fields (b) (hb : b ∈ c.iovecs.buffers) :
      NoFilePages c.space b.address b.length ∧ CodeApart k code c.space b.address b.length := by
    obtain ⟨orig,ho,eq,le,_⟩ := clamp.source hb
    obtain ⟨nf,apart⟩ := safe orig ho
    rw [eq] at nf apart
    exact ⟨nf.sub (Nat.le_refl _) (by omega),apart.sub (Nat.le_refl _) (by omega)⟩
  have nf := fun b hb => (fields b hb).1
  have off := fun b hb => (fields b hb).2
  have arm := h.armedCount currentSpaceFound nf
  have mem := h.memory currentSpaceFound nf off
  have live := h.noKvm hkvm currentSpaceFound nf
  have readOut {bytes copied} (copy : writeIovecBytes k c.iovecs.buffers bytes = some copied)
      (p : BitVec 64) (low : p.toNat+8 ≤ Memory.userLimit)
      (separate : ∀ b ∈ iov, Apart k (BitVec.ofNat 64 b.address) b.length p 8) :
      memLoad copied p 64 = memLoad k p 64 := by
    apply scatter_keeps_word currentSpaceFound low nf _ copy
    intro b hb j hj i hi cell loc
    obtain ⟨orig,ho,eq,le,cap⟩ := clamp.source hb
    have corr : (BitVec.ofNat 64 orig.address + BitVec.ofNat 64 j).toNat = b.address+j := by
      rw [eq]; simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    have spaceEq : Memory.space k = c.space := by simp only [Memory.space,currentSpaceFound,Option.getD_some]
    have ap := separate orig ho j (by omega) i hi cell
    simpa only [spaceEq,corr] using ap
      (by rw [spaceEq,corr]; exact loc)
  cases h with
  | failed => exact ⟨mem,rfl,rfl,arm,live,fun _ _ _ => rfl⟩
  | transferred success copied copy =>
    have word := readOut copy
    obtain ⟨backing,rfl,_⟩ := writeIovecBytes_memory currentSpaceFound nf off copy
    exact ⟨mem,rfl,rfl,arm,live,word⟩
  | stopped stopped copied copy =>
    have word := readOut copy
    obtain ⟨backing,rfl,_⟩ := writeIovecBytes_memory currentSpaceFound nf off copy
    by_cases zero : stopped.copied.val = 0
    · rw [ite_eq_left zero] at mem arm live ⊢; exact ⟨mem,rfl,rfl,arm,live,word⟩
    · rw [ite_eq_right zero] at mem arm live ⊢; exact ⟨mem,rfl,rfl,arm,live,word⟩

private theorem readv_raw (k : KernelData) (code : X86.UserProcess.CodeMap) (a : RawArguments) {iov} (ready : ReadvReady code k a iov)
    (allocated : ∀ b ∈ iov, ReadPrefixAllocated k b.address b.length)
    (atVector : IovecsAt k a.arg2 iov) (demand : Option (List Answer)) (cpu : CpuInfo) :
    RunsVector k (Readv.execute (Readv.Arguments.decode a)) demand (VectorReadEffects code k iov) cpu := by
  obtain ⟨table,tableFound,files⟩ := ready.table
  obtain ⟨sp,spaceFound,safe⟩ := ready.space
  have refl_ : VectorReadEffects code k iov k := ⟨⟨rfl,rfl,rfl,.of_backing rfl⟩,rfl,rfl,rfl,ready.kvm,fun _ _ _ => rfl⟩
  cases ent : table.descriptors.get? (a.arg1.setWidth 32).toNat with
  | none =>
    apply runsVector_const (value := Errno.EBADF.result) refl_ (by decide)
    intro answers
    simp only [Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,
      StateT.run_bind,StateT.run_get,pure_bind,tableFound,spaceFound,StateT.run_pure,
      descriptorContext_run_none k table _ _ ent]; rfl
  | some entry =>
    obtain ⟨file,openFound,ok⟩ := files entry ent
    cases access : file.readable? with
    | none =>
      apply runsVector_const (value := Errno.EBADF.result) refl_ (by decide)
      intro answers
      simp only [Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,
        StateT.run_bind,StateT.run_get,pure_bind,tableFound,spaceFound,StateT.run_pure,
        descriptorContext_run k table _ entry file _ ent openFound,checkReadVector,access]; rfl
    | some readable =>
      obtain ⟨fid,md,isFile,metadataFound,kind⟩ := ok (by rw [access]; rfl)
      let d : DescriptorContext k table := ⟨_,entry,file,ent,openFound⟩
      let fc : FileContext k table := { d with file := fid, metadata := md, targetIsFile := isFile, metadataPresent := metadataFound }
      have check : checkReadVector "readv" d = pure (.ok ⟨readable.down⟩) := by
        simp only [checkReadVector,d,access,transferSupport,isFile]; rfl
      have metadata : fileContext? k d = some fc := by
        unfold fileContext?
        split
        · rename_i fid' found
          obtain rfl := OpenTarget.file.inj (found.symm.trans isFile)
          split
          · rename_i md' found'
            obtain rfl := Option.some.inj (found'.symm.trans metadataFound)
            rfl
          · rename_i absent; rw [metadataFound] at absent; contradiction
        all_goals rename_i unfound; rw [isFile] at unfound; cases unfound
      have noDev : gapOnDeviceNodeOrDevtmpfsFile "readv" md = pure () := by
        rcases kind with dir | ⟨reg,notDev,_⟩
        · simp only [gapOnDeviceNodeOrDevtmpfsFile,reachesDevtmpfsFile,dir,show (FileKind.directory != .directory) = false from rfl,Bool.and_false,Bool.false_and]; rfl
        · simp only [gapOnDeviceNodeOrDevtmpfsFile,reg,notDev]; rfl
      have dispatched : FileOperations.readv d sp a.arg2 (a.arg3.setWidth 32) =
          (Outcome.returns <$> Readv.executeFile d sp a.arg2 (a.arg3.setWidth 32)) := by
        simp only [FileOperations.readv,d,isFile]
      have dispatchedRun (answers : List Answer) :
          (Readv.execute (Readv.Arguments.decode a)).run ⟨k,answers,[],some [],cpu⟩ =
          (Outcome.returns <$> Readv.executeFile d sp a.arg2 (a.arg3.setWidth 32)).run ⟨k,answers,[],some [],cpu⟩ := by
        simp only [Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,
          StateT.run_bind,StateT.run_get,pure_bind,tableFound,spaceFound,StateT.run_pure,
          descriptorContext_run k table _ entry file _ ent openFound]
        change ((checkReadVector "readv" d).run _) >>= _ = _
        rw [check]; exact congrArg (fun body : SysM Syscalls.Outcome => body.run ⟨k,answers,[],some [],cpu⟩) dispatched
      obtain ⟨answers,asked,h⟩ := vector_import_run atVector spaceFound demand cpu
      refine ⟨answers,asked,?_⟩
      rw [dispatchedRun, StateT.run_map]
      have okBind : ∀ {α β : Type} (v : α) (f : α → Except Stop β), (Except.ok v >>= f) = f v := fun _ _ => rfl
      have errBind : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β), (Except.error e >>= f) = .error e := fun _ _ => rfl
      rcases h with ⟨fixed,err,ng,rejected⟩ | ⟨result,rest,good,importRestart,drained,ran⟩
      · exact .inl ⟨fixed,err,ng,by
          simp only [Readv.executeFile,ready.count,StateT.run_bind,rejected,errBind] <;> rfl⟩
      cases result with
      | failed e =>
        exact .inr ⟨e.result,k,rest,importRestart e rfl,refl_,drained,by simp only [Readv.executeFile,ready.count,StateT.run_bind,ran,okBind]; rfl⟩
      | empty =>
        exact .inr ⟨0,k,rest,by decide,refl_,drained,by simp only [Readv.executeFile,ready.count,StateT.run_bind,ran,okBind]; rfl⟩
      | imported imp =>
        obtain ⟨hi,nz,fixed⟩ := good imp rfl
        have ⟨clamp,lim⟩ := import_clamped hi
        have nodev : gapOnDeviceNodeOrDevtmpfsFile "readv" fc.metadata = pure () := noDev
        have fileRead : fc.openFile.readable? = some readable := access
        simp only [Readv.executeFile,ready.count,StateT.run_bind,ran,okBind,metadata,nodev,pure_bind,fileRead]
        cases bound : transferRange? fc.openFile.offset imp.request with
        | none => exact .inr ⟨Errno.EINVAL.result,k,rest,by decide,refl_,drained,rfl⟩
        | some valid =>
          let ctx : Readv.Context k table := {fc with space := sp, iovecs := imp, readable := readable.down, rangeValid := valid.down}
          have kindEq : fc.metadata.kind = md.kind := rfl
          rcases kind with dir | ⟨reg,notDev,direct,size,pages,contents,sep⟩
          · exact .inr ⟨Errno.EISDIR.result,k,rest,by decide,refl_,drained,
              by simp only [gapOnDirectTransfer,kindEq,dir]; rfl⟩
          have reg' : ctx.toTransfer.kind = .regular := reg
          have contents' : k.fileSystem.contents.get? ctx.toTransfer.file = some (.known size pages) := contents
          let regular : ReadIovecRegularContext k ctx.toTransfer := ⟨size,pages,reg',contents',_,rfl⟩
          have regularFound : readIovecRegularContext? k ctx.toTransfer = some regular := by
            unfold readIovecRegularContext?
            split
            · split <;> rename_i h <;> rw [contents'] at h <;> cases h <;> rfl
            all_goals rename_i h; rw [reg'] at h; cases h
          have separate : regular.destinationFollowsSource = false := by
            let there : ReadIovecRegularContext k ⟨sp,fid,.regular,imp,file.offset⟩ :=
              ⟨regular.size,regular.pages,rfl,regular.contentsPresent,_,rfl⟩
            exact sep sp spaceFound imp hi nz there
          have passed := checkIovecsAccess_run_of_ok (growths := some []) (cpu := cpu) k .write imp.buffers
            (transferBound imp.request (size-file.offset) imp.request) rest
            (clamp.buffers ready.buffers (by dsimp only [transferBound]; omega))
          have accessOk : regular.checkDestination.run ⟨k,rest,[],some [],cpu⟩ =
              .ok ((),⟨k,rest,[],some [],cpu⟩) := passed
          dsimp only [ctx] at regularFound
          dsimp only
          have direct' : fc.openFile.hasFlag OpenFlags.O_DIRECT = false := direct
          simp only [gapOnDirectTransfer,kindEq,reg,direct',Bool.true_and,Bool.false_and,
            show (FileKind.regular == .regular) = true from rfl,
            show (FileKind.regular == .directory) = false from rfl,pure_bind,
            regularFound,Option.any_some,separate,Bool.false_eq_true,↓reduceIte,StateT.run_bind,accessOk,okBind]
          rcases readv_choice_answers (growths := some []) (cpu := cpu) k ctx regular rest with ⟨err,kind,refused⟩ | ⟨choice,left,choiceRun⟩
          · refine .inl ⟨fixed, err, ?_, by rw [refused]; rfl⟩
            rcases kind with rfl | rfl <;> exact fun _ _ _ _ => nofun
          obtain ⟨task, htask⟩ : ∃ task, k.currentTask? = some task := by
            cases found : k.currentTask? with
            | none => simp [KernelData.currentSpace?, found] at spaceFound
            | some task => exact ⟨task, rfl⟩
          have hspace : k.space? task.space = some ctx.space := by
            simpa [KernelData.currentSpace?, htask] using spaceFound
          have imported (b) (hb : b ∈ ctx.iovecs.buffers) :
              NoFilePages ctx.space b.address b.length ∧ WritablePrefixAllocated k b.address b.length := by
            obtain ⟨orig,ho,eq,le,_⟩ := clamp.source hb
            have nf := (safe orig ho).1
            have al := allocated orig ho
            rw [eq] at nf al
            exact ⟨nf.sub (Nat.le_refl _) (by omega), al.writable_of_le le⟩
          obtain ⟨val,dst,out,effect⟩ := readv_effect_every (growths := some []) (cpu := cpu) k ctx choice left
            htask hspace (fun b hb => (imported b hb).1) (fun b hb => (imported b hb).2)
          exact .inr ⟨val,dst,left,out.restart,readv_effects ready.kvm spaceFound safe clamp out,(fun eq => by simp [eq] at fixed),by
            rw [choiceRun, okBind, effect] <;> rfl⟩

private theorem readv_ready_phase {code k k' t a iov} (hc : k.current = some t) (ph : PhaseChanged k k' t)
    (r : ReadvReady code k a iov) : ReadvReady code k' a iov := by
  have hs := (PhaseChanged.memory ph hc).1
  obtain ⟨task,phase,ht,_,_,rfl⟩ := ph
  have ct : k.currentTask? = some task := by simp [KernelData.currentTask?,hc,ht]
  have ct' : (k.setTask t {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?,hc,task?_setTask]
  have table : (k.setTask t {task with phase}).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?,ct,ct']; rfl
  obtain ⟨tab,found,files⟩ := r.table
  obtain ⟨sp,currentSpaceFound,safe⟩ := r.space
  refine ⟨⟨tab,table.trans found,?_⟩,⟨sp,hs.trans currentSpaceFound,safe⟩,r.count,
    (fun range => (r.vector range).setPhase hc ht phase),r.buffers.setPhase hc ht phase,⟨r.kvm.files,r.kvm.vms⟩⟩
  intro e he
  obtain ⟨f,hf,ok⟩ := files e he
  refine ⟨f,hf,fun readable => ?_⟩
  obtain ⟨id,md,target,mdFound,kind⟩ := ok readable
  refine ⟨id,md,target,mdFound,kind.imp_right ?_⟩
  rintro ⟨reg,fs,direct,size,pages,contents,sep⟩
  refine ⟨reg,fs,direct,size,pages,contents,?_⟩
  intro space hsp imp hi nz regular
  exact sep space (hs.symm.trans hsp) imp hi nz ⟨regular.size,regular.pages,rfl,regular.contentsPresent,_,rfl⟩

open Readv.Generated.Fn.readv in
@[vm_spec "readv"]
theorem readv_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "readv" = some ⟨fn,π⟩) (placed : code.Placed π img.code)
    (_linked : readvEnv.Linked π img.code) (holds : readvEnv.HoldsCalls img π) :
    SatisfiesCalls img "readv" (readvSpec img.code) := by
  have hf : img.func "readv" = some (ir π) := Image.func_of_entry entry
  obtain ⟨⟨cp,ret,_⟩,cap,bounded⟩ := holds
  refine fun _ => ⟨10+(1+callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0+1+(3+cap+0)),?_⟩
  rintro ⟨_,_,iov⟩ v m _ ⟨rfl,rfl,w,paths⟩ stack
  let start : Thread KernelData := ⟨"readv",0,0,⟨v,b0 π,m⟩,stack⟩
  have enter : Thread.enterFn img "readv" v m stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start,enter,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let link := π.pc code 10
  let a := readvArguments v
  have placedLow := w.codeLow _ (placed.instr_bytes (j := 10) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))
  suffices ok : VectorCallReady img v m link 19 a by
    obtain ⟨P, O, admitted, kept⟩ := ok
    let c := ioCpCall v m link 19 a P O
    obtain ⟨saved,frame,cs,args,pushed,_,_,w24,w32⟩ := ioCp_frame w link 19 a P O rfl ⟨rfl,rfl,rfl⟩
    have nr : c.number = Syscalls.Files.Readv.number := by
      change (19 : BitVec 64) &&& 0xffffffff = Syscalls.Files.Readv.number
      decide +kernel
    apply vector_segment (L := L) (S := readvSpec img.code) (ctx := ⟨v,m,iov⟩) (start := start)
      w taskEntry.current taskEntry.alone enter hf (by change 10 ≤ 10; decide) (readv_syscallRetTail _ π) cp ret bounded admitted saved cs frame
      (fun _ h => ⟨link,h⟩) pushed
    · rw [Thread.blockStep_enter hf,b0_eval]; dsimp only
      rw [ite_eq_left w24,ite_eq_left w32]; rfl
    · exact kept
    · intro out rs; rw [nr,args]; rfl
  rcases paths with early | ⟨arr,ap,buffers,ready,allocated⟩
  · exact vectorEarly_callReady (write := false) w early (by simpa [link] using placedLow) rfl ⟨rfl,rfl,rfl⟩
  let P := fun k => ReadvReady img.code k a iov ∧ IovecsAt k a.arg2 iov ∧ Memory.space k = Memory.space m ∧
    ∀ b ∈ iov, ReadPrefixAllocated k b.address b.length
  let O := fun k (value : BitVec 64) dst => VectorReadEffects img.code k iov dst ∧
    Memory.space k = Memory.space m ∧ Errno.restartCode? value = none
  let c := ioCpCall v m link 19 a P O
  obtain ⟨_,frame,cs,args,pushed,word,retSlot,_,_⟩ := ioCp_frame w link 19 a P O rfl ⟨rfl,rfl,rfl⟩
  have nr : c.number = Syscalls.Files.Readv.number := by
    change (19 : BitVec 64) &&& 0xffffffff = Syscalls.Files.Readv.number
    decide +kernel
  let ptr := v[4].get 64
  have frameLow : (ptr - 32).toNat + 32 ≤ Memory.userLimit := w.frame.1.1
  have cpLow : (ptr - 32).toNat + 8 ≤ Memory.userLimit := by omega
  have at0 := frame_offset frameLow 0 (by decide)
  change (ptr - 0).toNat = (ptr - 32).toNat + 32 at at0
  rw [show ptr - 0 = ptr from BitVec.sub_zero ptr] at at0
  have retLow : ptr.toNat + 8 ≤ Memory.userLimit := w.ret.1
  have stackLow : (ptr - 32).toNat + 40 ≤ Memory.userLimit := by omega
  have splitStack (b) (hb : b ∈ iov) :
      Apart m (BitVec.ofNat 64 b.address) b.length (ptr-32) 8 ∧
      Apart m (BitVec.ofNat 64 b.address) b.length ptr 8 := by
    have ap := (buffers b hb).1
    change Apart m _ _ (ptr-32) 40 at ap
    exact ⟨ap.sub stackLow (Nat.le_refl _) (by omega),ap.sub stackLow (by omega) (by omega)⟩
  have raw {k k' t} (hc : k.current = some t) (r : P k) (ph : PhaseChanged k k' t) (demand : Option (List Answer)) :
      ∃ answers, (∀ fixed, demand = some fixed → answers = fixed) ∧
        ((demand.isSome ∧ ∃ err, Syscalls.execute k' Readv.number a answers profileCpu = .error (.input err)) ∨
          ∃ val dst, O k' val dst ∧ Syscalls.execute k' Readv.number a answers profileCpu = .ok ⟨.returns val,dst,[]⟩) := by
    have moved := readv_ready_phase hc ph r.1
    have ⟨sp,bk⟩ := PhaseChanged.memory ph hc
    have ⟨space,found,_⟩ := moved.space
    have present : k'.currentTask?.isSome = true := by
      cases ht : k'.currentTask? with
      | none => simp [KernelData.currentSpace?,ht] at found
      | some _ => rfl
    have allocated' : ∀ b ∈ iov, ReadPrefixAllocated k' b.address b.length :=
      fun b hb s hs store hn => r.2.2.2 b hb s (sp.symm.trans hs) store
        (hn.trans (congrArg BackingStore.nextPage bk))
    have ran := readv_raw k' img.code a moved allocated' (iovecs_memory r.2.1 sp bk) demand profileCpu
    obtain ⟨answers,asked,bad | out⟩ := vector_completed ran (fun dst eff => by
      have ht : dst.task? = k'.task? := funext fun _ => by simp only [KernelData.task?,eff.memory.2.1]
      exact ⟨eff.kvm.allKvmReferenced,by rw [KernelData.currentTask?,eff.memory.1,ht]; exact present⟩)
    · exact ⟨answers,asked,.inl bad⟩
    · obtain ⟨val,dst,⟨restart,eff⟩,ran⟩ := out
      exact ⟨answers,asked,.inr ⟨val,dst,⟨eff,(congrArg (fun z => z.getD {}) sp).trans r.2.2.1,restart⟩,ran⟩⟩
  have cpReady : SyscallCpOk img.code c := by
    constructor
    · exact ⟨ready _ frame,iovecs_frame arr ap frame,frame.space,
        fun b hb => ((allocated b hb).memStore _ (0 : BitVec 64)).memStore _ link⟩
    · obtain ⟨b,eq⟩ := frame.1
      change CallsReady c.mem; rw [eq]; exact w.ready.withBacking
    · intro k f tim st d time found target due h
      exact ⟨readvReadyKept _ _ _ _ _ _ _ _ _ found target due h.1,h.2.1,h.2.2.1,
        fun b hb => (h.2.2.2 b hb).expiredKernel f st d time⟩
    · intro k k' t hc r _ ph answers
      obtain ⟨_,asked,out⟩ := raw hc r ph (some answers)
      obtain rfl := asked answers rfl
      rw [nr,args]
      exact out.imp And.right id
    · intro k k' t hc r _ ph
      obtain ⟨answers,_,bad | ok⟩ := raw hc r ph none
      · cases bad.1
      · rw [nr,args]; exact ⟨answers,ok⟩
    · exact fun _ _ _ out => out.1.memory
    · exact fun _ _ _ out => out.1.processes
    · exact fun _ _ _ out => out.2.2
    · exact fun _ _ _ out => Nat.le_of_eq out.1.armed
    · intro k val dst out
      rw [cs]
      exact out.1.load _ cpLow fun b hb => Apart.of_space out.2.1 (splitStack b hb).1
    · exact word
    · exact retSlot
    · rw [pushed]; simpa [link] using placedLow
  refine ⟨P,O,cpReady,?_⟩
  intro k val dst out
  refine ⟨out.1.memory.1,out.1.space,?_⟩
  rintro addr (rfl | rfl)
  · exact out.1.load _ retLow fun b hb => Apart.of_space out.2.1 (splitStack b hb).2
  · exact out.1.load _ w.fs.1 fun b hb => Apart.of_space out.2.1 (buffers b hb).2

end LinuxUserProofs.Musl
