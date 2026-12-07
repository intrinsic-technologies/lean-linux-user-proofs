import LinuxUserProofs.Platform.Fetch
import LinuxUserProofs.Step.Tasks
import X86Proofs.Step.Exception
import X86Proofs.Step.Prefix

namespace LinuxUserProofs.Platform.TrapDelivery

open LinuxUser LinuxUser.Machine X86 X86.Runtime X86.Helpers X86Proofs

def record (s : KernelState) (task : Task) (vector : Int) (error : BitVec 32) (hasCode : Bool) : Trap :=
  ⟨vector.toNat, if hasCode then some (error.setWidth 64) else none,
    if vector == PF_Exception then s.CR2 else task.signalFault.cr2⟩

theorem hardware (s : KernelState) (tid : Tid) (task : Task) (vector : Int) (error : BitVec 32)
    (flags : BitVec 64) (hasCode : Bool) (range : (decide (0 ≤ vector) && decide (vector < 256)) = true)
    (cpl : s.CPL = 3) (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (user : task.phase = .user)
    (saved : (Flags_To_Save_On_Exception .Hardware_Exception vector).run s = (.ok flags, s))
    (code : (Should_Push_Error_Code .Hardware_Exception vector).run s = (.ok hasCode, s)) :
    (Machine.Platform.deliver .Hardware_Exception vector error s.RIP).run s =
      (.ok (), { s with
        RFLAGS := flags
        Branch_Taken := true
        external := s.external.setTask tid {task with phase := .trapped (record s task vector error hasCode)} }) := by
  unfold Machine.Platform.deliver
  simp only [assert_eq_ite, range, ite_true, pure_bind, SpecMRun.run_bind, Fetch.run_get,
    cpl, show ((3 : Int) != 3) = false from rfl, Bool.false_eq_true, ite_false,
    show (Vectored_Event_Type.Hardware_Exception != .Hardware_Exception &&
      Vectored_Event_Type.Hardware_Exception != .Software_Exception_INT3_Or_INTO) = false from rfl,
    current, found, user, saved, code]
  rw [← cpl]
  rfl

theorem delivered_trap_address {s u : KernelState} {tid : Tid} {task : Task}
    {event : Vectored_Event_Type} {vector : Int} {error : BitVec 32} {ip : BitVec 64}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (delivery : (LinuxUser.Machine.Platform.deliver event vector error ip).run s = (.ok (), u)) :
    ∃ trap, u.external.task? tid = some {task with phase := .trapped trap} ∧
      trap.vector = vector.toNat ∧
      trap.cr2 = (if vector == PF_Exception then s.CR2 else task.signalFault.cr2) := by
  unfold LinuxUser.Machine.Platform.deliver at delivery
  simp only [assert_eq_ite] at delivery
  split at delivery
  case isFalse => cases delivery
  simp only [pure_bind, SpecMRun.run_bind, LinuxUserProofs.Platform.Fetch.run_get] at delivery
  split at delivery
  · cases delivery
  split at delivery
  · cases delivery
  simp only [current, found] at delivery
  have user : task.phase = .user := by
    cases phase : task.phase <;> first | rfl | (simp only [phase] at delivery; cases delivery)
  simp only [user] at delivery
  simp only [SpecMRun.run_bind] at delivery
  rcases hf : (Flags_To_Save_On_Exception event vector).run s with ⟨val, mid⟩
  cases val with
  | error => simp only [hf] at delivery; cases delivery
  | ok flags =>
    simp only [hf] at delivery
    rcases hc : (Should_Push_Error_Code event vector).run mid with ⟨code, last⟩
    cases code with
    | error => simp only [hc] at delivery; cases delivery
    | ok code =>
      simp only [hc] at delivery
      have after := congrArg Prod.snd delivery
      change _ = u at after
      rw [← after]
      let trap := record s task vector error code
      refine ⟨trap, ?_, rfl, rfl⟩
      change (last.external.setTask tid {task with phase := .trapped trap}).task? tid = _
      simp [task?_setTask]

end LinuxUserProofs.Platform.TrapDelivery

namespace LinuxUserProofs.EngineProjection

open LinuxUser X86 X86.Helpers X86.Runtime X86Proofs

inductive DeliveryOutcome where
  | failure (reason : Error X86.Exception)
  | trapped (flags : BitVec 64) (trap : Trap)

def DeliveryOutcome.result (out : DeliveryOutcome) (s : KernelState) (tid : Tid) (t : Task) (ip : BitVec 64) :
    Except (Error X86.Exception) Unit × KernelState :=
  match out with
  | .failure e => (.error e, s)
  | .trapped flags trap => (.ok (), {s with
      RIP := ip, RFLAGS := flags, Branch_Taken := true,
      external := s.external.setTask tid {t with phase := .trapped trap}})

private theorem saved_flags {j s : KernelState} (event : Vectored_Event_Type) (vector : Int)
    (valid : inRange vector 0 255 = true) (flags : j.RFLAGS = s.RFLAGS)
    (debug : j.Execution_Debug_Cause = s.Execution_Debug_Cause)
    (rep : j.Repeat_String_Operation = s.Repeat_String_Operation) :
    ∃ r, (Flags_To_Save_On_Exception event vector).run j = (r, j) ∧
      (Flags_To_Save_On_Exception event vector).run s = (r, s) := by
  unfold Flags_To_Save_On_Exception
  simp only [assert_of_true valid, pure_bind]
  cases event
  all_goals repeat' first
    | exact ⟨_, rfl, rfl⟩
    | simp (config := { failIfUnchanged := true }) only [SpecMRun.run_bind, Platform.Fetch.run_get, flags, debug, rep, specM_pure_run]
    | split

theorem paired_deliver {j s : KernelState} {tid : Tid} {jt st : Task}
    (jc : j.external.current = some tid) (sc : s.external.current = some tid)
    (jl : j.external.task? tid = some jt) (sl : s.external.task? tid = some st)
    (ju : jt.phase = .user) (su : st.phase = .user) (jp : j.CPL = 3) (sp : s.CPL = 3)
    (jm : Current_Mode.run j = (.ok .IA32e_Mode, j)) (sm : Current_Mode.run s = (.ok .IA32e_Mode, s))
    (flags : j.RFLAGS = s.RFLAGS) (debug : j.Execution_Debug_Cause = s.Execution_Debug_Cause)
    (rep : j.Repeat_String_Operation = s.Repeat_String_Operation)
    (event : Vectored_Event_Type) (vector : Int) (error : BitVec 32) (ip : BitVec 64)
    (fault : vector = PF_Exception → j.CR2 = s.CR2)
    (history : vector ≠ PF_Exception → jt.signalFault.cr2 = st.signalFault.cr2) :
    ∃ out : DeliveryOutcome, (Machine.Platform.deliver event vector error ip).run j = out.result j tid jt ip ∧
      (Machine.Platform.deliver event vector error ip).run s = out.result s tid st ip := by
  unfold Machine.Platform.deliver
  simp only [assert_eq_ite]
  split
  · rename_i valid
    have range : inRange vector 0 255 = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
      simp [inRange, valid.1, show vector ≤ 255 by omega]
    obtain ⟨r, jf, sf⟩ := saved_flags event vector range flags debug rep
    have jcode := shouldPushErrorCode_run j event vector range jm
    have scode := shouldPushErrorCode_run s event vector range sm
    simp only [pure_bind, SpecMRun.run_bind, Platform.Fetch.run_get, jp, sp, bne_self_eq_false,
      Bool.false_eq_true, ite_false, jc, sc, jl, sl, ju, su]
    split
    · exact ⟨.failure _, rfl, rfl⟩
    simp only [SpecMRun.run_bind, jf, sf]
    cases r with
    | error why => exact ⟨.failure why, rfl, rfl⟩
    | ok f =>
      simp only [jcode, scode]
      have address : (if vector == PF_Exception then j.CR2 else jt.signalFault.cr2) =
          (if vector == PF_Exception then s.CR2 else st.signalFault.cr2) := by
        by_cases pf : vector = PF_Exception <;> simp [*]
      refine ⟨.trapped f ⟨_, _, _⟩, rfl, ?_⟩
      simp only [DeliveryOutcome.result, address]
      rfl
  · exact ⟨.failure _, rfl, rfl⟩

private theorem mode_of_supported {u : KernelState} (ok : Machine.Platform.supported u = true) :
    u.CPL = 3 ∧ Current_Mode.run u = (.ok .IA32e_Mode, u) := by
  simp only [Machine.Platform.supported, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cpl, pe⟩, pg⟩, _⟩, lma⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
  exact ⟨cpl, currentMode_run u ⟨pe, pg⟩ lma⟩

theorem paired_deliver_of_context {j s : KernelState} {tid : Tid} {jt st : Task}
    (jc : j.external.current = some tid) (sc : s.external.current = some tid)
    (jl : j.external.task? tid = some jt) (sl : s.external.task? tid = some st)
    (ju : jt.phase = .user) (su : st.phase = .user)
    (jp : Machine.Platform.supported j = true) (sp : Machine.Platform.supported s = true)
    (cpu : Machine.ThreadContext.capture j = Machine.ThreadContext.capture s)
    (debug : j.Execution_Debug_Cause = s.Execution_Debug_Cause)
    (event : Vectored_Event_Type) (vector : Int) (error : BitVec 32) (ip : BitVec 64)
    (fault : vector = PF_Exception → j.CR2 = s.CR2)
    (history : vector ≠ PF_Exception → jt.signalFault.cr2 = st.signalFault.cr2) :
    ∃ out : DeliveryOutcome, (Machine.Platform.deliver event vector error ip).run j = out.result j tid jt ip ∧
      (Machine.Platform.deliver event vector error ip).run s = out.result s tid st ip := by
  obtain ⟨jpl, jm⟩ := mode_of_supported jp
  obtain ⟨spl, sm⟩ := mode_of_supported sp
  exact paired_deliver jc sc jl sl ju su jpl spl jm sm (congrArg Machine.ThreadContext.RFLAGS cpu)
    debug (congrArg Machine.ThreadContext.Repeat_String_Operation cpu) event vector error ip fault history

end LinuxUserProofs.EngineProjection
