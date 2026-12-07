import X86Proofs.Instructions.Call.Form
import X86Proofs.Instructions.Push.Form
import X86Proofs.Instructions.Push.Generated.Imm8.Form
import X86Proofs.Step.Wrapper

namespace LinuxUserProofs

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

set_option backward.isDefEq.lazyWhnfCore false

theorem specM_bind_run_error {exception state α β : Type}
    (a : X86.Runtime.SpecM exception state α)
    (b : α → X86.Runtime.SpecM exception state β) {s t : state}
    {e : X86.Runtime.Error exception} (h : a.run s = (.error e, t)) :
    (a >>= b).run s = (.error e, t) :=
  X86Proofs.specM_bind_run_error a b h

variable {σ : Type} [PhysicalMemory σ]
  [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ]
  [Bindings] [MemoryModel σ] [DataModel σ]

noncomputable def pushLinear (s : X86.State σ) (rsp : BitVec 64) : Address_Translation :=
  { (linearAddressFromOracle s.oracle s.DS s.CPL (rsp - 8)).1 with
    translation_cpl := X86.Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) }

def beforeStackTranslation (s : X86.State σ) : X86.State σ :=
  { s with oracle := oracleSkip s.oracle 336 }

theorem pushStack_translation_fault
    (s : X86.State σ) (h : DataModel.DataReady s) (hss : s.SS.is_stack = some true)
    (rsp v : BitVec 64) (hlow : (rsp - 8).toNat + 8 ≤ memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u : X86.State σ)
    (htr : (Translate_Linear_To_Physical.interpreted (pushLinear s rsp) .Memory_Write).run
      (beforeStackTranslation s) = (.error e, u)) :
    (Push_Stack s.SS rsp s.CS 64 64 v).run s = (.error e, u) :=
  pushStack_translation_error s h hss rsp v hlow e u htr

omit [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] in
theorem push_operation_fault (s : X86.State σ) (v : BitVec 64)
    (e : X86.Runtime.Error X86.Exception) (u : X86.State σ)
    (hpush : (Push_Stack s.SS (stackPtr s) s.CS 64 64 v).run s = (.error e, u)) :
    (X86.Instructions.Operations.PUSH 64 v).run s = (.error e, u) :=
  push_operation_error s v e u hpush

theorem call_operation_rel_fault [StackModel σ]
    (t : X86.State σ) (ctx : Instruction_Context) (off : BitVec 64)
    (h : DataModel.DataReady t) (hmode : In64BitMode t)
    (htarget : (BitVec.add t.Next_IP off).toNat < memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u : X86.State σ)
    (hpush : (Push_Stack t.SS (stackPtr t) t.CS 64 64 t.Next_IP).run t = (.error e, u)) :
    (X86.Instructions.Operations.CALL_NEAR 64 ctx off true false false).run t =
      (.error e, u) :=
  call_operation_rel_error t ctx off h hmode htarget e u hpush

theorem call_operation_abs_fault [StackModel σ]
    (t : X86.State σ) (ctx : Instruction_Context) (target : BitVec 64) (noTrack : Bool)
    (h : DataModel.DataReady t)
    (htarget : target.toNat < memoryLimit σ) (e : X86.Runtime.Error X86.Exception) (u : X86.State σ)
    (hpush : (Push_Stack t.SS (stackPtr t) t.CS 64 64 t.Next_IP).run t = (.error e, u)) :
    (X86.Instructions.Operations.CALL_NEAR 64 ctx target false true noTrack).run t =
      (.error e, u) :=
  call_operation_abs_error t ctx target noTrack h htarget e u hpush

theorem call_rel32_form_fault [StackModel σ]
    (u v : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (disp : BitVec 32) (hlock : ctx.lock_prefix_present = false)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hfetch : (Mem_Fetch ip 32).run u = (.ok disp, v)) (hmode : In64BitMode v)
    (h : DataModel.DataReady v)
    (htarget : (BitVec.add (BitVec.add ip 4#64) (disp.signExtend 64)).toNat < memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u' : X86.State σ)
    (hpush : (Push_Stack (withNextIP v (BitVec.add ip 4#64)).SS (stackPtr (withNextIP v (BitVec.add ip 4#64))) (withNextIP v (BitVec.add ip 4#64)).CS 64 64 (BitVec.add ip 4#64)).run
      (withNextIP v (BitVec.add ip 4#64)) = (.error e, u')) :
    (X86.Instructions.CALL_NEAR_RELBRd ip ctx).run u =
      (.error e, u') :=
  call_rel32_form_error u v ip ctx disp hlock hrex2 hfetch hmode h htarget e u' hpush

theorem call_r_form_fault [StackModel σ] (t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (rm : BitVec 3) (hmode64 : ctx.is_mode64 = true)
    (hlock : ctx.lock_prefix_present = false) (hmode : In64BitMode t) (h : DataModel.DataReady t)
    (htarget : ((Operand.reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm) : Operand 64).read t).toNat <
      memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u' : X86.State σ)
    (hpush : (Push_Stack (withNextIP t ip).SS (stackPtr (withNextIP t ip)) (withNextIP t ip).CS 64 64 (ip)).run
      (withNextIP t ip) = (.error e, u')) :
    (X86.Instructions.CALL_NEAR_GPRv ip ctx rm).run t =
      (.error e, u') :=
  call_r_form_error t ip ctx rm hmode64 hlock hmode h htarget e u' hpush

theorem call_m_seg_form_fault [StackModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hmode64 : ctx.is_mode64 = true) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (h : DataModel.DataReady t) (hread : DataReadable t lin 8)
    (htarget : ((Operand.mem lin : Operand 64).read t).toNat < memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u' : X86.State σ)
    (hpush : (Push_Stack (withNextIP (dataAccess t "load") next).SS (stackPtr (withNextIP (dataAccess t "load") next)) (withNextIP (dataAccess t "load") next).CS 64 64 (next)).run
      (withNextIP (dataAccess t "load") next) = (.error e, u')) :
    (X86.Instructions.CALL_NEAR_MEMv ip ctx mod rm).run s =
      (.error e, u') :=
  call_m_seg_form_error s t ip ctx mod rm hmode64 haddr hlock off next addr seg isRip hea hrip lin
    hseg h hread htarget e u' hpush

omit [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] in
theorem push_r_form_fault (t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (opcode : BitVec 8)
    (hmode64 : ctx.is_mode64 = true) (hosz : ctx.osz_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (hmode : In64BitMode t)
    (e : X86.Runtime.Error X86.Exception) (u : X86.State σ)
    (hpush : (X86.Instructions.Operations.PUSH 64
      ((Operand.reg (gprNumber ctx.rex_b4 ctx.rex_b3 (opcode.extractLsb' 0 3)) : Operand 64).read t)).run
      (withNextIP t ip) = (.error e, u)) :
    (X86.Instructions.PUSH_GPRv_50_0 ip ctx opcode).run t = (.error e, u) :=
  push_r_form_error t ip ctx opcode hmode64 hosz hlock hmode e u hpush

omit [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] in
theorem push_imm8_form_fault (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (imm : BitVec 8)
    (hmode64 : ctx.is_mode64 = true) (hosz : ctx.osz_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false)
    (hfetch : (Mem_Fetch ip 8).run s = (.ok imm, t))
    (e : X86.Runtime.Error X86.Exception) (u : X86.State σ)
    (hpush : (X86.Instructions.Operations.PUSH 64 (imm.signExtend 64)).run
      (withNextIP t (ip + 1)) = (.error e, u)) :
    (X86.Instructions.PUSH_IMMb ip ctx).run s = (.error e, u) :=
  push_imm8_form_error s t ip ctx imm hmode64 hosz hlock hfetch e u hpush

omit [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [Bindings] [MemoryModel σ] [DataModel σ] in
theorem beforeStackTranslation_gpr (s : X86.State σ) :
    (beforeStackTranslation s).GPR = s.GPR := rfl

omit [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [Bindings] [MemoryModel σ] [DataModel σ] in
theorem beforeStackTranslation_external (s : X86.State σ) :
    (beforeStackTranslation s).external = s.external := rfl

end LinuxUserProofs
