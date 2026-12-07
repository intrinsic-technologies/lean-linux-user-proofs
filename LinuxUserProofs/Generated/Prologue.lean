import X86.Machine.Step

namespace LinuxUserProofs.Generated

open X86 X86.Runtime X86.Helpers

def resetPrologue {σ : Type} (s : X86.State σ) : X86.State σ :=
  { s with Execution_Debug_Cause := .Debug_No_Exception
           «FRED::Event_Delivery_In_Progress» := false
           Concurrent_Exception := { s.Concurrent_Exception with valid := false }
           Default_Error_Code := default
           Committed_To_Task_Switch := false
           Saving_Task_State_During_Task_Switch := false }

theorem step_resetPrologue [X86.Machine.Bindings] {σ : Type} [X86.Machine.PhysicalMemory σ]
    (s : X86.State σ) (translation : Translate_Linear_To_Physical.Semantics σ)
    (events : Handle_Vectored_Event.Semantics σ) :
    X86.Machine.step s translation events = X86.Machine.step (resetPrologue s) translation events :=
  rfl

end LinuxUserProofs.Generated
