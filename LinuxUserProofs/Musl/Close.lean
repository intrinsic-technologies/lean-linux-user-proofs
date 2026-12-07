import LinuxUserProofs.VM.Close
import LinuxUserProofs.Musl.Write
import LinuxUserProofs.Musl.Close.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.Close.Generated

def aioCloseSpec : FnSpec KernelData where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ Readable m (args[4].get 64) 8 ∧
    (memLoad m (args[4].get 64) 64).toNat < Memory.userLimit
  post c o := o.values[0] = ⟨64, ((c.1[7].get 64).setWidth 32).setWidth 64⟩ ∧
    o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    VM.RegistersKeptBut [0, 4] c.1 o.values ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧ o.store = c.2

@[vm_spec "__aio_close"]
theorem aioClose_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "__aio_close" = some ⟨Fn.__aio_close.fn, π⟩) :
    Satisfies img "__aio_close" aioCloseSpec := by
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, hrsp, hret⟩
  have hf : img.func "__aio_close" = some (Fn.__aio_close.ir π) := Image.func_of_entry entry
  refine ⟨_, ?out, (Thread.enterFn_of_func hf args mem []).trans
    (Thread.enter_of_blocks hf rfl args mem []), .done ?step, ?post⟩
  case step =>
    rw [Thread.blockStep_enter hf, Fn.__aio_close.b0_eval]
    simp only [hrsp, hret, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  case post => exact ⟨rfl, rfl, by program_kept_but, rfl, rfl⟩

theorem aioClose_bounded (img : Image KernelData) (π : Placement)
    (entry : img.entry "__aio_close" = some ⟨Fn.__aio_close.fn, π⟩) :
    PureCallBound img "__aio_close" aioCloseSpec (fun _ => 2) := by
  have hf : img.func "__aio_close" = some (Fn.__aio_close.ir π) := Image.func_of_entry entry
  apply PureCallBound.of_terminal_block hf
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, hrsp, hret⟩ t he v
  rw [Thread.enterFn_of_func hf, Thread.enter_of_blocks hf rfl] at he
  cases he
  rw [Thread.blockStep_enter hf, Fn.__aio_close.b0_eval]
  simp only [hrsp, hret, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
  exact fun h => nomatch h

def closeDepth : Nat := 48

def closeArguments (args : CFG.Values Value Reg.count) : RawArguments :=
  ⟨BitVec.signExtend 64 ((args[7].get 64).setWidth 32), 0, 0, 0, 0, 0⟩

def closeResult (value : BitVec 64) : BitVec 64 :=
  BitVec.signExtend 64 (if value.setWidth 32 = 0xfffffffc then 0 else value.setWidth 32)

def closeSpec (code : CodeMap) : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ WrapperEntry code args m closeDepth ∧
    ReadyKeptApart (fun k => CloseReady k (closeArguments args)) m [wrapperFrame args closeDepth]
  post c o rs := ∃ t s d value k', c.2.current = some t ∧ rs = [(s, d)] ∧
    CallsKeptApart c.2 s.external t id [wrapperFrame c.1 closeDepth] ∧
    CallReplied s d Syscalls.Files.Close.number (· = closeArguments c.1) value k' ∧
    CloseOutcome s.external (closeArguments c.1) value k' ∧
    WrapperReturned c.1 c.2 closeDepth (closeResult value) k' t o

def CloseDeployed (img : Image KernelData) : Prop :=
  WrapperDeployed img ∧ ∃ n, PureCallBound img "__aio_close" aioCloseSpec (fun _ => n)

@[vm_env "close"]
def closeEnv : VmEnvironmentFragment KernelData where
  deployment := some fun img _ => CloseDeployed img
  callees := [{ name := "__aio_close", sig := FnSig.abi, spec := fun _ _ => aioCloseSpec,
                source := ``aioClose_satisfies },
    syscallCpCallee, syscallRetCallee]

def CloseContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "close" = some ⟨Fn.close.fn, π⟩ →
    Fn.close.code.Placed π img.code →
    closeEnv.Linked π img.code → closeEnv.HoldsCalls img π →
    SatisfiesCalls img "close" (closeSpec img.code)

def CloseReadyKept : Prop :=
  ∀ a, ExpiryKeeps fun k => CloseReady k a

theorem closeReadyKept : CloseReadyKept :=
  fun _ _ file _ state deadline time _ _ _ ready =>
    closeReady_expiredKernel ready file state deadline time

example : Fn.close.code.relocs.map (·.sym) = ["__aio_close", "__syscall_cp", "__syscall_ret"] ∧
    Fn.__aio_close.code.relocs = [] := by decide

example : closeResult (-4) = 0 ∧ closeResult (-9) = -9 ∧ ErrorResult (closeResult (-9)) ∧
    closeResult 0 = 0 := by decide

example : closeResult 0x100000000 = 0 := by decide

end LinuxUserProofs.Musl
