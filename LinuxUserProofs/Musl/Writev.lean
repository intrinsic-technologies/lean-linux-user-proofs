import LinuxUserProofs.VM.Writev
import LinuxUserProofs.VM.Iovec
import LinuxUserProofs.Musl.Write
import LinuxUserProofs.Musl.Writev.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.Writev.Generated

def writevDepth : Nat := 32

def writevArguments (args : CFG.Values Value Reg.count) : RawArguments :=
  ⟨BitVec.signExtend 64 ((args[7].get 64).setWidth 32), args[6].get 64,
    BitVec.signExtend 64 ((args[2].get 64).setWidth 32), 0, 0, 0⟩

structure WritevReady (k : KernelData) (a : RawArguments) (iov : List Iovec) : Prop where
  table : ∃ table, k.currentFileTable? = some table ∧
    ∀ entry, table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry →
      ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧
        (file.writable?.isSome = true → ∃ tty, file.target = .tty tty ∧ (∃ term, k.tty? tty = some term ∧ term.isPtyMaster = false) ∧
          file.hasFlag OpenFlags.O_NONBLOCK = false)
  space : ∃ space, k.currentSpace? = some space
  count : (a.arg3.setWidth 32).toNat = iov.length
  vector : AddressSpace.isUserRange a.arg2.toNat (16 * iov.length) = true →
    AccessOk k .read a.arg2.toNat (16 * iov.length)
  buffers : IovecsAccessOk k .read iov maxRwCount
  kvm : k.allKvmReferenced = true

structure WritevCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  iov : List Iovec

def writevSpec (code : CodeMap) : VM.CallsSpec where
  Ctx := WritevCall
  pre c args m := args = c.args ∧ m = c.mem ∧ WrapperEntry code args m writevDepth ∧
    (VectorEarlyReady true m (writevArguments args) ∨
      IovecsAt m (args[6].get 64) c.iov ∧
      Apart m (args[6].get 64) (16 * c.iov.length) (wrapperFrame args writevDepth).1 writevDepth ∧
      ReadyKeptApart (fun k => WritevReady k (writevArguments args) c.iov) m
        [wrapperFrame args writevDepth])
  post c o rs := ∃ t s d value k', c.mem.current = some t ∧ rs = [(s, d)] ∧
    CallsKeptApart c.mem s.external t id [wrapperFrame c.args writevDepth] ∧
    WrapperCallBacking c.mem s.external (c.args[4].get 64) ∧
    CallReplied s d Syscalls.Files.Writev.number (· = writevArguments c.args) value k' ∧
    WrapperReturnBacking k' (c.args[4].get 64) value (errnoSlotOf c.args c.mem) o.store.backing ∧
    WrapperReturned c.args c.mem writevDepth value k' t o

@[vm_env "writev"]
def writevEnv : VmEnvironmentFragment KernelData where
  deployment := some fun img _ => WrapperDeployed img
  callees := [syscallCpCallee, syscallRetCallee]

def WritevContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "writev" = some ⟨Fn.writev.fn, π⟩ →
    Fn.writev.code.Placed π img.code →
    writevEnv.Linked π img.code → writevEnv.HoldsCalls img π →
    SatisfiesCalls img "writev" (writevSpec img.code)

def WritevReadyKept : Prop :=
  ∀ a iov, ExpiryKeeps fun k => WritevReady k a iov

theorem writevReadyKept : WritevReadyKept := by
  intro a iov k file timer state deadline time found target _ h
  obtain ⟨table, ht, entries⟩ := h.table
  exact ⟨⟨table, ht, writeTable_expiredKernel deadline time found target entries⟩, h.space, h.count,
    fun range => accessOk_expiredKernel (h.vector range) _ _ _ _,
    iovecsAccessOk_expiredKernel h.buffers _ _ _ _,
    allKvmReferenced_expiredKernel deadline time found target h.kvm⟩

example : Fn.writev.code.relocs.map (·.sym) = ["__syscall_cp", "__syscall_ret"] := by decide

example : Syscalls.Files.Writev.number = 20 ∧
    ((BitVec.signExtend 64 ((0xffffffff : BitVec 64).setWidth 32)).setWidth 32).toNat =
      0xffffffff := by decide

namespace Sanity

open LinuxUserProofs.VM.Sanity

private theorem writev_pre_fixture (code : CodeMap) (hcode : ArmedIoCode code) :
    (writevSpec code).pre ⟨armedIoArgs 5 0x10200 1, armedIoMem, [⟨0x11000, 1⟩]⟩
      (armedIoArgs 5 0x10200 1) armedIoMem := by
  have rsi : (armedIoArgs 5 0x10200 1)[6].get 64 = 0x10200 := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  have sp : (armedIoArgs 5 0x10200 1)[4].get 64 = 0x10300 := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  have frame : wrapperFrame (armedIoArgs 5 0x10200 1) writevDepth = (0x102e0, 32) := by
    simp only [wrapperFrame, sp, writevDepth]; rfl
  refine ⟨rfl, rfl, armedIo_entry code hcode _ _ _ (by decide), .inr ⟨?_, ?_, fun k hk => ?_⟩⟩
  · rw [rsi]
    refine ⟨⟨by decide, armedIo_accessible (by decide) (by decide) _ rfl⟩, fun i hi => ?_⟩
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    change (memLoad armedIoMem 0x10200 64).toNat = 0x11000 ∧ (memLoad armedIoMem 0x10208 64).toNat = 1
    decide +kernel
  · rw [rsi, frame]
    exact armedIo_apart (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  obtain ⟨⟨b, rfl⟩, _⟩ := hk
  have args : writevArguments (armedIoArgs 5 0x10200 1) = ⟨5, 0x10200, 1, 0, 0, 0⟩ := by
    simp only [writevArguments, armedIoArgs, Vector.getElem_ofFn]; rfl
  rw [args]
  refine ⟨⟨armedIoTable, rfl, fun e he => ?_⟩, ⟨armedIoSpace, rfl⟩, rfl, fun _ => ?_, ⟨?_, trivial⟩, rfl⟩
  · have h5 : armedIoTable.descriptors.get? 5 = some ⟨2, false⟩ := by decide +kernel
    change armedIoTable.descriptors.get? 5 = some e at he
    rw [h5] at he
    cases he
    have hf : armedIoMem.openFiles.openFiles.get? 2 = some armedIoTty := by decide +kernel
    have htty : ∃ term, armedIoMem.tty? 0 = some term ∧ term.isPtyMaster = false := ⟨_, rfl, rfl⟩
    exact ⟨armedIoTty, hf, fun _ => ⟨0, rfl, htty, by decide⟩⟩
  · exact armedIo_accessOk b .read (p := 0) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact armedIo_accessOk b .read (p := 1) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)

theorem writev_pre_armed (code : CodeMap) (hcode : ArmedIoCode code) :
    (writevSpec code).pre ⟨armedIoArgs 5 0x10200 1, armedIoMem, [⟨0x11000, 1⟩]⟩
      (armedIoArgs 5 0x10200 1) armedIoMem ∧ ¬NoArmedTimer armedIoMem :=
  ⟨writev_pre_fixture code hcode, armedIo_noArmed⟩

def armedIoNonblocking : KernelData :=
  { armedIoMem with openFiles := { openFiles := (((∅ : Std.TreeMap OpenFileId OpenFile compare).insert 0
    armedTimer).insert 1 armedIoFile).insert 2 ⟨.tty 0, 0, 0x802⟩, nextOpenFile := 3 } }

theorem writev_pre_rejects_nonblocking (code : CodeMap) :
    ¬(writevSpec code).pre ⟨armedIoArgs 5 0x10200 1, armedIoNonblocking, [⟨0x11000, 1⟩]⟩
      (armedIoArgs 5 0x10200 1) armedIoNonblocking := by
  have args : writevArguments (armedIoArgs 5 0x10200 1) = ⟨5, 0x10200, 1, 0, 0, 0⟩ := by
    simp only [writevArguments, armedIoArgs, Vector.getElem_ofFn]; rfl
  rintro ⟨-, -, -, early | ⟨-, -, ready⟩⟩
  · rw [args] at early
    have check := early.of_access (table := armedIoTable) (entry := ⟨2, false⟩) (file := (⟨.tty 0, 0, 0x802⟩ : OpenFile))
      rfl (by decide +kernel) (by decide +kernel) (by decide)
    exact (by decide : ¬((1 : Nat) = 0 ∨ maxIovCount < 1 ∨ AddressSpace.isUserRange 66048 16 = false)) check
  · have h := ready _ (KeptApart.refl _ _)
    rw [args] at h
    obtain ⟨t, ht, entries⟩ := h.table
    change some armedIoTable = some t at ht
    cases ht
    obtain ⟨f, hf, good⟩ := entries ⟨2, false⟩ (by decide +kernel)
    have hf' : armedIoNonblocking.openFiles.openFiles.get? 2 = some ⟨.tty 0, 0, 0x802⟩ := by decide +kernel
    rw [hf'] at hf
    cases hf
    obtain ⟨_, _, _, nb⟩ := good (by decide)
    exact absurd nb (by decide)

end Sanity

end LinuxUserProofs.Musl
