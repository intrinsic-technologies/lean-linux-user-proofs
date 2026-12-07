import LinuxUserProofs.VM.Fcntl
import LinuxUserProofs.Musl.Write
import LinuxUserProofs.Musl.Fcntl.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.Fcntl.Generated

def FcntlCommand (cmd : BitVec 32) : Prop :=
  cmd = Syscalls.Files.Fcntl.Arguments.F_GETFD ∨ cmd = Syscalls.Files.Fcntl.Arguments.F_SETFD ∨
    cmd = Syscalls.Files.Fcntl.Arguments.F_GETFL ∨ cmd = Syscalls.Files.Fcntl.Arguments.F_SETFL

instance (cmd : BitVec 32) : Decidable (FcntlCommand cmd) :=
  inferInstanceAs (Decidable (_ ∨ _))

structure FcntlReady (k : KernelData) (a : RawArguments) : Prop where
  command : FcntlCommand (a.arg2.setWidth 32)
  task : ∃ task, k.currentTask? = some task
  process : ∃ process, k.currentProcess? = some process
  table : ∃ table, k.currentFileTable? = some table ∧
    ∀ entry, table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry →
      (k.openFiles.openFiles.get? entry.openFileId).isSome = true
  kvm : NoKvm k
  setfl : a.arg2.setWidth 32 = Syscalls.Files.Fcntl.Arguments.F_SETFL →
    ∀ table (c : DescriptorContext k table), k.currentFileTable? = some table →
      c.descriptor = (a.arg1.setWidth 32).toNat →
      (c.openFile.status ^^^ a.arg3.setWidth 32) &&&
        (OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME) = 0

def fcntlDepth : Nat := 0x80

def fcntlArgument (cmd : BitVec 32) (arg : BitVec 64) : BitVec 64 :=
  if cmd = Syscalls.Files.Fcntl.Arguments.F_SETFL then arg ||| 0x8000 else arg

def fcntlArguments (args : CFG.Values Value Reg.count) : RawArguments :=
  ⟨BitVec.signExtend 64 ((args[7].get 64).setWidth 32),
    BitVec.signExtend 64 ((args[6].get 64).setWidth 32),
    fcntlArgument ((args[6].get 64).setWidth 32) (args[2].get 64),
    fcntlArgument ((args[6].get 64).setWidth 32) (args[2].get 64),
    args[8].get 64, args[9].get 64⟩

def fcntlSpec (code : CodeMap) : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ FcntlCommand ((args[6].get 64).setWidth 32) ∧
    WrapperEntry code args m fcntlDepth ∧
    ReadyKeptApart (fun k => FcntlReady k (fcntlArguments args)) m [wrapperFrame args fcntlDepth]
  post c o rs := ∃ t s d value k', c.2.current = some t ∧ rs = [(s, d)] ∧
    CallsKeptApart c.2 s.external t id [wrapperFrame c.1 fcntlDepth] ∧
    CallReplied s d Syscalls.Files.Fcntl.number (· = fcntlArguments c.1) value k' ∧
    WrapperReturned c.1 c.2 fcntlDepth value k' t o

@[vm_env "fcntl"]
def fcntlEnv : VmEnvironmentFragment KernelData where
  deployment := some fun img _ => WrapperDeployed img
  callees := [syscallRetCallee, syscallCpCallee]

def FcntlContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "fcntl" = some ⟨Fn.fcntl.fn, π⟩ →
    Fn.fcntl.code.Placed π img.code →
    fcntlEnv.Linked π img.code → fcntlEnv.HoldsCalls img π →
    SatisfiesCalls img "fcntl" (fcntlSpec img.code)

def FcntlReadyKept : Prop :=
  ∀ a, ExpiryKeeps fun k => FcntlReady k a

theorem fcntlReadyKept : FcntlReadyKept := by
  intro a k file timer state deadline time found target _ h
  obtain ⟨table, ht, entries⟩ := h.table
  refine ⟨h.command, h.task, h.process, ⟨table, ht, fun entry he => ?_⟩,
    noKvm_expiredKernel h.kvm _ _ _ _, ?_⟩
  · rw [expiredKernel_openFile_isSome]
    exact entries entry he
  · intro cmd tab c htab fd
    have eq := expiredKernel_openFile_map deadline time found target c.entry.openFileId
      OpenFile.status (by intros; rfl) (by intros; rfl)
    rw [c.openFilePresent, Option.map_some] at eq
    obtain ⟨f, hf, flags⟩ := Option.map_eq_some_iff.mp eq.symm
    rw [← flags]
    exact h.setfl cmd tab ⟨c.descriptor, c.entry, f, c.descriptorPresent, hf⟩ htab fd

example : (Fn.fcntl.code.relocs.map (·.sym)).eraseDups = ["__syscall_ret", "__syscall_cp"] := by
  decide

example : FcntlCommand 1 ∧ FcntlCommand 2 ∧ FcntlCommand 3 ∧ FcntlCommand 4 ∧ ¬FcntlCommand 0 ∧
    ¬FcntlCommand 7 ∧ ¬FcntlCommand 9 ∧ ¬FcntlCommand 1030 := by decide

example : fcntlArgument 4 0x800 = 0x8800 ∧ fcntlArgument 2 1 = 1 := by decide

open LinuxUser.Syscalls.Files in
local macro "restart_tac" : tactic => `(tactic| first
  | decide
  | (apply restartCode?_eq_none_of_lt; simp only [BitVec.toNat_setWidth]; omega)
  | (split <;> decide)
  | (apply restartCode?_eq_none_of_lt; repeat' split
     all_goals simp))

theorem FcntlReady.reply {k a} (ready : FcntlReady k a) (cpu : CpuInfo) :
    ∃ (value : BitVec 64) (dst : KernelData),
      dst.current = k.current ∧ dst.tasks = k.tasks ∧ dst.spaces = k.spaces ∧
      dst.backing = k.backing ∧ dst.processes = k.processes ∧ armedCount dst = armedCount k ∧
      (∀ answers, Syscalls.execute k Fcntl.number a answers cpu =
        if answers = [] then .ok ⟨.returns value, dst, []⟩ else .error (.input .extra)) ∧
      Errno.restartCode? value = none := by
  obtain ⟨task, ht⟩ := ready.task
  obtain ⟨proc, hp⟩ := ready.process
  obtain ⟨table, htab, files⟩ := ready.table
  cases hd : table.descriptors.get? (a.arg1.setWidth 32).toNat with
  | none => refine ⟨_, k, rfl, rfl, rfl, rfl, rfl, rfl,
      fun ans => fcntl_absent_exact k a ans htab hd (by rw [ht]; rfl) ready.kvm, ?_⟩ <;> restart_tac
  | some entry =>
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (files entry hd)
    let c : DescriptorContext k table := ⟨_, entry, f, hd, hf⟩
    rcases ready.command with cmd | cmd | cmd | cmd
    · refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun ans =>
        fcntl_descriptorFlags_exact k a ans task proc table c ht hp htab rfl false cmd ready.kvm, ?_⟩ <;> restart_tac
    · refine ⟨0, k.modifyFileTable task.fileTable (·.insert c.descriptor
          {c.entry with closeOnExec := a.arg3.setWidth 32 &&& Fcntl.Arguments.FD_CLOEXEC != 0}),
        rfl, rfl, rfl, rfl, rfl, rfl, fun ans =>
        fcntl_descriptorFlags_exact k a ans task proc table c ht hp htab rfl true cmd ready.kvm, ?_⟩ <;> restart_tac
    · refine ⟨_, k, rfl, rfl, rfl, rfl, rfl, rfl, fun ans =>
        fcntl_getfl_exact k a ans task proc table c ht hp htab rfl cmd ready.kvm, ?_⟩ <;> restart_tac
    · have flags := ready.setfl cmd table c htab rfl
      by_cases bad : c.openFile.hasFlag OpenFlags.O_PATH = true ∨ Fcntl.setflNotPermitted k c (a.arg3.setWidth 32) = true
      · refine ⟨_, k, rfl, rfl, rfl, rfl, rfl, rfl, fun ans =>
          fcntl_setfl_error_exact c ht hp htab rfl cmd ready.kvm flags bad ans cpu, ?_⟩ <;> restart_tac
      · refine ⟨0, fcntlSetflKernel k c (a.arg3.setWidth 32), rfl, rfl, rfl, rfl, rfl, fcntlSetflKernel_armedCount_eq c _, fun ans =>
          fcntl_setfl_exact k a ans task proc table c ht hp htab rfl cmd ready.kvm
            (Bool.eq_false_iff.mpr (fun h => bad (.inl h))) flags
            (Bool.eq_false_iff.mpr (fun h => bad (.inr h))), ?_⟩ <;> restart_tac

theorem FcntlReady.phase {k k' tid a} (r : FcntlReady k a)
    (cur : k.current = some tid) (ph : PhaseChanged k k' tid) : FcntlReady k' a := by
  obtain ⟨task,phase,ht,_,_,rfl⟩ := ph
  have hcur : (k.setTask tid {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?, cur, task?_setTask]
  have old : k.currentTask? = some task := by simp [KernelData.currentTask?,cur,ht]
  have tab : (k.setTask tid {task with phase}).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?,hcur,old]; rfl
  have proc : (k.setTask tid {task with phase}).currentProcess? = k.currentProcess? := by
    simp only [KernelData.currentProcess?,hcur,old]; rfl
  obtain ⟨table,found,present⟩ := r.table
  refine ⟨r.command,⟨_,hcur⟩,proc ▸ r.process,⟨table,tab.trans found,present⟩,
    ⟨r.kvm.files,r.kvm.vms⟩,?_⟩
  intro cmd tbl c htbl fd
  exact r.setfl cmd tbl ⟨c.descriptor,c.entry,c.openFile,c.descriptorPresent,c.openFilePresent⟩
    (tab.symm.trans htbl) fd

namespace Sanity

private theorem fcntl_pre_of (code : CodeMap) (hcode : ArmedIoCode code) (cmd : BitVec 64)
    (hc : FcntlCommand (cmd.setWidth 32))
    (hc' : FcntlCommand ((BitVec.signExtend 64 (cmd.setWidth 32)).setWidth 32))
    (hset : (BitVec.signExtend 64 (cmd.setWidth 32)).setWidth 32 = Fcntl.Arguments.F_SETFL →
      (armedIoTty.status ^^^ (fcntlArgument (cmd.setWidth 32) 0x800).setWidth 32) &&&
        (OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME) = 0) :
    (fcntlSpec code).pre (armedIoArgs 5 cmd 0x800, armedIoMem) (armedIoArgs 5 cmd 0x800) armedIoMem := by
  have cmd6 : (armedIoArgs 5 cmd 0x800)[6].get 64 = cmd := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  refine ⟨rfl, rfl, by rw [cmd6]; exact hc, armedIo_entry code hcode _ _ _ (by decide), fun k hk => ?_⟩
  obtain ⟨⟨b, rfl⟩, _⟩ := hk
  have args : fcntlArguments (armedIoArgs 5 cmd 0x800) =
      ⟨5, BitVec.signExtend 64 (cmd.setWidth 32), fcntlArgument (cmd.setWidth 32) 0x800,
        fcntlArgument (cmd.setWidth 32) 0x800, 0, 0⟩ := by
    simp only [fcntlArguments, armedIoArgs, Vector.getElem_ofFn]; rfl
  rw [args]
  have h5 : armedIoTable.descriptors.get? 5 = some ⟨2, false⟩ := by decide +kernel
  have hf : armedIoMem.openFiles.openFiles.get? 2 = some armedIoTty := by decide +kernel
  refine ⟨hc', ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨armedIoTable, rfl, fun e he => ?_⟩,
    ⟨armedIo_callsReady.kvm.files, armedIo_callsReady.kvm.vms⟩, fun setfl t c ht hd => ?_⟩
  · change armedIoTable.descriptors.get? 5 = some e at he
    rw [h5] at he
    cases he
    change (armedIoMem.openFiles.openFiles.get? 2).isSome = true
    rw [hf]; rfl
  · change some armedIoTable = some t at ht
    cases ht
    have hd' : c.descriptor = 5 := hd
    have pe := c.descriptorPresent
    rw [hd', h5] at pe
    have po : armedIoMem.openFiles.openFiles.get? c.entry.openFileId = some c.openFile :=
      c.openFilePresent
    rw [← Option.some.inj pe] at po
    rw [← Option.some.inj (hf.symm.trans po)]
    exact hset setfl

theorem fcntl_pre_armed (code : CodeMap) (hcode : ArmedIoCode code) :
    (fcntlSpec code).pre (armedIoArgs 5 3 0x800, armedIoMem) (armedIoArgs 5 3 0x800) armedIoMem ∧
    (fcntlSpec code).pre (armedIoArgs 5 4 0x800, armedIoMem) (armedIoArgs 5 4 0x800) armedIoMem ∧
    ¬NoArmedTimer armedIoMem :=
  ⟨fcntl_pre_of code hcode 3 (by decide) (by decide) (by decide),
    fcntl_pre_of code hcode 4 (by decide) (by decide) (fun _ => by decide), armedIo_noArmed⟩

theorem fcntl_pre_rejects_dupfd (code : CodeMap) :
    ¬(fcntlSpec code).pre (armedIoArgs 5 0 0, armedIoMem) (armedIoArgs 5 0 0) armedIoMem := by
  rintro ⟨-, -, h, -⟩
  have cmd6 : (armedIoArgs 5 0 0)[6].get 64 = 0 := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  rw [cmd6] at h
  exact absurd h (by decide)

end Sanity

end LinuxUserProofs.Musl
