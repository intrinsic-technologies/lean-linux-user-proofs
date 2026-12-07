import LinuxUserProofs.VM.ReadFile
import LinuxUserProofs.VM.CallSteps

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

def RegularReadOutcome (k : KernelData) {table : FileTable} (c : Read.FileTarget.Context k table)
    (regular : ReadRegularContext k c.toTransfer) (answers : List Answer)
    (value : BitVec 64) (next : KernelData) : Prop :=
  ∃ choice, (readTransferChoice "read" .current k c.toTransfer (some regular)).run
      ⟨k, answers, [], some [], profileCpu⟩ = .ok (choice, ⟨k, [], [], some [], profileCpu⟩) ∧
    (Read.effect k (.file c) choice).run ⟨k, [], [], some [], profileCpu⟩ =
      .ok (value, ⟨next, [], [], some [], profileCpu⟩)

theorem PendingCall.reply_read_regular_every {img : Image KernelData} {K : Knows}
    {L : Lifting img K} {x : State img} {t : Tid} {f : Sym} {site cont : Nat}
    {s : List (Frame KernelData)} {regs : CFG.Values Value Reg.count}
    {a : BitVec 64} {F : Func KernelData} {body : Body KernelData}
    (h : Agrees L x) (hp : PendingCall x t f site cont s regs)
    (quiet : CurrentQuiet x.machine.external) (number : callNumber regs = Read.number)
    {table : FileTable} (c : Read.FileTarget.Context x.machine.external table)
    (regular : ReadRegularContext x.machine.external c.toTransfer)
    (tableFound : x.machine.external.currentFileTable? = some table)
    (selected : x.machine.external.currentSpace? = some c.space)
    (descriptor : c.descriptor = ((callArguments regs).arg1.setWidth 32).toNat)
    (buffer : c.buffer = (callArguments regs).arg2.toNat)
    (request : c.request = (callArguments regs).arg3.toNat)
    (userRange : AddressSpace.isUserRange c.buffer c.request = true)
    (notDevtmpfs : reachesDevtmpfsFile c.metadata = false)
    (direct : c.openFile.hasFlag OpenFlags.O_DIRECT = false)
    (separate : regular.destinationFollowsSource = false)
    (access : AccessOk x.machine.external .write c.buffer
      (transferBound c.request (regular.size - c.openFile.offset) c.request))
    (nofile : NoFilePages c.space c.buffer c.request)
    (allocated : WritablePrefixAllocated x.machine.external c.buffer c.request)
    (hkvm : NoKvm x.machine.external)
    (apart : CodeApart x.machine.external img.code c.space c.buffer c.request)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (handler : ¬HandlerAt x.machine.external t a)
    (answers : List Answer) :
    (linuxUserVM img K).step x (.reply answers) = .reject ∨ ∃ value k',
      RegularReadOutcome x.machine.external c regular answers value k' ∧
      ∃ scope z, ReturnedRegs regs value scope ∧ CallReturns L x answers t f cont s body k' scope z := by
  rcases read_regular_every (cpu := profileCpu) _ _ answers c regular tableFound selected
    descriptor buffer request userRange notDevtmpfs direct separate access nofile allocated hkvm
    with
    ⟨err, refused⟩ | ⟨choice, value, k', _, rfl, parsed, effect, ran⟩
  · exact .inl (hp.reply_input quiet (number ▸ refused))
  · obtain ⟨memory, processes⟩ := read_regular_effect_kept _ c choice selected nofile apart effect
    exact .inr ⟨value, k', ⟨choice, parsed, effect⟩,
      hp.reply_memory_ok h quiet number ran memory processes
        (read_regular_effect_restart _ c choice effect) hF hb haddr handler⟩

end LinuxUserProofs.VM
