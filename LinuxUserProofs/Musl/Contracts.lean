import LinuxUserProofs.Musl.LibcStartMain.MappedContract
import LinuxUserProofs.VM.KillStaged
import LinuxUserProofs.VM.CallGame
import LinuxUserProofs.VM.ExitCallTimers
import LinuxUserProofs.Musl.Program
import LinuxUserProofs.Musl.SetThreadArea
import LinuxUserProofs.Musl.InitTls.Builtin
import LinuxUserProofs.Musl.InitTls.MappedReturn
import LinuxUserProofs.Musl.InitLibc.Registered
import LinuxUserProofs.Musl.LibcStartMain.Proof
import LinuxUserProofs.Musl.LibcStartMain.Stage2Proof
import LinuxUserProofs.Musl.LibcStartInit.Proof
import LinuxUserProofs.Musl.LibcExitFini.Proof
import LinuxUserProofs.Musl.SyscallCp
import LinuxUserProofs.Musl.SyscallRet
import LinuxUserProofs.Musl.Open.Proof
import LinuxUserProofs.Musl.Fcntl.Proof
import LinuxUserProofs.Musl.Close.Proof
import LinuxUserProofs.Musl.Read
import LinuxUserProofs.Musl.Readv
import LinuxUserProofs.Musl.Write
import LinuxUserProofs.Musl.Writev
import LinuxUserProofs.Musl.Exit.Proof
import LinuxUserProofs.Musl.UnderscoreExit
import LinuxUserProofs.Musl.Memcpy

namespace LinuxUserProofs.Musl

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

structure DescriptorContextExpired {k k' : KernelData} {table : FileTable} (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (c : DescriptorContext k table)
    (c' : DescriptorContext k' table) : Prop where
  descriptor : c'.descriptor = c.descriptor
  entry : c'.entry = c.entry
  offset : c'.openFile.offset = c.openFile.offset
  status : c'.openFile.status = c.openFile.status
  target : c'.openFile.target =
    expiredOpenTarget file state deadline c.entry.openFileId c.openFile.target

def DescriptorContextKept : Prop :=
  ∀ (k : KernelData) (table : FileTable) (c : DescriptorContext k table) (file : OpenFileId)
    (opened : OpenFile) (state : Timerfd.State) (deadline : Deadline) (time : TimeState),
    k.openFiles.openFiles.get? file = some opened → opened.target = .timerfd state →
    state.timer = .armed deadline →
    (expiredKernel k file state deadline time).currentFileTable? = k.currentFileTable? ∧
    ∃ c' : DescriptorContext (expiredKernel k file state deadline time) table,
      DescriptorContextExpired file state deadline c c'

theorem descriptorContextKept : DescriptorContextKept := by
  intro k table c file opened state deadline time _ _ _
  have lookup := expiredKernel_openFile c.openFilePresent file state deadline time
  exact ⟨rfl, ⟨⟨c.descriptor, c.entry, _, c.descriptorPresent, lookup⟩,
    rfl, rfl, rfl, rfl, rfl⟩⟩

structure MuslContracts : Prop where
  pushKilledStaged : LinuxUserProofs.VM.PushKilledStaged
  killedFromEvery : LinuxUserProofs.VM.KilledFromEvery
  pushKilledStagedTrace : LinuxUserProofs.VM.PushKilledStagedTrace
  trapStaged : LinuxUserProofs.VM.TrapStaged
  leadInvariantWithTimers : LinuxUserProofs.VM.LeadInvariantWithTimers
  setThreadArea : SetThreadAreaContract
  initTls : InitTlsContract
  initTlsMapped : InitTlsMappedContract
  initSsp : type_of% initSsp_satisfies
  initLibc : InitLibcContract
  initLibcMapped : InitLibcMappedContract
  libcStartInit : LibcStartInitContract
  libcStartMainStage2 : LibcStartMainStage2Contract
  libcStartMain : LibcStartMainContract
  libcStartMainMapped : LibcStartMainMappedContract
  syscallCp : SyscallCpContract
  syscallRet : SyscallRetContract
  open_ : OpenContract
  fcntl : FcntlContract
  aioClose : type_of% aioClose_satisfies
  close : CloseContract
  read : ReadContract
  readv : ReadvContract
  write : WriteContract
  writev : WritevContract
  wrapperReadinessKept : WriteReadyKept ∧ ReadSyscallReadyKept ∧ ReadvReadyKept ∧ WritevReadyKept ∧
    CloseReadyKept ∧ FcntlReadyKept ∧ OpenReadyKept
  pollReadyKept : PollReadyKept
  descriptorContextKept : DescriptorContextKept
  libcExitFini : LibcExitFiniContract
  funcsOnExit : type_of% funcsOnExit_satisfies
  exit : ExitContract
  underscoreExit : UnderscoreExitContract
  exitSiteWithTimers : LinuxUserProofs.VM.ExitSiteWithTimers
  memcpy : MemcpyContract
  copyTlsEnvHolds : CopyTlsEnvHoldsContract

theorem musl_contracts : MuslContracts where
  pushKilledStaged := VM.Agrees.run_push_killed_staged_vm
  killedFromEvery := VM.KilledFrom.every
  pushKilledStagedTrace := VM.Agrees.run_push_killed_staged_trace
  trapStaged := VM.Agrees.run_trap_staged_vm
  leadInvariantWithTimers := VM.ProcessControl.leadInvariant_withTimers
  setThreadArea := setThreadArea_satisfies
  initTls := initTls_satisfies
  initTlsMapped := InitTls.initTlsMapped_satisfies
  initSsp := initSsp_satisfies
  initLibcMapped := InitLibc.mappedContract
  initLibc := initLibc_satisfies
  libcStartInit := libcStartInit_satisfies
  libcStartMainStage2 := libcStartMainStage2_satisfies
  libcStartMainMapped := LibcStartMainProof.mappedContract
  libcStartMain := libcStartMain_satisfies
  syscallCp := syscallCp_satisfies
  syscallRet := syscallRet_satisfies
  open_ := open_satisfies
  fcntl := fcntl_satisfies
  aioClose := aioClose_satisfies
  close := close_satisfies
  read := read_satisfies
  readv := readv_satisfies
  write := write_satisfies
  writev := writev_satisfies
  pollReadyKept := pollReadyKept
  descriptorContextKept := descriptorContextKept
  wrapperReadinessKept := ⟨writeReadyKept, readSyscallReadyKept, readvReadyKept, writevReadyKept,
    closeReadyKept, fcntlReadyKept, openReadyKept⟩
  libcExitFini := libcExitFini_satisfies
  funcsOnExit := funcsOnExit_satisfies
  exit := exit_satisfies
  underscoreExit := underscoreExit_satisfies
  exitSiteWithTimers := VM.exitSiteWithTimers
  memcpy := memcpy_satisfies
  copyTlsEnvHolds := copyTlsEnv_holds

open LinuxUser.Loader in
theorem libc_secure_classifies (e : Executable) (l : Launch) (b r x p : Nat) :
    (l.secure = true → LibcSecure (auxv e l b r x p)) ∧
      (l.uid ≠ l.euid → LibcSecure (auxv e l b r x p)) ∧
      (l.uid = l.euid → l.gid = l.egid → l.secure = false → ¬LibcSecure (auxv e l b r x p)) :=
  ⟨libc_secure_classifies_setid e l b r x p, libc_secure_classifies_uid e l b r x p,
    libc_secure_classifies_plain e l b r x p⟩

theorem syscall_ret_errno (code : X86.UserProcess.CodeMap) :
    type_of% (syscall_ret_errno_ebadf code) ∧ type_of% (syscall_ret_errno_result code) :=
  ⟨syscall_ret_errno_ebadf code, syscall_ret_errno_result code⟩

open LinuxUserProofs.VM.Sanity LinuxUserProofs.Musl.Sanity

def expiredArmedWriteMem : KernelData :=
  expiredKernel armedWriteMem 0 armedState armedDeadline monotonicReadState

def armedTimerContext : DescriptorContext armedWriteMem armedWriteTable :=
  ⟨3, ⟨0, false⟩, armedTimer, by decide +kernel, by decide +kernel⟩

def expiredTimerContext : DescriptorContext expiredArmedWriteMem armedWriteTable :=
  ⟨3, ⟨0, false⟩, ⟨.timerfd { armedState with timer := .expired armedDeadline }, 0, 0⟩,
    by decide +kernel, by decide +kernel⟩

theorem armedTimerContext_expired :
    DescriptorContextExpired 0 armedState armedDeadline armedTimerContext expiredTimerContext ∧
      expiredTimerContext.openFile.target ≠ armedTimerContext.openFile.target :=
  ⟨⟨rfl, rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel⟩

theorem armedTimerContext_kept (h : DescriptorContextKept) :
    ∃ c' : DescriptorContext expiredArmedWriteMem armedWriteTable,
      DescriptorContextExpired 0 armedState armedDeadline armedTimerContext c' ∧
      c'.openFile.target ≠ armedTimerContext.openFile.target := by
  obtain ⟨-, c', e⟩ := h armedWriteMem armedWriteTable armedTimerContext 0 armedTimer armedState
    armedDeadline monotonicReadState (by decide +kernel) rfl rfl
  exact ⟨c', e, by rw [e.target]; decide +kernel⟩

def ttyPollEntry : Poll.Entry := ⟨1, 1⟩

def timerPollEntry : Poll.Entry := ⟨3, 1⟩

theorem pollTargets_ttyPollEntry (k : KernelData)
    (hk : k.openFiles.openFiles.get? 1 = some armedWriteTty) :
    PollTargetsOk k armedWriteTable [ttyPollEntry] := by
  intro e he _ d hd f hf _
  rw [List.mem_singleton] at he
  subst he
  have hd1 : armedWriteTable.descriptors.get? ttyPollEntry.descriptor.toNat =
      some ⟨1, false⟩ := by decide +kernel
  obtain rfl := Option.some.inj (hd.symm.trans hd1)
  obtain rfl := Option.some.inj (hf.symm.trans hk)
  exact .inr (.inr (.inr ⟨0, rfl⟩))

theorem pollTargets_expiry :
    PollTargetsOk armedWriteMem armedWriteTable [ttyPollEntry] ∧
      PollTargetsOk expiredArmedWriteMem armedWriteTable [ttyPollEntry] ∧
      ¬ PollTargetsOk armedWriteMem armedWriteTable [timerPollEntry] ∧
      ¬ PollTargetsOk expiredArmedWriteMem armedWriteTable [timerPollEntry] := by
  refine ⟨pollTargets_ttyPollEntry _ (by decide +kernel),
    pollTargets_ttyPollEntry _ (by decide +kernel), fun h => ?_, fun h => ?_⟩
  · have := h timerPollEntry (.head _) (by decide) ⟨0, false⟩ (by decide +kernel) armedTimer
      (by decide +kernel) (by decide +kernel)
    rcases this with c | ⟨_, c⟩ | c | ⟨_, c⟩
    · revert c; decide +kernel
    all_goals cases c
  · have := h timerPollEntry (.head _) (by decide) ⟨0, false⟩ (by decide +kernel)
      ⟨.timerfd { armedState with timer := .expired armedDeadline }, 0, 0⟩
      (by decide +kernel) (by decide +kernel)
    rcases this with c | ⟨_, c⟩ | c | ⟨_, c⟩
    · revert c; decide +kernel
    all_goals cases c

end LinuxUserProofs.Musl
