import LinuxUserProofs.VM.WriteEvery
import LinuxUserProofs.VM.Iovec

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86.UserProcess (CodeMap)

variable {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

def writevTtyEffect (k : KernelData) {table : FileTable}
    (c : Writev.TtyTarget.Context k table) : Writev.TtyTarget.Choice k c → Effect
  | .wouldBlock _ | .nonblockingFull _ _ => .returning Errno.EAGAIN.result k
  | .outOfMemory _ => .returning Errno.ENOMEM.result k
  | .blocking _ | .nonblockingEmpty _ _ =>
      if c.iovecs.request ≠ 0 ∧ c.bound = 0 then .returning Errno.EFAULT.result k
      else
        let bytes := readIovecBytes c.space k c.iovecs.buffers c.bound
        .returning (BitVec.ofNat 64 bytes.length)
          (k.modifyTty c.ttyId fun tty => tty.writeOutput bytes)
  | .nonblockingWritten _ room =>
      let bytes := readIovecBytes c.space k c.iovecs.buffers room.count
      .returning (BitVec.ofNat 64 bytes.length)
        (k.modifyTty c.ttyId fun tty => tty.writeOutput bytes)

theorem writev_effect_tty (k : KernelData) {table : FileTable}
    (c : Writev.TtyTarget.Context k table) (choice : Writev.TtyTarget.Choice k c) :
    Writev.effect k (.tty c) choice = writevTtyEffect k c choice := by
  cases choice <;> rfl

inductive WritevTtyOutcome (k : KernelData) {table : FileTable}
    (c : Writev.TtyTarget.Context k table) : BitVec 64 → KernelData → Prop where
  | noMemory (nonempty : c.iovecs.request ≠ 0) : WritevTtyOutcome k c Errno.ENOMEM.result k
  | unreadable (nonempty : c.iovecs.request ≠ 0) (bound : c.bound = 0) :
      WritevTtyOutcome k c Errno.EFAULT.result k
  | written (accessible : ¬(c.iovecs.request ≠ 0 ∧ c.bound = 0)) :
      WritevTtyOutcome k c
        (BitVec.ofNat 64 (readIovecBytes c.space k c.iovecs.buffers c.bound).length)
        (k.modifyTty c.ttyId fun tty =>
          tty.writeOutput (readIovecBytes c.space k c.iovecs.buffers c.bound))

theorem writev_tty_transfer_answers (k : KernelData) {table : FileTable}
    (c : Writev.TtyTarget.Context k table)
    (blocking : c.openFile.hasFlag OpenFlags.O_NONBLOCK = false) (answers : List Answer)
    (check : Nat → SysM Unit)
    (checked : (check (min c.iovecs.request maxRwCount)).run ⟨k, answers, [], growths, cpu⟩ =
      .ok ((), ⟨k, answers, [], growths, cpu⟩)) :
    (((do
        let choice ← TtyWriteChoice.read (c.openFile.hasFlag OpenFlags.O_NONBLOCK) c.iovecs.request c.bound check
        applyEffect (Writev.effect k (.tty c) choice)) : SysM (BitVec 64)).run
          ⟨k, answers, [], growths, cpu⟩ = .error (.input .invalid)) ∨
    ∃ value k' rest, WritevTtyOutcome k c value k' ∧
      ((do
        let choice ← TtyWriteChoice.read (c.openFile.hasFlag OpenFlags.O_NONBLOCK) c.iovecs.request c.bound check
        applyEffect (Writev.effect k (.tty c) choice)) : SysM (BitVec 64)).run
          ⟨k, answers, [], growths, cpu⟩ =
        .ok (value, ⟨k', rest, [], growths, cpu⟩) := by
  have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
      (Except.ok a >>= f) = f a := fun _ _ => rfl
  simp only [ttyWriteChoice_read_blocking blocking]
  change check (min c.iovecs.request maxRwCount) _ = _ at checked
  rcases ttyAllocation_run (growths := growths) (cpu := cpu) c.iovecs.request k answers with
    ⟨nonempty, rest, _, ran⟩ | ran
  · refine .inr ⟨_, k, rest, .noMemory nonempty, ?_⟩
    simp only [StateT.run_bind, ran, okBind]
    rfl
  · by_cases again : Answer.error Errno.ENOMEM ∈ answers
    · left
      simp only [StateT.run_bind, ran, okBind]
      simp [again, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure]
    by_cases inaccessible : c.iovecs.request ≠ 0 ∧ c.bound = 0
    · refine .inr ⟨_, k, answers, .unreadable inaccessible.1 inaccessible.2, ?_⟩
      simp only [StateT.run_bind, ran, okBind]
      have max : maxRwCount ≠ 0 := by decide
      by_cases zero : c.iovecs.request = 0 <;>
        simp [again, zero, max, checked, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
          StateT.get, pure, StateT.pure, Except.pure, Except.bind, writev_effect_tty,
          writevTtyEffect, inaccessible] <;> first | rfl | exact (inaccessible.1 zero).elim
    · refine .inr ⟨_, _, answers, .written inaccessible, ?_⟩
      simp only [StateT.run_bind, ran, okBind]
      have max : maxRwCount ≠ 0 := by decide
      by_cases zero : c.iovecs.request = 0 <;>
        simp [again, zero, max, checked, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
          StateT.get, pure, StateT.pure, Except.pure, Except.bind, writev_effect_tty,
          writevTtyEffect, show c.iovecs.request ≠ 0 → c.bound ≠ 0 from
            fun nonzero bound => inaccessible ⟨nonzero, bound⟩] <;> rfl

theorem writev_tty_transfer_every (k : KernelData) {table : FileTable}
    (c : Writev.TtyTarget.Context k table)
    (blocking : c.openFile.hasFlag OpenFlags.O_NONBLOCK = false) (answers : List Answer) :
    (∃ err, ((do
        let choice ← Writev.Choice.read k (.tty c)
        applyEffect (Writev.effect k (.tty c) choice)) : SysM (BitVec 64)).run
          ⟨k, answers, [], growths, cpu⟩ = .error (.input err)) ∨
    ∃ value k' rest, WritevTtyOutcome k c value k' ∧
      ((do
        let choice ← Writev.Choice.read k (.tty c)
        applyEffect (Writev.effect k (.tty c) choice)) : SysM (BitVec 64)).run
          ⟨k, answers, [], growths, cpu⟩ =
        .ok (value, ⟨k', rest, [], growths, cpu⟩) := by
  rcases writev_tty_transfer_answers (growths := growths) (cpu := cpu) k c blocking answers (fun _ => pure ()) rfl with refused | accepted
  · exact .inl ⟨.invalid, refused⟩
  · exact .inr accepted

theorem WritevTtyOutcome.memory {k k' : KernelData} {table : FileTable}
    {c : Writev.TtyTarget.Context k table} {value : BitVec 64} {code : CodeMap}
    (h : WritevTtyOutcome k c value k') :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.spaces = k.spaces ∧ CodeKept k k' code := by
  cases h <;> exact ⟨rfl, rfl, rfl, .of_backing rfl⟩

theorem WritevTtyOutcome.allKvmReferenced {k k' : KernelData} {table : FileTable}
    {c : Writev.TtyTarget.Context k table} {value : BitVec 64}
    (h : WritevTtyOutcome k c value k') : k'.allKvmReferenced = k.allKvmReferenced := by
  cases h <;> rfl

theorem readIovecBytes_length (space : AddressSpace) (k : KernelData)
    (buffers : List Iovec) (count : Nat) :
    (readIovecBytes space k buffers count).length ≤ count := by
  induction buffers generalizing count with
  | nil => simp [readIovecBytes]
  | cons buffer rest ih =>
    cases count with
    | zero => simp [readIovecBytes]
    | succ count =>
      simp only [readIovecBytes, List.length_append]
      have head := readPrefix_length space k.backing .read
        (min (count + 1) buffer.length) buffer.address
      have tail := ih (count + 1 - min (count + 1) buffer.length)
      omega

theorem Files.ttyWriteBound_le (nonblocking : Bool) (request readable : Nat) :
    Files.ttyWriteBound nonblocking request readable ≤ maxRwCount := by
  unfold Files.ttyWriteBound nonblockingTtyWriteCount ttyWriteCount ttyWriteChunk
  dsimp only
  split
  · split
    · omega
    · split <;> omega
  · split <;> omega

theorem WritevTtyOutcome.restart {k : KernelData} {table : FileTable}
    {c : Writev.TtyTarget.Context k table} {value : BitVec 64} {k' : KernelData}
    (h : WritevTtyOutcome k c value k') : Errno.restartCode? value = none := by
  cases h with
  | noMemory | unreadable => decide
  | written =>
    apply restartCode?_ofNat
    have := readIovecBytes_length c.space k c.iovecs.buffers c.bound
    have := Files.ttyWriteBound_le (c.openFile.hasFlag OpenFlags.O_NONBLOCK) c.iovecs.request
      c.readablePrefix
    rw [← c.bound_eq] at this
    omega

end LinuxUserProofs.VM
