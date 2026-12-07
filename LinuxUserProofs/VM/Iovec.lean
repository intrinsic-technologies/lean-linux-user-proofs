import LinuxUserProofs.VM.SyscallCommon

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86.UserProcess (CodeMap)

structure VectorEarlyReady (write : Bool) (k : KernelData) (a : RawArguments) : Prop where
  space : ∃ sp, k.currentSpace? = some sp
  table : ∃ table, k.currentFileTable? = some table ∧
    ∀ entry, table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry →
      ∃ f, k.openFiles.openFiles.get? entry.openFileId = some f ∧
        ((if write then f.writable?.isSome else f.readable?.isSome) = true →
          ((a.arg3.setWidth 32).toNat = 0 ∨ maxIovCount < (a.arg3.setWidth 32).toNat ∨
            AddressSpace.isUserRange a.arg2.toNat (16 * (a.arg3.setWidth 32).toNat) = false) ∧
          ((∃ id, f.target = .file id) ∨
            (write = true ∧ ∃ tty, f.target = .tty tty ∧ (∃ term, k.tty? tty = some term ∧ term.isPtyMaster = false))))

theorem VectorEarlyReady.of_access {write k a} (h : VectorEarlyReady write k a)
    {table : FileTable} {entry : DescriptorEntry} {file : OpenFile}
    (ht : k.currentFileTable? = some table)
    (he : table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry)
    (hf : k.openFiles.openFiles.get? entry.openFileId = some file)
    (access : (if write then file.writable?.isSome else file.readable?.isSome) = true) :
    (a.arg3.setWidth 32).toNat = 0 ∨ maxIovCount < (a.arg3.setWidth 32).toNat ∨
      AddressSpace.isUserRange a.arg2.toNat (16 * (a.arg3.setWidth 32).toNat) = false := by
  obtain ⟨_, tableFound, files⟩ := h.table
  obtain rfl := Option.some.inj (tableFound.symm.trans ht)
  obtain ⟨_, fileFound, permitted⟩ := files _ he
  obtain rfl := Option.some.inj (fileFound.symm.trans hf)
  exact (permitted access).1

variable {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

theorem iovecAllocation_run (count : Nat) (k : KernelData) (answers : List Answer) :
    (∃ nonempty rest, answers = .error Errno.ENOMEM :: rest ∧
      (IovecAllocationChoice.read count).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (.outOfMemory nonempty, ⟨k, rest, [], growths, cpu⟩)) ∨
    (IovecAllocationChoice.read count).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.available, ⟨k, answers, [], growths, cpu⟩) := by
  by_cases nonempty : fastIovCount < count
  · cases answers with
    | nil =>
      right
      simp [IovecAllocationChoice.read, peekError?, peekAnswer?, nonempty, StateT.run, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
    | cons answer rest =>
      by_cases enomem : answer = .error Errno.ENOMEM
      · left
        subst enomem
        refine ⟨nonempty, rest, rfl, ?_⟩
        simp [IovecAllocationChoice.read, peekError?, peekAnswer?, nonempty, readAnswer, StateT.run, bind, StateT.bind,
          get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure,
          StateT.pure, Except.pure, Except.bind]
      · right
        cases answer with
        | error error =>
          have : error ≠ Errno.ENOMEM := fun h => enomem (by rw [h])
          simp [IovecAllocationChoice.read, peekError?, peekAnswer?, nonempty, this, StateT.run, bind, StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
        | value | flag | bytes | yield | ok | interrupt =>
          simp [IovecAllocationChoice.read, peekError?, peekAnswer?, nonempty, StateT.run, bind, StateT.bind, get, getThe,
            MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
  · right
    simp [IovecAllocationChoice.read, nonempty, StateT.run, pure, StateT.pure, Except.pure]

def IovecsAccessOk (k : KernelData) (access : AddressSpace.Access) : List Iovec → Nat → Prop
  | [], _ => True
  | buffer :: rest, count =>
      AccessOk k access buffer.address (min count buffer.length) ∧
        IovecsAccessOk k access rest (count - min count buffer.length)

theorem checkIovecsAccess_run_of_ok (k : KernelData) (access : AddressSpace.Access)
    (buffers : List Iovec) (count : Nat) (answers : List Answer)
    (h : IovecsAccessOk k access buffers count) :
    (checkIovecsAccess access buffers count).run ⟨k, answers, [], growths, cpu⟩ =
      .ok ((), ⟨k, answers, [], growths, cpu⟩) := by
  induction buffers generalizing count with
  | nil => rfl
  | cons buffer rest ih =>
    obtain ⟨head, tail⟩ := h
    cases count with
    | zero => rfl
    | succ count =>
      simp only [checkIovecsAccess, StateT.run_bind,
        checkUserAccess_run_of_ok k access _ _ answers head]
      exact ih _ tail

theorem IovecsAccessOk.setPhase {k : KernelData} {access : AddressSpace.Access}
    {buffers : List Iovec} {count : Nat} {t : Tid} {task : Task}
    (h : IovecsAccessOk k access buffers count) (hcurrent : k.current = some t)
    (htask : k.task? t = some task) (phase : Task.Phase) :
    IovecsAccessOk (k.setTask t { task with phase }) access buffers count := by
  induction buffers generalizing count with
  | nil => trivial
  | cons buffer rest ih =>
    exact ⟨h.1.setPhase hcurrent htask phase, ih h.2⟩

theorem readUserBytes_answers (k : KernelData) (space : AddressSpace)
    (address : BitVec 64) (count : Nat) (answers : List Answer)
    (selected : k.currentSpace? = some space)
    (access : AccessOk k .read address.toNat count) :
    (∃ err, (err = .missing ∨ err = .invalid) ∧ (readUserBytes address count).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    (∃ rest, (answers = .error Errno.EFAULT :: rest ∨ rest = answers) ∧
      (readUserBytes address count).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (none, ⟨k, rest, [], growths, cpu⟩)) ∨
    ∃ rest bytes, ((answers = .ok :: rest ∧
      AddressSpace.isUserRange address.toNat count = true ∧
      space.readBytes k.backing address.toNat count = some bytes) ∨
        (count = 0 ∧ rest = answers ∧ bytes = [])) ∧
      (readUserBytes address count).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (some bytes, ⟨k, rest, [], growths, cpu⟩) := by
  by_cases zero : count = 0
  · subst zero
    refine Or.inr (Or.inr ⟨answers, [], Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩)
    simp only [readUserBytes, StateT.run_bind,
      checkUserAccess_run_of_ok k .read _ _ answers access]
    rfl
  have currentSpace : k.currentSpace? = some space := selected
  have nonzero : (count == 0) = false := by simp [zero]
  cases found : (if AddressSpace.isUserRange address.toNat count = true then
      space.readBytes k.backing address.toNat count else none) with
  | none =>
    right; left
    refine ⟨answers, Or.inr rfl, ?_⟩
    simp only [readUserBytes, StateT.run_bind,
      checkUserAccess_run_of_ok k .read _ _ answers access]
    simp only [nonzero, Bool.false_eq_true, ↓reduceIte, currentSpace, getAddressSpace, found,
      StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
  | some bs =>
    have range : AddressSpace.isUserRange address.toNat count = true := by
      cases h : AddressSpace.isUserRange address.toNat count
      · simp [h] at found
      · rfl
    have bytes : space.readBytes k.backing address.toNat count = some bs := by
      simpa [range] using found
    cases answers with
    | nil =>
      left
      exact ⟨.missing, .inl rfl, by
        simp only [readUserBytes, StateT.run_bind,
          checkUserAccess_run_of_ok k .read _ _ _ access]
        simp only [nonzero, Bool.false_eq_true, ↓reduceIte, currentSpace, getAddressSpace, found,
          readSucceedsOr, readAnswer, StateT.run, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
        rfl⟩
    | cons answer rest =>
      have run : ∀ (r : Option Bool), answer.succeedsOr? Errno.EFAULT = r →
          (readUserBytes address count).run ⟨k, answer :: rest, [], growths, cpu⟩ =
            match r with
            | none => .error (.input .invalid)
            | some false => .ok (none, ⟨k, rest, [], growths, cpu⟩)
            | some true => .ok (some bs, ⟨k, rest, [], growths, cpu⟩) := by
        intro r hr
        simp only [readUserBytes, StateT.run_bind,
          checkUserAccess_run_of_ok k .read _ _ _ access]
        simp only [nonzero, Bool.false_eq_true, ↓reduceIte, currentSpace, getAddressSpace, found,
          readSucceedsOr, readAnswer, hr, StateT.run, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure,
          Except.pure, Except.bind]
        cases r with
        | none => rfl
        | some b => cases b <;> rfl
      cases hr : answer.succeedsOr? Errno.EFAULT with
      | none => exact Or.inl ⟨.invalid, .inr rfl, run none hr⟩
      | some b =>
        cases b with
        | false =>
          have : answer = .error Errno.EFAULT := by
            cases answer with
            | error e =>
              obtain ⟨v⟩ := e
              simp [Answer.succeedsOr?] at hr
              subst hr
              rfl
            | _ => simp [Answer.succeedsOr?] at hr
          exact Or.inr (Or.inl ⟨rest, Or.inl (by rw [this]), run _ hr⟩)
        | true =>
          have : answer = .ok := by
            cases answer <;> simp_all [Answer.succeedsOr?]
          exact Or.inr (Or.inr ⟨rest, bs, Or.inl ⟨by rw [this], range, bytes⟩, run _ hr⟩)

theorem readUserBytes_run_every (k : KernelData) (space : AddressSpace)
    (address : BitVec 64) (count : Nat) (answers : List Answer)
    (selected : k.currentSpace? = some space)
    (access : AccessOk k .read address.toNat count) :
    (∃ err, (readUserBytes address count).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    (∃ rest, (answers = .error Errno.EFAULT :: rest ∨ rest = answers) ∧
      (readUserBytes address count).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (none, ⟨k, rest, [], growths, cpu⟩)) ∨
    ∃ rest bytes, ((answers = .ok :: rest ∧
      AddressSpace.isUserRange address.toNat count = true ∧
      space.readBytes k.backing address.toNat count = some bytes) ∨
        (count = 0 ∧ rest = answers ∧ bytes = [])) ∧
      (readUserBytes address count).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (some bytes, ⟨k, rest, [], growths, cpu⟩) := by
  apply (readUserBytes_answers (growths := growths) (cpu := cpu) k space address count answers selected access).imp_left
  rintro ⟨err, _, run⟩
  exact ⟨err, run⟩

def IovecEntryAccessOk (k : KernelData) (address : Nat) : Prop :=
  AccessOk k .read (BitVec.ofNat 64 address).toNat Iovec.size ∧
    AccessOk k .read (address + Iovec.lengthOffset) wordSize

theorem copyIovecs_loop_run (k : KernelData) (space : AddressSpace) (vector remaining : Nat)
    (copied : List Iovec) (answers : List Answer) (selected : k.currentSpace? = some space)
    (access : IovecEntryAccessOk k (vector + 16 * copied.length)) :
    let address := vector + 16 * copied.length
    let context : Context := ⟨k, answers, [], growths, cpu⟩
    (copyIovecs.loop vector (remaining + 1) copied).run context =
      if (space.readBytes k.backing (address + Iovec.lengthOffset) wordSize).isSome then
        ((do
          let some bytes ← readUserBytes (BitVec.ofNat 64 address) Iovec.size |
            return .error Errno.EFAULT
          let iovec := decodeIovec bytes
          if 2 ^ 63 ≤ iovec.length then return .error Errno.EINVAL
          copyIovecs.loop vector remaining (iovec :: copied)) :
            SysM (Except Errno (List Iovec))).run context
      else .ok (.error Errno.EFAULT, context) := by
  dsimp only
  have checked := checkUserAccess_run_of_ok (growths := growths) (cpu := cpu)
    k .read _ _ answers access.2
  have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
      (Except.ok a >>= f) = f a := fun _ _ => rfl
  simp only [copyIovecs.loop, Iovec.size, StateT.run_bind, checked, okBind, getAddressSpace,
    StateT.run_get, pure_bind, selected, StateT.run_pure]
  split <;> simp only [*] <;> rfl

theorem copyIovecs_loop_every (k : KernelData) (space : AddressSpace)
    (vector remaining : Nat) (copied : List Iovec) (answers : List Answer)
    (selected : k.currentSpace? = some space)
    (access : ∀ i, copied.length ≤ i → i < copied.length + remaining →
      IovecEntryAccessOk k (vector + 16 * i)) :
    (∃ err, (copyIovecs.loop vector remaining copied).run
      ⟨k, answers, [], growths, cpu⟩ = .error (.input err)) ∨
    ∃ result rest, (copyIovecs.loop vector remaining copied).run
      ⟨k, answers, [], growths, cpu⟩ = .ok (result, ⟨k, rest, [], growths, cpu⟩) := by
  induction remaining generalizing copied answers with
  | zero => exact Or.inr ⟨.ok copied.reverse, answers, rfl⟩
  | succ remaining ih =>
    have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
        (Except.ok a >>= f) = f a := fun _ _ => rfl
    have errBind : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β),
        (Except.error e >>= f) = .error e := fun _ _ => rfl
    have here := access _ (Nat.le_refl _) (by omega)
    have ran := copyIovecs_loop_run (growths := growths) (cpu := cpu) k space vector remaining
      copied answers selected here
    dsimp only at ran
    by_cases lengthReadable : (space.readBytes k.backing
        (vector + 16 * copied.length + Iovec.lengthOffset) wordSize).isSome = true
    · rw [ite_eq_left lengthReadable] at ran
      have checked := readUserBytes_run_every (growths := growths) (cpu := cpu) k space
        (BitVec.ofNat 64 (vector + 16 * copied.length)) 16 answers selected here.1
      rcases checked with ⟨err, rejected⟩ | ⟨rest, _, failed⟩ | ⟨rest, bytes, _, succeeded⟩
      · left
        refine ⟨err, ?_⟩
        simp only [ran, Iovec.size, StateT.run_bind, rejected, errBind]
      · right
        refine ⟨.error Errno.EFAULT, rest, ?_⟩
        simp only [ran, Iovec.size, StateT.run_bind, failed, okBind]
        rfl
      · by_cases tooLong : 2 ^ 63 ≤ (decodeIovec bytes).length
        · right
          refine ⟨.error Errno.EINVAL, rest, ?_⟩
          simp only [ran, Iovec.size, StateT.run_bind, succeeded, okBind, tooLong, ↓reduceIte]
          rfl
        · have tail := ih (decodeIovec bytes :: copied) rest (by
            intro i lower upper
            apply access i <;> simp only [List.length_cons] at lower upper ⊢ <;> omega)
          simpa only [ran, Iovec.size, StateT.run_bind, succeeded, okBind, tooLong,
            ↓reduceIte] using tail
    · exact Or.inr ⟨.error Errno.EFAULT, answers, by rwa [ite_eq_right lengthReadable] at ran⟩

theorem copyIovecs_every (k : KernelData) (space : AddressSpace)
    (vector count : Nat) (answers : List Answer)
    (selected : k.currentSpace? = some space)
    (access : ∀ i, i < count →
      IovecEntryAccessOk k (vector + 16 * i)) :
    (∃ err, (copyIovecs vector count).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ result rest, (copyIovecs vector count).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (result, ⟨k, rest, [], growths, cpu⟩) := by
  cases range : AddressSpace.isUserRange vector (16 * count) with
  | false =>
    right
    refine ⟨.error Errno.EFAULT, answers, ?_⟩
    simp only [Iovec.size, copyIovecs, range]
    rfl
  | true =>
    simpa only [Iovec.size, copyIovecs, range, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
      copyIovecs_loop_every (growths := growths) (cpu := cpu) k space vector count [] answers
        selected (fun i _ hi => access i (by simpa using hi))

theorem importUserIovecs_every (k : KernelData) (space : AddressSpace)
    (vector : BitVec 64) (count : Nat) (answers : List Answer)
    (selected : k.currentSpace? = some space)
    (access : ∀ i, i < count →
      IovecEntryAccessOk k (vector.toNat + 16 * i)) :
    (∃ err, (importUserIovecs vector count).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ result rest, (importUserIovecs vector count).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (result, ⟨k, rest, [], growths, cpu⟩) := by
  have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
      (Except.ok a >>= f) = f a := fun _ _ => rfl
  have errBind : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β),
      (Except.error e >>= f) = .error e := fun _ _ => rfl
  by_cases big : maxIovCount < count
  · right
    refine ⟨.failed Errno.EINVAL, answers, ?_⟩
    simp only [importUserIovecs, big, ↓reduceIte]
    rfl
  by_cases empty : count = 0
  · right
    refine ⟨.empty, answers, ?_⟩
    simp only [importUserIovecs, empty, ↓reduceIte]
    rfl
  rcases iovecAllocation_run (growths := growths) (cpu := cpu) count k answers with
    ⟨_, rest, _, allocation⟩ | allocation
  · right
    refine ⟨.failed Errno.ENOMEM, rest, ?_⟩
    simp only [importUserIovecs, big, empty, ↓reduceIte, StateT.run_bind, allocation, okBind]
    rfl
  · rcases copyIovecs_every (growths := growths) (cpu := cpu) k space vector.toNat count answers
        selected access with ⟨err, rejected⟩ | ⟨result, rest, copied⟩
    · left
      refine ⟨err, ?_⟩
      simp only [importUserIovecs, big, empty, ↓reduceIte, StateT.run_bind, allocation, okBind,
        rejected, errBind]
    · right
      simp only [importUserIovecs, big, empty, ↓reduceIte, StateT.run_bind, allocation, okBind,
        copied]
      cases result with
      | error error => exact ⟨.failed error, rest, rfl⟩
      | ok buffers =>
        dsimp only
        cases imported : importIovecs buffers with
        | error error => exact ⟨.failed error, rest, rfl⟩
        | ok iovecs =>
          by_cases zero : iovecs.request = 0
          · refine ⟨.empty, rest, ?_⟩
            simp only [zero, ↓reduceIte]
            rfl
          · refine ⟨.imported iovecs, rest, ?_⟩
            simp only [zero, ↓reduceIte]
            rfl

theorem copyIovecs_loop_of_bytes (k : KernelData) (space : AddressSpace)
    (vector : Nat) (copied : List Iovec) (chunks : List (List UInt8)) (answers : List Answer)
    (selected : k.currentSpace? = some space)
    (access : ∀ i, i < chunks.length → IovecEntryAccessOk k (vector + 16 * (copied.length + i)))
    (memory : ∀ i bytes, chunks[i]? = some bytes →
      space.readBytes k.backing (BitVec.ofNat 64 (vector + 16 * (copied.length + i))).toNat 16 =
        some bytes ∧ (decodeIovec bytes).length < 2 ^ 63) :
    (∃ err, (copyIovecs.loop vector chunks.length copied).run
      ⟨k, answers, [], growths, cpu⟩ = .error (.input err)) ∨
    ∃ result rest, (result = .error Errno.EFAULT ∨
      result = .ok (copied.reverse ++ chunks.map decodeIovec)) ∧
      (copyIovecs.loop vector chunks.length copied).run
        ⟨k, answers, [], growths, cpu⟩ = .ok (result, ⟨k, rest, [], growths, cpu⟩) := by
  induction chunks generalizing copied answers with
  | nil => exact Or.inr ⟨_, answers, Or.inr (by simp), rfl⟩
  | cons bytes chunks ih =>
    have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
        (Except.ok a >>= f) = f a := fun _ _ => rfl
    have errBind : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β),
        (Except.error e >>= f) = .error e := fun _ _ => rfl
    have first := memory 0 bytes (by simp)
    simp only [Nat.add_zero] at first
    have here := by simpa using access 0 (by simp)
    have ran := copyIovecs_loop_run (growths := growths) (cpu := cpu) k space vector chunks.length
      copied answers selected here
    dsimp only at ran
    rw [List.length_cons]
    by_cases lengthReadable : (space.readBytes k.backing
        (vector + 16 * copied.length + Iovec.lengthOffset) wordSize).isSome = true
    · rw [ite_eq_left lengthReadable] at ran
      have checked := readUserBytes_run_every (growths := growths) (cpu := cpu) k space
        (BitVec.ofNat 64 (vector + 16 * copied.length)) 16 answers selected here.1
      rcases checked with ⟨err, rejected⟩ | ⟨rest, _, failed⟩ |
        ⟨rest, actual, ⟨_, _, found⟩ | ⟨⟨⟩, _⟩, succeeded⟩
      · left
        refine ⟨err, ?_⟩
        simp only [ran, Iovec.size, StateT.run_bind, rejected, errBind]
      · right
        refine ⟨.error Errno.EFAULT, rest, Or.inl rfl, ?_⟩
        simp only [ran, Iovec.size, StateT.run_bind, failed, okBind]
        rfl
      · have same : actual = bytes := Option.some.inj (found.symm.trans first.1)
        subst actual
        have short : ¬2 ^ 63 ≤ (decodeIovec bytes).length := by omega
        have tail := ih (decodeIovec bytes :: copied) rest
          (by
            intro i hi
            have h := access (i + 1) (by simp only [List.length_cons]; omega)
            simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 i] using h)
          (by
            intro i bs hb
            have h := memory (i + 1) bs (by simpa using hb)
            simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 i] using h)
        simpa only [ran, Iovec.size, StateT.run_bind, succeeded, okBind,
          short, ↓reduceIte, List.reverse_cons, List.map_cons, List.append_assoc,
          List.singleton_append] using tail
    · exact Or.inr ⟨.error Errno.EFAULT, answers, .inl rfl, by rwa [ite_eq_right lengthReadable] at ran⟩

theorem copyIovecs_of_bytes (k : KernelData) (space : AddressSpace)
    (vector : Nat) (chunks : List (List UInt8)) (answers : List Answer)
    (selected : k.currentSpace? = some space)
    (access : ∀ i, i < chunks.length →
      IovecEntryAccessOk k (vector + 16 * i))
    (memory : ∀ i bytes, chunks[i]? = some bytes →
      space.readBytes k.backing (BitVec.ofNat 64 (vector + 16 * i)).toNat 16 = some bytes ∧
        (decodeIovec bytes).length < 2 ^ 63) :
    (∃ err, (copyIovecs vector chunks.length).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ result rest, (result = .error Errno.EFAULT ∨ result = .ok (chunks.map decodeIovec)) ∧
      (copyIovecs vector chunks.length).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (result, ⟨k, rest, [], growths, cpu⟩) := by
  cases range : AddressSpace.isUserRange vector (16 * chunks.length) with
  | false =>
    right
    refine ⟨.error Errno.EFAULT, answers, Or.inl rfl, ?_⟩
    simp only [Iovec.size, copyIovecs, range]
    rfl
  | true =>
    simpa only [Iovec.size, copyIovecs, range, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.reverse_nil, List.nil_append] using
      copyIovecs_loop_of_bytes (growths := growths) (cpu := cpu) k space vector [] chunks answers
        selected (by simpa using access) (by simpa using memory)

theorem importUserIovecs_of_bytes (k : KernelData) (space : AddressSpace)
    (vector : BitVec 64) (chunks : List (List UInt8)) (answers : List Answer)
    (selected : k.currentSpace? = some space) (nonempty : chunks.length ≠ 0)
    (bounded : chunks.length ≤ maxIovCount)
    (access : ∀ i, i < chunks.length →
      IovecEntryAccessOk k (vector.toNat + 16 * i))
    (memory : ∀ i bytes, chunks[i]? = some bytes →
      space.readBytes k.backing (BitVec.ofNat 64 (vector.toNat + 16 * i)).toNat 16 = some bytes ∧
        (decodeIovec bytes).length < 2 ^ 63) :
    (∃ err, (importUserIovecs vector chunks.length).run ⟨k, answers, [], growths, cpu⟩ =
      .error (.input err)) ∨
    ∃ result rest,
      (result = .failed Errno.EFAULT ∨
        (fastIovCount < chunks.length ∧ result = .failed Errno.ENOMEM) ∨
        result = (match importIovecs (chunks.map decodeIovec) with
          | .error error => .failed error
          | .ok iovecs => if iovecs.request = 0 then .empty else .imported iovecs)) ∧
      (importUserIovecs vector chunks.length).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (result, ⟨k, rest, [], growths, cpu⟩) := by
  have okBind : ∀ {α β : Type} (a : α) (f : α → Except Stop β),
      (Except.ok a >>= f) = f a := fun _ _ => rfl
  have errBind : ∀ {α β : Type} (e : Stop) (f : α → Except Stop β),
      (Except.error e >>= f) = .error e := fun _ _ => rfl
  have small : ¬maxIovCount < chunks.length := by omega
  rcases iovecAllocation_run (growths := growths) (cpu := cpu) chunks.length k answers with
    ⟨large, rest, _, allocation⟩ | allocation
  · right
    refine ⟨.failed Errno.ENOMEM, rest, Or.inr (Or.inl ⟨large, rfl⟩), ?_⟩
    simp only [importUserIovecs, small, nonempty, ↓reduceIte, StateT.run_bind, allocation, okBind]
    rfl
  · rcases copyIovecs_of_bytes (growths := growths) (cpu := cpu) k space vector.toNat chunks
        answers selected access memory with ⟨err, rejected⟩ | ⟨result, rest, shape, copied⟩
    · left
      refine ⟨err, ?_⟩
      simp only [importUserIovecs, small, nonempty, ↓reduceIte, StateT.run_bind, allocation,
        okBind, rejected, errBind]
    · rcases shape with rfl | rfl
      · right
        refine ⟨.failed Errno.EFAULT, rest, Or.inl rfl, ?_⟩
        simp only [importUserIovecs, small, nonempty, ↓reduceIte, StateT.run_bind, allocation,
          okBind, copied]
        rfl
      · right
        refine ⟨_, rest, Or.inr (Or.inr rfl), ?_⟩
        simp only [importUserIovecs, small, nonempty, ↓reduceIte, StateT.run_bind, allocation,
          okBind, copied]
        cases importIovecs (chunks.map decodeIovec) with
        | error error => rfl
        | ok iovecs => rfl

theorem writeIovecBytes_memory {k k' : KernelData} {space : AddressSpace}
    {code : CodeMap} {buffers : List Iovec} {bytes : List UInt8}
    (selected : k.currentSpace? = some space)
    (nofile : ∀ buffer ∈ buffers, NoFilePages space buffer.address buffer.length)
    (apart : ∀ buffer ∈ buffers, CodeApart k code space buffer.address buffer.length)
    (copied : writeIovecBytes k buffers bytes = some k') :
    ∃ backing, k' = { k with backing } ∧ CodeKept k k' code := by
  induction buffers generalizing k k' bytes with
  | nil =>
    cases copied
    exact ⟨k.backing, rfl, .of_backing rfl⟩
  | cons buffer rest ih =>
    cases bytes with
    | nil =>
      cases copied
      exact ⟨k.backing, rfl, .of_backing rfl⟩
    | cons byte bytes =>
      obtain ⟨task, htask⟩ : ∃ task, k.currentTask? = some task := by
        cases found : k.currentTask? with
        | none => simp [KernelData.currentSpace?, found] at selected
        | some task => exact ⟨task, rfl⟩
      have hspace : k.space? task.space = some space := by
        simpa [KernelData.currentSpace?, htask] using selected
      have length : ((byte :: bytes).take buffer.length).length ≤ buffer.length :=
        List.length_take_le _ _
      have copyEq := copyToUser_of_noFile (bytes := (byte :: bytes).take buffer.length)
        htask hspace ((nofile buffer (by simp)).sub (Nat.le_refl _) (by omega))
      simp only [writeIovecBytes, copyEq] at copied
      cases written : space.writeBytes k.backing buffer.address
          ((byte :: bytes).take buffer.length) with
      | none => simp [written] at copied
      | some backing =>
        simp only [written, Option.map_some] at copied
        have codeKept := (apart buffer (by simp)).codeKept length written
        obtain ⟨backing', final, kept⟩ := ih (k := { k with backing }) selected
          (fun b hb => nofile b (by simp [hb]))
          (fun b hb => apart b (by simp [hb])) copied
        refine ⟨backing', final, ?_⟩
        intro sid sp found b hb
        exact (kept sid sp found b hb).trans (codeKept sid sp found b hb)

theorem accessiblePrefix_of_nextPage {space : AddressSpace} {b b' : BackingStore}
    (h : b'.nextPage = b.nextPage) (access : AddressSpace.Access) (a l : Nat) :
    space.accessiblePrefix b' access a l = space.accessiblePrefix b access a l := by
  have allocated : b'.allocated = b.allocated := by
    funext page; simp [BackingStore.allocated, h]
  have go : ∀ pages last, AddressSpace.accessiblePrefix.go space b' access a l last pages =
      AddressSpace.accessiblePrefix.go space b access a l last pages := by
    intro pages
    induction pages with
    | zero => intro last; rfl
    | succ pages ih =>
      intro last
      simp only [AddressSpace.accessiblePrefix.go, allocated, ih]
  simp only [AddressSpace.accessiblePrefix, go]

theorem readPrefix_length_of_backing (space : AddressSpace) (b b' : BackingStore)
    (access : AddressSpace.Access) :
    ∀ l a, (space.readPrefix b' access a l).bytes.length =
      (space.readPrefix b access a l).bytes.length
  | 0, _ => rfl
  | l + 1, a => by
    simp only [AddressSpace.readPrefix]
    split
    · rfl
    · simp only [AddressSpace.readByte?, bind, Option.bind]
      cases space.resolve a with
      | none => rfl
      | some r =>
        obtain ⟨m, page, off⟩ := r
        by_cases allowed : m.permissions.allows access <;>
          simp [allowed, readPrefix_length_of_backing space b b' access l (a + 1)]

theorem WritablePrefixAllocated.of_backing {k : KernelData} {backing : BackingStore}
    {address length : Nat} (h : WritablePrefixAllocated k address length)
    (next : backing.nextPage = k.backing.nextPage) :
    WritablePrefixAllocated { k with backing } address length := by
  intro space found m hm hprefix
  rw [readPrefix_length_of_backing space k.backing backing] at hprefix
  rw [accessiblePrefix_of_nextPage next]
  exact h space found m hm hprefix

def IovecsWritableAllocated (k : KernelData) (buffers : List Iovec) : Prop :=
  ∀ buffer ∈ buffers, WritablePrefixAllocated k buffer.address buffer.length

theorem iovecsAccessible_of_backing (space : AddressSpace) (k : KernelData) (backing : BackingStore)
    (access : AddressSpace.Access) :
    ∀ buffers, iovecsAccessible space { k with backing } access buffers =
      iovecsAccessible space k access buffers
  | [] => rfl
  | buffer :: rest => by
    simp only [iovecsAccessible, readPrefix_length_of_backing space k.backing backing,
      iovecsAccessible_of_backing space k backing access rest]

theorem writeIovecBytes_isSome {task : Task} {space : AddressSpace} :
    ∀ (k : KernelData) (buffers : List Iovec) (bytes : List UInt8),
    k.currentTask? = some task → k.space? task.space = some space →
    (∀ buffer ∈ buffers, NoFilePages space buffer.address buffer.length) →
    IovecsWritableAllocated k buffers →
    bytes.length ≤ iovecsAccessible space k .write buffers →
    (writeIovecBytes k buffers bytes).isSome = true
  | _, [], _, _, _, _, _, _ => by simp [writeIovecBytes]
  | _, _ :: _, [], _, _, _, _, _ => by simp [writeIovecBytes]
  | k, buffer :: rest, byte :: bytes, htask, hspace, nofile, allocated, hlength => by
    have selected : k.currentSpace? = some space := by
      simp [KernelData.currentSpace?, htask, hspace]
    have noFile := nofile buffer List.mem_cons_self
    have hle := readPrefix_length space k.backing .write buffer.length buffer.address
    have bounded : ((byte :: bytes).take buffer.length).length ≤
        (space.readPrefix k.backing .write buffer.address buffer.length).bytes.length := by
      simp only [iovecsAccessible] at hlength
      split at hlength <;> simp only [List.length_take] <;> omega
    have copies := writeBytes_isSome_of_writable selected (allocated buffer List.mem_cons_self)
      noFile (by simp only [List.length_take]; omega) bounded
    obtain ⟨written, hw⟩ := Option.isSome_iff_exists.mp copies
    have hcopy := copyToUser_of_noFile (s := k) htask hspace (noFile.sub (a := buffer.address)
      (l := ((byte :: bytes).take buffer.length).length) (Nat.le_refl _)
      (by simp only [List.length_take]; omega))
    rw [hw] at hcopy
    simp only [writeIovecBytes, hcopy, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    apply writeIovecBytes_isSome { k with backing := written } rest _ htask hspace
      (fun b hb => nofile b (List.mem_cons_of_mem _ hb))
      (fun b hb => (allocated b (List.mem_cons_of_mem _ hb)).of_backing (writeBytes_nextPage hw))
    rw [iovecsAccessible_of_backing]
    simp only [iovecsAccessible] at hlength
    split at hlength
    · simp only [List.length_drop]; omega
    · simp only [List.length_drop]; omega

end LinuxUserProofs.VM
