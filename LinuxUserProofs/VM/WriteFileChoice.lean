import LinuxUserProofs.VM.WriteEvery

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private structure ReadsAnswers {α : Type} (m : SysM α) : Prop where
  run : ∀ (s : Syscalls.Context),
    (∃ err, (err = ReplyError.missing ∨ err = .invalid) ∧ m.run s = .error (.input err)) ∨
    ∃ a rest, m.run s = .ok (a, {s with answers := rest})

private theorem reads_pure {α : Type} (a : α) : ReadsAnswers (pure a) :=
  ⟨fun s => .inr ⟨a, s.answers, rfl⟩⟩

private theorem reads_invalid {α : Type} : ReadsAnswers (throw (.input .invalid) : SysM α) :=
  ⟨fun _ => .inl ⟨.invalid, .inr rfl, rfl⟩⟩

private theorem reads_next : ReadsAnswers readAnswer := by
  constructor
  rintro ⟨k, answers, events, growths, cpu⟩
  cases answers with
  | nil => exact .inl ⟨.missing, .inl rfl, rfl⟩
  | cons a rest => exact .inr ⟨a, rest, rfl⟩

private theorem reads_bind {α β : Type} {m : SysM α} {f : α → SysM β}
    (first : ReadsAnswers m) (then_ : ∀ a, ReadsAnswers (f a)) : ReadsAnswers (m >>= f) := by
  constructor
  intro s
  rcases first.run s with ⟨err, kind, h⟩ | ⟨a, rest, h⟩
  · exact .inl ⟨err, kind, by rw [StateT.run_bind, h]; rfl⟩
  · rcases (then_ a).run {s with answers := rest} with ⟨err, kind, hf⟩ | ⟨b, tail, hf⟩
    · exact .inl ⟨err, kind, by rw [StateT.run_bind, h]; exact hf⟩
    · exact .inr ⟨b, tail, by rw [StateT.run_bind, h]; exact hf⟩

private theorem error_reads (e : Errno) : ReadsAnswers (WriteError.read e) := by
  unfold WriteError.read
  repeat' first
    | exact reads_next
    | exact reads_invalid
    | apply reads_pure
    | apply reads_bind
    | intro a
    | split

private theorem mapped_check (fact : MissingFact) :
    (Recorded.known true).requireHolds fact = pure () := rfl

theorem writeFileChoice_every {k : KernelData} {c : WriteTransferContext}
    (r : WriteRegularContext k c) (m : FileMetadata) (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    (s : Syscalls.Context) :
    let parse := writeTransferChoice "write" .current k c m (some r)
    (∃ err, (err = ReplyError.missing ∨ err = .invalid) ∧ parse.run s = .error (.input err)) ∨
    ∃ choice rest, parse.run s = .ok (choice, {s with answers := rest}) := by
  apply (show ReadsAnswers _ from ?_).run s
  unfold writeTransferChoice
  simp only [mapped, mapped_check, ite_self, pure_bind]
  repeat' first
    | exact error_reads _
    | exact reads_next
    | exact reads_invalid
    | apply reads_pure
    | apply reads_bind
    | intro a
    | split

theorem writeFileChoice_positive {k : KernelData} {c : WriteTransferContext}
    (r : WriteRegularContext k c) (m : FileMetadata) (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    {n : Nat} (positive : 0 < n) (bounded : n ≤ r.bound)
    (s : Syscalls.Context) :
    (writeTransferChoice "write" .current k c m (some r)).run {s with answers := [.value n, .ok]} =
      .ok (.transferred ⟨r, ⟨n, bounded, by omega⟩⟩, {s with answers := []}) := by
  simp only [writeTransferChoice, mapped, mapped_check, pure_bind, ite_self]
  simp [readAnswer, transferCount?, bounded, Nat.ne_of_gt positive,
    StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, StateT.set, pure, StateT.pure, Except.bind, Except.pure]

theorem writeFileChoice_old_flag {k : KernelData} {c : WriteTransferContext}
    (r : WriteRegularContext k c) (m : FileMetadata) (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    (n : Nat) (s : Syscalls.Context) :
    (writeTransferChoice "write" .current k c m (some r)).run
      {s with answers := [.value n, .flag false]} = .error (.input .invalid) := by
  simp only [writeTransferChoice, mapped, mapped_check, pure_bind, ite_self]
  by_cases bounded : n ≤ r.bound <;>
    simp [readAnswer, bounded, StateT.run, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure,
      Except.bind, Except.pure] <;> rfl

theorem writeFileChoice_noError {k : KernelData} {c : WriteTransferContext}
    (r : WriteRegularContext k c) (m : FileMetadata) (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    {answers : List Answer} (clean : ∀ e, Answer.error e ∉ answers) (s : Syscalls.Context)
    {choice : TransferChoice .write .current WriteError (WriteTransferSuccess k c) (WriteTransferStopped k c)}
    (read : (writeTransferChoice "write" .current k c m (some r)).run {s with answers} =
      .ok (choice, {s with answers := []})) :
    ∃ count : TransferCount r.bound (c.request = 0 ∨ r.readablePrefix = 0),
      choice = .transferred ⟨r, count⟩ ∧ answers = [.value count.val, .ok] := by
  cases answers with
  | nil =>
    simp only [writeTransferChoice, mapped, mapped_check, ite_self, pure_bind] at read
    cases read
  | cons a tail =>
    cases a
    case error e => exact False.elim (clean e (by simp))
    case value n =>
      by_cases le : n ≤ r.bound
      · cases tail with
        | nil =>
          simp only [writeTransferChoice, mapped, mapped_check, pure_bind, ite_self] at read
          simp [readAnswer, le, StateT.run, bind, StateT.bind,
            get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
            Except.bind, pure, StateT.pure, Except.pure] at read
          cases read
        | cons b rest =>
          cases b
          case error e => exact False.elim (clean e (by simp))
          case ok =>
            by_cases permitted : n = 0 → c.request = 0 ∨ r.readablePrefix = 0
            · let count : TransferCount r.bound _ := ⟨n, le, permitted⟩
              have eq : (writeTransferChoice "write" .current k c m (some r)).run
                  {s with answers := .value n :: .ok :: rest} =
                  .ok (.transferred ⟨r, count⟩, {s with answers := rest}) := by
                simp only [writeTransferChoice, mapped, mapped_check, pure_bind, ite_self]
                simp [readAnswer, transferCount?, le,
                  count, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
                  set, MonadStateOf.set, StateT.set, Except.bind, pure, StateT.pure, Except.pure]
                split <;> first | rfl | contradiction
              rw [eq] at read
              cases read
              exact ⟨count, rfl, rfl⟩
            · simp only [writeTransferChoice, mapped, mapped_check, pure_bind, ite_self] at read
              simp [readAnswer, transferCount?, le, permitted,
                StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
                set, MonadStateOf.set, StateT.set, Except.bind, pure, StateT.pure, Except.pure] at read
              cases read
          all_goals
            simp only [writeTransferChoice, mapped, mapped_check, pure_bind, ite_self] at read
            simp [readAnswer, le, StateT.run, bind, StateT.bind, get,
              getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, Except.bind,
              pure, StateT.pure, Except.pure] at read
            cases read
      · simp only [writeTransferChoice, mapped, mapped_check, pure_bind, ite_self] at read
        simp [readAnswer, le, StateT.run, bind, StateT.bind, get,
          getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, Except.bind,
          pure, StateT.pure, Except.pure] at read
        cases read
    all_goals
      simp only [writeTransferChoice, mapped, mapped_check, pure_bind, ite_self] at read
      simp [readAnswer, StateT.run, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, Except.bind, pure,
        StateT.pure, Except.pure] at read
      cases read

end LinuxUserProofs.VM
