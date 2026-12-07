import LinuxUserProofs.VM.SyscallCommon
import LinuxUserProofs.VM.Recorded

namespace LinuxUserProofs.VM

open X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Files.Poll
open LinuxUser.Poll
open FileOperations (PollReadiness)
open LinuxUserProofs.Syscall
open X86.UserProcess (CodeMap)

variable {img : Image KernelData} {K : Knows} {L : Lifting img K}
  {growths : Option (List (AddressSpaceId × Nat))} {cpu : CpuInfo}

private theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

def pollEntries? (kernel : KernelData) (space : AddressSpace) (address count : Nat) :
    Option (List UInt8) :=
  if AddressSpace.isUserRange address (8 * count) then
    space.readBytes kernel.backing address (8 * count) else none

def pollRevent : PollReadiness → SysM (BitVec 16)
  | .determined revents => pure revents
  | .chosen filter => ReventsChoice.revents <$> ReventsChoice.read filter

def pollQuery (entries : List Entry) : SysM (List (BitVec 16) × Bool) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let readiness ← entries.mapM (readiness kernel table)
  let revents ← readiness.mapM pollRevent
  return (revents, readiness.any (·.isChosen))

def pollRegistrations (entries : List Entry) : SysM (List (OpenFileId × Nat)) := do
  let table ← getFileTable
  let kernel := (← get).kernel
  let targets := entries.filterMap fun entry => do
    guard (entry.descriptor.toInt ≥ 0)
    let descriptor ← table.descriptors.get? entry.descriptor.toNat
    let file ← kernel.openFiles.openFiles.get? descriptor.openFileId
    guard (!file.hasFlag Files.OpenFlags.O_PATH)
    return (descriptor.openFileId, file)
  targets.filterMapM fun (id, file) => do
    if file.target.canPoll == some false then return none
    return some (id, ← FileOperations.pollWaitQueues file)

def pollWriteStep (address : Nat) (entry : BitVec 16 × Nat) (_ : PUnit) :
    SysM (ForInStep PUnit) := do
  let some next := (← get).kernel.copyToUser (address + 8 * entry.2 + 6)
      [UInt8.ofNat (entry.1.toNat % 256), UInt8.ofNat (entry.1.toNat / 256)]
    | throw (.input .invalid)
  setKernel next
  return .yield PUnit.unit

def pollFinish (address : Nat) (revents : List (BitVec 16)) (failure : Option Errno) :
    SysM Outcome := do
  let count := revents.length
  let ready := (revents.filter (· != 0)).length
  let written ← readCount
  if written > count then throw (.input .invalid)
  let kernel := (← get).kernel
  if let some space := kernel.currentSpace? then
    checkShortCopyFault written
      (space.accessiblePrefix kernel.backing .write address (entrySize * count) / entrySize)
  if !AddressSpace.isUserRange address (8 * count) then return .returns Errno.EFAULT.result
  forIn (revents.take written).zipIdx PUnit.unit (pollWriteStep address)
  if written < count then failStore (BitVec.ofNat 64 (address + 8 * written + 6)) 2
  return .returns <| if written < count then Errno.EFAULT.result
    else match failure with
      | some error => error.result
      | none => BitVec.ofNat 64 ready

def pollAfterCopy (waits : Bool) (deadline : SysM (Option Deadline)) (kernel : KernelData)
    (space : AddressSpace) (address count : Nat) : SysM Outcome := do
  let some bytes := if count = 0 then some [] else pollEntries? kernel space address count
    | return .returns Errno.EFAULT.result
  let entries := (List.range count).map fun index => Entry.decode (bytes.drop (8 * index))
  let (revents, external) ← pollQuery entries
  let registered ← pollRegistrations entries
  let mayAllocate := external || (registered.map (·.2)).sum > N_INLINE_POLL_ENTRIES
  let ready := revents.any (· != 0)
  let waitFailed := match ← WaitAllocation.read (waits && mayAllocate && !ready) with
    | .outOfMemory _ => some Errno.ENOMEM
    | .allocated => none
  if ready || !waits || waitFailed.isSome then return ← pollFinish address revents waitFailed
  block (.poll { entries, address, deadline := ← deadline
                 references := registered.flatMap fun (id, queues) => List.replicate queues id })

def pollCopyIn (count : Nat) (cont : SysM Outcome) : SysM Outcome := do
  if let .failed error _ ← CopyChoice.read count then return .returns error.result
  cont

def pollRun (address count : Nat) (waits : Bool) (deadline : SysM (Option Deadline)) :
    SysM Outcome := do
  let limit ← Files.resourceLimit RLIMIT_NOFILE
  if count > limit.soft.toNat then return .returns Errno.EINVAL.result
  let kernel := (← get).kernel
  let space ← getAddressSpace
  checkUserAccess .read address (8 * count)
  checkUserAccess .write address (8 * count)
  if count > 0 && (pollEntries? kernel space address (min count N_STACK_PPS)).isNone then
    return .returns Errno.EFAULT.result
  pollCopyIn count (pollAfterCopy waits deadline kernel space address count)

def pollBody (arguments : Poll.Arguments) : SysM Outcome :=
  pollRun arguments.entries.toNat arguments.count.toNat (arguments.timeout != 0)
    (if arguments.timeout.toInt > 0 then some <$> Time.deadlineAfter arguments.timeout.toNat
      else pure none)

theorem pollBody_eq (arguments : Poll.Arguments) : Poll.execute arguments = pollBody arguments := rfl

def pollReplies : List PollReadiness → List Answer → Except ReplyError (List (BitVec 16) × List Answer)
  | [], answers => .ok ([], answers)
  | .determined r :: rs, answers => (pollReplies rs answers).map fun p => (r :: p.1, p.2)
  | .chosen _ :: _, [] => .error .missing
  | .chosen filter :: rs, .value v :: answers =>
    if v ≥ 2 ^ 16 then .error .invalid
    else if (BitVec.ofNat 16 v &&& ~~~filter != 0) = true then .error .invalid
    else (pollReplies rs answers).map fun p => (BitVec.ofNat 16 v :: p.1, p.2)
  | .chosen _ :: _, _ :: _ => .error .invalid

theorem pollRevent_value_run (k : KernelData) (ev : List Event) (f : BitVec 16) (v : Nat)
    (answers : List Answer) :
    (pollRevent (.chosen f)).run ⟨k, .value v :: answers, ev, growths, cpu⟩ =
      if v ≥ 2 ^ 16 then .error (.input .invalid)
      else if (BitVec.ofNat 16 v &&& ~~~f != 0) = true then .error (.input .invalid)
      else .ok (BitVec.ofNat 16 v, ⟨k, answers, ev, growths, cpu⟩) := by
  by_cases big : v ≥ 2 ^ 16 <;> by_cases within : BitVec.ofNat 16 v &&& ~~~f = 0#16 <;>
    simp [pollRevent, ReventsChoice.read, readAnswer, big, within, Functor.map, StateT.map,
      StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
      MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind, throw, throwThe,
      MonadExceptOf.throw, StateT.lift]

theorem pollRevent_other_run (k : KernelData) (ev : List Event) (f : BitVec 16) (a : Answer)
    (answers : List Answer) (ha : ∀ v, a ≠ .value v) :
    (pollRevent (.chosen f)).run ⟨k, a :: answers, ev, growths, cpu⟩ =
      .error (.input .invalid) := by
  cases a with
  | value v => exact absurd rfl (ha v)
  | _ => rfl

theorem pollRevents_run (k : KernelData) (ev : List Event) :
    ∀ (rs : List PollReadiness) (answers : List Answer),
    (rs.mapM pollRevent).run ⟨k, answers, ev, growths, cpu⟩ = match pollReplies rs answers with
      | .ok p => .ok (p.1, ⟨k, p.2, ev, growths, cpu⟩)
      | .error e => .error (.input e)
  | [], answers => rfl
  | .determined r :: rs, answers => by
    have ih := pollRevents_run k ev rs answers
    simp only [List.mapM_cons, pollRevent, pollReplies, StateT.run_bind, StateT.run_pure,
      pure_bind] at ih ⊢
    rw [ih]
    cases pollReplies rs answers <;> rfl
  | .chosen f :: rs, [] => by
    simp [List.mapM_cons, pollRevent, ReventsChoice.read, pollReplies, readAnswer, StateT.run,
      bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, Except.pure, pure, Functor.map, StateT.map]
  | .chosen f :: rs, .value v :: answers => by
    have ih := pollRevents_run k ev rs answers
    simp only [List.mapM_cons, StateT.run_bind, pollRevent_value_run, pollReplies]
    split
    · rfl
    split
    · rfl
    have okBind : ∀ {α β : Type} (a : α) (g : α → Except Stop β),
        (Except.ok a >>= g) = g a := fun _ _ => rfl
    rw [okBind]
    dsimp only
    rw [ih]
    cases pollReplies rs answers <;> rfl
  | .chosen f :: rs, .error e :: answers => by
    simp only [List.mapM_cons, StateT.run_bind,
      pollRevent_other_run k ev f (.error e) answers (fun _ h => by cases h)]
    rfl
  | .chosen f :: rs, .flag b :: answers => by
    simp only [List.mapM_cons, StateT.run_bind,
      pollRevent_other_run k ev f (.flag b) answers (fun _ h => by cases h)]
    rfl
  | .chosen f :: rs, .bytes b :: answers => by
    simp only [List.mapM_cons, StateT.run_bind,
      pollRevent_other_run k ev f (.bytes b) answers (fun _ h => by cases h)]
    rfl
  | .chosen f :: rs, .yield :: answers => by
    simp only [List.mapM_cons, StateT.run_bind,
      pollRevent_other_run k ev f .yield answers (fun _ h => by cases h)]
    rfl
  | .chosen f :: rs, .ok :: answers => by
    simp only [List.mapM_cons, StateT.run_bind,
      pollRevent_other_run k ev f .ok answers (fun _ h => by cases h)]
    rfl
  | .chosen f :: rs, .interrupt :: answers => by
    simp only [List.mapM_cons, StateT.run_bind,
      pollRevent_other_run k ev f .interrupt answers (fun _ h => by cases h)]
    rfl

def pollWrites (k : KernelData) (address : Nat) : List (BitVec 16 × Nat) → Option KernelData
  | [] => some k
  | entry :: rest => (k.copyToUser (address + 8 * entry.2 + 6)
      [UInt8.ofNat (entry.1.toNat % 256), UInt8.ofNat (entry.1.toNat / 256)]).bind
      fun next => pollWrites next address rest

theorem pollWriteLoop_run (address : Nat) :
    ∀ (writes : List (BitVec 16 × Nat)) (k : KernelData) (answers : List Answer)
      (ev : List Event),
    (forIn writes PUnit.unit (pollWriteStep address)).run ⟨k, answers, ev, growths, cpu⟩ =
      match pollWrites k address writes with
      | some k' => .ok (PUnit.unit, ⟨k', answers, ev, growths, cpu⟩)
      | none => .error (.input .invalid)
  | [], k, answers, ev => rfl
  | entry :: rest, k, answers, ev => by
    simp only [List.forIn_cons, pollWrites, StateT.run_bind]
    cases hcopy : k.copyToUser (address + 8 * entry.2 + 6)
        [UInt8.ofNat (entry.1.toNat % 256), UInt8.ofNat (entry.1.toNat / 256)] with
    | none =>
      simp only [pollWriteStep, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure, Except.bind, hcopy, Option.bind_none]
      rfl
    | some next =>
      have ih := pollWriteLoop_run address rest next answers ev
      simp only [pollWriteStep, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure, Except.bind, hcopy, Option.bind_some, setKernel, modify,
        modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at ih ⊢
      exact ih

def shortFault (count reachable : Nat) (answers : List Answer) : Except ReplyError (List Answer) :=
  if count < reachable then
    match answers with
    | [] => .error .missing
    | .error error :: rest => if error != Errno.EFAULT then .error .invalid else .ok rest
    | _ :: _ => .error .invalid
  else .ok answers

theorem checkShortCopyFault_run (count reachable : Nat) (k : KernelData) (answers : List Answer)
    (ev : List Event) :
    checkShortCopyFault count reachable ⟨k, answers, ev, growths, cpu⟩ =
      match shortFault count reachable answers with
      | .ok rest => .ok ((), ⟨k, rest, ev, growths, cpu⟩)
      | .error e => .error (.input e) := by
  unfold checkShortCopyFault shortFault
  by_cases h : count < reachable
  · simp only [h, ↓reduceIte]
    rcases answers with _ | ⟨a, rest⟩
    · rfl
    · cases a with
      | error e =>
        cases he : (e != Errno.EFAULT) <;>
          simp [he, readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
            StateT.set, MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind, throw,
            throwThe, MonadExceptOf.throw, StateT.lift]
      | _ => rfl
  · simp only [h, ↓reduceIte]
    rfl

theorem shortFault_notGrowth {count reachable : Nat} {answers : List Answer} {e : ReplyError}
    (h : shortFault count reachable answers = .error e) : NotGrowth e := by
  unfold shortFault at h
  split at h
  · split at h
    · cases h; exact fun _ _ _ _ => nofun
    · split at h
      · cases h; exact fun _ _ _ _ => nofun
      · cases h
    · cases h; exact fun _ _ _ _ => nofun
  · cases h

theorem pollFinish_run (address : Nat) (revents : List (BitVec 16)) (k : KernelData)
    (answers : List Answer) (ev : List Event)
    (hrange : AddressSpace.isUserRange address (8 * revents.length) = true) :
    (∃ e, NotGrowth e ∧
      (pollFinish address revents none).run ⟨k, answers, ev, growths, cpu⟩ = .error (.input e)) ∨
    ∃ w rest k', w ≤ revents.length ∧
      pollWrites k address (revents.take w).zipIdx = some k' ∧
      (pollFinish address revents none).run ⟨k, answers, ev, growths, cpu⟩ =
        .ok (.returns (if w < revents.length then Errno.EFAULT.result
          else BitVec.ofNat 64 (revents.filter (· != 0)).length),
          ⟨if w < revents.length then
            k'.failedStore (BitVec.ofNat 64 (address + 8 * w + 6)).toNat 2 else k', rest, ev,
            growths, cpu⟩) := by
  cases answers with
  | nil =>
    left
    exact ⟨.missing, fun _ _ _ _ => nofun, rfl⟩
  | cons a rest =>
    cases a with
    | value w =>
      by_cases hw : w > revents.length
      · left
        refine ⟨.invalid, fun _ _ _ _ => nofun, ?_⟩
        simp [pollFinish, readCount, readAnswer, hw, StateT.run, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure,
          Except.pure, Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift]
      · simp only [pollFinish, readCount, readAnswer, StateT.run, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure,
          Except.pure, Except.bind, hw, hrange, ite_false, Bool.not_true, Bool.false_eq_true]
        rcases hsp : k.currentSpace? with _ | space
        all_goals try
          simp only [StateT.bind, checkShortCopyFault_run]
          rcases hsf : shortFault w (space.accessiblePrefix k.backing .write address
              (entrySize * revents.length) / entrySize) rest with e | rest
          · exact Or.inl ⟨e, shortFault_notGrowth hsf, rfl⟩
        all_goals
          have loop := pollWriteLoop_run (growths := growths) (cpu := cpu) address
            (revents.take w).zipIdx k rest ev
          cases hwrites : pollWrites k address (revents.take w).zipIdx with
          | none =>
            left
            refine ⟨.invalid, fun _ _ _ _ => nofun, ?_⟩
            rw [hwrites] at loop
            simp only [StateT.run, StateT.bind, bind, Except.bind] at loop ⊢
            rw [loop]
          | some k' =>
            right
            refine ⟨w, rest, k', by omega, hwrites, ?_⟩
            rw [hwrites] at loop
            simp only [StateT.run, StateT.bind, bind, Except.bind] at loop ⊢
            rw [loop]
            by_cases hlt : w < revents.length
            · simp only [hlt, ite_true, failStore, modifyKernel, setKernel, modify, modifyGet,
                MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get,
                StateT.get, StateT.bind, StateT.pure, Except.bind, Except.pure, pure, bind]
            · simp only [hlt, ite_false, StateT.pure, Except.pure, pure]
    | _ =>
      left
      exact ⟨.invalid, fun _ _ _ _ => nofun, rfl⟩

def pollEntryList (bytes : List UInt8) (count : Nat) : List Entry :=
  (List.range count).map fun index => Entry.decode (bytes.drop (8 * index))

theorem readiness_mapM_run (k : KernelData) (table : FileTable) (rd : Entry → PollReadiness)
    (ctx : Context) : ∀ (entries : List Entry),
    (∀ e ∈ entries, ∀ ctx, (readiness k table e).run ctx = .ok (rd e, ctx)) →
    (entries.mapM (readiness k table)).run ctx = .ok (entries.map rd, ctx)
  | [], _ => rfl
  | e :: rest, h => by
    have ih := readiness_mapM_run k table rd ctx rest (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [List.mapM_cons, StateT.run_bind, h e List.mem_cons_self, except_ok_bind, ih,
      List.map_cons, StateT.run_pure]
    rfl

theorem pollQuery_run (k : KernelData) (table : FileTable) (rd : Entry → PollReadiness)
    (entries : List Entry) (answers : List Answer) (ev : List Event)
    (htable : k.currentFileTable? = some table)
    (hready : ∀ e ∈ entries, ∀ ctx, (readiness k table e).run ctx = .ok (rd e, ctx)) :
    (pollQuery entries).run ⟨k, answers, ev, growths, cpu⟩ =
      match pollReplies (entries.map rd) answers with
      | .ok p => .ok ((p.1, (entries.map rd).any (·.isChosen)), ⟨k, p.2, ev, growths, cpu⟩)
      | .error e => .error (.input e) := by
  have hmap := readiness_mapM_run k table rd ⟨k, answers, ev, growths, cpu⟩ entries hready
  have hrev := pollRevents_run (growths := growths) (cpu := cpu) k ev (entries.map rd) answers
  simp only [pollQuery, getFileTable, StateT.run_bind, StateT.run_get, pure_bind, htable,
    StateT.run_pure, except_ok_bind, hmap, hrev]
  cases pollReplies (List.map rd entries) answers <;> rfl

def PollEntryTarget (k : KernelData) (e : Entry) (t : OpenTarget) : Prop :=
  t.canPoll = some false ∨ (∃ x, t = .eventfd x) ∨
    (match t with
      | .timerfd _ => e.events &&& POLLIN = 0
      | .pipe id => (k.pipe? id).isSome = true
      | other => other = .external) ∨ ∃ tty, t = .tty tty

def PollTargetsOk (k : KernelData) (table : FileTable) (entries : List Entry) : Prop :=
  ∀ e ∈ entries, e.descriptor.toInt ≥ 0 → ∀ d, table.descriptors.get? e.descriptor.toNat = some d →
    ∀ file, k.openFiles.openFiles.get? d.openFileId = some file →
      file.hasFlag Files.OpenFlags.O_PATH = false → PollEntryTarget k e file.target

theorem filterMapM_loop_run {α β : Type} (g : α → SysM (Option β)) (ctx : Context) :
    ∀ (as : List α) (bs : List β), (∀ a ∈ as, ∃ r, (g a).run ctx = .ok (r, ctx)) →
      ∃ ys, (List.filterMapM.loop g as bs).run ctx = .ok (ys, ctx)
  | [], bs, _ => ⟨bs.reverse, rfl⟩
  | a :: as, bs, hg => by
    obtain ⟨r, hr⟩ := hg a List.mem_cons_self
    have hg' : ∀ a ∈ as, ∃ r, (g a).run ctx = .ok (r, ctx) :=
      fun a' ha' => hg a' (List.mem_cons_of_mem _ ha')
    simp only [List.filterMapM.loop, StateT.run_bind, hr, except_ok_bind]
    cases r with
    | none => exact filterMapM_loop_run g ctx as bs hg'
    | some b => exact filterMapM_loop_run g ctx as (b :: bs) hg'

theorem pollRegistrations_run (k : KernelData) (table : FileTable) (entries : List Entry)
    (answers : List Answer) (ev : List Event) (htable : k.currentFileTable? = some table)
    (htargets : PollTargetsOk k table entries) :
    ∃ regs, (pollRegistrations entries).run ⟨k, answers, ev, growths, cpu⟩ =
      .ok (regs, ⟨k, answers, ev, growths, cpu⟩) := by
  simp only [pollRegistrations, getFileTable, StateT.run_bind, StateT.run_get, pure_bind, htable,
    StateT.run_pure]
  unfold List.filterMapM
  apply filterMapM_loop_run
  intro x hx
  obtain ⟨e, he, hfx⟩ := List.mem_filterMap.mp hx
  simp only [Option.bind_eq_bind, guard, Option.pure_def] at hfx
  by_cases hnn : e.descriptor.toInt ≥ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hnn)] at hfx
    cases hd : table.descriptors.get? e.descriptor.toNat with
    | none => simp [-Std.TreeMap.get?_eq_getElem?, hd] at hfx
    | some d =>
      cases hf : k.openFiles.openFiles.get? d.openFileId with
      | none => simp [-Std.TreeMap.get?_eq_getElem?, hd, hf] at hfx
      | some file =>
        by_cases hpath : file.hasFlag OpenFlags.O_PATH = false
        · have hx' : x = (d.openFileId, file) := by
            simp [-Std.TreeMap.get?_eq_getElem?, hd, hf, hpath] at hfx
            exact hfx.symm
          subst hx'
          rcases htargets e he hnn d hd file hf hpath with hno | ⟨y, hy⟩ | hy | ⟨t, hy⟩
          · exact ⟨none, by simp [hno, StateT.run, pure, StateT.pure, Except.pure]⟩
          · refine ⟨some (d.openFileId, 1), ?_⟩
            simp only [FileOperations.pollWaitQueues, hy]
            rfl
          · cases eqTarget : file.target <;> simp [eqTarget] at hy
            all_goals simp only [FileOperations.pollWaitQueues, eqTarget]
            all_goals exact ⟨_, rfl⟩
          · refine ⟨some (d.openFileId, 2), ?_⟩
            simp only [FileOperations.pollWaitQueues, hy]
            rw [ite_eq_right (by simp [OpenTarget.canPoll, OpenTarget.properties])]
            simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
              pure, StateT.pure, Except.pure, Except.bind]
            cases k.ttyRole? t with
            | none => rfl
            | some role => cases role <;> rfl
        · simp [-Std.TreeMap.get?_eq_getElem?, hd, hf, hpath, failure] at hfx
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hnn)] at hfx
    simp [failure] at hfx

def pollStores (space : AddressSpace) (backing : BackingStore) (address : Nat) :
    List (BitVec 16 × Nat) → Option BackingStore
  | [] => some backing
  | entry :: rest => (space.writeBytes backing (address + 8 * entry.2 + 6)
      [UInt8.ofNat (entry.1.toNat % 256), UInt8.ofNat (entry.1.toNat / 256)]).bind
      fun next => pollStores space next address rest

def PossibleRevents : List PollReadiness → List (BitVec 16) → Prop
  | [], [] => True
  | .determined r :: rs, v :: vs => v = r ∧ PossibleRevents rs vs
  | .chosen f :: rs, v :: vs => v &&& ~~~f = 0 ∧ PossibleRevents rs vs
  | _, _ => False

theorem pollReplies_possible : ∀ (rs : List PollReadiness) (answers : List Answer)
    (revents : List (BitVec 16)) (rest : List Answer),
    pollReplies rs answers = .ok (revents, rest) → PossibleRevents rs revents
  | [], answers, revents, rest, h => by
    simp only [pollReplies, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    trivial
  | .determined r :: rs, answers, revents, rest, h => by
    simp only [pollReplies] at h
    cases hr : pollReplies rs answers with
    | error e => rw [hr] at h; cases h
    | ok p =>
      rw [hr] at h
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, pollReplies_possible rs answers p.1 p.2 hr⟩
  | .chosen f :: rs, [], revents, rest, h => by simp [pollReplies] at h
  | .chosen f :: rs, .value v :: answers, revents, rest, h => by
    simp only [pollReplies] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hmask
    cases hr : pollReplies rs answers with
    | error e => rw [hr] at h; cases h
    | ok p =>
      rw [hr] at h
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨?_, pollReplies_possible rs answers p.1 p.2 hr⟩
      simpa using hmask
  | .chosen f :: rs, .error _ :: answers, revents, rest, h => by simp [pollReplies] at h
  | .chosen f :: rs, .flag _ :: answers, revents, rest, h => by simp [pollReplies] at h
  | .chosen f :: rs, .bytes _ :: answers, revents, rest, h => by simp [pollReplies] at h

theorem PossibleRevents.length : ∀ {rs : List PollReadiness} {revents : List (BitVec 16)},
    PossibleRevents rs revents → revents.length = rs.length
  | [], [], _ => rfl
  | .determined _ :: _, _ :: _, h => by
    simp only [List.length_cons, PossibleRevents.length h.2]
  | .chosen _ :: _, _ :: _, h => by
    simp only [List.length_cons, PossibleRevents.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => by cases ‹PollReadiness› <;> exact h.elim

theorem pollReplies_length (rs : List PollReadiness) (answers : List Answer)
    (revents : List (BitVec 16)) (rest : List Answer)
    (h : pollReplies rs answers = .ok (revents, rest)) : revents.length = rs.length :=
  (pollReplies_possible rs answers revents rest h).length

theorem pollReplies_notGrowth : ∀ (rs : List PollReadiness) (answers : List Answer) (e : ReplyError),
    pollReplies rs answers = .error e → NotGrowth e
  | [], answers, e, h => by simp [pollReplies] at h
  | .determined r :: rs, answers, e, h => by
    simp only [pollReplies] at h
    cases hr : pollReplies rs answers with
    | error e' =>
      rw [hr] at h
      simp only [Except.map, Except.error.injEq] at h
      subst h
      exact pollReplies_notGrowth rs answers e' hr
    | ok p => rw [hr] at h; cases h
  | .chosen f :: rs, [], e, h => by
    simp only [pollReplies, Except.error.injEq] at h
    subst h
    exact fun _ _ _ _ => nofun
  | .chosen f :: rs, .value v :: answers, e, h => by
    simp only [pollReplies] at h
    split at h
    · simp only [Except.error.injEq] at h; subst h; exact fun _ _ _ _ => nofun
    split at h
    · simp only [Except.error.injEq] at h; subst h; exact fun _ _ _ _ => nofun
    cases hr : pollReplies rs answers with
    | error e' =>
      rw [hr] at h
      simp only [Except.map, Except.error.injEq] at h
      subst h
      exact pollReplies_notGrowth rs answers e' hr
    | ok p => rw [hr] at h; cases h
  | .chosen f :: rs, .error _ :: answers, e, h
  | .chosen f :: rs, .flag _ :: answers, e, h
  | .chosen f :: rs, .bytes _ :: answers, e, h
  | .chosen f :: rs, .yield :: answers, e, h
  | .chosen f :: rs, .ok :: answers, e, h
  | .chosen f :: rs, .interrupt :: answers, e, h => by
    simp only [pollReplies, Except.error.injEq] at h
    subst h
    exact fun _ _ _ _ => nofun

theorem pollWrites_of_noFile {k : KernelData} {task : Task} {space : AddressSpace}
    {address n : Nat} (htask : k.currentTask? = some task)
    (hspace : k.space? task.space = some space) (h : NoFilePages space address (8 * n)) :
    ∀ (writes : List (BitVec 16 × Nat)) (backing : BackingStore), (∀ e ∈ writes, e.2 < n) →
      pollWrites { k with backing } address writes =
        (pollStores space backing address writes).map fun b => { k with backing := b }
  | [], backing, _ => rfl
  | e :: rest, backing, hw => by
    have he := hw e List.mem_cons_self
    have hnf : NoFilePages space (address + 8 * e.2 + 6)
        [UInt8.ofNat (e.1.toNat % 256), UInt8.ofNat (e.1.toNat / 256)].length :=
      h.sub (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
    rw [pollWrites, copyToUser_of_noFile (s := { k with backing }) htask hspace hnf]
    simp only [pollStores]
    cases space.writeBytes backing (address + 8 * e.2 + 6)
        [UInt8.ofNat (e.1.toNat % 256), UInt8.ofNat (e.1.toNat / 256)] with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.bind_some]
      exact pollWrites_of_noFile htask hspace h rest b
        (fun e' he' => hw e' (List.mem_cons_of_mem _ he'))

inductive PollOutcome (k : KernelData) (space : AddressSpace) (address soft : Nat)
    (rs : List PollReadiness) : BitVec 64 → KernelData → Prop where
  | tooMany (h : soft < rs.length) : PollOutcome k space address soft rs Errno.EINVAL.result k
  | fault (h : rs.length ≤ soft) : PollOutcome k space address soft rs Errno.EFAULT.result k
  | stored (h : rs.length ≤ soft) (revents : List (BitVec 16)) (w : Nat) (backing : BackingStore)
      (hpossible : PossibleRevents rs revents) (hw : w ≤ rs.length)
      (hstores : pollStores space k.backing address (revents.take w).zipIdx = some backing) :
      PollOutcome k space address soft rs
        (if w < rs.length then Errno.EFAULT.result
          else BitVec.ofNat 64 (revents.filter (· != 0)).length)
        { k with backing }

theorem resourceLimit_run (k : KernelData) (answers : List Answer) (ev : List Event)
    (process : Process) (limit : ResourceLimit) (hproc : k.currentProcess? = some process)
    {resource : Nat} (hlimit : process.limits.get? resource = some limit) :
    (Files.resourceLimit resource).run ⟨k, answers, ev, growths, cpu⟩ =
      .ok (limit, ⟨k, answers, ev, growths, cpu⟩) := by
  have known : (process.limits.limit resource).toOption = some limit := by
    simp only [ResourceLimits.limit, Recorded.toOption_ofOption, hlimit]
  simp [Files.resourceLimit, getProcess, hproc, StateT.run, bind, StateT.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
    Recorded.require_run_of_toOption known]

theorem pollEntryList_length (bytes : List UInt8) (n : Nat) :
    (pollEntryList bytes n).length = n := by
  simp [pollEntryList]

theorem waitAllocation_read_false {mayFail : Bool} (no : mayFail = false) (k : KernelData)
    (answers : List Answer) (ev : List Event) (growths : Option (List (AddressSpaceId × Nat)))
    (cpu : CpuInfo) :
    WaitAllocation.read mayFail ⟨k, answers, ev, growths, cpu⟩ =
      match answers with
      | .error _ :: _ => .error (.input .invalid)
      | _ => .ok (.allocated, ⟨k, answers, ev, growths, cpu⟩) := by
  subst no
  rcases answers with _ | ⟨a, rest⟩
  · rfl
  · cases a
    case error err =>
      simp [WaitAllocation.read, readLeadingError?, peekError?, peekAnswer?, bind, StateT.bind,
        get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure,
        throw, throwThe, MonadExceptOf.throw, StateT.lift]
    all_goals rfl

theorem waitAllocation_read_false_run {mayFail : Bool} (no : mayFail = false) (k : KernelData)
    (answers : List Answer) (ev : List Event) (growths : Option (List (AddressSpaceId × Nat)))
    (cpu : CpuInfo) :
    (WaitAllocation.read mayFail).run ⟨k, answers, ev, growths, cpu⟩ =
      match answers with
      | .error _ :: _ => .error (.input .invalid)
      | _ => .ok (.allocated, ⟨k, answers, ev, growths, cpu⟩) :=
  waitAllocation_read_false no k answers ev growths cpu

theorem pollAfterCopy_run (k : KernelData) (args : RawArguments) (answers : List Answer)
    (space : AddressSpace) (table : FileTable) (bytes : List UInt8) (rd : Entry → PollReadiness)
    (deadline : SysM (Option Deadline)) (htable : k.currentFileTable? = some table)
    (hpos : 0 < (args.arg2.setWidth 32).toNat)
    (hbytes : pollEntries? k space args.arg1.toNat (args.arg2.setWidth 32).toNat = some bytes)
    (hready : ∀ e ∈ pollEntryList bytes (args.arg2.setWidth 32).toNat, ∀ ctx,
      (readiness k table e).run ctx = .ok (rd e, ctx))
    (htargets : PollTargetsOk k table (pollEntryList bytes (args.arg2.setWidth 32).toNat))
    (hrange : AddressSpace.isUserRange args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat) = true) :
    (∃ e, NotGrowth e ∧ (pollAfterCopy false deadline k space args.arg1.toNat
      (args.arg2.setWidth 32).toNat).run ⟨k, answers, [], growths, cpu⟩ = .error (.input e)) ∨
    ∃ revents w rest k', PossibleRevents ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd)
        revents ∧ revents.length = (args.arg2.setWidth 32).toNat ∧
      w ≤ (args.arg2.setWidth 32).toNat ∧
      pollWrites k args.arg1.toNat (revents.take w).zipIdx = some k' ∧
      (pollAfterCopy false deadline k space args.arg1.toNat
        (args.arg2.setWidth 32).toNat).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (.returns (if w < (args.arg2.setWidth 32).toNat then Errno.EFAULT.result
          else BitVec.ofNat 64 (revents.filter (· != 0)).length),
          ⟨if w < (args.arg2.setWidth 32).toNat then
            k'.failedStore (BitVec.ofNat 64 (args.arg1.toNat + 8 * w + 6)).toNat 2 else k',
            rest, [], growths, cpu⟩) := by
  have hn0 : (args.arg2.setWidth 32).toNat ≠ 0 := by omega
  have hquery := pollQuery_run (growths := growths) (cpu := cpu) k table rd
    (pollEntryList bytes (args.arg2.setWidth 32).toNat)
    answers [] htable hready
  have hlen : ∀ revents rest, pollReplies ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd)
      answers = .ok (revents, rest) → revents.length = (args.arg2.setWidth 32).toNat := by
    intro revents rest h
    rw [pollReplies_length _ _ _ _ h, List.length_map, pollEntryList_length]
  simp only [pollAfterCopy, hn0, ite_false, hbytes, StateT.run_bind]
  rw [show (List.map (fun index => Entry.decode (List.drop (8 * index) bytes))
    (List.range (BitVec.setWidth 32 args.arg2).toNat)) =
      pollEntryList bytes (args.arg2.setWidth 32).toNat from rfl, hquery]
  cases hr : pollReplies ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd) answers with
  | error e =>
    left
    exact ⟨e, pollReplies_notGrowth _ _ _ hr, rfl⟩
  | ok p =>
    obtain ⟨revents, rest⟩ := p
    have hrlen := hlen revents rest hr
    have hpossible := pollReplies_possible _ _ _ _ hr
    obtain ⟨regs, hreg⟩ := pollRegistrations_run (growths := growths) (cpu := cpu) k table
      (pollEntryList bytes (args.arg2.setWidth 32).toNat) rest [] htable htargets
    have key : (∃ e, NotGrowth e ∧
          (pollFinish args.arg1.toNat revents none).run ⟨k, rest, [], growths, cpu⟩ =
            .error (.input e)) ∨
        ∃ revents' w rest' k', PossibleRevents
            ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd) revents' ∧
          revents'.length = (args.arg2.setWidth 32).toNat ∧ w ≤ (args.arg2.setWidth 32).toNat ∧
          pollWrites k args.arg1.toNat (revents'.take w).zipIdx = some k' ∧
          (pollFinish args.arg1.toNat revents none).run ⟨k, rest, [], growths, cpu⟩ =
            .ok (.returns (if w < (args.arg2.setWidth 32).toNat then Errno.EFAULT.result
              else BitVec.ofNat 64 (revents'.filter (· != 0)).length),
              ⟨if w < (args.arg2.setWidth 32).toNat then
                k'.failedStore (BitVec.ofNat 64 (args.arg1.toNat + 8 * w + 6)).toNat 2 else k',
                rest', [], growths, cpu⟩) := by
      rcases pollFinish_run args.arg1.toNat revents k rest [] (by rw [hrlen]; exact hrange) with
        hrej | ⟨w, rest', k', hw, hwrites, hfin⟩
      · exact Or.inl hrej
      · rw [hrlen] at hw hfin
        exact Or.inr ⟨revents, w, rest', k', hpossible, hrlen, hw, hwrites, hfin⟩
    simp only [except_ok_bind, hreg, Bool.not_false, Bool.false_and, Bool.or_true, Bool.true_or, ↓reduceIte,
      waitAllocation_read_false_run]
    rcases rest with _ | ⟨a, tail⟩
    · exact key
    · cases a with
      | error err =>
        left
        exact ⟨.invalid, fun _ _ _ _ => nofun, rfl⟩
      | value _ | flag _ | bytes _ | yield | ok | interrupt => exact key

theorem pollCopyIn_fault (n : Nat) (hn : 0 < n) (rest : List Answer) (cont : SysM Outcome)
    (k : KernelData) (ev : List Event) :
    (pollCopyIn n cont).run ⟨k, .error Errno.EFAULT :: rest, ev, growths, cpu⟩ =
      .ok (.returns Errno.EFAULT.result, ⟨k, rest, ev, growths, cpu⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  first
    | (cases rest <;> rfl)
    | (simp [pollCopyIn, CopyChoice.read, oneAnswerLeft, readLeadingError?, peekError?,
        peekAnswer?, readAnswer, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure, Except.bind,
        Except.pure] <;> rfl)

theorem pollCopyIn_pass (n : Nat) (hn : n ≤ N_STACK_PPS) (answers : List Answer)
    (hans : ∀ rest, answers ≠ .error Errno.EFAULT :: rest) (cont : SysM Outcome)
    (k : KernelData) (ev : List Event) :
    (pollCopyIn n cont).run ⟨k, answers, ev, growths, cpu⟩ =
      cont.run ⟨k, answers, ev, growths, cpu⟩ := by
  rcases answers with _ | ⟨a, rest⟩
  · rfl
  · cases a
    case error err =>
      have hef : err ≠ Errno.EFAULT := fun h => hans rest (by rw [h])
      have small : ¬ n > N_STACK_PPS := by omega
      simp [pollCopyIn, CopyChoice.read, oneAnswerLeft, readLeadingError?, peekError?,
        peekAnswer?, hef, small, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, Except.bind, Except.pure]
    all_goals rfl

theorem pollBody_run (k : KernelData) (args : RawArguments) (answers : List Answer)
    (process : Process) (limit : ResourceLimit) (task : Task) (space : AddressSpace)
    (table : FileTable) (bytes : List UInt8) (rd : Entry → PollReadiness)
    (htask : k.currentTask? = some task) (hspaceT : k.space? task.space = some space)
    (hproc : k.currentProcess? = some process)
    (hlimit : process.limits.get? RLIMIT_NOFILE = some limit)
    (htable : k.currentFileTable? = some table)
    (htimeout : args.arg3.setWidth 32 = 0)
    (hpos : 0 < (args.arg2.setWidth 32).toNat)
    (hstack : (args.arg2.setWidth 32).toNat ≤ N_STACK_PPS)
    (hread : AccessOk k .read args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat))
    (hwrite : AccessOk k .write args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat))
    (hbytes : pollEntries? k space args.arg1.toNat (args.arg2.setWidth 32).toNat = some bytes)
    (hready : ∀ e ∈ pollEntryList bytes (args.arg2.setWidth 32).toNat, ∀ ctx,
      (readiness k table e).run ctx = .ok (rd e, ctx))
    (htargets : PollTargetsOk k table (pollEntryList bytes (args.arg2.setWidth 32).toNat))
    (hnofile : NoFilePages space args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat)) :
    (∃ e, NotGrowth e ∧
      (pollBody (Poll.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
        .error (.input e)) ∨
    ∃ value k' rest, PollOutcome k space args.arg1.toNat limit.soft.toNat
        ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd) value k' ∧
      (pollBody (Poll.Arguments.decode args)).run ⟨k, answers, [], growths, cpu⟩ =
        .ok (.returns value, ⟨k', rest, [], growths, cpu⟩) := by
  have hcurSpace : k.currentSpace? = some space := by
    simp [KernelData.currentSpace?, htask, hspaceT]
  have hrange : AddressSpace.isUserRange args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat) =
      true := by
    unfold pollEntries? at hbytes
    split at hbytes
    · assumption
    · cases hbytes
  have hlenRs : ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd).length =
      (args.arg2.setWidth 32).toNat := by
    rw [List.length_map, pollEntryList_length]
  have hlim := resourceLimit_run (growths := growths) (cpu := cpu) k answers [] process limit hproc
    hlimit
  have hwaits : (args.arg3.setWidth 32 != 0) = false := by rw [htimeout]; rfl
  simp only [pollBody, pollRun, Poll.Arguments.decode, hwaits, StateT.run_bind, hlim,
    except_ok_bind]
  by_cases hsoft : (args.arg2.setWidth 32).toNat > limit.soft.toNat
  · right
    refine ⟨_, k, answers, .tooMany (by rw [hlenRs]; exact hsoft), ?_⟩
    simp only [hsoft, ite_true]
    rfl
  · have hread' := checkUserAccess_run_of_ok (growths := growths) (cpu := cpu) k .read _ _ answers
      hread
    have hwrite' := checkUserAccess_run_of_ok (growths := growths) (cpu := cpu) k .write _ _
      answers hwrite
    have hmin : min (args.arg2.setWidth 32).toNat N_STACK_PPS = (args.arg2.setWidth 32).toNat :=
      Nat.min_eq_left hstack
    simp only [hsoft, ite_false, StateT.run_bind, StateT.run_get, except_ok_bind, getAddressSpace,
      pure_bind, hcurSpace, StateT.run_pure, hread', hwrite', hmin, hbytes, Option.isNone_some,
      Bool.and_false, Bool.false_eq_true]
    have key : ∀ answers (deadline : SysM (Option Deadline)), (∃ e, NotGrowth e ∧
          (pollAfterCopy false deadline k space args.arg1.toNat (args.arg2.setWidth 32).toNat).run
            ⟨k, answers, [], growths, cpu⟩ = .error (.input e)) ∨
        ∃ value k' rest, PollOutcome k space args.arg1.toNat limit.soft.toNat
            ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd) value k' ∧
          (pollAfterCopy false deadline k space args.arg1.toNat
            (args.arg2.setWidth 32).toNat).run ⟨k, answers, [], growths, cpu⟩ =
            .ok (.returns value, ⟨k', rest, [], growths, cpu⟩) := by
      intro answers deadline
      rcases pollAfterCopy_run k args answers space table bytes rd deadline htable hpos hbytes
        hready htargets hrange with hrej | ⟨revents, w, rest, k', hposs, hrlen, hw, hwrites, hrun⟩
      · exact Or.inl hrej
      · right
        have hpw := pollWrites_of_noFile (k := k) htask hspaceT hnofile (revents.take w).zipIdx
          k.backing (fun e he => by
            have := List.snd_lt_of_mem_zipIdx he
            rw [List.length_take] at this
            omega)
        rw [show ({ k with backing := k.backing } : KernelData) = k from rfl, hwrites] at hpw
        cases hst : pollStores space k.backing args.arg1.toNat (revents.take w).zipIdx with
        | none => rw [hst] at hpw; cases hpw
        | some b =>
          rw [hst, Option.map_some, Option.some.injEq] at hpw
          subst hpw
          have hout := PollOutcome.stored (k := k) (space := space) (address := args.arg1.toNat)
            (soft := limit.soft.toNat) (rs := (pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd)
            (by rw [hlenRs]; omega) revents w b hposs (by rw [hlenRs]; exact hw) hst
          rw [hlenRs] at hout
          refine ⟨_, _, rest, hout, ?_⟩
          rw [hrun]
          by_cases hlt : w < (args.arg2.setWidth 32).toNat
          · have hlow : args.arg1.toNat + 8 * w + 6 < 2 ^ 64 := by
              have hr := hrange
              simp only [AddressSpace.isUserRange, AddressSpace.userAddressLimit,
                Bool.and_eq_true] at hr
              have h1 := of_decide_eq_true hr.1
              have h2 := of_decide_eq_true hr.2
              omega
            have hfs := failedStore_of_noFile (s := { k with backing := b }) htask hspaceT
              (hnofile.sub (a := (BitVec.ofNat 64 (args.arg1.toNat + 8 * w + 6)).toNat) (l := 2)
                (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlow]; omega)
                (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlow]; omega)) (by decide)
            simp only [hlt, ite_true, hfs]
          · simp only [hlt, ite_false]
    rcases answers with _ | ⟨a, rest⟩
    · rw [pollCopyIn_pass _ hstack _ (fun r h => by cases h)]
      exact key [] _
    · cases a with
      | error err =>
        by_cases hef : err = Errno.EFAULT
        · subst hef
          right
          refine ⟨_, k, rest, .fault (by rw [hlenRs]; omega), ?_⟩
          exact pollCopyIn_fault _ hpos rest _ k []
        · rw [pollCopyIn_pass _ hstack _ (fun r h => hef (by cases h; rfl))]
          exact key _ _
      | value _ | flag _ | bytes _ | yield | ok | interrupt =>
        rw [pollCopyIn_pass _ hstack _ (fun r h => by cases h)]
        exact key _ _

theorem PollOutcome.backing {k : KernelData} {space : AddressSpace} {address soft : Nat}
    {rs : List PollReadiness} {value : BitVec 64} {k' : KernelData}
    (h : PollOutcome k space address soft rs value k') : ∃ b, k' = { k with backing := b } := by
  cases h with
  | tooMany => exact ⟨k.backing, rfl⟩
  | fault => exact ⟨k.backing, rfl⟩
  | stored _ _ _ b => exact ⟨b, rfl⟩

theorem PollOutcome.possible {k : KernelData} {space : AddressSpace} {address soft : Nat}
    {rs : List PollReadiness} {value : BitVec 64} {k' : KernelData}
    (h : PollOutcome k space address soft rs value k') (hsmall : rs.length < 2 ^ 63) :
    value = Errno.EINVAL.result ∨ value = Errno.EFAULT.result ∨
      (0 ≤ value.toInt ∧ value.toInt ≤ rs.length) := by
  cases h with
  | tooMany => exact Or.inl rfl
  | fault => exact Or.inr (Or.inl rfl)
  | stored _ revents w b hpossible =>
    split
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hlen : (revents.filter (· != 0)).length ≤ rs.length :=
        Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (PossibleRevents.length hpossible))
      rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega

structure PollReady (k : KernelData) (args : RawArguments) (space : AddressSpace)
    (limit : ResourceLimit) (bytes : List UInt8) (rd : Entry → PollReadiness) : Prop where
  spaceFound : k.currentSpace? = some space
  limitFound : ∃ process, k.currentProcess? = some process ∧
    process.limits.get? RLIMIT_NOFILE = some limit
  timeout : args.arg3.setWidth 32 = 0
  positive : 0 < (args.arg2.setWidth 32).toNat
  small : (args.arg2.setWidth 32).toNat ≤ N_STACK_PPS
  readable : AccessOk k .read args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat)
  writable : AccessOk k .write args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat)
  entries : pollEntries? k space args.arg1.toNat (args.arg2.setWidth 32).toNat = some bytes
  table : ∃ table, k.currentFileTable? = some table ∧
    (∀ e ∈ pollEntryList bytes (args.arg2.setWidth 32).toNat, ∀ ctx,
      (readiness k table e).run ctx = .ok (rd e, ctx)) ∧
    PollTargetsOk k table (pollEntryList bytes (args.arg2.setWidth 32).toNat)
  noFile : NoFilePages space args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat)
  kvm : k.allKvmReferenced = true

theorem poll_every (k : KernelData) (args : RawArguments) (answers : List Answer)
    {space : AddressSpace} {limit : ResourceLimit} {bytes : List UInt8} {rd : Entry → PollReadiness}
    (h : PollReady k args space limit bytes rd) :
    (∃ e, Syscalls.execute k Poll.number args answers cpu = .error (.input e)) ∨
    ∃ value k', PollOutcome k space args.arg1.toNat limit.soft.toNat
        ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd) value k' ∧
      Syscalls.execute k Poll.number args answers cpu = .ok ⟨.returns value, k', []⟩ := by
  obtain ⟨spaceFound, ⟨process, hproc, hlimit⟩, htimeout, hpos, hstack, hread, hwrite, hbytes,
    ⟨table, htable, hready, htargets⟩, hnofile, hkvm⟩ := h
  obtain ⟨task, htask, hspaceT⟩ : ∃ task, k.currentTask? = some task ∧
      k.space? task.space = some space := by
    cases htask : k.currentTask? with
    | none => simp [KernelData.currentSpace?, htask] at spaceFound
    | some task => exact ⟨task, rfl, by simpa [KernelData.currentSpace?, htask] using spaceFound⟩
  have hexec : Syscalls.execute k Poll.number args answers cpu = runOutcome k answers
      (withDriverReleaseOnReturn (growingStacks (pollBody (Poll.Arguments.decode args)))) cpu := rfl
  rw [hexec]
  rcases pollBody_run (growths := some []) (cpu := cpu) k args answers process limit task space
    table bytes rd htask hspaceT hproc hlimit htable htimeout hpos hstack hread hwrite hbytes hready
    htargets hnofile with ⟨e, hng, he⟩ | ⟨value, k', rest, hout, hrun⟩
  · exact Or.inl ⟨e, runOutcome_release_error k answers _ _
      (growingStacks_run_refused _ ⟨k, answers, [], none, cpu⟩ e hng he)⟩
  · obtain ⟨b, rfl⟩ := hout.backing
    have hkvm' : ({ k with backing := b } : KernelData).allKvmReferenced = true := by
      rw [← hkvm]; rfl
    have present : ({ k with backing := b } : KernelData).currentTask?.isSome = true := by
      change k.currentTask?.isSome = true
      rw [htask]; rfl
    exact runOutcome_release_every _ hout
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ hrun) hkvm' present

theorem readiness_run_setTask (k : KernelData) (t : Tid) (task : Task) (table : FileTable)
    (e : Entry) (ctx : Context) :
    (readiness (k.setTask t task) table e).run ctx = (readiness k table e).run ctx := by
  unfold readiness
  split
  · rfl
  · simp only [StateT.run_bind]
    unfold descriptorContext?
    split
    · rfl
    · split <;> split
      · rfl
      · rename_i h1 f h2; exact absurd (h1.symm.trans h2) nofun
      · rename_i f h1 h2; exact absurd (h1.symm.trans h2) nofun
      · rename_i f1 h1 f2 h2
        obtain rfl : f1 = f2 := Option.some.inj (h1.symm.trans h2)
        rfl

theorem PollReady.setPhase {k : KernelData} {args : RawArguments} {space : AddressSpace}
    {limit : ResourceLimit} {bytes : List UInt8} {rd : Entry → PollReadiness} {t : Tid} {task : Task}
    (h : PollReady k args space limit bytes rd) (hcurrent : k.current = some t)
    (htask : k.task? t = some task) (hruns : task.heldWait = none)
    (phase : Task.Phase) (hruns' : ({task with phase} : Task).heldWait = none) :
    PollReady (k.setTask t { task with phase }) args space limit bytes rd := by
  have hcur : (k.setTask t { task with phase }).currentTask? = some { task with phase } := by
    simp [KernelData.currentTask?, hcurrent, task?_setTask]
  have hcur₀ : k.currentTask? = some task := by simp [KernelData.currentTask?, hcurrent, htask]
  have htable : (k.setTask t { task with phase }).currentFileTable? = k.currentFileTable? := by
    simp only [KernelData.currentFileTable?, hcur, hcur₀]; rfl
  have hspace : (k.setTask t { task with phase }).currentSpace? = k.currentSpace? := by
    simp only [KernelData.currentSpace?, hcur, hcur₀]; rfl
  have hprocess : (k.setTask t { task with phase }).currentProcess? = k.currentProcess? := by
    simp only [KernelData.currentProcess?, hcur, hcur₀]; rfl
  obtain ⟨spaceFound, ⟨process, hproc, hlimit⟩, htimeout, hpos, hstack, hread, hwrite, hbytes,
    ⟨table, tableFound, hready, htargets⟩, hnofile, hkvm⟩ := h
  exact ⟨hspace.trans spaceFound, ⟨process, hprocess.trans hproc, hlimit⟩, htimeout, hpos, hstack,
    hread.setPhase hcurrent htask phase, hwrite.setPhase hcurrent htask phase, hbytes,
    ⟨table, htable.trans tableFound,
      fun en hen ctx => (readiness_run_setTask k t _ table en ctx).trans (hready en hen ctx),
      htargets⟩, hnofile,
    (allKvmReferenced_setTask k t task _ htask hruns hruns').trans hkvm⟩

open LinuxUserProofs.Memory in
theorem byte_pollStores {space sp : AddressSpace} {address n x : Nat} :
    ∀ (writes : List (BitVec 16 × Nat)) (backing b : BackingStore),
    (∀ e ∈ writes, e.2 < n) → pollStores space backing address writes = some b →
    (∀ i < 8 * n, ∀ place, location space (address + i) = some place →
      location sp x ≠ some place) →
    byte sp b x = byte sp backing x
  | [], backing, b, _, hs, _ => by
    simp only [pollStores, Option.some.injEq] at hs
    rw [hs]
  | e :: rest, backing, b, hw, hs, h => by
    simp only [pollStores] at hs
    cases hb : space.writeBytes backing (address + 8 * e.2 + 6)
        [UInt8.ofNat (e.1.toNat % 256), UInt8.ofNat (e.1.toNat / 256)] with
    | none => rw [hb] at hs; cases hs
    | some b' =>
      rw [hb, Option.bind_some] at hs
      have he := hw e List.mem_cons_self
      rw [byte_pollStores rest b' b (fun e' he' => hw e' (List.mem_cons_of_mem _ he')) hs h]
      exact byte_writeBytes_other hb (fun i hi place hl => h (8 * e.2 + 6 + i)
        (by simp only [List.length_cons, List.length_nil] at hi; omega) place
        (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hl))

def pollFilter (e : Entry) : BitVec 16 := (e.events &&& POLL_EVENTS) ||| POLLERR ||| POLLHUP

theorem readiness_negative (k : KernelData) (table : FileTable) (e : Entry)
    (hneg : e.descriptor.toInt < 0) (ctx : Context) :
    (readiness k table e).run ctx = .ok (.determined 0, ctx) := by
  simp only [readiness, hneg, ↓reduceIte]
  rfl

theorem readiness_closed (k : KernelData) (table : FileTable) (e : Entry)
    (hnn : ¬e.descriptor.toInt < 0)
    (hd : table.descriptors.get? e.descriptor.toNat = none) (ctx : Context) :
    (readiness k table e).run ctx = .ok (.determined POLLNVAL, ctx) := by
  simp only [readiness, hnn, ↓reduceIte, StateT.run_bind,
    descriptorContext_run_none k table _ ctx hd]
  rfl

theorem readiness_dangling (k : KernelData) (table : FileTable) (e : Entry) (d : DescriptorEntry)
    (nn : ¬e.descriptor.toInt < 0) (hd : table.descriptors.get? e.descriptor.toNat = some d)
    (hf : k.openFiles.openFiles.get? d.openFileId = none) (ctx : Context) :
    (readiness k table e).run ctx = .ok (.determined POLLNVAL, ctx) := by
  simp only [readiness, nn, ↓reduceIte, StateT.run_bind]
  unfold descriptorContext?
  split
  · rename_i absent
    rw [hd] at absent
    cases absent
  · rename_i d' h
    obtain rfl := Option.some.inj (h.symm.trans hd)
    split
    · rfl
    · rename_i g present
      rw [hf] at present
      cases present

theorem readiness_openFile (k : KernelData) (table : FileTable) (e : Entry) (d : DescriptorEntry)
    (f : OpenFile) (nn : ¬e.descriptor.toInt < 0)
    (hd : table.descriptors.get? e.descriptor.toNat = some d)
    (hf : k.openFiles.openFiles.get? d.openFileId = some f) (ctx : Context) :
    (readiness k table e).run ctx =
      (if f.hasFlag OpenFlags.O_PATH then pure (PollReadiness.determined POLLNVAL)
       else FileOperations.pollReadiness k f (pollFilter e)).run ctx := by
  simp only [readiness, nn, ↓reduceIte, StateT.run_bind, descriptorContext_run k table _ d f ctx hd hf,
    pure_bind, pollFilter]

theorem pollReadiness_eq_of_not_pipe {k k' : KernelData} (fs : k'.fileSystem = k.fileSystem)
    (ttys : ∀ id, k'.tty? id = k.tty? id) {f : OpenFile} (noPipe : ∀ id, f.target ≠ .pipe id)
    (mask : BitVec 16) :
    FileOperations.pollReadiness k' f mask = FileOperations.pollReadiness k f mask := by
  cases ht : f.target <;> simp only [FileOperations.pollReadiness, ht, fs, ttys]
  · exact (noPipe _ ht).elim
  · rfl

theorem readiness_tty (k : KernelData) (table : FileTable) (e : Entry) (d : DescriptorEntry)
    (file : OpenFile) (tty : TtyId) (terminal : Tty) (hnn : ¬e.descriptor.toInt < 0)
    (hd : table.descriptors.get? e.descriptor.toNat = some d)
    (hf : k.openFiles.openFiles.get? d.openFileId = some file)
    (hpath : file.hasFlag OpenFlags.O_PATH = false) (htty : file.target = .tty tty)
    (hterm : k.tty? tty = some terminal) (hmaster : terminal.isPtyMaster = false)
    (hwrite : pollFilter e &&& writableMask = 0) (ctx : Context) :
    (readiness k table e).run ctx = .ok (.determined ((if terminal.inputAvailable then readableMask
      else 0) &&& pollFilter e), ctx) := by
  simp only [readiness, hnn, ↓reduceIte, StateT.run_bind,
    descriptorContext_run k table _ d file ctx hd hf, pure_bind]
  simp only [hpath, Bool.false_eq_true, ↓reduceIte]
  simp only [pollFilter] at hwrite
  simp only [FileOperations.pollReadiness, htty, hterm, Tty.role, hmaster, hwrite, pollFilter,
    Tty.readiness, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem pollReadiness_timerfd (k : KernelData) {file : OpenFile} {s : Timerfd.State}
    (ht : file.target = .timerfd s) (mask : BitVec 16) :
    FileOperations.pollReadiness k file mask = pure (.determined (s.readiness &&& mask)) := by
  simp only [FileOperations.pollReadiness, ht]

theorem pollReadiness_pipe (k : KernelData) {file : OpenFile} {id : PipeId}
    (ht : file.target = .pipe id) (mask : BitVec 16) :
    FileOperations.pollReadiness k file mask =
      match k.pipe? id with
      | some p => pure (.determined (p.readiness (decide file.Readable) (decide file.Writable)
          (k.pipeHasReader id) (k.pipeHasWriter id) &&& mask))
      | _ => throw (.gap "poll pipe target is absent") := by
  cases h : k.pipe? id <;> simp only [FileOperations.pollReadiness, ht, h]

theorem timerfd_masked (s : Timerfd.State) (e : Entry) (h : e.events &&& POLLIN = 0) :
    s.readiness &&& pollFilter e = 0 := by
  cases ht : s.timer <;> simp only [Timerfd.State.readiness, ht, Bool.false_eq_true, ↓reduceIte]
  · exact BitVec.zero_and
  · exact BitVec.zero_and
  rw [pollFilter, BitVec.and_or_distrib_left, BitVec.and_or_distrib_left, ← BitVec.and_assoc,
    BitVec.and_comm POLLIN e.events, h]
  decide +kernel

theorem readiness_external (k : KernelData) (table : FileTable) (e : Entry) (d : DescriptorEntry)
    (file : OpenFile) (hnn : ¬e.descriptor.toInt < 0)
    (hd : table.descriptors.get? e.descriptor.toNat = some d)
    (hf : k.openFiles.openFiles.get? d.openFileId = some file)
    (hpath : file.hasFlag OpenFlags.O_PATH = false) (hext : file.target = .external)
    (ctx : Context) :
    (readiness k table e).run ctx = .ok (.chosen (pollFilter e), ctx) := by
  simp only [readiness, hnn, ↓reduceIte, StateT.run_bind,
    descriptorContext_run k table _ d file ctx hd hf, pure_bind]
  simp only [hpath, Bool.false_eq_true, ↓reduceIte]
  simp only [FileOperations.pollReadiness, hext]
  rfl

theorem PollOutcome.processes {k : KernelData} {space : AddressSpace} {address soft : Nat}
    {rs : List PollReadiness} {value : BitVec 64} {k' : KernelData}
    (h : PollOutcome k space address soft rs value k') : k'.processes = k.processes := by
  cases h <;> rfl

theorem PollOutcome.restart {k : KernelData} {space : AddressSpace} {address soft : Nat}
    {rs : List PollReadiness} {value : BitVec 64} {k' : KernelData}
    (h : PollOutcome k space address soft rs value k') (hsmall : rs.length < 2 ^ 32) :
    Errno.restartCode? value = none := by
  cases h with
  | tooMany | fault => decide
  | stored _ revents w _ hpossible =>
    split
    · decide
    · apply restartCode?_eq_none_of_lt
      have hlen := hpossible.length
      have hle := List.length_filter_le (· != 0) revents
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega

private theorem pollStores_nextPage {space : AddressSpace} {a : Nat} {bs out : BackingStore}
    {writes : List (BitVec 16 × Nat)} (store : pollStores space bs a writes = some out) :
    out.nextPage = bs.nextPage := by
  induction writes generalizing bs with
  | nil => cases Option.some.inj store; rfl
  | cons e rest ih =>
    simp only [pollStores] at store
    obtain ⟨b, first, later⟩ := Option.bind_eq_some_iff.mp store
    exact (ih later).trans (writeBytes_nextPage first)

theorem PollOutcome.nextPage {k dst : KernelData} {space : AddressSpace} {a soft rs value}
    (h : PollOutcome k space a soft rs value dst) : dst.backing.nextPage = k.backing.nextPage := by
  cases h with
  | tooMany | fault => rfl
  | stored _ _ _ _ _ _ stores => exact pollStores_nextPage stores

theorem PollOutcome.byte_apart {k dst : KernelData} {space sp : AddressSpace} {a soft rs value x}
    (h : PollOutcome k space a soft rs value dst)
    (apart : ∀ i < 8 * rs.length, ∀ cell, Memory.location space (a + i) = some cell →
      Memory.location sp x ≠ some cell) :
    Memory.byte sp dst.backing x = Memory.byte sp k.backing x := by
  cases h with
  | tooMany | fault => rfl
  | stored _ revents w backing _ hw stores =>
    refine byte_pollStores _ _ _ (fun e member => ?_) stores apart
    have bound := List.snd_lt_of_mem_zipIdx member
    rw [List.length_take] at bound
    omega

theorem PollOutcome.memory {k : KernelData} {space : AddressSpace} {address soft : Nat}
    {rs : List PollReadiness} {value : BitVec 64} {k' : KernelData} {code : CodeMap}
    (h : PollOutcome k space address soft rs value k')
    (hcode : CodeApart k code space address (8 * rs.length)) :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.spaces = k.spaces ∧ CodeKept k k' code := by
  obtain ⟨_, rfl⟩ := h.backing
  exact ⟨rfl, rfl, rfl, fun sid sp hs c hc => h.byte_apart (hcode sid sp hs c hc)⟩

theorem Agrees.reply_poll_every {x : State img} (h : Agrees L x) {t : Tid} {f : Sym}
    {site cont : Nat} {s : List (Frame KernelData)} {task : Task} {e : SyscallEntry}
    {F : Func KernelData} {body : Body KernelData}
    {space : AddressSpace} {limit : ResourceLimit} {bytes : List UInt8} {rd : Entry → PollReadiness}
    (hcurrent : x.machine.external.current = some t)
    (hpos : x.positions t = some (.kernel (.block f site cont s)))
    (htask : x.machine.external.task? t = some task) (hphase : task.phase = .syscall e)
    (hquiet : CallerQuiet x.machine.external task)
    (hnumber : e.context.get .rax &&& 0xffffffff = Poll.number)
    (hready : PollReady x.machine.external (Engine.syscallArguments e.context) space limit bytes rd)
    (hcode : CodeApart x.machine.external img.code space
      (Engine.syscallArguments e.context).arg1.toNat
      (8 * ((Engine.syscallArguments e.context).arg2.setWidth 32).toNat))
    (haddr : img.blockAddr f cont = some (e.complete 0).RIP)
    (hthread : ∀ value, ThreadReady (e.complete value)) (hF : img.func f = some F)
    (hb : F.blocks cont = some body) (hhandler : ¬HandlerAt x.machine.external t (e.complete 0).RIP)
    (answers : List Syscalls.Answer) :
    step img K x (.reply answers) = .reject ∨
      ∃ (value : BitVec 64) (k' : KernelData),
        PollOutcome x.machine.external space (Engine.syscallArguments e.context).arg1.toNat
          limit.soft.toNat ((pollEntryList bytes
            ((Engine.syscallArguments e.context).arg2.setWidth 32).toNat).map rd) value k' ∧
        ReplyReturns L x answers t f cont s body task e value k' := by
  refine h.reply_memory_every _ hcurrent hpos htask hphase hquiet (fun answers => ?_)
    (fun _ _ hout => hout.memory ?_) (fun _ _ hout => hout.processes)
    (fun _ _ hout => hout.restart ?_) (fun _ => haddr) hthread hF hb (fun _ => hhandler) answers
  · rw [hnumber]
    exact poll_every _ _ answers hready
  · rwa [List.length_map, pollEntryList_length]
  · rw [List.length_map, pollEntryList_length]
    exact BitVec.isLt _

theorem Agrees.syscall_poll_every {x : State img} (h : Agrees L x) {t : Tid}
    {th : Thread KernelData} {task : Task} {args : CFG.Values Value Reg.count} {mem : KernelData}
    {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {F : Func KernelData}
    {body : Body KernelData} {space : AddressSpace} {limit : ResourceLimit} {bytes : List UInt8}
    {rd : Entry → PollReadiness}
    (hcurrent : x.machine.external.current = some t) (hpos : x.positions t = some (.user th))
    (htask : x.machine.external.task? t = some task) (huser : task.phase = .user)
    (hquiet : CallerQuiet x.machine.external task)
    (hstep : (th.withStore x.machine.external).step img = .kernel args mem (.block f site cont s))
    (hsys : KernelAt img.code x.machine.RIP .syscall)
    (haddr : img.blockAddr f cont = some (BitVec.add x.machine.RIP 2#64))
    (hF : img.func f = some F) (hb : F.blocks cont = some body) (inputs : StepInputs)
    (hnumber : (Machine.ThreadContext.capture x.machine).get .rax &&& 0xffffffff = Poll.number)
    (hready : PollReady x.machine.external
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)) space limit bytes rd)
    (hcode : CodeApart x.machine.external img.code space
      (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg1.toNat
      (8 * ((Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg2.setWidth
        32).toNat))
    (hhandler : ¬HandlerAt x.machine.external t (BitVec.add x.machine.RIP 2#64)) :
    let m := pending x.machine t task inputs.bits
    let e := entryOf (attemptState x.machine inputs.bits)
    let y : State img :=
      ⟨m, setPosition (refreshAll m.external x.positions) t (some (.kernel (.block f site cont s)))⟩
    step img K x (.run inputs) = .next y [] ∧ Agrees L y ∧
      ∀ answers, step img K y (.reply answers) = .reject ∨
        ∃ (value : BitVec 64) (k' : KernelData),
          PollOutcome m.external space
            (Engine.syscallArguments (Machine.ThreadContext.capture x.machine)).arg1.toNat
            limit.soft.toNat ((pollEntryList bytes ((Engine.syscallArguments
              (Machine.ThreadContext.capture x.machine)).arg2.setWidth 32).toNat).map rd)
            value k' ∧
          ReplyReturns L y answers t f cont s body task e value k' :=
  h.syscall_memory_every hcurrent hpos htask huser hquiet hstep hsys haddr hF hb inputs _
    (fun answers => by
      rw [entryOf_number, hnumber, entryOf_arguments]
      exact poll_every _ _ answers
        (hready.setPhase hcurrent htask (by simp [Task.heldWait, huser]) _
          rfl))
    (fun _ _ hout => hout.memory (by rwa [List.length_map, pollEntryList_length]))
    (fun _ _ hout => hout.processes)
    (fun _ _ hout => hout.restart (by rw [List.length_map, pollEntryList_length]; exact BitVec.isLt _))
    hhandler

theorem readiness_file (k : KernelData) (table : FileTable) (e : Entry) (d : DescriptorEntry)
    (file : OpenFile) (inode : FileId) (metadata : FileMetadata)
    (hnn : ¬e.descriptor.toInt < 0)
    (hd : table.descriptors.get? e.descriptor.toNat = some d)
    (hf : k.openFiles.openFiles.get? d.openFileId = some file)
    (hpath : file.hasFlag OpenFlags.O_PATH = false) (htarget : file.target = .file inode)
    (hmeta : k.fileSystem.metadata.get? inode = some metadata)
    (hdevtmpfs : reachesDevtmpfsFile metadata = false)
    (hkind : metadata.kind = .regular ∨ metadata.kind = .directory) (ctx : Context) :
    (readiness k table e).run ctx =
      .ok (.determined ((readableMask ||| writableMask) &&& pollFilter e), ctx) := by
  simp only [readiness, hnn, ↓reduceIte, StateT.run_bind,
    descriptorContext_run k table _ d file ctx hd hf, pure_bind]
  simp only [hpath, Bool.false_eq_true, ↓reduceIte]
  have hmeta' : k.fileSystem.metadata[inode]? = some metadata := by
    rw [← Std.TreeMap.get?_eq_getElem?]
    exact hmeta
  rcases hkind with hk | hk <;>
    simp [FileOperations.pollReadiness, htarget, hmeta', gapOnDeviceNodeOrDevtmpfsFile, hk,
      FileKind.specialDevice?, hdevtmpfs, DEFAULT_POLLMASK, pollFilter] <;> rfl

private theorem pollFinish_cpu (address : Nat) (revents : List (BitVec 16))
    (k : KernelData) (answers : List Answer) (growths : Option (List (AddressSpaceId × Nat)))
    (cpu₁ cpu₂ : CpuInfo) :
    ((pollFinish address revents none).run ⟨k, answers, [], growths, cpu₁⟩).map
        (fun p => (p.1, {p.2 with cpu := cpu₂})) =
      (pollFinish address revents none).run ⟨k, answers, [], growths, cpu₂⟩ := by
  cases answers with
  | nil => rfl
  | cons answer rest =>
    cases answer with
    | value w =>
      simp only [pollFinish, readCount, readAnswer, StateT.run, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure,
        Except.pure, Except.bind]
      split
      · rfl
      simp only [StateT.bind, StateT.get, bind, Except.bind, pure, Except.pure]
      rcases hsp : k.currentSpace? with _ | space
      all_goals try
        simp only [StateT.bind, checkShortCopyFault_run]
        rcases shortFault w (space.accessiblePrefix k.backing .write address
            (entrySize * revents.length) / entrySize) rest with e | rest
        · rfl
      all_goals
        try simp only [bind, Except.bind]
        split
        · rfl
        have one := pollWriteLoop_run (growths := growths) (cpu := cpu₁) address
          (revents.take w).zipIdx k rest []
        have two := pollWriteLoop_run (growths := growths) (cpu := cpu₂) address
          (revents.take w).zipIdx k rest []
        simp only [StateT.run] at one two
        simp only [StateT.bind]
        rw [one, two]
        cases pollWrites k address (revents.take w).zipIdx with
        | none => rfl
        | some next =>
          dsimp only
          split <;> rfl
    | _ => rfl

private theorem pollAfterCopy_cpu (k : KernelData) (args : RawArguments) (answers : List Answer)
    (space : AddressSpace) (table : FileTable) (bytes : List UInt8) (rd : Entry → PollReadiness)
    (deadline₁ deadline₂ : SysM (Option Deadline))
    (htable : k.currentFileTable? = some table)
    (positive : 0 < (args.arg2.setWidth 32).toNat)
    (entries : pollEntries? k space args.arg1.toNat (args.arg2.setWidth 32).toNat = some bytes)
    (ready : ∀ e ∈ pollEntryList bytes (args.arg2.setWidth 32).toNat, ∀ ctx,
      (readiness k table e).run ctx = .ok (rd e, ctx))
    (targets : PollTargetsOk k table (pollEntryList bytes (args.arg2.setWidth 32).toNat))
    (growths : Option (List (AddressSpaceId × Nat))) (cpu₁ cpu₂ : CpuInfo) :
    ((pollAfterCopy false deadline₁ k space args.arg1.toNat (args.arg2.setWidth 32).toNat).run
      ⟨k, answers, [], growths, cpu₁⟩).map (fun p => (p.1, {p.2 with cpu := cpu₂})) =
    (pollAfterCopy false deadline₂ k space args.arg1.toNat (args.arg2.setWidth 32).toNat).run
      ⟨k, answers, [], growths, cpu₂⟩ := by
  have nonzero : (args.arg2.setWidth 32).toNat ≠ 0 := by omega
  simp only [pollAfterCopy, nonzero, ite_false, entries, StateT.run_bind]
  change ((pollQuery (pollEntryList bytes (args.arg2.setWidth 32).toNat)).run _ >>= _).map _ =
    ((pollQuery (pollEntryList bytes (args.arg2.setWidth 32).toNat)).run _ >>= _)
  rw [pollQuery_run k table rd _ answers [] htable ready,
    pollQuery_run k table rd _ answers [] htable ready]
  cases reply : pollReplies ((pollEntryList bytes (args.arg2.setWidth 32).toNat).map rd) answers with
  | error e => rfl
  | ok pair =>
    obtain ⟨revents, rest⟩ := pair
    obtain ⟨regs₁, reg₁⟩ := pollRegistrations_run (growths := growths) (cpu := cpu₁)
      k table (pollEntryList bytes (args.arg2.setWidth 32).toNat) rest [] htable targets
    obtain ⟨regs₂, reg₂⟩ := pollRegistrations_run (growths := growths) (cpu := cpu₂)
      k table (pollEntryList bytes (args.arg2.setWidth 32).toNat) rest [] htable targets
    simp only [pollEntryList] at reg₁ reg₂
    simp only [bind, Except.bind, reg₁, reg₂, Bool.not_false, Bool.false_and, Bool.or_true, Bool.true_or,
      ↓reduceIte, waitAllocation_read_false_run]
    cases rest with
    | nil => exact pollFinish_cpu _ _ _ _ _ _ _
    | cons a tail =>
      cases a with
      | error err => rfl
      | _ => exact pollFinish_cpu _ _ _ _ _ _ _

private theorem poll_ok_bind {α β : Type} (a : α) (f : α → Except Stop β) :
    (Except.ok a >>= f) = f a := rfl

private theorem pollBody_cpu (k : KernelData) (args : RawArguments) (answers : List Answer)
    {space : AddressSpace} {limit : ResourceLimit} {bytes : List UInt8} {rd : Entry → PollReadiness}
    (ready : PollReady k args space limit bytes rd)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu₁ cpu₂ : CpuInfo) :
    ((pollBody (Poll.Arguments.decode args)).run ⟨k, answers, [], growths, cpu₁⟩).map
        (fun p => (p.1, {p.2 with cpu := cpu₂})) =
      (pollBody (Poll.Arguments.decode args)).run ⟨k, answers, [], growths, cpu₂⟩ := by
  obtain ⟨process, processFound, limitFound⟩ := ready.limitFound
  obtain ⟨table, tableFound, entryReady, targets⟩ := ready.table
  have waits : (args.arg3.setWidth 32 != 0) = false := by rw [ready.timeout]; rfl
  simp only [pollBody, pollRun, Poll.Arguments.decode, waits, StateT.run_bind,
    resourceLimit_run k answers [] process limit processFound limitFound, poll_ok_bind]
  by_cases tooMany : (args.arg2.setWidth 32).toNat > limit.soft.toNat
  · simp only [tooMany, ite_true]; rfl
  · simp only [tooMany, ite_false, StateT.run_bind, StateT.run_get, getAddressSpace,
      pure_bind, ready.spaceFound, StateT.run_pure, poll_ok_bind,
      checkUserAccess_run_of_ok k .read _ _ answers ready.readable,
      checkUserAccess_run_of_ok k .write _ _ answers ready.writable,
      Nat.min_eq_left ready.small, ready.entries, Option.isNone_some, Bool.and_false,
      Bool.false_eq_true]
    by_cases fault : ∃ rest, answers = .error Errno.EFAULT :: rest
    · obtain ⟨rest, rfl⟩ := fault
      rw [pollCopyIn_fault _ ready.positive, pollCopyIn_fault _ ready.positive]
      rfl
    · have nonfault : ∀ rest, answers ≠ .error Errno.EFAULT :: rest := by
        intro rest eq; exact fault ⟨rest, eq⟩
      rw [pollCopyIn_pass _ ready.small answers nonfault,
        pollCopyIn_pass _ ready.small answers nonfault]
      exact pollAfterCopy_cpu k args answers space table bytes rd _ _ tableFound ready.positive
        ready.entries entryReady targets growths cpu₁ cpu₂

theorem poll_execute_cpu (k : KernelData) (args : RawArguments) (answers : List Answer)
    {space : AddressSpace} {limit : ResourceLimit} {bytes : List UInt8} {rd : Entry → PollReadiness}
    (ready : PollReady k args space limit bytes rd) (cpu₁ cpu₂ : CpuInfo) :
    Syscalls.execute k Poll.number args answers cpu₁ =
      Syscalls.execute k Poll.number args answers cpu₂ := by
  obtain ⟨process, processFound, limitFound⟩ := ready.limitFound
  obtain ⟨table, tableFound, entryReady, targets⟩ := ready.table
  obtain ⟨task, taskFound, spaceFound⟩ : ∃ task, k.currentTask? = some task ∧
      k.space? task.space = some space := by
    cases found : k.currentTask? with
    | none =>
      have impossible := ready.spaceFound
      simp [KernelData.currentSpace?, found] at impossible
    | some task =>
      exact ⟨task, rfl, by simpa [KernelData.currentSpace?, found] using ready.spaceFound⟩
  have transport := pollBody_cpu k args answers ready (some []) cpu₁ cpu₂
  change runOutcome k answers
    (withDriverReleaseOnReturn (growingStacks (pollBody (Poll.Arguments.decode args)))) cpu₁ =
    runOutcome k answers
    (withDriverReleaseOnReturn (growingStacks (pollBody (Poll.Arguments.decode args)))) cpu₂
  rcases pollBody_run (growths := some []) (cpu := cpu₁) k args answers process limit task
      space table bytes rd taskFound spaceFound processFound limitFound tableFound ready.timeout
      ready.positive ready.small ready.readable ready.writable ready.entries entryReady targets
      ready.noFile with ⟨error, noGrowth, ran⟩ | ⟨value, next, rest, outcome, ran⟩
  · rw [ran] at transport
    have ran₂ : (pollBody (Poll.Arguments.decode args)).run
        ⟨k, answers, [], some [], cpu₂⟩ = .error (.input error) := transport.symm
    rw [runOutcome_release_error k answers _ _
      (growingStacks_run_refused _ ⟨k, answers, [], none, cpu₁⟩ error noGrowth ran),
      runOutcome_release_error k answers _ _
      (growingStacks_run_refused _ ⟨k, answers, [], none, cpu₂⟩ error noGrowth ran₂)]
  · rw [ran] at transport
    have ran₂ : (pollBody (Poll.Arguments.decode args)).run
        ⟨k, answers, [], some [], cpu₂⟩ = .ok (.returns value, ⟨next, rest, [], some [], cpu₂⟩) :=
      transport.symm
    obtain ⟨backing, rfl⟩ := outcome.backing
    have kvm : ({k with backing := backing} : KernelData).allKvmReferenced = true := by
      change k.allKvmReferenced = true
      exact ready.kvm
    have present : ({k with backing := backing} : KernelData).currentTask?.isSome = true := by
      change k.currentTask?.isSome = true
      rw [taskFound]; rfl
    rw [runOutcome_release_rest k _ answers rest _ value
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu₁⟩ _ _ ran) kvm present,
      runOutcome_release_rest k _ answers rest _ value
      (growingStacks_run_ok _ ⟨k, answers, [], none, cpu₂⟩ _ _ ran₂) kvm present]

theorem poll_reply_exists (k : KernelData) (args : RawArguments)
    {space : AddressSpace} {limit : ResourceLimit} {bytes : List UInt8} {rd : Entry → PollReadiness}
    (h : PollReady k args space limit bytes rd) (cpu : CpuInfo) :
    ∃ answers value, Syscalls.execute k Poll.number args answers cpu = .ok ⟨.returns value, k, []⟩ := by
  obtain ⟨process, processFound, limitFound⟩ := h.limitFound
  have present : k.currentTask?.isSome = true := by
    cases found : k.currentTask? with
    | none =>
      have spaceFound := h.spaceFound
      simp [KernelData.currentSpace?, found] at spaceFound
    | some task => rfl
  have waits : (args.arg3.setWidth 32 != 0) = false := by rw [h.timeout]; rfl
  have body (answers : List Answer) :
      (pollBody (Poll.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
      (if (args.arg2.setWidth 32).toNat > limit.soft.toNat then
        pure (.returns Errno.EINVAL.result) else do
        let kernel := (← get).kernel
        let space ← getAddressSpace
        checkUserAccess .read args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat)
        checkUserAccess .write args.arg1.toNat (8 * (args.arg2.setWidth 32).toNat)
        if (args.arg2.setWidth 32).toNat > 0 &&
          (pollEntries? kernel space args.arg1.toNat (min (args.arg2.setWidth 32).toNat N_STACK_PPS)).isNone then
          return .returns Errno.EFAULT.result
        pollCopyIn (args.arg2.setWidth 32).toNat
          (pollAfterCopy false (if (args.arg3.setWidth 32).toInt > 0 then
            some <$> Time.deadlineAfter (args.arg3.setWidth 32).toNat else pure none)
            kernel space args.arg1.toNat (args.arg2.setWidth 32).toNat) : SysM Outcome).run
        ⟨k, answers, [], some [], cpu⟩ := by
    simp only [pollBody, pollRun, Poll.Arguments.decode, waits, StateT.run_bind,
      resourceLimit_run k answers [] process limit processFound limitFound, poll_ok_bind]
    rfl
  have finish (answers : List Answer) (value : BitVec 64)
      (ran : (pollBody (Poll.Arguments.decode args)).run ⟨k, answers, [], some [], cpu⟩ =
        .ok (.returns value, ⟨k, [], [], some [], cpu⟩)) :
      Syscalls.execute k Poll.number args answers cpu = .ok ⟨.returns value, k, []⟩ := by
    have grown := growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ ran
    exact runOutcome_release_rest k k answers [] _ value grown h.kvm present
  by_cases soft : (args.arg2.setWidth 32).toNat > limit.soft.toNat
  · refine ⟨[], Errno.EINVAL.result, finish [] _ ?_⟩
    rw [body]
    simp only [soft, ↓reduceIte]
    rfl
  · refine ⟨[.error Errno.EFAULT], Errno.EFAULT.result, finish [.error Errno.EFAULT] _ ?_⟩
    rw [body]
    have read := checkUserAccess_run_of_ok (growths := some []) (cpu := cpu) k .read _ _ [.error Errno.EFAULT] h.readable
    have write := checkUserAccess_run_of_ok (growths := some []) (cpu := cpu) k .write _ _ [.error Errno.EFAULT] h.writable
    simp only [soft, ↓reduceIte, StateT.run_bind, StateT.run_get, poll_ok_bind,
      getAddressSpace, pure_bind, h.spaceFound, StateT.run_pure, read, write,
      Nat.min_eq_left h.small, h.entries, Option.isNone_some, Bool.and_false, Bool.false_eq_true]
    exact pollCopyIn_fault _ h.positive [] _ k []

theorem readiness_run_withBacking {k : KernelData} (b : BackingStore) (table : FileTable)
    (e : Poll.Entry) (ctx : Context) :
    (Poll.readiness {k with backing := b} table e).run ctx = (Poll.readiness k table e).run ctx := by
  by_cases neg : e.descriptor.toInt < 0
  · rw [readiness_negative _ _ _ neg,readiness_negative _ _ _ neg]
  cases hd : table.descriptors.get? e.descriptor.toNat with
  | none => rw [readiness_closed _ _ _ neg hd,readiness_closed _ _ _ neg hd]
  | some d =>
    cases hf : k.openFiles.openFiles.get? d.openFileId with
    | none => rw [readiness_dangling {k with backing := b} _ _ d neg hd hf,readiness_dangling k _ _ d neg hd hf]
    | some f =>
      rw [readiness_openFile {k with backing := b} _ _ _ f neg hd hf,readiness_openFile k _ _ _ f neg hd hf]
      split <;> rfl

end LinuxUserProofs.VM
