import LinuxUser.Syscalls.Exit

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Syscalls

theorem releaseDeparted_terminal {k : KernelData} {departed : List Task}
    (live : (k.tasks.toList.filter (·.2.holdsResources)).isEmpty = true) :
    k.releaseDeparted departed = .ok k := by
  simp [KernelData.releaseDeparted, live]
  rfl

private theorem except_bind_ok {α β ε : Type} {a : Except ε α} {f : α → Except ε β} {u : β}
    (ran : a >>= f = .ok u) : ∃ m, a = .ok m ∧ f m = .ok u := by
  cases a with
  | error e => cases ran
  | ok m => exact ⟨m, rfl, ran⟩

private theorem forIn_keeps {α β ε : Type} (xs : List α) (P : β → Prop)
    (f : α → β → Except ε (ForInStep β))
    (step : ∀ x ∈ xs, ∀ st, P st → ∀ out, f x st = .ok out →
      P (match out with | .yield u | .done u => u))
    {initial final : β} (initially : P initial) (ran : forIn xs initial f = .ok final) :
    P final := by
  induction xs generalizing initial with
  | nil =>
    cases ran
    exact initially
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨out, ran, rest⟩ := except_bind_ok ran
    have kept := step x List.mem_cons_self initial initially out ran
    cases out with
    | done u =>
      cases rest
      exact kept
    | yield u =>
      exact ih (fun x mem => step x (List.mem_cons_of_mem _ mem)) kept rest

theorem releaseDeparted_preserves {k u : KernelData} {departed : List Task}
    (keep : KernelData → Prop) (initial : keep k)
    (eraseTable : ∀ s id, keep s → keep { s with fileTables := s.fileTables.erase id })
    (eraseSpace : ∀ s id, keep s → keep { s with spaces := s.spaces.erase id })
    (eraseContext : ∀ s (task : Task), (k.tasks.toList.filter (·.2.holdsResources)).any
      (fun (_, t) => t.fsContext == task.fsContext) = false →
      keep s → keep { s with fsContexts := s.fsContexts.erase task.fsContext })
    (closeChecked : ∀ {s v id}, s.releaseOpenFileChecked id = .ok v → keep s → keep v)
    (close : ∀ s id, keep s → keep (s.releaseOpenFile id))
    (finish : ∀ s time backing, backing.nextPage = s.backing.nextPage →
      keep s → keep { s with time, backing })
    (released : k.releaseDeparted departed = .ok u) : keep u := by
  let liveTasks := k.tasks.toList.filter (·.2.holdsResources)
  unfold KernelData.releaseDeparted at released
  change (if liveTasks.isEmpty then _ else _) = _ at released
  split at released
  · cases released
    exact initial
  ·
    dsimp only at released
    obtain ⟨m, walked, finished⟩ := except_bind_ok released
    have atWalk : keep m := by
      apply forIn_keeps departed keep _ _ initial walked
      clear released finished
      intro old _ before held out next
      have preserve {files : List OpenFileId} {st : KernelData}
          (ran : (do
            let next ← forIn files st (fun file state => do
              let after ← state.releaseOpenFileChecked file
              pure (.yield after))
            pure (ForInStep.yield next)) = .ok out) (keepInitial : keep st) :
          keep (match out with | .yield k | .done k => k) := by
        let body (file : OpenFileId) (state : KernelData) : Except String (ForInStep KernelData) := do
          let after ← state.releaseOpenFileChecked file
          pure (.yield after)
        obtain ⟨final, walkedFiles, done⟩ :=
          except_bind_ok (a := forIn files st body)
            (f := fun u : KernelData => (pure (ForInStep.yield u) : Except String (ForInStep KernelData))) ran
        cases done
        apply forIn_keeps files keep body _ keepInitial walkedFiles
        intro file _ before oldKeep result step
        obtain ⟨after, release, done⟩ :=
          except_bind_ok (a := before.releaseOpenFileChecked file)
            (f := fun u : KernelData => (pure (ForInStep.yield u) : Except String (ForInStep KernelData))) step
        cases done
        exact closeChecked release oldKeep
      have table := eraseTable before old.fileTable held
      have space := eraseSpace before old.space held
      have tableSpace := eraseSpace _ old.space table
      cases usesContext : liveTasks.any (fun (_, t) => t.fsContext == old.fsContext) with
      | false =>
        simp only [show (k.tasks.toList.filter (·.2.holdsResources)) = liveTasks from rfl,
          usesContext, Bool.not_false, ite_true] at next
        repeat' first
          | (have kept := preserve next (eraseContext _ old usesContext held); cases out <;> exact kept)
          | (have kept := preserve next (eraseContext _ old usesContext table); cases out <;> exact kept)
          | (have kept := preserve next (eraseContext _ old usesContext space); cases out <;> exact kept)
          | (have kept := preserve next (eraseContext _ old usesContext tableSpace); cases out <;> exact kept)
          | split at next
      | true =>
        simp only [show (k.tasks.toList.filter (·.2.holdsResources)) = liveTasks from rfl,
          usesContext, Bool.not_true, Bool.false_eq_true, ite_false] at next
        repeat' first
          | (have kept := preserve next held; cases out <;> exact kept)
          | (have kept := preserve next table; cases out <;> exact kept)
          | (have kept := preserve next space; cases out <;> exact kept)
          | (have kept := preserve next tableSpace; cases out <;> exact kept)
          | split at next
    by_cases spaces : (m.spaces.size != k.spaces.size) = true
    · simp only [spaces, ite_true] at finished
      obtain ⟨final, scanned, done⟩ := except_bind_ok finished
      have atFinal : keep final := by
        apply forIn_keeps k.openFiles.openFiles.toList keep _ _ atWalk scanned
        intro ⟨file, _⟩ _ before oldKeep out step
        split at step
        · cases step
          exact close before file oldKeep
        · cases step
          exact oldKeep
      split at done <;> try contradiction
      cases done
      exact finish final _ _ rfl atFinal
    · by_cases unspecified : k.driverLeavesUnspecified (.exit m) = true
      · simp only [spaces, unspecified, ite_true] at finished
        change Except.error _ = .ok u at finished
        contradiction
      · simp [spaces, unspecified] at finished
        cases finished
        exact finish m _ _ rfl atWalk

private def releaseEvent (id : SocketId) (socket : Socket) : Option Event :=
  match socket.protocolState with
  | .vsock (.connected ..) => some (.socketOutput id .vsockClose)
  | _ => none

private theorem setReleased_run (context : Context) (next : KernelData) :
    (setReleased next).run context = .ok ((), { context with
      kernel := next
      events := context.events ++ context.kernel.sockets.sockets.toList.filterMap
        (fun (id, socket) => if next.sockets.sockets.contains id then none else releaseEvent id socket) }) := by
  unfold setReleased
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  congr 4
  congr 1
  funext item
  obtain ⟨id, socket⟩ := item
  by_cases kept : next.sockets.sockets.contains id = true
  · simp only [kept, ↓reduceIte]
  · rw [ite_eq_right kept, ite_eq_right kept]
    obtain ⟨⟨state⟩, _, _⟩ := socket
    cases state <;> rfl

theorem setReleased_sameSockets (context : Context) (next : KernelData)
    (same : next.sockets = context.kernel.sockets) :
    (setReleased next).run context = .ok ((), { context with kernel := next }) := by
  rw [setReleased_run, same]
  rw [show (context.kernel.sockets.sockets.toList.filterMap _) = [] from
    List.filterMap_eq_nil_iff.mpr (fun item member => by
      have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
      change (if context.kernel.sockets.sockets.contains item.1 then none else _) = none
      rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
      rfl)]
  simp

theorem setReleased_eraseVsock (context : Context) (next : KernelData) (id : SocketId)
    (socket : Socket) (state : Socket.VsockState)
    (lookup : context.kernel.socket? id = some socket) (vsock : socket.protocolState = .vsock state)
    (sockets : next.sockets.sockets = context.kernel.sockets.sockets.erase id) :
    (setReleased next).run context = .ok ((), { context with
      kernel := next
      events := context.events ++
        (if state matches .connected .. then [.socketOutput id .vsockClose] else []) }) := by
  let table := context.kernel.sockets.sockets
  have found : table[id]? = some socket := by
    simpa [table, KernelData.socket?, SocketTable.socket?] using lookup
  obtain ⟨before, after, ordered⟩ := List.append_of_mem
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have distinct := table.distinct_keys_toList
  rw [ordered, List.pairwise_append, List.pairwise_cons] at distinct
  rw [setReleased_run, sockets, show context.kernel.sockets.sockets = table from rfl, ordered,
    List.filterMap_append]
  have noOutput (item : SocketId × Socket) (entry : item ∈ table.toList) (other : item.1 ≠ id) :
      (if (table.erase id).contains item.1 then none else releaseEvent item.1 item.2) = none := by
    have present := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp entry
    rw [Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.getElem?_erase]
    have different : compare id item.1 ≠ .eq := fun equal => other (Std.LawfulEqOrd.compare_eq_iff_eq.mp equal).symm
    rw [ite_eq_right different, present]
    rfl
  have beforeNil : before.filterMap (fun x =>
      if (table.erase id).contains x.1 then none else releaseEvent x.1 x.2) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro item member
    exact noOutput item (ordered ▸ List.mem_append_left _ member) fun equal =>
      distinct.2.2 item member (id, socket) (List.mem_cons_self) (by simp [equal])
  have afterNil : after.filterMap (fun x =>
      if (table.erase id).contains x.1 then none else releaseEvent x.1 x.2) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro item member
    exact noOutput item (ordered ▸ List.mem_append_right _ (List.mem_cons_of_mem _ member)) fun equal =>
      distinct.2.1.1 item member (by simp [equal])
  rw [beforeNil, List.filterMap_cons, afterNil]
  dsimp only
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.getElem?_erase_self]
  cases state <;> simp [releaseEvent, vsock]

end LinuxUserProofs.VM
