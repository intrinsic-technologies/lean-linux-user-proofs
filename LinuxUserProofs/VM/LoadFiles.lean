import LinuxUserProofs.VM.Open
import LinuxUserProofs.VM.LoadImage

namespace LinuxUserProofs.VM

open LinuxUser LinuxUser.Loader

attribute [local simp] OpenTarget.testFile OpenTarget.testTty OpenTarget.testEventfd
  OpenTarget.testTimerfd OpenTarget.testPipe OpenTarget.testEpoll OpenTarget.testDriverFile
  OpenTarget.testKvmObject

private theorem inheritedFailure_of_load {p : Machine.Platform} {program : Executable}
    {input : Input} {launch : Launch} {choice : Choice} {tid : Tid} {s : KernelState}
    (loaded : Loader.load p program input launch choice tid = .ok s) :
    inheritedFailure launch.inherited = none := by
  unfold Loader.load at loaded
  split at loaded
  · contradiction
  cases early : (layout program input launch choice).launchFailure program input launch with
  | some reason => simp [early] at loaded
  | none =>
    unfold Layout.launchFailure at early
    simp only [List.findSome?_eq_none_iff, List.mem_cons, List.mem_nil_iff, or_false,
      id_eq, forall_eq_or_imp, forall_eq] at early
    exact early.2.2.1

theorem identities_mapped_of_load {p : Machine.Platform} {program : Executable}
    {input : Input} {launch : Launch} {choice : Choice} {tid : Tid} {s : KernelState}
    (loaded : Loader.load p program input launch choice tid = .ok s) :
    launch.inherited.fileIdentitiesMapped = true := by
  have ok := inheritedFailure_of_load loaded
  unfold inheritedFailure at ok
  simp only [List.findSome?_eq_none_iff, List.mem_cons, List.mem_nil_iff, or_false,
    id_eq, forall_eq_or_imp, forall_eq] at ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, mapped, _⟩ := ok
  cases eq : launch.inherited.fileIdentitiesMapped
  · simp [eq, failsIf] at mapped
  · rfl

theorem cpu_unlimited_of_load {p : Machine.Platform} {program : Executable}
    {input : Input} {launch : Launch} {choice : Choice} {tid : Tid} {s : KernelState}
    (loaded : Loader.load p program input launch choice tid = .ok s) :
    (launch.inherited.limits.limit RLIMIT_CPU).toOption.all (·.soft == RLIM_INFINITY) = true := by
  have ok := inheritedFailure_of_load loaded
  unfold inheritedFailure at ok
  simp only [List.findSome?_eq_none_iff, List.mem_cons, List.mem_nil_iff, or_false,
    id_eq, forall_eq_or_imp, forall_eq] at ok
  have check := ok.2.2.2.2.2.1
  unfold failsIf at check
  split at check
  · contradiction
  · rename_i notFinite
    cases limit : (launch.inherited.limits.limit RLIMIT_CPU).toOption with
    | none => rfl
    | some value => simpa [limit, bne] using notFinite

theorem inherited_pages_allocated_of_load {p : Machine.Platform} {program : Executable}
    {input : Input} {launch : Launch} {choice : Choice} {t : Tid} {s : KernelState}
    (h : Loader.load p program input launch choice t = .ok s) :
    launch.inherited.fileSystem.pages.all launch.inherited.backing.allocated = true := by
  have ok := inheritedFailure_of_load h
  unfold inheritedFailure at ok
  simp only [List.findSome?_eq_none_iff, List.mem_cons, List.mem_nil_iff, or_false,
    id_eq, forall_eq_or_imp, forall_eq] at ok
  have check := ok.2.1
  unfold failsIf at check
  split at check
  · contradiction
  · simpa using (by assumption : ¬(!launch.inherited.fileSystem.pages.all
        launch.inherited.backing.allocated) = true)

theorem noKvm_of_load {p : Machine.Platform} {program : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {t : Tid} {s : KernelState}
    (h : Loader.load p program input launch choice t = .ok s) : NoKvm s.external := by
  have hi := inheritedFailure_of_load h
  obtain ⟨_, rfl⟩ := load_ok_build h
  have hn : ∀ id f, launch.inherited.openFiles.openFiles.get? id = some f →
      ∀ o, f.target ≠ .driver (.kvm o) := by
    unfold inheritedFailure at hi
    simp only [List.findSome?_eq_none_iff, List.mem_cons, List.mem_nil_iff, or_false,
      id_eq, forall_eq_or_imp, forall_eq] at hi
    have hz := hi.1
    unfold failsIf at hz
    have ha : launch.inherited.openFiles.openFiles.toList.any
        (fun (_, openFile) => !supportsInheritedTarget openFile.target) = false := by
      split at hz
      · contradiction
      · rename_i hc
        exact Bool.eq_false_iff.mpr hc
    intro id f hg o ht
    have hm : (id, f) ∈ launch.inherited.openFiles.openFiles.toList := by
      apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      simpa only [Std.TreeMap.get?_eq_getElem?] using hg
    have hb := List.any_eq_false.mp ha (id, f) hm
    simp [ht, supportsInheritedTarget, OpenTarget.testDriverFile, DriverFile.driver,
      Driver.keepsState] at hb
  have closed : ∀ id f, (closeOnExec launch.inherited).2.openFiles.get? id = some f →
      ∀ o, f.target ≠ .driver (.kvm o) := by
    unfold closeOnExec
    dsimp only
    rw [Std.TreeMap.foldl_eq_foldl_toList]
    generalize launch.inherited.descriptors.descriptors.toList = entries
    generalize launch.inherited.openFiles = files at hn ⊢
    induction entries generalizing files with
    | nil => exact hn
    | cons e es ih =>
      simp only [List.foldl_cons]
      apply ih
      split
      · intro id f hg o
        simp only [OpenFileTable.erase, OpenFileTable.mapEpolls,
          Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map,
          Std.TreeMap.getElem?_erase] at hg
        split at hg
        · simp at hg
        · obtain ⟨f₀, hf₀, rfl⟩ := Option.map_eq_some_iff.mp hg
          have hno := hn id f₀ (by simpa only [Std.TreeMap.get?_eq_getElem?] using hf₀)
          intro hko
          cases ht : f₀.target with
          | driver d =>
            cases d with
            | kvm obj => exact hno obj ht
            | null _ | nsm => simp [ht] at hko
          | _ => simp [ht] at hko
      · exact hn
  exact ⟨closed, rfl⟩

theorem noKvm_of_loadedWith {α : Type} [Elf.ByteSource α] {p : Machine.Platform}
    {file : α} {input : Input} {launch : Launch} {s : KernelState} {t : Tid}
    (h : LinuxUserPrelude.LoadedWith p file input launch s t) : NoKvm s.external := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact noKvm_of_load h

theorem closeOnExec_static (inherited : Inherited) (descriptor : Nat)
    (entry : DescriptorEntry) (file : OpenFile)
    (found : inherited.descriptors.descriptors.get? descriptor = some entry)
    (kept : entry.closeOnExec = false)
    (opened : inherited.openFiles.openFiles.get? entry.openFileId = some file)
    (target : (∃ id, file.target = .file id) ∨ (∃ tty, file.target = .tty tty) ∨ file.target = .external) :
    (closeOnExec inherited).1.descriptors.get? descriptor = some entry ∧
      (closeOnExec inherited).2.openFiles.get? entry.openFileId = some file := by
  have descriptorKept :
      (inherited.descriptors.descriptors.filter fun _ e => !e.closeOnExec).get? descriptor = some entry := by
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter']
    rw [Std.TreeMap.get?_eq_getElem?] at found
    simp only [found, Option.filter, kept, Bool.not_false, ↓reduceIte]
  have held : ((inherited.descriptors.descriptors.filter fun _ e => !e.closeOnExec).toList.any
      fun pair => pair.2.openFileId == entry.openFileId) = true := by
    apply List.any_eq_true.mpr
    refine ⟨(descriptor, entry), ?_, by simp only [beq_self_eq_true]⟩
    apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
    simpa only [Std.TreeMap.get?_eq_getElem?] using descriptorKept
  refine ⟨descriptorKept, ?_⟩
  unfold closeOnExec
  dsimp only
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize inherited.descriptors.descriptors.toList = entries
  generalize inherited.openFiles = files at opened ⊢
  induction entries generalizing files with
  | nil => exact opened
  | cons pair rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · rename_i erase
      have different : pair.2.openFileId ≠ entry.openFileId := by
        intro equal
        have held' : (inherited.descriptors.copy.closeOnExec.descriptors.toList.any
            fun pair => pair.2.openFileId == entry.openFileId) = true := held
        rw [equal, held'] at erase
        simp only [Bool.not_true, Bool.false_eq_true, and_false] at erase
      have cmp : compare pair.2.openFileId entry.openFileId ≠ .eq := by simpa using different
      simp only [OpenFileTable.erase, OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_erase, cmp, ↓reduceIte]
      rw [Std.TreeMap.get?_eq_getElem?] at opened
      simp only [opened, Option.map_some]
      rcases target with ⟨id, kind⟩ | ⟨tty, kind⟩ | kind <;> simp only [kind, OpenTarget.testEpoll]
    · exact opened

theorem closeOnExec_tty (inherited : Inherited) (descriptor : Nat)
    (entry : DescriptorEntry) (file : OpenFile) (tty : TtyId)
    (found : inherited.descriptors.descriptors.get? descriptor = some entry)
    (kept : entry.closeOnExec = false)
    (opened : inherited.openFiles.openFiles.get? entry.openFileId = some file)
    (target : file.target = .tty tty) :
    (closeOnExec inherited).1.descriptors.get? descriptor = some entry ∧
      (closeOnExec inherited).2.openFiles.get? entry.openFileId = some file := by
  exact closeOnExec_static inherited descriptor entry file found kept opened (.inr (.inl ⟨tty, target⟩))

theorem openIdsBelowNext_of_load {p : Machine.Platform} {program : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {tid : Tid} {s : KernelState}
    (loaded : Loader.load p program input launch choice tid = .ok s)
    (files : ∀ id file, launch.inherited.openFiles.openFiles.get? id = some file →
      id < launch.inherited.openFiles.nextOpenFile)
    (descriptors : ∀ fd entry, launch.inherited.descriptors.descriptors.get? fd = some entry →
      entry.openFileId < launch.inherited.openFiles.nextOpenFile) :
    openIdsBelowNext s.external := by
  have closed : (closeOnExec launch.inherited).2.nextOpenFile =
      launch.inherited.openFiles.nextOpenFile ∧
      ∀ id file, (closeOnExec launch.inherited).2.openFiles.get? id = some file →
        id < launch.inherited.openFiles.nextOpenFile := by
    unfold closeOnExec
    dsimp only
    rw [Std.TreeMap.foldl_eq_foldl_toList]
    generalize launch.inherited.descriptors.descriptors.toList = entries
    generalize launch.inherited.openFiles = opened at files ⊢
    induction entries generalizing opened with
    | nil => exact ⟨rfl, files⟩
    | cons entry entries ih =>
      simp only [List.foldl_cons]
      split
      · have bounded : ∀ id file, (opened.erase entry.2.openFileId).openFiles.get? id = some file →
            id < (opened.erase entry.2.openFileId).nextOpenFile := by
          intro id file found
          simp only [OpenFileTable.erase, OpenFileTable.mapEpolls,
            Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map,
            Std.TreeMap.getElem?_erase] at found
          split at found
          · simp at found
          · obtain ⟨old, oldFound, _⟩ := Option.map_eq_some_iff.mp found
            exact files id old (by simpa only [Std.TreeMap.get?_eq_getElem?] using oldFound)
        exact ih _ bounded
      · exact ih _ files
  obtain ⟨_, rfl⟩ := load_ok_build loaded
  refine ⟨?_, ?_⟩
  · intro id file found
    change id < (closeOnExec launch.inherited).2.nextOpenFile
    rw [closed.1]
    exact closed.2 id file found
  · intro tableId table found fd entry descriptor
    rcases tableId with ⟨tableNumber⟩
    cases tableNumber with
    | zero =>
      change some (closeOnExec launch.inherited).1 = some table at found
      cases found
      change (launch.inherited.descriptors.descriptors.filter
        fun _ e => !e.closeOnExec).get? fd = some entry at descriptor
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter] at descriptor
      have original : launch.inherited.descriptors.descriptors.get? fd = some entry := by
        cases old : launch.inherited.descriptors.descriptors[fd]? with
        | none => simp [old] at descriptor
        | some oldEntry =>
          simp only [old, Option.pfilter_some] at descriptor
          split at descriptor
          · cases descriptor
            exact old
          · cases descriptor
      change entry.openFileId < (closeOnExec launch.inherited).2.nextOpenFile
      rw [closed.1]
      exact descriptors fd entry original
    | succ n =>
      change none = some table at found
      cases found

end LinuxUserProofs.VM
