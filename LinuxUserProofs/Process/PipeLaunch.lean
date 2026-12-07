import LinuxUserProofs.Step.Tasks

namespace LinuxUserProofs.EngineProjection

open LinuxUser

def stdio (input output : OpenFileId) : FileTable :=
  ((FileTable.empty.insert 0 ⟨input, false⟩).insert 1 ⟨output, false⟩).insert 2 ⟨output, false⟩

theorem closeOnExec_stdio (inherited : Loader.Inherited) (i o : OpenFileId)
    (fds : inherited.descriptors = stdio i o) :
    (Loader.closeOnExec inherited).2 = inherited.openFiles := by
  unfold Loader.closeOnExec
  rw [fds]
  rfl

theorem load_stdio (p : Machine.Platform) (exe : Loader.Executable)
    (input : Loader.Input) (launch : Loader.Launch) (choice : Loader.Choice) (tid : Tid)
    (i o : OpenFileId) (fds : launch.inherited.descriptors = stdio i o)
    (lo : tid.val ≠ 0) (hi : tid.val < pidMaxLimit)
    (early : (Loader.layout exe input launch choice).launchFailure exe input launch = none)
    {interpreter : Option Loader.Interpreter}
    (opened : Loader.openLaunchInterpreter exe launch = .ok interpreter)
    (success : (Loader.layout exe input launch choice).imageFailure exe launch choice interpreter =
      none)
    (tail : Loader.mainTailFailure exe input launch = none) :
    ∃ s, Loader.load p exe input launch choice tid = .ok s ∧
      s.external.openFiles = launch.inherited.openFiles ∧ s.external.pipes = launch.inherited.pipes ∧
      ∃ table, s.external.fileTable? ⟨0⟩ = some table ∧
        table.descriptors.toList = [(0, ⟨i, false⟩), (1, ⟨o, false⟩), (2, ⟨o, false⟩)] := by
  refine ⟨Loader.build p exe input launch choice tid interpreter, ?_, closeOnExec_stdio _ _ _ fds, rfl,
    (Loader.closeOnExec launch.inherited).1, rfl, ?_⟩
  · simp [Loader.load, lo, Nat.not_le.mpr hi, early, opened, success, tail]
  · unfold Loader.closeOnExec
    rw [fds]
    change ((stdio i o).descriptors.filter (fun _ e => !e.closeOnExec)).toList = _
    rw [Std.TreeMap.toList_filter]
    rfl

theorem no_growth_below_five (table : FileTable) (fd : DescriptorNumber) (below : fd < 5) :
    table.mayNeedGrowthAt fd = false := by
  have base : 64 ≤ max FileTable.initialCapacity table.highWaterMark :=
    Nat.le_max_left _ _
  have cap : 64 ≤ table.minCapacity := by
    unfold FileTable.minCapacity
    cases table.descriptors.maxKey? with
    | none => exact base
    | some n => exact Nat.le_trans base (Nat.le_max_left _ _)
  exact decide_eq_false (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans below (by decide : 5 < 64)) cap))

theorem same_exec_image (exe : Loader.Executable) (input : Loader.Input) (launch : Loader.Launch)
    (choice : Loader.Choice) (layout : Loader.Layout) (before : BackingStore)
    (interpreter : Option Loader.Interpreter) {file : FileId} {metadata : FileMetadata}
    (layoutBuilt : Loader.layout exe input launch choice = layout)
    (backing : launch.inherited.backing = before)
    (resolved : launch.inherited.fileSystem.resolve launch.inherited.fsContext
      (launch.inherited.callerCredentials.getD launch.credentials) input.execfn .follow = .found file metadata) (regular : metadata.kind = .regular) :
    Loader.image exe input launch choice interpreter =
      layout.image exe input choice before (some file) interpreter := by
  change (Loader.layout exe input launch choice).image exe input choice launch.inherited.backing
    (match launch.inherited.fileSystem.resolve launch.inherited.fsContext
        (launch.inherited.callerCredentials.getD launch.credentials) input.execfn .follow with
     | .found f m => if m.kind == .regular then some f else none
     | _ => none) interpreter = _
  simp only [layoutBuilt, backing, resolved, regular]
  rfl

end LinuxUserProofs.EngineProjection
