import LinuxUser.Loader.Image

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Loader

theorem layout_of_launch_fields (exe : Executable) (input : Input) (choice : Choice) (a b : Launch)
    (realUid : a.uid = b.uid) (effectiveUid : a.euid = b.euid)
    (realGid : a.gid = b.gid) (effectiveGid : a.egid = b.egid)
    (secure : a.secure = b.secure) (stack : a.stackLimit = b.stackLimit)
    (signalStack : a.minSigStackSize = b.minSigStackSize)
    (hwcap : a.hwcap = b.hwcap) (hwcap2 : a.hwcap2 = b.hwcap2)
    (rseqSize : a.rseqFeatureSize = b.rseqFeatureSize) (rseqAlign : a.rseqAlign = b.rseqAlign) :
    layout exe input a choice = layout exe input b choice := by
  have vector (bias random execfn platform interpreterBias : Nat) :
      auxv exe a bias random execfn platform interpreterBias =
        auxv exe b bias random execfn platform interpreterBias := by
    simp only [auxv, realUid, effectiveUid, realGid, effectiveGid, secure, signalStack, hwcap,
      hwcap2, rseqSize, rseqAlign]
  have kept : a.execStackLimit = b.execStackLimit := by simp only [Launch.execStackLimit, stack, secure]
  simp only [layout, vector, stack, kept]

private theorem fresh_regions {a b : Image} (same : a.space.regions = b.space.regions)
    (start pages : Nat) (perms : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (grows : Bool) :
    (mapFresh a start pages perms runs kind grows).space.regions =
      (mapFresh b start pages perms runs kind grows).space.regions := by
  cases n : pages with
  | zero => simpa [mapFresh, AddressSpace.mapPages, AddressSpace.mapRegion] using same
  | succ n => simp [mapFresh, AddressSpace.mapPages, AddressSpace.mapRegion, AddressSpace.unmapPages, same]

private theorem segment_regions {a b : Image} (same : a.space.regions = b.space.regions)
    (exe : Executable) (seg : LoadSegment) :
    (mapSegment exe a seg).space.regions = (mapSegment exe b seg).space.regions := by
  have file : (mapFile exe a seg).space.regions = (mapFile exe b seg).space.regions := by
    by_cases maps : pageStart seg.vaddr < seg.fileRegionEnd
    · simp only [mapFile, maps, ite_true]
      apply fresh_regions same
    · simpa only [mapFile, maps, ite_false] using same
  unfold mapSegment mapBss
  split <;> first | apply fresh_regions file | exact file

theorem launch_regions (layout : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (a b : BackingStore) (file : Option FileId) :
    let x := (layout.image exe input choice a file none).space
    let y := (layout.image exe input choice b file none).space
    x.regions = y.regions ∧ x.executable = y.executable ∧ x.programBreak = y.programBreak := by
  refine ⟨?_, rfl, rfl⟩
  have segments (loads : List LoadSegment) (x y : Image) (same : x.space.regions = y.space.regions) :
      (loads.foldl (fun img seg => mapSegment exe img (seg.shift (bias exe choice))) x).space.regions =
      (loads.foldl (fun img seg => mapSegment exe img (seg.shift (bias exe choice))) y).space.regions := by
    induction loads generalizing x y with
    | nil => exact same
    | cons seg rest ih => exact ih _ _ (segment_regions same _ _)
  apply segments
  apply fresh_regions
  rfl

end LinuxUserProofs.EngineProjection
