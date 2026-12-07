import LinuxUserProofs.Process.CheckpointCall
import LinuxUserProofs.Process.MmapPair

namespace LinuxUserProofs.EngineProjection
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory

private abbrev vm := LinuxUserProofs.Memory.space

private theorem validate_checkpoint {j s args file} (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) {rho} (space : ChildSpace rho (vm j) (vm s) j.backing s.backing)
    (cap : j.capMmapFloor = s.capMmapFloor)
    (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (access : left.description.readable?.isNone = right.description.readable?.isNone) (address : Nat) :
    Mmap.validateFile (vm j) j.capMmapFloor args address left.metadata left.description =
    Mmap.validateFile (vm s) s.capMmapFloor args address right.metadata right.description := by
  have privateMap : Mmap.sharesFile args = false := by
    simp only [Mmap.sharesFile,Mmap.Arguments.mappingType,flags]; decide
  have fixed : args.fixed = false := by simp only [Mmap.Arguments.fixed,Mmap.Arguments.hasFlag,flags]; decide
  have place (a b : Bool) :
      Mmap.validatePlacement (vm j) j.capMmapFloor args address a =
      Mmap.validatePlacement (vm s) s.capMmapFloor args address b := by
    rw [space.mmap_placement j.capMmapFloor args address a, cap]
    simp only [Mmap.validatePlacement,Mmap.Arguments.fixedAddressError?,fixed,Bool.false_eq_true,↓reduceIte,Option.filter_none]
  have unreadable (f : OpenFile) (usable : f.hasFlag Files.OpenFlags.O_PATH = false) :
      f.readable?.isNone = (f.status.toNat % 4 != 0 && f.status.toNat % 4 != 2) := by
    by_cases a : f.status.toNat % 4 = 0 <;> by_cases b : f.status.toNat % 4 = 2 <;>
      simp [OpenFile.readable?, OpenFile.Readable, usable, a, b]
  rw [unreadable _ left.usable, unreadable _ right.usable] at access
  simp only [Mmap.validateFile,left.kind,right.kind,Mmap.maxMappedSize,
    privateMap,Bool.false_and,Bool.false_eq_true,↓reduceIte,access]
  rw [place _ (right.metadata.fileSystemType.any (·.properties.keepsFixedAddress))]

private theorem form_agrees {j s args file} (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (waits : left.source.waits = right.source.waits) : left.form = right.form := by
  have fixed : args.replaces = false := by
    simp only [Mmap.Arguments.replaces,Mmap.Arguments.hasFlag,flags]
    decide
  change Mmap.Form.ofFile args left.source.waits _ = Mmap.Form.ofFile args right.source.waits _
  rw [waits]
  simp only [MmapRegularSite.source,Mmap.Source.preUnmapRefused,fixed,Bool.false_and]

def MmapRegularSite.matchingChoice {j s args file} (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) {rho} (space : ChildSpace rho (vm j) (vm s) j.backing s.backing)
    (low : j.placementFloor = s.placementFloor) (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (waits : left.source.waits = right.source.waits)
    (choice : Mmap.Choice (vm j) j.placementFloor args left.form) :
    Mmap.Choice (vm s) s.placementFloor args right.form :=
  cast (congrArg (Mmap.Choice (vm s) s.placementFloor args) (form_agrees left right flags waits))
    (space.mmapChoice low choice)

private theorem toAnswers_castForm {sp floor args a b} (forms : a = b)
    (choice : Mmap.Choice sp floor args a) :
    (cast (congrArg (Mmap.Choice sp floor args) forms) choice).toAnswers = choice.toAnswers := by
  cases forms
  rfl

theorem MmapRegularSite.matchingChoice_answers {j s args file} (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) {rho} (space : ChildSpace rho (vm j) (vm s) j.backing s.backing)
    (low : j.placementFloor = s.placementFloor) (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (waits : left.source.waits = right.source.waits)
    (choice : Mmap.Choice (vm j) j.placementFloor args left.form) :
    (left.matchingChoice right space low flags waits choice).toAnswers = choice.toAnswers := by
  exact (toAnswers_castForm (form_agrees left right flags waits) (space.mmapChoice low choice)).trans
    (ChildSpace.mmap_answers space low choice)

private theorem resolve_castForm {α : Type} {sp floor args a b} (forms : a = b)
    (kernel : KernelData) (sid : AddressSpaceId) (check : Nat → Option Errno)
    (fails : Effect → α) (selects : Nat → α) (choice : Mmap.Choice sp floor args a) :
    Mmap.Choice.resolve kernel sid check fails selects
      (cast (congrArg (Mmap.Choice sp floor args) forms) choice) =
    Mmap.Choice.resolve kernel sid check fails selects choice := by
  cases forms
  rfl

theorem MmapRegularSite.selectPair {j s args file} (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) {rho} (space : ChildSpace rho (vm j) (vm s) j.backing s.backing)
    (low : j.placementFloor = s.placementFloor) (cap : j.capMmapFloor = s.capMmapFloor)
    (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (access : left.description.readable?.isNone = right.description.readable?.isNone)
    (waits : left.source.waits = right.source.waits)
    (choice : Mmap.Choice (vm j) j.placementFloor args left.form) :
    let a := Mmap.selectFile j left.task.space (vm j) args (.file file left.metadata left.description) choice
    let b := Mmap.selectFile s right.task.space (vm s) args (.file file right.metadata right.description) (left.matchingChoice right space low flags waits choice)
    (∃ err : Errno, a = .error (.returning err.result j) ∧ b = .error (.returning err.result s)) ∨
    (∃ addr, a = .ok (file,addr,Mmap.sharedMayWrite left.metadata left.description) ∧
      b = .ok (file,addr,Mmap.sharedMayWrite right.metadata right.description)) := by
  have fixed : args.replaces = false := by simp only [Mmap.Arguments.replaces,Mmap.Arguments.hasFlag,flags]; decide
  have checks := validate_checkpoint left right space cap flags access
  cases choice with
  | allocated addr =>
    cases check : Mmap.validateFile (vm s) s.capMmapFloor args addr.val right.metadata right.description with
    | none =>
      exact .inr ⟨addr.val,by simp only [Mmap.selectFile,Mmap.Choice.resolve,checks,check],
        by
          simp only [Mmap.selectFile, MmapRegularSite.matchingChoice]
          rw [resolve_castForm (form_agrees left right flags waits)]
          simp only [ChildSpace.mmapChoice, Mmap.Choice.resolve, check]⟩
    | some err =>
      exact .inl ⟨err,by simp only [Mmap.selectFile,Mmap.Choice.resolve,checks,check],
        by
          simp only [Mmap.selectFile, MmapRegularSite.matchingChoice]
          rw [resolve_castForm (form_agrees left right flags waits)]
          simp only [ChildSpace.mmapChoice, Mmap.Choice.resolve, check]⟩
  | failed err allowed =>
    exact .inl ⟨err,by simp only [Mmap.selectFile,Mmap.Choice.resolve,fixed,Bool.false_and,Bool.false_eq_true,↓reduceIte],
      by
        simp only [Mmap.selectFile, MmapRegularSite.matchingChoice]
        rw [resolve_castForm (form_agrees left right flags waits)]
        simp only [ChildSpace.mmapChoice, Mmap.Choice.resolve, fixed, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]⟩
  | failedAfterUnmap _ replaces _ => simp only [fixed,Bool.false_eq_true] at replaces

def EffectOrGap (result : Except Stop Effect) (effect : Effect) : Prop :=
  result = .ok effect ∨ ∃ reason, result = .error (.gap reason)

private theorem install_private {args : Mmap.Arguments} (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (k : KernelData) (sid : AddressSpaceId) (file : FileId) (addr : Nat) (writable : Bool) :
    Mmap.installFile k sid args file addr writable ⟨0,Nat.zero_le _⟩ =
      .returning (BitVec.ofNat 64 addr) (Mmap.mapFilePages k sid args file addr false ⟨0,Nat.zero_le _⟩) := by
  have privateMap : Mmap.sharesFile args = false := by
    simp only [Mmap.sharesFile,Mmap.Arguments.mappingType,flags]; decide
  simp only [Mmap.installFile,Mmap.mapFilePages,Mmap.fileKind,privateMap,Bool.false_eq_true,↓reduceIte]

theorem MmapRegularSite.choiceEffects {j s args file} {post : KernelData → KernelData → Prop} (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) {rho} (space : ChildSpace rho (vm j) (vm s) j.backing s.backing)
    (low : j.placementFloor = s.placementFloor) (cap : j.capMmapFloor = s.capMmapFloor)
    (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (access : left.description.readable?.isNone = right.description.readable?.isNone)
    (waits : left.source.waits = right.source.waits)
    (before : post j s)
    (choice : Mmap.Choice (vm j) j.placementFloor args left.form)
    (installed : ∀ addr writable, Mmap.selectFile j left.task.space (vm j) args (.file file left.metadata left.description) choice =
      .ok (file,addr,writable) → post
        (Mmap.mapFilePages j left.task.space args file addr false ⟨0,Nat.zero_le _⟩)
        (Mmap.mapFilePages s right.task.space args file addr false ⟨0,Nat.zero_le _⟩)) :
    ∃ a b : Effect, EffectOrGap (left.choiceEffect choice) a ∧ EffectOrGap (right.choiceEffect (left.matchingChoice right space low flags waits choice)) b ∧
      a.value = b.value ∧ post a.kernel b.kernel := by
  rcases left.selectPair right space low cap flags access waits choice with ⟨err,l,r⟩ | ⟨addr,l,r⟩
  · exact ⟨.returning err.result j,.returning err.result s,.inl (by simp only [choiceEffect,l]),
      .inl (by simp only [choiceEffect,r]),rfl,before⟩
  · have selected {k : KernelData} (site : MmapRegularSite k args file) (ch)
        (hw : Mmap.selectFile k site.task.space (vm k) args (.file file site.metadata site.description) ch =
          .ok (file,addr,Mmap.sharedMayWrite site.metadata site.description)) :
        EffectOrGap (site.choiceEffect ch)
          (.returning (BitVec.ofNat 64 addr) (Mmap.mapFilePages k site.task.space args file addr false ⟨0,Nat.zero_le _⟩)) := by
      cases gap : Mmap.chargeGap? k file with
      | some reason => exact .inr ⟨reason,by simp only [choiceEffect,hw,gap]⟩
      | none => exact .inl (by simp only [choiceEffect,hw,gap,install_private flags])
    exact ⟨_,_,selected left choice l,selected right _ r,by simp only [Effect.returning],by simpa only [Effect.returning] using installed addr _ l⟩

end LinuxUserProofs.EngineProjection
