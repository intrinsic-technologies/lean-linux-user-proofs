import LinuxUserProofs.Process.KernelAccessPair
import LinuxUser.Signal.Trap

namespace LinuxUserProofs.EngineProjection

open LinuxUser

def fileEndFacts (k : KernelData) (id : FileId) : Bool × Option Nat :=
  ((k.fileSystem.metadata.get? id).any (·.fileSystemType.any (!·.properties.mapsPastEndHugePage)),
   (k.fileSystem.contents.get? id).bind fun
     | .known size _ => some size
     | .unknown _ => none)

def MappedFileEnds (a : AddressSpace) (j s : KernelData) : Prop :=
  ∀ addr m page, a.mappingAt? addr = some m → m.pastEnd = true →
    m.kind.filePage? = some page → fileEndFacts j page.file = fileEndFacts s page.file

private def mayReach (facts : Bool × Option Nat) (index : Nat) : Bool :=
  !facts.1 && match facts.2 with
  | none => true
  | some size =>
    let pages := BackingStore.pageCount size
    0 < pages && index / KernelData.hugePagePages == (pages - 1) / KernelData.hugePagePages

private theorem pastEndMayBeMapped_eq (k : KernelData) (m : AddressSpace.Mapping) :
    k.pastEndMayBeMapped m =
      (m.pastEnd && m.kind.filePage?.any fun p => mayReach (fileEndFacts k p.file) p.index) := by
  unfold KernelData.pastEndMayBeMapped
  cases file : m.kind.filePage? with
  | none => rfl
  | some p =>
    cases ext : (k.fileSystem.metadata.get? p.file).any (·.fileSystemType.any (!·.properties.mapsPastEndHugePage)) <;>
      cases contents : k.fileSystem.contents.get? p.file with
      | none => simp only [mayReach, fileEndFacts, ext, contents, Option.any_some] <;> rfl
      | some c => cases c <;> simp only [mayReach, fileEndFacts, ext, contents, Option.any_some, Option.bind_some] <;> rfl

private theorem pastEnd_view (m : AddressSpace.Mapping) : (mappingView m).pastEnd = m.pastEnd := by
  simp [mappingView, AddressSpace.Mapping.pastEnd]

private theorem mayReach_eq {j s : KernelData} {a : AddressSpace} (files : MappedFileEnds a j s)
    {addr m n} (found : a.mappingAt? addr = some m) (same : mappingView m = mappingView n) :
    j.pastEndMayBeMapped m = s.pastEndMayBeMapped n := by
  have eof : m.pastEnd = n.pastEnd := by
    simpa only [pastEnd_view] using congrArg AddressSpace.Mapping.pastEnd same
  have fk : m.kind.filePage? = n.kind.filePage? := congrArg (fun p => p.kind.filePage?) same
  rw [pastEndMayBeMapped_eq, pastEndMayBeMapped_eq, ← eof, ← fk]
  cases limit : m.pastEnd with
  | false => rfl
  | true =>
    cases f : m.kind.filePage? with
    | none => rfl
    | some p => simp only [Option.any_some, files addr m p found limit f]

structure FileEndMapping (j s : KernelData) (m n : AddressSpace.Mapping) : Prop where
  permissions : m.permissions = n.permissions
  pastEnd : m.pastEnd = n.pastEnd
  mayBeMapped : j.pastEndMayBeMapped m = s.pastEndMayBeMapped n

theorem ChildSpace.fileEndMapping {rho a b} {j s : KernelData} (space : ChildSpace rho a b j.backing s.backing)
    (files : MappedFileEnds a j s) (addr : Nat) :
    Option.Rel (FileEndMapping j s) (a.mappingAt? addr) (b.mappingAt? addr) := by
  have same : (a.mappingAt? addr).map mappingView = (b.mappingAt? addr).map mappingView :=
    space.mappings _
  cases l : a.mappingAt? addr <;> cases r : b.mappingAt? addr <;>
    simp only [l,r,Option.map_none,Option.map_some] at same
  · exact .none
  · contradiction
  · contradiction
  · rename_i m n
    have view := Option.some.inj same
    have perms := congrArg AddressSpace.Mapping.permissions view
    exact .some ⟨perms,
      by simpa only [pastEnd_view] using congrArg AddressSpace.Mapping.pastEnd view,
      mayReach_eq files l view⟩

theorem ChildSpace.trapFileEnd {rho a b} {j s : KernelData} (space : ChildSpace rho a b j.backing s.backing)
    (files : MappedFileEnds a j s) {t u : Task} (left : j.space? t.space = some a)
    (right : s.space? u.space = some b) (trap : Trap) :
    Signal.pastEndFault j t trap = Signal.pastEndFault s u trap ∧
      Signal.pastEndGap j t trap = Signal.pastEndGap s u trap := by
  simp only [Signal.pastEndGap, Signal.pastEndFault, KernelData.mappingAt?, left, right, Option.bind_some]
  have pair := space.fileEndMapping files trap.cr2.toNat
  generalize a.mappingAt? trap.cr2.toNat = lm at pair ⊢
  generalize b.mappingAt? trap.cr2.toNat = rm at pair ⊢
  cases pair with
  | none => exact ⟨rfl, rfl⟩
  | some rel => simp only [rel.permissions, rel.pastEnd, Option.any_some, rel.mayBeMapped, and_self]

theorem ChildSpace.pastEndStop {rho a b} {j s : KernelData} (space : ChildSpace rho a b j.backing s.backing)
    (files : MappedFileEnds a j s) (ja : MappedPagesAllocated a j.backing) (sa : MappedPagesAllocated b s.backing)
    {ji si} (left : j.space? ji = some a) (right : s.space? si = some b)
    (access : AddressSpace.Access) (addr len : Nat) :
    j.pastEndStop? ji access addr len = s.pastEndStop? si access addr len := by
  simp only [KernelData.pastEndStop?, left, right, Option.bind_eq_bind, Option.bind_some, space.accessiblePrefix ja sa]
  have pair := space.fileEndMapping files (addr + b.accessiblePrefix s.backing access addr len)
  generalize a.mappingAt? (addr + b.accessiblePrefix s.backing access addr len) = lm at pair ⊢
  generalize b.mappingAt? (addr + b.accessiblePrefix s.backing access addr len) = rm at pair ⊢
  cases pair with
  | none => rfl
  | some rel => simp only [Option.bind_some, rel.permissions, rel.mayBeMapped]

def trapRoute (s : KernelState) (t : Task) (trap : Trap) : Except Gap Nat :=
  if Signal.pastEndGap s.external t trap then .error (.feature KernelData.pastEndGapReason)
  else if Signal.pastEndFault s.external t trap then .ok Signal.SIGBUS
  else match Signal.trapSignal trap s with
    | some sig => .ok sig
    | none => .error (.feature s!"trap vector {trap.vector}")

theorem ChildSpace.trapRoute {rho a b} {j s : KernelState}
    (space : ChildSpace rho a b j.external.backing s.external.backing)
    (files : MappedFileEnds a j.external s.external) {t u : Task}
    (left : j.external.space? t.space = some a) (right : s.external.space? u.space = some b)
    (cpu : Machine.ThreadContext.capture j = Machine.ThreadContext.capture s) (trap : Trap) :
    trapRoute j t trap = trapRoute s u trap := by
  obtain ⟨eof, gap⟩ := space.trapFileEnd files left right trap
  have fp := congrArg (fun c : Machine.ThreadContext => (c.FP87_Status,c.FP87_Control,c.MXCSR)) cpu
  have sig : Signal.trapSignal trap j = Signal.trapSignal trap s := by
    simp only [Signal.trapSignal, show j.FP87_Status = s.FP87_Status from congrArg Prod.fst fp,
      show j.FP87_Control = s.FP87_Control from congrArg (fun x => x.2.1) fp,
      show j.MXCSR = s.MXCSR from congrArg (fun x => x.2.2) fp]
  simp only [LinuxUserProofs.EngineProjection.trapRoute, eof, gap, sig]

theorem trapped_default {s : KernelState} {tid : Tid} (caller : KernelData.TaskAt s.external tid)
    {proc : Process} (group : s.external.process? caller.task.process = some proc)
    (p : Machine.Platform) (trap : Trap) (failing : List Nat) {sig : Nat}
    (route : trapRoute s caller.task trap = .ok sig) (defaulted : Engine.forcedHandler proc caller.task sig = none) :
    Engine.trapped p s caller trap failing =
      match Syscalls.runOutcome (s.external.clearUnkillable caller.task.process) []
          (Syscalls.Exit.fatal caller.task.process (.killed sig true)) with
      | .ok r => .next {s with external := r.kernel} (.trap tid trap :: r.events)
      | .error stop => Step.Result.ofStop .unsupportedForm stop := by
  cases gap : Signal.pastEndGap s.external caller.task trap <;>
    cases eof : Signal.pastEndFault s.external caller.task trap <;> cases delivered : Signal.trapSignal trap s <;>
    simp [trapRoute, gap, eof, delivered] at route <;> subst sig <;>
    simp only [Engine.trapped, Id.run, group, gap, eof, delivered, defaulted, Bool.false_eq_true,
      ite_false, ite_true] <;> rfl

end LinuxUserProofs.EngineProjection
