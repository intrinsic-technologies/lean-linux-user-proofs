import LinuxUserProofs.Step.Effect
import LinuxUserProofs.Step.TwoProcessFrame

namespace LinuxUserProofs.TwoProcessFrame

open X86 X86Proofs X86.UserProcess LinuxUser
open LinuxUserProofs.Memory

def AvoidsSpace (k : KernelData) (peer : AddressSpace) (cs : List Component) : Prop :=
  ∀ address c, c ∈ cs → ∀ x, c.Covers x → SeparatedAt (space k) peer x.toNat address

theorem bytes_of_agreesExcept {s u : KernelState} {cs : List Component}
    (changes : AgreesExcept cs s u) {peer : AddressSpace}
    (separate : AvoidsSpace s.external peer cs) (address : Nat) :
    byte peer u.external.backing address = byte peer s.external.backing address := by
  unfold byte
  cases located : location peer address with
  | none => rfl
  | some cell =>
    obtain ⟨page, offset⟩ := cell
    let cell : MemoryLayout.Cell (σ := KernelData) :=
      (page, ⟨offset, location_offset _ _ _ _ located⟩)
    exact Option.some.inj (changes.memory cell (by
      intro c hc hit
      obtain ⟨x, covered, written⟩ := hit
      exact separate address c hc x covered _ written located))

theorem file_of_agreesExcept {s u : KernelState} {cs : List Component}
    (changes : AgreesExcept cs s u) (file : FileContents)
    (separate : ∀ page ∈ file.pages, ∀ off : Fin BackingStore.pageSize, ∀ c ∈ cs,
      ¬ MemoryLayout.Touches s.external c.Covers (page, off)) (offset count : Nat) :
    file.read u.external.backing offset count = file.read s.external.backing offset count := by
  cases file with
  | unknown size => rfl
  | known size pages =>
    apply congrArg some
    apply List.map_congr_left
    intro i _
    unfold FileContents.byte
    cases loc : pages.get? ((offset + i) / BackingStore.pageSize) with
    | none => rfl
    | some page =>
      have member : page ∈ (FileContents.known size pages).pages :=
        List.mem_map.mpr ⟨(_, page), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr loc, rfl⟩
      let off : Fin BackingStore.pageSize :=
        ⟨(offset + i) % BackingStore.pageSize, Nat.mod_lt _ (by decide)⟩
      exact Option.some.inj (changes.memory (page, off) (separate page member off))

theorem run_frame (s : KernelState) (tid : Tid) (task : KernelData.UserExecution s.external tid)
    (inputs : StepInputs) (selected : s.external.userExecution? tid = some task)
    (ready : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    {pre : KernelState → Prop} {code : CodeMap} {e : KernelState → Effect}
    (certificate : StepEffectAt inputs.tsc inputs.pageFaultPresent pre code e)
    (image : CodeIn code s) (admit : pre (attemptState s inputs.bits))
    (form : LinuxUser.Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    {peer : AddressSpace} (separate : AvoidsSpace s.external peer
      (e (attemptState s inputs.bits)).components) :
    ∃ u, Engine.step LinuxUser.Machine.Profile.platform s (.run inputs) = .next u [] ∧
      u.external = { s.external with backing := u.external.backing } ∧
      (∀ address, byte peer u.external.backing address = byte peer s.external.backing address) ∧
      ∀ file : FileContents, (∀ page ∈ file.pages, ∀ off : Fin BackingStore.pageSize,
        ∀ c ∈ (e (attemptState s inputs.bits)).components,
          ¬ MemoryLayout.Touches s.external c.Covers (page, off)) → ∀ offset count,
        file.read u.external.backing offset count = file.read s.external.backing offset count := by
  obtain ⟨u, step, _, holds⟩ := engineStep_of_stepEffect s tid task inputs selected ready
    certificate image admit form
  obtain ⟨backing, hu⟩ := holds.agrees.grow
  exact ⟨u, step, by rw [hu], bytes_of_agreesExcept holds.agrees separate,
    file_of_agreesExcept holds.agrees⟩

inductive CertifiedRun (s : KernelState) (tid : Tid) (inputs : StepInputs) : List Component → Prop where
  | ofStepEffect {task : KernelData.UserExecution s.external tid}
      {pre : KernelState → Prop} {code : CodeMap} {effect : KernelState → Effect}
      (selected : s.external.userExecution? tid = some task)
      (ready : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
      (certificate : StepEffectAt inputs.tsc inputs.pageFaultPresent pre code effect)
      (image : CodeIn code s) (guard : pre (attemptState s inputs.bits))
      (form : Machine.refusal (Attempt.fetch s.external) s.RIP = none) :
      CertifiedRun s tid inputs (effect (attemptState s inputs.bits)).components

namespace CertifiedRun

theorem agrees {s tid inputs cs u events} (cert : CertifiedRun s tid inputs cs)
    (actual : Engine.step LinuxUser.Machine.Profile.platform s (.run inputs) = .next u events) :
    events = [] ∧ ReadyToStepAt inputs.tsc inputs.pageFaultPresent u ∧ AgreesExcept cs s u := by
  cases cert with
  | ofStepEffect selected ready rule image guard form =>
    obtain ⟨_,step,next,holds⟩ := engineStep_of_stepEffect s tid _ inputs selected ready rule image guard form
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
    exact ⟨rfl,next,holds.agrees⟩

theorem tables {s tid inputs cs u events} (cert : CertifiedRun s tid inputs cs)
    (actual : Engine.step LinuxUser.Machine.Profile.platform s (.run inputs) = .next u events) :
    u.external.pipes = s.external.pipes ∧ u.external.openFiles = s.external.openFiles := by
  obtain ⟨_,base⟩ := (cert.agrees actual).2.2.grow
  rw [base]
  exact ⟨rfl,rfl⟩

theorem frame {s tid inputs cs u events peer} (cert : CertifiedRun s tid inputs cs)
    (actual : Engine.step LinuxUser.Machine.Profile.platform s (.run inputs) = .next u events)
    (apart : AvoidsSpace s.external peer cs) :
    u.external = {s.external with backing := u.external.backing} ∧
      (∀ address, byte peer u.external.backing address = byte peer s.external.backing address) ∧
      ∀ file : FileContents, (∀ page ∈ file.pages, ∀ off : Fin BackingStore.pageSize, ∀ part ∈ cs,
        ¬ MemoryLayout.Touches s.external part.Covers (page, off)) → ∀ offset count,
        file.read u.external.backing offset count = file.read s.external.backing offset count := by
  have changes := (cert.agrees actual).2.2
  obtain ⟨_,base⟩ := changes.grow
  exact ⟨by rw [base],bytes_of_agreesExcept changes apart,file_of_agreesExcept changes⟩

end CertifiedRun

end LinuxUserProofs.TwoProcessFrame
