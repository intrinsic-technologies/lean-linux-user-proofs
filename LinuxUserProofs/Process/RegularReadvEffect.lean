import LinuxUserProofs.Process.RegularReadvChoice

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

structure VectorReadSite (k : KernelData) where
  table : FileTable
  file : Readv.Context k table
  regular : ReadIovecRegularContext k file.toTransfer
  selected : k.currentSpace? = some file.space

structure VectorReadPair {j s : KernelData} (rho : PageRenaming) (l : VectorReadSite j) (r : VectorReadSite s) : Prop where
  space : ChildSpace rho l.file.space r.file.space j.backing s.backing
  jointAllocated : MappedPagesAllocated l.file.space j.backing
  soloAllocated : MappedPagesAllocated r.file.space s.backing
  privateFiles : PrivateFilesReadOnly r.file.space
  iovecs : l.file.iovecs = r.file.iovecs
  offset : l.file.openFile.offset = r.file.openFile.offset
  size : l.regular.size = r.regular.size
  contents : (FileContents.known l.regular.size l.regular.pages).read j.backing 0 l.regular.size =
    (FileContents.known r.regular.size r.regular.pages).read s.backing 0 r.regular.size

def VectorReadSite.scatter {k} (site : VectorReadSite k) : ReadChoiceView → Option KernelData
  | .failed _ => some k
  | .transferred n | .stopped n =>
    writeIovecBytes k site.file.iovecs.buffers (readIovecTransferBytes k site.regular n)

def VectorReadSite.advance {k} (site : VectorReadSite k) (copied : KernelData) : ReadChoiceView → KernelData
  | .failed _ => copied
  | .transferred n => copied.setOpenFileOffset site.file.entry.openFileId site.file.openFile (site.file.openFile.offset+n)
  | .stopped n => if n = 0 then copied else
    copied.setOpenFileOffset site.file.entry.openFileId site.file.openFile (site.file.openFile.offset+n)

private theorem regular_unique {k c} (r s : ReadIovecRegularContext k c) : r = s := by
  rcases r with ⟨size,pages,regular,contents,bound,length⟩
  rcases s with ⟨size',pages',_,contents',bound',length'⟩
  obtain ⟨rfl,rfl⟩ := FileContents.known.inj (Option.some.inj (contents.symm.trans contents'))
  obtain rfl := length.trans length'.symm
  rfl

theorem VectorReadSite.effect {ctx : Syscalls.Context} (site : VectorReadSite ctx.kernel)
    (x : Readv.Choice ctx.kernel site.file) :
    (Readv.effect ctx.kernel site.file x).run ctx = match site.scatter (viewReadvChoice x) with
    | none => .error .copyFaultWithinWritablePrefix
    | some copied => .ok ((viewReadvChoice x).value, {ctx with kernel := site.advance copied (viewReadvChoice x)}) := by
  cases x with
  | failedBeforeTransfer reason => rfl
  | transferred t =>
    simp only [Readv.effect,viewReadvChoice,VectorReadSite.scatter,ReadChoiceView.value,VectorReadSite.advance]
    have bytes := congrArg (fun reg => readIovecTransferBytes ctx.kernel reg t.count.val)
      (regular_unique t.regular site.regular)
    rw [bytes]
    cases writeIovecBytes ctx.kernel site.file.iovecs.buffers (readIovecTransferBytes ctx.kernel site.regular t.count.val) <;> rfl
  | stoppedDuringTransfer t =>
    simp only [Readv.effect,viewReadvChoice,VectorReadSite.scatter,ReadChoiceView.value,VectorReadSite.advance]
    have bytes := congrArg (fun reg => readIovecTransferBytes ctx.kernel reg t.copied.val)
      (regular_unique t.regular site.regular)
    rw [bytes]
    cases writeIovecBytes ctx.kernel site.file.iovecs.buffers (readIovecTransferBytes ctx.kernel site.regular t.copied.val) with
    | none => rfl
    | some next => by_cases zero : t.copied.val = 0 <;> simp only [zero,↓reduceIte] <;> rfl

theorem VectorReadPair.scatter {j s : KernelData} {rho l r} (pair : VectorReadPair (j := j) (s := s) rho l r)
    (choice : ReadChoiceView) :
    Option.Rel (fun u v => u = {j with backing := u.backing} ∧ v = {s with backing := v.backing} ∧
      ChildSpace rho l.file.space r.file.space u.backing v.backing) (l.scatter choice) (r.scatter choice) := by
  obtain ⟨jt,jtask,js⟩ := Option.bind_eq_some_iff.mp l.selected
  obtain ⟨st,stask,ss⟩ := Option.bind_eq_some_iff.mp r.selected
  have bytes (n : Nat) : readIovecTransferBytes j l.regular n = readIovecTransferBytes s r.regular n := by
    have whole := pair.contents
    rw [pair.size] at whole
    simp only [readIovecTransferBytes,Readv.Context.toTransfer,pair.size,pair.offset,regular_read_slice whole]
  have copies (n : Nat) := pair.space.writeIovecBytes pair.privateFiles pair.jointAllocated pair.soloAllocated
    jtask stask js ss r.file.iovecs.buffers (readIovecTransferBytes s r.regular n)
  cases choice with
  | failed => exact .some ⟨rfl,rfl,pair.space⟩
  | transferred n | stopped n => simpa only [VectorReadSite.scatter,pair.iovecs,bytes] using copies n

theorem VectorReadPair.effect {j s : Syscalls.Context} {rho l r} (pair : VectorReadPair (j := j.kernel) (s := s.kernel) rho l r)
    (x : Readv.Choice j.kernel l.file) (y : Readv.Choice s.kernel r.file)
    (same : viewReadvChoice x = viewReadvChoice y) {value after}
    (actual : (Readv.effect j.kernel l.file x).run j = .ok (value,after)) :
    let choice := viewReadvChoice x
    ∃ jc sc, l.scatter choice = some jc ∧ r.scatter choice = some sc ∧
      after = {j with kernel := l.advance jc choice} ∧ value = choice.value ∧
      (Readv.effect s.kernel r.file y).run s = .ok (value,{s with kernel := r.advance sc choice}) ∧
      jc = {j.kernel with backing := jc.backing} ∧ sc = {s.kernel with backing := sc.backing} ∧
      ChildSpace rho l.file.space r.file.space jc.backing sc.backing := by
  intro choice
  rw [l.effect x] at actual
  rw [r.effect y,← same]
  have paired := pair.scatter choice
  generalize jl : l.scatter choice = u at paired actual
  generalize sl : r.scatter choice = v at paired
  cases paired with
  | none => contradiction
  | some kept =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj actual)
    exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,kept⟩

end LinuxUserProofs.EngineProjection
