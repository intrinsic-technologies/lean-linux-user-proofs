import LinuxUserProofs.Process.RegularReadvEffect

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

def VectorReadSite.transfer {k} (site : VectorReadSite k) : SysM (BitVec 64) := do
  let x ← Readv.Choice.read k site.file (some site.regular)
  Readv.effect k site.file x

theorem VectorReadPair.transfer {j s : Syscalls.Context} {rho l r}
    (pair : VectorReadPair (j := j.kernel) (s := s.kernel) rho l r) (answers : j.answers = s.answers)
    {value after} (actual : l.transfer.run j = .ok (value,after)) :
    ∃ choice rest jc sc, l.scatter choice = some jc ∧ r.scatter choice = some sc ∧
      value = choice.value ∧ after = {j with answers := rest, kernel := l.advance jc choice} ∧
      r.transfer.run s = .ok (value,{s with answers := rest, kernel := r.advance sc choice}) ∧
      jc = {j.kernel with backing := jc.backing} ∧ sc = {s.kernel with backing := sc.backing} ∧
      ChildSpace rho l.file.space r.file.space jc.backing sc.backing := by
  have bound := regular_readv_bound pair.space l.regular r.regular pair.size pair.iovecs pair.offset
  have parsed := paired_readv_choice (j := j) (s := s) l.regular r.regular answers
    (congrArg ImportedIovecs.request pair.iovecs) pair.offset pair.size bound
  simp only [VectorReadSite.transfer,StateT.run_bind] at actual ⊢
  generalize jl : (Readv.Choice.read j.kernel l.file (some l.regular)).run j = jp at parsed actual
  generalize sl : (Readv.Choice.read s.kernel r.file (some r.regular)).run s = sp at parsed ⊢
  cases parsed with
  | refused e => cases actual
  | @parsed x y rest same =>
    change (Readv.effect j.kernel l.file x).run {j with answers := rest} = _ at actual
    obtain ⟨jc,sc,jcopy,scopy,shape,val,solo,ju,su,kept⟩ := pair.effect
      (j := {j with answers := rest}) (s := {s with answers := rest}) x y same actual
    exact ⟨viewReadvChoice x,rest,jc,sc,jcopy,scopy,val,shape,solo,ju,su,kept⟩

end LinuxUserProofs.EngineProjection
