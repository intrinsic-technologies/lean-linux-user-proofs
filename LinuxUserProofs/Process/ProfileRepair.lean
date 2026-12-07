import LinuxUserProofs.Process.GeneratedStep
import LinuxUserProofs.Process.StackGrowthPages
import LinuxUserProofs.Process.ReadonlyFilePair

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine LinuxUserProofs.Generated

structure RepairResources (tid : Tid) (j s : KernelData) : Prop where
  minimum : j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast
  guardGap : j.stackGuardGap = s.stackGuardGap
  selected : ∀ jt st a b, j.task? tid = some jt → s.task? tid = some st →
    j.space? jt.space = some a → s.space? st.space = some b →
    PrivateFilesReadOnly b ∧ PtesAllocated a j.backing ∧ PtesAllocated b s.backing ∧
      (j.limits? jt).getD {} = (s.limits? st).getD {}

private theorem selected_resources {k : KernelData} {tid a} (current : k.current = some tid)
    (mapped : k.currentSpace? = some a) :
    ∃ t, k.task? tid = some t ∧ k.space? t.space = some a := by
  simpa only [KernelData.currentSpace?,KernelData.currentTask?,current,Option.bind_some,Option.bind_eq_some_iff]
    using mapped

private theorem growth_frame {k u : KernelData} {tid trap fail}
    (grown : Attempt.growStack? k tid trap fail = some u) : u.current = k.current ∧ u.pipes = k.pipes := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grown
  unfold StackGrowth.grow
  split <;> exact ⟨rfl,rfl⟩

theorem profileRepairs_of_resources {tid left right reads writes facts}
    (resources : ∀ {j s}, ChildExternal tid left right facts j s → RepairResources tid j s)
    (keep : ∀ {j s u v trap fails}, ChildExternal tid left right facts j s →
      Attempt.growStack? j tid trap fails = some u → Attempt.growStack? s tid trap fails = some v →
      facts u v) : ProfileRepairs tid left right reads writes facts where
  file := by
    intro j s trap rel _ _
    have ext := rel.ext
    obtain ⟨a,b,rho,ja,sb,space⟩ := ext.pages
    obtain ⟨jt,jtask,jspace⟩ := selected_resources ext.jointSelected ja
    obtain ⟨st,stask,sspace⟩ := selected_resources ext.soloSelected sb
    have readOnly := ((resources ext).selected jt st a b jtask stask jspace sspace).1
    have jro : PrivateFilesReadOnly a := by simpa only [PrivateFilesReadOnly,space.regions] using readOnly
    rw [jro.repairWrite jtask jspace trap, readOnly.repairWrite stask sspace trap]
    exact .none
  growth := by
    intro j s trap rel _ user noFile fails
    have ext := rel.ext
    obtain ⟨a,b,rho,ja,sb,space⟩ := ext.pages
    obtain ⟨jt,jtask,jspace⟩ := selected_resources ext.jointSelected ja
    obtain ⟨st,stask,sspace⟩ := selected_resources ext.soloSelected sb
    have site := resources ext
    obtain ⟨_,allocJ,allocS,limits⟩ := site.selected jt st a b jtask stask jspace sspace
    have paired := space.growStack jtask stask jspace sspace allocJ allocS site.minimum site.guardGap limits trap fails
    generalize jg : Attempt.growStack? j.external tid trap fails = l at paired ⊢
    generalize sg : Attempt.growStack? s.external tid trap fails = r at paired ⊢
    cases paired with
    | none => exact .none
    | @some u v actual =>
      obtain ⟨newJ,newS,renamed,x,y,mx,my,pages⟩ := actual
      have jf := growth_frame jg
      have sf := growth_frame sg
      have nextJ := jf.1.trans ext.jointSelected
      have nextS := sf.1.trans ext.soloSelected
      have cr2 := ext.faultAddress
      simp only [jtask,stask,Option.map_some,Option.some.injEq] at cr2
      have next : ChildExternal tid left right facts u v := by
        refine ⟨keep ext jg sg,nextJ,nextS,?_,?_,?_,x,y,renamed,?_,?_,pages⟩
        · simp [newJ,newS]
        · simp [newJ,newS,cr2]
        · simpa only [KernelData.pipe?,jf.2,sf.2] using ext.sink
        · simpa only [KernelData.currentSpace?,KernelData.currentTask?,nextJ,Option.bind_some,newJ] using mx
        · simpa only [KernelData.currentSpace?,KernelData.currentTask?,nextS,Option.bind_some,newS] using my
      exact .some ⟨⟨congrArg (fun c : X86.State Unit => {c with oracle := .ofList []}) rel.view,next,
        fun flag => rel.nip ((Flags.err_le_union reads writes).1 flag),
        fun flag => rel.cr2 ((Flags.err_le_union reads writes).2.1 flag),rel.ce,
        user (.inr ⟨noFile,fails,by rw [jg]; rfl⟩)⟩,
        by simp only [newJ,Option.map_some]⟩

theorem RepairResources.after_growth {tid left right j s u v trap fails}
    (ext : ChildExternal tid left right (RepairResources tid) j s)
    (jg : Attempt.growStack? j tid trap fails = some u)
    (sg : Attempt.growStack? s tid trap fails = some v) : RepairResources tid u v := by
  obtain ⟨a,b,_,ja,sb,_⟩ := ext.pages
  obtain ⟨jt,jtask,jspace⟩ := selected_resources ext.jointSelected ja
  obtain ⟨st,stask,sspace⟩ := selected_resources ext.soloSelected sb
  obtain ⟨ro,allocJ,allocS,limits⟩ := ext.extra.selected jt st a b jtask stask jspace sspace
  obtain ⟨jm,jg',ju,jl,x,jx,jbound,_⟩ := retry_resources jg jtask jspace allocJ
  obtain ⟨sm,sg',su,sl,y,sy,sbound,sro⟩ := retry_resources sg stask sspace allocS
  refine ⟨jm.trans (ext.extra.minimum.trans sm.symm),jg'.trans (ext.extra.guardGap.trans sg'.symm),?_⟩
  intro t r a' b' foundJ foundS mappedJ mappedS
  obtain rfl := Option.some.inj (foundJ.symm.trans ju)
  obtain rfl := Option.some.inj (foundS.symm.trans su)
  obtain rfl := Option.some.inj (mappedJ.symm.trans jx)
  obtain rfl := Option.some.inj (mappedS.symm.trans sy)
  exact ⟨sro ro,jbound,sbound,by simpa only [jl,sl] using limits⟩

theorem profileRepairs_private (tid left right reads writes) :
    ProfileRepairs tid left right reads writes (RepairResources tid) :=
  profileRepairs_of_resources (fun ext => ext.extra) RepairResources.after_growth

end LinuxUserProofs.EngineProjection
