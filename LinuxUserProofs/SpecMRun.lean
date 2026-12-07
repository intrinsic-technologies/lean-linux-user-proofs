import X86.Runtime

set_option autoImplicit false

namespace LinuxUserProofs.SpecMRun

open X86

theorem run_bind {ε σ α β : Type} (m : Runtime.SpecM ε σ α) (f : α → Runtime.SpecM ε σ β) (s : σ) :
    (m >>= f).run s =
      match m.run s with
      | (.ok a, s') => (f a).run s'
      | (.error e, s') => (.error e, s') :=
  by
  show (ExceptT.bindCont f =<< m) s = _
  simp only [ExceptT.run]
  show
    (do
          let r ← m;
          ExceptT.bindCont f r : StateM σ _)
        s =
      _
  rcases h : m s with ⟨r, s'⟩
  cases r <;> simp [bind, StateT.bind, h, ExceptT.bindCont, pure, StateT.pure]

end LinuxUserProofs.SpecMRun
