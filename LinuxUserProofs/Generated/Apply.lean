import LinuxUserProofs.Generated.Walk

namespace LinuxUserProofs.Generated

open Lean Meta Elab Tactic
open LinuxUserProofs.Generated.Walk

private def helperOf (lemma : Name) : MetaM Name := do
  match lemma.components with
  | `LinuxUserProofs :: `Generated :: _ :: rest@(_ :: _) =>
    return rest.foldl (· ++ ·) .anonymous
  | _ => throwError "genpair_apply: {lemma} is not a generated theorem"

elab "genpair_apply " c:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless isRelApp ty && ty.getAppNumArgs == 7 do
    throwError "genpair_apply: the goal is not PRel or SRel:{indentExpr ty}"
  let E := ty.getArg! 3
  let lemma ← realizeGlobalConstNoOverloadWithInfo c
  let helper ← helperOf lemma
  let mut src := ty.getArg! 6
  for _ in [:16] do
    src ← zetaReduce src
    if src.isAppOf helper then break
    let some s ← unfoldDefinition? src | break
    src := s
  unless src.isAppOf helper do throwError "genpair_apply: the computation is not {helper}"
  let app := mkApp (mkAppN (← mkConstWithFreshMVarLevels lemma) src.getAppArgs) E
  let (mvs, _, concl) ← forallMetaTelescope (← inferType app)
  unless ← isDefEq concl ty do
    throwError "genpair_apply: {c} concludes{indentExpr concl}\nnot{indentExpr ty}"
  g.assign (mkAppN app mvs)
  let mut goals := #[]
  for m in mvs do
    let m := m.mvarId!
    unless ← m.isAssigned do
      goals := goals.push m
  replaceMainGoal goals.toList

end LinuxUserProofs.Generated
