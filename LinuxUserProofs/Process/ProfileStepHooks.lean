import LinuxUserProofs.Generated.Step
import LinuxUserProofs.Process.GeneratedStep

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine LinuxUserProofs.Generated
open Lean Meta Elab Term

private def appliedStep (source relation : Expr) : MetaM Expr := do
  let some body ← unfoldDefinition? source | throwError "expected profileSource"
  let call ← zetaReduce body
  unless call.isAppOf ``X86.Helpers.Step do throwError "profileSource must use X86.Helpers.Step"
  return mkApp (mkAppN (mkConst ``Pair.X86.Helpers.Step) call.getAppArgs) relation

private partial def hookArguments (type : Expr) : MetaM (List Expr) := do
  if type.isAppOf ``PRel then return []
  let .forallE name law rest _ := type | throwError "expected PRel or a hook law, got {type}"
  unless ← isProp law do throwError "expected a hook law at {name}"
  if rest.hasLooseBVar 0 then throwError "dependent hook argument at {name}"
  return law :: (← hookArguments (rest.instantiate1 (mkConst ``True.intro)))

private def stepWithHooks (source relation : Syntax) : TermElabM Expr := do
  appliedStep (← instantiateMVars (← elabTerm source none))
    (← instantiateMVars (← elabTerm relation none))

local elab "hookLaws% " source:term:max " for " relation:term:max : term => do
  let step ← stepWithHooks source relation
  let laws ← hookArguments (← inferType step)
  return laws.foldr mkAnd (mkConst ``True)

def ProfileStepHooks (p : Machine.Platform) (tsc : BitVec 64) (present : Bool)
    (E : KernelData → KernelData → Prop) : Prop :=
  hookLaws% (profileSource p tsc present) for E

local elab "pairStep% " source:term:max " for " relation:term:max " using " hooks:term:max : term => do
  let mut step ← stepWithHooks source relation
  let laws ← hookArguments (← inferType step)
  let mut remaining ← elabTerm hooks none
  for _ in laws do
    step := mkApp step (mkProj ``And 0 remaining)
    remaining := mkProj ``And 1 remaining
  return step

theorem profileStepPair_of_hooks {tid left right p tsc present facts}
    (hooks : ProfileStepHooks p tsc present (ChildExternal tid left right facts)) :
    ProfileStepPair tid left right p tsc present ⟨false,false,true⟩ ⟨false,false,true⟩ facts :=
  pairStep% (profileSource p tsc present) for (ChildExternal tid left right facts) using hooks

theorem generated_of_hooks {tid left right p tsc present facts} {j s : KernelState}
    (hooks : ProfileStepHooks p tsc present (ChildExternal tid left right facts))
    (entry : ProfileEntry tid left right ⟨false,false,true⟩ facts j s) (bits : List Bool) :
    letI : X86.Machine.Bindings := attemptBindings p tsc
    GeneratedPair (Rel (ChildExternal tid left right facts) Flags.none)
      (X86.Machine.step (attemptState j bits) (Attempt.translation present) Attempt.delivery)
      (X86.Machine.step (attemptState s bits) (Attempt.translation present) Attempt.delivery) :=
  generated_of_profile (profileStepPair_of_hooks hooks) entry.toRel bits

end LinuxUserProofs.EngineProjection
