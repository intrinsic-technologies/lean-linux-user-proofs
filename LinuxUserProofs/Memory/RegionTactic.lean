import LinuxUserProofs.Memory.Region

namespace LinuxUserProofs.Memory.RegionTactic

open Lean Meta Elab Tactic

partial def isArith (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``Not, #[p]) => isArith p
  | (``And, #[p, q]) | (``Or, #[p, q]) | (``Iff, #[p, q]) => return (← isArith p) && (← isArith q)
  | (``Eq, #[t, _, _]) | (``Ne, #[t, _, _]) | (``LE.le, #[t, _, _, _]) | (``LT.lt, #[t, _, _, _])
  | (``GE.ge, #[t, _, _, _]) | (``GT.gt, #[t, _, _, _]) =>
    let t ← whnfR t
    return t.isConstOf ``Nat || t.isConstOf ``Int || t.isAppOfArity ``BitVec 1
  | _ => return false

def clearNonArith (g : MVarId) (near : Bool) : MetaM MVarId := g.withContext do
  let goalVars := (Lean.collectFVars {} (← instantiateMVars (← g.getType))).fvarSet
  let mut drop := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      if !(← isArith d.type) then
        drop := drop.push d.fvarId
      else if near then
        let vars := (Lean.collectFVars {} (← instantiateMVars d.type)).fvarSet
        unless vars.toList.all goalVars.contains do drop := drop.push d.fvarId
  g.tryClearMany drop

elab "addr_omega" : tactic => do
  let g ← getMainGoal
  let run (g : MVarId) : TacticM Unit := Term.withoutErrToSorry <| withoutRecover do
    replaceMainGoal [g]
    evalTactic (← `(tactic|
      ((try simp -implicitDefEqProofs only [LinuxUserProofs.Memory.userLimit, bitvec_to_nat] at *)
        <;> omega)))
  let s ← saveState
  try run (← clearNonArith g true)
  catch _ =>
    s.restore
    run (← clearNonArith g false)

syntax "addr_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? :
  tactic

macro_rules
  | `(tactic| addr_norm $[[$eqs,*]]? $[$loc]?) => do
    let eqs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := (eqs.map (·.getElems)).getD #[]
    let base : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[
      ← `(Lean.Parser.Tactic.simpLemma| BitVec.sub_eq_add_neg),
      ← `(Lean.Parser.Tactic.simpLemma| BitVec.add_assoc),
      ← `(Lean.Parser.Tactic.simpLemma| BitVec.reduceNeg),
      ← `(Lean.Parser.Tactic.simpLemma| BitVec.reduceAdd),
      ← `(Lean.Parser.Tactic.simpLemma| BitVec.ofNat_eq_ofNat),
      ← `(Lean.Parser.Tactic.simpLemma| BitVec.add_zero)]
    `(tactic| simp only [$(eqs ++ base),*] $[$loc]?)

def closers (head : Name) : List (Name × Name) :=
  let O := ``LinuxUserProofs.Owned
  let R := ``LinuxUserProofs.Readable
  let W := ``LinuxUserProofs.Writable
  let A := ``LinuxUserProofs.Apart
  let I := ``LinuxUserProofs.Injective
  let L (n : Name) := `LinuxUserProofs ++ n
  if head == R then [(L `Owned.read, O), (L `Readable.sub, R)]
  else if head == W then [(L `Owned.write, O), (L `Writable.sub, W)]
  else if head == ``LinuxUserProofs.Accessible then
    [(L `Owned.accessible, O), (L `Owned.accessible_read, O), (L `Writable.accessible_sub, W),
      (L `Readable.accessible_sub, R)]
  else if head == A then
    [(L `Owned.apart, O), (L `Injective.apart_interval, I), (L `Injective.apart_all, I),
      (L `Apart.sub_fst, A), (L `Apart.sub_snd, A), (L `Apart.sub_fst_symm, A),
      (L `Apart.sub_snd_symm, A), (L `Apart.sub_both, A), (L `Apart.sub_both_symm, A)]
  else []

def rank (c : Name) : Nat :=
  if c == ``LinuxUserProofs.Owned then 0 else if c == ``LinuxUserProofs.Injective then 1 else 2

def addBounds : TacticM Unit := withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some c := t.getAppFn.constName? | continue
    let pf? : Option Expr ←
      if c == ``LinuxUserProofs.Owned then
        pure (some (← mkAppM ``LinuxUserProofs.Owned.bound #[d.toExpr]))
      else if c == ``LinuxUserProofs.Readable || c == ``LinuxUserProofs.Writable then
        pure (some (← mkAppM ``And.left #[d.toExpr]))
      else pure none
    if let some pf := pf? then
      let g ← getMainGoal
      let (_, g) ← (← g.assert `bound (← inferType pf) pf).intro1P
      replaceMainGoal [g]

def memArg? (e : Expr) : Option Expr :=
  match e.getAppFn.constName? with
  | some ``LinuxUserProofs.Readable | some ``LinuxUserProofs.Apart
  | some ``LinuxUserProofs.Injective => e.getAppArgs[0]?
  | some ``LinuxUserProofs.Writable | some ``LinuxUserProofs.Owned
  | some ``LinuxUserProofs.Accessible => e.getAppArgs[1]?
  | _ => none

elab "mem_space" : tactic => withMainContext do
  let mut eqs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[
    ← `(Lean.Parser.Tactic.simpLemma| LinuxUserProofs.space_memStore)]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (_, l, r) := t.eq? then
      if l.isAppOfArity ``LinuxUserProofs.Memory.space 1 &&
          r.isAppOfArity ``LinuxUserProofs.Memory.space 1 then
        let e ← Term.exprToSyntax d.toExpr
        eqs := eqs.push (← `(Lean.Parser.Tactic.simpLemma| $e:term))
  evalTactic (← `(tactic| first
    | (simp only [$eqs,*]; done)
    | grind [LinuxUserProofs.space_memStore]))

def closeFromHyps : TacticM Unit := withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  let some head := ty.getAppFn.constName? | throwError "mem_disch: not a memory fact"
  let lemmas := closers head
  if lemmas.isEmpty then throwError "mem_disch: not a memory fact"
  let some goalMem := memArg? ty | throwError "mem_disch: not a memory fact"
  addBounds
  withMainContext do
  let mut cands := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some c := t.getAppFn.constName? | continue
    let some hypMem := memArg? t | continue
    unless lemmas.any (·.2 == c) do continue
    cands := cands.push (rank c, d, c, hypMem)
  cands := cands.qsort (fun x y => x.1 < y.1)
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.getAppFn.constName? == some head do continue
    let some hypMem := memArg? t | continue
    if hypMem == goalMem then continue
    let s ← saveState
    try
      let eqTy ← mkEq (← mkAppM ``LinuxUserProofs.Memory.space #[goalMem])
        (← mkAppM ``LinuxUserProofs.Memory.space #[hypMem])
      let eqPf ← mkFreshExprMVar eqTy
      let gs ← Tactic.run eqPf.mvarId! (evalTactic (← `(tactic| mem_space)))
      unless gs.isEmpty do throwError "mem_space"
      let h ← Term.exprToSyntax (← mkAppM (head ++ `of_space) #[eqPf, d.toExpr])
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| exact $h))
      return
    catch _ => s.restore
  for (_, d, c, hypMem) in cands do
    let s ← saveState
    let h? : Option Expr ← if hypMem == goalMem then pure (some d.toExpr) else
      try
        let eqTy ← mkEq (← mkAppM ``LinuxUserProofs.Memory.space #[goalMem])
          (← mkAppM ``LinuxUserProofs.Memory.space #[hypMem])
        let eqPf ← mkFreshExprMVar eqTy
        let gs ← Tactic.run eqPf.mvarId! (evalTactic (← `(tactic| mem_space)))
        unless gs.isEmpty do throwError "mem_space"
        pure (some (← mkAppM (c ++ `of_space) #[eqPf, d.toExpr]))
      catch _ => s.restore; pure none
    let some h := h? | continue
    for (lem, hyp) in lemmas do
      unless hyp == c do continue
      let s ← saveState
      try
        let h ← Term.exprToSyntax h
        Term.withoutErrToSorry <| withoutRecover <|
          evalTactic (← `(tactic| focus (apply $(mkIdent lem) $h <;> addr_omega)))
        return
      catch _ => s.restore
  throwError "mem_disch: no hypothesis gives {ty}"

def coordClosers (head : Name) : List (Name × Name) :=
  let O := ``LinuxUserProofs.Owned
  let C (n : Name) := `LinuxUserProofs.Coord ++ n
  if head == ``LinuxUserProofs.Readable then
    [(C `owned_read, O), (C `readable_sub, ``LinuxUserProofs.Readable)]
  else if head == ``LinuxUserProofs.Writable then
    [(C `owned_write, O), (C `writable_sub, ``LinuxUserProofs.Writable)]
  else if head == ``LinuxUserProofs.Accessible then
    [(C `owned_accessible, O), (C `owned_accessible_read, O),
      (C `writable_accessible, ``LinuxUserProofs.Writable),
      (C `readable_accessible, ``LinuxUserProofs.Readable)]
  else if head == ``LinuxUserProofs.Apart then
    [(C `owned_apart, O), (C `injective_all_apart, ``LinuxUserProofs.Injective)]
  else []

macro "coord_eq" : tactic => `(tactic| first
  | with_reducible exact rfl
  | with_reducible exact LinuxUserProofs.Coord.self_add_zero _)

def isCoord (e : Expr) : Bool :=
  e.isAppOfArity ``HAdd.hAdd 6 && !e.appArg!.hasFVar && !e.appArg!.hasMVar

def coordFact? (t pf : Expr) : MetaM (Option Expr) := do
  let (base?, zero) := match t.getAppFn.constName? with
    | some ``LinuxUserProofs.Readable => (t.getAppArgs[1]?, ``LinuxUserProofs.Coord.readable_zero)
    | some ``LinuxUserProofs.Writable => (t.getAppArgs[2]?, ``LinuxUserProofs.Coord.writable_zero)
    | some ``LinuxUserProofs.Owned => (t.getAppArgs[2]?, ``LinuxUserProofs.Coord.owned_zero)
    | _ => (none, .anonymous)
  let some base := base? | return none
  if isCoord base then return some pf
  if base.hasFVar && !base.isAppOfArity ``HAdd.hAdd 6 && !base.isAppOfArity ``HSub.hSub 6 then
    return some (← mkAppM zero #[pf])
  return none

def closeByCoords : TacticM Bool := withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  let some head := ty.getAppFn.constName? | return false
  let lemmas := coordClosers head
  let some goalMem := memArg? ty | return false
  let mut facts : Array (Name × Expr) := #[]
  let mut bounds : Array Expr := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if memArg? t != some goalMem then continue
    let some c := t.getAppFn.constName? | continue
    if c == ``LinuxUserProofs.Injective then
      facts := facts.push (c, d.toExpr)
      continue
    let some pf ← coordFact? t d.toExpr | continue
    facts := facts.push (c, pf)
    bounds := bounds.push (← if c == ``LinuxUserProofs.Owned then
      mkAppM ``LinuxUserProofs.Owned.bound #[pf] else mkAppM ``And.left #[pf])
  for (c, pf) in facts do
    for (lem, hyp) in lemmas do
      unless hyp == c do continue
      let extras : Array (Option Expr) :=
        if hyp == ``LinuxUserProofs.Injective then bounds.map some else #[none]
      for extra in extras do
        let s ← saveState
        try
          let h ← Term.exprToSyntax pf
          let tac ← match extra with
            | some b => do
              let b ← Term.exprToSyntax b
              `(tactic| focus
                  with_reducible apply $(mkIdent lem) $h $b
                  all_goals (try coord_eq)
                  all_goals decide)
            | none => `(tactic| focus
                  with_reducible apply $(mkIdent lem) $h
                  all_goals (try coord_eq)
                  all_goals decide)
          Term.withoutErrToSorry <| withoutRecover <| evalTactic tac
          if (← getUnsolvedGoals).isEmpty then return true
          s.restore
        catch _ => s.restore
  return false

elab "mem_disch" : tactic => Term.withoutErrToSorry <| withoutRecover <| focus do
  evalTactic (← `(tactic| try simp only [LinuxUserProofs.Readable.memStore_iff,
    LinuxUserProofs.Writable.memStore_iff, LinuxUserProofs.Apart.memStore_iff,
    LinuxUserProofs.Accessible.memStore_iff, LinuxUserProofs.Owned.memStore_iff,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    BitVec.ofNat_eq_ofNat]))
  if (← getUnsolvedGoals).isEmpty then return
  let ty ← instantiateMVars (← getMainTarget)
  if let some head := ty.getAppFn.constName? then
    if !(closers head).isEmpty then
      let s ← saveState
      try evalTactic (← `(tactic| assumption)); return
      catch _ => s.restore
      if ← closeByCoords then return
      closeFromHyps
      return
  addBounds
  evalTactic (← `(tactic| addr_omega))

syntax (name := memSimp) "mem_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

@[tactic memSimp, inherit_doc memSimp] def evalMemSimp : Tactic := fun stx => do
  let facts : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
    if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let base : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[
    ← `(Lean.Parser.Tactic.simpLemma| LinuxUserProofs.memLoad_memStore_apart_kernel),
    ← `(Lean.Parser.Tactic.simpLemma| LinuxUserProofs.memLoad_memStore_eq_kernel),
    ← `(Lean.Parser.Tactic.simpLemma| LinuxUserProofs.Readable.memStore_iff),
    ← `(Lean.Parser.Tactic.simpLemma| LinuxUserProofs.Writable.memStore_iff),
    ← `(Lean.Parser.Tactic.simpLemma| LinuxUserProofs.Apart.memStore_iff),
    ← `(Lean.Parser.Tactic.simpLemma| LinuxUserProofs.Owned.memStore_iff),
    ← `(Lean.Parser.Tactic.simpLemma| true_and), ← `(Lean.Parser.Tactic.simpLemma| and_true)]
  let simpStx ← `(tactic| simp only [$(facts ++ base),*])
  let { ctx, simprocs, .. } ← mkSimpContext simpStx (eraseLocal := false)
  let (ref, disch) ← tacticToDischarge (← `(tacticSeq| mem_disch))
  let cache ← IO.mkRef ({} : Std.HashMap (Expr × Array FVarId) (Option Expr))
  let cached : Simp.Discharge := fun e => do
    let e ← instantiateMVars e
    let ctxKey := (← getLCtx).getFVarIds
    if let some r := (← cache.get)[(e, ctxKey)]? then return r
    let r ← disch e
    cache.modify (·.insert (e, ctxKey) r)
    return r
  let loc := expandOptLocation stx[2]
  ref.set (← getThe Term.State)
  try
    discard <| simpLocation ctx simprocs cached loc
  finally
    set (← ref.get)

end LinuxUserProofs.Memory.RegionTactic
