import LinuxUserProofs.VM.RunSteps.Lemmas
import LinuxUserProofs.VM.RunSteps.Log
import LinuxUserProofs.Memory.RegionTactic
import X86Proofs.Lift.Literal


























































namespace LinuxUserProofs.VM.RunSteps

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser

initialize Lean.registerTraceClass `LinuxUserProofs.runSteps

open Lean Meta Elab Tactic




def mkBitVecNumeral (n : Expr) (k : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkApp (mkConst ``BitVec) n) (mkRawNatLit k)
    (mkApp2 (mkConst ``BitVec.instOfNat) n (mkRawNatLit k))


dsimproc_decl reduceBitVecOfNat (BitVec.ofNat _ _) := fun e => do
  let_expr BitVec.ofNat n k ← e | return .continue
  let some w ← (evalNat n).run | return .continue
  let some k ← (evalNat k).run | return .continue
  return .done (mkBitVecNumeral n (k % 2 ^ w))


def normBitVecLits (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let_expr BitVec.ofNat n k ← e | return .continue
    let some w ← (evalNat n).run | return .continue
    let some k ← (evalNat k).run | return .continue
    return .done (mkBitVecNumeral n (k % 2 ^ w)))


partial def listLit? (l : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  match_expr l with
  | List.nil _ => some acc
  | List.cons _ a t => listLit? t (acc.push a)
  | _ => none



def vectorLit? (e : Expr) : Option (Array Expr) := do
  let e := e.consumeMData
  guard (e.isAppOfArity ``Vector.mk 4)
  let arr := e.getArg! 2
  if arr.isAppOfArity ``List.toArray 2 then listLit? (arr.getArg! 1)
  else if arr.isAppOfArity ``Array.mk 2 then listLit? (arr.getArg! 1)
  else none




simproc_decl reduceVectorLitGet (@GetElem.getElem (Vector _ _) Nat _ _ _ _ _ _) := fun e => do
  unless e.isAppOfArity ``GetElem.getElem 8 do return .continue
  let v := (e.getArg! 5).consumeMData
  let some es := vectorLit? v | return .continue
  let some i ← (evalNat (e.getArg! 6)).run | return .continue
  let some a := es[i]? | return .continue
  let xs := v.getArg! 2
  let h := v.getArg! 3
  let ha ← mkEqRefl (← mkAppM ``Option.some #[a])
  let ha ← mkExpectedTypeHint ha (← mkEq (← mkAppM ``GetElem?.getElem? #[xs, mkNatLit i])
    (← mkAppM ``Option.some #[a]))
  let pf ← mkAppM ``vector_mk_getElem #[xs, h, mkNatLit i, e.getArg! 7, a, ha]
  let pf ← mkExpectedTypeHint pf (← mkEq e a)
  return .visit { expr := a, proof? := pf }



partial def natTableGet? (t : Expr) (k : Nat) : MetaM (Option Nat) := do
  let t := t.consumeMData
  if t.isConstOf ``NatTable.nil then return some 0
  if t.isAppOfArity ``NatTable.node 3 then
    let v := (t.getArg! 0)
    let v := v.rawNatLit? <|> v.nat?
    if k == 0 then return v
    else if (k - 1) % 2 == 0 then return ← natTableGet? (t.getArg! 1) ((k - 1) / 2)
    else return ← natTableGet? (t.getArg! 2) ((k - 1) / 2)
  if let .const n [] := t then
    if let some v := (← getEnv).find? n |>.bind (·.value?) then
      return ← natTableGet? v k
  return none


def constField? (c : Expr) (field : Name) : MetaM (Option Expr) := do
  let .const n _ := c.consumeMData | return none
  let some v := (← getEnv).find? n |>.bind (·.value?) | return none
  let v := v.consumeMData
  let some ctor := v.getAppFn.constName? | return none
  let some ci := (← getEnv).find? ctor | return none
  let .ctorInfo ci := ci | return none
  let fields := getStructureFields (← getEnv) ci.induct
  let some j := fields.findIdx? (· == field) | return none
  return v.getAppArgs[ci.numParams + j]?




dsimproc_decl reducePlacementPc (Placement.pc _ _ _) := fun e => do
  let_expr Placement.pc π fc j ← e | return .continue
  let some j ← (evalNat j).run | return .continue
  let some base ← constField? π `base | return .continue
  let some ⟨_, base⟩ ← getBitVecValue? base | return .continue
  let some offs ← constField? fc `offsets | return .continue
  let some off ← natTableGet? offs j | return .continue
  return .done (mkBitVecNumeral (toExpr (64 : Nat)) ((base.toNat + off) % 2 ^ 64))


def bvLit? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  let some ⟨w, v⟩ ← getBitVecValue? e | return none
  return some (w, v.toNat)




simproc_decl foldOffsets (@HAdd.hAdd (BitVec _) (BitVec _) (BitVec _) _ _ _) := fun e => do
  unless e.isAppOfArity ``HAdd.hAdd 6 do return .continue
  let x := e.getArg! 4
  let some (w, c2) ← bvLit? (e.getArg! 5) | return .continue
  if x.isAppOfArity ``HAdd.hAdd 6 || x.isAppOfArity ``HSub.hSub 6 then
    if let some (_, c1) ← bvLit? (x.getArg! 5) then
      let y := x.getArg! 4
      let wE := toExpr w
      let lit := mkBitVecNumeral wE
      let isAdd := x.isAppOfArity ``HAdd.hAdd 6
      let c := if isAdd then (c1 + c2) % 2 ^ w else (c2 + 2 ^ w - c1) % 2 ^ w
      let hTy ← mkEq (← if isAdd then mkAdd (lit c1) (lit c2) else mkSub (lit c2) (lit c1))
        (lit c)
      let h ← mkExpectedTypeHint (← mkEqRefl (lit c)) hTy
      let lem := if isAdd then ``add_add_lit else ``sub_add_lit
      let pf := mkAppN (mkConst lem) #[wE, y, lit c1, lit c2, lit c, h]
      return .visit { expr := ← mkAdd y (lit c), proof? := pf }
  if c2 == 0 then
    return .visit { expr := x, proof? := ← mkAppM ``BitVec.add_zero #[x] }
  if 2 * c2 ≥ 2 ^ w then
    let wE := toExpr w
    let lit := mkBitVecNumeral wE
    let d := 2 ^ w - c2
    let hTy ← mkEq (← mkAppM ``Neg.neg #[lit d]) (lit c2)
    let h ← mkExpectedTypeHint (← mkEqRefl (lit c2)) hTy
    let pf := mkAppN (mkConst ``add_lit_neg) #[wE, x, lit c2, lit d, h]
    return .visit { expr := ← mkSub x (lit d), proof? := pf }
  return .continue


simproc_decl foldSubOffsets (@HSub.hSub (BitVec _) (BitVec _) (BitVec _) _ _ _) := fun e => do
  unless e.isAppOfArity ``HSub.hSub 6 do return .continue
  let x := e.getArg! 4
  let some (w, c2) ← bvLit? (e.getArg! 5) | return .continue
  let wE := toExpr w
  let lit := mkBitVecNumeral wE
  if x.isAppOfArity ``HAdd.hAdd 6 then
    let some (_, c1) ← bvLit? (x.getArg! 5) | return .continue
    let y := x.getArg! 4
    let c := (c1 + 2 ^ w - c2) % 2 ^ w
    let h ← mkExpectedTypeHint (← mkEqRefl (lit c)) (← mkEq (← mkSub (lit c1) (lit c2)) (lit c))
    let pf := mkAppN (mkConst ``add_sub_lit) #[wE, y, lit c1, lit c2, lit c, h]
    return .visit { expr := ← mkAdd y (lit c), proof? := pf }
  if x.isAppOfArity ``HSub.hSub 6 then
    let some (_, c1) ← bvLit? (x.getArg! 5) | return .continue
    let y := x.getArg! 4
    let c := (c1 + c2) % 2 ^ w
    let h ← mkExpectedTypeHint (← mkEqRefl (lit c)) (← mkEq (← mkAdd (lit c1) (lit c2)) (lit c))
    let pf := mkAppN (mkConst ``sub_sub_lit) #[wE, y, lit c1, lit c2, lit c, h]
    return .visit { expr := ← mkSub y (lit c), proof? := pf }
  return .continue




structure ThreadLit where
  fn : Expr
  label : Expr
  args : Expr
  body : Expr
  store : Expr
  stack : Expr


def parseThread (t : Expr) : MetaM ThreadLit := do
  let t ← instantiateMVars t
  let t ← if t.isAppOfArity ``Thread.mk 6 then pure t else whnfR t
  unless t.isAppOfArity ``Thread.mk 6 do
    throwError "run_steps: not a thread literal{indentExpr t}"
  let #[_, fn, label, index, cursor, stack] := t.getAppArgs | unreachable!
  unless (← whnfR index).nat? == some 0 || (← instantiateMVars index).rawNatLit? == some 0 do
    throwError "run_steps: the thread is not at a block's entry (index {index})"
  let cursor ← if cursor.isAppOf ``CFG.Cursor.mk then pure cursor else whnfR cursor
  unless cursor.isAppOf ``CFG.Cursor.mk do
    throwError "run_steps: not a cursor literal{indentExpr cursor}"
  let cs := cursor.getAppArgs
  return { fn, label, args := cs[cs.size - 3]!, body := cs[cs.size - 2]!,
           store := cs[cs.size - 1]!, stack }


def stringLit? (e : Expr) : MetaM (Option String) := do
  match (← whnfR e) with
  | .lit (.strVal s) => return some s
  | _ =>
    match (← whnfD e) with
    | .lit (.strVal s) => return some s
    | _ => return none


structure State where
  funcs : Std.HashMap String Expr := {}


abbrev RunM := StateRefT State TacticM


partial def listElems (l : Expr) (acc : Array Expr := #[]) : MetaM (Option (Array Expr)) := do
  let l ← whnfD l
  match_expr l with
  | List.nil _ => return some acc
  | List.cons _ a t => listElems t (acc.push a)
  | _ => return none


def lastString? : Name → Option String
  | .str _ s => some s
  | _ => none



def liftedName? (fn : Expr) : MetaM (Option String) := do
  if let some n ← constField? fn `name then
    if let .lit (.strVal s) := n.consumeMData then return some s
  stringLit? (← mkAppM ``LiftedFn.name #[fn])





def funcOfList? (img : Expr) (name : String) : TermElabM (Option Expr) := do
  let .const imgName _ := img | return none
  let some value := (← getConstInfo imgName).value? | return none
  unless value.isAppOf ``Image.ofList do return none
  let ns := imgName.getPrefix
  let names := ns ++ `namesNodup
  unless (← getEnv).contains names do return none
  let entries := value.getAppArgs[1]!
  let lit? : Option (Array Expr) ← do
    if let .const n _ := entries then
      if let some v := (← getEnv).find? n |>.bind (·.value?) then
        pure (listLit? v.consumeMData)
      else pure none
    else pure none
  let some es ← (match lit? with
    | some es => pure (some es)
    | none => listElems entries) | return none
  for h : i in [0:es.size] do
    let e := es[i]
    let e ← if e.isAppOfArity ``Entry.mk 3 then pure e else whnfR e
    let fn := e.getArg! 1
    if (← liftedName? fn) != some name then continue

    if let .const fnName _ := fn.getAppFn then
      if let some ident := lastString? fnName.getPrefix then
        let lemma := ns ++ Name.mkSimple ("func_" ++ ident)
        if let some ci := (← getEnv).find? lemma then

          if let some (_, lhs, _) := ci.type.eq? then
            if lhs.isAppOfArity ``Image.func 3 && lhs.getArg! 1 == img then
              if let .lit (.strVal s) := (lhs.getArg! 2).consumeMData then
                if s == name then return some (mkConst lemma)
    let want (F : Expr) : MetaM Expr := do
      mkEq (← mkAppM ``Image.func #[img, toExpr name]) (← mkAppM ``Option.some #[F])
    let stx ← `(Image.ofList_func (e := $(← Term.exprToSyntax e)) $(mkIdent names)
      (i := $(Syntax.mkNumLit (toString i))) (by kernel_rfl))
    let F ← mkFreshExprMVar (mkApp (mkConst ``Func) (mkConst ``KernelData))
    let proof ← Term.withSynthesize <| Term.elabTermEnsuringType stx (some (← want F))
    let proof ← instantiateMVars proof
    return some (← mkExpectedTypeHint proof (← instantiateMVars (← want F)))
  return none


def lookupSome? (lhs : Expr) (supplied : Array Expr) : MetaM (Option (Expr × Expr)) := do
  let check (h : Expr) : MetaM (Option (Expr × Expr)) := do
    let some (_, a, b) := (← instantiateMVars (← inferType h)).consumeMData.eq? | return none
    let_expr Option.some _ value ← b | return none
    if a.getAppFn == lhs.getAppFn && (← withReducible (isDefEq a lhs)) then
      return some (value, h)
    return none
  for h in supplied do
    if let some hit ← check h then return some hit
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some hit ← check d.toExpr then return some hit
  return none




def findFunc (img f : Expr) (supplied : Array Expr) : RunM Expr := do
  let abstract? : MetaM (Option Expr) := do
    return (← lookupSome? (← mkAppM ``Image.func #[img, f]) supplied).map (·.2)
  let some name ← stringLit? f | do
    if let some h ← abstract? then return h
    throwError "run_steps: no `{img}.func {f} = some _` (pass it in `funcs`)"
  if let some h := (← get).funcs[name]? then return h
  let isLookup (h : Expr) : MetaM Bool := do
    let ty ← whnfR (← instantiateMVars (← inferType h))
    let some (_, lhs, rhs) := ty.eq? | return false
    let_expr Image.func _ i g ← lhs | return false
    unless ← isDefEq i img do return false
    unless (← stringLit? g) == some name do return false


    let rhs ← whnfR rhs
    let_expr Option.some _ F ← rhs | return false
    return F.getAppFn.isConst
  let mut found : Option Expr := none
  for h in supplied do
    if ← isLookup h then found := some h; break

  if found.isNone then
    found ← funcOfList? img name
  if found.isNone then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isLookup d.toExpr then found := some d.toExpr; break
  if found.isNone then
    found ← abstract?
  let some h := found
    | throwError "run_steps: no `{img}.func \"{name}\" = some _` (pass it in `funcs`)"
  modify fun s => { s with funcs := s.funcs.insert name h }
  return h


def funcOf (hF : Expr) : MetaM Expr := do
  let some (_, _, rhs) := (← instantiateMVars (← inferType hF)).eq?
    | throwError "run_steps: bad lookup"
  let rhs ← whnfR rhs
  let_expr Option.some _ F ← rhs | throwError "run_steps: bad lookup{indentExpr rhs}"
  return F





def blockOf (F k : Expr) (supplied : Array Expr) : MetaM (Expr × Expr) := do
  let lhs ← mkAppM ``Func.blocks #[F, k]
  let given : MetaM (Expr × Expr) := do
    let some hit ← lookupSome? lhs supplied
      | throwError "run_steps: no block `{lhs} = some _` (pass it in `funcs`)"
    return hit
  let some kn ← (evalNat k).run | given
  let ty (body : Expr) := do
    mkEq lhs (← mkAppM ``Option.some #[body])
  if F.isApp then
    if let .const irName us := F.getAppFn then
      if lastString? irName == some "ir" then
        let bName := irName.getPrefix ++ Name.mkSimple s!"b{kn}"
        if (← getEnv).contains bName then
          let body := mkAppN (mkConst bName us) F.getAppArgs
          return (body, ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[body]))
            (← ty body))
  let e ← whnfD lhs
  let_expr Option.some _ body ← e | given
  let body := mkAppN body.getAppFn (← body.getAppArgs.mapM whnfR)
  return (body, ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[body])) (← ty body))


def entryOf (F : Expr) : MetaM (Expr × Expr) := do
  let e ← mkAppM ``Func.entry #[F]
  let some k ← (evalNat (← whnfD e)).run | throwError "run_steps: no entry{indentExpr F}"
  let kE := mkNatLit k
  return (kE, ← mkExpectedTypeHint (← mkEqRefl kE) (← mkEq e kE))


def countOf (F b : Expr) : MetaM Nat := do
  let counts ← mkAppM ``Func.counts #[F, b]
  let some xs ← listElems counts | throwError "run_steps: no counts for block {b}"
  return max 1 xs.size


def evalEquation (img : Expr) (t : ThreadLit) : MetaM Expr := do
  let .const bodyName _ := t.body.getAppFn
    | throwError "run_steps: the block is not a generated block{indentExpr t.body}"
  let eqName := bodyName.appendAfter "_eval"
  unless (← getEnv).contains eqName do
    throwError "run_steps: no step equation {eqName}"
  let lemma ← mkConstWithFreshMVarLevels eqName
  let (xs, _, ty) ← forallMetaTelescopeReducing (← inferType lemma)
  let some (_, lhs, _) := ty.eq? | throwError "run_steps: {eqName} is not an equation"
  let code ← mkAppM ``Image.code #[img]
  let want ← mkAppM ``CFG.Block.eval
    #[← mkAppOptM ``dialect #[some (mkConst ``KernelData), none, none, code], t.body, t.args, t.store]
  unless ← withReducible (isDefEq lhs want) do
    unless ← isDefEq lhs want do
      throwError "run_steps: {eqName} does not match{indentExpr want}"
  instantiateMVars (mkAppN lemma xs)




structure Config where
  stops : Array (String × Nat) := #[]

  symbolicStops : Array (Expr × Expr) := #[]
  maxBlocks : Nat := 64

  explicitBlocks : Bool := false
  split : Bool := true

  target? : Option (String × Nat) := none


  targetSteps? : Option Nat := none


structure Setup where
  img : Expr
  ctx : Simp.Context
  simprocs : Simp.SimprocsArray
  funcs : Array Expr
  disch? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)
  simpDisch? : Option Simp.Discharge := none

  declPrefix : Name := `runSteps
  cfg : Config


def simpWith (s : Setup) (e : Expr) : MetaM (Expr × Expr) := do
  let (r, _) ← Lean.Meta.simp e s.ctx s.simprocs s.simpDisch?
  return (r.expr, ← r.getProof)


def Setup.withFact (s : Setup) (h : Expr) : MetaM Setup := do
  let thms ← s.ctx.simpTheorems.addTheorem (.fvar h.fvarId!) h (config := s.ctx.indexConfig)
  return { s with ctx := s.ctx.setSimpTheorems thms }


partial def smallExpr (e : Expr) (n : Nat) : Bool :=
  (go e n).isSome
where
  go (e : Expr) (budget : Nat) : Option Nat :=
    if budget == 0 then none else
    match e with
    | .app f a => go f (budget - 1) >>= go a
    | .lam _ t b _ | .forallE _ t b _ => go t (budget - 1) >>= go b
    | .letE _ t v b _ => go t (budget - 1) >>= go v >>= go b
    | .mdata _ b | .proj _ _ b => go b (budget - 1)
    | _ => some (budget - 1)






def decideClosed? (pre : Name) (c inst : Expr) : MetaM (Option (Bool × Expr)) := do
  let c ← instantiateMVars c
  let inst ← instantiateMVars inst
  if c.hasFVar || c.hasMVar || inst.hasMVar || inst.hasFVar || !smallExpr c 400 then return none
  if c.hasLevelParam || inst.hasLevelParam then return none
  for b in [true, false] do
    let (ty, pf) := if b then
        (c, mkApp3 (mkConst ``of_decide_eq_true) c inst (mkApp2 (mkConst ``Eq.refl [1])
          (mkConst ``Bool) (mkConst ``Bool.true)))
      else
        (mkNot c, mkApp3 (mkConst ``of_decide_eq_false) c inst (mkApp2 (mkConst ``Eq.refl [1])
          (mkConst ``Bool) (mkConst ``Bool.false)))
    let name := pre ++ (← mkFreshUserName `runSteps_decide)
    let decl := Declaration.thmDecl { name, levelParams := [], type := ty, value := pf }
    let ctx ← readThe Core.Context
    match (← getEnv).addDeclCore ctx.maxHeartbeats.toUSize ctx.maxRecDepth.toUSize decl none with
    | .ok env => setEnv env; return some (b, mkConst name)
    | .error e =>
      trace[LinuxUserProofs.runSteps] "decide {b}: the kernel rejects it: {e.toMessageData {}}"
      continue
  return none


def tryDischarge (s : Setup) (c : Expr) : TacticM (Option Expr) := do
  let some tac := s.disch? | return none
  let m ← mkFreshExprMVar c
  let saved ← saveState
  let some p ← unlessLogsError do
      try
        let gs ← Tactic.run m.mvarId! (Term.withoutErrToSorry <| withoutRecover <| evalTactic tac)
        if gs.isEmpty then return some (← instantiateMVars m)
        trace[LinuxUserProofs.runSteps] "discharger leaves goals for {c}"
        return none
      catch e =>
        trace[LinuxUserProofs.runSteps] "discharger fails on {c}: {e.toMessageData}"
        return none
    | saved.restore; return none
  return some p


inductive Decided where

  | yes (holds : Bool) (proof : Expr)

  | no (normal : Expr) (eq : Expr)


def Decided.back (p : Expr) (pos : Bool) (h : Expr) : MetaM Expr :=
  if pos then mkEqMPR p h else mkAppM ``not_of_eq_not #[p, h]



def decideCond (s : Setup) (c inst : Expr) : TacticM Decided := do
  let (c', p) ← simpWith s c
  trace[LinuxUserProofs.runSteps] "condition {c} ↦ {c'}"
  if c'.isTrue then return .yes true (← mkAppM ``of_eq_true #[p])
  if c'.isFalse then return .yes false (← mkAppM ``of_eq_false #[p])
  if let some h ← tryDischarge s c' then return .yes true (← Decided.back p true h)
  if let some h ← tryDischarge s (mkNot c') then return .yes false (← Decided.back p false h)
  let inst' ← try synthInstance (mkApp (mkConst ``Decidable) c') catch _ => pure inst
  if let some (b, h) ← decideClosed? s.declPrefix c' inst' then
    return .yes b (← Decided.back p b h)
  return .no c' p


def guardGoal (d : Decided) (c : Expr) (tag : Name) (sides : IO.Ref (Array MVarId)) :
    MetaM Expr := do
  let (c', p) ← match d with
    | .no c' p => pure (c', p)
    | .yes .. => pure (c, ← mkEqRefl c)
  let m ← mkFreshExprSyntheticOpaqueMVar c' (tag := tag)
  sides.modify (·.push m.mvarId!)
  Decided.back p true m




inductive Leaf where

  | next (u : Expr) (proof : Expr)


  | branch (d : Decided) (ite : Expr) (proof : Expr)


  | stop (leaf : Expr) (proof : Expr) (why : MessageData)


def mkTransfer (s : Setup) (t : ThreadLit) (R : Expr) : MetaM Expr :=
  mkAppM ``Thread.transfer #[s.img, t.fn, t.label, t.stack, R]


def locationParts? (loc : Expr) : Option (Expr × Expr × Expr) :=
  let loc := loc.consumeMData
  if loc.isAppOf ``CFG.Location.mk then
    let as := loc.getAppArgs
    some (as[as.size - 3]!, as[as.size - 2]!, as[as.size - 1]!)
  else none


def normLeaf (s : Setup) (args m : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let (M, hM) ← simpWith s m
  let args' := args.consumeMData


  if args'.isAppOfArity ``Vector.mk 4 && (args'.getArg! 2).isAppOfArity ``List.toArray 2 then
    let n := args'.getArg! 1
    let l := (args'.getArg! 2).getArg! 1
    let (l', hl) ← simpWith s l
    let len ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq (← mkAppM ``List.length #[l']) n)
    let h' ← mkEqTrans (← mkAppOptM ``List.size_toArray #[none, some l']) len
    let A := mkAppN args'.getAppFn #[args'.getArg! 0, n, ← mkAppM ``List.toArray #[l'], h']
    let hA ← mkAppM ``vector_mk_toArray_congr #[hl, args'.getArg! 3, h']
    return (A, M, hA, hM)
  let (A, hA) ← simpWith s args
  return (A, M, hA, hM)



def leafStep (s : Setup) (t : ThreadLit) (L eq : Expr) (sides : IO.Ref (Array MVarId)) :
    RunM Leaf := do
  let finish (p : Expr) : MetaM Expr := mkAppM ``transfer_trans #[eq, p]
  let L := L.consumeMData
  let stop (why : MessageData) : RunM Leaf := return .stop L eq why
  match_expr L with
  | CFG.Transfer.jump _ _ _ _ _ loc =>
    let some (label, args, m) := locationParts? loc | stop m!"a jump to a location not literal"
    let label ← whnfR label
    match_expr label with
    | Target.local k =>
      let hF ← findFunc s.img t.fn s.funcs
      let (body, hb) ← blockOf (← funcOf hF) k s.funcs
      let (A, M, hA, hM) ← normLeaf s args m
      let p ← mkAppM ``jump_local_next #[t.label, t.stack, hF, hb, hA, hM]
      return .next (mkAppN (mkConst ``Thread.mk) #[mkConst ``KernelData, t.fn, k, mkNatLit 0,
        ← mkAppM ``CFG.Cursor.mk #[A, body, M], t.stack]) (← finish p)
    | Target.fn g =>
      let hG ← findFunc s.img g s.funcs
      let G ← funcOf hG
      let (k, he) ← entryOf G
      let (body, hb) ← blockOf G k s.funcs
      let (A, M, hA, hM) ← normLeaf s args m
      let p ← mkAppM ``jump_fn_next #[t.fn, t.label, t.stack, hG, he, hb, hA, hM]
      return .next (mkAppN (mkConst ``Thread.mk) #[mkConst ``KernelData, g, k, mkNatLit 0,
        ← mkAppM ``CFG.Cursor.mk #[A, body, M], t.stack]) (← finish p)
    | _ => stop m!"a jump to {label}"
  | CFG.Transfer.call _ _ _ _ _ loc fr =>
    let some (label, args, m) := locationParts? loc | stop m!"a call of a location not literal"
    let fr ← if fr.isAppOf ``CFG.StackFrame.mk then pure fr else whnfR fr
    unless fr.isAppOf ``CFG.StackFrame.mk do return ← stop m!"a call frame not literal"
    let fas := fr.getAppArgs
    let target := fas[fas.size - 4]!
    let guard := fas[fas.size - 1]!
    let target' ← whnfR target
    let_expr Target.local j ← target' | stop m!"a call returning to {target}"
    let hj ← mkExpectedTypeHint (← mkEqRefl target)
      (← mkEq (← mkAppM ``CFG.StackFrame.target #[fr]) (← mkAppM ``Target.local #[j]))
    let stack' ← mkAppM ``List.cons #[mkAppN (mkConst ``Frame.call) #[mkConst ``KernelData, t.fn, j, guard], t.stack]
    let label ← whnfR label
    let (g, G, hG, k, he?) ← match_expr label with
      | Target.local k =>
        let hF ← findFunc s.img t.fn s.funcs
        pure (t.fn, ← funcOf hF, hF, k, none)
      | Target.fn g =>
        let hG ← findFunc s.img g s.funcs
        let G ← funcOf hG
        let (k, he) ← entryOf G
        pure (g, G, hG, k, some he)
      | _ => return ← stop m!"a call of {label}"
    let (body, hb) ← blockOf G k s.funcs
    let (A, M, hA, hM) ← normLeaf s args m
    let p ← match he? with
      | none => mkAppM ``call_local_next #[t.label, t.stack, hj, hG, hb, hA, hM]
      | some he => mkAppM ``call_fn_next #[t.fn, t.label, t.stack, hj, hG, he, hb, hA, hM]
    return .next (mkAppN (mkConst ``Thread.mk) #[mkConst ``KernelData, g, k, mkNatLit 0,
      ← mkAppM ``CFG.Cursor.mk #[A, body, M], stack']) (← finish p)
  | CFG.Transfer.returned _ _ _ _ _ o =>
    let stack ← whnfR t.stack
    let_expr List.cons _ top rest ← stack | stop m!"a return with no frame"
    let top ← whnfR top
    let_expr Frame.call _ g k guard ← top | stop m!"a return into {top}"
    let tag ← mkAppM ``CFG.Output.tag #[o]
    let acc ← mkEq (← mkAppM ``Frame.accepts #[guard, tag]) (mkConst ``Bool.true)
    let inst ← synthInstance (mkApp (mkConst ``Decidable) acc)
    let d ← decideCond s acc inst
    let hacc? ← match d with
      | .yes true h => pure (some h)
      | .yes false _ => pure none
      | .no .. => some <$> guardGoal d acc `returnAccepted sides

    let some hacc := hacc? | stop m!"a return whose frame's guard rejects it"
    let hG ← findFunc s.img g s.funcs
    let G ← funcOf hG
    let (body, hb) ← blockOf G k s.funcs
    let (A, M, hA, hM) ← normLeaf s (← mkAppM ``CFG.Output.values #[o])
      (← mkAppM ``CFG.Output.store #[o])
    let p ← mkAppM ``returned_next #[t.fn, t.label, rest, hacc, hG, hb, hA, hM]
    return .next (mkAppN (mkConst ``Thread.mk) #[mkConst ``KernelData, g, k, mkNatLit 0,
      ← mkAppM ``CFG.Cursor.mk #[A, body, M], rest]) (← finish p)
  | CFG.Transfer.stuck _ _ _ _ _ => stop m!"a stuck block"
  | _ => stop m!"a transfer not literal{indentExpr L}"



partial def walk (s : Setup) (t : ThreadLit) (R eq : Expr) (sides : IO.Ref (Array MVarId)) :
    RunM Leaf := do
  let R := R.consumeMData

  if let .letE _ _ v b _ := R then return ← walk s t (b.instantiate1 v) eq sides
  match_expr R with
  | ite _ c inst A B =>
    let take (pos : Bool) (hc : Expr) : RunM Leaf := do
      let step ← mkAppOptM (if pos then ``transfer_ite_pos else ``transfer_ite_neg)
        #[s.img, t.fn, t.label, t.stack, c, inst, hc, A, B]
      walk s t (if pos then A else B) (← mkEqTrans eq step) sides
    let d ← decideCond s c inst
    match d with
    | .yes b h => take b h
    | .no .. =>
      if B.isAppOf ``CFG.Transfer.stuck then

        trace[LinuxUserProofs.runSteps] "guard {c}"
        take true (← guardGoal d c `guard sides)
      else
        return .branch d R eq
  | cond _ test A B =>
    let c ← mkEq test (mkConst ``Bool.true)
    let inst ← synthInstance (mkApp (mkConst ``Decidable) c)
    let take (pos : Bool) (hc : Expr) : RunM Leaf := do
      let step ← mkAppOptM (if pos then ``condTransferTrue else ``condTransferFalse)
        #[s.img, t.fn, t.label, t.stack, test, A, B, hc]
      walk s t (if pos then A else B) (← mkEqTrans eq step) sides
    let d ← decideCond s c inst
    match d with
    | .yes b h => take b h
    | .no .. =>
      if B.isAppOf ``CFG.Transfer.stuck then
        trace[LinuxUserProofs.runSteps] "guard {c}"
        take true (← guardGoal d c `guard sides)
      else
        return .branch d R eq
  | _ => leafStep s t R eq sides




structure Progress where
  start : Expr
  cur : Expr
  steps? : Option (Expr × Nat) := none
  blocks : Nat := 0


  sinceSplit? : Option (List (String × Nat)) := none


def atStop (t : ThreadLit) : MetaM (Option (String × Nat)) := do
  let some f ← stringLit? t.fn | return none
  let some b ← (evalNat (← whnfD t.label)).run | return none
  return some (f, b)



def atSymbolicStop (s : Setup) (t : ThreadLit) : MetaM Bool :=
  s.cfg.symbolicStops.anyM fun (f, b) => withNewMCtxDepth <| withReducible do
    return (← isDefEq t.fn f) && (← isDefEq t.label b)



def finish (s : Setup) (name : Name) (goal : MVarId) (p : Progress) (last? : Option Expr) :
    MetaM MVarId := goal.withContext do
  let (proof, n) := p.steps?.getD (mkApp2 (mkConst ``StepsN.zero) s.img p.start, 0)
  let ty ← mkAppM ``StepsN #[s.img, mkNatLit n, p.start, p.cur]
  let mut goal ← goal.assert name ty proof
  let (_, g) ← goal.intro1P
  goal := g
  if let some last := last? then
    let (_, g) ← (← goal.assert (name.appendAfter "_last") (← inferType last) last).intro1P
    goal := g
  return goal


def checkEnd (s : Setup) (p : Progress) (here? : Option (String × Nat)) (why : MessageData) :
    MetaM Unit := do
  if p.blocks ≥ s.cfg.maxBlocks && s.cfg.explicitBlocks then return
  if let some here := here? then
    if s.cfg.stops.contains here || s.cfg.target? == some here then return

  if s.cfg.target?.isNone && s.cfg.stops.isEmpty && s.cfg.symbolicStops.isEmpty then return
  let at? (x : Option (String × Nat)) : String :=
    match x with | some (f, b) => s!"{f} block {b}" | none => "a block not literal"
  let goal : MessageData := match s.cfg.target? with
    | some e => m!"the goal's end {at? (some e)}"
    | none =>
      let literal := s.cfg.stops.toList.map fun (f, b) => m!"{f} block {b}"
      let symbolic := s.cfg.symbolicStops.toList.map fun (f, b) => m!"{f} block {b}"
      let kind := if symbolic.isEmpty then "a stop of `until`" else "the goal's end or a stop"
      m!"{kind} {literal ++ symbolic}"
  throwError "run_steps: stopped after {p.blocks} block(s) at {at? here?}, before {goal}: {why}"


def ThreadLit.toExpr (t : ThreadLit) : MetaM Expr := do
  return mkAppN (mkConst ``Thread.mk) #[mkConst ``KernelData, t.fn, t.label, mkNatLit 0,
    ← mkAppM ``CFG.Cursor.mk #[t.args, t.body, t.store], t.stack]



def blockStepEq (s : Setup) (t : ThreadLit) (hF hR pTr : Expr) : MetaM Expr := do
  let tE ← t.toExpr
  let some (_, _, o) := (← inferType pTr).eq? | throwError "run_steps: bad step"
  let lhs ← mkAppM ``Thread.blockStep #[s.img, tE]
  let (body, args, m) := (t.body, t.args, t.store)
  let eval ← mkAppM ``CFG.Block.eval
    #[← mkAppOptM ``dialect #[some (mkConst ``KernelData), none, none, ← mkAppM ``Image.code #[s.img]],
      body, args, m]
  let enter ← mkConstWithFreshMVarLevels ``Thread.blockStep_enter
  let (xs, _, ty) ← forallMetaTelescope (← inferType enter)
  unless ← isDefEq ty (← mkEq lhs (← mkTransfer s t eval)) do
    throwError "run_steps: Thread.blockStep_enter does not apply"
  unless ← isDefEq xs.back! hF do throwError "run_steps: bad lookup"
  let enter ← instantiateMVars (mkAppN enter xs)
  let congr ← mkCongrArg (← mkAppM ``Thread.transfer #[s.img, t.fn, t.label, t.stack]) hR
  mkExpectedTypeHint (← mkEqTrans enter (← mkEqTrans congr pTr)) (← mkEq lhs o)



def blockSteps (s : Setup) (t : ThreadLit) (F hF hR pTr u : Expr) : MetaM (Expr × Nat) := do
  let n ← countOf F t.label
  let tE ← t.toExpr
  let steps ← mkAppOptM ``StepsN.of_blockStep
    #[s.img, tE, u, F, hF, ← blockStepEq s t hF hR pTr]
  return (← mkExpectedTypeHint steps (← mkAppM ``StepsN #[s.img, mkNatLit n, tE, u]), n)


def Setup.withProof (s : Setup) (h : Expr) : MetaM Setup := do
  let thms ← s.ctx.simpTheorems.addTheorem (.other `runStepsEntry) h (config := s.ctx.indexConfig)
  return { s with ctx := s.ctx.setSimpTheorems thms }








def stepOverVariable (s : Setup) (t : ThreadLit) (hF F : Expr) (sides : IO.Ref (Array MVarId)) :
    RunM (Option (Expr × Expr × Nat)) := do
  let some es := vectorLit? t.args | return none
  let ty ← inferType t.args
  let ty' ← whnfR ty
  let_expr Vector _ n ← ty' | return none
  let xs := t.args.consumeMData.getArg! 2
  withLocalDeclD `w ty fun w => do
  withLocalDeclD `hw (← mkEq w t.args) fun hw => do
    let mut s' := s
    for h : i in [0:es.size] do
      let hi ← mkDecideProof (← mkLt (mkNatLit i) n)
      let ha ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[es[i]]))
        (← mkEq (← mkAppM ``GetElem?.getElem? #[xs, mkNatLit i]) (← mkAppM ``Option.some #[es[i]]))
      s' ← s'.withProof (← mkAppM ``getElem_of_eq_mk #[hw, mkNatLit i, hi, es[i], ha])
    let t' := { t with args := w }
    let hR ← evalEquation s.img t'
    let some (_, _, R) := (← inferType hR).eq? | return none
    let before := (← sides.get).size
    let saved ← (saveState : TacticM _)
    let r ← walk s' t' R (← mkEqRefl (← mkTransfer s t' R)) sides
    let fallback : RunM (Option (Expr × Expr × Nat)) := do
      trace[LinuxUserProofs.runSteps] "block {t.label} stepped over its literal arguments"
      (saved.restore : TacticM Unit)
      sides.modify (·.shrink before)
      return none
    let .next u pTr := r | fallback
    let u ← instantiateMVars u
    if (← sides.get).size != before || u.containsFVar w.fvarId! || u.containsFVar hw.fvarId! then
      trace[LinuxUserProofs.runSteps] "block {t.label} left {(← sides.get).size - before} goal(s) or depends on its variable"
      return ← fallback
    let (step, n) ← blockSteps s t' F hF hR pTr u
    let lam ← mkLambdaFVars #[w, hw] step
    return some (u, mkApp2 lam t.args (← mkEqRefl t.args), n)


partial def runFrom (s : Setup) (name : Name) (goal : MVarId) (p : Progress)
    (sides : IO.Ref (Array MVarId)) : RunM (Array MVarId) := goal.withContext do
  let t ← parseThread p.cur
  let here ← atStop t

  if let some n := s.cfg.targetSteps? then
    let N := (p.steps?.map (·.2)).getD 0
    if N == n then return #[← finish s name goal p none]
    if N > n then
      let pos := match here with | some (f, b) => s!"{f} block {b}" | none => "a block"
      throwError "run_steps: the goal's count {n} falls inside a block: the run reaches {N} \
        steps at {pos}"
  if p.blocks > 0 then
    if let some h := here then
      if s.cfg.stops.contains h then return #[← finish s name goal p none]
      if s.cfg.targetSteps?.isNone && s.cfg.target? == some h then
        return #[← finish s name goal p none]
    if ← atSymbolicStop s t then return #[← finish s name goal p none]
  if p.blocks ≥ s.cfg.maxBlocks then

    unless s.cfg.explicitBlocks ||
        (s.cfg.stops.isEmpty && s.cfg.symbolicStops.isEmpty && s.cfg.target?.isNone &&
          s.cfg.targetSteps?.isNone) do
      let pos := match here with | some (f, b) => s!"{f} block {b}" | none => "a block"
      throwError "run_steps: the default limit of {s.cfg.maxBlocks} blocks reached at {pos}, \
        before the run's end: pass `blocks N` to raise it"
    return #[← finish s name goal p none]
  if p.blocks > 0 && t.body.getAppFn.isFVar then

    checkEnd s p here m!"the block{indentExpr t.body}\nis not a generated block"
    return #[← finish s name goal p none]
  let sinceSplit? ← match p.sinceSplit?, here with
    | some seen, some h =>
      if seen.contains h then
        throwError "run_steps: block {h} entered again after a split on an undecided condition: \
          a loop over a symbolic count. State its iterations (an induction), or pass `nosplit`."
      pure (some (h :: seen))
    | seen, _ => pure seen
  let p := { p with sinceSplit? }
  let hF ← findFunc s.img t.fn s.funcs
  let F ← funcOf hF
  let append (step : Expr) (n : Nat) : MetaM (Expr × Nat) := do
    match p.steps? with
    | none => pure (step, n)
    | some (acc, N) =>
      let hq ← mkExpectedTypeHint (← mkEqRefl (mkNatLit (N + n)))
        (← mkEq (← mkAdd (mkNatLit N) (mkNatLit n)) (mkNatLit (N + n)))
      pure (← mkAppM ``stepsN_append #[acc, step, hq], N + n)
  if let some (u, step, n) ← stepOverVariable s t hF F sides then
    return ← runFrom s name goal
      { p with cur := u, steps? := some (← append step n), blocks := p.blocks + 1 } sides
  let hR ← evalEquation s.img t
  let some (_, _, R) := (← inferType hR).eq? | throwError "run_steps: bad step equation"
  let e0 ← mkTransfer s t R
  let rec continueWith (s : Setup) (goal : MVarId) (p : Progress) (r : Leaf) :
      RunM (Array MVarId) := do
    match r with
    | .next u pTr =>
      let (step, n) ← blockSteps s t F hF hR pTr u
      let steps ← append step n
      runFrom s name goal { p with cur := u, steps? := some steps, blocks := p.blocks + 1 } sides
    | .stop L pTr why =>
      checkEnd s p here why
      let last ← blockStepEq s t hF hR pTr
      trace[LinuxUserProofs.runSteps] "stop at {L}"
      return #[← finish s name goal p (some last)]
    | .branch d o pb =>
      unless s.cfg.split do
        let c := match d with | .no c' _ => c' | .yes .. => mkConst ``True
        checkEnd s p here m!"the condition{indentExpr c}\nis undecided (`nosplit`)"
        return #[← finish s name goal p none]
      let .no c' pc := d | throwError "run_steps: a decided branch"

      let (pos, neg) ← goal.byCases c' (hName := `branch)
      let mut out := #[]
      for (sub, isPos) in [(pos, true), (neg, false)] do
        let gs ← sub.mvarId.withContext do
          let h' := mkFVar sub.fvarId
          let s' ← s.withFact h'
          let (step, nextR) ← match_expr o with
            | ite _ c inst A B => do
              let hc ← Decided.back pc isPos h'
              let st ← mkAppOptM (if isPos then ``transfer_ite_pos else ``transfer_ite_neg)
                #[s.img, t.fn, t.label, t.stack, c, inst, hc, A, B]
              pure (st, if isPos then A else B)
            | cond _ test A B => do
              let hc ← Decided.back pc isPos h'
              let st ← mkAppOptM (if isPos then ``condTransferTrue else ``condTransferFalse)
                #[s.img, t.fn, t.label, t.stack, test, A, B, hc]
              pure (st, if isPos then A else B)
            | _ => throwError "run_steps: not an `if` or `bif`{indentExpr o}"
          let r ← walk s' t nextR (← mkEqTrans pb step) sides
          continueWith s' sub.mvarId { p with sinceSplit? := some (p.sinceSplit?.getD (here.toList)) } r
        out := out ++ gs
      return out
  continueWith s goal p (← walk s t R (← mkEqRefl e0) sides)





syntax (name := runBlocks) "run_blocks " ident " in " term:max " from " term:max
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")?
  (&" funcs " "[" term,* "]")?
  (&" until " "[" term,* "]")?
  (&" blocks " num)?
  (&" nosplit")?
  (&" discharging " "(" tacticSeq ")")? : tactic


def stopOf (e : Expr) : MetaM ((String × Nat) ⊕ (Expr × Expr)) := do
  let e ← instantiateMVars e
  let_expr Prod.mk _ _ f b ← e | throwError "run_steps: a stop is `(f, b)`{indentExpr e}"
  if let some f ← stringLit? f then
    if let some b ← (evalNat b).run then return .inl (f, b)
  if e.hasExprMVar then throwError "run_steps: a stop is of known terms{indentExpr e}"
  return .inr (f, b)



partial def expandFact (pre : Name) (h : Expr) : MetaM (Array Expr) := do
  let ty ← instantiateMVars (← inferType h)
  match ty with
  | .forallE _ α b _ =>
    if b.hasLooseBVar 0 then
      let list? ← forallTelescope ty fun xs _ => do
        for x in xs[1:] do
          let xt ← instantiateMVars (← inferType x)
          let_expr Membership.mem _ _ _ coll elem ← xt | continue
          if elem == xs[0]! && !coll.hasFVar then return some coll
        return none
      let some coll := list? | return #[h]
      let some elems ← listElems coll | return #[h]
      let mut out := #[]
      for e in elems do
        out := out ++ (← expandFact pre (mkApp h e))
      return out
    else
      if α.hasFVar || α.hasMVar then return #[h]
      let some inst ← (synthInstance? (mkApp (mkConst ``Decidable) α)) | return #[h]
      let some (true, p) ← decideClosed? pre α inst | return #[h]
      expandFact pre (mkApp h p)
  | _ =>
    let mut out := #[h]
    if ty.isAppOf ``Readable || ty.isAppOf ``Writable then
      if let some (a, b) := (← whnfD ty).and? then
        let h' ← mkExpectedTypeHint h (mkAnd a b)
        out := out.push (mkApp3 (mkConst ``And.left) a b h')

        if ty.isAppOf ``Writable then
          if let some (c, d) := b.and? then
            out := out.push (mkApp3 (mkConst ``And.left) c d (mkApp3 (mkConst ``And.right) a b h'))
    if ty.isAppOfArity ``AbiShape 2 then
      for i in [0:16] do
        let w ← mkAppM ``width_of_abiShape #[h, mkNatLit i, ← mkDecideProof
          (← mkLt (mkNatLit i) (mkNatLit 16))]
        out := out.push w
    return out



def mkSetup (img : Expr) (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (fs us : Array Term) (k : Option (TSyntax `num)) (nosplit : Bool)
    (tac : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) (target? : Option (String × Nat))
    (targetSteps? : Option Nat := none) (symbolicTarget? : Option (Expr × Expr) := none) :
    TacticM Setup := do
  let funcs ← fs.mapM fun f => elabTerm f none
  let mut stops := #[]
  let mut symbolicStops := symbolicTarget?.toArray
  for u in us do
    match ← stopOf (← Term.withSynthesize <| elabTerm u none) with
    | .inl u => stops := stops.push u
    | .inr u => symbolicStops := symbolicStops.push u
  let declPrefix := (← Term.getDeclName?).getD `runSteps
  let mut keep : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  let mut facts : Array Term := #[]
  for l in ls do
    match l with
    | `(Lean.Parser.Tactic.simpLemma| $t:term) =>
      let isConst ← match t with
        | `($id:ident) => do
          if (← getLCtx).findFromUserName? id.getId |>.isSome then pure false
          else pure ((← Term.resolveId? id (withInfo := true)).isSome)
        | _ => pure false
      if isConst then keep := keep.push l else facts := facts.push t
    | _ => keep := keep.push l
  let stx ← `(tactic| simp only [↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceDiv,
    Nat.reduceLeDiff, Nat.reduceEqDiff, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceToNat,
    BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.reduceAdd, BitVec.reduceSub,
    BitVec.reduceNeg, BitVec.reduceMul, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceNot, BitVec.xor_self, BitVec.and_self, BitVec.or_self, BitVec.add_zero,
    Frame.accepts_some_some, Frame.accepts_none, decide_eq_true_eq, decide_eq_false_iff_not,
    Lift.Value.mk.injEq, Lift.Value.get_mk, Lift.Value.truth_ofBool, and_true, true_and,
    Lift.Reg.xmm.injEq,
    Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_eq_true,
    Bool.true_eq_false, not_true_eq_false, not_false_eq_true,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, or_true, true_or, false_or,
    LinuxUserProofs.Readable.memStore_iff, LinuxUserProofs.Writable.memStore_iff,
    LinuxUserProofs.Apart.memStore_iff, LinuxUserProofs.Accessible.memStore_iff,
    LinuxUserProofs.memLoad_memStore_apart_kernel, LinuxUserProofs.memLoad_memStore_kernel_of_accessible,
    heq_eq_eq, Nat.reduceMod,
    LinuxUserProofs.space_memStore, LinuxUserProofs.VM.RunSteps.Value.mk_get_of_width,
    reducePlacementPc, reduceBitVecOfNat, reduceVectorLitGet, foldOffsets, foldSubOffsets,
    $keep,*])
  let { ctx, simprocs, .. } ← Term.withSynthesize <| mkSimpContext stx (eraseLocal := false)
  let ctx ← Simp.mkContext
    { ctx.config with maxSteps := 10000000, bitVecOfNat := false, maxDischargeDepth := 4 }
    ctx.simpTheorems ctx.congrTheorems
  let mut ctx := ctx
  let base := ctx
  for t in facts do
    let h ← Term.withSynthesize <| elabTerm t none
    for h in ← expandFact declPrefix (← instantiateMVars h) do
      let ty ← normBitVecLits (← instantiateMVars (← inferType h))
      let h ← mkExpectedTypeHint h ty
      let (r, _) ← Lean.Meta.simp ty base simprocs
      trace[LinuxUserProofs.runSteps] "fact {ty} ↦ {r.expr}"
      if r.expr.isTrue then continue
      let h' ← match r.proof? with
        | some p => mkEqMP p h
        | none => pure h
      ctx := ctx.setSimpTheorems (← ctx.simpTheorems.addTheorem
        (.stx (← mkFreshUserName `fact) t) h' (config := ctx.indexConfig))
  let cfg : Config := {
    stops, symbolicStops, split := !nosplit, target?, targetSteps?,
    maxBlocks := k.map (·.getNat) |>.getD 64, explicitBlocks := k.isSome }
  let simpDisch? ← tac.mapM fun tac => do


    let (_, user) ← tacticToDischarge (← `(tacticSeq| first | ($tac) | fail "discharger failed"))

    let cache ← IO.mkRef ({} : Std.HashMap (Expr × UInt64) (Option Expr))
    pure (fun e => do
      if let some p ← Simp.dischargeDefault? e then return some p
      let e ← instantiateMVars e
      let ctxKey := (← getLCtx).foldl (init := (7 : UInt64)) fun h d => mixHash h (hash d.fvarId)
      if let some r := (← cache.get)[(e, ctxKey)]? then return r
      let r ← unlessLogsError (user e)
      cache.modify (·.insert (e, ctxKey) r)
      return r : Simp.Discharge)
  return { img, ctx, simprocs, funcs, disch? := tac, simpDisch?, cfg, declPrefix }


def runMain (s : Setup) (h : Name) (t : Expr) : TacticM (List MVarId × List MVarId) := do
  let sides ← IO.mkRef #[]
  let (goals, _) ← (runFrom s h (← getMainGoal) { start := t, cur := t } sides).run {}
  return (goals.toList, (← sides.get).toList)

elab_rules : tactic
  | `(tactic| run_blocks $h:ident in $img:term from $t:term $[using [$ls,*]]? $[funcs [$fs,*]]?
      $[until [$us,*]]? $[blocks $k]? $[nosplit%$ns]? $[discharging ($tac)]?) => withMainContext do
    let img ← elabTerm img (some (mkApp (mkConst ``Image) (mkConst ``KernelData)))
    let t ← elabTerm t (some (mkApp (mkConst ``Thread) (mkConst ``KernelData)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let img ← instantiateMVars img
    let t ← instantiateMVars t
    let s ← mkSetup img (ls.map (·.getElems) |>.getD #[]) (fs.map (·.getElems) |>.getD #[])
      (us.map (·.getElems) |>.getD #[]) k ns.isSome tac none
    let (goals, sides) ← runMain s h.getId t
    replaceMainGoal (goals ++ sides)


partial def findSteps (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let e ← whnfR (← instantiateMVars e)
  match_expr e with
  | StepsN img n t u => return some (img, n, t, u)
  | Exists _ p =>
    let .lam n ty body bi := p | return none
    withLocalDecl n bi ty fun x => findSteps (body.instantiate1 x)
  | And a _ => findSteps a
  | _ => return none



partial def splitGoal (g : MVarId) (ws : IO.Ref (Array MVarId)) : MetaM (List MVarId) :=
    g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  match_expr ty with
  | Exists α p =>
    let w ← mkFreshExprMVar α
    ws.modify (·.push w.mvarId!)
    let body ← mkFreshExprSyntheticOpaqueMVar (p.beta #[w]) (← g.getTag)
    g.assign (← mkAppOptM ``Exists.intro #[α, p, w, body])
    splitGoal body.mvarId! ws
  | And a b =>
    let ga ← mkFreshExprSyntheticOpaqueMVar a
    let gb ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (← mkAppM ``And.intro #[ga, gb])
    return ga.mvarId! :: (← splitGoal gb.mvarId! ws)
  | _ => return [g]


syntax (name := runSteps) "run_steps"
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")?
  (&" funcs " "[" term,* "]")?
  (&" until " "[" term,* "]")?
  (&" blocks " num)?
  (&" nosplit")?
  (&" discharging " "(" tacticSeq ")")?
  (&" closing " "(" tacticSeq ")")? : tactic




def closeConjunct (g : MVarId) (tac : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) :
    TacticM (List MVarId) := do
  let attempt (t : TSyntax `tactic) : TacticM Bool := do
    let saved ← saveState
    let closed ← unlessLogsError do
      try
        let gs ← Tactic.run g (Term.withoutErrToSorry <| withoutRecover <| evalTactic t)
        return if gs.isEmpty then some () else none
      catch _ => return none
    if closed.isNone then saved.restore
    return closed.isSome
  if ← attempt (← `(tactic| with_reducible_and_instances rfl)) then return []
  if ← attempt (← `(tactic| program_keep)) then return []

  if ← attempt (← `(tactic| simp only [LinuxUserProofs.VM.RunSteps.reduceVectorLitGet,
      X86Proofs.Lift.Value.get_mk])) then return []
  if let some tac := tac then
    if ← attempt (← `(tactic| ($tac))) then return []
  return [g]

elab_rules : tactic
  | `(tactic| run_steps $[using [$ls,*]]? $[funcs [$fs,*]]? $[until [$us,*]]? $[blocks $k]?
      $[nosplit%$ns]? $[discharging ($tac)]? $[closing ($fin)]?) => withMainContext do
    let some (img, n, t, e) ← findSteps (← getMainTarget)
      | throwError "run_steps: the goal states no `StepsN img n t u`"
    let target? ← try
        let u ← parseThread e
        let some f ← stringLit? u.fn | pure none
        let some b ← (evalNat (← whnfD u.label)).run | pure none
        pure (some (f, b))
      catch _ => pure none
    let targetSteps? ← try (evalNat (← instantiateMVars n)).run catch _ => pure none

    let symbolicTarget? ← if target?.isSome || targetSteps?.isSome then pure none else try
        let u ← parseThread e
        let lctx ← getLCtx
        let known (x : Expr) := !x.hasExprMVar && !x.hasAnyFVar (!lctx.contains ·)
        if known u.fn && known u.label then pure (some (u.fn, u.label)) else pure none
      catch _ => pure none
    let s ← mkSetup img (ls.map (·.getElems) |>.getD #[]) (fs.map (·.getElems) |>.getD #[])
      (us.map (·.getElems) |>.getD #[]) k ns.isSome tac target? targetSteps? symbolicTarget?
    let (goals, sides) ← runMain s `h_run t
    let mut left := []
    for g in goals do
      let left' ← g.withContext do
        let some h := (← getLCtx).findFromUserName? `h_run | throwError "run_steps: lost the run"
        let hTy ← instantiateMVars h.type
        let ws ← IO.mkRef #[]
        match ← splitGoal g ws with
        | [] => return []
        | steps :: rest =>
          let want ← instantiateMVars (← steps.getType)
          unless ← isDefEq want hTy do
            throwError "run_steps: the run gives{indentExpr hTy}\nbut the goal states{indentExpr want}"


          steps.assign (← mkExpectedTypeHint h.toExpr (← instantiateMVars want))
          let mut out := []
          for r in rest do
            out := out ++ (← closeConjunct r fin)

          for w in ← ws.get do
            unless ← w.isAssigned do out := out ++ [w]
          return out
      left := left ++ left'
    replaceMainGoal (left ++ sides)

end LinuxUserProofs.VM.RunSteps
