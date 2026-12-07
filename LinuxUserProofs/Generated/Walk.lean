import LinuxUserProofs.Generated.Manual
import LinuxUserProofs.Generated.Hooks
import LinuxUserProofs.Generated.FrameRules
import LinuxUserProofs.Generated.XFrameRules
import Lean















namespace LinuxUserProofs.Generated.Walk


open Lean Meta Elab Command
open LinuxUserProofs.Generated


initialize frameRef : IO.Ref (Option (Name × Name)) ← IO.mkRef none

def frameName (c : Name) : Name :=
  c.replacePrefix `LinuxUserProofs.Generated `LinuxUserProofs.Generated.Frame


def xframeMarker : Name := `xframe

def xframeName (c : Name) : Name :=
  c.replacePrefix `LinuxUserProofs.Generated `LinuxUserProofs.Generated.XFrame




structure FL where
  nip : Bool
  cr2 : Bool
  user : Bool
  deriving BEq, Inhabited, Repr

def FL.none : FL := ⟨false, false, false⟩

def FL.union (a b : FL) : FL := ⟨a.nip || b.nip, a.cr2 || b.cr2, a.user || b.user⟩

def FL.seq (a b : FL) : FL := ⟨a.nip || b.nip, a.cr2 || b.cr2, a.user || b.user⟩

def FL.join (a b : FL) : FL := ⟨a.nip && b.nip, a.cr2 && b.cr2, a.user || b.user⟩
def FL.tryJoin (a b : FL) : FL := ⟨a.nip && b.nip, a.cr2 && b.cr2, true⟩
def FL.loop (t : FL) : FL := ⟨false, false, t.user⟩
def FL.top : FL := ⟨true, true, false⟩

def boolE (b : Bool) : Expr := if b then mkConst ``Bool.true else mkConst ``Bool.false
def FL.toExpr (f : FL) : Expr := mkApp3 (mkConst ``Flags.mk) (boolE f.nip) (boolE f.cr2) (boolE f.user)

def trueRefl : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)


def bindReq (r1 r2 t1 : FL) : Except String FL := do
  if r2.user && t1.user then throw "user mode is needed after a computation that may change CPL"
  return r1.union ⟨r2.nip && !t1.nip, r2.cr2 && !t1.cr2, r2.user⟩



structure MInfo where
  isPartial : Bool
  eps : Expr
  sig : Expr
  alpha : Expr

  frame : Bool := false

  xf : Bool := false

def stateArg? (S : Expr) : Option Expr :=
  if S.isAppOfArity ``X86.State 1 then some S.appArg! else none

def errArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``X86.Runtime.Error 1 then some e.appArg! else none

partial def monadInfoCore? (ty : Expr) : MetaM (Option MInfo) := do
  let ty := (← instantiateMVars ty).consumeMData

  let direct (p : Bool) (args : Array Expr) : MetaM (Option MInfo) := do
    let some σ := stateArg? args[1]! <|> stateArg? (← whnfR args[1]!) | return none
    return some ⟨p, args[0]!, σ, args[2]!, false, false⟩
  if ty.isAppOfArity ``X86.Runtime.SpecM 3 then return ← direct false ty.getAppArgs
  if ty.isAppOfArity ``X86.Runtime.PartialSpecM 3 then return ← direct true ty.getAppArgs
  if ty.isAppOfArity ``LinuxUserProofs.Generated.M 3 then
    let a := ty.getAppArgs
    return some ⟨false, a[0]!, a[1]!, a[2]!, false, false⟩
  if ty.isAppOfArity ``LinuxUserProofs.Generated.PM 3 then
    let a := ty.getAppArgs
    return some ⟨true, a[0]!, a[1]!, a[2]!, false, false⟩
  if ty.isAppOfArity ``ExceptT 3 then
    let a := ty.getAppArgs
    let some ε := errArg? a[0]! | return none
    let m := a[1]!
    if m.isAppOfArity ``StateT 2 then
      let some σ := stateArg? (m.getArg! 0) | return none
      let inner := m.getArg! 1
      if inner.isConstOf ``Id then return some ⟨false, ε, σ, a[2]!, false, false⟩
      if inner.isConstOf ``Option then return some ⟨true, ε, σ, a[2]!, false, false⟩
      return none
    if m.isAppOfArity ``StateM 1 then
      let some σ := stateArg? m.appArg! | return none
      return some ⟨false, ε, σ, a[2]!, false, false⟩
    return none
  let ty' ← whnfR ty
  if ty' == ty then return none
  monadInfoCore? ty'

def monadInfo? (ty : Expr) : MetaM (Option MInfo) := do
  let mode ← frameRef.get
  let f := mode.isSome
  let x := mode.any (·.1 == xframeMarker)
  return (← monadInfoCore? ty).map fun m => { m with frame := f, xf := x }









def appNamed (c : Name) (lvls : List Level) (args : List (Name × Expr)) : MetaM Expr := do
  let c ← do
    match ← frameRef.get with
    | some (p, _) =>
      let c' := if p == xframeMarker then xframeName c else frameName c
      if (← getEnv).contains c' then pure c' else pure c
    | none => pure c
  let info ← getConstInfo c
  let mut ty := info.type
  let mut out := #[]
  while ty.isForall do
    let .forallE n _ b _ := ty | unreachable!
    match args.lookup n with
    | some v => out := out.push v
    | none => throwError "appNamed {c}: no argument for {n}"
    ty := b
  return mkAppN (mkConst c lvls) out

def relName (p : Bool) (s : Name) (ps : Name) : Name := if p then ps else s

def relConst (mi : MInfo) : Name :=
  if mi.xf then (if mi.isPartial then ``XFrame.PRel else ``XFrame.SRel)
  else if mi.frame then (if mi.isPartial then ``Frame.PRel else ``Frame.SRel)
  else if mi.isPartial then ``PRel else ``SRel

def isRelApp (e : Expr) : Bool :=
  e.isAppOf ``SRel || e.isAppOf ``PRel || e.isAppOf ``Frame.SRel || e.isAppOf ``Frame.PRel ||
    e.isAppOf ``XFrame.SRel || e.isAppOf ``XFrame.PRel

def isPRelApp (e : Expr) : Bool :=
  e.isAppOf ``PRel || e.isAppOf ``Frame.PRel || e.isAppOf ``XFrame.PRel

def relTypeE (mi : MInfo) (E : Expr) (r t : Expr) (x : Expr) : Expr :=
  mkAppN (mkConst (relConst mi)) #[mi.sig, mi.eps, mi.alpha, E, r, t, x]

def relType (mi : MInfo) (E : Expr) (r : FL) (t : FL) (x : Expr) : Expr :=
  relTypeE mi E r.toExpr t.toExpr x

def monadType (mi : MInfo) : Expr :=
  let st := mkApp (mkConst ``X86.State) mi.sig
  mkApp3 (mkConst (if mi.isPartial then ``X86.Runtime.PartialSpecM else ``X86.Runtime.SpecM)) mi.eps st mi.alpha

def stateType (σ : Expr) : Expr := mkApp (mkConst ``X86.State) σ



structure HookHyp where
  proj : Name
  hyp : Expr

structure JP where
  proof : Expr
  r : FL
  t : FL

structure LemInfo where
  name : Name
  r : FL
  t : FL
  numParams : Nat

  hooks : Array (Nat × Array Name)
  deriving Inhabited

structure Ctx where
  E : Expr
  hooks : Std.HashMap FVarId (Array HookHyp) := {}
  jps : Std.HashMap FVarId JP := {}
  owner : Name

  facts : Array (Expr × Expr) := #[]

  subst : Bool := false

  diag : Bool := false

  extEq : Option Expr := none

  extras : Array Expr := #[]


  lazyJps : Std.HashMap FVarId Expr := {}

initialize lemmaCache : IO.Ref (Std.HashMap Name LemInfo) ← IO.mkRef {}
initialize failures : IO.Ref (Std.HashMap Name String) ← IO.mkRef {}
initialize lemmaCacheD : IO.Ref (Std.HashMap Name LemInfo) ← IO.mkRef {}

structure Res where
  r : FL
  t : FL
  pf : Expr
  deriving Inhabited

def lemmaName (c : Name) : Name := `LinuxUserProofs.Generated.Pair ++ c


def lemmaNameD (c : Name) : Name := `LinuxUserProofs.Generated.PairD ++ c


def famName (c : Name) : MetaM Name := do
  match ← frameRef.get with
  | some (_, fam) => pure (fam ++ c)
  | none => pure (lemmaName c)

def famNameD (c : Name) : MetaM Name := do
  match ← frameRef.get with
  | some (_, fam) => pure (fam.appendAfter "D" ++ c)
  | none => pure (lemmaNameD c)


def withE {α : Type} (σ : Expr) (k : Expr → MetaM α) : MetaM α := do
  match ← frameRef.get with
  | some (p, _) =>
    if p == xframeMarker then withLocalDecl `E .default (← mkArrow σ (mkSort Level.zero)) k
    else k (mkConst p)
  | none => withLocalDecl `E .default (← mkArrow σ (← mkArrow σ (mkSort Level.zero))) k


def eArgs (E : Expr) : MetaM (Array Expr) := do
  match ← frameRef.get with
  | some (p, _) => if p == xframeMarker then pure #[E] else pure #[]
  | none => pure #[E]



def readerState? (ty : Expr) : Option Expr :=
  if ty.isAppOfArity ``ReaderT 3 then stateArg? (ty.getArg! 0) else none



def hookFields (inst : Expr) : MetaM (Array (Name × Expr × Bool)) := do
  let ty ← whnfR (← inferType inst)
  let some C := ty.getAppFn.constName? | return #[]
  if C == ``X86.Accelerate then return #[]
  let env ← getEnv
  let some info := getStructureInfo? env C | return #[]
  let mut out := #[]
  for f in info.fieldNames do
    let proj := C ++ f
    unless env.contains proj do continue
    let lvls := ty.getAppFn.constLevels!
    let projE := mkAppN (mkConst proj lvls) (ty.getAppArgs.push inst)
    let pty ← inferType projE
    let kind ← forallTelescope pty fun _ res => do
      if (← monadInfo? res).isSome then return some false
      if (readerState? res.consumeMData).isSome then return some true
      return none
    if let some k := kind then out := out.push (proj, projE, k)
  return out


def hookHypTypes (E : Expr) (proj : Name) (projE : Expr) (reader : Bool) :
    MetaM (Array (Name × Expr)) := do
  let pty ← inferType projE
  if reader && (← frameRef.get).isSome then return #[]
  forallTelescope pty fun xs res => do
    if reader then
      let res := res.consumeMData
      let some σ := readerState? res | throwError "reader hook"
      let mTy := mkApp (res.getArg! 1) (res.getArg! 2)
      let call := mkAppN projE xs
      let st := stateType σ
      let unitSt := stateType (mkConst ``Unit)
      let eqT (l r : Expr) := mkApp3 (mkConst ``Eq [Level.one]) mTy l r
      let t1 ← withLocalDecl `s .default st fun s => do
        let m := mkApp3 (mkConst ``merge) σ (mkApp2 (mkConst ``norm) σ s) (mkApp2 (mkConst ``X86.State.external) σ s)
        mkForallFVars (xs.push s) (eqT (mkApp call s) (mkApp call m))
      let t2 ← withLocalDecl `p .default unitSt fun p => withLocalDecl `e1 .default σ fun e1 =>
        withLocalDecl `e2 .default σ fun e2 => do
          mkForallFVars (xs ++ #[p, e1, e2])
            (eqT (mkApp call (mkApp3 (mkConst ``merge) σ p e1)) (mkApp call (mkApp3 (mkConst ``merge) σ p e2)))
      return #[(proj ++ `_r1, t1), (proj ++ `_r2, t2)]
    let some mi ← monadInfo? res | throwError "hookHypType: not a computation {proj}"
    let x := mkAppN projE xs
    let rE := if proj == ``X86.Helpers.Handle_Vectored_Event.Semantics.call then
        mkApp2 (mkConst ``deliverReq) xs[0]! xs[1]!
      else FL.none.toExpr
    let tE := if proj == ``X86.Helpers.Unimplemented_Feature.Binding.call then
        mkApp (mkConst ``unimplSet) xs[1]!
      else FL.none.toExpr
    let ty := mkAppN (mkConst (relConst mi)) #[mi.sig, mi.eps, mi.alpha, E, rE, tE, x]
    return #[(proj, ← mkForallFVars xs ty)]



def isGetConst (n : Name) : Bool :=
  n == ``MonadState.get || n == ``MonadStateOf.get || n == ``getThe || n == ``get

def isGet (x : Expr) : Bool :=
  match x.consumeMData.getAppFn.constName? with
  | some n => isGetConst n
  | none => false

def readsField (st : Expr) (field : Name) (body : Expr) : Bool :=
  (body.find? fun e =>
    (e.isAppOfArity (``X86.State ++ field) 2 && e.appArg! == st)).isSome

def fieldIndex (field : Name) : MetaM Nat := do
  let some info := getStructureInfo? (← getEnv) ``X86.State | throwError "no State"
  let some i := info.fieldNames.findIdx? (· == field) | throwError "no field {field}"
  return i


def writesField (f : Expr) (field : Name) : MetaM Bool := do
  let i ← fieldIndex field
  lambdaTelescope f fun xs body => do
    let some s := xs[0]? | throwError "writesField: not a lambda"
    let mut b := body.consumeMData
    unless b.isAppOf ``X86.State.mk do b ← whnfR b
    unless b.isAppOf ``X86.State.mk do b ← whnfD b
    unless b.isAppOf ``X86.State.mk do throwError "update is not a structure literal: {← ppExpr body}"
    let arg := b.getArg! (i + 1)
    let copy := arg.isAppOfArity (``X86.State ++ field) 2 && arg.appArg! == s
    return !copy



def alwaysUnfold : List Name :=
  [``X86.Concurrent_Exception.setvalid, ``X86.Helpers.Handle_Vectored_Event.interpreted,
   ``X86.Helpers.Take_Interrupt, ``X86.Helpers.Unimplemented_Feature]

def isGeneratedDef (c : Name) : MetaM (Option Nat) := do
  unless (`X86).isPrefixOf c do return none
  if (← isProjectionFn c) then return none
  if alwaysUnfold.contains c then return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  forallTelescope d.type fun xs res => do
    let some mi ← monadInfo? res | return none
    unless mi.sig.isFVar && xs.contains mi.sig do return none
    return some xs.size


def evalFlags? (e : Expr) : MetaM (Option FL) := do
  let e ← whnfD e
  unless e.isAppOfArity ``Flags.mk 3 do return none
  let n ← whnfD (e.getArg! 0)
  let c ← whnfD (e.getArg! 1)
  let u ← whnfD (e.getArg! 2)
  let lit (b : Expr) := b.isConstOf ``Bool.true || b.isConstOf ``Bool.false
  unless lit n && lit c && lit u do return none
  return some ⟨n.isConstOf ``Bool.true, c.isConstOf ``Bool.true, u.isConstOf ``Bool.true⟩


partial def foMatch (p e : Expr) : MetaM Bool := do
  let p ← instantiateMVars p
  let p := p.consumeMData
  let e := e.consumeMData
  if let .mvar m := p then
    if !(← m.isAssigned) then
      m.assign e
      return true
  if p == e then return true
  match p, e with
  | .app .., .app .. =>
    let pf := p.getAppFn
    let ef := e.getAppFn
    let pa := p.getAppArgs
    let ea := e.getAppArgs
    if pa.size != ea.size then return false
    unless ← foMatch pf ef do return false
    for i in [:pa.size] do
      unless ← foMatch pa[i]! ea[i]! do return false
    return true
  | .const n ls, .const n' ls' =>
    if n != n' then return false
    if ls.length != ls'.length then return false
    for (a, b) in ls.zip ls' do
      unless ← isLevelDefEq a b do return false
    return true
  | _, _ => isDefEq p e


partial def collectSub (p : Expr → Bool) (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if p e && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collectSub p a (collectSub p f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectSub p b (collectSub p t acc)
  | .letE _ t v b _ => collectSub p b (collectSub p v (collectSub p t acc))
  | .mdata _ b | .proj _ _ b => collectSub p b acc
  | _ => acc


def findReaderCalls (ctx : Ctx) (s body : Expr) : Array (Expr × Expr × Expr) := Id.run do
  let isCall (e : Expr) : Bool :=
    e.isApp && e.appArg! == s &&
      match e.getAppFn with
      | .const c _ => e.getAppArgs.any fun a => match a with
          | .fvar fv => (ctx.hooks[fv]?.map fun hs => hs.any (·.proj == c ++ `_r1)).getD false
          | _ => false
      | _ => false
  let calls := collectSub isCall body
  let mut out : Array (Expr × Expr × Expr) := #[]
  for e in calls do
    let c := e.getAppFn.constName!
    for a in e.getAppArgs do
      if let .fvar fv := a then
        if let some hs := ctx.hooks[fv]? then
          if let some h1 := hs.find? (·.proj == c ++ `_r1) then
            if let some h2 := hs.find? (·.proj == c ++ `_r2) then
              out := out.push (e, h1.hyp, h2.hyp)
  return out


def readerOwnArgs (ctx : Ctx) (call : Expr) : Array Expr := Id.run do
  let args := call.getAppArgs.pop
  for i in [:args.size] do
    if let .fvar fv := args[i]! then
      if ctx.hooks.contains fv then return args.extract (i + 1) args.size
  return #[]

def isLiftOf (e : Expr) (c : Name) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOf ``X86.Runtime.liftTotal then
    let inner := e.appArg!.consumeMData
    if inner.isAppOf c then some inner.getAppArgs else none
  else none


def isCEVector (s e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``X86.Helpers.Concurrent_Exception_Record.vector 1 &&
    (let r := e.appArg!.consumeMData
     r.isAppOfArity ``X86.State.Concurrent_Exception 2 && r.appArg! == s)

def isCEValid (s e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``X86.Helpers.Concurrent_Exception_Record.valid 1 &&
    (let r := e.appArg!.consumeMData
     r.isAppOfArity ``X86.State.Concurrent_Exception 2 && r.appArg! == s)



mutual

partial def walk (ctx : Ctx) (mi : MInfo) (x : Expr) : MetaM Res := do
  let x := x.consumeMData
  match x with
  | .letE n ty v b _ => walkLet ctx mi n ty v b
  | .app .. => walkApp ctx mi x
  | .const .. => walkApp ctx mi x
  | .proj .. => walkApp ctx mi x
  | .fvar fv =>
    match ctx.jps[fv]? with
    | some jp => return ⟨jp.r, jp.t, jp.proof⟩
    | none =>
      if let some v := ctx.lazyJps[fv]? then return ← walk ctx mi v
      throwError "free computation {x}"
  | _ => throwError "unsupported computation node: {← ppExpr x}"

partial def walkLet (ctx : Ctx) (mi : MInfo) (n : Name) (ty v b : Expr) : MetaM Res := do
  let isComp ← forallTelescope ty fun _ res => do return (← monadInfo? res)
  withLetDecl n ty v fun fv => do
    match isComp with
    | none =>
      let res ← walk ctx mi (b.instantiate1 fv)
      return { res with pf := ← mkLetFVars #[fv] res.pf }
    | some _ =>

      let shared ← try
          some <$> lambdaTelescope v fun ys body => do
            let some bmi ← monadInfo? (← inferType body) | throwError "join point type"
            let res ← walk ctx bmi body
            let hTy ← mkForallFVars ys (relType bmi ctx.E res.r res.t (mkAppN fv ys))
            let hPf ← mkLambdaFVars ys res.pf
            return (res.r, res.t, hTy, hPf)
        catch e =>
          if mi.frame then pure none else throw e
      let some (jr, jt, hTy, hPf) := shared | do

        let ctx' := { ctx with lazyJps := ctx.lazyJps.insert fv.fvarId! v }
        let res ← walk ctx' mi (b.instantiate1 fv)
        return { res with pf := ← mkLetFVars #[fv] res.pf }
      withLetDecl (n.appendAfter "_rel") hTy hPf fun hv => do
        let ctx' := { ctx with jps := ctx.jps.insert fv.fvarId! ⟨hv, jr, jt⟩ }
        let res ← walk ctx' mi (b.instantiate1 fv)
        return { res with pf := ← mkLetFVars #[fv, hv] res.pf }

partial def walkApp (ctx : Ctx) (mi : MInfo) (x : Expr) : MetaM Res := do
  let fn := x.getAppFn
  let args := x.getAppArgs
  match fn with
  | .lam .. => walk ctx mi x.headBeta
  | .mdata _ f => walk ctx mi (mkAppN f args)
  | .fvar fv =>
    match ctx.jps[fv]? with
    | some jp => return ⟨jp.r, jp.t, mkAppN jp.proof args⟩
    | none =>
      match ctx.lazyJps[fv]? with
      | some v => walk ctx mi (v.beta args)
      | none => throwError "unknown local computation {fn}"
  | .const c lvls => walkConst ctx mi x c lvls args
  | .proj _ i s =>
    match ← unfoldProjInst? x with
    | some x' => walk ctx mi x'
    | none =>

      match ← projectCore? (← whnf s) i with
      | some f => walk ctx mi (mkAppN f args).headBeta
      | none => throwError "projection: {← ppExpr x}"
  | _ => throwError "unsupported head: {← ppExpr x}"

partial def walkConst (ctx : Ctx) (mi : MInfo) (x : Expr) (c : Name) (lvls : List Level)
    (args : Array Expr) : MetaM Res := do
  let env ← getEnv
  let E := ctx.E
  let σ := mi.sig
  let base := [(`σ, σ), (`ε, mi.eps), (`E, E)]
  if c == ``Bind.bind && args.size == 6 then
    let xa := args[4]!
    let k := args[5]!
    let α := args[2]!
    let β := args[3]!
    if isGet xa then return ← walkGet ctx mi β k
    if !mi.frame then
      if let some res ← trySetvectorValid ctx mi xa k β then return res
    else
      if let some res ← tryAlwaysFails ctx mi x xa then return res
    let mx := { mi with alpha := α }
    let rx ← walk ctx mx xa
    let k := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
    let .lam kn kt kb _ := k | unreachable!
    let (rk, kpf) ← withLocalDecl kn .default kt fun v => do
      let rk ← walk ctx { mi with alpha := β } (kb.instantiate1 v)
      return (rk, ← mkLambdaFVars #[v] rk.pf)
    let r ← match bindReq rx.r rk.r rx.t with
      | .ok r => pure r
      | .error e => throwError "bind: {e}"
    let pf ← appNamed (relName mi.isPartial ``bind_rel ``pbind_rel) []
      (base ++ [(`α, α), (`β, β), (`r1, rx.r.toExpr), (`r2, rk.r.toExpr), (`r, r.toExpr),
        (`t1, rx.t.toExpr), (`t2, rk.t.toExpr), (`x, xa), (`k, k), (`hx, rx.pf), (`hk, kpf),
        (`h1, trueRefl), (`h2, trueRefl)])
    return ⟨r, rx.t.seq rk.t, pf⟩
  if c == ``Pure.pure || c == ``MonadExcept.throw || c == ``MonadExceptOf.throw ||
      c == ``throwThe || c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift then
    return ← constLeaf ctx mi x
  if (c == ``MonadExcept.tryCatch || c == ``MonadExceptOf.tryCatch || c == ``tryCatchThe) then
    return ← walkTry ctx mi x args
  if c == ``modify && args.size == 4 then
    return ← walkModify ctx mi args[3]!
  if c == ``ite && args.size == 5 then
    let d ← whnfD (mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!)
    if d.isConstOf ``Bool.true || d.isConstOf ``Bool.false then
      let pos := d.isConstOf ``Bool.true
      let branch := if pos then args[3]! else args[4]!
      let rb ← walk ctx mi branch
      let hc := if pos then
          mkApp3 (mkConst ``of_decide_eq_true) args[1]! args[2]! trueRefl
        else
          mkApp3 (mkConst ``of_decide_eq_false) args[1]! args[2]!
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
      let name := match pos, mi.isPartial with
        | true, false => ``ite_pos_rel | false, false => ``ite_neg_rel
        | true, true => ``pite_pos_rel | false, true => ``pite_neg_rel
      let pf ← appNamed name []
        (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`hc, hc), (`r, rb.r.toExpr),
          (`t, rb.t.toExpr), (`x, args[3]!), (`y, args[4]!), (if pos then (`hx, rb.pf) else (`hy, rb.pf))])
      return ⟨rb.r, rb.t, pf⟩
    let rx ← walk ctx mi args[3]!
    let ry ← walk ctx mi args[4]!
    let (r, t, px, py) ← joinTwo E mi rx ry args[3]! args[4]!
    let pf ← appNamed (relName mi.isPartial ``ite_rel ``pite_rel) []
      (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`r, r.toExpr), (`t, t.toExpr),
        (`x, args[3]!), (`y, args[4]!), (`hx, px), (`hy, py)])
    return ⟨r, t, pf⟩
  if c == ``dite && args.size == 5 then
    let (rx, fx) ← walkUnder ctx mi args[3]!
    let (ry, fy) ← walkUnder ctx mi args[4]!
    let r := rx.r.union ry.r
    let t := rx.t.join ry.t
    let px ← weakenUnder E mi args[3]! fx rx r t
    let py ← weakenUnder E mi args[4]! fy ry r t
    let pf ← appNamed (relName mi.isPartial ``dite_rel ``pdite_rel) []
      (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`r, r.toExpr), (`t, t.toExpr),
        (`x, args[3]!), (`y, args[4]!), (`hx, px), (`hy, py)])
    return ⟨r, t, pf⟩
  if c == ``ForIn.forIn && args.size ≥ 3 then
    let xs := args[args.size - 3]!
    let init := args[args.size - 2]!
    let f := args[args.size - 1]!
    let xsTy ← whnfR (← inferType xs)
    if xsTy.isConstOf ``X86.Runtime.PartialLoop && mi.isPartial then
      let β ← inferType init
      let mb := { mi with alpha := mkApp (mkConst ``ForInStep [Level.zero]) β }
      let f ← if f.isLambda then pure f else etaExpand f
      let .lam n1 t1 b1 _ := f | throwError "loop body"

      let (res, hb) ← withLocalDecl n1 .default t1 fun _ => do
        let g := b1.instantiate1 (mkConst ``Unit.unit)
        let g ← if g.isLambda then pure g else etaExpand g
        let .lam n2 t2 b2 _ := g | throwError "loop body"
        withLocalDecl n2 .default t2 fun b => do
          let res ← walk ctx mb (b2.instantiate1 b)
          return (res, ← mkLambdaFVars #[b] res.pf)
      if res.r.user && res.t.user then throwError "loop body needs user mode and may change CPL"
      let pf ← appNamed ``ploop_rel []
        [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, E), (`r, res.r.toExpr), (`t, res.t.toExpr),
          (`init, init), (`body, f), (`hb, hb), (`hn, trueRefl)]
      return ⟨res.r, res.t.loop, pf⟩
    if xsTy.isConstOf ``Std.Legacy.Range then
      let β ← inferType init
      let mb := { mi with alpha := mkApp (mkConst ``ForInStep [Level.zero]) β }
      let f ← if f.isLambda then pure f else etaExpand f
      let .lam n1 t1 b1 _ := f | throwError "forIn body"
      let (res, hf) ← withLocalDecl n1 .default t1 fun a => do
        let g := b1.instantiate1 a
        let g ← if g.isLambda then pure g else etaExpand g
        let .lam n2 t2 b2 _ := g | throwError "forIn body"
        withLocalDecl n2 .default t2 fun b => do
          let res ← walk ctx mb (b2.instantiate1 b)
          return (res, ← mkLambdaFVars #[a, b] res.pf)
      if res.r.user && res.t.user then throwError "loop body needs user mode and may change CPL"
      let pf ← appNamed (relName mi.isPartial ``forIn_range_rel ``pforIn_range_rel) []
        [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, E), (`r, res.r.toExpr), (`t, res.t.toExpr),
          (`rg, xs), (`init, init), (`f, f), (`hf, hf), (`hn, trueRefl)]
      return ⟨res.r, res.t.loop, pf⟩
    if xsTy.isAppOfArity ``List 1 then
      let γ := xsTy.appArg!
      let β ← inferType init
      let mb := { mi with alpha := mkApp (mkConst ``ForInStep [Level.zero]) β }
      let f ← if f.isLambda then pure f else etaExpand f
      let .lam n1 t1 b1 _ := f | throwError "forIn body"
      let (res, hf) ← withLocalDecl n1 .default t1 fun a => do
        let g := b1.instantiate1 a
        let g ← if g.isLambda then pure g else etaExpand g
        let .lam n2 t2 b2 _ := g | throwError "forIn body"
        withLocalDecl n2 .default t2 fun b => do
          let res ← walk ctx mb (b2.instantiate1 b)
          return (res, ← mkLambdaFVars #[a, b] res.pf)
      if res.r.user && res.t.user then throwError "loop body needs user mode and may change CPL"
      let pf ← appNamed (relName mi.isPartial ``forIn_rel ``pforIn_rel) []
        [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, E), (`γ, γ), (`r, res.r.toExpr), (`t, res.t.toExpr),
          (`xs, xs), (`init, init), (`f, f), (`hf, hf), (`hn, trueRefl)]
      return ⟨res.r, res.t.loop, pf⟩
  if c == ``X86.Runtime.liftTotal && args.size == 4 then
    let rx ← walk ctx { mi with isPartial := false } args[3]!
    let pf ← appNamed ``liftTotal_rel []
      (base ++ [(`α, mi.alpha), (`r, rx.r.toExpr), (`t, rx.t.toExpr), (`x, args[3]!), (`hx, rx.pf)])
    return ⟨rx.r, rx.t, pf⟩
  if c == ``ExceptT.adapt && args.size == 7 then
    let some εin := errArg? args[0]! | throwError "adapt: source error type"
    let rx ← walk ctx { mi with eps := εin } args[6]!
    let pf ← appNamed (relName mi.isPartial ``adapt_rel ``padapt_rel) []
      [(`σ, σ), (`ε, εin), (`ε', mi.eps), (`E, E), (`α, mi.alpha), (`r, rx.r.toExpr),
        (`t, rx.t.toExpr), (`x, args[6]!), (`f, args[5]!), (`hx, rx.pf)]
    return ⟨rx.r, rx.t, pf⟩
  if c == ``X86.accelerated && args.size ≥ 3 then

    let f := args[1]!
    let inst := args[2]!
    let rest := args.extract 3 args.size
    let rx ← walk ctx mi (mkAppN f rest)
    let α := args[0]!
    let g ← mkFreshUserName `g
    let motive := Expr.lam g α (relType mi E rx.r rx.t (mkAppN (.bvar 0) rest)) .default
    let eq := mkApp3 (mkConst ``X86.Accelerate.fast_eq) α f inst
    let lvl ← getLevel α

    let cong := mkApp6 (mkConst ``congrArg [lvl, Level.one]) α (mkSort Level.zero)
      (mkApp3 (mkConst ``X86.Accelerate.fast) α f inst) f motive eq
    let pf := mkApp4 (mkConst ``Eq.mpr [Level.zero]) (relType mi E rx.r rx.t x)
      (relType mi E rx.r rx.t (mkAppN f rest)) cong rx.pf
    return ⟨rx.r, rx.t, pf⟩
  if c == ``Eq.ndrec && args.size == 6 then
    let rx ← walk ctx mi args[3]!
    let pf ← appNamed (relName mi.isPartial ``ndrec_rel ``pndrec_rel) [lvls.head!]
      (base ++ [(`α, mi.alpha), (`γ, args[0]!), (`u, args[1]!), (`v, args[4]!), (`h, args[5]!),
        (`r, rx.r.toExpr), (`t, rx.t.toExpr), (`x, args[3]!), (`hx, rx.pf)])
    return ⟨rx.r, rx.t, pf⟩
  if isMatcherCore env c then
    if let ReduceMatcherResult.reduced e ← Meta.reduceMatcher? x then
      return ← walk ctx mi e.headBeta
    return ← walkMatcher ctx mi x
  if isCasesOnRecursor env c then
    let x' ← whnfCore x
    if x' != x && !(x'.getAppFn.constName?.map (isCasesOnRecursor env)).getD false then
      return ← walk ctx mi x'
    return ← walkCasesOn ctx mi x

  for i in [:args.size] do
    if let .fvar fv := args[i]! then
      if let some hs := ctx.hooks[fv]? then
        if let some h := hs.find? (·.proj == c) then
          return ← useHook ctx mi x h (args.extract (i + 1) args.size)

  for h in ctx.extras do
    if let some res ← tryExtra ctx mi x h then return res

  if alwaysUnfold.contains c then
    match ← unfoldDefinition? x with
    | some x' => return ← walk ctx mi x'.headBeta
    | none => throwError "cannot unfold {c}"

  if let some n ← isGeneratedDef c then
    if args.size == n && !(ctx.owner == `hook && (`X86.Machine).isPrefixOf c) then
      return ← callLemma ctx mi x c lvls args

  match ← unfoldDefinition? x with
  | some x' => walk ctx mi x'.headBeta
  | none => throwError "cannot walk {c}: {← ppExpr x}"

partial def walkUnder (ctx : Ctx) (mi : MInfo) (f : Expr) : MetaM (Res × Expr) := do
  match f with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun v => do
      let res ← walk ctx mi (b.instantiate1 v)
      return (res, ← mkLambdaFVars #[v] res.pf)
  | _ => throwError "expected a branch function"

partial def weakenTo (E : Expr) (mi : MInfo) (res : Res) (x : Expr) (r : FL) (t : FL) : MetaM Expr := do
  if res.r == r && res.t == t then return res.pf
  appNamed (relName mi.isPartial ``SRel.weaken ``PRel.weaken) []
    [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, E), (`r, res.r.toExpr), (`r', r.toExpr),
      (`t, res.t.toExpr), (`t', t.toExpr), (`x, x), (`h, res.pf), (`hr, trueRefl), (`ht, trueRefl)]


partial def weakenUnder (E : Expr) (mi : MInfo) (branch f : Expr) (res : Res) (r : FL) (t : FL) :
    MetaM Expr := do
  if res.r == r && res.t == t then return f
  let .lam n ty _ bi := f | throwError "weakenUnder"
  withLocalDecl n bi ty fun v => do
    let pf ← weakenTo E mi { res with pf := f.beta #[v] } (branch.beta #[v]) r t
    mkLambdaFVars #[v] pf

partial def joinTwo (E : Expr) (mi : MInfo) (rx ry : Res) (x y : Expr) : MetaM (FL × FL × Expr × Expr) := do
  let r := rx.r.union ry.r
  let t := rx.t.join ry.t
  return (r, t, ← weakenTo E mi rx x r t, ← weakenTo E mi ry y r t)

partial def constLeaf (ctx : Ctx) (mi : MInfo) (x : Expr) : MetaM Res := do
  let st := stateType mi.sig

  let err? ← withLocalDecl `a .default st fun a => do
    let mut xa := mkApp x a
    for _ in [:64] do
      xa ← whnfCore xa
      let isPair := xa.isAppOfArity ``Prod.mk 4
      let isSomePair := xa.isAppOfArity ``Option.some 2 && xa.appArg!.isAppOfArity ``Prod.mk 4
      if isPair || isSomePair then break
      match ← unfoldDefinition? xa with
      | some e => xa := e
      | none => break
    let pr := if xa.isAppOfArity ``Option.some 2 then xa.appArg! else xa
    unless pr.isAppOfArity ``Prod.mk 4 do return none
    let r ← whnfD (pr.getArg! 2)
    unless r.isAppOfArity ``Except.error 3 && (pr.getArg! 3) == a do return none
    let e := r.appArg!
    if e.containsFVar a.fvarId! then return none
    return some e
  if let some e := err? then
    let h ← withLocalDecl `a .default st fun a => do mkLambdaFVars #[a] (← mkEqRefl (mkApp x a))
    let top : FL := FL.top
    let pf ← appNamed (relName mi.isPartial ``err_rel ``perr_rel) []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`t, top.toExpr), (`e, e), (`h, h)]
    return ⟨FL.none, top, pf⟩
  if mi.isPartial then
    let o? ← withLocalDecl `a .default st fun a => do
      let mut xa := mkApp x a
      for _ in [:64] do
        xa ← whnfCore xa
        if xa.isAppOfArity ``Option.map 4 then break
        match ← unfoldDefinition? xa with
        | some e => xa := e
        | none => break
      if xa.isAppOfArity ``Option.map 4 then
        let o := xa.appArg!
        if o.containsFVar a.fvarId! then return none
        return some o
      return none
    if let some o := o? then
      let h ← withLocalDecl `a .default st fun a => do mkLambdaFVars #[a] (← mkEqRefl (mkApp x a))
      let pf ← appNamed ``pconst_rel3 []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`o, o), (`h, h)]
      return ⟨FL.none, FL.none, pf⟩

  let h ← withLocalDecl `a .default st fun a => withLocalDecl `b .default st fun b => do
    mkLambdaFVars #[a, b] (← mkEqRefl (mkApp x a))
  let pf ← appNamed (relName mi.isPartial ``const_rel2 ``pconst_rel2) []
    [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`h, h)]
  return ⟨FL.none, FL.none, pf⟩



partial def tryAlwaysFails (ctx : Ctx) (mi : MInfo) (x xa : Expr) : MetaM (Option Res) := do
  let fn := xa.getAppFn
  let leaf := match fn.constName? with
    | some c => c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe ||
        c == ``liftM || c == ``X86.Runtime.liftTotal ||
        (`X86.Helpers).isPrefixOf c && (c.toString.splitOn "Report_").length > 1
    | none => false
  unless leaf do return none
  let st := stateType mi.sig
  withLocalDecl `a .default st fun a => do
    let r ← whnfD (mkApp x a)
    let some p ← (if mi.isPartial then
        (if r.isAppOfArity ``Option.some 2 then some <$> whnfD r.appArg! else pure none)
      else pure (some r)) | return none
    unless p.isAppOfArity ``Prod.mk 4 do return none
    let res ← whnfD (p.getArg! 2)
    unless res.isAppOfArity ``Except.error 3 do return none
    unless ← isDefEq (p.getArg! 3) a do return none
    let e := res.getArg! 2
    if e.containsFVar a.fvarId! then return none
    let h ← mkLambdaFVars #[a] (← mkEqRefl (mkApp x a))
    let pf ← appNamed (relName mi.isPartial ``err_rel ``perr_rel) []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`t, FL.top.toExpr), (`e, e),
        (`x, x), (`h, h)]
    return some ⟨FL.none, FL.top, pf⟩

partial def walkGet (ctx : Ctx) (mi : MInfo) (β : Expr) (k : Expr) : MetaM Res := do
  let σ := mi.sig
  let st := stateType σ
  let k := if k.isLambda then k else .lam `s st (mkApp k (.bvar 0)) .default
  let .lam kn _ kb _ := k | unreachable!
  let mb := { mi with alpha := β }
  withLocalDecl kn .default st fun s => do
    let body := kb.instantiate1 s
    if mi.frame then

      if ctx.subst && readsField s `CPL body then
        return ← walkGetUser ctx mi β k s body
      let fixed := if mi.xf then s else mkApp3 (mkConst ``Frame.fixC) σ ctx.E s
      let res ← walk ctx mb (kb.instantiate1 fixed).headBeta
      let hk ← mkLambdaFVars #[s] res.pf
      let pf ← appNamed (if mi.isPartial then ``pget_bind else ``get_bind) []
        [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, res.r.toExpr), (`t, res.t.toExpr),
          (`k, k), (`hk, hk)]
      return ⟨res.r, res.t, pf⟩
    if let some hEq := ctx.extEq then
      if readsField s `external body then
        let res ← walk ctx mb body
        let hk ← mkLambdaFVars #[s] res.pf
        let mty := monadType mb
        let h1 := Expr.lam `a st (mkApp2 (mkConst ``Eq.refl [Level.one]) mty (mkApp k (.bvar 0))) .default
        let pf ← appNamed (if mi.isPartial then ``pget_bind_exteq else ``get_bind_exteq) []
          [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, res.r.toExpr), (`t, res.t.toExpr), (`k, k),
            (`hEq, hEq), (`h1, h1), (`hk, hk)]
        return ⟨res.r, res.t, pf⟩
    if ctx.subst && (readsField s `CPL body || readsField s `Current_Event body) then
      return ← walkGetUser ctx mi β k s body
    if let some res ← tryCEPatterns ctx mi β s body then return res
    let readers := findReaderCalls ctx s body
    if !readers.isEmpty then
      return ← walkGetReader ctx mi β k s body readers
    let rn := readsField s `Next_IP body
    let rc := readsField s `CR2 body
    let res ← walk ctx mb body
    let r := res.r.union ⟨rn, rc, false⟩
    let pfBody ← weakenTo ctx.E mb res body r res.t
    let hk ← mkLambdaFVars #[s] pfBody
    let mty := monadType mb
    let refl (e : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) mty e
    let unitSt := stateType (mkConst ``Unit)
    let h1 := Expr.lam `a st (refl (mkApp k (.bvar 0))) .default
    let name := match rn, rc with
      | false, false => if mi.isPartial then ``pget_bind else ``get_bind
      | true, false => if mi.isPartial then ``pget_bind_nip else ``get_bind_nip
      | false, true => ``get_bind_cr2
      | true, true => ``get_bind_nc
    if mi.isPartial && rc then throwError "partial read of CR2"
    let bv64 := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let mergeE (p n c e : Expr) : Expr :=
      match rn, rc with
      | false, false => mkApp3 (mkConst ``merge) σ p e
      | true, false => mkApp4 (mkConst ``mergeN) σ p n e
      | false, true => mkApp4 (mkConst ``mergeC) σ p c e
      | true, true => mkApp5 (mkConst ``mergeNC) σ p n c e

    let h2 ← withLocalDecl `p .default unitSt fun p =>
      withLocalDecl `n .default bv64 fun n =>
      withLocalDecl `c .default bv64 fun c =>
      withLocalDecl `e1 .default σ fun e1 =>
      withLocalDecl `e2 .default σ fun e2 => do
        let lhs := mkApp k (mergeE p n c e1)
        let vars := #[p] ++ (if rn then #[n] else #[]) ++ (if rc then #[c] else #[]) ++ #[e1, e2]
        mkLambdaFVars vars (refl lhs)
    let extra := match rn, rc with
      | false, false => []
      | true, false => [(`hr, trueRefl)]
      | false, true => [(`hr, trueRefl)]
      | true, true => [(`hn, trueRefl), (`hc, trueRefl)]
    let pf ← appNamed name []
      ([(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, r.toExpr), (`t, res.t.toExpr), (`k, k),
        (`h1, h1), (`h2, h2), (`hk, hk)] ++ extra)
    return ⟨r, res.t, pf⟩


partial def tryExtra (ctx : Ctx) (mi : MInfo) (x h : Expr) : MetaM (Option Res) := do
  let ty ← inferType h
  let (mvs, _, concl) ← forallMetaTelescope ty
  unless isRelApp concl do return none
  if isPRelApp concl != mi.isPartial then return none
  let y := concl.appArg!
  unless y.getAppFn == x.getAppFn do return none
  let saved ← getMCtx
  unless ← foMatch y x do

    setMCtx saved
    unless ← isDefEq y x do
      setMCtx saved
      return none
  for mv in mvs do
    unless ← mv.mvarId!.isAssigned do return none
  let some r ← evalFlags? (← instantiateMVars (concl.getArg! 4)) | return none
  let some t ← evalFlags? (← instantiateMVars (concl.getArg! 5)) | return none
  let _ := ctx
  return some ⟨r, t, ← instantiateMVars (mkAppN h mvs)⟩


partial def walkGetUser (ctx : Ctx) (mi : MInfo) (β k s body : Expr) : MetaM Res := do
  let σ := mi.sig
  let st := stateType σ
  let int := mkConst ``Int
  let evTy := mkConst ``X86.Helpers.Asynchronous_Event_Type
  let noEv := mkConst ``X86.Helpers.Asynchronous_Event_Type.No_Event
  let three := toExpr (3 : Int)
  let isProj (fld : Name) (e : Expr) := e.isAppOfArity (``X86.State ++ fld) 2 && e.appArg! == s

  let K ← withLocalDecl `c .default int fun c => withLocalDecl `e .default evTy fun e => do
    let b := body.replace fun x =>
      if isProj `CPL x then some c else if isProj `Current_Event x then some e else none
    mkLambdaFVars #[s, c, e] b
  let k' ← withLocalDecl `s .default st fun s' => mkLambdaFVars #[s'] (K.beta #[s', three, noEv])
  let mty := monadType { mi with alpha := β }
  let hk ← withLocalDecl `a .default st fun a => do
    let cplA := mkApp2 (mkConst ``X86.State.CPL) σ a
    let evA := mkApp2 (mkConst ``X86.State.Current_Event) σ a
    let h1Ty := mkApp3 (mkConst ``Eq [Level.one]) int cplA three
    let h2Ty := mkApp3 (mkConst ``Eq [Level.one]) evTy evA noEv
    withLocalDecl `h1 .default h1Ty fun h1 => withLocalDecl `h2 .default h2Ty fun h2 => do
      let f1 ← withLocalDecl `x .default int fun x => mkLambdaFVars #[x] (K.beta #[a, x, evA])
      let f2 ← withLocalDecl `x .default evTy fun x => mkLambdaFVars #[x] (K.beta #[a, three, x])
      let c1 := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) int mty cplA three f1 h1
      let c2 := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) evTy mty evA noEv f2 h2
      let tr := mkApp6 (mkConst ``Eq.trans [Level.one]) mty (K.beta #[a, cplA, evA]) (K.beta #[a, three, evA])
        (K.beta #[a, three, noEv]) c1 c2
      mkLambdaFVars #[a, h1, h2] tr

  let inner ← walkGet ctx mi β k'
  let r := inner.r.union ⟨false, false, true⟩
  let pin ← weakenTo ctx.E { mi with alpha := β } inner (← mkGetBind ctx.E mi β k') r inner.t
  let pf ← appNamed (if mi.isPartial then ``pget_bind_user else ``get_bind_user) []
    [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, r.toExpr), (`t, inner.t.toExpr), (`k, k), (`k', k'),
      (`hk, hk), (`hr, trueRefl), (`h, pin)]
  return ⟨r, inner.t, pf⟩


partial def mkGetBind (E : Expr) (mi : MInfo) (β k : Expr) : MetaM Expr := do
  let c := if mi.isPartial then ``pget_bind else ``get_bind
  let partial_ := mkAppN (mkConst c) #[mi.sig, mi.eps, β, E, FL.none.toExpr, FL.none.toExpr, k]
  let mut ty ← inferType partial_
  for _ in [:3] do
    ty := ty.bindingBody!
  return ty.appArg!


partial def trySetvectorValid (ctx : Ctx) (mi : MInfo) (xa k β : Expr) : MetaM (Option Res) := do
  unless mi.isPartial do return none
  let some sv := isLiftOf xa ``X86.Concurrent_Exception.setvector | return none
  let .lam _ _ kb _ := k | return none
  let kb := kb.consumeMData
  unless kb.isAppOfArity ``Bind.bind 6 do return none
  let some vl := isLiftOf (kb.getArg! 4) ``X86.Concurrent_Exception.setvalid | return none
  unless (vl.back!.consumeMData.isConstOf ``Bool.true) do return none
  if kb.hasLooseBVars then return none
  let k2 := kb.getArg! 5
  let (rk, fk) ← walkUnder ctx { mi with alpha := β } k2
  let pf ← appNamed ``psetvector_valid []
    [(`σ, mi.sig), (`β, β), (`E, ctx.E), (`r, rk.r.toExpr), (`t, rk.t.toExpr), (`v, sv.back!),
      (`k, k2), (`hk, fk)]
  return some ⟨rk.r, rk.t, pf⟩


partial def tryCEPatterns (ctx : Ctx) (mi : MInfo) (β s body : Expr) : MetaM (Option Res) := do
  unless mi.isPartial do return none
  let mb := { mi with alpha := β }

  let b0 := body.consumeMData
  if b0.isAppOfArity ``Bind.bind 6 then
    if let some dfArgs := isLiftOf (b0.getArg! 4) ``X86.Double_Fault_Contributory_Exception.assign then
      if isCEVector s dfArgs.back! then
        let k := b0.getArg! 5
        if k.containsFVar s.fvarId! then return none
        let (rk, fk) ← walkUnder ctx mb k
        let pf ← appNamed ``pget_dfassign []
          [(`σ, mi.sig), (`β, β), (`E, ctx.E), (`r, rk.r.toExpr), (`t, rk.t.toExpr), (`k, k), (`hk, fk)]
        return some ⟨rk.r, rk.t, pf⟩

  let mut b := b0
  while b.isLet do
    b := (b.letBody!.instantiate1 b.letValue!).consumeMData
  unless b.isAppOfArity ``ite 5 do return none
  let cond := b.getArg! 1
  unless cond.isAppOfArity ``Eq 3 && isCEValid s (cond.getArg! 1) do return none
  let X := (b.getArg! 3).consumeMData
  let Y := b.getArg! 4
  unless X.isAppOfArity ``Bind.bind 6 && isGet (X.getArg! 4) do return none
  let .lam n' ty' xb _ := X.getArg! 5 | return none
  let rY ← walk ctx mb Y
  let (rB, fB, B) ← withLocalDecl n' .default ty' fun s' => do
    let xb := xb.instantiate1 s'
    withLocalDecl `n .default (mkConst ``Int) fun n => do
      let body := xb.replace fun e => if isCEVector s' e then some n else none
      if body.containsFVar s'.fvarId! then throwError "guarded vector read uses the processor"
      let rB ← walk ctx mb body
      return (rB, ← mkLambdaFVars #[n] rB.pf, ← mkLambdaFVars #[n] body)
  let r := rB.r.union rY.r
  let t := rB.t.join rY.t
  let pB ← weakenUnder ctx.E mb B fB rB r t
  let pY ← weakenTo ctx.E mb rY Y r t
  let pf ← appNamed ``pget_valid_guard []
    [(`σ, mi.sig), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, r.toExpr), (`t, t.toExpr), (`B, B), (`Y, Y),
      (`hB, pB), (`hY, pY)]
  return some ⟨r, t, pf⟩


partial def walkGetReader (ctx : Ctx) (mi : MInfo) (β : Expr) (k s body : Expr)
    (readers : Array (Expr × Expr × Expr)) : MetaM Res := do
  let σ := mi.sig
  let st := stateType σ
  let mb := { mi with alpha := β }
  unless readers.size == 1 do throwError "several reader bindings after one read"
  if readsField s `Next_IP body || readsField s `CR2 body then
    throwError "reader binding with a scratch read"
  let (call, r1, r2) := readers[0]!
  let res ← walk ctx mb body
  let hk ← mkLambdaFVars #[s] res.pf
  let wTy ← inferType call

  let K ← withLocalDecl `w .default wTy fun w => do
    let body' := body.replace fun e => if e == call then some w else none
    mkLambdaFVars #[s, w] body'
  let callArgs := call.getAppArgs
  let fnArgs := callArgs.pop
  let mty := monadType mb
  let mergeE (p e : Expr) := mkApp3 (mkConst ``merge) σ p e

  let h1 ← withLocalDecl `a .default st fun a => do

    let ownArgs := readerOwnArgs ctx call
    let ownA := ownArgs.map fun e => e.replaceFVar s a
    let eq := mkAppN r1 (ownA.push a)
    let cong := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) wTy mty
      (call.replaceFVar s a)
      (mkApp (mkAppN call.getAppFn (fnArgs.map fun e => e.replaceFVar s a))
        (mergeE (mkApp2 (mkConst ``norm) σ a) (mkApp2 (mkConst ``X86.State.external) σ a)))
      (mkApp K a) eq
    mkLambdaFVars #[a] cong
  let unitSt := stateType (mkConst ``Unit)
  let h2 ← withLocalDecl `p .default unitSt fun p => withLocalDecl `e1 .default σ fun e1 =>
    withLocalDecl `e2 .default σ fun e2 => do
      let m1 := mergeE p e1
      let m2 := mergeE p e2
      let ownArgs := readerOwnArgs ctx call
      let own1 := ownArgs.map fun e => e.replaceFVar s m1
      let eq := mkAppN r2 (own1 ++ #[p, e1, e2])
      let fn1 := mkAppN call.getAppFn (fnArgs.map fun e => e.replaceFVar s m1)
      let cong := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) wTy mty
        (mkApp fn1 m1) (mkApp fn1 m2) (mkApp K m1) eq
      mkLambdaFVars #[p, e1, e2] cong
  let pf ← appNamed (if mi.isPartial then ``pget_bind else ``get_bind) []
    [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, res.r.toExpr), (`t, res.t.toExpr), (`k, k),
      (`h1, h1), (`h2, h2), (`hk, hk)]
  return ⟨res.r, res.t, pf⟩

partial def walkModify (ctx : Ctx) (mi : MInfo) (f : Expr) : MetaM Res := do
  let σ := mi.sig
  let st := stateType σ
  let f := if f.isLambda then f else .lam `s st (mkApp f (.bvar 0)) .default
  let wn ← writesField f `Next_IP
  let wc ← writesField f `CR2
  let wu ← userKill f
  let unitSt := stateType (mkConst ``Unit)
  let normE (s : Expr) := mkApp2 (mkConst ``norm) σ s
  let reflT (ty e : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
  let hu ← if wu then appNamed ``CPLMode.change [] [(`σ, σ), (`f, f)] else do
    let evTy := mkConst ``X86.Helpers.Asynchronous_Event_Type
    let noEv := mkConst ``X86.Helpers.Asynchronous_Event_Type.No_Event
    let evLit ← writesField f `Current_Event
    let h ← withLocalDecl `a .default st fun a => do
      let cplA := mkApp2 (mkConst ``X86.State.CPL) σ a
      let evA := mkApp2 (mkConst ``X86.State.Current_Event) σ a
      let h1Ty := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Int) cplA (toExpr (3 : Int))
      let h2Ty := mkApp3 (mkConst ``Eq [Level.one]) evTy evA noEv
      withLocalDecl `h1 .default h1Ty fun h1 => withLocalDecl `h2 .default h2Ty fun h2 => do
        let right := if evLit then reflT evTy noEv else h2
        let rightTy := if evLit then mkApp3 (mkConst ``Eq [Level.one]) evTy noEv noEv else h2Ty
        mkLambdaFVars #[a, h1, h2] (mkApp4 (mkConst ``And.intro) h1Ty rightTy h1 right)
    appNamed ``CPLMode.keep [] [(`σ, σ), (`f, f), (`h, h)]
  if mi.xf then

    let he := Expr.lam `a st (reflT σ (mkApp2 (mkConst ``X86.State.external) σ (.bvar 0))) .default
    let pf ← appNamed (relName mi.isPartial ``modify_rel ``pmodify_rel) []
      [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc), (`wu, boolE wu),
        (`he, he), (`hu, hu)]
    return ⟨FL.none, ⟨wn, wc, wu⟩, pf⟩
  if mi.frame then

    let cE := mkApp (mkConst ``Frame.Param.c) ctx.E
    let hctl := Expr.lam `a st (reflT unitSt cE) .default
    let pf ← appNamed (relName mi.isPartial ``modify_rel ``pmodify_rel) []
      [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc), (`wu, boolE wu),
        (`hctl, hctl), (`hu, hu)]
    return ⟨FL.none, ⟨wn, wc, wu⟩, pf⟩
  let fa (a : Expr) := mkApp f a
  let hv := Expr.lam `a st (reflT unitSt (normE (fa (.bvar 0)))) .default
  let hv2 ← withLocalDecl `p .default unitSt fun p =>
    withLocalDecl `e1 .default σ fun e1 => withLocalDecl `e2 .default σ fun e2 =>
      mkLambdaFVars #[p, e1, e2] (reflT unitSt (normE (fa (mkApp3 (mkConst ``merge) σ p e1))))
  let he := Expr.lam `a st (reflT σ (mkApp2 (mkConst ``X86.State.external) σ (.bvar 0))) .default
  let bv64 := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let mode (w : Bool) (field : Name) : MetaM Expr := do
    let g := mkApp (mkConst (``X86.State ++ field)) σ
    if w then
      let h1 := Expr.lam `a st (reflT bv64 (mkApp g (fa (.bvar 0)))) .default
      let h2 ← withLocalDecl `p .default unitSt fun p =>
        withLocalDecl `e1 .default σ fun e1 => withLocalDecl `e2 .default σ fun e2 =>
          mkLambdaFVars #[p, e1, e2] (reflT bv64 (mkApp g (fa (mkApp3 (mkConst ``merge) σ p e1))))
      appNamed ``Mode.write [] [(`σ, σ), (`f, f), (`g, g), (`h1, h1), (`h2, h2)]
    else
      let h := Expr.lam `a st (reflT bv64 (mkApp g (.bvar 0))) .default
      appNamed ``Mode.keep [] [(`σ, σ), (`f, f), (`g, g), (`h, h)]
  let hn ← mode wn `Next_IP
  let hc ← mode wc `CR2
  let hce ← ceMode σ f
  let pf ← appNamed (relName mi.isPartial ``modify_rel ``pmodify_rel) []
    [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc), (`wu, boolE wu),
      (`hv, hv), (`hv2, hv2), (`he, he), (`hn, hn), (`hc, hc), (`hce, hce), (`hu, hu)]
  return ⟨FL.none, ⟨wn, wc, wu⟩, pf⟩



partial def userKill (f : Expr) : MetaM Bool := do
  if ← writesField f `CPL then return true
  unless ← writesField f `Current_Event do return false
  let i ← fieldIndex `Current_Event
  lambdaTelescope f fun _ body => do
    let mut b := body.consumeMData
    unless b.isAppOf ``X86.State.mk do b ← whnfR b
    unless b.isAppOf ``X86.State.mk do b ← whnfD b
    let arg ← whnfR (b.getArg! (i + 1))
    return !arg.isConstOf ``X86.Helpers.Asynchronous_Event_Type.No_Event


partial def ceMode (σ f : Expr) : MetaM Expr := do
  let i ← fieldIndex `Concurrent_Exception
  let st := stateType σ
  let ceTy := mkConst ``X86.Helpers.Concurrent_Exception_Record
  let reflT (ty e : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
  let kind ← lambdaTelescope f fun xs body => do
    let s := xs[0]!
    let mut b := body.consumeMData
    unless b.isAppOf ``X86.State.mk do b ← whnfR b
    unless b.isAppOf ``X86.State.mk do b ← whnfD b
    let arg := (b.getArg! (i + 1)).consumeMData
    if arg.isAppOfArity ``X86.State.Concurrent_Exception 2 && arg.appArg! == s then return 0
    let arg ← whnfR arg
    unless arg.isAppOfArity ``X86.Helpers.Concurrent_Exception_Record.mk 2 do
      throwError "concurrent-exception update of unknown shape: {← ppExpr arg}"
    let valid := (arg.getArg! 1).consumeMData
    if isCEValid s valid then return 1
    if valid.isConstOf ``Bool.false then return 2
    throwError "update sets the concurrent exception valid: {← ppExpr arg}"
  match kind with
  | 0 =>
    let h := Expr.lam `a st (reflT ceTy (mkApp2 (mkConst ``X86.State.Concurrent_Exception) σ (.bvar 0))) .default
    appNamed ``CEMode.keep [] [(`σ, σ), (`f, f), (`h, h)]
  | 1 =>
    let vec (a : Expr) := mkApp (mkConst ``X86.Helpers.Concurrent_Exception_Record.vector)
      (mkApp2 (mkConst ``X86.State.Concurrent_Exception) σ (mkApp f a))
    let h1 := Expr.lam `a st (reflT (mkConst ``Int) (vec (.bvar 0))) .default
    let unitSt := stateType (mkConst ``Unit)
    let h2 ← withLocalDecl `p .default unitSt fun p =>
      withLocalDecl `e1 .default σ fun e1 => withLocalDecl `e2 .default σ fun e2 =>
        mkLambdaFVars #[p, e1, e2] (reflT (mkConst ``Int) (vec (mkApp3 (mkConst ``merge) σ p e1)))
    appNamed ``CEMode.vec [] [(`σ, σ), (`f, f), (`h1, h1), (`h2, h2)]
  | _ =>
    let h := Expr.lam `a st (reflT (mkConst ``Bool) (mkConst ``Bool.false)) .default
    appNamed ``CEMode.invalid [] [(`σ, σ), (`f, f), (`h, h)]

partial def walkTry (ctx : Ctx) (mi : MInfo) (x : Expr) (args : Array Expr) : MetaM Res := do
  let body := args[args.size - 2]!
  let handler := args[args.size - 1]!
  let rx ← walk ctx mi body
  let (rh, fh) ← walkUnder ctx mi handler
  if rh.r.user then throwError "a handler needs user mode"
  let r := rx.r.union rh.r
  let px ← weakenTo ctx.E mi rx body r rx.t
  let pf ← appNamed (relName mi.isPartial ``tryCatch_rel ``ptryCatch_rel) []
    [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`r1, r.toExpr), (`r2, rh.r.toExpr),
      (`t1, rx.t.toExpr), (`t2, rh.t.toExpr), (`x, body), (`h, handler), (`hx, px), (`hh, fh),
      (`h1, trueRefl)]
  let _ := x
  return ⟨r, rx.t.tryJoin rh.t, pf⟩

partial def useHook (ctx : Ctx) (mi : MInfo) (x : Expr) (h : HookHyp) (rest : Array Expr) :
    MetaM Res := do
  let pf := mkAppN h.hyp rest
  if h.proj == ``X86.Helpers.Handle_Vectored_Event.Semantics.call then
    let req ← whnfD (mkApp2 (mkConst ``deliverReq) rest[0]! rest[1]!)
    let cr2 ← whnfD (req.getArg! 1)
    if cr2.isConstOf ``Bool.false then
      return ⟨FL.none, FL.none, pf⟩
    if let some (_, h) := ctx.facts.find? (·.1 == rest[1]!) then
      let w ← appNamed ``SRel.weaken []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E),
          (`r, mkApp2 (mkConst ``deliverReq) rest[0]! rest[1]!), (`r', FL.none.toExpr),
          (`t, FL.none.toExpr), (`t', FL.none.toExpr), (`x, x), (`h, pf),
          (`hr, mkApp3 (mkConst ``deliverReq_leb_ne) rest[0]! rest[1]! h), (`ht, trueRefl)]
      return ⟨FL.none, FL.none, w⟩

    let r : FL := ⟨false, true, false⟩
    let w ← appNamed ``SRel.weaken []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E),
        (`r, mkApp2 (mkConst ``deliverReq) rest[0]! rest[1]!), (`r', r.toExpr),
        (`t, FL.none.toExpr), (`t', FL.none.toExpr), (`x, x), (`h, pf),
        (`hr, mkApp (mkConst ``Flags.leb_cr2) (req.getArg! 1)), (`ht, trueRefl)]
    return ⟨r, FL.none, w⟩
  if h.proj == ``X86.Helpers.Unimplemented_Feature.Binding.call then
    let some t ← evalFlags? (mkApp (mkConst ``unimplSet) rest[1]!) |
      return ⟨FL.none, FL.none, ← appNamed ``SRel.weaken []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`r, FL.none.toExpr), (`r', FL.none.toExpr),
          (`t, mkApp (mkConst ``unimplSet) rest[1]!), (`t', FL.none.toExpr), (`x, x), (`h, pf),
          (`hr, trueRefl), (`ht, mkApp (mkConst ``Flags.leb_none) (mkApp (mkConst ``unimplSet) rest[1]!))]⟩
    return ⟨FL.none, t, pf⟩
  return ⟨FL.none, FL.none, pf⟩

partial def callLemma (ctx : Ctx) (mi : MInfo) (x : Expr) (c : Name) (lvls : List Level)
    (args : Array Expr) : MetaM Res := do
  let info ← if ctx.diag then ensureLemmaD c else ensureLemma c
  let mut hyps := #[]
  for (i, projs) in info.hooks do
    let arg := args[i]!
    let .fvar fv := arg | throwError "{c}: instance argument {i} is not a hypothesis-carrying instance: {← ppExpr arg}"
    let some hs := ctx.hooks[fv]? | throwError "{c}: no hooks for instance {← ppExpr arg}"
    for p in projs do
      let some h := hs.find? (·.proj == p) | throwError "{c}: missing hook {p}"
      hyps := hyps.push h.hyp
  let pf := mkAppN (mkConst info.name lvls) (args ++ (← eArgs ctx.E) ++ hyps)
  let _ := x
  let _ := mi
  return ⟨info.r, info.t, pf⟩

partial def walkMatcher (ctx : Ctx) (mi : MInfo) (x : Expr) : MetaM Res := do
  let some app ← matchMatcherApp? x | throwError "not a matcher app"
  unless app.remaining.isEmpty do throwError "matcher with extra arguments"
  if app.toMatcherInfo.overlaps.isEmpty && app.discrInfos.all (·.hName?.isNone) then
    return ← walkCasesOn ctx mi x
  let eqns ← tryCatchRuntimeEx (Match.getEquationsFor app.matcherName) fun e => do
    throwError "matcher equations for {app.matcherName}: {e.toMessageData}"
  let rM ← mkFreshExprMVar (mkConst ``Flags)
  let tM ← mkFreshExprMVar (mkConst ``Flags)

  let motiveTy ← inferType app.motive
  let motive' ← forallTelescope motiveTy fun ds _ => do
    let inner := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
      (app.params ++ #[app.motive] ++ ds ++ app.alts)
    mkLambdaFVars ds (relTypeE mi ctx.E rM tM inner)

  let spInfo ← getConstInfo eqns.splitterName
  let lvls := match app.uElimPos? with
    | some pos => app.matcherLevels.toList.set pos Level.zero
    | none => app.matcherLevels.toList
  let sp := mkAppN (mkConst eqns.splitterName lvls) (app.params ++ #[motive'] ++ app.discrs)
  let spTy ← inferType sp
  let _ := spInfo
  let mut results : Array (FL × FL) := #[]
  let mut altProofs : Array Expr := #[]
  let mut altTy := spTy
  for i in [:app.alts.size] do
    let .forallE _ aty rest _ := altTy | throwError "splitter alternatives"
    let (rr, pfi) ← forallTelescope aty fun zs target => do
      let target ← whnfR (target.headBeta)

      let lhs := target.appArg!
      let eqThm ← mkConstWithFreshMVarLevels eqns.eqnNames[i]!
      let (mvs, _, eqTy) ← forallMetaTelescope (← inferType eqThm)
      let some (_, l, rhs) := eqTy.eq? | throwError "matcher equation"
      unless ← foMatch l lhs do
        throwError "matcher equation does not apply: {app.matcherName}\n eq lhs: {← ppExpr l}\n target: {← ppExpr lhs}"

      for mv in mvs do
        if !(← mv.mvarId!.isAssigned) then
          let mty ← inferType mv
          let mut done := false
          for z in zs do
            if !done && (← isDefEq (← inferType z) mty) then
              mv.mvarId!.assign z
              done := true
          unless done do throwError "matcher equation hypothesis"
      let eqPf ← instantiateMVars (mkAppN eqThm mvs)
      let rhs ← instantiateMVars rhs
      let rhs := rhs.headBeta
      let res ← walk ctx mi rhs

      let w ← appNamed (relName mi.isPartial ``SRel.weaken ``PRel.weaken) []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`r, res.r.toExpr), (`r', rM),
          (`t, res.t.toExpr), (`t', tM), (`x, rhs), (`h, res.pf), (`hr, trueRefl), (`ht, trueRefl)]

      let relF := mkAppN (mkConst (relConst mi)) #[mi.sig, mi.eps, mi.alpha, ctx.E, rM, tM]
      let mty := monadType mi
      let cong := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) mty (mkSort Level.zero) lhs rhs relF eqPf
      let pf := mkApp4 (mkConst ``Eq.mpr [Level.zero]) (mkApp relF lhs) (mkApp relF rhs) cong w
      return ((res.r, res.t), ← mkLambdaFVars zs pf)
    results := results.push rr
    altProofs := altProofs.push pfi
    altTy := rest
  let r := results.foldl (fun a (r, _) => a.union r) FL.none
  let t := match results[0]? with
    | some (_, t0) => results.foldl (fun a (_, t) => a.join t) t0
    | none => FL.none
  rM.mvarId!.assign r.toExpr
  tM.mvarId!.assign t.toExpr
  let pf ← instantiateMVars (mkAppN sp altProofs)
  return ⟨r, t, pf⟩


partial def walkCasesOn (ctx : Ctx) (mi : MInfo) (x : Expr) : MetaM Res := do
  let some app ← matchMatcherApp? x (alsoCasesOn := true) | throwError "not a casesOn or matcher app"
  unless app.remaining.isEmpty do throwError "casesOn with extra arguments"
  let rM ← mkFreshExprMVar (mkConst ``Flags)
  let tM ← mkFreshExprMVar (mkConst ``Flags)
  let motiveTy ← inferType app.motive
  let motive' ← forallTelescope motiveTy fun ds _ => do
    let inner := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
      (app.params ++ #[app.motive] ++ ds ++ app.alts)
    mkLambdaFVars ds (relTypeE mi ctx.E rM tM inner)
  let lvls := match app.uElimPos? with
    | some pos => app.matcherLevels.toList.set pos Level.zero
    | none => app.matcherLevels.toList
  let head := mkAppN (mkConst app.matcherName lvls) (app.params ++ #[motive'] ++ app.discrs)
  let mut results : Array (FL × FL) := #[]
  let mut altProofs : Array Expr := #[]
  for i in [:app.alts.size] do
    let alt := app.alts[i]!
    let n := app.altNumParams[i]!
    let (rr, pfi) ← lambdaBoundedTelescope alt n fun zs body => do
      let res ← walk ctx mi body
      let w ← appNamed (relName mi.isPartial ``SRel.weaken ``PRel.weaken) []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`r, res.r.toExpr), (`r', rM),
          (`t, res.t.toExpr), (`t', tM), (`x, body), (`h, res.pf), (`hr, trueRefl), (`ht, trueRefl)]
      return ((res.r, res.t), ← mkLambdaFVars zs w)
    results := results.push rr
    altProofs := altProofs.push pfi
  let r := results.foldl (fun a (r, _) => a.union r) FL.none
  let t := match results[0]? with
    | some (_, t0) => results.foldl (fun a (_, t) => a.join t) t0
    | none => FL.none
  rM.mvarId!.assign r.toExpr
  tM.mvarId!.assign t.toExpr
  let pf ← instantiateMVars (mkAppN head altProofs)
  return ⟨r, t, pf⟩


partial def ensureLemma (c : Name) : MetaM LemInfo := do
  let name ← famName c
  if let some info := (← lemmaCache.get)[name]? then return info
  if let some why := (← failures.get)[name]? then throwError "{c} failed earlier: {why}"

  if let some ci := (← getEnv).find? name then
    let info ← readLemma c name ci.type
    lemmaCache.modify (·.insert name info)
    return info
  try
    let info ← proveLemma c
    lemmaCache.modify (·.insert name info)
    return info
  catch e =>
    let msg ← e.toMessageData.toString
    failures.modify (·.insert name msg)
    throw e


partial def ensureLemmaD (c : Name) : MetaM LemInfo := do
  let nameD ← famNameD c
  if let some info := (← lemmaCacheD.get)[nameD]? then return info
  if let some ci := (← getEnv).find? nameD then
    let info ← readLemma c nameD ci.type
    lemmaCacheD.modify (·.insert nameD info)
    return info
  let base ← ensureLemma c
  if !base.r.user then
    lemmaCacheD.modify (·.insert nameD base)
    return base
  let info ← proveLemma c (diag := true)
  lemmaCacheD.modify (·.insert nameD info)
  return info


partial def readLemma (c name : Name) (ty : Expr) : MetaM LemInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "readLemma {c}"
  forallTelescope d.type fun params _ => do
    let n := params.size
    let hooks ← hookLayout params
    forallTelescope ty fun _ concl => do
      let some r ← evalFlags? (concl.getArg! 4) | throwError "readLemma flags"
      let some t ← evalFlags? (concl.getArg! 5) | throwError "readLemma set flags"
      return ⟨name, r, t, n, hooks⟩

partial def hookLayout (params : Array Expr) : MetaM (Array (Nat × Array Name)) := do
  let mut out := #[]
  for i in [:params.size] do
    let p := params[i]!
    if (← p.fvarId!.getBinderInfo).isInstImplicit then
      let fs ← hookFields p
      unless fs.isEmpty do
        let fr := (← frameRef.get).isSome
        out := out.push (i, fs.foldl (fun acc (proj, _, r) =>
          if r then (if fr then acc else acc ++ #[proj ++ `_r1, proj ++ `_r2]) else acc.push proj) #[])
  return out

partial def proveLemma (c : Name) (diag : Bool := false) : MetaM LemInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let lvls := d.levelParams.map mkLevelParam
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    let σ := mi.sig
    withE σ fun E => do

      let mut hookDecls : Array (Name × Expr) := #[]
      let mut layout : Array (Nat × Array Name) := #[]
      let mut perInst : Array (FVarId × Array (Name × Nat)) := #[]
      for i in [:params.size] do
        let p := params[i]!
        if (← p.fvarId!.getBinderInfo).isInstImplicit then
          let fs ← hookFields p
          unless fs.isEmpty do
            let mut idxs := #[]
            let mut names := #[]
            for (proj, projE, reader) in fs do
              for (hn, ht) in ← hookHypTypes E proj projE reader do
                idxs := idxs.push (hn, hookDecls.size)
                names := names.push hn
                hookDecls := hookDecls.push (Name.mkSimple ("h_" ++ hn.toString.replace "." "_"), ht)
            layout := layout.push (i, names)
            perInst := perInst.push (p.fvarId!, idxs)
      withLocalDeclsDND hookDecls fun hyps => do
        let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
        for (fv, idxs) in perInst do
          hooks := hooks.insert fv (idxs.map fun (proj, j) => ⟨proj, hyps[j]!⟩)
        let ctx : Ctx := { E, hooks, owner := c, diag }
        let body := d.value.beta params


        let first ← try (pure (Except.ok (← walk ctx mi body) : Except Exception Res)) catch e => pure (.error e)
        let reads := (body.find? fun e => e.isAppOf ``X86.State.CPL || e.isAppOf ``X86.State.Current_Event).isSome
        let good (r : Res) : Bool := !r.t.user && !r.r.cr2
        let res ← match first with
          | .ok r =>
            if good r || !reads || diag then pure r else
              try
                let r2 ← walk { ctx with subst := true } mi body
                pure (if good r2 then r2 else r)
              catch _ => pure r
          | .error e =>
            if !reads || diag then throw e else
              try walk { ctx with subst := true } mi body catch _ => throw e
        let concl := relType mi E res.r res.t (mkAppN (mkConst c lvls) params)
        let stmt ← mkForallFVars (params ++ (← eArgs E) ++ hyps) concl
        let pf ← instantiateMVars (← mkLambdaFVars (params ++ (← eArgs E) ++ hyps) res.pf)
        let name ← if diag then famNameD c else famName c
        addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
        return ⟨name, res.r, res.t, params.size, layout⟩

end




syntax (name := genpairFrameCmd) "#genpair_frame " ident ident : command

@[command_elab genpairFrameCmd]
def elabGenpairFrame : CommandElab := fun stx => do
  let p ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  frameRef.set (some (p, stx[2].getId))


syntax (name := genpairXFrameCmd) "#genpair_xframe " ident : command

@[command_elab genpairXFrameCmd]
def elabGenpairXFrame : CommandElab := fun stx =>
  frameRef.set (some (xframeMarker, stx[1].getId))

syntax (name := genpairFrameOffCmd) "#genpair_frame_off" : command

@[command_elab genpairFrameOffCmd]
def elabGenpairFrameOff : CommandElab := fun _ => frameRef.set none

syntax (name := genpairCmd) "#genpair " ident+ : command

@[command_elab genpairCmd]
def elabGenpair : CommandElab := fun stx => do
  let ids := stx[1].getArgs
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    for id in ids do
      let c ← realizeGlobalConstNoOverloadWithInfo id
      try
        discard <| ensureLemma c
      catch e =>
        logError m!"{c}: {e.toMessageData}"


partial def closureOf (root : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let visited ← IO.mkRef ({} : NameSet)
  let out ← IO.mkRef (#[] : Array Name)
  let rec go (n : Name) : MetaM Unit := do
    if (← visited.get).contains n then return
    visited.modify (·.insert n)
    let some (.defnInfo d) := env.find? n | return
    unless (`X86).isPrefixOf n do return
    for c in d.value.getUsedConstants do
      go c
    if (← isGeneratedDef n).isSome then out.modify (·.push n)
  go root
  out.get

syntax (name := genpairClosureCmd) "#gpclosure " ident (num)? : command

@[command_elab genpairClosureCmd]
def elabGenpairClosure : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let root ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let limit := (stx[2].getOptional?.map (·.isNatLit?.getD 0)).getD 0
    let all ← closureOf root
    let all := if limit == 0 then all else all.extract 0 limit
    let mut ok : Nat := 0
    let mut bad : Array (Name × String) := #[]
    let start ← IO.monoMsNow
    for c in all do
      try
        tryCatchRuntimeEx (do discard <| ensureLemma c) fun e => do
          let key ← famName c
          failures.modify (·.insert key "runtime")
          throw e
        ok := ok + 1
      catch e =>
        let msg ← e.toMessageData.toString
        let msg := (msg.splitOn "\n").head!
        bad := bad.push (c, (msg.take 300).toString)
    let stop ← IO.monoMsNow
    unless bad.isEmpty do
      logError m!"genpair closure of {root}: {all.size} definitions, {ok} proved, {bad.size} failed, {stop - start} ms"
      for (c, m) in bad do
        unless m.contains "failed earlier" do
          logError m!"{c}: {m}"
      let later := bad.filter (·.2.contains "failed earlier") |>.map (·.1)
      unless later.isEmpty do
        logError m!"failed through a callee: {later.toList}"




partial def proveFix (c : Name) : MetaM LemInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let lvls := d.levelParams.map mkLevelParam
  let fixName := c ++ `fixpoint_induct
  let fixInfo ← getConstInfo fixName
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    unless mi.isPartial do throwError "{c} is not partial"
    let n := params.size
    let P0 := params.extract 0 (n - 3)
    let vs := params.extract (n - 3) n
    let σ := mi.sig
    withE σ fun E => do
      let mut hookDecls : Array (Name × Expr) := #[]
      let mut layout : Array (Nat × Array Name) := #[]
      let mut perInst : Array (FVarId × Array (Name × Nat)) := #[]
      for i in [:P0.size] do
        let p := P0[i]!
        if (← p.fvarId!.getBinderInfo).isInstImplicit then
          let fs ← hookFields p
          unless fs.isEmpty do
            let mut idxs := #[]
            let mut names := #[]
            for (proj, projE, reader) in fs do
              for (hn, ht) in ← hookHypTypes E proj projE reader do
                idxs := idxs.push (hn, hookDecls.size)
                names := names.push hn
                hookDecls := hookDecls.push (Name.mkSimple ("h_" ++ hn.toString.replace "." "_"), ht)
            layout := layout.push (i, names)
            perInst := perInst.push (p.fvarId!, idxs)
      withLocalDeclsDND hookDecls fun hyps => do
        let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
        for (fv, idxs) in perInst do
          hooks := hooks.insert fv (idxs.map fun (proj, j) => ⟨proj, hyps[j]!⟩)
        let gTy ← inferType (mkAppN (mkConst c lvls) P0)
        let tFix : FL := ⟨false, false, true⟩
        let motive ← withLocalDecl `g .default gTy fun g => do
          mkLambdaFVars #[g] (← mkForallFVars vs (relType mi E FL.none tFix (mkAppN g vs)))
        let tys ← vs.mapM inferType
        let adm ← appNamed ``admissible_rel3 []
          [(`σ, σ), (`β, mi.alpha), (`E, E), (`ε, mi.eps), (`γ1, tys[0]!), (`γ2, tys[1]!), (`γ3, tys[2]!),
            (`r, FL.none.toExpr), (`t, tFix.toExpr)]
        let fixTy ← instantiateForall fixInfo.type (P0 ++ #[motive, adm])
        let .forallE _ stepTy _ _ := fixTy | throwError "fixpoint_induct shape"
        let stepPf ← forallBoundedTelescope stepTy (some 2) fun gi target => do
          let target := (← whnfR target).headBeta
          forallTelescope target fun vs2 tgt => do
            let tgt ← whnfR tgt
            let X := tgt.appArg!
            let jps : Std.HashMap FVarId JP := ({} : Std.HashMap FVarId JP).insert gi[0]!.fvarId! ⟨gi[1]!, FL.none, tFix⟩
            let ctx : Ctx := { E := E, hooks := hooks, owner := c, jps := jps }
            let v := vs2[0]!
            let pfC := mkConst ``X86.Helpers.PF_Exception
            let int := mkConst ``Int
            let eqTy := mkApp3 (mkConst ``Eq [Level.one]) int v pfC

            let X1 := X.replaceFVar v pfC
            let r1 ← walk ctx mi X1
            unless r1.r == FL.none do throwError "page-fault branch needs flags {repr r1.r}"
            let p1 ← weakenTo E mi r1 X1 FL.none tFix
            let motiveV ← mkLambdaFVars #[v] (relType mi E FL.none tFix X)
            let b1 ← withLocalDecl `h .default eqTy fun h => do
              let symm := mkApp4 (mkConst ``Eq.symm [Level.one]) int v pfC h
              mkLambdaFVars #[h] (mkApp6 (mkConst ``Eq.ndrec [Level.zero, Level.one]) int pfC motiveV p1 v symm)
            let b2 ← withLocalDecl `h .default (mkNot eqTy) fun h => do
              let r2 ← walk { ctx with facts := #[(v, h)] } mi X
              unless r2.r == FL.none do throwError "other branch needs flags {repr r2.r}"
              let p2 ← weakenTo E mi r2 X FL.none tFix
              mkLambdaFVars #[h] p2
            let dec := mkApp2 (mkConst ``Int.decEq) v pfC
            let pf := mkApp5 (mkConst ``dite [Level.zero]) (relType mi E FL.none tFix X) eqTy dec b1 b2
            mkLambdaFVars (gi ++ vs2) pf
        let value := mkAppN (mkConst fixName lvls) (P0 ++ #[motive, adm, stepPf] ++ vs)
        let concl := relType mi E FL.none tFix (mkAppN (mkConst c lvls) params)
        let stmt ← mkForallFVars (params ++ (← eArgs E) ++ hyps) concl
        let pf ← instantiateMVars (← mkLambdaFVars (params ++ (← eArgs E) ++ hyps) value)
        let name ← famName c
        addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
        let info : LemInfo := ⟨name, FL.none, tFix, params.size, layout⟩
        lemmaCache.modify (·.insert name info)
        return info





elab "genpair_hook" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  let mut extras : Array Expr := #[]
  let mut extEq : Option Expr := none
  for d in lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let isRel ← forallTelescope t fun _ c => pure (isRelApp c)
    if isRel then extras := extras.push d.toExpr
    let isEq ← forallTelescope t fun xs c => pure (xs.size == 3 && c.isAppOf ``Eq)
    if isEq then extEq := some d.toExpr
  let pf ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    forallTelescope ty fun xs body => do
      if body.isAppOf ``Eq then
        let some (_, l, _) := body.eq? | throwError "equation"
        return ← mkLambdaFVars xs (← mkEqRefl l)
      unless isRelApp body do throwError "genpair_hook: not a hook goal"

      for h in extras do
        let hty ← inferType h
        let (mvs, _, c) ← forallMetaTelescope hty
        if ← isDefEq c body then
          return ← mkLambdaFVars xs (← instantiateMVars (mkAppN h mvs))
      let x := body.appArg!
      let some mi ← monadInfo? (← inferType x) | throwError "genpair_hook: not a computation"
      let E := body.getArg! 3
      let some r ← evalFlags? (body.getArg! 4) | throwError "genpair_hook: requirement flags"
      let some t ← evalFlags? (body.getArg! 5) | throwError "genpair_hook: established flags"
      let ctx : Ctx := { E, owner := `hook, extEq, extras }
      let res ← walk ctx mi x
      mkLambdaFVars xs (← weakenTo E mi res x r t)
  g.assign (← instantiateMVars pf)
  Lean.Elab.Tactic.replaceMainGoal []

syntax (name := genpairDiagCmd) "#genpair_diag " ident+ : command

@[command_elab genpairDiagCmd]
def elabGenpairDiag : CommandElab := fun stx => do
  let ids := stx[1].getArgs
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    for id in ids do
      let c ← realizeGlobalConstNoOverloadWithInfo id
      try
        discard <| ensureLemmaD c
      catch e =>
        logError m!"{c}: {e.toMessageData}"

syntax (name := genpairReqCmd) "#genpair_requirements" : command



@[command_elab genpairReqCmd]
def elabGenpairReq : CommandElab := fun _ => do
  liftTermElabM do
    let cache ← lemmaCache.get
    for (c, info) in cache.toList do
      if info.r.nip || info.r.cr2 then
        logInfo m!"needs {repr info.r}: {c}"
    for (c, info) in cache.toList do
      if (`X86.Instructions).isPrefixOf c && !(`X86.Instructions.Operations).isPrefixOf c && !info.t.nip then
        logInfo m!"no Next_IP: {c}"
      if ((`X86.Helpers).isPrefixOf c && (c.toString.startsWith "X86.Helpers.Decode" ||
          c == ``X86.Helpers.Fetch_And_Execute)) && !info.t.nip then
        logInfo m!"decoder without Next_IP: {c}"

syntax (name := genpairFixCmd) "#genpair_fix " ident : command

@[command_elab genpairFixCmd]
def elabGenpairFix : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
    discard <| realizeGlobalConstNoOverloadWithInfo (mkIdent (c ++ `fixpoint_induct))
    discard <| proveFix c




partial def proveUser (c eq : Name) : MetaM LemInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let lvls := d.levelParams.map mkLevelParam
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    let σ := mi.sig
    withE σ fun E => do
      let mut hookDecls : Array (Name × Expr) := #[]
      let mut layout : Array (Nat × Array Name) := #[]
      let mut perInst : Array (FVarId × Array (Name × Nat)) := #[]
      for i in [:params.size] do
        let p := params[i]!
        if (← p.fvarId!.getBinderInfo).isInstImplicit then
          let fs ← hookFields p
          unless fs.isEmpty do
            let mut idxs := #[]
            let mut names := #[]
            for (proj, projE, reader) in fs do
              for (hn, ht) in ← hookHypTypes E proj projE reader do
                idxs := idxs.push (hn, hookDecls.size)
                names := names.push hn
                hookDecls := hookDecls.push (Name.mkSimple ("h_" ++ hn.toString.replace "." "_"), ht)
            layout := layout.push (i, names)
            perInst := perInst.push (p.fvarId!, idxs)
      withLocalDeclsDND hookDecls fun hyps => do
        let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
        for (fv, idxs) in perInst do
          hooks := hooks.insert fv (idxs.map fun (proj, j) => ⟨proj, hyps[j]!⟩)
        let ctx : Ctx := { E := E, hooks := hooks, owner := c }
        let eqE := mkAppN (mkConst eq lvls) params
        let y ← forallTelescope (← inferType eqE) fun xs body => do
          let some (_, _, rhs) := body.eq? | throwError "equation shape"
          let rhs := rhs.consumeMData
          unless rhs.isApp && rhs.appArg! == xs[0]! do throwError "equation right side"
          return rhs.appFn!
        let resY ← walk ctx mi y
        let r := resY.r.union ⟨false, false, true⟩
        let pfY ← weakenTo E mi resY y r resY.t
        let x := mkAppN (mkConst c lvls) params
        let pf ← appNamed ``srel_of_user_eq []
          [(`σ, σ), (`ε, mi.eps), (`α, mi.alpha), (`E, E), (`x, x), (`y, y), (`r, r.toExpr),
            (`t, resY.t.toExpr), (`hr, trueRefl), (`h, eqE), (`hy, pfY)]
        let concl := relType mi E r resY.t x
        let stmt ← mkForallFVars (params ++ (← eArgs E) ++ hyps) concl
        let pf ← instantiateMVars (← mkLambdaFVars (params ++ (← eArgs E) ++ hyps) pf)
        let name ← famName c
        addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
        let info : LemInfo := ⟨name, r, resY.t, params.size, layout⟩
        lemmaCache.modify (·.insert name info)
        return info

syntax (name := genpairUserCmd) "#genpair_user " ident ident : command

@[command_elab genpairUserCmd]
def elabGenpairUser : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let eq ← realizeGlobalConstNoOverloadWithInfo stx[2]
    discard <| proveUser c eq

end LinuxUserProofs.Generated.Walk
