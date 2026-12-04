import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Qify

open Lean Meta Elab Term Tactic

namespace BurnsideOdd.FloorWide.Weak

structure Cfg where
  coef : Nat := 36
  oldJ : Nat := 18
  newCoef : Nat := 36
  target : Nat
  overrides : NameMap Name := {}
  rlx : NameMap (Nat × Nat × Nat × Nat) := {}

structure St where
  done : NameMap (Option (Name × Array Nat)) := {}
  log : Array String := #[]
  bad : FVarIdSet := {}
  failed : Bool := false
  cur : Name := .anonymous
  arith : List Expr := []
  depth : Nat := 0
  notStrong : NameSet := {}
  ctx : List Name := []
  rx : Option (Nat × Nat × Nat × Nat) := none
  note : String := ""

abbrev WM := ReaderT Cfg (StateRefT St TermElabM)

def natLit? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?
  | _ => e.rawNatLit?

def weakenLhs? (α lhs : Expr) : WM (Option Expr) := do
  let cfg ← read
  match lhs.getAppFnArgs with
  | (``HAdd.hAdd, #[t1, t2, t3, i, a, j]) =>
    match a.getAppFnArgs with
    | (``HMul.hMul, #[m1, m2, m3, mi, c, x]) =>
      if natLit? c == some cfg.coef && natLit? j == some cfg.oldJ then
        let c' ← mkNumeral α cfg.newCoef
        let a' := mkAppN a.getAppFn #[m1, m2, m3, mi, c', x]
        let j' ← mkNumeral α cfg.target
        return some (mkAppN lhs.getAppFn #[t1, t2, t3, i, a', j'])
      else return none
    | _ => return none
  | _ => return none

def relaxLhs? (rx : Option (Nat × Nat × Nat × Nat)) (α lhs : Expr) : MetaM (Option Expr) := do
  let some (c₁, j, c₁', j') := rx | return none
  match lhs.getAppFnArgs with
  | (``HAdd.hAdd, #[t1, t2, t3, i, b, k]) =>
    if natLit? k == some j then
      match b.getAppFnArgs with
      | (``HAdd.hAdd, #[u1, u2, u3, ui, A, cx]) =>
        match cx.getAppFnArgs with
        | (``HMul.hMul, #[m1, m2, m3, mi, c, x]) =>
          if natLit? c == some c₁ then
            let cx' := mkAppN cx.getAppFn #[m1, m2, m3, mi, ← mkNumeral α c₁', x]
            let b' := mkAppN b.getAppFn #[u1, u2, u3, ui, A, cx']
            return some (mkAppN lhs.getAppFn #[t1, t2, t3, i, b', ← mkNumeral α j'])
          else return none
        | _ => return none
      | _ => return none
    else return none
  | _ => return none

def weakenTy? (t : Expr) (rx : Option (Nat × Nat × Nat × Nat) := none) : WM (Option Expr) := do
  let t ← instantiateMVars t
  let t := t.consumeMData
  match t.getAppFnArgs with
  | (``LE.le, #[α, inst, lhs, rhs]) =>
    match ← weakenLhs? α lhs with
    | some l => return some (mkAppN t.getAppFn #[α, inst, l, rhs])
    | none =>
      match ← relaxLhs? rx α lhs with
      | some l => return some (mkAppN t.getAppFn #[α, inst, l, rhs])
      | none => return none
  | (``GE.ge, #[α, inst, rhs, lhs]) =>
    match ← weakenLhs? α lhs with
    | some l => return some (mkAppN t.getAppFn #[α, inst, rhs, l])
    | none => return none
  | _ => return none

def isNumTy (α : Expr) : Bool :=
  α.isConstOf ``Nat || α.isConstOf ``Int || α.isConstOf ``Rat

partial def isArithTy (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  let t := t.consumeMData
  match t.getAppFnArgs with
  | (``LE.le, #[α, _, _, _]) => return isNumTy α
  | (``LT.lt, #[α, _, _, _]) => return isNumTy α
  | (``GE.ge, #[α, _, _, _]) => return isNumTy α
  | (``GT.gt, #[α, _, _, _]) => return isNumTy α
  | (``Eq, #[α, _, _]) => return isNumTy α
  | (``Ne, #[α, _, _]) => return isNumTy α
  | (``Not, #[p]) => isArithTy p
  | (``False, _) => return true
  | _ =>
    if t.isArrow then
      if t.bindingBody!.isConstOf ``False then isArithTy t.bindingDomain! else return false
    else return false

def logW (s : String) : WM Unit := do
  modify fun st => { st with log := st.log.push s }
  if let some f ← IO.getEnv "FLOORW_LOG" then
    IO.FS.withFile f .append fun h => h.putStrLn s

def needs (e : Expr) : WM Bool := do
  let b := (← get).bad
  if b.isEmpty then return false
  return e.hasAnyFVar (fun f => b.contains f)

partial def carrier? (t : Expr) : MetaM (Option Expr) := do
  let t ← instantiateMVars t
  let t := t.consumeMData
  match t.getAppFnArgs with
  | (``LE.le, #[α, _, _, _]) | (``LT.lt, #[α, _, _, _]) | (``GE.ge, #[α, _, _, _])
  | (``GT.gt, #[α, _, _, _]) | (``Eq, #[α, _, _]) | (``Ne, #[α, _, _]) => return some α
  | (``Not, #[p]) => carrier? p
  | _ =>
    if t.isArrow then carrier? t.bindingDomain! else return none

elab "floorWide_qcast" : tactic => Lean.Elab.Tactic.withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ty := ty.consumeMData
    let kind? : Option Bool := match ty.getAppFnArgs with
      | (``LE.le, #[α, _, _, _]) => if α.isConstOf ``Nat then some true else none
      | (``LT.lt, #[α, _, _, _]) => if α.isConstOf ``Nat then some false else none
      | _ => none
    let some isLe := kind? | continue
    let h ← Lean.Elab.Term.exprToSyntax d.toExpr
    try
      if isLe then
        Lean.Elab.Tactic.evalTactic (← `(tactic| have := (Nat.cast_le (α := ℚ)).mpr $h))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic| have := (Nat.cast_lt (α := ℚ)).mpr $h))
    catch _ => pure ()

def tacList (ty : Expr) : TermElabM (List (TSyntax `tactic)) := do
  match ← carrier? ty with
  | some α =>
    if α.isConstOf ``Rat then
      return [← `(tactic| linarith), ← `(tactic| (norm_cast <;> omega)),
        ← `(tactic| (push_cast <;> linarith)), ← `(tactic| (qify at * <;> linarith)),
        ← `(tactic| (floorWide_qcast <;> (try push_cast at *) <;> linarith))]
    else
      return [← `(tactic| omega), ← `(tactic| (norm_cast <;> omega))]
  | none => return [← `(tactic| omega), ← `(tactic| linarith)]

partial def atomsToFVars (e : Expr) : MetaM Expr := do
  let rec go (e : Expr) : MetaM Expr := do
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[a, b, c, i, x, y]) => return mkAppN e.getAppFn #[a, b, c, i, ← go x, ← go y]
    | (``HMul.hMul, #[a, b, c, i, x, y]) => return mkAppN e.getAppFn #[a, b, c, i, ← go x, ← go y]
    | (``HSub.hSub, #[a, b, c, i, x, y]) => return mkAppN e.getAppFn #[a, b, c, i, ← go x, ← go y]
    | (``HDiv.hDiv, #[a, b, c, i, x, y]) => return mkAppN e.getAppFn #[a, b, c, i, ← go x, ← go y]
    | (``Nat.cast, #[a, i, x]) => return mkAppN e.getAppFn #[a, i, ← go x]
    | (``LE.le, #[a, i, x, y]) => return mkAppN e.getAppFn #[a, i, ← go x, ← go y]
    | (``LT.lt, #[a, i, x, y]) => return mkAppN e.getAppFn #[a, i, ← go x, ← go y]
    | (``OfNat.ofNat, _) => return e
    | _ =>
      if e.isFVar then return e
      let env ← getEnv
      let projOk := match e.getAppFn with
        | .const c _ => (env.getProjectionFnInfo? c).isSome
        | .proj .. => true
        | _ => false
      if projOk then
        let r ← try whnfD e catch _ => pure e
        if r.isFVar then return r
      return e
  go e

def proveArith (ty : Expr) : WM (Option Expr) := do
  if (← IO.getEnv "FLOORW_TRACE").isSome then
    if let some f ← IO.getEnv "FLOORW_LOG" then
      let s ← ppExpr ty
      let t ← IO.monoMsNow
      IO.FS.withFile f .append fun h => h.putStrLn s!"  try {t} {s}"
  let st ← get
  let tacs ← tacList ty
  for useAtoms in [false, true] do
    let ty' ← if useAtoms then (try atomsToFVars ty catch _ => pure ty) else pure ty
    if useAtoms && ty' == ty then continue
    let g ← mkFreshExprMVar ty'
    let (mv, cleared) ← (g.mvarId!).tryClearMany' st.bad.toArray
    if cleared.size < st.bad.size then
      let lctx ← getLCtx
      let deps := lctx.foldl (init := #[]) fun acc d =>
        if !st.bad.contains d.fvarId && (d.type.hasAnyFVar st.bad.contains ||
            (d.value?.map (·.hasAnyFVar st.bad.contains)).getD false) then
          acc.push d.userName else acc
      modify fun st => { st with note := s!" [uncleared; dependents {deps.toList.take 6}]" }
    else
      modify fun st => { st with note := "" }
    for tac in tacs do
      let s ← (saveState : TermElabM _)
      try
        let gs ← (Term.withoutErrToSorry (Tactic.run mv (Tactic.withoutRecover (evalTactic tac))) :
          TermElabM (List MVarId))
        if gs.isEmpty then
          let pf ← instantiateMVars g
          if !pf.hasMVar && !pf.hasAnyFVar (fun f => st.bad.contains f) then
            return some (← if useAtoms then mkExpectedTypeHint pf ty else pure pf)
        (s.restore : TermElabM Unit)
      catch _ => (s.restore : TermElabM Unit)
  if (← IO.getEnv "FLOORW_DEBUG").isSome then
    let lctx ← getLCtx
    let mut hs : Array String := #[]
    for d in lctx do
      if !d.isImplementationDetail && (← isArithTy d.type) then
        hs := hs.push s!"{d.userName}{if st.bad.contains d.fvarId then "(old)" else ""} : {← ppExpr d.type}"
    modify fun st => { st with note := st.note ++ s!" [context: {hs.toList}]" }
  return none

def fail (msg : String) (e? : Option Expr := none) : WM Unit := do
  let st ← get
  let tyS ← match e? with
    | some t => pure s!"{← ppExpr t}"
    | none => pure ""
  let ar ← match st.arith with
    | t :: _ => pure s!"  [innermost failed fact: {← ppExpr t}]"
    | [] => pure ""
  let outer ← match st.arith.getLast? with
    | some t => pure s!"  [outermost failed fact: {← ppExpr t}]"
    | none => pure ""
  let cx := match st.ctx with
    | c :: _ => s!" (inside argument of {c})"
    | [] => ""
  logW s!"FAIL in {st.cur}{cx}: {msg} {tyS}{ar}{outer}{st.note}"
  modify fun st => { st with failed := true }

def baseName (c : Name) : Name :=
  let c := (privateToUserName? c).getD c
  `BurnsideOdd.FloorWide.W ++ c.replacePrefix `BurnsideOdd .anonymous

mutual

partial def tr (e : Expr) : WM Expr := do
  if !(← needs e) then return e
  match e with
  | .mdata d b => return .mdata d (← tr b)
  | .proj s i b => return .proj s i (← tr b)
  | .fvar _ => fail "bare use of the strong hypothesis"; return e
  | .lam n t b bi =>
    if ← needs t then fail "binder type uses the hypothesis" t; return e
    withLocalDecl n bi t fun x => do
      let b' ← tr (b.instantiate1 x)
      mkLambdaFVars #[x] b'
  | .letE n t v b _ =>
    if ← needs t then fail "let type uses the hypothesis" t; return e
    match ← weakenTy? t (← get).rx with
    | some t' =>
      let some pf ← proveArith t' | fail "cannot re-prove local fact" t'; return e
      withLocalDecl n .default t fun x => withLocalDecl n .default t' fun x' => do
        modify fun st => { st with bad := st.bad.insert x.fvarId! }
        let b' ← tr (b.instantiate1 x)
        if b'.containsFVar x.fvarId! then fail "old local fact still used"
        return mkApp (← mkLambdaFVars #[x'] b') pf
    | none =>
      let v' ← tr v
      let vBad ← needs v'
      withLetDecl n t v' fun x => do
        if vBad then modify fun st => { st with bad := st.bad.insert x.fvarId! }
        let b' ← tr (b.instantiate1 x)
        mkLetFVars #[x] b'
  | .app .. => trApp e
  | .forallE .. => fail "type uses the hypothesis" e; return e
  | _ => return e

partial def trApp (e : Expr) : WM Expr := do
  let f := e.getAppFn
  let args := e.getAppArgs
  if let .const c lvls := f then
    if let some (c', idx) ← weakenConst c then
      if idx.all (· < args.size) then
        let ci ← getConstInfo c'
        let mut ty := ci.type.instantiateLevelParams ci.levelParams lvls
        let mut newArgs : Array Expr := #[]
        let mut ok := true
        for i in [0:args.size] do
          ty ← whnfR ty
          unless ty.isForall do
            ty ← whnf ty
          match ty with
          | .forallE _ d b _ =>
            let a ← if idx.contains i then
                match ← proveArith d with
                | some p => pure p
                | none => do fail s!"cannot supply hypothesis of {c'}:" d; ok := false; pure args[i]!
              else tr args[i]!
            newArgs := newArgs.push a
            ty := b.instantiate1 a
          | _ => fail s!"bad arity at {c'}"; ok := false
        if ok then return mkAppN (.const c' lvls) newArgs
        return e
      else
        fail s!"partial application of strong callee {c}"
        return e
    else if (← get).done.contains c then
      pure ()
  if let .lam n S b bi := f then
    if args.size ≥ 1 then
      if let some S' ← weakenTy? S (← get).rx then
        match ← proveArith S' with
        | none => fail "cannot re-prove local fact" S'; return e
        | some pf =>
          let lamE ← withLocalDecl n bi S fun x => withLocalDecl n bi S' fun x' => do
            modify fun st => { st with bad := st.bad.insert x.fvarId! }
            let b' ← tr (b.instantiate1 x)
            if b'.containsFVar x.fvarId! then fail "old local fact still used"
            mkLambdaFVars #[x'] b'
          let rest ← (args.extract 1 args.size).mapM tr
          return mkAppN (mkApp lamE pf) rest
  if ← isProof e then
    let ty ← inferType e
    if (← isArithTy ty) && !(← instantiateMVars ty).consumeMData.isConstOf ``False then
      if let some p ← proveArith ty then return p
      if let .const hc _ := f then
        let pre := [`Linarith, `Mathlib.Tactic, `Lean.Omega, `Nat.lt_irrefl, `lt_irrefl]
        if pre.any (fun p => p.isPrefixOf hc) then
          modify fun st => { st with arith := ty :: st.arith }
          fail "cannot re-prove arithmetic fact" ty
          modify fun st => { st with arith := st.arith.drop 1 }
          return e
      modify fun st => { st with arith := ty :: st.arith }
      let r ← descend f args
      modify fun st => { st with arith := st.arith.drop 1 }
      return r
  descend f args

partial def descend (f : Expr) (args : Array Expr) : WM Expr := do
  let f' ← tr f
  let pushed := f.isConst
  if pushed then modify fun st => { st with ctx := f.constName! :: st.ctx }
  let args' ← args.mapM tr
  if pushed then modify fun st => { st with ctx := st.ctx.drop 1 }
  return mkAppN f' args'

partial def goBinders (ty val : Expr) (acc : Array Expr) : WM (Option (Expr × Expr)) := do
  match ty with
  | .forallE n d b bi =>
    let body (x : Expr) := if val.isLambda then val.bindingBody!.instantiate1 x else mkApp val x
    match ← weakenTy? d (← get).rx with
    | some d' =>
      withLocalDecl n bi d fun x => withLocalDecl n bi d' fun x' => do
        modify fun st => { st with bad := st.bad.insert x.fvarId! }
        goBinders (b.instantiate1 x') (body x) (acc.push x')
    | none =>
      withLocalDecl n bi d fun x => do
        goBinders (b.instantiate1 x) (body x) (acc.push x)
  | _ =>
    let body ← tr val
    if ← needs body then fail "result still uses the old hypothesis"
    if (← get).failed then return none
    return some (← mkForallFVars acc ty, ← mkLambdaFVars acc body)

partial def weakenConst (c : Name) : WM (Option (Name × Array Nat)) := do
  if let some r := (← get).done.find? c then return r
  if (← get).notStrong.contains c then return none
  let ci ← getConstInfo c
  let idx ← forallTelescope ci.type fun xs _ => do
    let mut acc := #[]
    for i in [0:xs.size] do
      if (← weakenTy? (← inferType xs[i]!) ((← read).rlx.find? c)).isSome then
        acc := acc.push i
    return acc
  if idx.isEmpty then
    modify fun st => { st with notStrong := st.notStrong.insert c }
    return none
  let cfg ← read
  if let some o := cfg.overrides.find? c then
    modify fun st => { st with done := st.done.insert c (some (o, idx)) }
    return some (o, idx)
  let some val := ci.value? (allowOpaque := true) | do
    modify fun st => { st with done := st.done.insert c none }
    logW s!"FAIL no value: {c}"
    return none
  if (← getEnv).contains (baseName c) then
    modify fun st => { st with done := st.done.insert c (some (baseName c, idx)) }
    return some (baseName c, idx)
  let saved ← get
  modify fun st => { st with bad := {}, failed := false, cur := c, rx := cfg.rlx.find? c }
  modify fun st => { st with arith := [], ctx := [] }
  modify fun st => { st with depth := saved.depth + 1 }
  let t0 ← IO.monoMsNow
  let res ← withLCtx {} #[] (goBinders ci.type val #[])
  let t1 ← IO.monoMsNow
  let newName := baseName c
  let out ← match res with
    | some (ty, v) =>
      try
        let v ← instantiateMVars v
        addDecl (.thmDecl { name := newName, levelParams := ci.levelParams, type := ty, value := v })
        logW s!"ok {c} ({t1 - t0} ms)"
        pure (some (newName, idx))
      catch ex =>
        logW s!"FAIL kernel {c}: {← ex.toMessageData.toString}"
        pure none
    | none =>
      logW s!"FAIL {c}"
      pure none
  modify fun st => { st with bad := saved.bad, failed := saved.failed, cur := saved.cur }
  modify fun st => { st with rx := saved.rx }
  modify fun st => { st with arith := saved.arith, ctx := saved.ctx, depth := saved.depth }
  modify fun st => { st with done := st.done.insert c out }
  return out

end

syntax (name := floorWideweaken) "#floorWideweaken " ident num (" with " (ident " => " ident),*)?
  (" relax " (ident num num num num),*)? : command

@[command_elab floorWideweaken] def elabWeaken : Command.CommandElab := fun stx => do
  let c := stx[1].getId
  let k := stx[2].isNatLit?.getD 0
  let mut ov : NameMap Name := {}
  if stx[3].getNumArgs > 0 then
    for p in stx[3][1].getSepArgs do
      ov := ov.insert p[0].getId p[2].getId
  let mut rl : NameMap (Nat × Nat × Nat × Nat) := {}
  if stx[4].getNumArgs > 0 then
    for p in stx[4][1].getSepArgs do
      let c ← Command.liftCoreM <| realizeGlobalConstNoOverload p[0]
      rl := rl.insert c (p[1].isNatLit?.getD 0, p[2].isNatLit?.getD 0, p[3].isNatLit?.getD 0,
        p[4].isNatLit?.getD 0)
  let mut ov' : NameMap Name := {}
  for (a, b) in ov.toList do
    let a ← Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent a)
    let b ← Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent b)
    ov' := ov'.insert a b
  let cfg : Cfg := { target := k, overrides := ov', rlx := rl }
  Command.liftTermElabM do
    let c ← realizeGlobalConstNoOverloadWithInfo (mkIdent c)
    let (r, st) ← ((weakenConst c).run cfg).run {}
    let fails := st.log.toList.filter (fun l => l.startsWith "FAIL")
    let oks := (st.log.toList.filter (fun l => l.startsWith "ok")).length
    logInfo m!"copies: {oks}\n{String.intercalate "\n" fails}\nresult: {r.map (·.1)}"

end BurnsideOdd.FloorWide.Weak
