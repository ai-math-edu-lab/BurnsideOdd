import BurnsideOdd.N37E
import BurnsideOdd.RouteAlt

open Lean Meta Elab Command

namespace BurnsideOdd.RouteAlt.Copy

private def localName (stage c : Name) : Name :=
  stage ++ ((privateToUserName? c).getD c).replacePrefix `BurnsideOdd .anonymous

private def existing (names : List Name) : CoreM (Option Name) := do
  let env ← getEnv
  return names.find? env.contains

private def substBoundary (c : Name) : Option Name :=
  if c == `BurnsideOdd.RankR.ctx6 then some `BurnsideOdd.N37.ctx6B
  else if c == `BurnsideOdd.Final.hyp_tieCR then some `BurnsideOdd.N37.S.N37.hyp_tieCRBWider
  else if c == `BurnsideOdd.P719a.seamProd_holdsW_at then some `BurnsideOdd.N37.S.N37.seamProd_holdsW_atB
  else if c == `BurnsideOdd.Letter6.seam_data2' then some `BurnsideOdd.N37.S.N37.seam_data2'B
  else none

private abbrev Cache := NameMap (Option Name)

private partial def subst (c : Name) : StateRefT Cache TermElabM (Option Name) := do
  if let some r := (← get).find? c then return r
  if !(`BurnsideOdd).isPrefixOf c then return none
  if let some b := substBoundary c then return some b
  let dst := localName `BurnsideOdd.RouteAlt.S c
  if let some b ← existing [N37.Subst.copyName c, dst] then return some b
  modify (·.insert c none)
  let ci ← getConstInfo c
  let mut images : NameMap Name := {}
  for dep in N37.Subst.constsOf ci do
    if let some b ← subst dep then images := images.insert dep b
  if images.isEmpty then return none
  let replace (e : Expr) := e.replace fun t => match t with
    | .const d us => (images.find? d).map (.const · us)
    | _ => none
  match ci with
  | .thmInfo v => addDecl (.thmDecl { v with name := dst, type := replace v.type, value := replace v.value })
  | .defnInfo v => addDecl (.defnDecl { v with name := dst, type := replace v.type, value := replace v.value })
  | _ => throwError "Cannot substitute in {c}"
  modify (·.insert c (some dst))
  return some dst

open N37.Weak in
private partial def weaken (c : Name) : StateRefT Cache TermElabM (Option Name) := do
  if let some r := (← get).find? c then return r
  if !(`BurnsideOdd).isPrefixOf c then return none
  let cfg : Cfg := { target := 18 }
  let ci ← getConstInfo c
  let (strong, _) ← ((forallTelescope ci.type fun xs _ => do
    xs.anyM fun x => return (← weakenTy? (← inferType x)).isSome : WM Bool).run cfg).run {}
  modify (·.insert c none)
  unless strong do return none
  let dst := localName `BurnsideOdd.RouteAlt.W c
  let known := if c == `BurnsideOdd.N37.hyp_tieCRBWider then some `BurnsideOdd.N37.hyp_tieCRB
    else if c == `BurnsideOdd.S72e.lemma_7_25P3 then some `BurnsideOdd.P725.lemma_7_25P5 else none
  if let some b := known <|> (← existing [N37.Weak.baseName c, dst]) then
    modify (·.insert c (some b))
    return some b
  let some val := ci.value? (allowOpaque := true) | throwError "Missing proof of {c}"
  let mut ov : NameMap Name := {}
  for dep in val.getUsedConstants do
    if let some b ← weaken dep then ov := ov.insert dep b
  let (res, st) ← ((withLCtx {} #[] (goBinders ci.type val #[]) : WM _).run
    { cfg with overrides := ov }).run { cur := c }
  let some (ty, pf) := res | throwError "{String.intercalate "\n" st.log.toList}"
  addDecl (.thmDecl { name := dst, levelParams := ci.levelParams, type := ty, value := ← instantiateMVars pf })
  modify (·.insert c (some dst))
  return some dst

elab "#routeA22 " src:ident : command => liftTermElabM do
  let c ← realizeGlobalConstNoOverloadWithInfo src
  let (s, _) ← (subst c).run {}
  let c' := s.getD c
  let (w, _) ← (weaken c').run {}
  logInfo m!"{c} at the new floor: {w.getD c'}"

end BurnsideOdd.RouteAlt.Copy

set_option maxHeartbeats 0

#routeA22 BurnsideOdd.RouteAlt.infinite_of_zonesL_alt
