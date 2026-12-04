import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

open Lean Meta Elab Command

namespace BurnsideOdd.N37.Subst

structure St where
  img : NameMap (Option Name) := {}
  log : Array String := #[]
  busy : NameSet := {}

abbrev SM := ReaderT (NameMap Name) (StateRefT St MetaM)

def copyName (c : Name) : Name :=
  let c := (privateToUserName? c).getD c
  `BurnsideOdd.N37.S ++ c.replacePrefix `BurnsideOdd .anonymous

def constsOf (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

mutual

partial def image (c : Name) : SM (Option Name) := do
  if let some r := (← get).img.find? c then return r
  let ov ← read
  if let some t := ov.find? c then
    let r ← match ← image t with
      | some t' => pure t'
      | none => pure t
    modify fun st => { st with img := st.img.insert c (some r) }
    return some r
  if !(`BurnsideOdd).isPrefixOf c then
    modify fun st => { st with img := st.img.insert c none }
    return none
  if (← get).busy.contains c then return none
  modify fun st => { st with busy := st.busy.insert c }
  let env ← getEnv
  let some ci := env.find? c | return none
  let mut need := false
  for d in constsOf ci do
    if d != c then
      if (← image d).isSome then need := true
  if !need then
    modify fun st => { st with img := st.img.insert c none }
    return none
  let r ← copyConst c ci
  modify fun st => { st with img := st.img.insert c r }
  return r

partial def replaceE (e : Expr) : SM Expr := do
  let cs := e.getUsedConstants
  let mut m : NameMap Name := {}
  for d in cs do
    if let some d' ← image d then m := m.insert d d'
  if m.isEmpty then return e
  return e.replace fun x => match x with
    | .const d ls => (m.find? d).map fun d' => .const d' ls
    | _ => none

partial def copyConst (c : Name) (ci : ConstantInfo) : SM (Option Name) := do
  let newName := copyName c
  if (← getEnv).contains newName then return some newName
  let ty ← replaceE ci.type
  match ci with
  | .thmInfo v =>
    let val ← replaceE v.value
    try
      addDecl (.thmDecl { v with name := newName, type := ty, value := val })
      modify fun st => { st with log := st.log.push s!"ok {c}" }
      return some newName
    catch ex =>
      let msg ← ex.toMessageData.toString
      modify fun st => { st with log := st.log.push s!"FAIL kernel {c}: {msg}" }
      return none
  | .defnInfo v =>
    let val ← replaceE v.value
    try
      addDecl (.defnDecl { v with name := newName, type := ty, value := val })
      modify fun st => { st with log := st.log.push s!"ok def {c}" }
      return some newName
    catch ex =>
      let msg ← ex.toMessageData.toString
      modify fun st => { st with log := st.log.push s!"FAIL kernel def {c}: {msg}" }
      return none
  | _ =>
    modify fun st => { st with log := st.log.push s!"FAIL cannot copy {c} (not a theorem or definition)" }
    return none

end

def checkOverrides (ov : NameMap Name) : SM Unit := do
  for (a, b) in ov.toList do
    let env ← getEnv
    let some ca := env.find? a | continue
    let some _ := env.find? b | continue
    if ca.isThm then
      let ta ← replaceE ca.type
      let some b' ← image a | continue
      let some cb := (← getEnv).find? b' | continue
      unless ← isDefEq ta cb.type do
        modify fun st => { st with log := st.log.push s!"FAIL override type {a} => {b}" }

syntax (name := n37subst) "#n37subst " ident (" with " (ident " => " ident),*)? : command

@[command_elab n37subst] def elabSubst : CommandElab := fun stx => do
  let c ← liftCoreM <| realizeGlobalConstNoOverload stx[1]
  let mut ov : NameMap Name := {}
  if stx[2].getNumArgs > 0 then
    for p in stx[2][1].getSepArgs do
      let a ← liftCoreM <| realizeGlobalConstNoOverload p[0]
      let b ← liftCoreM <| realizeGlobalConstNoOverload p[2]
      ov := ov.insert a b
  liftTermElabM do
    let ((r, _), st) ← ((do
        let r ← image c
        checkOverrides ov
        return (r, ())) : SM _).run ov |>.run {}
    let fails := st.log.filter (·.startsWith "FAIL")
    logInfo m!"copied {st.log.size - fails.size}, failed {fails.size}\n{String.intercalate "\n" fails.toList}\nresult: {r}"

end BurnsideOdd.N37.Subst
