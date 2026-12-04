import BurnsideOdd.SeamOv

namespace BurnsideOdd.R557

open Lean Meta Elab Command

private partial def atFloor (src : Name) :
    StateRefT (NameMap (Option Name)) TermElabM (Option Name) := do
  if let some old := (← get).find? src then return old
  unless (`BurnsideOdd).isPrefixOf src do return none
  let cfg : N37.Weak.Cfg := { coef := 36, newCoef := 36, target := 17 }
  let rlx : NameMap (Nat × Nat × Nat × Nat) := {}
  let rx := (18, 8, 18, 7)
  let rlx := (rlx.insert `BurnsideOdd.N37.W.N37.S.N37.seam_dataWB rx).insert
    `BurnsideOdd.N37.W.N37.S.N37.seamProd_holdsW_atB rx
  let cfg := { cfg with rlx }
  let ci ← getConstInfo src
  let ((matchFloor, strong), _) ← ((forallTelescope ci.type fun xs _ => do
    let mut found := false
    let mut strong := false
    for x in xs do
      let ty ← inferType x
      if let some special := rlx.get? src then
        if (← N37.Weak.relaxLhs? (some special) (mkConst ``Nat) ((ty.getAppArgs)[2]?.getD ty)).isSome then
          found := true
          strong := true
      if (← N37.Weak.weakenTy? ty).isSome then
        found := true
        let (_,args) := ty.getAppFnArgs
        let (_,lhs) := args[2]!.getAppFnArgs
        if N37.Weak.natLit? lhs.back! == some 18 then strong := true
    return (found, strong) : N37.Weak.WM (Bool × Bool)).run cfg).run {}
  modify (·.insert src none)
  unless matchFloor do return none
  unless strong do
    modify (·.insert src (some src))
    return some src
  let dst := `BurnsideOdd.R557.Floor ++ src.replacePrefix `BurnsideOdd .anonymous
  if (← getEnv).contains dst then
    modify (·.insert src (some dst))
    return some dst
  let some v := ci.value? (allowOpaque := true) | throwError "Missing value of {src}"
  let mut overrides : NameMap Name := {}
  for dep in v.getUsedConstants do
    if let some name ← atFloor dep then overrides := overrides.insert dep name
  let unchanged := v.getUsedConstants.foldl (init := ({} : NameSet)) fun acc dep =>
    if overrides.contains dep then acc else acc.insert dep
  let (res, st) ← ((withLCtx {} #[] (N37.Weak.goBinders ci.type v #[]) : N37.Weak.WM _).run
    {cfg with overrides}).run {cur := src, rx := rlx.get? src, notStrong := unchanged}
  let some (ty,pf) := res | throwError "{src}: {String.intercalate "\n" (st.log.toList.take 4)}"
  addDecl (.thmDecl {name := dst, levelParams := ci.levelParams, type := ty, value := ← instantiateMVars pf})
  modify (·.insert src (some dst))
  return some dst

local elab "#floor557 " src:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo src
  let _ ← (atFloor name).run {}

set_option maxHeartbeats 0 in
#floor557 BurnsideOdd.N37.W.N37.S.NLow2.infinite_of_mid7''

set_option maxHeartbeats 0 in
#floor557 BurnsideOdd.N37.W.N37.S.LetterY6.gapMidAct_rank2_of_r78''

end BurnsideOdd.R557
