import BurnsideOdd.AlignE
import BurnsideOdd.RouteB36C
import BurnsideOdd.RouteB36B

namespace BurnsideOdd.Align36

open Lean Meta Elab Command N37.Weak

private def alignedName (c : Name) : Name :=
  c.replacePrefix `BurnsideOdd.Align `BurnsideOdd.Align36

private def lowerCopy? (env : Environment) (c : Name) : Option Name := Id.run do
  if `BurnsideOdd.Align |>.isPrefixOf c then
    return if env.contains (alignedName c) then some (alignedName c) else none
  let suffix := ((privateToUserName? c).getD c).replacePrefix `BurnsideOdd .anonymous
  let subst := ([N37.Subst.copyName c, `BurnsideOdd.RouteB36.S ++ suffix].find? env.contains).getD c
  return [N37.Weak.baseName subst,
    `BurnsideOdd.RouteB36.W ++ subst.replacePrefix `BurnsideOdd .anonymous].find? env.contains

local elab "#align36 " src:ident : command => liftTermElabM do
  let c ← realizeGlobalConstNoOverloadWithInfo src
  let .thmInfo th ← getConstInfo c | throwError "Expected a theorem"
  let env ← getEnv
  let mut overrides : NameMap Name := {}
  let mut fixed : NameSet := {}
  for dep in th.value.getUsedConstants do
    if let some dst := lowerCopy? env dep then
      overrides := overrides.insert dep dst
    else
      fixed := fixed.insert dep
  let cfg : Cfg := { target := 18, overrides }
  let (result, st) ← ((goBinders th.type th.value #[]).run cfg).run { cur := c, notStrong := fixed }
  let some (ty, pf) := result | throwError "{String.intercalate "\n" st.log.toList}"
  addDecl (.thmDecl { th with name := alignedName c, type := ty, value := ← instantiateMVars pf })

set_option maxHeartbeats 0

#align36 BurnsideOdd.Align.oldWindowLN
#align36 BurnsideOdd.Align.left_facts
#align36 BurnsideOdd.Align.freeCrossB8STightE_holds

#align36 BurnsideOdd.Align.window_cls8CE

open Align RunCls in
theorem freeCrossB8CE_of_STightE {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))
    (dec : Wd m → Wd m → Dec10 m) (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 16 ≤ K)
    (H : FreeCrossB8STightE T dec d K) : FreeCrossB8CE T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hch hFW
    hSt hs₁ hs₂ hUW p0 p1 p2 p3
  rcases hch with hm | ht
  · exact RouteB36.W.RouteB36.S.RunCls.freeCrossB8M_holds T dec hk hT hodd hτ hn hd (by omega)
      A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hm hFW
      hSt.1 hs₁ hs₂ hUW p0 p1 p2 p3
  · by_cases hP : A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d)
    · exact RouteB36.W.RouteB36.S.RunCls.freeCrossB8P_holds T dec hk hT hodd hτ hn hd hK
        A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hP hFW
        hSt.1 hs₁ hs₂ hUW p0 p1 p2 p3
    · have hmτ := tight_mm T ht hFW.2.2.1
      subst hmτ
      exact H A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W ht hP hFW
        hSt hs₁ hs₂ hUW p0 p1 p2 p3

#align36 BurnsideOdd.Align.gapMid_cls8C38E
#align36 BurnsideOdd.Align.gapMidAct_cls8C38E
#align36 BurnsideOdd.Align.gapMidAct_cls_rank2_8C38E
#align36 BurnsideOdd.Align.infinite_of_runCls8C38E
#align36 BurnsideOdd.Align.infinite_of_freeCrossB8CE_d38
#align36 BurnsideOdd.Align.infinite_of_tightSE_count_d38

end BurnsideOdd.Align36
