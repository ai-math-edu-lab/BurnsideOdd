import BurnsideOdd.Sp12YCells
import BurnsideOdd.Sp12YCap

namespace BurnsideOdd.Sp12Y
open RankCtx RankR S71 S71b S71c S71d GapMid Sp12X
variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem arm_caps {Z A G W P u S D Y : Wd m} {e : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (pass : Passes (ctxR T) Y) (short : S47.Short (ctxR T) 26 W)
    (scan : Z∈S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (zx : G++W <+: Z) (ax : G++W <+: A)
    (before : P.length≤G.length) (anch : e=0 → G=P++u++D ∧ S47.Short (ctxR T) 12 D)
    (flag : e≤1) (three : CellCap Y W 3) :
    CellCap Y W (2+e) ∧
    ((∀ X∈[Z,A], ∀ b v, G.length≤b → b<G.length+W.length → OccAt (ctxR T) 63 X b v → False) →
      CellCap Y W (1+e)) := by
  obtain ⟨J,ez⟩ := zx
  obtain ⟨K,ea⟩ := ax
  rw [←ez] at scan turn
  rw [←ea] at can
  constructor
  · by_cases off : e=0
    · obtain ⟨rfl,side⟩ := anch off
      simpa only [off,Nat.add_zero] using anchored_three_bound T spec odd hn pass side short scan can turn
    · simpa only [show e=1 by omega] using three
  intro no hit
  obtain ⟨l,r,er⟩ := hit
  have limit {p : ℕ} (hp : p≤W.length) {b : ℕ} {v : Wd m} {X : Wd m} (hx : X∈[Z,A])
      (start : G.length≤b) (stop : b<G.length+p) (oc : OccAt (ctxR T) 63 X b v) : False :=
    no X hx b v start (by omega) oc
  by_cases off : e=0
  · have ww : W=l++Y++Y++r := by simpa [off,GapMid.pw,List.append_assoc] using er.symm
    have sh : S47.Short (ctxR T) 26 (l++Y++Y) :=
      fun c hc z hz f => short c hc z (hz.trans (ww ▸ (List.prefix_append _ _).isInfix)) f
    have eq (H : Wd m) : G++W++H=G++l++Y++Y++(r++H) := by rw [ww]; simp only [List.append_assoc]
    obtain ⟨eg,side⟩ := anch off
    rw [eq,eg] at scan can turn
    apply anchored_two T spec odd hn pass side sh scan can turn
    intro H mem b v lo hi oc
    obtain rfl | rfl : H=r++J ∨ H=r++K := by simpa using mem
    all_goals
      rw [←eg,←eq] at oc
      rw [←eg] at lo hi
      have len := congrArg List.length ww
      simp only [List.length_append] at len hi
      first
      | rw [ez] at oc; exact no Z (by simp) b v lo (by omega) oc
      | rw [ea] at oc; exact no A (by simp) b v lo (by omega) oc
  · have ww : W=l++Y++Y++Y++r := by simpa [show e=1 by omega,GapMid.pw,List.append_assoc] using er.symm
    have eq (H : Wd m) : G++W++H=(G++l)++Y++Y++Y++(r++H) := by rw [ww];simp only [List.append_assoc]
    apply clipped_three T spec odd hn (Z:=Z) (A:=A) (ez.symm.trans (eq J)) (ea.symm.trans (eq K)) pass
      (ez ▸ scan) (ea ▸ can) (ez ▸ turn) (by simp only [List.length_append];omega)
    intro X hx b v left right oc
    have len := congrArg List.length ww
    simp only [List.length_append] at len left right
    exact no X hx b v (by omega) (by omega) oc

end BurnsideOdd.Sp12Y
