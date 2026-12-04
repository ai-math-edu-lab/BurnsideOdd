import BurnsideOdd.Lay15ZL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in
theorem c46_abs (hT : T.toTower.RelSpecUpTo k) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A B Z L V a₀ a₁ G P w S a v Ys : Wd m} {kr thr mc rthr : ℕ}
    (data : R78Data T V a₀ a₁ G kr τ)
    (tg : TurnG (ctxR T) Ys Z P w S a v) (hτw : τ*a.length ≤ w.length)
    (PA : P <+: A) (hL : L <+: P) (hLZ : L <+: Z) (SB : S <:+ B)
    (spc : S71d.seg Z mc (mc+(w0 a₀ a₁ τ).length) = w0 a₀ a₁ τ)
    (hthr : thr ≤ mc) (hmc : mc + (w0 a₀ a₁ τ).length ≤ rthr)
    (leftLong : ∀ K, Z.take K <+: A → thr ≤ K → False)
    (leftShort : ∀ K D, P = Z.take K ++ D → S47.Short (ctxR T) τ D → L.length ≤ K → K < thr →
      False)
    (rightLong : ∀ r, Z.drop r <:+ B → r ≤ rthr → False)
    (rightEmpty : S <:+ Z → rthr < Z.length - S.length → False) : False := by
  have K0 := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K0.ax
  have reclass := turn_reclass T hτ hn hT tg hτw
  have hZc : Z = (ctxR T).can (P ++ v ++ S) := tg.hB
  rcases reclass with ⟨L', D₁, Xr, hc, hP, sD⟩ | ⟨L', E₃, Rt, hc, hLP, sE, hRt⟩
  · have hZ' : Z = L' ++ Xr := hZc.trans hc
    have L'Z : L' <+: Z := ⟨Xr, hZ'.symm⟩
    have L'P : L' <+: P := ⟨D₁, hP.symm⟩
    obtain ⟨K, hK⟩ : ∃ K, K = max L.length L'.length := ⟨_, rfl⟩
    have pre : Z.take K <+: P := by
      rcases le_total L.length L'.length with hle | hle
      · rw [hK, max_eq_right hle, ← List.prefix_iff_eq_take.mp L'Z]; exact L'P
      · rw [hK, max_eq_left hle, ← List.prefix_iff_eq_take.mp hLZ]; exact hL
    by_cases hlong : thr ≤ K
    · exact leftLong K (pre.trans PA) hlong
    · push Not at hlong
      obtain ⟨Dd, hD⟩ := pre
      have lZK : K ≤ Z.length := by
        have := hLZ.length_le; have := L'Z.length_le; omega
      have lK : (Z.take K).length = K := by rw [List.length_take]; omega
      have DD : Dd <:+ D₁ := List.suffix_of_suffix_length_le ⟨_, hD⟩ ⟨_, hP.symm⟩ (by
        have e1 := congrArg List.length hD
        have e2 := congrArg List.length hP
        simp only [List.length_append] at e1 e2
        omega)
      have spD : S47.Short (ctxR T) τ Dd := by
        have := FinWide.sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ]) sD
        rw [ctxR_τ] at this
        exact this.infix DD.isInfix
      exact leftShort K Dd hD.symm spD (by omega) hlong
  · have hZ' : Z = L' ++ E₃ ++ Rt := hZc.trans hc
    have L'Z : L' <+: Z := ⟨E₃ ++ Rt, by rw [hZ', List.append_assoc]⟩
    have RtZ : Rt <:+ Z := ⟨L' ++ E₃, hZ'.symm⟩
    have lZ : Z.length = L'.length + E₃.length + Rt.length := by
      rw [hZ']; simp only [List.length_append]
    have dropRt : Z.drop (L'.length + E₃.length) = Rt := by
      rw [hZ']; exact List.drop_left' (by simp)
    rcases hRt with hRS | ⟨s, hs⟩
    · by_cases hr : L'.length + E₃.length ≤ rthr
      · exact rightLong _ (by rw [dropRt]; exact hRS.trans SB) hr
      · push Not at hr
        by_cases hl : thr ≤ L'.length
        · exact leftLong L'.length (by rw [← List.prefix_iff_eq_take.mp L'Z]; exact hLP.trans PA) hl
        · push Not at hl
          have sub : S71d.seg Z mc (mc+(w0 a₀ a₁ τ).length) <:+: E₃ := by
            have hs := S71d.seg_sub Z (i := L'.length) (j := L'.length + E₃.length)
              (i' := mc) (j' := mc+(w0 a₀ a₁ τ).length) (by omega) (by omega)
            have e3 : S71d.seg Z L'.length (L'.length + E₃.length) = E₃ := GapMid.seg_eq hZ'
            rwa [e3] at hs
          rw [spc] at sub
          exact side_noPow T hC sE (List.infix_refl _) data.1
            ((pw_infix_of_le (a₀ ++ a₁) (le_refl τ) a₀).trans sub)
    · rw [hs] at RtZ
      have SZ : S <:+ Z := (List.suffix_append s S).trans RtZ
      have lSZ : S.length ≤ Z.length := SZ.length_le
      by_cases hr : Z.length - S.length ≤ rthr
      · have dS : Z.drop (Z.length - S.length) = S := by
          obtain ⟨Z₁, hZ₁⟩ := SZ
          have : Z₁.length = Z.length - S.length := by
            have := congrArg List.length hZ₁; simp only [List.length_append] at this; omega
          rw [← this, ← hZ₁, List.drop_left]
        exact rightLong _ (by rw [dS]; exact SB) hr
      · push Not at hr
        exact rightEmpty SZ hr

set_option maxHeartbeats 1600000 in
theorem right_turn_side_of (hC : (ctxR T).Axioms) {Z L M Y w G a : Wd m} {pp qq i j : ℕ}
    (Dp : Loc4.PatD (ctxR T) Y w G a)
    (rightS : RightS T Z L M pp qq) (hpq : pp < qq) (hLM : L.length + M.length < qq)
    (hi : pp ≤ i) (hij : i ≤ j) (hj : j ≤ qq) (hqZ : qq ≤ Z.length)
    (big : Y.length + τ * a.length ≤ j - i)
    (per : FracPower Y (S71d.seg Z i j)) :
    ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length ∧ SideBit T (S71d.seg Z qq P.length) := by
  rcases rightS with ⟨P₁,u,S,tr,hs,hpos⟩ | hh | hh
  · have hpP : pp < P₁.length := by
      rcases hpos with hle | ⟨h1,h2,cc,hcc,fcc⟩
      · omega
      · by_contra! hP
        have sub : S71d.seg Z i j <:+: S71d.seg Z P₁.length qq := S71d.seg_sub Z (by omega) hj
        have fc : FracPower cc (S71d.seg Z i j) := S71.fracPower_infix fcc sub
        have lt := S71b.frac_window_lt hC Dp.prim Dp.notRoot Dp.root (k := 0)
          (by rw [List.rotate_zero]; exact Dp.powY) hcc per fc
        rw [S71d.length_seg Z (by omega), ctxR_τ] at lt
        omega
    exact ⟨P₁, u, S, tr, (hs hpP).1, (hs hpP).2⟩
  · omega
  · omega

end BurnsideOdd.Lay15
