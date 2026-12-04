import BurnsideOdd.Lay15ZH
import BurnsideOdd.Lay15ZF

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert S47h

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem seam_ports (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) (hC : (ctxR T).Axioms)
    {V P L M w a x Q y : Wd m} {kr : ℕ}
    (nr : NonRoot T V) (tight : Tight T V) (Mper : FracPower (V.rotate kr) M)
    (has : a ∈ (ctxR T).Root) (hfw : FracPower a w) (hw : w = x ++ Q ++ y)
    (hQs : S47.Short (ctxR T) (4 * τ) Q)
    (lx : (x.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length)
    (ly : (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length)
    (hshape : FinWide.TurnShapeZ (ctxR T) P L M w a) :
    (τ+1)*a.length ≤ x.length ∧ (τ+1)*a.length ≤ y.length := by
  have aspos : 0 < a.length := (hC.root_primitive _ has).length_pos
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, by rw [hw]⟩
  have hQl : Q.length < 4*τ*a.length := hQs a has Q (List.infix_refl _) fQ
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw]; simp only [List.length_append]
  have hnq : ((36 : ℚ)*τ+17) ≤ n := by exact_mod_cast hn
  have h3 : ((Q.length : ℕ) : ℚ) < 4*(τ:ℚ)*a.length := by exact_mod_cast hQl
  have h4 : ((w.length : ℕ) : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have h5 : (0:ℚ) < a.length := by exact_mod_cast aspos
  have hb : ((n : ℚ) * a.length) < w.length + ((τ:ℚ)+2)*a.length + 2*τ*a.length := by
    rcases hshape with ⟨D₁, D₃, v', E₃, bb, hM, hPs, sD1, sD3, sE3, hbb, fv, lbb, hnw⟩ |
      ⟨p, hPs, sp', hbig⟩ | ⟨E₁, x₁, D₁, t₁, t₂, ρ, hPs, sE1, sD1, hM, s1, s2, fρ, hx1, hbig⟩
    · have fvY : FracPower (V.rotate kr) v' :=
        S71.fracPower_infix Mper (by rw [hM]; exact ⟨D₃, E₃, rfl⟩)
      have hv' : v'.length < (τ+2)*a.length := by
        by_contra! big
        exact not_tight_of_frac T hC nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hbb
          fvY fv (by rw [lbb]; exact big) tight
      rw [ctxR_n, ctxR_τ] at hnw
      have h1 : ((n : ℚ) * a.length) < w.length + v'.length + 2*τ*a.length := by
        exact_mod_cast hnw
      have h2 : ((v'.length : ℕ) : ℚ) < ((τ:ℚ)+2)*a.length := by exact_mod_cast hv'
      linarith
    · rw [ctxR_n, ctxR_τ] at hbig
      have h1 : ((n : ℚ) * a.length) < w.length + 2*τ*a.length := by exact_mod_cast hbig
      have : (0:ℚ) ≤ ((τ:ℚ)+2)*a.length := by positivity
      linarith
    · rw [ctxR_n, ctxR_τ] at hbig
      have h1 : ((n : ℚ) * a.length) < w.length + 2*τ*a.length := by exact_mod_cast hbig
      have : (0:ℚ) ≤ ((τ:ℚ)+2)*a.length := by positivity
      linarith
  have key : ((36 : ℚ)*τ+17) * a.length ≤ n * a.length :=
    mul_le_mul_of_nonneg_right hnq h5.le
  constructor
  · have h6 : ((τ:ℚ)+1)*a.length ≤ x.length := by nlinarith
    exact_mod_cast h6
  · have h6 : ((τ:ℚ)+1)*a.length ≤ y.length := by nlinarith
    exact_mod_cast h6

set_option maxHeartbeats 3200000 in
theorem c46_gen (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15) (hn : 36*τ+17 ≤ n)
    {A B Z L Pu u Su E₂ V a₀ a₁ G P x t w S a v Ys Q y : Wd m}
    {kr pp qe x₁ : ℕ}
    (canA : A ∈ (rankData T (tieCR T) dec).Can)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)))
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ) (tight : Tight T V)
    (tg : TurnG (ctxR T) Ys Z P w S a v) (hAA : P ++ x ++ t <+: A) (hL : L <+: P)
    (hLZ : L <+: Z)
    (ha : a ∈ (ctxR T).Root) (hfw : FracPower a w) (hmax : (ctxR T).MaxOcc P w S)
    (hw : w = x ++ Q ++ y) (hx : (τ+1)*a.length ≤ x.length) (SB : S <:+ B)
    (trL : Turned T (tieCR T) Z Pu u Su) (sideL : (ctxR T).Side E₂) (hSu : Su = E₂ ++ Z.drop pp)
    (hqZ : qe ≤ Z.length) (per : FracPower (V.rotate kr) (S71d.seg Z pp qe))
    (sp1 : S71d.seg Z x₁ (x₁+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 1)
    (sp5 : S71d.seg Z (x₁+4*V.length) (x₁+4*V.length+(w0 a₀ a₁ τ).length) = w0 a₀ a₁ τ)
    (hpx : pp ≤ x₁) (l1 : x₁+3*V.length < L.length)
    (hq : x₁+3*V.length+(w0 a₀ a₁ τ).length ≤ qe)
    (rightLong : ∀ r, Z.drop r <:+ B → pp ≤ r → r ≤ x₁ + 5*V.length → False)
    (rightEmpty : S <:+ Z → x₁ + 5*V.length < Z.length - S.length → False) : False := by
  have hτ : 5 ≤ τ := by omega
  have K0 := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K0.ax
  have hτC : (ctxR T).τ = τ := ctxR_τ T
  have D : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T hC nr data
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have tw : τ*(a₀++a₁).length ≤ (w0 a₀ a₁ τ).length := by
    have := D.t_le; rw [ctxR_τ] at this; exact this
  have wle := D.w_le
  rw [yl] at wle
  have l1p := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  rw [yl] at l1p
  have hwx : x.length ≤ w.length := by rw [hw]; simp only [List.length_append]; omega
  have reclass := turn_reclass T hτ hn hT tg (by
    have : τ*a.length ≤ (τ+1)*a.length := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hZc : Z = (ctxR T).can (P ++ v ++ S) := tg.hB
  have PA : P <+: A := (List.prefix_append P x).trans ((List.prefix_append (P ++ x) t).trans hAA)
  have leftLong : ∀ K, Z.take K <+: A → x₁+3*V.length+(w0 a₀ a₁ τ).length ≤ K → K ≤ qe →
      False := by
    intro K pre hK hKq
    apply c46_left T dec hT hodd h hn canA scan nr data tight trL sideL hSu sp1 hpx (by omega)
      hqZ per pre (by omega) hKq
    intro f z occ hf1 hf2 reach
    obtain ⟨c, hc, fc, -⟩ := occ.root
    have hvl := occ.end_le
    have hve : S71d.seg A f (f + z.length) = z := by
      obtain ⟨P', S', hl, hP'⟩ := occ
      exact S71d.seg_eq hl.1 hP'.symm (by omega)
    obtain ⟨A₁, hA₁⟩ := pre
    have lK : (Z.take K).length = K := by rw [List.length_take]; omega
    have eq : S71d.seg A (x₁+2*V.length) (x₁+3*V.length+(w0 a₀ a₁ τ).length) =
        S71d.seg Z (x₁+2*V.length) (x₁+3*V.length+(w0 a₀ a₁ τ).length) := by
      apply S71d.seg_congr (c := K) _ hK
      rw [← hA₁, List.take_left' lK]
    have fA : FracPower c
        (S71d.seg Z (x₁+2*V.length) (x₁+3*V.length+(w0 a₀ a₁ τ).length)) := by
      rw [← eq]
      apply S71.fracPower_infix fc
      have hs := S71d.seg_sub A (i := f) (j := f + z.length) (i' := x₁+2*V.length)
        (j' := x₁+3*V.length+(w0 a₀ a₁ τ).length) (by omega) (by omega)
      rwa [hve] at hs
    have fY : FracPower (V.rotate kr)
        (S71d.seg Z (x₁+2*V.length) (x₁+3*V.length+(w0 a₀ a₁ τ).length)) :=
      S71.fracPower_infix per (S71d.seg_sub Z (by omega) (by omega))
    have lt := S71b.frac_window_lt hC D.prim D.notRoot D.root (k := 0)
      (by rw [List.rotate_zero]; exact D.powY) hc fY fA
    rw [S71d.length_seg Z (by omega), yl, hτC] at lt
    omega
  rcases reclass with ⟨L', D₁, Xr, hc, hP, sD⟩ | ⟨L', E₃, Rt, hc, hLP, sE, hRt⟩
  ·
    have hZ' : Z = L' ++ Xr := hZc.trans hc
    have L'Z : L' <+: Z := ⟨Xr, hZ'.symm⟩
    have L'P : L' <+: P := ⟨D₁, hP.symm⟩
    obtain ⟨K0, hK0⟩ : ∃ K0, K0 = max L.length L'.length := ⟨_, rfl⟩
    have pre0 : Z.take K0 <+: P := by
      rcases le_total L.length L'.length with hle | hle
      · rw [hK0, max_eq_right hle, ← List.prefix_iff_eq_take.mp L'Z]; exact L'P
      · rw [hK0, max_eq_left hle, ← List.prefix_iff_eq_take.mp hLZ]; exact hL
    obtain ⟨K, hK⟩ : ∃ K, K = min K0 qe := ⟨_, rfl⟩
    have preK : Z.take K <+: P := by
      have e : Z.take K = (Z.take K0).take K := by rw [List.take_take]; congr 1; omega
      rw [e]; exact (List.take_prefix _ _).trans pre0
    by_cases hlong : x₁+3*V.length+(w0 a₀ a₁ τ).length ≤ K
    · exact leftLong K (preK.trans PA) hlong (by omega)
    · push Not at hlong
      obtain ⟨Dd, hD⟩ := preK
      have lK : (Z.take K).length = K := by rw [List.length_take]; omega
      have lL' : L'.length ≤ K := by omega
      have DD : Dd <:+ D₁ := List.suffix_of_suffix_length_le ⟨_, hD⟩ ⟨_, hP.symm⟩ (by
        have e1 := congrArg List.length hD
        have e2 := congrArg List.length hP
        simp only [List.length_append] at e1 e2
        omega)
      have spD : S47.Short (ctxR T) τ Dd := by
        have := FinWide.sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ]) sD
        rw [ctxR_τ] at this
        exact this.infix DD.isInfix
      have preA : Z.take K <+: A := List.IsPrefix.trans ⟨Dd, hD⟩ PA
      apply c46_left T dec hT hodd h hn canA scan nr data tight trL sideL hSu sp1 hpx (by omega)
        hqZ per preA (by omega) (by omega)
      intro f z occ hf1 hf2 reach
      have perA : FracPower (V.rotate kr) (S71d.seg A f (Z.take K).length) := by
        rw [lK]
        obtain ⟨A₁, hA₁⟩ := preA
        have eq : S71d.seg A f K = S71d.seg Z f K := by
          apply S71d.seg_congr (c := K) _ le_rfl
          rw [← hA₁, List.take_left' lK]
        rw [eq]; exact S71.fracPower_infix per (S71d.seg_sub Z (by omega) (by omega))
      exact left_exit_false T hC hτ nr tight hAA hD.symm spD hmax hw ha hfw hx occ
        (by rw [lK]; omega) (by rw [lK]; omega) perA
  ·
    have hZ' : Z = L' ++ E₃ ++ Rt := hZc.trans hc
    have lZ : Z.length = L'.length + E₃.length + Rt.length := by
      rw [hZ']; simp only [List.length_append]
    have L'Z : L' <+: Z := ⟨E₃ ++ Rt, by rw [hZ', List.append_assoc]⟩
    have RtZ : Rt <:+ Z := ⟨L' ++ E₃, hZ'.symm⟩
    have dropRt : Z.drop (L'.length + E₃.length) = Rt := by
      rw [hZ']; exact List.drop_left' (by simp)
    rcases hRt with hRS | ⟨s, hs⟩
    · have RtB : Rt <:+ B := hRS.trans SB
      have dropSuf : ∀ r, L'.length + E₃.length ≤ r → Z.drop r <:+ B := by
        intro r hr
        have e : Z.drop r = (Z.drop (L'.length + E₃.length)).drop (r - (L'.length + E₃.length)) := by
          rw [List.drop_drop]; congr 1; omega
        rw [e, dropRt]; exact (List.drop_suffix _ _).trans RtB
      by_cases hr : L'.length + E₃.length ≤ x₁ + 5*V.length
      · exact rightLong (max (L'.length + E₃.length) pp) (dropSuf _ (le_max_left _ _))
          (le_max_right _ _) (by omega)
      · push Not at hr
        by_cases hl : x₁+3*V.length+(w0 a₀ a₁ τ).length ≤ L'.length
        · obtain ⟨K, hK⟩ : ∃ K, K = min L'.length qe := ⟨_, rfl⟩
          have pre : Z.take K <+: A := by
            have e : Z.take K = (Z.take L'.length).take K := by
              rw [List.take_take]; congr 1; omega
            rw [e, ← List.prefix_iff_eq_take.mp L'Z]
            exact (List.take_prefix _ _).trans (hLP.trans PA)
          exact leftLong K pre (by omega) (by omega)
        · push Not at hl
          have sub : S71d.seg Z (x₁+4*V.length) (x₁+4*V.length+(w0 a₀ a₁ τ).length) <:+: E₃ := by
            have hs := S71d.seg_sub Z (i := L'.length) (j := L'.length + E₃.length)
              (i' := x₁+4*V.length) (j' := x₁+4*V.length+(w0 a₀ a₁ τ).length) (by omega)
              (by omega)
            have e3 : S71d.seg Z L'.length (L'.length + E₃.length) = E₃ := GapMid.seg_eq hZ'
            rwa [e3] at hs
          rw [sp5] at sub
          exact side_noPow T hC sE (List.infix_refl _) data.1
            ((pw_infix_of_le (a₀ ++ a₁) (le_refl τ) a₀).trans sub)
    · rw [hs] at RtZ
      have SZ : S <:+ Z := (List.suffix_append s S).trans RtZ
      have lSZ : S.length ≤ Z.length := SZ.length_le
      by_cases hr : Z.length - S.length ≤ x₁ + 5*V.length
      · have dS : Z.drop (Z.length - S.length) = S := by
          obtain ⟨Z₁, hZ₁⟩ := SZ
          have : Z₁.length = Z.length - S.length := by
            have := congrArg List.length hZ₁; simp only [List.length_append] at this; omega
          rw [← this, ← hZ₁, List.drop_left]
        have suf : ∀ r, Z.length - S.length ≤ r → Z.drop r <:+ B := by
          intro r hr'
          have e : Z.drop r = (Z.drop (Z.length - S.length)).drop (r - (Z.length - S.length)) := by
            rw [List.drop_drop]; congr 1; omega
          rw [e, dS]; exact (List.drop_suffix _ _).trans SB
        exact rightLong (max (Z.length - S.length) pp) (suf _ (le_max_left _ _))
          (le_max_right _ _) (by omega)
      · push Not at hr
        exact rightEmpty SZ hr

set_option maxHeartbeats 3200000 in
theorem c46_core (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15) (hn : 36*τ+17 ≤ n)
    {A B Z L Pu u Su E₂ P₀ u₀ S₂ V a₀ a₁ G P x t w S y a v Ys Q us : Wd m}
    {kr pp qq x₁ : ℕ}
    (canA : A ∈ (rankData T (tieCR T) dec).Can) (canB : B ∈ (rankData T (tieCR T) dec).Can)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)))
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ) (tight : Tight T V)
    (tg : TurnG (ctxR T) Ys Z P w S a v) (hAA : P ++ x ++ t <+: A) (hL : L <+: P)
    (hLZ : L <+: Z)
    (ha : a ∈ (ctxR T).Root) (hfw : FracPower a w) (hmax : (ctxR T).MaxOcc P w S)
    (hw : w = x ++ Q ++ y) (hx : (τ+1)*a.length ≤ x.length) (hy : (τ+1)*a.length ≤ y.length)
    (hBB : us ++ y ++ S <:+ B)
    (trL : Turned T (tieCR T) Z Pu u Su) (sideL : (ctxR T).Side E₂) (hSu : Su = E₂ ++ Z.drop pp)
    (trR : Turned T (tieCR T) Z P₀ u₀ S₂) (sideR : SideBit T (S71d.seg Z qq P₀.length))
    (qP : qq ≤ P₀.length) (hqZ : qq ≤ Z.length)
    (per : FracPower (V.rotate kr) (S71d.seg Z pp qq))
    (sp1 : S71d.seg Z x₁ (x₁+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 1)
    (sp5 : S71d.seg Z (x₁+4*V.length) (x₁+4*V.length+(w0 a₀ a₁ τ).length) = w0 a₀ a₁ τ)
    (sp8 : S71d.seg Z (x₁+7*V.length) (x₁+7*V.length+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 1)
    (hpx : pp ≤ x₁) (l1 : x₁+3*V.length < L.length)
    (hSZ : Z.length < x₁ + 5*V.length + (w0 a₀ a₁ τ).length + S.length)
    (hq : x₁+8*V.length+(w0 a₀ a₁ τ).length ≤ qq) : False := by
  have hτ : 5 ≤ τ := by omega
  have K0 := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K0.ax
  have D : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T hC nr data
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have wle := D.w_le
  rw [yl] at wle
  have l1p := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  rw [yl] at l1p
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have SB : S <:+ B := (List.suffix_append (us ++ y) S).trans hBB
  apply c46_gen T dec hT hodd h hn canA scan nr data tight tg hAA hL hLZ ha hfw hmax hw hx SB
    trL sideL hSu hqZ per sp1 sp5 hpx l1 (by omega)
  · intro r suf hr1 hr2
    have lr : (Z.drop r).length = Z.length - r := List.length_drop ..
    exact c46_right_long T dec hT hodd hτ hn hd canB (R := Z.drop r) (List.drop_suffix _ _) suf
      scan nr tight data trR sideR rfl qP sp8 (by omega) per (by rw [lr]; omega)
      (by rw [lr]; omega)
  · intro SZ hr
    obtain ⟨B₀, hB₀⟩ := hBB
    have spN : S47.Short (ctxR T) τ ([] : Wd m) := by
      have := FinWide.sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ])
        (Or.inl rfl : P719a.SideBitC (ctxR T) ([] : Wd m))
      rw [ctxR_τ] at this; exact this
    exact right_two_false T dec hT hodd hτ hn hd (xs := pp) (ps := []) (B₀ := B₀) (us := us)
      (Ss := S) (R := S) canB SZ (List.suffix_append (us ++ y) S |>.trans ⟨B₀, hB₀⟩) scan nr
      tight data trR sideR rfl qP sp8 (by omega) per (by omega) (by omega) (by omega)
      (by rw [← hB₀]; simp only [List.append_assoc]) rfl spN hmax hw ha hfw hy

end BurnsideOdd.Lay15
