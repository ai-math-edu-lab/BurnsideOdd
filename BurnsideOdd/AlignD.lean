import BurnsideOdd.AlignC
import BurnsideOdd.RunClsIB
import BurnsideOdd.AlignB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Align

open RankCtx Ind S71 S71b S71c L510 GapMid L718 RunCls

section Left

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem left_facts (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr mm N : ℕ} {L₁ R₁ X L₀ M R₀ : Wd m}
    {s₀ s₁ s₃ pp qq : ℕ} {S₀ S₁ : Wd m}
    (hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ M R₀)
    (hStE : StretchE T (RankR.tieCR T) X L₀ M (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁)
    (hs₁ : s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) :
    let q₀ := off T (RankR.tieCR T) dec A'' E B'' + L₁.length
    let q₁ := q₀ + N * V.length
    ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 <:+:
        S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'') (min (max s₀ q₀) q₁) (min (max s₁ q₀) q₁) := by
  intro q₀' q₁'
  obtain ⟨hI, hV, hR, hw, hX, hanc, hcZ, hl⟩ := hFW
  obtain ⟨hSt, hside⟩ := hStE
  obtain ⟨h01, h3C, hpq, hqX, hrep, hS₀, -, -, -⟩ := hSt
  dsimp only [Cw, q0] at hrep hcZ hl h3C
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - d) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : ((7 * τ + 4 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have ha : a₀ ++ a₁ ∈ (RankR.ctxR T).Root := hR.1
  have hne : a₀ ++ a₁ ≠ [] := by
    intro h; exact hR.2.1 (List.append_eq_nil_iff.1 h).2
  have hnil := pw_nil_free (τ := τ) (a := a₀ ++ a₁) hne (by omega)
  have hA0 : GapMid.pw (a₀ ++ a₁) τ <+: GapMid.pw (a₀ ++ a₁) mm ++ a₀ := by
    have e : GapMid.pw (a₀ ++ a₁) mm = GapMid.pw (a₀ ++ a₁) τ ++ GapMid.pw (a₀ ++ a₁) (mm - τ) := by
      rw [← GapMid.pw_add]
      congr 1
      have := hR.2.2.1
      omega
    rw [e, List.append_assoc]
    exact List.prefix_append _ _
  have hsideS : ¬ GapMid.pw (a₀ ++ a₁) τ <:+: S₀ := by
    rcases hS₀ with rfl | ⟨D, hD, hSD⟩
    · exact hnil
    · exact side_noPow T hC hD hSD ha
  have hY : V.rotate kr = (GapMid.pw (a₀ ++ a₁) mm ++ a₀) ++ X₁ := hR.2.2.2.1
  have hYpos : 0 < (V.rotate kr).length := (S71.primitive_rotate hV.1 kr).length_pos
  have D := Loc4.patD_rotV T hC hV hR
  have hwy := D.w_le
  have ht' : τ * (a₀ ++ a₁).length ≤ (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length := by
    have := D.t_le; rwa [RankR.ctxR_τ] at this
  have hAl : (GapMid.pw (a₀ ++ a₁) τ).length = τ * (a₀ ++ a₁).length := GapMid.length_pw _ _
  have hXe := hanc.1
  have hL₀ := hanc.2.1
  subst hXe
  have hLA : L₀ <+: A := hL₀.trans hI.1.2.2.1
  have hq1C : off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length ≤
      (cZ T (RankR.tieCR T) dec A'' E B'').length := by
    have e := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
    have hm : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
        P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
    rw [hm, hw] at e
    have hoff : off T (RankR.tieCR T) dec A'' E B'' =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
    have hl' := congrArg List.length e
    simp only [List.length_append, length_pw] at hl'
    rw [hoff]; omega
  generalize hCw : cZ T (RankR.tieCR T) dec A'' E B'' = Cw at hl hq1C hrep hcZ h3C
  generalize hq₀ : off T (RankR.tieCR T) dec A'' E B'' + L₁.length = q₀ at hl hq1C
  generalize hq₁ : q₀ + N * V.length = q₁ at hl hq1C
  have hXlen : (L₀ ++ M ++ R₀).length = L₀.length + M.length + R₀.length := by
    simp only [List.length_append]
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = WinLow.cut1 L₀ pp qq := ⟨_, rfl⟩
  rw [← hc₁] at hs₁
  have hc1a : pp ≤ c₁ := by rw [hc₁]; unfold WinLow.cut1; omega
  have hc1b : c₁ ≤ qq := by rw [hc₁]; unfold WinLow.cut1; omega
  have hc1c : pp < c₁ → c₁ ≤ L₀.length ∧ pp < qq := by
    intro h; rw [hc₁] at h ⊢; unfold WinLow.cut1 at h ⊢; omega
  have e0 : S71d.seg Cw s₀ s₁ = S₀ ++ S71d.seg (L₀ ++ M ++ R₀) pp c₁ := by
    have e1 := GapMid.seg_append (L₀ ++ M ++ R₀) hc1a hc1b hqX
    have hrep' : S71d.seg Cw s₀ s₃ = (S₀ ++ S71d.seg (L₀ ++ M ++ R₀) pp c₁) ++
        (S71d.seg (L₀ ++ M ++ R₀) c₁ qq ++ S₁) := by
      rw [hrep, ← e1]; simp only [List.append_assoc]
    obtain ⟨sA, -⟩ := GapMid.seg_split Cw _ _ h01 h3C hrep'
    rw [List.length_append, GapMid.length_seg (L₀ ++ M ++ R₀) hc1a (by omega)] at sA
    rw [hs₁]; exact sA
  have hg₁ : c₁ ≤ (L₀ ++ M ++ R₀).length := by omega
  have hturn : pp < c₁ → ∃ P u S E₂, GapMid.Turned T (RankR.tieCR T) (L₀ ++ M ++ R₀) P u S ∧
      (RankR.ctxR T).Side E₂ ∧ S = E₂ ++ (L₀ ++ M ++ R₀).drop pp ∧
      (P ++ u ++ E₂).length = pp := by
    intro h
    obtain ⟨hc, hpq'⟩ := hc1c h
    obtain ⟨P, u, S, E₂, hTu, hE₂, hS⟩ := hside (by omega) hpq'
    refine ⟨P, u, S, E₂, hTu, hE₂, hS, ?_⟩
    have hlz := congrArg List.length hTu.1.1
    rw [hS] at hlz
    simp only [List.length_append, List.length_drop] at hlz ⊢
    omega
  have hold : ∀ x, pp ≤ x →
      x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length ≤ c₁ →
      L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 ++
        (L₀ ++ M ++ R₀).drop (x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
        b + v.length < x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length → False) →
      False := by
    intro x hx hxe hZx hno
    have hP6 : 0 < (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length := by
      rw [GapMid.length_pat]; omega
    obtain ⟨P, u, S, E₂, hTu, -, -, hPE⟩ := hturn (by omega)
    have hPE' := hPE
    simp only [List.length_append] at hPE'
    obtain ⟨hc, -⟩ := hc1c (by omega)
    exact oldWindowL6 T dec hT hodd hτ hn hκ hI.1.1 hLA hX hV hR hTu (by omega) (by omega) hZx hno
  have holdS : ∀ δ, 0 < δ → δ < (GapMid.pw (a₀ ++ a₁) τ).length →
      pp + ((V.rotate kr).drop δ ++ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length ≤ c₁ →
      L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take pp ++
        ((V.rotate kr).drop δ ++ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5) ++
        (L₀ ++ M ++ R₀).drop (pp + ((V.rotate kr).drop δ ++
          Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → pp < b →
        b + v.length < pp + ((V.rotate kr).drop δ ++
          Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length → False) → False := by
    intro δ hδ0 hδ hxe hZx hno
    have hTl := length_tail (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) δ
    have hδY : δ ≤ (V.rotate kr).length := by omega
    obtain ⟨P, u, S, E₂, hTu, hE₂, hS, hPE⟩ := hturn (by omega)
    obtain ⟨hc, -⟩ := hc1c (by omega)
    have hPE' := hPE
    simp only [List.length_append] at hPE'
    refine oldWindowLN T dec hT hodd hτ hn hκ hI.1.1 hLA hX hV hR hTu (δ := δ) hδY (by omega)
      (by omega) hZx hno ?_
    intro b v hov hb
    have hdrop : (L₀ ++ M ++ R₀).drop pp = ((V.rotate kr).drop δ ++
        Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5) ++
        (L₀ ++ M ++ R₀).drop (pp + ((V.rotate kr).drop δ ++
          Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length) := by
      conv_lhs => rw [hZx]
      rw [List.append_assoc, List.drop_left' (by rw [List.length_take]; omega)]
    have hZ5 : L₀ ++ M ++ R₀ = P ++ u ++ E₂ ++ ((V.rotate kr).drop δ ++
        Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5) ++
        (L₀ ++ M ++ R₀).drop (pp + ((V.rotate kr).drop δ ++
          Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length) := by
      have e := hTu.1.1
      rw [hS, hdrop] at e
      refine e.trans ?_
      simp only [List.append_assoc]
    have hu : OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) P.length u :=
      ⟨P, S, hTu.1, rfl⟩
    have hnb := near_bound hC (by rw [RankR.ctxR_τ]; omega) (by rw [RankR.ctxR_S, RankR.ctxR_τ])
      (by rw [RankR.ctxR_τ]; omega) D hδY (by rw [RankR.ctxR_τ]; omega) hZ5 hu hE₂ hov
      (by rw [hPE]; exact hb)
    rw [hPE] at hnb
    exact hnb
  have hqq : q₀ ≤ q₁ := by omega
  obtain ⟨t₀, ht₀, a00, a01, a02, a03, a04⟩ := clip_exists hqq s₀
  obtain ⟨t₁, ht₁, aMid, a11, a12, aUpper, aTop⟩ := clip_exists hqq s₁
  have c0 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 <:+: S71d.seg Cw t₀ t₁ :=
    left_sideN T hY hYpos hA0 hsideS e0 hg₁
      (clip_pair a00 a01 a02 a03 a04 aMid a11 a12 aUpper aTop) a00 a11 (by omega) hl hold holdS
  subst ht₀ ht₁ hq₁ hq₀ hCw
  exact c0

end Left

section Both

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def FreeCrossB8STightE (d K : ℕ) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m)
    (s₀ s₁ s₂ s₃ pp qq : ℕ) (S₀ S₁ U W : Wd m),
    Tight T V →
    A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) →
    FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr τ N L₁ R₁ X L₀ Mm R₀ →
    StretchE T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁ →
    s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)) →
    s₂ = s₁ + (WinLow.cut2 L₀ Mm pp qq - WinLow.cut1 L₀ pp qq) →
    Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ W →
    min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤ U.length →
    U.length < min (max s₁ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) →
    min (max s₂ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) <
      U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length →
    U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length ≤
      min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) → False

theorem freeCrossB8STightE_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 18 ≤ K) :
    FreeCrossB8STightE T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W _ _ hFW hStE
    hs₁ hs₂ hUW p0 _ _ p3
  have hSt := hStE.1
  obtain ⟨g₀, g₁, h₀, h₁, Xp, e0, hg₁, hgT, hF, e1, hXp, hh₀, hhT⟩ :=
    WinLow.assembleSpace3 T (RankR.tieCR T) hFW.2.2.2.2.2.1.1 hSt.1 hSt.2.1 hSt.2.2.1
      hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2 hs₁ hs₂
  have hLay : Layout T X L₀ Mm (Cw T dec A'' E B'') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ :=
    ⟨e0, hSt.2.2.2.2.2.1, hg₁, hgT, hF, e1, hSt.2.2.2.2.2.2.1, hXp, hh₀, hhT⟩
  obtain ⟨-, cM, c1⟩ := side_facts T dec hk hT hodd hτ hn hd hFW hLay
  have c0 := left_facts T dec hk hT hodd hτ hn hd hFW hStE hs₁
  exact cross_core2 (a := 6) (b := 3) (c := 7) hFW.2.2.1.2.2.2.1 hUW (by omega) p0 p3 c0 cM c1

end Both

end Align

end BurnsideOdd
