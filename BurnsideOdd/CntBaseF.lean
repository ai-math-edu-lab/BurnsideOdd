import BurnsideOdd.N37D
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Qify
import BurnsideOdd.P725B
import BurnsideOdd.CntMid
import BurnsideOdd.ZoneL
import BurnsideOdd.CertPos
import BurnsideOdd.P719Count
import BurnsideOdd.Cnt11
import BurnsideOdd.CntMidE
import BurnsideOdd.Toggle

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CntBaseF

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem turned_root_len (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length) {u : Wd m}
    (hu : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) u)
    {w r : Wd m} (hw : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) w)
    (hr : r ∈ (RankR.ctxR T).Root) (hfr : FracPower r w)
    {ρ : Wd m} (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ u) :
    r.length = ρ.length := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  obtain ⟨P, x, k', y, S, b, h0⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨w1, c1, ho1, hle1, hcov1, hc1, hfc1, hcl1⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h0
  have ew : w1 = u := OccAt.unique ho1 hu
  subst ew
  have hu1 : ((RankR.ctxR T).τ + 1) * c1.length ≤ w1.length := by
    rw [hττ, hcl1]; omega
  have e1 : ρ.length = c1.length := hC.root_length_eq hc1 hρ hfc1 hfρ hu1
  obtain ⟨hPl, hlj⟩ := TState.ofWord_occ hC HX h0
  have hoj : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) (x ++ k' ++ y) :=
    ⟨P, S, hlj, hPl⟩
  have ewx : w = x ++ k' ++ y := OccAt.unique hw hoj
  subst ewx
  obtain ⟨-, hbr, hfb, hbk⟩ := occAux_data _ _ _ h0
  have hb1 : ((RankR.ctxR T).τ + 1) * b.length ≤ (x ++ k' ++ y).length := by
    simp only [List.length_append]; omega
  have e2 : r.length = b.length := hC.root_length_eq hbr hr hfb hfr hb1
  omega

set_option maxHeartbeats 2000000 in
theorem neartop_eqlen (hk : 1 ≤ k) (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (dec : Wd m → Wd m → Dec10 m) {d : ℕ}
    (hdn : 2 * (2 * τ + d) + 10 * τ + 4 ≤ n) {A B A'' E B'' X L₀ Mm R₀ : Wd m}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hanc : AnchorD T d A'' E B'' X L₀ Mm R₀) {x x' : ℕ} {w w' a a' : Wd m} (hlt : x < x')
    (o : OccAt (RankR.ctxR T) (5 * τ + 3) X x w) (ha : a ∈ (RankR.ctxR T).Root)
    (hf : FracPower a w) (hb : n * a.length < w.length + (13 * τ + 6) * a.length)
    (o' : OccAt (RankR.ctxR T) (5 * τ + 3) X x' w') (ha' : a' ∈ (RankR.ctxR T).Root)
    (hf' : FracPower a' w') (hb' : n * a'.length < w'.length + (13 * τ + 6) * a'.length)
    (hl : a'.length = a.length) : False := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have H := N37.hyp_tieCRB T hτ (by omega) hodd hT
  have hsub : (RankR.rankData T (RankR.tieCR T) dec).Can ⊆
      S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) := by
    rw [N37.S.RankR.Can_eq_range T (RankR.tieCR T) dec H]
    rintro _ ⟨Y, rfl⟩
    obtain ⟨hY1, -⟩ := H.lamForm_spec Y
    exact H.lem519 _ (H.lam_mu hY1)
  obtain ⟨hXe, hL, hR, hbr⟩ := hanc
  obtain ⟨⟨hAc, hBc, hA''A, hB''B, hFree, -⟩, -, -⟩ := hI
  have hAb := (hsub hAc).2
  have hBb := (hsub hBc).2
  have hnq : (36 * (τ : ℚ) + 16) ≤ n := by exact_mod_cast hn
  have hτq : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  have hκ0 : (0 : ℚ) ≤ (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 := by linarith
  have hκ : (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + (((RankR.ctxR T).τ + 1 : ℕ) : ℚ) ≤
      (n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ) := by
    rw [hττ]; push_cast; linarith
  have hdq : ((2 * τ + d : ℕ) : ℚ) ≤ (n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ) := by
    have : 2 * τ + d + (13 * τ + 6) ≤ n := by omega
    have h' : ((2 * τ + d + (13 * τ + 6) : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast this
    push_cast at h' ⊢; linarith
  have hM : ∀ c w a, OccAt (RankR.ctxR T) (5 * τ + 3) X c w → a ∈ (RankR.ctxR T).Root →
      FracPower a w → ((n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ)) * a.length < w.length →
      L₀.length ≤ c → c + w.length ≤ L₀.length + Mm.length → False := by
    intro c w a ho ha hf hbig h1 h2
    have hin := occ_inside hXe ho h1 h2
    rcases hbr with ⟨-, -, hME, -⟩ | ⟨-, r, r', x', y', a', -, -, -, -, -, -, -, -, hsh, -⟩
    · obtain ⟨a1, ha1, hf1, hθa1⟩ := ho.root
      have hal := (hC.root_primitive a1 ha1).length_pos
      have hle : (τ + 1) * a1.length ≤ w.length := by
        have : (τ + 1) * a1.length ≤ (5 * τ + 3) * a1.length :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact E_noPow T hk (by omega) hC hFree ha1
        (by rw [← hME]; exact (pow_infix_of_frac hal hf1 hle).trans hin)
    · have hs1 := hsh a ha w hin hf
      have h3 : ((w.length : ℕ) : ℚ) < (((2 * τ + d) * a.length : ℕ) : ℚ) := by
        exact_mod_cast hs1
      have hap : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_right hdq hap
      push_cast at h3 hbig hm
      linarith
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  have hbq : ((n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ)) * a.length < w.length := by
    have : ((n * a.length : ℕ) : ℚ) < ((w.length + (13 * τ + 6) * a.length : ℕ) : ℚ) := by
      exact_mod_cast hb
    push_cast at this ⊢; linarith
  have hbq' : ((n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ)) * a'.length < w'.length := by
    have : ((n * a'.length : ℕ) : ℚ) < ((w'.length + (13 * τ + 6) * a'.length : ℕ) : ℚ) := by
      exact_mod_cast hb'
    push_cast at this ⊢; linarith
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := CntMid.neartop_pair hC hXe (hL.trans hA''A).isInfix
    (hR.trans hB''B).isInfix hAb hBb hκ0 hκ hM o o' ha hf ha' hf' hbq hbq' hlt
  have pin : 2 * (L₀.length - x) ≤ (n + 6 * τ + 2) * a.length := by
    have h' : ((2 * (L₀.length - x) : ℕ) : ℚ) ≤ (((n + 6 * τ + 2) * a.length : ℕ) : ℚ) := by
      push_cast at p5 ⊢
      have hap : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h'
  have pin' : 2 * (x' + w'.length - (L₀.length + Mm.length)) ≤ (n + 6 * τ + 2) * a'.length := by
    have h' : ((2 * (x' + w'.length - (L₀.length + Mm.length)) : ℕ) : ℚ) ≤
        (((n + 6 * τ + 2) * a'.length : ℕ) : ℚ) := by
      push_cast at p6 ⊢
      have hap : (0 : ℚ) ≤ a'.length := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h'
  rw [hl] at pin' hb'
  have m1 : (36 * τ + 16) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hn
  have e1 : (n + 6 * τ + 2) * a.length = n * a.length + 6 * (τ * a.length) + 2 * a.length := by
    ring
  have e2 : (13 * τ + 6) * a.length = 13 * (τ * a.length) + 6 * a.length := by ring
  have e3 : (36 * τ + 16) * a.length = 36 * (τ * a.length) + 16 * a.length := by ring
  have e5 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  have q1 : L₀.length + 2 * (τ * a.length) + a.length + 1 ≤ x + w.length := by omega
  have q1' : x' + 2 * (τ * a.length) + a.length + 1 ≤ L₀.length + Mm.length := by omega
  have ov := S71c.OccAt.overlap_sameRoot hC o o' hlt ha hf hf' hl
  rcases hbr with ⟨-, -, hME, -⟩ | ⟨-, r, r', y₁, y₂, a₀, -, -, -, -, -, -, -, -, -, hForm⟩
  ·
    have hin : win X L₀.length ((τ + 1) * a.length) <:+: Mm :=
      TurnProp.win_in hXe (i := L₀.length) (L := (τ + 1) * a.length) le_rfl (by omega)
    have hiw : win X L₀.length ((τ + 1) * a.length) <:+: w := by
      obtain ⟨Po, So, hlo, hPo⟩ := o
      exact TurnProp.win_in hlo.1 (by omega) (by omega)
    have hwl : (win X L₀.length ((τ + 1) * a.length)).length = (τ + 1) * a.length := by
      have := o.end_le
      exact win_length (by omega)
    exact E_noPow T hk (by omega) hC hFree ha (by
      rw [← hME]
      exact (pow_infix_of_frac hal (S71.fracPower_infix hf hiw) (by rw [hwl])).trans hin)
  ·
    obtain ⟨s₁, s₂, ρ, s₃, rr, hMe, h23, b1, b2, b3, hr, hρ⟩ := hForm
    have hMl : Mm.length = s₁.length + s₂.length + ρ.length + s₃.length := by
      rw [hMe]; simp only [List.length_append]
    have W1 : X = L₀ ++ s₁ ++ (s₂ ++ ρ ++ s₃ ++ R₀) := by
      rw [hXe, hMe]; simp only [List.append_assoc]
    have W2 : X = (L₀ ++ s₁) ++ s₂ ++ (ρ ++ s₃ ++ R₀) := by
      rw [hXe, hMe]; simp only [List.append_assoc]
    have W3 : X = (L₀ ++ s₁ ++ s₂ ++ ρ) ++ s₃ ++ R₀ := by
      rw [hXe, hMe]; simp only [List.append_assoc]
    have W4 : X = (L₀ ++ s₁ ++ s₂) ++ ρ ++ (s₃ ++ R₀) := by
      rw [hXe, hMe]; simp only [List.append_assoc]
    have l2 : (L₀ ++ s₁).length = L₀.length + s₁.length := by simp only [List.length_append]
    have l3 : (L₀ ++ s₁ ++ s₂ ++ ρ).length = L₀.length + s₁.length + s₂.length + ρ.length := by
      simp only [List.length_append]
    have l4 : (L₀ ++ s₁ ++ s₂).length = L₀.length + s₁.length + s₂.length := by
      simp only [List.length_append]
    have hal' : 0 < a'.length := by rw [hl]; exact hal
    have hs1 : s₁.length < τ * a.length := by
      by_contra h
      push Not at h
      exact side_piece T hC W1 b1 o ha hf hal (by omega) (i := L₀.length) (by omega) le_rfl
        (by omega) (by omega)
    rcases h23 with h0 | h0
    ·
      subst h0
      simp only [List.length_nil, Nat.add_zero] at hMl l3 l4
      have hs3 : s₃.length < τ * a.length := by
        by_contra h
        push Not at h
        exact side_piece T hC W3 b3 o' ha' hf' hal' (by omega)
          (i := L₀.length + Mm.length - τ * a'.length) (by rw [hl]; omega)
          (by rw [l3, hl]; omega) (by rw [hl]; omega) (by rw [l3, hl]; omega)
      have hend : L₀.length + s₁.length + ρ.length ≤ x + w.length := by
        by_contra he
        push Not at he
        have cv := P719C.cover_rho hC W4 hr hρ o ha hf (i := L₀.length + s₁.length)
          (by omega) (by rw [l4]) (by rw [hττ]; omega) (by rw [l4, hττ]; omega)
        rw [l4] at cv
        omega
      omega
    ·
      subst h0
      simp only [List.length_nil, Nat.add_zero] at hMl
      have hs2 : s₂.length < τ * a.length := by
        by_contra h
        push Not at h
        exact side_piece T hC W2 b2 o ha hf hal (by omega) (i := L₀.length + s₁.length)
          (by omega) (by rw [l2]) (by omega) (by rw [l2]; omega)
      have hstart : x' ≤ L₀.length + s₁.length + s₂.length := by
        by_contra hc
        push Not at hc
        have cv := P719C.cover_rho hC W4 hr hρ o' ha' hf' (i := x') le_rfl
          (by rw [l4]; omega) (by rw [hττ, hl]; omega) (by rw [l4, hττ, hl]; omega)
        rw [l4] at cv
        omega
      omega

end Tower

end CntBaseF

end BurnsideOdd
