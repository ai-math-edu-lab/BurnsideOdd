import BurnsideOdd.DeepZG
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.NLow
import BurnsideOdd.P719Count

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace N38

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp GapMid

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1000000 in
theorem img_small_near_top (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length)
    (hunc : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length) {w : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) w)
    {ρ : Wd m} (hρr : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ w)
    (hsmall : w.length < (9 * τ + 5) * ρ.length) :
    ∃ w' r : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) w' ∧
      r ∈ (RankR.ctxR T).Root ∧ FracPower r w' ∧
      n * r.length < w'.length + (13 * τ + 6) * r.length := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  obtain ⟨P, x, k', y, S, b, h0⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨a, B1, -, -, -, -, hf1⟩ := CorrT.blk_data T hC HX hX hA hj
  obtain ⟨hba, -⟩ := hf1 P x k' y S b h0
  obtain ⟨w1, c1, ho1, hle1, hcov1, hc1, hfc1, hcl1⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h0
  have ew : w1 = w := OccAt.unique ho1 ho
  subst ew
  obtain ⟨a2, hBA⟩ := hA.2.1 j hj
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) +
      ((11 * τ + 6 + ((11 * τ + 6) - (11 * τ + 6)) : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : 11 * τ + 6 + ((11 * τ + 6) - (11 * τ + 6)) = 11 * τ + 6 := by omega
    rw [this]; linarith
  have hvb := blk_vbigD T hC HX hX hκ hBA
  have hkept := (TurnProp.blk_kept T hBA).1
  obtain ⟨er, hsm⟩ := blk_vsmall T hC hBA h0
  obtain ⟨P0, x0, k0, y0, S0, b0, -, -, -, -, -, -, -, -, -, h0', -, hab, -⟩ := hBA
  have e2 : a2.length = a.length := by rw [hab]; exact (hf1 _ _ _ _ _ _ h0').1
  rw [e2] at hvb hkept
  have hl := B1.len
  have hDl := B1.Dl
  have hvl := B1.vl
  rw [hττ] at hDl hvl
  have hcla : c1.length = a.length := by rw [hcl1, hba]
  simp only [CertP.remPos] at hle1 hcov1
  obtain ⟨Q₁, hQ₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk j).length := ⟨_, rfl⟩
  obtain ⟨l, hlv⟩ : ∃ v, v = min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length := ⟨_, rfl⟩
  have hρ : FracPower (winv (RankR.ctxR T).inv a)
      (win (RankR.canRw T (RankR.tieCR T) X) (Q₁ + (Bk j).D.length) l) := by
    rw [hQ₁, hlv]; exact B1.vk
  have hWsplit := split_win (X := RankR.canRw T (RankR.tieCR T) X) (i := Q₁ + (Bk j).D.length)
    (l := l)
  have hPl : ((RankR.canRw T (RankR.tieCR T) X).take (Q₁ + (Bk j).D.length)).length =
      Q₁ + (Bk j).D.length := by rw [List.length_take]; omega
  have hρl : (win (RankR.canRw T (RankR.tieCR T) X) (Q₁ + (Bk j).D.length) l).length = l :=
    win_length (by omega)
  have hal := (hC.root_primitive a B1.root).length_pos
  have hτl : (τ + 1) * a.length ≤ l := by rw [hlv]; omega
  have cov := P719C.cover_rho hC hWsplit (hC.root_inv a B1.root) hρ ho1 hc1 hfc1
    (i := Q₁ + (Bk j).D.length) (by rw [hQ₁]; exact hle1) (by rw [hPl])
    (by rw [hττ, hcla, hQ₁]; rw [hba] at hcov1; exact hcov1)
    (by rw [hPl, hρl, hττ, hcla]; omega)
  rw [hPl, hρl] at cov
  obtain ⟨-, hcov⟩ := cov
  have hle1' : E ((turnedX T X).getD j 0) ≤ Q₁ + (Bk j).D.length := by rw [hQ₁]; exact hle1
  have hlw : l ≤ w1.length := by omega
  have hu1 : ((RankR.ctxR T).τ + 1) * c1.length ≤ w1.length := by rw [hττ, hcla]; omega
  have eρ : ρ.length = c1.length := hC.root_length_eq hc1 hρr hfc1 hfρ hu1
  have hlv' : l = (Bk j).v.length := by
    simp only [List.length_append] at hunc
    rw [hlv]; omega
  obtain ⟨hPl', hlj⟩ := TState.ofWord_occ hC HX h0
  have hoj : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) (x ++ k' ++ y) :=
    ⟨P, S, hlj, hPl'⟩
  obtain ⟨-, hbr, hfb, -⟩ := occAux_data _ _ _ h0
  refine ⟨x ++ k' ++ y, b, hoj, hbr, hfb, ?_⟩
  have hbL : b.length = a.length := hba
  rw [← er] at hsm
  rw [eρ, hcla, ← hbL] at hsmall
  obtain ⟨L, hL⟩ : ∃ v, v = b.length := ⟨_, rfl⟩
  obtain ⟨tL, htL⟩ : ∃ v, v = τ * L := ⟨_, rfl⟩
  rw [← hL] at hsm hsmall ⊢
  have e4 : (9 * τ + 5) * L = 9 * tL + 5 * L := by rw [htL]; ring
  have e5 : (4 * τ + 1) * L = 4 * tL + L := by rw [htL]; ring
  have e6 : (13 * τ + 6) * L = 13 * tL + 6 * L := by rw [htL]; ring
  rw [e4] at hsmall
  rw [e5] at hsm
  rw [e6]
  omega

end Tower

end N38

end BurnsideOdd
