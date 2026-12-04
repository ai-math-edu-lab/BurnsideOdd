import BurnsideOdd.New6

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.New6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def NewAt (X : Wd m) (E : ℕ ≃ ℕ) (p c s t N : ℕ) : Prop :=
  (∃ i, s ≤ i ∧ i ≤ t ∧ p + i * c = N) ∧ ¬ ∃ x, CertM.LiveT T X x ∧ E x = N

def EarlyA (X : Wd m) (E : ℕ ≃ ℕ) (q₀ p c s t : ℕ) (u : Wd m) : Prop :=
  ∃ (N N₂ j : ℕ) (ρ : Wd m), NewAt T X E p c s t N ∧ NewAt T X E p c s t N₂ ∧
    j < (turnedX T X).length ∧ N < E ((turnedX T X).getD j 0) ∧
    E ((turnedX T X).getD j 0) < N₂ ∧
    (∀ j', j' < (turnedX T X).length → N < E ((turnedX T X).getD j' 0)) ∧
    E ((turnedX T X).getD 0 0) = N + c ∧
    N < q₀ ∧ q₀ ≤ N + u.length ∧
    ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ u ∧ (5 * τ + 3) * ρ.length ≤ u.length ∧
    q₀ < N + (5 * τ + 3) * ρ.length ∧ u.length < (6 * τ + 4) * ρ.length ∧
    ∃ P₁ xm wm S₁ : Wd m, X = P₁ ++ (xm ++ win X N (q₀ - N) ++ wm) ++ S₁ ∧
      (RankR.ctxR T).MaxOcc P₁ (xm ++ win X N (q₀ - N) ++ wm) S₁ ∧
      (xm ++ win X N (q₀ - N) ++ wm).length < (5 * τ + 3) * ρ.length

def EarlyB (X : Wd m) (E : ℕ ≃ ℕ) (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool))
    (lo p c s t : ℕ) (u : Wd m) : Prop :=
  ∃ (N₁ N₁' N₂ j g : ℕ) (ρ : Wd m), N₁ < N₁' ∧ NewAt T X E p c s t N₁ ∧
    NewAt T X E p c s t N₁' ∧ NewAt T X E p c s t N₂ ∧
    j < (turnedX T X).length ∧ N₁' < E ((turnedX T X).getD j 0) ∧
    E ((turnedX T X).getD j 0) < N₂ ∧
    g + 1 < (turnedX T X).length ∧ E ((turnedX T X).getD g 0) ≤ lo ∧
    E ((turnedX T X).getD g 0) < N₁ ∧
    N₁' < E ((turnedX T X).getD (g + 1) 0) ∧ E ((turnedX T X).getD (g + 1) 0) = N₁' + c ∧
    (∀ j', j' < (turnedX T X).length → E ((turnedX T X).getD j' 0) < N₁' →
      E ((turnedX T X).getD j' 0) ≤ lo) ∧
    (Bk g).ℓ = ((Bk g).D ++ (Bk g).v ++ (Bk g).E).length ∧
    CertP.remPos X q₀ Bk g < N₁ ∧ N₁ ≤ (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ ∧
    (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ < N₁' ∧
    N₁' < (CanAlt.altWord X q₀ Bk (g + 1)).length ∧
    (CanAlt.altWord X q₀ Bk (g + 1)).length ≤ N₁' + u.length ∧
    ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ u ∧ (5 * τ + 3) * ρ.length ≤ u.length ∧
    N₁' + u.length < (CanAlt.altWord X q₀ Bk (g + 1)).length + (τ + 1) * ρ.length

def EarlyRes : Prop :=
  ∀ X : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) →
  ∀ E : ℕ ≃ ℕ, CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X) →
  ∀ (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)), CertP.AltDecFull T X q₀ Bk →
    CertP.AltStage' T X q₀ Bk → CertQ.TurnPosQ T X q₀ Bk →
  ∀ (Pre V Post : Wd m) (Nw : ℕ),
    RankR.canRw T (RankR.tieCR T) X = Pre ++ (List.replicate Nw V).flatten ++ Post →
    0 < V.length →
  ∀ (p s t : ℕ) (u : Wd m), Pre.length < p → s ≤ t →
    p + t * V.length + u.length < Pre.length + Nw * V.length →
    (∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u) →
    (∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        Pre.length < c → c + w.length < Pre.length + Nw * V.length →
        c % V.length = p % V.length ∧ w = u) →
    s + 3 ≤ t →
    (∃ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u ∧ u.length < (9 * τ + 5) * ρ.length) →
    ¬ EarlyA T X E q₀ p V.length s t u ∧ ¬ EarlyB T X E q₀ Bk Pre.length p V.length s t u

end Defs

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1000000 in
theorem d0_bound (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    (ht : 0 < (turnedX T X).length) {N : ℕ} {u w₀ ρ ρ₀ : Wd m}
    (oN : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N u)
    (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ u) (hNq : N ≤ q₀)
    (ho₀ : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD 0 0)) w₀) (hfρ₀ : FracPower ρ₀ w₀) (hl : ρ₀.length = ρ.length)
    (hlt : N < E ((turnedX T X).getD 0 0)) :
    N + u.length < q₀ + (τ + 1) * ρ.length := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  obtain ⟨hqX, -, -⟩ := pre_data T hτ hn hX hA
  obtain ⟨P1, x1, k1, y1, S1, b1, h01⟩ := CorrT.occ_turned T hC HX ht
  obtain ⟨-, -, -, hle₀, -, -, -, -⟩ := CorrT.img_turn T (by omega) (by omega) hX hA hS HT ht h01
  have ov := OccAt.overlap_sameRoot hC oN ho₀ hlt hρ hfρ hfρ₀ hl
  have hQ0 := GapMid.altLen_zero X q₀ Bk hqX
  obtain ⟨a, B, -, -, -, -, -⟩ := CorrT.blk_data T hC HX hX hA ht
  have hDl := B.Dl
  have hℓ := B.hℓ
  simp only [List.length_append] at hℓ
  have hBl := B.len
  have hend := oN.end_le
  have hCD : RankR.canRw T (RankR.tieCR T) X = CanAlt.altWord X q₀ Bk 0 ++ (Bk 0).D ++
      (((Bk 0).v ++ (Bk 0).E).take ((Bk 0).ℓ - (Bk 0).D.length) ++
        (CanAlt.wseg X (Bk 0).p (Bk 0).q ++ ((List.range ((turnedX T X).length - (0 + 1))).map
          (fun r => (Bk (0 + 1 + r)).word X)).flatten)) := by
    conv_lhs => rw [B.word]
    rw [show (Bk 0).D ++ (Bk 0).v ++ (Bk 0).E = (Bk 0).D ++ ((Bk 0).v ++ (Bk 0).E) by
      simp only [List.append_assoc], CanAlt.take_app_ge _ _ (by omega)]
    simp only [List.append_assoc]
  have hwD := win_of_eq hCD
  rw [hQ0] at hwD
  rw [hQ0] at hBl
  unfold CertP.remPos at hle₀
  rw [hQ0] at hle₀
  by_cases hNu : N + u.length ≤ q₀
  · have : 0 < (τ + 1) * ρ.length :=
      Nat.mul_pos (by omega) (hC.root_primitive ρ hρ).length_pos
    omega
  push Not at hNu
  obtain ⟨M, hM⟩ : ∃ v, v = min (N + u.length) (q₀ + (Bk 0).D.length) - q₀ := ⟨_, rfl⟩
  have hMD : win (RankR.canRw T (RankR.tieCR T) X) q₀ M <:+: (Bk 0).D := by
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := q₀) (l := (Bk 0).D.length)
      (j := q₀) (m := M) le_rfl (by omega) (by omega)
    rwa [hwD] at hsub
  have hMw : win (RankR.canRw T (RankR.tieCR T) X) q₀ M <:+: u := by
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N) (l := u.length)
      (j := q₀) (m := M) hNq (by omega) hend
    rwa [oN.win] at hsub
  have hfs := CanAlt.frac_in_side hC B.sD hρ (S71.fracPower_infix hfρ hMw) hMD
  rw [win_length (by omega), hSτ] at hfs
  have e3 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  omega

theorem win_D {α : Type*} {W Q D v E R : List α} {ℓ : ℕ}
    (hW : W = Q ++ (D ++ v ++ E).take ℓ ++ R) (hℓ : D.length ≤ ℓ) :
    win W Q.length D.length = D := by
  have : W = Q ++ D ++ ((v ++ E).take (ℓ - D.length) ++ R) := by
    rw [hW, show D ++ v ++ E = D ++ (v ++ E) by simp only [List.append_assoc],
      CanAlt.take_app_ge _ _ hℓ]
    simp only [List.append_assoc]
  exact win_of_eq this

set_option maxHeartbeats 1000000 in
theorem dj_bound (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length) {N : ℕ} {u w₀ ρ ρ₀ : Wd m}
    (oN : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N u)
    (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ u)
    (hNq : N ≤ (CanAlt.altWord X q₀ Bk j).length)
    (ho₀ : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) w₀) (hfρ₀ : FracPower ρ₀ w₀) (hl : ρ₀.length = ρ.length)
    (hlt : N < E ((turnedX T X).getD j 0)) :
    N + u.length < (CanAlt.altWord X q₀ Bk j).length + (τ + 1) * ρ.length := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  obtain ⟨P1, x1, k1, y1, S1, b1, h01⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨-, -, -, hle₀, -, -, -, -⟩ := CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h01
  have ov := OccAt.overlap_sameRoot hC oN ho₀ hlt hρ hfρ hfρ₀ hl
  obtain ⟨a, B, -, -, -, -, -⟩ := CorrT.blk_data T hC HX hX hA hj
  have hDl := B.Dl
  have hBl := B.len
  have hend := oN.end_le
  have hwD := win_D B.word (by omega)
  unfold CertP.remPos at hle₀
  by_cases hNu : N + u.length ≤ (CanAlt.altWord X q₀ Bk j).length
  · have : 0 < (τ + 1) * ρ.length :=
      Nat.mul_pos (by omega) (hC.root_primitive ρ hρ).length_pos
    omega
  push Not at hNu
  obtain ⟨Q, hQ⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk j).length := ⟨_, rfl⟩
  rw [← hQ] at hwD hle₀ hNu hNq hBl ⊢
  obtain ⟨M, hM⟩ : ∃ v, v = min (N + u.length) (Q + (Bk j).D.length) - Q := ⟨_, rfl⟩
  have hMD : win (RankR.canRw T (RankR.tieCR T) X) Q M <:+: (Bk j).D := by
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := Q) (l := (Bk j).D.length)
      (j := Q) (m := M) le_rfl (by omega) (by omega)
    rwa [hwD] at hsub
  have hMw : win (RankR.canRw T (RankR.tieCR T) X) Q M <:+: u := by
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N) (l := u.length)
      (j := Q) (m := M) hNq (by omega) hend
    rwa [oN.win] at hsub
  have hfs := CanAlt.frac_in_side hC B.sD hρ (S71.fracPower_infix hfρ hMw) hMD
  rw [win_length (by omega), hSτ] at hfs
  have e3 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  omega

set_option maxHeartbeats 4000000 in
theorem early_split (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {Pre V u : Wd m} {Nw p s t : ℕ}
    (hVl : 0 < V.length) (hp : Pre.length < p)
    (hend : p + t * V.length + u.length < Pre.length + Nw * V.length)
    (hocc : ∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u)
    (hall : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        Pre.length < c → c + w.length < Pre.length + Nw * V.length →
        c % V.length = p % V.length ∧ w = u)
    (hE : Cnt6.EarlyNew T X E Pre.length p V.length s t) :
    EarlyA T X E q₀ p V.length s t u ∨ EarlyB T X E q₀ Bk Pre.length p V.length s t u := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  obtain ⟨hqX, -, -⟩ := pre_data T hτ hn hX hA
  have hlive : ∀ i, i < (turnedX T X).length → CertM.LiveT T X ((turnedX T X).getD i 0) :=
    fun i hi =>
      CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hi) _
  have NL : ∀ y w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) y w →
      (¬ ∃ x, CertM.LiveT T X x ∧ E x = y) →
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E
        (CertM.LiveT T X) y :=
    fun y w ho hn => ⟨OccAt.mem_labels hC HCw ho, hn⟩
  obtain ⟨N₁, N₁', N₂, j, h11, h12, hN1, hN1', hN2, hj, hjl, hjr, hbefore, hfirst⟩ := hE
  have ht : 0 < (turnedX T X).length := by omega
  have hQ0 := GapMid.altLen_zero X q₀ Bk hqX
  have Tmono : ∀ i i', i ≤ i' → i' < (turnedX T X).length →
      E ((turnedX T X).getD i 0) ≤ E ((turnedX T X).getD i' 0) := by
    intro i i' h hi'
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · exact (HT.1.mono _ _ (hlive i (by omega)) (hlive i' hi')
        (CertP.getD_lt_getD hσs h hi')).le
  rcases Nat.eq_or_lt_of_le h11 with heq | hlt11
  swap
  ·
    right
    obtain ⟨⟨i₁, hi1, hi1', e1⟩, n1⟩ := hN1
    obtain ⟨⟨i₂, hi2, hi2', e2⟩, n2⟩ := hN1'
    obtain ⟨⟨i₃, hi3, hi3', e3⟩, n3⟩ := hN2
    have o1 := hocc i₁ hi1 hi1'
    rw [e1] at o1
    have o2 := hocc i₂ hi2 hi2'
    rw [e2] at o2
    have o3 := hocc i₃ hi3 hi3'
    rw [e3] at o3
    have hg : ∃ g, g < (turnedX T X).length ∧ E ((turnedX T X).getD g 0) < N₁' := by
      by_contra hg
      push Not at hg
      have hlt0 : N₁' < E ((turnedX T X).getD 0 0) :=
        lt_of_le_of_ne (hg 0 ht) (fun he => n2 ⟨_, hlive 0 ht, he.symm⟩)
      have hq : N₁' < q₀ := by
        by_contra hge
        exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT ht o2 (by omega) hlt0
      exact CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT
        ⟨N₁, N₁', hlt11, hq, NL _ _ o1 n1, NL _ _ o2 n2⟩
    obtain ⟨g₀, hg₀, hg₀'⟩ := hg
    obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.findGreatest
        (fun g => E ((turnedX T X).getD g 0) < N₁') ((turnedX T X).length - 1) := ⟨_, rfl⟩
    have hPg : E ((turnedX T X).getD g 0) < N₁' := by
      rw [hgdef]
      exact Nat.findGreatest_spec (P := fun g => E ((turnedX T X).getD g 0) < N₁')
        (by omega) hg₀'
    have hgle : g ≤ (turnedX T X).length - 1 := by rw [hgdef]; exact Nat.findGreatest_le _
    have hgmax : ∀ g', g < g' → g' < (turnedX T X).length →
        N₁' ≤ E ((turnedX T X).getD g' 0) := by
      intro g' h1 h2
      have := Nat.findGreatest_is_greatest (P := fun g => E ((turnedX T X).getD g 0) < N₁')
        (by rw [← hgdef]; exact h1) (by omega)
      push Not at this
      exact this
    have hjg : g < j := by
      by_contra hcon
      push Not at hcon
      have := Tmono j g hcon (by omega)
      omega
    have hg1 : g + 1 < (turnedX T X).length := by omega
    have hgl : g < (turnedX T X).length := by omega
    have hNg1 : N₁' < E ((turnedX T X).getD (g + 1) 0) :=
      lt_of_le_of_ne (hgmax (g + 1) (by omega) hg1) (fun he => n2 ⟨_, hlive _ hg1, he.symm⟩)
    have hlo := hbefore g hgl hPg
    have hpN1 : p ≤ N₁ := by rw [← e1]; exact Nat.le_add_right _ _
    have hT1j := Tmono (g + 1) j (by omega) hj
    obtain ⟨w₁, ho₁⟩ := OccAt.of_label hC HCw (HT.1.mem _ (hlive (g + 1) hg1)).2
    have hm3 : i₃ * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hi3'
    have hend1 := OccAt.lt_end hC hθ ho₁ o3 (by omega)
    obtain ⟨hres1, ew₁⟩ := hall _ w₁ ho₁ (by omega) (by omega)
    rw [ew₁] at ho₁
    obtain ⟨ρ, hρ, hfρ, hθρ⟩ := o2.root
    have hρp := (hC.root_primitive ρ hρ).length_pos
    have e5 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
    have e6 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
    have hr : CertP.remPos X q₀ Bk g < N₁ := by
      by_contra hcon
      exact GapMid.no_after T (by omega) (by omega) hX hA hS HT hgl o1 (by omega) (by omega)
    have hQ2 : N₁' < (CanAlt.altWord X q₀ Bk (g + 1)).length := by
      by_contra hcon
      exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hg1 o2 (by omega) hNg1
    have hdj := dj_bound T hτ hn hX hA hS HT hg1 o2 hρ hfρ hQ2.le ho₁ hfρ rfl hNg1
    obtain ⟨a, B, -, -, hcut, hpos, -⟩ := CorrT.blk_data T hC HX hX hA hgl
    have hlen := GapMid.altLen_succ X q₀ Bk g hpos
    have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
    have ov12 := OccAt.overlap_sameRoot hC o1 o2 hlt11 hρ hfρ hfρ rfl
    have hN1Q : N₁ ≤ (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ := by
      by_contra hcon
      push Not at hcon
      have hreach : (CanAlt.altWord X q₀ Bk (g + 1)).length ≤ N₁ + u.length := by
        by_contra hc2
        push Not at hc2
        obtain ⟨x, hx, hxe, -⟩ :=
          CorrT.img_kind4 T (by omega) (by omega) hX hA hS HT hgl o1 hcon hc2
        exact n1 ⟨x, hx, hxe⟩
      omega
    have hN1'Q : (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ < N₁' := by
      by_contra hcon
      push Not at hcon
      unfold CertP.remPos at hr
      exact TurnProp.region_vE hC (by rw [hSτ]; omega) B (by rw [hSτ, hττ]; omega) o1 o2 hr
        hlt11 hcon
    have hreach' : (CanAlt.altWord X q₀ Bk (g + 1)).length ≤ N₁' + u.length := by
      by_contra hc2
      push Not at hc2
      obtain ⟨x, hx, hxe, -⟩ :=
        CorrT.img_kind4 T (by omega) (by omega) hX hA hS HT hgl o2 hN1'Q hc2
      exact n2 ⟨x, hx, hxe⟩
    have huncut : (Bk g).ℓ = ((Bk g).D ++ (Bk g).v ++ (Bk g).E).length := by
      rcases Nat.lt_or_ge (Bk g).ℓ ((Bk g).D ++ (Bk g).v ++ (Bk g).E).length with h | h
      · have := hcut h
        omega
      · exact le_antisymm hpos.1 h
    have hmodN : N₁' % V.length = p % V.length := by rw [← e2, Nat.add_mul_mod_self_right]
    have hdvd : V.length ∣ E ((turnedX T X).getD (g + 1) 0) - N₁' :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hres1, hmodN]))
    have hge : N₁' + V.length ≤ E ((turnedX T X).getD (g + 1) 0) := by
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hi2t : i₂ + 1 ≤ t := by
      by_contra hcon
      have : i₃ * V.length ≤ i₂ * V.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have oN' := hocc (i₂ + 1) (by omega) hi2t
    rw [show p + (i₂ + 1) * V.length = N₁' + V.length by rw [← e2]; ring] at oN'
    have hE1 : E ((turnedX T X).getD (g + 1) 0) = N₁' + V.length := by
      by_contra hne
      have hlt' : N₁' + V.length < E ((turnedX T X).getD (g + 1) 0) :=
        lt_of_le_of_ne hge (Ne.symm hne)
      have hq' : N₁' + V.length < (CanAlt.altWord X q₀ Bk (g + 1)).length := by
        by_contra hcon
        exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hg1 oN' (by omega) hlt'
      have ov1 := OccAt.overlap_sameRoot hC o2 oN' (by omega) hρ hfρ hfρ rfl
      have db := dj_bound T hτ hn hX hA hS HT hg1 oN' hρ hfρ hq'.le ho₁ hfρ rfl hlt'
      omega
    exact ⟨N₁, N₁', N₂, j, g, ρ, hlt11, ⟨⟨i₁, hi1, hi1', e1⟩, n1⟩, ⟨⟨i₂, hi2, hi2', e2⟩, n2⟩,
      ⟨⟨i₃, hi3, hi3', e3⟩, n3⟩, hj, hjl, hjr, hg1, hlo, by omega, hNg1, hE1, hbefore, huncut,
      hr, hN1Q, hN1'Q, hQ2, hreach', hρ, hfρ, hθρ, hdj⟩
  left
  subst heq
  have hall0 := hfirst rfl
  have hlt : ∀ j', j' < (turnedX T X).length → N₁ < E ((turnedX T X).getD j' 0) :=
    fun j' hj' => lt_of_le_of_ne (hall0 j' hj') (fun he => hN1.2 ⟨_, hlive j' hj', he.symm⟩)
  obtain ⟨⟨i₁, hi1, hi1', e1⟩, n1⟩ := hN1
  obtain ⟨⟨i₂, hi2, hi2', e2⟩, n2⟩ := hN2
  have oN := hocc i₁ hi1 hi1'
  rw [e1] at oN
  have oN2 := hocc i₂ hi2 hi2'
  rw [e2] at oN2
  have hNq : N₁ < q₀ := by
    by_contra hge
    exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT ht oN (by omega) (hlt 0 ht)
  obtain ⟨ρ, hρ, hfρ, hθρ⟩ := oN.root
  have hρp := (hC.root_primitive ρ hρ).length_pos
  have hq1 : q₀ ≤ N₁ + u.length := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hxe, -⟩ := CorrT.img_pre T (by omega) (by omega) hX hA hS HT oN hcon
    exact n1 ⟨x, hx, hxe⟩
  have hq2 : q₀ < N₁ + (5 * τ + 3) * ρ.length := by
    by_contra hcon
    push Not at hcon
    exact n1 (pre_img T hτ hn hX hA HT oN hρ hfρ hcon)
  have hE0j : E ((turnedX T X).getD 0 0) ≤ E ((turnedX T X).getD j 0) := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]
    · exact (HT.1.mono _ _ (hlive 0 ht) (hlive j hj) (CertP.getD_lt_getD hσs h0 hj)).le
  obtain ⟨w₀, ho₀⟩ := OccAt.of_label hC HCw (HT.1.mem _ (hlive 0 ht)).2
  have hm2 : i₂ * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hi2'
  have hm1 : s * V.length ≤ i₁ * V.length := Nat.mul_le_mul_right _ hi1
  have hend0 := OccAt.lt_end hC hθ ho₀ oN2 (by omega)
  obtain ⟨hres0, ew₀⟩ := hall _ w₀ ho₀ (by have := hlt 0 ht; omega) (by omega)
  rw [ew₀] at ho₀
  have hmodN : N₁ % V.length = p % V.length := by rw [← e1, Nat.add_mul_mod_self_right]
  have hdvd : V.length ∣ E ((turnedX T X).getD 0 0) - N₁ :=
    Nat.sub_mod_eq_zero_of_mod_eq (by rw [hres0, hmodN]) |> Nat.dvd_of_mod_eq_zero
  have hge : N₁ + V.length ≤ E ((turnedX T X).getD 0 0) := by
    have := Nat.le_of_dvd (by have := hlt 0 ht; omega) hdvd
    omega
  have hi1t : i₁ + 1 ≤ t := by
    by_contra hcon
    have : i₂ * V.length ≤ i₁ * V.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have oN' := hocc (i₁ + 1) (by omega) hi1t
  rw [show p + (i₁ + 1) * V.length = N₁ + V.length by rw [← e1]; ring] at oN'
  have hE0 : E ((turnedX T X).getD 0 0) = N₁ + V.length := by
    by_contra hne
    have hlt' : N₁ + V.length < E ((turnedX T X).getD 0 0) := lt_of_le_of_ne hge (Ne.symm hne)
    have hq' : N₁ + V.length < q₀ := by
      by_contra hcon
      exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT ht oN' (by omega) hlt'
    have ov1 := OccAt.overlap_sameRoot hC oN oN' (by omega) hρ hfρ hfρ rfl
    have db := d0_bound T hτ hn hX hA hS HT ht oN' hρ hfρ hq'.le ho₀ hfρ rfl hlt'
    have e5 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
    have e6 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
    omega
  have db := d0_bound T hτ hn hX hA hS HT ht oN hρ hfρ hNq.le ho₀ hfρ rfl (hlt 0 ht)
  have e5 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
  have e6 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  have e7 : (6 * τ + 4) * ρ.length = 6 * (τ * ρ.length) + 4 * ρ.length := by ring
  have hshort : ∃ P₁ xm wm S₁ : Wd m, X = P₁ ++ (xm ++ win X N₁ (q₀ - N₁) ++ wm) ++ S₁ ∧
      (RankR.ctxR T).MaxOcc P₁ (xm ++ win X N₁ (q₀ - N₁) ++ wm) S₁ ∧
      (xm ++ win X N₁ (q₀ - N₁) ++ wm).length < (5 * τ + 3) * ρ.length := by
    by_contra hcon
    push Not at hcon
    exact n1 (pre_img_gen T hτ hn hX hA HT oN hρ hfρ (L := q₀ - N₁) (by omega) (by omega)
      (by omega) hcon)
  refine ⟨N₁, N₂, j, ρ, ⟨⟨i₁, hi1, hi1', e1⟩, n1⟩, ⟨⟨i₂, hi2, hi2', e2⟩, n2⟩, hj, hjl, hjr,
    hlt, hE0, hNq, hq1, hρ, hfρ, hθρ, hq2, by omega, hshort⟩

theorem newShift6_of (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) (H : EarlyRes T) : Cnt6.NewShift6 T := by
  intro X hX E HT Pre V Post Nw hCe hVl p s t u hp hst hend hocc
  refine ⟨fun hall h3 hsm hE => ?_, fun c w ρ ho _ _ hρ hfρ hbig _ =>
    clauseB T hτ hn hX HT ho hρ hfρ hbig⟩
  obtain ⟨q₀, Bk, hAD, hS, hTP⟩ := FloorWide.W.N37.W.CertQ.altRunExistsQ T hτ (by omega) hX
  have HH := H X hX E HT q₀ Bk hAD hS hTP Pre V Post Nw hCe hVl p s t u hp hst hend hocc hall h3 hsm
  rcases early_split T hτ hn hX hAD hS HT hVl hp hend hocc hall hE with hA | hB
  · exact HH.1 hA
  · exact HH.2 hB

end Tower

end BurnsideOdd.New6
