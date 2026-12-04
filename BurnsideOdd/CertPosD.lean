import BurnsideOdd.CertPosC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertP

open GapMid CertM S71c CanAlt

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def AltStage' (X : Wd m) (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) : Prop :=
  ∀ j, j < (turnedX T X).length →
    ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
      ((turnedX T X).take (j + 1))).word =
      CanAlt.altWord X q₀ Bk j ++ ((Bk j).D ++ (Bk j).v ++ (Bk j).E) ++ X.drop (Bk j).p

def AltProlong' (X : Wd m) (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) : Prop :=
  ∀ j, j < (turnedX T X).length → ∀ P x k y S b,
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) ((turnedX T X).getD j 0)
      P x k y S b →
    ∀ s w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) s w →
      s ≤ remPos X q₀ Bk j → remPos X q₀ Bk j + (τ + 1) * b.length ≤ s + w.length →
      (CanAlt.altWord X q₀ Bk j).length < s + τ * b.length

def AltRunExists' : Prop :=
  ∀ X : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) →
    ∃ q₀ Bk, AltDecFull T X q₀ Bk ∧ AltStage' T X q₀ Bk ∧ AltProlong' T X q₀ Bk

end Defs

section Prolong

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem prolong_of_blkP (hC : (RankR.ctxR T).Axioms) (hτ1 : 1 ≤ τ) {X : Wd m} {q₀ : ℕ}
    {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    (hP : ∀ j, j < (turnedX T X).length →
      BlkP (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) (altWord X q₀ Bk j) (Bk j)) :
    AltProlong' T X q₀ Bk := by
  intro j hj P x k y S b ho s w hw hs1 hs2
  obtain ⟨a, D₂, ha, hlen, hD₂, hpre, h435, hvbig⟩ := hP j hj
  have hab : b.length = a.length := hlen P x k y S b ho
  obtain ⟨a'', P0, x0, k0, y0, S0, b0, -, -, -, -, -, -, -, -, -, hoz, -, hab'', -, -, -, -, -, -,
    -, -, -, hkept, -, -, -, -, -⟩ := hA.2.1 j hj
  have ha'' : a''.length = a.length := by rw [hab'', hlen _ _ _ _ _ _ hoz]
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  simp only [RankR.ctxR_S, RankR.ctxR_τ] at hD₂ hvbig hkept
  rw [ha''] at hkept
  unfold remPos at hs1 hs2
  rw [hab] at hs2 ⊢
  set A := altWord X q₀ Bk j with hAdef
  set B := Bk j with hBdef
  by_cases hsA : A.length ≤ s
  · have : 0 < τ * a.length := Nat.mul_pos (by omega) hal
    omega
  push Not at hsA
  have e1 : (τ + τ + 1) * a.length = τ * a.length + τ * a.length + a.length := by ring
  have e2 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  set M := B.v.take ((τ + 1) * a.length) with hMdef
  have hMl : M.length = (τ + 1) * a.length := by
    rw [hMdef, List.length_take]; omega
  have hMv : M <+: B.v := List.take_prefix _ _
  have hDM : B.D ++ M <+: (B.D ++ B.v ++ B.E).take B.ℓ := by
    have h1 : B.D ++ M <+: B.D ++ B.v ++ B.E := by
      rw [List.append_assoc]
      exact (List.prefix_append_right_inj B.D).mpr (hMv.trans (List.prefix_append _ _))
    rw [List.prefix_iff_eq_take] at h1 ⊢
    rw [List.take_take, Nat.min_eq_left (by simp only [List.length_append] at hkept ⊢; omega)]
    exact h1
  obtain ⟨R2, hR2⟩ : ∃ R2, RankR.canRw T (RankR.tieCR T) X = A ++ B.D ++ M ++ R2 := by
    have h2 : A ++ (B.D ++ M) <+: RankR.canRw T (RankR.tieCR T) X := by
      rw [hA.1, altWord_split X q₀ Bk hj, ← hAdef, ← hBdef, List.append_assoc]
      exact (List.prefix_append_right_inj A).mpr
        ((hDM.trans (List.prefix_append _ _)).trans (List.prefix_append _ _))
    obtain ⟨R2, hR⟩ := h2
    exact ⟨R2, by rw [← hR]; simp only [List.append_assoc]⟩
  obtain ⟨c, hc, hfc, -⟩ := hw.root
  obtain ⟨Pw, Sw, hlw, hPw⟩ := hw
  set z := (A ++ B.D).drop s with hzdef
  have hzl : z.length = A.length + B.D.length - s := by
    rw [hzdef, List.length_drop, List.length_append]
  have hd1 : (RankR.canRw T (RankR.tieCR T) X).drop s = z ++ M ++ R2 := by
    rw [hR2, List.append_assoc (A ++ B.D), List.drop_append_of_le_length
      (by simp only [List.length_append]; omega), hzdef, List.append_assoc]
  have hd2 : (RankR.canRw T (RankR.tieCR T) X).drop s = w ++ Sw := by
    rw [hlw.1, ← hPw, List.append_assoc, List.drop_left]
  have hzMw : z ++ M <+: w := by
    apply List.prefix_of_prefix_length_le (l₃ := (RankR.canRw T (RankR.tieCR T) X).drop s)
    · rw [hd1]; exact List.prefix_append _ _
    · rw [hd2]; exact List.prefix_append _ _
    · simp only [List.length_append, hzl, hMl]; omega
  obtain ⟨w'', hw''⟩ := hzMw
  have hfc' : FracPower c (z ++ M ++ w'') := by rw [hw'']; exact hfc
  have hia := hC.root_inv a ha
  have hvpow : B.v <:+: (List.replicate (RankR.ctxR T).n (winv (RankR.ctxR T).inv a)).flatten := by
    obtain ⟨t, ht⟩ := hpre
    exact ⟨D₂, t, ht⟩
  have hfM : FracPower (winv (RankR.ctxR T).inv a) M := ⟨_, hMv.isInfix.trans hvpow⟩
  have hfcM : FracPower c M := S71.fracPower_infix hfc' ⟨z, w'', rfl⟩
  have hcl : c.length = (winv (RankR.ctxR T).inv a).length :=
    hC.root_length_eq hia hc hfM hfcM (by rw [winv_length, RankR.ctxR_τ, hMl])
  rw [winv_length] at hcl
  set A' := (List.replicate z.length (winv (RankR.ctxR T).inv a)).flatten ++ D₂ with hA'def
  have hfA' : FracPower (winv (RankR.ctxR T).inv a) (A' ++ M ++ []) := by
    have hpM : D₂ ++ M <+: (List.replicate (RankR.ctxR T).n (winv (RankR.ctxR T).inv a)).flatten :=
      ((List.prefix_append_right_inj D₂).mpr hMv).trans hpre
    refine ⟨z.length + (RankR.ctxR T).n, ?_⟩
    rw [flatten_replicate_add, List.append_nil, hA'def, List.append_assoc]
    exact ((List.prefix_append_right_inj _).mpr hpM).isInfix
  have hA'l : z.length ≤ A'.length := by
    rw [hA'def, List.length_append, length_flatten_replicate, winv_length]
    have : z.length * 1 ≤ z.length * a.length := Nat.mul_le_mul_left _ hal
    omega
  have hagree := frac_drop_agree hfc' hfA' (by rw [hcl]; exact hal) (by rw [winv_length, hcl])
    (by rw [hcl, hMl]; nlinarith) (le_refl z.length) hA'l
  rw [Nat.sub_self, List.drop_zero] at hagree
  have hz1 : z <:+ A ++ B.D := by rw [hzdef]; exact List.drop_suffix _ _
  have hz2 : z <:+ A' := by
    rw [hagree]; exact List.drop_suffix _ _
  have hb := h435 z z.length hz1 hz2
  rcases Nat.le_total D₂.length B.D.length with h | h
  · rw [Nat.max_eq_right h] at hb
    omega
  · rw [Nat.max_eq_left h] at hb
    omega

theorem altRunExists'_holds (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) : AltRunExists' T := by
  intro X hX
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  have HX := wordHyp_Z T hτ hκ hX
  obtain ⟨q₀, Bk, h1, h2, h3, h4, h5, hstg, hbp⟩ :=
    canR_altP hC HX (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X)
  have hA : AltDecFull T X q₀ Bk := ⟨h1, h2, h3, h4, h5⟩
  exact ⟨q₀, Bk, hA, hstg, prolong_of_blkP T hC (by omega) hA hbp⟩

end Prolong

section Bridge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem blk_basic (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hA : AltDecFull T X q₀ Bk) {j : ℕ} (hj : j < (turnedX T X).length) :
    (turnedX T X).getD j 0 < (Bk j).p ∧ GapMid.BlkPos X (Bk j) := by
  obtain ⟨a', P0j, x0j, kj, yj, Sj, b0j, Pj, xj, vvj, L', D₁, D₂, E₁, E₂, R', hoj, -, -, -, -, -,
    T2, -, -, -, -, -, -, hℓ, -, hpR, hpq, hqX⟩ := hA.2.1 j hj
  have hX0j := TState.occ_word hoj
  rw [TState.ofWord_word] at hX0j
  obtain ⟨hP0j, -⟩ := TState.ofWord_occ hC HX hoj
  obtain ⟨-, hbj, -, hkj⟩ := occAux_data _ _ _ hoj
  have hbjl := (hC.root_primitive _ hbj).length_pos
  have hRS := congrArg List.length T2.hR
  have lXj := congrArg List.length hX0j
  simp only [List.length_append] at hRS lXj
  have hk1 : 1 ≤ kj.length := by
    have : 1 * 1 ≤ ((RankR.ctxR T).τ + 1) * b0j.length := Nat.mul_le_mul (by omega) hbjl
    omega
  exact ⟨by rw [← hP0j]; omega, hℓ, hpq, hqX⟩

end Bridge

end CertP

end BurnsideOdd
