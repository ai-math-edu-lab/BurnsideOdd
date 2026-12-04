import BurnsideOdd.Sp12DB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12D

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C

def clamp (q e x : ℕ) : ℕ := min (max x q) e

def cuts7 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : ℕ → ℕ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

theorem clamp_mono {q e x y : ℕ} (h : x ≤ y) : clamp q e x ≤ clamp q e y := by
  simp only [clamp]; omega

theorem le_clamp {q e x : ℕ} (h : q ≤ e) : q ≤ clamp q e x := by
  simp only [clamp]; omega

theorem clamp_le {q e x : ℕ} : clamp q e x ≤ e := by
  simp only [clamp]; omega

theorem unclamp {q e a b z ℓ : ℕ} (hq : q ≤ z) (he : z + ℓ ≤ e) (hℓ : 0 < ℓ)
    (h1 : clamp q e a ≤ z) (h2 : z + ℓ ≤ clamp q e b) : a ≤ z ∧ z + ℓ ≤ b := by
  simp only [clamp] at h1 h2; omega

theorem straddled_le {z : ℕ → ℕ} {ℓ N K q e : ℕ} {t : ℕ → ℕ}
    (hz : ∀ j, j ≤ N → q ≤ z j ∧ z j + ℓ ≤ e) :
    (straddled z ℓ N K t).card ≤
      ∑ i ∈ Finset.range K, (if q < t i ∧ t i < e then 1 else 0) := by
  classical
  rw [← Finset.card_filter]
  apply Finset.card_le_card
  intro i hi
  simp only [straddled, Finset.mem_filter, Finset.mem_Ioo] at hi
  obtain ⟨⟨h0, hK⟩, j, hj, h1, h2⟩ := hi
  have := hz j hj
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨hK, by omega, by omega⟩

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

noncomputable def coresIn (A'' E B'' V a₀ a₁ L : Wd m) (kr mm x y : ℕ) : ℕ :=
  (inside (fun j => q0 T dec A'' E B'' L + kr % V.length + j * V.length)
    (w0 a₀ a₁ mm).length (τ - 2)
    (clamp (q0 T dec A'' E B'' L) (q0 T dec A'' E B'' L + τ * V.length) x)
    (clamp (q0 T dec A'' E B'' L) (q0 T dec A'' E B'' L + τ * V.length) y)).card

noncomputable def armMarks (A'' E B'' V a₀ a₁ L L₀ M : Wd m) (kr mm s₀ pp qq : ℕ) (S₀ : Wd m) :
    ℕ :=
  coresIn T dec A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length)
      (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) +
    coresIn T dec A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp))
      (s₀ + S₀.length + (qq - pp))

noncomputable def clipped (A'' E B'' V L : Wd m) (s₀ pp qq : ℕ) (S₀ : Wd m) : ℕ :=
  (if s₀ + S₀.length < q0 T dec A'' E B'' L then 1 else 0) +
    (if q0 T dec A'' E B'' L + τ * V.length < s₀ + S₀.length + (qq - pp) then 1 else 0)

def LeftEnd (A'' E B'' V a₀ a₁ L : Wd m) (kr mm : ℕ) : Prop :=
  ∃ x, q0 T dec A'' E B'' L + kr % V.length + (w0 a₀ a₁ mm).length ≤ x ∧
    x ≤ q0 T dec A'' E B'' L + τ * V.length ∧
    ∃ b ∈ (ctxR T).Root, FracPower b (S71d.seg (Cw T dec A'' E B'') (q0 T dec A'' E B'' L) x)

def RightEnd (A'' E B'' V L : Wd m) (kr : ℕ) : Prop :=
  ∃ y, y ≤ q0 T dec A'' E B'' L + kr % V.length + (τ - 2) * V.length ∧
    ∃ b ∈ (ctxR T).Root,
      FracPower b (S71d.seg (Cw T dec A'' E B'') y (q0 T dec A'' E B'' L + τ * V.length))

end Defs

def UnprepCap (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
    ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
    Tight s.val V → ¬ Prep s.val A'' E B'' →
    armMarks s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤
      4 + 2 * clipped s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀

def UnprepClipTrim (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
    ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
    Tight s.val V → ¬ Prep s.val A'' E B'' →
    6 ≤ armMarks s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ →
    (s₀ + S₀.length < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L →
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length →
      LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm) ∧
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length < s₀ + S₀.length + (qq - pp) →
      q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ →
      RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr)

def UnprepTwoFlank (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
    ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
    Tight s.val V → ¬ Prep s.val A'' E B'' →
    q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ →
    s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length →
    armMarks s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 3

theorem count7 {z : ℕ → ℕ} {qv v ℓ τ s₀ c s₁ s₂ b s₃ ω : ℕ} {PL PR : Prop}
    (hτ : 12 ≤ τ) (hz : ∀ j, z (j+1) = z j + v) (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v)
    (zin : ∀ j, j ≤ τ - 2 → qv ≤ z j ∧ z j + ℓ ≤ qv + τ * v)
    (o1 : s₀ ≤ c) (o2 : c ≤ s₁) (o3 : s₁ ≤ s₂) (o4 : s₂ ≤ b) (o5 : b ≤ s₃)
    (lF : s₀ ≤ qv + 2 * v) (h2v : 2 * v ≤ τ * v)
    (nS0 : ∀ j, j ≤ τ - 2 → s₀ ≤ z j → z j + ℓ ≤ c → False)
    (nE : ∀ j, j ≤ τ - 2 → s₁ ≤ z j → z j + ℓ ≤ s₂ → False)
    (nS1 : ∀ j, j ≤ τ - 2 → b ≤ z j → z j + ℓ ≤ s₃ → False)
    (fL : qv < s₀ → ∀ i, i + 1 ≤ τ - 2 → qv ≤ z i → z (i+1) + ℓ ≤ s₀ → False)
    (fR : s₃ < qv + τ * v → ∀ i, i + 1 ≤ τ - 2 → s₃ ≤ z i → z (i+1) + ℓ ≤ qv + τ * v → False)
    (hPL : qv < s₀ → z 0 + ℓ ≤ s₀ → PL) (hPR : s₃ < qv + τ * v → s₃ ≤ z (τ - 2) → PR)
    (two : PL → PR → False)
    (hω : ω = (inside z ℓ (τ-2) (clamp qv (qv + τ * v) c) (clamp qv (qv + τ * v) s₁)).card +
      (inside z ℓ (τ-2) (clamp qv (qv + τ * v) s₂) (clamp qv (qv + τ * v) b)).card) :
    ∃ I0 I6 st1 st2 st3 st4 st5 st6 : ℕ,
      τ - 1 ≤ I0 + ω + I6 + (st1 + st2 + st3 + st4 + st5 + st6) ∧
      I0 ≤ 1 ∧ I6 ≤ 1 ∧ st1 ≤ 1 ∧ st2 ≤ 1 ∧ st3 ≤ 1 ∧ st4 ≤ 1 ∧ st5 ≤ 1 ∧ st6 ≤ 1 ∧
      (¬ qv < s₀ → I0 = 0 ∧ st1 = 0) ∧ (¬ s₃ < qv + τ * v → I6 = 0 ∧ st6 = 0) ∧
      (c ≤ qv → st2 = 0) ∧ (qv + τ * v ≤ b → st5 = 0) ∧
      (qv < s₀ → qv ≤ c) ∧ (s₃ < qv + τ * v → b ≤ qv + τ * v) ∧
      (1 ≤ I0 → PL) ∧ (1 ≤ I6 → PR) ∧ (PL → PR → False) := by
  obtain ⟨ev, hev⟩ : ∃ ev, ev = qv + τ * v := ⟨_, rfl⟩
  rw [← hev] at zin fR hPR hω ⊢
  have qe : qv ≤ ev := by omega
  obtain ⟨tc, htc⟩ : ∃ tc : ℕ → ℕ, tc = cuts7 qv (clamp qv ev s₀) (clamp qv ev c)
      (clamp qv ev s₁) (clamp qv ev s₂) (clamp qv ev b) (clamp qv ev s₃) ev := ⟨_, rfl⟩
  have tmono : ∀ i, i < 7 → tc i ≤ tc (i+1) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [htc, cuts7]
    · exact le_clamp qe
    · exact clamp_mono o1
    · exact clamp_mono o2
    · exact clamp_mono o3
    · exact clamp_mono o4
    · exact clamp_mono o5
    · exact clamp_le
  have TC := tile_count (z := z) (v := v) (ℓ := ℓ) (N := τ - 2) (K := 7) (t := tc) hz
    hℓ hℓv tmono (by simp only [htc, cuts7]; exact (zin 0 (by omega)).1)
    (by simp only [htc, cuts7]; exact (zin (τ-2) le_rfl).2)
  have SL := straddled_le (z := z) (ℓ := ℓ) (N := τ - 2) (K := 7) (t := tc) (q := qv) (e := ev)
    zin
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, htc, cuts7] at TC SL
  simp only [lt_self_iff_false, false_and, if_false, Nat.zero_add] at SL
  have unc : ∀ j, j ≤ τ - 2 → ∀ x y, clamp qv ev x ≤ z j → z j + ℓ ≤ clamp qv ev y →
      x ≤ z j ∧ z j + ℓ ≤ y := fun j hj x y h1 h2 =>
    unclamp (zin j hj).1 (zin j hj).2 hℓ h1 h2
  have I1 : (inside z ℓ (τ-2) (clamp qv ev s₀) (clamp qv ev c)).card = 0 :=
    inside_card_zero (fun j hj h1 h2 => by
      obtain ⟨u1, u2⟩ := unc j hj _ _ h1 h2
      exact nS0 j hj u1 u2)
  have I3 : (inside z ℓ (τ-2) (clamp qv ev s₁) (clamp qv ev s₂)).card = 0 :=
    inside_card_zero (fun j hj h1 h2 => by
      obtain ⟨u1, u2⟩ := unc j hj _ _ h1 h2
      exact nE j hj u1 u2)
  have I5 : (inside z ℓ (τ-2) (clamp qv ev b) (clamp qv ev s₃)).card = 0 :=
    inside_card_zero (fun j hj h1 h2 => by
      obtain ⟨u1, u2⟩ := unc j hj _ _ h1 h2
      exact nS1 j hj u1 u2)
  have I0le : (inside z ℓ (τ-2) qv (clamp qv ev s₀)).card ≤ 1 :=
    inside_card_le_one hz (fun j hj h1 h2 => by
      by_cases late : qv < s₀
      · exact fL late j hj h1 (by simp only [clamp] at h2; omega)
      · have := (zin (j+1) (by omega)).1; simp only [clamp] at h2; omega)
  have I6le : (inside z ℓ (τ-2) (clamp qv ev s₃) ev).card ≤ 1 :=
    inside_card_le_one hz (fun j hj h1 h2 => by
      by_cases ins : s₃ < ev
      · exact fR ins j hj (by simp only [clamp] at h1; omega) h2
      · have := (zin j (by omega)).2; simp only [clamp] at h1; omega)
  refine ⟨(inside z ℓ (τ-2) qv (clamp qv ev s₀)).card,
    (inside z ℓ (τ-2) (clamp qv ev s₃) ev).card,
    if qv < clamp qv ev s₀ ∧ clamp qv ev s₀ < ev then 1 else 0,
    if qv < clamp qv ev c ∧ clamp qv ev c < ev then 1 else 0,
    if qv < clamp qv ev s₁ ∧ clamp qv ev s₁ < ev then 1 else 0,
    if qv < clamp qv ev s₂ ∧ clamp qv ev s₂ < ev then 1 else 0,
    if qv < clamp qv ev b ∧ clamp qv ev b < ev then 1 else 0,
    if qv < clamp qv ev s₃ ∧ clamp qv ev s₃ < ev then 1 else 0, ?_, I0le, I6le,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_, ?_, ?_, ?_,
    fun h => by omega, fun h => by omega, ?_, ?_, two⟩
  · rw [hω]
    omega
  · intro h
    refine ⟨inside_empty hℓ (by simp only [clamp]; omega), ?_⟩
    rw [if_neg]
    rintro ⟨g1, g2⟩
    simp only [clamp] at g1 g2
    omega
  · intro h
    refine ⟨inside_empty hℓ (by simp only [clamp]; omega), ?_⟩
    rw [if_neg]
    rintro ⟨g1, g2⟩
    simp only [clamp] at g1 g2
    omega
  · intro h
    rw [if_neg]
    rintro ⟨g1, g2⟩
    simp only [clamp] at g1 g2
    omega
  · intro h
    rw [if_neg]
    rintro ⟨g1, g2⟩
    simp only [clamp] at g1 g2
    omega
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by omega : 0 < (inside z ℓ (τ-2) qv (clamp qv ev s₀)).card)
    simp only [inside, Finset.mem_filter, Finset.mem_range] at hj
    have late : qv < s₀ := by
      by_contra hh; simp only [clamp] at hj; have := (zin j (by omega)).1; omega
    have zj := z_mono hz (Nat.zero_le j)
    simp only [clamp] at hj
    exact hPL late (by omega)
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by omega : 0 < (inside z ℓ (τ-2) (clamp qv ev s₃) ev).card)
    simp only [inside, Finset.mem_filter, Finset.mem_range] at hj
    have ins : s₃ < ev := by
      by_contra hh; simp only [clamp] at hj; have := (zin j (by omega)).2; omega
    have zj := z_mono hz (show j ≤ τ - 2 by omega)
    simp only [clamp] at hj
    exact hPR ins (by omega)

section Layout

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem unprep_count (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n) (hk : 1 ≤ k)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R X L₀ M R₀ S₀ S₁ : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    (pw : ProdWin T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁)
    (hnp : ¬ Prep T A'' E B'') :
    ∃ I0 I6 st1 st2 st3 st4 st5 st6 : ℕ,
      τ - 1 ≤ I0 + armMarks T (T.dec k) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ + I6 +
        (st1 + st2 + st3 + st4 + st5 + st6) ∧
      I0 ≤ 1 ∧ I6 ≤ 1 ∧ st1 ≤ 1 ∧ st2 ≤ 1 ∧ st3 ≤ 1 ∧ st4 ≤ 1 ∧ st5 ≤ 1 ∧ st6 ≤ 1 ∧
      (¬ q0 T (T.dec k) A'' E B'' L < s₀ → I0 = 0 ∧ st1 = 0) ∧
      (¬ s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length → I6 = 0 ∧ st6 = 0) ∧
      (s₀ + S₀.length ≤ q0 T (T.dec k) A'' E B'' L → st2 = 0) ∧
      (q0 T (T.dec k) A'' E B'' L + τ * V.length ≤ s₀ + S₀.length + (qq - pp) → st5 = 0) ∧
      (q0 T (T.dec k) A'' E B'' L < s₀ → q0 T (T.dec k) A'' E B'' L ≤ s₀ + S₀.length) ∧
      (s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length →
        s₀ + S₀.length + (qq - pp) ≤ q0 T (T.dec k) A'' E B'' L + τ * V.length) ∧
      (1 ≤ I0 → LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm) ∧
      (1 ≤ I6 → RightEnd T (T.dec k) A'' E B'' V L kr) ∧
      (LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm → RightEnd T (T.dec k) A'' E B'' V L kr →
        False) := by
  obtain ⟨pre, prod, npref, win, sx⟩ := pw
  obtain ⟨fw,stE,rightS,leftFl,rightBound,rightFrac,leftFrac,-⟩ := win
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨eX, -, -, anc'⟩ := fw.2.2.2.2.2.1
  have hLMR : L₀ = A'' ∧ M = E ∧ R₀ = B'' := by
    rcases anc' with ⟨-,h1,h2,h3⟩ | ⟨bad,-⟩
    · exact ⟨h1,h2,h3⟩
    · exact absurd bad hnp
  obtain ⟨h1,h2,h3⟩ := hLMR
  subst L₀
  subst M
  subst R₀
  subst X
  obtain ⟨inst,nr,data,word,-,-,can,noLong⟩ := id fw
  have hVl : 0 < V.length := nr.1.length_pos
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have hap : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ data.1).length_pos
  have wle : (w0 a₀ a₁ mm).length ≤ V.length := by
    have h := congrArg List.length eqY
    rw [yl, List.length_append] at h
    omega
  have hτmm : τ * (a₀ ++ a₁).length ≤ mm * (a₀ ++ a₁).length :=
    Nat.mul_le_mul_right _ data.2.2.1
  have wlen := w0_length a₀ a₁ mm
  have wpos : 0 < (w0 a₀ a₁ mm).length := by
    have := Nat.mul_le_mul_right (a₀ ++ a₁).length (show 1 ≤ τ by omega); omega
  have pin : GapMid.pw (a₀ ++ a₁) τ <:+: w0 a₀ a₁ mm := pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,-,-⟩ := stE.1
  have parts : S71d.seg (Cw T (T.dec k) A'' E B'') s₀ s₃ =
      S₀ ++ (S71d.seg (A'' ++ E ++ B'') pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split _ S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg (A'' ++ E ++ B'') hpq hqZ
  have stretchLen := GapMid.length_seg _ hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  obtain ⟨c, hc⟩ : ∃ c, c = s₀ + S₀.length := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c + (qq - pp) := ⟨_, rfl⟩
  rw [← hc] at first rest
  have cs : c ≤ s₃ := by omega
  have o1 : s₀ ≤ c := by omega
  have o5 : b ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split _ (S71d.seg (A'' ++ E ++ B'') pp qq) S₁ cs hs3C rest
  rw [oldLen, ← hb] at old last
  have bC : b ≤ (Cw T (T.dec k) A'' E B'').length := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b - c) = qq := by omega
  have align : ∀ i l, c ≤ i → i + l ≤ b →
      S71d.seg (Cw T (T.dec k) A'' E B'') i (i + l) =
        S71d.seg (A'' ++ E ++ B'') (pp + (i - c)) (pp + (i - c) + l) := fun i l lo hi =>
    L718.seg_aligned bC cb (by rw [eqEnd]; exact hqZ) (by rw [eqEnd]; exact old) lo hi
  have hcut1 : WinLow.cut1 A'' pp qq = max pp (min A''.length qq) := rfl
  have hcut2 : WinLow.cut2 A'' E pp qq =
      max (WinLow.cut1 A'' pp qq) (min (A''.length + E.length) qq) := rfl
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = c + (WinLow.cut1 A'' pp qq - pp) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = c + (WinLow.cut2 A'' E pp qq - pp) := ⟨_, rfl⟩
  have ord : c ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ b := by
    rw [hcut2, hcut1] at cut₂; rw [hcut1] at cut₁; omega
  have Efact : s₁ < s₂ → A''.length ≤ pp + (s₁ - c) ∧ pp + (s₂ - c) ≤ A''.length + E.length := by
    rw [hcut2, hcut1] at cut₂; rw [hcut1] at cut₁; omega
  clear hcut1 hcut2
  have decomp := P719.decomp (Cw T (T.dec k) A'' E B'') A'' B''
  change P719.dM (Cw T (T.dec k) A'' E B'') A'' B'' = _ at word
  rw [word] at decomp
  have whole : Cw T (T.dec k) A'' E B'' = (P719.lcp (Cw T (T.dec k) A'' E B'') A'' ++ L) ++
      GapMid.pw V τ ++ (R ++ P719.dQ (Cw T (T.dec k) A'' E B'') A'' B'') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg (Cw T (T.dec k) A'' E B'') (q0 T (T.dec k) A'' E B'' L)
      (q0 T (T.dec k) A'' E B'' L + τ * V.length) = GapMid.pw V τ := by
    apply S71d.seg_eq whole <;> simp [q0, off, Cw, GapMid.length_pw]
  have hCq : q0 T (T.dec k) A'' E B'' L + τ * V.length ≤ (Cw T (T.dec k) A'' E B'').length := by
    have hl := congrArg List.length whole
    simp only [List.length_append, GapMid.length_pw] at hl
    have hq0 : q0 T (T.dec k) A'' E B'' L =
        (P719.lcp (Cw T (T.dec k) A'' E B'') A'').length + L.length := rfl
    omega
  have word' : P719.mid (rankData T (tieCR T) (T.dec k)) A'' E B'' =
      L ++ GapMid.pw V (τ-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := CoreWide.block_of_midWide T (T.dec k) kr hVl word'
  have op : U.length = q0 T (T.dec k) A'' E B'' L + kr % V.length := offset
  have rm := Nat.mod_lt kr hVl
  have wAt : ∀ j, j + 1 ≤ τ - 1 →
      S71d.seg (Cw T (T.dec k) A'' E B'') (U.length + j * V.length)
        (U.length + j * V.length + (w0 a₀ a₁ mm).length) = w0 a₀ a₁ mm := by
    intro j h
    obtain ⟨S, hS, hl⟩ := CoreWide.core_word frame eqY (K := 0) (by omega : j + 0 + 1 ≤ τ - 1)
    have e := GapMid.seg_eq hS
    rw [hl, yl, GapMid.pat_zero] at e
    exact e
  have zz : ∀ i j, (i + j) * V.length = i * V.length + j * V.length := fun i j => Nat.add_mul i j _
  have hsplit : (τ - 2) * V.length + 2 * V.length = τ * V.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h2v : 2 * V.length ≤ τ * V.length := Nat.mul_le_mul_right _ (by omega)
  have noW : ∀ S' : Wd m, SideBit T S' → ¬ w0 a₀ a₁ mm <:+: S' := by
    intro S' hS' hsub
    rcases hS' with rfl | ⟨D', hD', hSD⟩
    · have := hsub.length_le; simp only [List.length_nil] at this; omega
    · exact side_noPow T hC hD' hSD data.1 (pin.trans hsub)
  have nS0 : ∀ j, j ≤ τ - 2 → s₀ ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ c → False := by
    intro j hj h1 h2
    apply noW S₀ side0
    rw [← wAt j (by omega), ← first]
    exact S71d.seg_sub _ h1 h2
  have nS1 : ∀ j, j ≤ τ - 2 → b ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ s₃ → False := by
    intro j hj h1 h2
    apply noW S₁ side1
    rw [← wAt j (by omega), ← last]
    exact S71d.seg_sub _ h1 h2
  have hE_seg : S71d.seg (A'' ++ E ++ B'') A''.length (A''.length + E.length) = E :=
    GapMid.seg_eq rfl
  have nE : ∀ j, j ≤ τ - 2 → s₁ ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ s₂ → False := by
    intro j hj h1 h2
    have al := align (U.length + j * V.length) (w0 a₀ a₁ mm).length (by omega) (by omega)
    rw [wAt j (by omega)] at al
    have sub : S71d.seg (A'' ++ E ++ B'') (pp + (U.length + j * V.length - c))
        (pp + (U.length + j * V.length - c) + (w0 a₀ a₁ mm).length) <:+: E := by
      have h := S71d.seg_sub (A'' ++ E ++ B'') (i := A''.length) (j := A''.length + E.length)
        (i' := pp + (U.length + j * V.length - c))
        (j' := pp + (U.length + j * V.length - c) + (w0 a₀ a₁ mm).length)
        (by have := Efact (by omega); omega)
        (by have := Efact (by omega); omega)
      rwa [hE_seg] at h
    have hw' : w0 a₀ a₁ mm <:+: E := by rw [al]; exact sub
    exact E_noPow T hk (by omega) hC inst.1.2.2.2.2.1 data.1 (pin.trans hw')
  have fshort : ∀ t t', q0 T (T.dec k) A'' E B'' L ≤ t → t ≤ t' →
      t' ≤ q0 T (T.dec k) A'' E B'' L + τ * V.length →
      (∃ b' ∈ (ctxR T).Root, FracPower b' (S71d.seg (Cw T (T.dec k) A'' E B'') t t')) →
      t' - t < V.length + τ * (a₀ ++ a₁).length := fun t t' h1 h2 h3 hf =>
    frac_short T hC nr data winSpell h1 h2 h3 hCq hf
  have fL : q0 T (T.dec k) A'' E B'' L < s₀ → ∀ i, i + 1 ≤ τ - 2 →
      q0 T (T.dec k) A'' E B'' L ≤ U.length + i * V.length →
      U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤ s₀ → False := by
    intro late i hi h1 h2
    obtain ⟨b', hb', hf⟩ := leftFrac late
    have e1 := zz i 1
    have h := fshort (U.length + i * V.length)
      (U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      h1 (by omega) (by omega)
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have fR : s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length → ∀ i, i + 1 ≤ τ - 2 →
      s₃ ≤ U.length + i * V.length →
      U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤
        q0 T (T.dec k) A'' E B'' L + τ * V.length → False := by
    intro inside' i hi h1 h2
    obtain ⟨b', hb', hf⟩ := rightFrac inside'.le
    have e1 := zz i 1
    have h := fshort (U.length + i * V.length)
      (U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      (by omega) (by omega) h2
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have leftE : q0 T (T.dec k) A'' E B'' L < s₀ →
      q0 T (T.dec k) A'' E B'' L + kr % V.length + (w0 a₀ a₁ mm).length ≤ s₀ →
      LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm := fun late h => by
    unfold LeftEnd; exact ⟨s₀, h, by omega, leftFrac late⟩
  have rightE : s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length →
      s₃ ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + (τ - 2) * V.length →
      RightEnd T (T.dec k) A'' E B'' V L kr := fun ins h => by
    unfold RightEnd; exact ⟨s₃, h, rightFrac ins.le⟩
  have twoE : LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm →
      RightEnd T (T.dec k) A'' E B'' V L kr → False := by
    intro hL hR
    unfold LeftEnd at hL
    unfold RightEnd at hR
    obtain ⟨x, hx1, hx2, hfl⟩ := hL
    obtain ⟨y, hy, hfr⟩ := hR
    exact twoEnd_contra T (by omega) hn nr data (N := τ) (by omega) winSpell hCq hx1 hx2 hfl hy hfr
  have zU : ∀ j, (fun j => U.length + j * V.length) (j+1) =
      (fun j => U.length + j * V.length) j + V.length := fun j => by
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hmarks : armMarks T (T.dec k) A'' E B'' V a₀ a₁ L A'' E kr mm s₀ pp qq S₀ =
      (inside (fun j => U.length + j * V.length) (w0 a₀ a₁ mm).length (τ-2)
        (clamp (q0 T (T.dec k) A'' E B'' L) (q0 T (T.dec k) A'' E B'' L + τ * V.length) c)
        (clamp (q0 T (T.dec k) A'' E B'' L) (q0 T (T.dec k) A'' E B'' L + τ * V.length) s₁)).card +
      (inside (fun j => U.length + j * V.length) (w0 a₀ a₁ mm).length (τ-2)
        (clamp (q0 T (T.dec k) A'' E B'' L) (q0 T (T.dec k) A'' E B'' L + τ * V.length) s₂)
        (clamp (q0 T (T.dec k) A'' E B'' L) (q0 T (T.dec k) A'' E B'' L + τ * V.length) b)).card := by
    simp only [armMarks, coresIn, op, cut₁, cut₂, hb, hc, Nat.add_assoc]
  have zin : ∀ j, j ≤ τ - 2 → q0 T (T.dec k) A'' E B'' L ≤ U.length + j * V.length ∧
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ q0 T (T.dec k) A'' E B'' L + τ * V.length := by
    intro j hj
    have := Nat.mul_le_mul_right V.length hj
    omega
  have hz0 : U.length + 0 * V.length = q0 T (T.dec k) A'' E B'' L + kr % V.length := by
    rw [Nat.zero_mul, Nat.add_zero, op]
  have hzt : U.length + (τ - 2) * V.length =
      q0 T (T.dec k) A'' E B'' L + kr % V.length + (τ - 2) * V.length := by rw [op]
  have key := count7 (z := fun j => U.length + j * V.length) (ω := armMarks T (T.dec k) A'' E B'' V a₀ a₁ L A'' E kr mm s₀ pp qq S₀)
    (PL := LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm) (PR := RightEnd T (T.dec k) A'' E B'' V L kr)
    hτ zU wpos wle zin o1 ord.1 ord.2.1 ord.2.2 o5 leftFl h2v nS0 nE nS1 fL fR
    (fun late h => leftE late (by rw [← hz0]; exact h))
    (fun ins h => rightE ins (by rw [← hzt]; exact h)) twoE hmarks
  rw [hb, hc] at key
  exact key

end Layout

theorem tightUnprepNone_of_cap {m n τ : ℕ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (cap : UnprepCap m n τ) : TightUnprepNone m n τ := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht ⟨hp, hl, hi⟩
  have hc := cap k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  obtain ⟨I0, I6, st1, st2, st3, st4, st5, st6, hcount, hI0, hI6, h1, h2, h3, h4, h5, h6,
    nl, nr, c2, c5, -, -, -, -, -⟩ := unprep_count s.val hτ hodd hn (by omega) s.property.1 pw hp
  obtain ⟨e0, e1⟩ := nl hl
  obtain ⟨e6, e6'⟩ := nr hi
  simp only [clipped] at hc
  split_ifs at hc with g1 g2 g2
  · have := c2 (by omega); have := c5 (by omega); omega
  · have := c2 (by omega); omega
  · have := c5 (by omega); omega
  · omega

theorem tightUnprepOne_of_cap {m n τ : ℕ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (cap : UnprepCap m n τ) (trim : UnprepClipTrim m n τ) : TightUnprepOne m n τ := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht ⟨hp, hli⟩
  have hc := cap k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  have htr := trim k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  obtain ⟨I0, I6, st1, st2, st3, st4, st5, st6, hcount, hI0, hI6, h1, h2, h3, h4, h5, h6,
    nl, nr, c2, c5, al, ar, le, re, two⟩ :=
    unprep_count s.val hτ hodd hn (by omega) s.property.1 pw hp
  simp only [clipped] at hc
  rcases hli with ⟨hl, hi⟩ | ⟨hl, hi⟩
  ·
    obtain ⟨e6, e6'⟩ := nr hi
    have anc := al hl
    split_ifs at hc with g1 g2 g2
    · omega
    · omega
    · have hω : 6 ≤ armMarks s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ := by
        omega
      have hI : 1 ≤ I0 := by omega
      exact two (le hI) ((htr hω).2 g2 hl)
    · have := c5 (by omega); omega
  ·
    obtain ⟨e0, e0'⟩ := nl hl
    have anc := ar hi
    split_ifs at hc with g1 g2 g2
    · omega
    · have hω : 6 ≤ armMarks s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ := by
        omega
      have hI : 1 ≤ I6 := by omega
      exact two ((htr hω).1 g1 hi) (re hI)
    · omega
    · have := c2 (by omega); omega

theorem tightUnprepBoth_of_cap {m n τ : ℕ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (both : UnprepTwoFlank m n τ) : TightUnprepBoth m n τ := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht ⟨hp, hl, hi⟩
  have hc := both k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hp hl hi
  obtain ⟨I0, I6, st1, st2, st3, st4, st5, st6, hcount, hI0, hI6, h1, h2, h3, h4, h5, h6,
    nl, nr, c2, c5, al, ar, le, re, two⟩ :=
    unprep_count s.val hτ hodd hn (by omega) s.property.1 pw hp
  by_cases b0 : 1 ≤ I0
  · by_cases b6 : 1 ≤ I6
    · exact two (le b0) (re b6)
    · omega
  · omega

end BurnsideOdd.Sp12D
