import BurnsideOdd.Tau11.AssemblyGeometry
import BurnsideOdd.Sp12DC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D

theorem count7_11 {z : ℕ → ℕ} {qv v ℓ τ s₀ c s₁ s₂ b s₃ ω : ℕ} {PL PR : Prop}
    (hτ : 11 ≤ τ) (hz : ∀ j, z (j+1) = z j + v) (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v)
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
      (1 ≤ I0 → PL) ∧ (1 ≤ I6 → PR) ∧ (PL → PR → False) ∧
      (s₂ = b → τ - 1 ≤ I0 + ω + I6 + (st1 + st2 + st3 + st4 + st6)) ∧
      (c = s₁ → τ - 1 ≤ I0 + ω + I6 + (st1 + st2 + st4 + st5 + st6)) := by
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
    fun h => by omega, fun h => by omega, ?_, ?_, two, ?_, ?_⟩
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
  ·
    intro hs
    subst hs
    obtain ⟨t6, ht6⟩ : ∃ t : ℕ → ℕ, t = cuts7 qv (clamp qv ev s₀) (clamp qv ev c)
        (clamp qv ev s₁) (clamp qv ev s₂) (clamp qv ev s₃) ev ev := ⟨_, rfl⟩
    have tm6 : ∀ i, i < 6 → t6 i ≤ t6 (i+1) := by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ht6, cuts7]
      · exact le_clamp qe
      · exact clamp_mono o1
      · exact clamp_mono o2
      · exact clamp_mono o3
      · exact clamp_mono o5
      · exact clamp_le
    have TC6 := tile_count (z := z) (v := v) (ℓ := ℓ) (N := τ - 2) (K := 6) (t := t6) hz
      hℓ hℓv tm6 (by simp only [ht6, cuts7]; exact (zin 0 (by omega)).1)
      (by simp only [ht6, cuts7]; exact (zin (τ-2) le_rfl).2)
    have SL6 := straddled_le (z := z) (ℓ := ℓ) (N := τ - 2) (K := 6) (t := t6) (q := qv) (e := ev)
      zin
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, ht6, cuts7] at TC6 SL6
    simp only [lt_self_iff_false, false_and, if_false, Nat.zero_add] at SL6
    have Ie : (inside z ℓ (τ-2) (clamp qv ev s₂) (clamp qv ev s₂)).card = 0 := inside_empty hℓ le_rfl
    rw [hω]
    omega
  ·
    intro hs
    subst hs
    obtain ⟨t6, ht6⟩ : ∃ t : ℕ → ℕ, t = cuts7 qv (clamp qv ev s₀) (clamp qv ev c)
        (clamp qv ev s₂) (clamp qv ev b) (clamp qv ev s₃) ev ev := ⟨_, rfl⟩
    have tm6 : ∀ i, i < 6 → t6 i ≤ t6 (i+1) := by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ht6, cuts7]
      · exact le_clamp qe
      · exact clamp_mono o1
      · exact clamp_mono o3
      · exact clamp_mono o4
      · exact clamp_mono o5
      · exact clamp_le
    have TC6 := tile_count (z := z) (v := v) (ℓ := ℓ) (N := τ - 2) (K := 6) (t := t6) hz
      hℓ hℓv tm6 (by simp only [ht6, cuts7]; exact (zin 0 (by omega)).1)
      (by simp only [ht6, cuts7]; exact (zin (τ-2) le_rfl).2)
    have SL6 := straddled_le (z := z) (ℓ := ℓ) (N := τ - 2) (K := 6) (t := t6) (q := qv) (e := ev)
      zin
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, ht6, cuts7] at TC6 SL6
    simp only [lt_self_iff_false, false_and, if_false, Nat.zero_add] at SL6
    have Ie : (inside z ℓ (τ-2) (clamp qv ev c) (clamp qv ev c)).card = 0 := inside_empty hℓ le_rfl
    rw [hω]
    omega

section Layout

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem unprep_count11 (hτ : 11 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n) (hk : 1 ≤ k)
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
      (1 ≤ I0 → Sp12D.LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm) ∧
      (1 ≤ I6 → Sp12D.RightEnd T (T.dec k) A'' E B'' V L kr) ∧
      (Sp12D.LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm → Sp12D.RightEnd T (T.dec k) A'' E B'' V L kr →
        False) ∧
      (WinLow.cut2 L₀ M pp qq = qq → τ - 1 ≤ I0 + armMarks T (T.dec k) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ + I6 +
        (st1 + st2 + st3 + st4 + st6)) ∧
      (WinLow.cut1 L₀ pp qq = pp → τ - 1 ≤ I0 + armMarks T (T.dec k) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ + I6 +
        (st1 + st2 + st4 + st5 + st6)) := by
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
      Sp12D.LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm := fun late h => by
    unfold Sp12D.LeftEnd; exact ⟨s₀, h, by omega, leftFrac late⟩
  have rightE : s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length →
      s₃ ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + (τ - 2) * V.length →
      Sp12D.RightEnd T (T.dec k) A'' E B'' V L kr := fun ins h => by
    unfold Sp12D.RightEnd; exact ⟨s₃, h, rightFrac ins.le⟩
  have twoE : Sp12D.LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm →
      Sp12D.RightEnd T (T.dec k) A'' E B'' V L kr → False := by
    intro hL hR
    unfold Sp12D.LeftEnd at hL
    unfold Sp12D.RightEnd at hR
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
  have key := count7_11 (z := fun j => U.length + j * V.length) (ω := armMarks T (T.dec k) A'' E B'' V a₀ a₁ L A'' E kr mm s₀ pp qq S₀)
    (PL := Sp12D.LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm) (PR := Sp12D.RightEnd T (T.dec k) A'' E B'' V L kr)
    hτ zU wpos wle zin o1 ord.1 ord.2.1 ord.2.2 o5 leftFl h2v nS0 nE nS1 fL fR
    (fun late h => leftE late (by rw [← hz0]; exact h))
    (fun ins h => rightE ins (by rw [← hzt]; exact h)) twoE hmarks
  rw [hb, hc] at key
  obtain ⟨I0, I6, t1, t2, t3, t4, t5, t6, k1, k2, k3, k4, k5, k6, kernel, k8, kBase, kMid, k11, k12, kUpper,
    kTop, k15, kLarge, kWide, kWider, kR, kL⟩ := key
  refine ⟨I0, I6, t1, t2, t3, t4, t5, t6, k1, k2, k3, k4, k5, k6, kernel, k8, kBase, kMid, k11, k12, kUpper,
    kTop, k15, kLarge, kWide, kWider, fun h => kR ?_, fun h => kL ?_⟩
  · rw [cut₂, h, hc]
  · rw [cut₁, h, hc]; omega

end Layout

def Reads34 {α : Type*} (C : RankCtx α) (U tail : List α) : Prop :=
  ∃ c ∈ C.Root, ∃ z Q j, U = Q ++ [z] ∧ j ≤ tail.length ∧ 34*c.length < j ∧
    FracPower c ([z] ++ tail.take j)

theorem same_predecessor {α : Type*} {C : RankCtx α} (ax : C.Axioms) (tau : C.τ = 11)
    {U W tail : List α} (hu : Reads34 C U tail) (hw : Reads34 C W tail) :
    ∃ z P Q, U = P ++ [z] ∧ W = Q ++ [z] := by
  obtain ⟨c,hc,z,P,h,up,hl,big,fc⟩ := hu
  obtain ⟨d,hd,y,Q,j,wq,jl,large,fd⟩ := hw
  let l := min h j
  have restrict {a : List α} {x : α} {s : ℕ}
      (f : FracPower a ([x] ++ tail.take s)) (le : l ≤ s) :
      FracPower a ([x] ++ tail.take l) := by
    have sub : tail.take l <+: tail.take s := List.take_prefix_take_left le
    exact S47.frac_sub f ((List.prefix_append_right_inj [x]).mpr sub).isInfix
  have f := restrict fc (Nat.min_le_left h j)
  have g := restrict fd (Nat.min_le_right h j)
  have c₁ := S47.frac_sub f (List.suffix_append _ _).isInfix
  have c₂ := S47.frac_sub g (List.suffix_append _ _).isInfix
  have len : (tail.take l).length = l := by rw [List.length_take]; dsimp [l]; omega
  have eq : c.length = d.length := by
    by_cases le : h ≤ j
    · exact (ax.root_length_eq hc hd c₁ c₂ (by rw [tau,len]; dsimp [l]; omega)).symm
    · exact ax.root_length_eq hd hc c₂ c₁ (by rw [tau,len]; dsimp [l]; omega)
  have suf := TurnProp.period_suffix f g eq (ax.root_primitive c hc).length_pos
    (by rw [len]; dsimp [l]; omega) le_rfl
  have same : z = y := by simpa using suf.eq_of_length rfl
  exact ⟨z,P,Q,up,same ▸ wq⟩

theorem selected_suffix11 {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    {L E R : Wd m} (floor : 413 ≤ n) (prod : ProdInst T (T.dec k) L E R) :
    ∃ A B D F tail : Wd m,
      A ∈ (rankData T (tieCR T) (T.dec k)).Can ∧ B ∈ (rankData T (tieCR T) (T.dec k)).Can ∧
      (T.dec k A B).A' = L ∧ (T.dec k A B).D₃ = E ∧ (T.dec k A B).B' = R ∧
      D = (T.dec k A B).D₁ ∧ F = winv (ctxR T).inv (T.dec k A B).D₂ ∧ tail = (T.dec k A B).X ∧
      A = L ++ D ++ tail ∧ winv (ctxR T).inv B = winv (ctxR T).inv R ++ F ++ tail ∧
      S47.Short (ctxR T) 11 D ∧ S47.Short (ctxR T) 11 F ∧
      (¬ Reads34 (ctxR T) (L ++ D) tail ∨ ¬ Reads34 (ctxR T) (winv (ctxR T).inv R ++ F) tail) := by
  classical
  obtain ⟨A,B,ca,cb,hL,hE,hR⟩ := prod
  let d := T.dec k A B
  have comp := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨tri,ea,eb,rd,_⟩ := T.ih10 k le_rfl A B (comp ca) (comp cb)
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  change (T.toTower.Tri k d.D₁ d.D₂ d.D₃) at tri
  have tri' : (ctxR T).Tri d.D₁ d.D₂ d.D₃ := by rwa [ctxR_Tri]
  have sh (s : Wd m) (hs : (ctxR T).Side s) : S47.Short (ctxR T) 11 s :=
    FinWide.sideBit_short ax (by change 1≤11; decide) le_rfl (Or.inr ⟨_,hs,List.infix_refl _⟩)
  change d.A'=L at hL
  change d.B'=R at hR
  change A=d.A'++d.D₁++d.X at ea
  change B=FreeGroup.invRev d.X++d.D₂++d.B' at eb
  change FreeGroup.reduce (A++B)=(d.A'++d.D₁)++(d.D₂++d.B') at rd
  rw [hL] at ea rd
  rw [hR] at eb rd
  refine ⟨A,B,d.D₁,winv (ctxR T).inv d.D₂,d.X,ca,cb,hL,hE,hR,rfl,rfl,rfl,ea,?_,
    sh _ ⟨_,_,_,tri',Or.inl rfl⟩,
    LayLarge.short_winv T ax (sh _ ⟨_,_,_,tri',Or.inr (Or.inl rfl)⟩),?_⟩
  · rw [eb]; simp only [ctxR_winv,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  by_cases l : Reads34 (ctxR T) (L++d.D₁) d.X
  · right; intro h
    obtain ⟨z,P,Q,up,vq⟩ := same_predecessor ax rfl l h
    have red : FreeGroup.IsReduced ((L++d.D₁) ++ FreeGroup.invRev
        (winv (ctxR T).inv R ++ winv (ctxR T).inv d.D₂)) := by
      simp only [ctxR_winv,FreeGroup.invRev_append,FreeGroup.invRev_invRev,← rd]
      exact FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem
    rw [up,vq,FreeGroup.invRev_append] at red
    exact Tower.not_isReduced_cancel (c:=z) (x:=P) (y:=FreeGroup.invRev Q)
      (by simpa only [List.append_assoc] using red)
  · exact Or.inl l

structure UWin (m n rank : ℕ) where
  stage : Final5.Stage3 m n 11 (rank+1+1)
  (A B left middle right V a₀ a₁ gap L R X l₀ mid r₀ S₀ S₁ : Wd m)
  (kr mm s₀ s₃ pp qq : ℕ)
  valid : ProdWin stage.val A B left middle right V a₀ a₁ gap L R kr mm X l₀ mid r₀ s₀ s₃ pp qq S₀ S₁
  tight : Tight stage.val V
  direct : ¬ Prep stage.val left middle right
  guards : Sp12AO.GuardsS2 stage.val (stage.val.dec (rank+1+1)) left middle right V L X l₀ mid
    s₀ s₃ pp qq

open Classical in
noncomputable def outer (clip marked : Prop) : ℕ :=
  if clip then (if marked then 2 else 1) else 0

namespace UWin
variable {m n r : ℕ} (d : UWin m n r)
abbrev T := d.stage.val
noncomputable abbrev dec := d.T.dec (r+1+1)
noncomputable abbrev q := q0 d.T d.dec d.left d.middle d.right d.L
abbrev c := d.s₀+d.S₀.length
abbrev b := d.c+(d.qq-d.pp)
noncomputable abbrev ev := d.q+11*d.V.length
noncomputable abbrev nl := coresIn d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm
  (d.s₀ + d.S₀.length) (d.s₀ + (d.S₀.length + (WinLow.cut1 d.l₀ d.pp d.qq - d.pp)))
noncomputable abbrev nr := coresIn d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm
  (d.s₀ + d.S₀.length + (WinLow.cut2 d.l₀ d.mid d.pp d.qq - d.pp)) (d.s₀ + d.S₀.length + (d.qq - d.pp))
abbrev leftEnd := Sp12D.LeftEnd d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm
abbrev rightEnd := Sp12D.RightEnd d.T d.dec d.left d.middle d.right d.V d.L d.kr
noncomputable abbrev ol := outer (d.c<d.q) d.leftEnd
noncomputable abbrev orr := outer (d.ev<d.b) d.rightEnd
def Selected (A₁ B₁ : Wd m) : Prop :=
  A₁ ∈ (rankData d.T (tieCR d.T) d.dec).Can ∧ B₁ ∈ (rankData d.T (tieCR d.T) d.dec).Can ∧
    (d.dec A₁ B₁).A' = d.left ∧ (d.dec A₁ B₁).D₃ = d.middle ∧ (d.dec A₁ B₁).B' = d.right
abbrev readL (A₁ B₁ : Wd m) : Prop :=
  Reads34 (ctxR d.T) (d.left ++ (d.dec A₁ B₁).D₁) (d.dec A₁ B₁).X
abbrev readR (A₁ B₁ : Wd m) : Prop :=
  Reads34 (ctxR d.T) (winv (ctxR d.T).inv d.right ++ winv (ctxR d.T).inv (d.dec A₁ B₁).D₂)
    (d.dec A₁ B₁).X
end UWin

def FarSave11 (m n : ℕ) : Prop :=
  ∀ r (d : UWin m n r) (A₁ B₁ : Wd m), d.Selected A₁ B₁ →
    (¬ d.c<d.q → d.nl = 1 → d.ev<d.b → ¬ d.readR A₁ B₁ → d.nr ≤ d.orr+1) ∧
    (¬ d.ev<d.b → d.nr = 1 → d.c<d.q → ¬ d.readL A₁ B₁ → d.nl ≤ d.ol+1)

def ClipNorm11 (m n : ℕ) : Prop :=
  ∀ r (d : UWin m n r) (A₁ B₁ : Wd m), d.Selected A₁ B₁ →
    (d.c<d.q → d.nl ≤ d.ol+3) ∧ (d.ev<d.b → d.nr ≤ d.orr+3) ∧
    (d.c<d.q → 2 ≤ d.nr → ¬ d.readL A₁ B₁ → d.nl ≤ d.ol+1) ∧
    (d.ev<d.b → 2 ≤ d.nl → ¬ d.readR A₁ B₁ → d.nr ≤ d.orr+1)

theorem ol_cases {m n r : ℕ} (d : UWin m n r) (clip : d.c<d.q) :
    (d.ol = 1 ∧ ¬ d.leftEnd) ∨ (d.ol = 2 ∧ d.leftEnd) := by
  by_cases h : d.leftEnd
  · right; refine ⟨?_, h⟩; unfold UWin.ol outer; rw [if_pos clip, if_pos h]
  · left; refine ⟨?_, h⟩; unfold UWin.ol outer; rw [if_pos clip, if_neg h]

theorem orr_cases {m n r : ℕ} (d : UWin m n r) (clip : d.ev<d.b) :
    (d.orr = 1 ∧ ¬ d.rightEnd) ∨ (d.orr = 2 ∧ d.rightEnd) := by
  by_cases h : d.rightEnd
  · right; refine ⟨?_, h⟩; unfold UWin.orr outer; rw [if_pos clip, if_pos h]
  · left; refine ⟨?_, h⟩; unfold UWin.orr outer; rw [if_pos clip, if_neg h]

end BurnsideOdd.CLUnprep
