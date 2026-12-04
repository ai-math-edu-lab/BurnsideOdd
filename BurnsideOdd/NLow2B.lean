import BurnsideOdd.NLow2

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

section CutGlue1

variable {α : Type*} {C : RankCtx α}

open S47

theorem ex_lt_one (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {U V : List α}
    {t : List α × List α × List α} (ht : t ∈ occs C k (U ++ [] ++ V))
    (hbig : Big C k (lpart U t) ∨ Big C k (rpart U [] t)) :
    ex C k U [] t < k := by
  classical
  obtain ⟨hB, hM, -⟩ := mem_occs.mp ht
  obtain ⟨c, hc, hf⟩ := hM.1
  have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
  have hk0 : (0 : ℚ) < k := by have := Nat.cast_nonneg (α := ℚ) C.τ; linarith
  have hkc : (0 : ℚ) < k * c.length := mul_pos hk0 hcp
  have e := ex_mul hC hk ht hc hf
  have hm : (mpart U [] t).length = 0 := by
    have := (mpart_infix hB).length_le
    simpa using this
  have hfl : FracPower c (lpart U t) := frac_sub hf ⟨[], mpart U [] t ++ rpart U [] t, by
    rw [List.nil_append, ← List.append_assoc]; exact (parts_eq U [] t).symm⟩
  have hfr : FracPower c (rpart U [] t) := frac_sub hf ⟨lpart U t ++ mpart U [] t, [],
    by rw [List.append_nil]; exact (parts_eq U [] t).symm⟩
  rw [hm, Nat.cast_zero, zero_add] at e
  refine div_lt_of hcp ?_
  rw [e]
  rcases hbig with h | h
  · have b2 : (if Big C k (rpart U [] t) then 0 else ((rpart U [] t).length : ℚ)) <
        k * c.length := by
      split_ifs with h2
      · exact hkc
      · exact not_big_lt hc hfr h2
    rw [ite_cond_eq_true _ _ (eq_true h)]
    linarith
  · have b1 : (if Big C k (lpart U t) then 0 else ((lpart U t).length : ℚ)) < k * c.length := by
      split_ifs with h1
      · exact hkc
      · exact not_big_lt hc hfl h1
    rw [ite_cond_eq_true _ _ (eq_true h)]
    linarith

theorem big_parts (hC : C.Axioms) {k : ℚ} {S P S' s₁ p₁ P' b P₀ x y S₀ : List α}
    (hb : b ∈ C.Root) (hf : FracPower b (s₁ ++ p₁)) (hS : S = S' ++ s₁) (_hP : P = p₁ ++ P')
    (hS' : S' = P₀ ++ x) (_hP' : P' = y ++ S₀) (hMW : C.MaxOcc P₀ (x ++ (s₁ ++ p₁) ++ y) S₀)
    (hl : (C.τ + 1) * b.length ≤ s₁.length ∨ (C.τ + 1) * b.length ≤ p₁.length)
    (hkb : k * b.length ≤ s₁.length ∨ k * b.length ≤ p₁.length) :
    Big C k (lpart S (P₀, x ++ (s₁ ++ p₁) ++ y, S₀)) ∨
      Big C k (rpart S [] (P₀, x ++ (s₁ ++ p₁) ++ y, S₀)) := by
  obtain ⟨c₀, hc₀, hf₀⟩ := hMW.1
  have hfsp : FracPower c₀ (s₁ ++ p₁) := frac_sub hf₀ ⟨x, y, rfl⟩
  have hcl : c₀.length = b.length := by
    have hl' : (C.τ + 1) * b.length ≤ (s₁ ++ p₁).length := by
      rw [List.length_append]; rcases hl with h | h <;> omega
    exact hC.root_length_eq hb hc₀ hf hfsp hl'
  have e : x ++ (s₁ ++ p₁) ++ y = (x ++ s₁) ++ (p₁ ++ y) := by simp only [List.append_assoc]
  have hn : S.length - P₀.length = (x ++ s₁).length := by
    rw [hS, hS']; simp only [List.length_append]; omega
  have hlp : lpart S (P₀, x ++ (s₁ ++ p₁) ++ y, S₀) = x ++ s₁ := by
    show (x ++ (s₁ ++ p₁) ++ y).take (S.length - P₀.length) = _
    rw [hn, e, List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)]
  have hrp : rpart S [] (P₀, x ++ (s₁ ++ p₁) ++ y, S₀) = p₁ ++ y := by
    show (x ++ (s₁ ++ p₁) ++ y).drop ((S ++ []).length - P₀.length) = _
    rw [List.append_nil, hn, e, List.drop_append_of_le_length (le_refl _),
      List.drop_eq_nil_of_le (le_refl _), List.nil_append]
  rcases hkb with h | h
  · left
    rw [hlp]
    refine ⟨c₀, hc₀, frac_sub hf₀ ⟨[], p₁ ++ y, by simp [List.append_assoc]⟩, ?_⟩
    rw [hcl, List.length_append]
    push_cast
    have := Nat.cast_nonneg (α := ℚ) x.length
    linarith
  · right
    rw [hrp]
    refine ⟨c₀, hc₀, frac_sub hf₀ ⟨x ++ s₁, [], by simp [List.append_assoc]⟩, ?_⟩
    rw [hcl, List.length_append]
    push_cast
    have := Nat.cast_nonneg (α := ℚ) y.length
    linarith

theorem sum_ex_single1 (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k)
    {S P S' s₁ p₁ P' b : List α} (hb : b ∈ C.Root) (hf : FracPower b (s₁ ++ p₁))
    (hS : S = S' ++ s₁) (hP : P = p₁ ++ P')
    (hs : (C.τ + 1) * b.length ≤ s₁.length ∨ S' = [])
    (hp : (C.τ + 1) * b.length ≤ p₁.length ∨ P' = [])
    (hl : (C.τ + 1) * b.length ≤ s₁.length ∨ (C.τ + 1) * b.length ≤ p₁.length)
    (hkb : k * b.length ≤ s₁.length ∨ k * b.length ≤ p₁.length) :
    ∑ t ∈ occs C k (S ++ [] ++ P), ex C k S [] t < k := by
  classical
  have hk0 : (0 : ℚ) < k := by have := Nat.cast_nonneg (α := ℚ) C.τ; linarith
  have hfs₁ : FracPower b s₁ := frac_sub hf ⟨[], p₁, by simp⟩
  have hfp₁ : FracPower b p₁ := frac_sub hf ⟨s₁, [], by simp⟩
  obtain ⟨P₀, x, y, S₀, hS', hP', hMW⟩ := C.exists_maxOcc ⟨b, hb, hf⟩ S' P'
  set tW : List α × List α × List α := (P₀, x ++ (s₁ ++ p₁) ++ y, S₀) with htW
  have hword : S ++ [] ++ P = S' ++ s₁ ++ (p₁ ++ P') := by
    rw [hS, hP]; simp [List.append_assoc]
  have hWw : S ++ [] ++ P = tW.1 ++ tW.2.1 ++ tW.2.2 := by
    rw [hword, hS', hP']; simp [htW, List.append_assoc]
  have hlS : S.length = S'.length + s₁.length := by rw [hS, List.length_append]
  have hWa : tW.1.length ≤ S'.length := by
    simp only [htW, hS', List.length_append]; omega
  have hWe : S'.length + s₁.length + p₁.length ≤ tW.1.length + tW.2.1.length := by
    simp only [htW, hS', List.length_append]; omega
  have cross : ∀ t ∈ occs C k (S ++ [] ++ P), t.1.length < S.length →
      S.length < t.1.length + t.2.1.length → t = tW := by
    intro t ht h1 h2
    obtain ⟨hB, hM, -⟩ := mem_occs.mp ht
    have hB' : S' ++ s₁ ++ (p₁ ++ P') = t.1 ++ t.2.1 ++ t.2.2 := hword.symm.trans hB
    have hW' : S' ++ s₁ ++ (p₁ ++ P') = tW.1 ++ tW.2.1 ++ tW.2.2 := hword.symm.trans hWw
    have hB2 : (S' ++ s₁) ++ p₁ ++ P' = t.1 ++ t.2.1 ++ t.2.2 := by
      rw [← hB']; simp [List.append_assoc]
    have hW2 : (S' ++ s₁) ++ p₁ ++ P' = tW.1 ++ tW.2.1 ++ tW.2.2 := by
      rw [← hW']; simp [List.append_assoc]
    have hB3 : S' ++ (s₁ ++ p₁) ++ P' = t.1 ++ t.2.1 ++ t.2.2 := by
      rw [← hB']; simp [List.append_assoc]
    have useP : (C.τ + 1) * b.length ≤ p₁.length →
        S'.length + s₁.length + p₁.length ≤ t.1.length + t.2.1.length → t = tW := by
      intro hl' he
      exact cover_uniq hC hb hfp₁ hl' hB2 hM (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega) hW2 hMW
        (by simp only [htW, hS', List.length_append]; omega)
        (by simp only [List.length_append]; omega)
    have useS : (C.τ + 1) * b.length ≤ s₁.length → t.1.length ≤ S'.length → t = tW := by
      intro hl' ha
      exact cover_uniq hC hb hfs₁ hl' hB' hM ha (by omega) hW' hMW hWa (by omega)
    have inside : S'.length ≤ t.1.length →
        t.1.length + t.2.1.length ≤ S'.length + (s₁ ++ p₁).length →
        t.1.length = S'.length ∧ t.1.length + t.2.1.length = S'.length + (s₁ ++ p₁).length :=
      fun ha he => inside_eq ⟨b, hb, hf⟩ hB3.symm hM ha he
    have htot := congrArg List.length hB'
    simp only [List.length_append] at htot
    by_cases ha : t.1.length ≤ S'.length
    · rcases hs with hs | hs
      · exact useS hs ha
      · have hS0 : S'.length = 0 := by rw [hs]; rfl
        rcases hl with hl | hl
        · exact useS hl ha
        · by_cases he : S'.length + s₁.length + p₁.length ≤ t.1.length + t.2.1.length
          · exact useP hl he
          · have := inside (by omega) (by simp only [List.length_append]; omega)
            simp only [List.length_append] at this
            omega
    · by_cases he : t.1.length + t.2.1.length ≤ S'.length + (s₁ ++ p₁).length
      · have := inside (by omega) he
        omega
      · simp only [List.length_append] at he
        rcases hp with hp | hp
        · exact useP hp (by omega)
        · rw [hp] at htot
          simp only [List.length_nil] at htot
          omega
  have hzero : ∀ t ∈ occs C k (S ++ [] ++ P), t ≠ tW → ex C k S [] t = 0 := by
    intro t ht hne
    refine ex_zero hC hk ht ?_
    by_contra hcon
    push Not at hcon
    simp only [List.append_nil] at hcon
    exact hne (cross t ht (by omega) hcon.1)
  by_cases hW : tW ∈ occs C k (S ++ [] ++ P)
  · rw [Finset.sum_eq_single_of_mem tW hW (fun t ht hne => hzero t ht hne)]
    refine ex_lt_one hC hk hW ?_
    exact big_parts hC hb hf hS hP hS' hP' hMW hl hkb
  · rw [Finset.sum_eq_zero (fun t ht => hzero t ht (fun h => hW (h ▸ ht)))]
    linarith

end CutGlue1

theorem l6_big (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {y₁ y₂ M b : Wd m} (hb : b ∈ Rt T (i + 1)) (hf : FracPower b (y₁ ++ y₂))
    (g₁ : (3 * τ + 2) * b.length ≤ y₁.length) (g₂ : (3 * τ + 2) * b.length ≤ y₂.length) :
    dPrime T i (y₂ ++ M ++ y₁) < dArt T i (y₂ ++ M ++ y₁) + (3 * τ + 2) := by
  have h₁ : (τ + 1) * b.length ≤ y₁.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) g₁
  have h₂ : (τ + 1) * b.length ≤ y₂.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) g₂
  have q₁ : (((3 * τ + 2 : ℕ) : ℚ)) * b.length ≤ y₁.length := by exact_mod_cast g₁
  have q₂ : (((3 * τ + 2 : ℕ) : ℚ)) * b.length ≤ y₂.length := by exact_mod_cast g₂
  have hk : ((T.ctxS (i + 1) τ).τ : ℚ) + 1 ≤ ((3 * τ + 2 : ℕ) : ℚ) := by
    show (τ : ℚ) + 1 ≤ ((3 * τ + 2 : ℕ) : ℚ)
    push_cast; linarith [(Nat.cast_nonneg τ : (0 : ℚ) ≤ τ)]
  have hk2 : ((3 * τ + 2 : ℚ)) = ((3 * τ + 2 : ℕ) : ℚ) := by push_cast; ring
  rw [hk2]
  obtain ⟨X, hX⟩ : ∃ X, X = y₂ ++ M ++ y₁ := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨j, hj, hd⟩ := dPrime_attained T i X
  rw [hd, List.rotate_eq_drop_append_take hj]
  have key : ∀ {S' s₁ p₁ P' : Wd m},
      X.drop j = S' ++ s₁ → X.take j = p₁ ++ P' → FracPower b (s₁ ++ p₁) →
      ((τ + 1) * b.length ≤ s₁.length ∨ S' = []) → ((τ + 1) * b.length ≤ p₁.length ∨ P' = []) →
      ((τ + 1) * b.length ≤ s₁.length ∨ (τ + 1) * b.length ≤ p₁.length) →
      ((((3 * τ + 2 : ℕ) : ℚ)) * b.length ≤ s₁.length ∨
        (((3 * τ + 2 : ℕ) : ℚ)) * b.length ≤ p₁.length) →
      dArt T i (X.drop j ++ X.take j) < dArt T i X + ((3 * τ + 2 : ℕ) : ℚ) := by
    intro S' s₁ p₁ P' hS hP hf' hs hp hl hkb
    have h1 := dsum_cut (C := T.ctxS (i + 1) τ) hC hk (X.drop j) (X.take j)
    have h2 := dsum_glue (C := T.ctxS (i + 1) τ) hC hk (X.take j) (X.drop j)
    have h3 := sum_ex_single1 (C := T.ctxS (i + 1) τ) hC hk hb hf' hS hP hs hp hl hkb
    rw [List.append_nil] at h1 h3
    rw [List.take_append_drop] at h2
    unfold dArt
    linarith
  by_cases hj1 : j ≤ y₂.length
  · have e1 : X = y₂ ++ (M ++ y₁) := by rw [hX, List.append_assoc]
    have ht : X.take j = y₂.take j ++ [] := by
      rw [e1, List.take_append_of_le_length hj1, List.append_nil]
    have hd' : X.drop j = (y₂.drop j ++ M) ++ y₁ := by
      rw [e1, List.drop_append_of_le_length hj1, List.append_assoc]
    refine key hd' ht ?_ (Or.inl h₁) (Or.inr rfl) (Or.inl h₁) (Or.inl q₁)
    exact S47.frac_sub hf ⟨[], y₂.drop j, by
      rw [List.nil_append, List.append_assoc, List.take_append_drop]⟩
  by_cases hj2 : j ≤ (y₂ ++ M).length
  · have e1 : X = (y₂ ++ M) ++ y₁ := hX
    have hl2 : y₂.length ≤ j := by omega
    have ht : X.take j = y₂ ++ M.take (j - y₂.length) := by
      rw [e1, List.take_append_of_le_length hj2, List.take_append, List.take_of_length_le hl2]
    have hd' : X.drop j = M.drop (j - y₂.length) ++ y₁ := by
      rw [e1, List.drop_append_of_le_length hj2, List.drop_append, List.drop_of_length_le hl2,
        List.nil_append]
    exact key hd' ht hf (Or.inl h₁) (Or.inl h₂) (Or.inl h₁) (Or.inl q₁)
  · have e1 : X = (y₂ ++ M) ++ y₁ := hX
    have hl2 : (y₂ ++ M).length ≤ j := by omega
    have ht : X.take j = y₂ ++ (M ++ y₁.take (j - (y₂ ++ M).length)) := by
      rw [e1, List.take_append, List.take_of_length_le hl2, List.append_assoc]
    have hd' : X.drop j = [] ++ y₁.drop (j - (y₂ ++ M).length) := by
      rw [e1, List.drop_append, List.drop_of_length_le hl2]
    refine key hd' ht ?_ (Or.inr rfl) (Or.inl h₂) (Or.inr h₂) (Or.inr q₂)
    exact S47.frac_sub hf ⟨y₁.take (j - (y₂ ++ M).length), [], by
      rw [List.append_nil, ← List.append_assoc, List.take_append_drop]⟩

theorem c1EstLowH (T : Tower m n τ δ R) {i : ℕ} {ℓ : ℕ} (hℓ : τ + 1 ≤ ℓ) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hcl : S47.Classif (T.ctxS (i + 1) τ)) (hτ : 2 ≤ τ) {th : ℕ} (ht3 : 3 * τ + 2 ≤ th)
    (htn : th + 8 * τ + 4 ≤ n)
    {X Z P' S' u a v Pz Qz e₁ e₂ M' T₁ T₂ b : Wd m}
    (t : S47h.TurnG (T.ctxS (i + 1) τ) X Z P' u S' a v)
    (hlong : th * a.length < u.length)
    (hlow : u.length + τ * a.length ≤ n * a.length) (hb : b ∈ Rt T (i + 1))
    (hP : P' = Pz ++ (List.replicate (ℓ + ℓ) b).flatten ++ e₁ ++ T₁)
    (hS : S' = T₂ ++ e₂ ++ (List.replicate (ℓ + ℓ) b).flatten ++ Qz)
    (hZ : Z = Pz ++ (List.replicate (ℓ + ℓ) b).flatten ++ e₁ ++ M' ++ e₂ ++
      (List.replicate (ℓ + ℓ) b).flatten ++ Qz) :
    dArt T i ((List.replicate ℓ b).flatten ++ (e₁ ++ M' ++ e₂) ++
        (List.replicate ℓ b).flatten) + (2 * (th : ℚ) - n - 12 * τ - 6) ≤
      dArt T i ((List.replicate ℓ b).flatten ++ (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++
        (List.replicate ℓ b).flatten) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (List.replicate ℓ b).flatten := ⟨_, rfl⟩
  have hblk : (List.replicate (ℓ + ℓ) b).flatten = y ++ y := by
    rw [hy, ← flatten_replicate_add]
  rw [hblk] at hP hS hZ
  rw [← hy]
  have hP' : P' = (Pz ++ y) ++ ((y ++ e₁) ++ T₁) := by rw [hP]; simp only [List.append_assoc]
  have hS' : S' = (T₂ ++ (e₂ ++ y)) ++ (y ++ Qz) := by rw [hS]; simp only [List.append_assoc]
  have hZ' : Z = (Pz ++ y) ++ ((y ++ e₁) ++ M' ++ (e₂ ++ y)) ++ (y ++ Qz) := by
    rw [hZ]; simp only [List.append_assoc]
  have hsrc : y ++ (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++ y =
      ((y ++ e₁) ++ T₁) ++ u ++ (T₂ ++ (e₂ ++ y)) := by simp only [List.append_assoc]
  have hdst : y ++ (e₁ ++ M' ++ e₂) ++ y = (y ++ e₁) ++ M' ++ (e₂ ++ y) := by
    simp only [List.append_assoc]
  rw [hsrc, hdst]
  have hX : P' ++ u ++ S' ∈ (T.ctxS (i + 1) τ).Can := t.hA ▸ t.can
  have hmax : (T.ctxS (i + 1) τ).MaxOcc ((y ++ e₁) ++ T₁) u (T₂ ++ (e₂ ++ y)) := by
    have h1 := t.max
    rw [hP', hS'] at h1
    exact maxOcc_restrR (maxOcc_restrL h1)
  have hap : 0 < a.length := S47.root_pos hC t.root
  have hapq : (0 : ℚ) < a.length := by exact_mod_cast hap
  have hfa : FracPower a u := S47h.compl_fracPower t.compl
  have hlam : (th : ℚ) < u.length / a.length := by
    rw [lt_div_iff₀ hapq]
    exact_mod_cast hlong
  have hthn : (th : ℚ) + 8 * τ + 4 ≤ n := by exact_mod_cast htn
  have hτq : (2 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hbig : (3 * τ + 2) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ ht3) hlong.le
  have hτu : (T.ctxS (i + 1) τ).τ * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (show τ ≤ 3 * τ + 2 by omega)) hbig
  have hkk : (T.ctxS (i + 1) τ).τ + 1 ≤ 3 * τ + 2 := by show τ + 1 ≤ 3 * τ + 2; omega
  have hyb : FracPower b y := ⟨ℓ, by rw [hy]⟩
  have hy_side : ∀ D, (T.ctxS (i + 1) τ).Side D → ¬ y <:+: D := by
    intro D hD hyD
    have h1 := S47.side_short hC hD b hb y hyD hyb
    rw [hy, length_flatten_replicate] at h1
    have h2 : τ * b.length ≤ ℓ * b.length := Nat.mul_le_mul_right _ (by omega)
    have h3 : (T.ctxS (i + 1) τ).S = τ := rfl
    rw [h3] at h1
    omega
  unfold dArt
  have hv : (T.ctxS (i + 1) τ).IsCompl a u v := by
    rcases t.compl with h | h
    · exact h
    · exfalso
      have h1 := h.length
      have h2 : 0 < τ * a.length := Nat.mul_pos (by omega) hap
      have h3 : (T.ctxS (i + 1) τ).n = n := rfl
      rw [h3] at h1
      omega
  rcases S47.turn_cases hC (show τ ≤ τ from le_rfl) hcl hX t.max t.root hv hτu with
    ⟨L'', D₁, D₂, D₃, v', E₁, E₂, E₃, R'', T2, hv'⟩ |
    ⟨L'', Q₁, Q₂, Q₃, R'', hres, hL'', hR'', sm⟩
  ·
    have hres' : Z = L'' ++ (D₃ ++ v' ++ E₃) ++ R'' := by
      rw [t.hB, T2.hres]; simp only [List.append_assoc]
    have hD₁ : D₁.length ≤ ((y ++ e₁) ++ T₁).length := by
      by_contra hcon
      push Not at hcon
      have h1 : (y ++ e₁) ++ T₁ <:+ D₁ :=
        List.suffix_of_suffix_length_le ⟨Pz ++ y, hP'.symm⟩ ⟨L'', T2.hL.symm⟩ hcon.le
      exact hy_side D₁ ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
        (List.IsInfix.trans (⟨[], e₁ ++ T₁, by simp only [List.nil_append, List.append_assoc]⟩ :
          y <:+: (y ++ e₁) ++ T₁) h1.isInfix)
    have hE₂ : E₂.length ≤ (T₂ ++ (e₂ ++ y)).length := by
      by_contra hcon
      push Not at hcon
      have h1 : T₂ ++ (e₂ ++ y) <+: E₂ :=
        List.prefix_of_prefix_length_le ⟨y ++ Qz, hS'.symm⟩ ⟨R'', T2.hR.symm⟩ hcon.le
      exact hy_side E₂ ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inl rfl)⟩
        (List.IsInfix.trans (⟨T₂ ++ e₂, [], by simp only [List.append_nil, List.append_assoc]⟩ :
          y <:+: T₂ ++ (e₂ ++ y)) h1.isInfix)
    obtain ⟨L₀, hL'', hLL⟩ := split_suf (hP'.symm.trans T2.hL) hD₁
    obtain ⟨R₀, hR'', hRR⟩ := split_pre (hS'.symm.trans T2.hR) hE₂
    have hB : (y ++ e₁) ++ M' ++ (e₂ ++ y) = L₀ ++ (D₃ ++ v' ++ E₃) ++ R₀ := by
      have e : (Pz ++ y) ++ ((y ++ e₁) ++ M' ++ (e₂ ++ y)) ++ (y ++ Qz) =
          (Pz ++ y) ++ (L₀ ++ (D₃ ++ v' ++ E₃) ++ R₀) ++ (y ++ Qz) := by
        rw [← hZ', hres', hL'', hR'']; simp only [List.append_assoc]
      exact List.append_cancel_left (List.append_cancel_right e)
    rw [hB]
    have hhi : u.length < (T.ctxS (i + 1) τ).n * a.length := by
      have h1 := hv.length
      have h2 := T2.length_v
      have h3 : 0 < v'.length := List.length_pos_iff.mpr T2.hne
      omega
    refine est_close hC hkk hmax t.root hfa hbig ⟨D₁, hLL.symm⟩ ⟨E₂, hRR.symm⟩ ?_
    have hbr := hC.root_inv a t.root
    have hbl : (winv (T.ctxS (i + 1) τ).inv a).length = a.length := winv_length _ _
    have hvb : v <+: (List.replicate (T.ctxS (i + 1) τ).n
        (winv (T.ctxS (i + 1) τ).inv a)).flatten := ⟨_, hv.append_winv⟩
    have hv'v : v' <:+: v := ⟨D₂, E₁, T2.hv.symm⟩
    have hv'f : FracPower (winv (T.ctxS (i + 1) τ).inv a) v' :=
      ⟨(T.ctxS (i + 1) τ).n, hv'v.trans hvb.isInfix⟩
    have h0V : (0 : ℚ) ≤ (v'.length + 2 * ((T.ctxS (i + 1) τ).S * a.length)) / a.length :=
      div_nonneg (by positivity) (Nat.cast_nonneg _)
    have h2 := sum_ex_longN hC (kk := 3 * τ + 2) (by show τ + 2 * τ + 2 ≤ 3 * τ + 2; omega)
      (S47.side_short hC T2.side_D₃) (S47.side_short hC T2.side_E₃) hbr hv'f
      (by rw [hbl]; exact hv') h0V (L' := L₀) (R' := R₀) (fun t' ht' hV => by
        obtain ⟨x₁, x₃, hw, hX1, hZ1⟩ := hV
        obtain ⟨-, hM, -⟩ := S47.mem_occs.mp ht'
        obtain ⟨c, hc, hf⟩ := hM.1
        rw [hw] at hf
        have h1 : x₁ <:+ L'' ++ D₃ := ⟨Pz ++ y ++ t'.1, by
          rw [hL'', List.append_assoc (Pz ++ y) L₀ D₃, hX1]; simp only [List.append_assoc]⟩
        have h3 : x₃ <+: E₃ ++ R'' := ⟨t'.2.2 ++ (y ++ Qz), by
          rw [hR'', ← List.append_assoc E₃, hZ1]; simp only [List.append_assoc]⟩
        obtain ⟨hca, hlt⟩ := S47.type2_contains_raw hC hX t.max t.root hv hhi hτu T2 hv'
          h1 h3 hc hf
        have hh' : ((T.ctxS (i + 1) τ).τ + 1) * c.length ≤ (x₁ ++ v' ++ x₃).length := by
          rw [hca]; simp only [List.length_append]; omega
        rw [hw, S47.meas_eq hC hc hf hh', hca]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hapq.le)
    have hvl := hv.length
    have hvl2 := T2.length_v
    have hn' : (T.ctxS (i + 1) τ).n = n := rfl
    have hS' : (T.ctxS (i + 1) τ).S = τ := rfl
    have hτ' : (T.ctxS (i + 1) τ).τ = τ := rfl
    rw [hn'] at hvl
    rw [hS'] at h0V h2
    rw [hτ'] at h2
    have e1 : (u.length : ℚ) + v.length = n * a.length := by exact_mod_cast hvl
    have e2 : (v.length : ℚ) = D₂.length + v'.length + E₁.length := by exact_mod_cast hvl2
    have e3 : ((v'.length : ℚ) + 2 * (τ * a.length)) / a.length =
        v'.length / a.length + 2 * τ := by
      rw [add_div, ← mul_assoc, mul_div_assoc, div_self hapq.ne', mul_one]
    have e4 : (v'.length : ℚ) / a.length ≤ n - u.length / a.length := by
      rw [div_le_iff₀ hapq, sub_mul, div_mul_cancel₀ _ hapq.ne']
      have : (0 : ℚ) ≤ D₂.length := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ E₁.length := Nat.cast_nonneg _
      linarith
    push_cast at h2 e3 ⊢
    rw [e3] at h2
    linarith
  ·
    have hres' : Z = L'' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R'' := by rw [t.hB, hres]
    obtain ⟨L₀, Q, R₀, hB, hL₀, hR₀, hQ⟩ := win_short hZ' hres' (by rw [← hP']; exact hL'')
      (by rw [← hS']; exact hR'')
    rw [hB]
    have sQ : S47.Short (T.ctxS (i + 1) τ) (3 * τ + 1) Q := by
      rcases hQ with h | h
      · rw [h]; exact S47.short_nil hC (by omega)
      · exact sm.short.infix h
    refine est_close hC hkk hmax t.root hfa hbig hL₀ hR₀ ?_
    have h2 := sum_ex_shortN hC (kk := 3 * τ + 2) (m := 3 * τ + 1)
      (by show 2 * τ + 2 ≤ 3 * τ + 2; omega) (by omega) sQ (L' := L₀) (R' := R₀)
    have hτ' : (T.ctxS (i + 1) τ).τ = τ := rfl
    rw [hτ'] at h2
    push_cast at h2 ⊢
    linarith

theorem c1BlkLowH (T : Tower m n τ 0 R) (h11 : T.H11) {i : ℕ} {ℓ : ℕ} (hℓ : τ + 1 ≤ ℓ)
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hcls : S47.Classif (T.ctxS (i + 1) τ))
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ)) (G : CutExact T i)
    (hτ : 2 ≤ τ) {th : ℕ} (ht3 : 3 * τ + 2 ≤ th) (htn : th + 8 * τ + 4 ≤ n)
    {A : Wd m} {k : ℕ} {a u Rw : Wd m} (hA : A ∈ T.Cycl i)
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (L : Long725P T i th A k a u Rw)
    (hsh : A.rotate k = u ++ Rw) (hnb : ¬ Bounded T (i + 1) (4 * τ + (ℓ + ℓ)) Rw)
    (hlow : u.length + τ * a.length ≤ n * a.length) :
    ∃ (b M P Q : Wd m) (k' : ℕ), b ∈ Rt T (i + 1) ∧
      P ++ (List.replicate (ℓ + ℓ) b).flatten ++ M ++ (List.replicate (ℓ + ℓ) b).flatten ++
        Q ∈ T.Can i ∧
      cl1 T i ((List.replicate ℓ b).flatten ++ M ++ (List.replicate ℓ b).flatten) =
        cl1 T i (A.rotate k') ∧
      dArt T i ((List.replicate ℓ b).flatten ++ M ++ (List.replicate ℓ b).flatten) +
        (2 * (th : ℚ) - n - 12 * τ - 6) ≤ dPrime T i A := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have hμ : τ + 1 ≤ th := by omega
  obtain ⟨c, wR, hc, hfw, hin, hlw⟩ : ∃ c wR : Wd m, c ∈ Rt T (i + 1) ∧ FracPower c wR ∧
      wR <:+: Rw ∧ (4 * τ + (ℓ + ℓ)) * c.length < wR.length := by
    by_contra hcon
    apply hnb
    intro c wR hc hf hin
    by_contra hlt
    exact hcon ⟨c, wR, hc, hf, hin, by omega⟩
  obtain ⟨ρ₁, ρ₂, hRw⟩ := hin
  have hcl : 0 < c.length := (hC.root_primitive c hc).length_pos
  have e8 : (4 * τ + (ℓ + ℓ)) * c.length = 2 * τ * c.length + (ℓ + ℓ) * c.length +
      2 * τ * c.length := by ring
  have hfrest : FracPower c (wR.drop (2 * τ * c.length)) :=
    S47.frac_sub hfw (List.drop_suffix _ _).isInfix
  obtain ⟨j, hj⟩ := S44.rot_pow_prefix hcl hfrest (k := ℓ + ℓ) (by
    rw [List.length_drop]; omega)
  set b := c.rotate j with hbdef
  have hb : b ∈ Rt T (i + 1) := hC.root_rotate c hc j
  have hbl : b.length = c.length := List.length_rotate _ _
  obtain ⟨ω₂, hω₂⟩ := hj
  set ω₁ := wR.take (2 * τ * c.length) with hω₁def
  set blk := (List.replicate (ℓ + ℓ) b).flatten with hblk
  have hwR : wR = ω₁ ++ blk ++ ω₂ := by
    rw [List.append_assoc, hω₂, hω₁def, List.take_append_drop]
  have hω₁l : ω₁.length = 2 * τ * c.length := by rw [hω₁def, List.length_take]; omega
  have hblkl : blk.length = (ℓ + ℓ) * c.length := by rw [hblk, length_flatten_replicate, hbl]
  have hω₂l : 2 * τ * c.length ≤ ω₂.length := by
    have := congrArg List.length hwR
    simp only [List.length_append] at this
    omega
  have hfω₁ : FracPower c ω₁ := S47.frac_sub hfw ⟨[], blk ++ ω₂, by rw [hwR]; simp [List.append_assoc]⟩
  have hfω₂ : FracPower c ω₂ := S47.frac_sub hfw ⟨ω₁ ++ blk, [], by rw [hwR]; simp⟩
  have hRw' : Rw = ρ₁ ++ ω₁ ++ blk ++ ω₂ ++ ρ₂ := by rw [← hRw, hwR]; simp [List.append_assoc]
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q : Wd m, P ++ (List.replicate τ (A.rotate k)).flatten ++ Q ∈ T.Can i := by
    have hAne : A ≠ [] := ne_nil_of_pow_not_mem hAn
    obtain ⟨ρ, K, hρ, hK, hAρ⟩ := S41.exists_primitive_root _ A (le_refl _) hAne
    have hpowK : ∀ L, (List.replicate L A).flatten = (List.replicate (L * K) ρ).flatten := by
      intro L; rw [hAρ, S41.pow_mul]
    have hρrel : ∀ l, l ≤ i → (List.replicate n ρ).flatten ∉ T.Rel l := by
      intro l hl hmem
      apply hAn
      rw [hAρ]
      exact pow_mem_of_root (by omega) hmem
    obtain ⟨Lw, Rw₀, hw⟩ := cycl_witness T hA
    have hρρ : FreeGroup.IsReduced (ρ ++ ρ) := by
      apply T.isReduced_append_self_of_pow hτ hi (W := Lw ++ (List.replicate τ A).flatten ++ Rw₀)
        _ hw
      rw [hpowK]
      exact ((TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right τ hK)).isInfix).trans
        ⟨Lw, Rw₀, rfl⟩
    have hτK : τ ≤ τ * K := Nat.le_mul_of_pos_right τ hK
    have hw' : Lw ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀) ∈ T.Can i := by
      rw [hpowK, show τ * K = τ + (τ * K - τ) by omega, rp_add] at hw
      simpa only [List.append_assoc] using hw
    have hbig : ∀ M, τ ≤ M → Lw ++ (List.replicate M ρ).flatten ++
        ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀) ∈ T.Can i :=
      fun M hM => h11 i hi ρ _ _ _ _ hρ hρρ hρrel hw' hw' M hM
    have h1 := hbig ((τ + 1) * K) (le_trans hτK (Nat.mul_le_mul_right _ (by omega)))
    rw [← hpowK] at h1
    obtain ⟨s, t, hst⟩ := (rot_pow_infix A k τ).trans
      (⟨Lw, (List.replicate (τ * K - τ) ρ).flatten ++ Rw₀, rfl⟩ :
        (List.replicate (τ + 1) A).flatten <:+: Lw ++ (List.replicate (τ + 1) A).flatten ++
          ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀))
    exact ⟨s, t, by rw [hst]; exact h1⟩
  set Q' := (List.replicate (τ - 2) (u ++ Rw)).flatten ++ Q with hQ'
  have hX : (P ++ u ++ Rw) ++ u ++ (Rw ++ Q') ∈ T.Can i := by
    have e2 : (List.replicate τ (A.rotate k)).flatten = (List.replicate 2 (A.rotate k)).flatten ++
        (List.replicate (τ - 2) (A.rotate k)).flatten := by
      rw [← rp_add, Nat.add_sub_cancel' hτ]
    rw [e2, S41.pow_two, hsh] at hPQ
    simpa only [List.append_assoc, hQ'] using hPQ
  set P' := P ++ u ++ Rw with hP'
  set S' := Rw ++ Q' with hS'
  have hRne : Rw ≠ [] := by
    rintro rfl
    apply hnb
    intro c' w' _ _ hin'
    have := hin'.length_le
    simp only [List.length_nil, Nat.le_zero] at this
    rw [this]; exact Nat.zero_le _
  have maxR := maxR_of_longP T hC L hsh hμ
  have maxL := maxL_of_longP T hC L hsh hμ
  have hM : (T.ctxS (i + 1) τ).MaxOcc P' u S' := by
    refine ⟨⟨a, L.root, L.frac⟩, fun x y L₀ R₀ hL hR hf => ⟨?_, ?_⟩⟩
    · by_contra hx
      have hlast : [x.getLast hx] <:+ Rw := by
        have h1 : [x.getLast hx] <:+ P' := by
          rw [hL]
          exact List.IsSuffix.trans ⟨x.dropLast, List.dropLast_append_getLast hx⟩
            (List.suffix_append _ _)
        exact List.suffix_of_suffix_length_le h1 (by rw [hP']; exact List.suffix_append _ _)
          (by simp only [List.length_singleton]; exact List.length_pos_iff.mpr hRne)
      apply maxL _ hlast (List.cons_ne_nil _ _)
      obtain ⟨c', hc', hf'⟩ := hf
      exact ⟨c', hc', S47.frac_sub hf' ⟨x.dropLast, y, by
        conv_rhs => rw [← List.dropLast_append_getLast hx]
        simp [List.append_assoc]⟩⟩
    · by_contra hy
      have hfirst : [y.head hy] <+: Rw := by
        have h1 : [y.head hy] <+: S' := by
          rw [hR]
          exact List.IsPrefix.trans ⟨y.tail, by simp⟩ (List.prefix_append _ _)
        exact List.prefix_of_prefix_length_le h1 (by rw [hS']; exact List.prefix_append _ _)
          (by simp only [List.length_singleton]; exact List.length_pos_iff.mpr hRne)
      apply maxR _ hfirst (List.cons_ne_nil _ _)
      obtain ⟨c', hc', hf'⟩ := hf
      exact ⟨c', hc', S47.frac_sub hf' ⟨x, y.tail, by
        conv_rhs => rw [← List.cons_head_tail hy]
        simp [List.append_assoc]⟩⟩
  obtain ⟨a', ha', ha'l, v, hv⟩ := S47h.exists_complG hC L.root L.frac
  have t : S47h.TurnG (T.ctxS (i + 1) τ) (P' ++ u ++ S')
      ((T.ctxS (i + 1) τ).can (P' ++ v ++ S')) P' u S' a' v := ⟨rfl, hX, hM, ha', hv, rfl⟩
  have hlong : th * a'.length < u.length := by rw [ha'l]; exact L.long
  have hτu : (T.ctxS (i + 1) τ).τ * a'.length ≤ u.length := by
    show τ * a'.length ≤ u.length
    have : τ * a'.length ≤ th * a'.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hout' : u.length + τ * a'.length ≤ n * a'.length ∨
      (n + τ + 1) * a'.length ≤ u.length := by rw [ha'l]; exact Or.inl hlow
  obtain ⟨P₁, T₁, T₂, S₁, M', hP₁, hS₁, hZ, sT₁, sT₂⟩ := cuts_out T hC hch G (by omega) t hτu hout'
  obtain ⟨e₁, he₁⟩ : ∃ e₁, ω₂ ++ ρ₂ = e₁ ++ T₁ := by
    have h1 : T₁ <:+ P' := ⟨P₁, hP₁.symm⟩
    have h2 : ω₂ ++ ρ₂ <:+ P' := ⟨P ++ u ++ ρ₁ ++ ω₁ ++ blk, by
      rw [hP', hRw']; simp [List.append_assoc]⟩
    by_cases hle : T₁.length ≤ (ω₂ ++ ρ₂).length
    · obtain ⟨e, he⟩ := List.suffix_of_suffix_length_le h1 h2 hle
      exact ⟨e, he.symm⟩
    · exfalso
      obtain ⟨e, he⟩ := List.suffix_of_suffix_length_le h2 h1 (by omega)
      have := sT₁ c hc ω₂ ⟨e, ρ₂, by rw [← he]; simp [List.append_assoc]⟩ hfω₂
      simp only [show (T.ctxS (i + 1) τ).S = τ from rfl] at this
      omega
  obtain ⟨e₂, he₂⟩ : ∃ e₂, ρ₁ ++ ω₁ = T₂ ++ e₂ := by
    have h1 : T₂ <+: S' := ⟨S₁, hS₁.symm⟩
    have h2 : ρ₁ ++ ω₁ <+: S' := ⟨blk ++ ω₂ ++ ρ₂ ++ Q', by
      rw [hS', hRw']; simp [List.append_assoc]⟩
    by_cases hle : T₂.length ≤ (ρ₁ ++ ω₁).length
    · obtain ⟨e, he⟩ := List.prefix_of_prefix_length_le h1 h2 hle
      exact ⟨e, he.symm⟩
    · exfalso
      obtain ⟨e, he⟩ := List.prefix_of_prefix_length_le h2 h1 (by omega)
      have := sT₂ c hc ω₁ ⟨ρ₁, e, by rw [← he]⟩ hfω₁
      simp only [show (T.ctxS (i + 1) τ).S = τ from rfl] at this
      omega
  have hP'd : P' = (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ e₁ ++ T₁ := by
    rw [hP', hRw']; simp only [List.append_assoc]; rw [he₁]
  have hS'd : S' = T₂ ++ e₂ ++ blk ++ (ω₂ ++ ρ₂ ++ Q') := by
    rw [hS', hRw']
    have : ρ₁ ++ ω₁ ++ blk ++ ω₂ ++ ρ₂ ++ Q' = (ρ₁ ++ ω₁) ++ (blk ++ ω₂ ++ ρ₂ ++ Q') := by
      simp only [List.append_assoc]
    rw [this, he₂]; simp only [List.append_assoc]
  have hP₁d : P₁ = (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ e₁ := by
    have := hP₁.symm.trans hP'd
    exact List.append_cancel_right this
  have hS₁d : S₁ = e₂ ++ blk ++ (ω₂ ++ ρ₂ ++ Q') := by
    have := hS₁.symm.trans hS'd
    simp only [List.append_assoc] at this ⊢
    exact List.append_cancel_left this
  have hZd : (T.ctxS (i + 1) τ).can (P' ++ v ++ S') =
      (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ e₁ ++ M' ++ e₂ ++ blk ++ (ω₂ ++ ρ₂ ++ Q') := by
    rw [hZ, hP₁d, hS₁d]; simp only [List.append_assoc]
  obtain ⟨y, hy⟩ : ∃ y, y = (List.replicate ℓ b).flatten := ⟨_, rfl⟩
  have hblky : blk = y ++ y := by
    rw [hblk, hy, ← flatten_replicate_add]
  have hrot : A.rotate (k + (u ++ ρ₁ ++ ω₁ ++ y).length) =
      y ++ (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++ y := by
    rw [← List.rotate_rotate, hsh, hRw', hblky]
    have e : u ++ (ρ₁ ++ ω₁ ++ (y ++ y) ++ ω₂ ++ ρ₂) =
        (u ++ ρ₁ ++ ω₁ ++ y) ++ (y ++ (ω₂ ++ ρ₂)) := by
      simp only [List.append_assoc]
    rw [e, List.rotate_append_length_eq, he₁]
    have e' : u ++ ρ₁ ++ ω₁ ++ y = u ++ (ρ₁ ++ ω₁) ++ y := by simp only [List.append_assoc]
    rw [e', he₂]
    simp only [List.append_assoc]
  have hcan : T.can i (P' ++ v ++ S') ∈ T.Can i := T.can_mem i hi _
  have eZ : (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ (e₁ ++ M' ++ e₂) ++ blk ++ (ω₂ ++ ρ₂ ++ Q') =
      (T.ctxS (i + 1) τ).can (P' ++ v ++ S') := by
    rw [hZd]; simp only [List.append_assoc]
  have eX : (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++ blk ++
      (ω₂ ++ ρ₂ ++ Q') = P' ++ u ++ S' := by
    rw [hP'd, hS'd]; simp only [List.append_assoc]
  have hy3 : ∀ Mm : Wd m, cl1 T i (y ++ Mm ++ y) = cl1 T i y * cl1 T i Mm * cl1 T i y :=
    fun Mm => by rw [cl1_append, cl1_append]
  have hmid : cl1 T i (e₁ ++ M' ++ e₂) = cl1 T i (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) := by
    have hvu : cl1 T i v = cl1 T i u := by
      rcases hv with hv | hv
      · exact cl1_compl T hv ha'
      · rw [hv.1, cl1_append, show cl1 T i (List.replicate (T.ctxS (i + 1) τ).n a').flatten = 1
          from cl1_root_pow T ha', one_mul]
    have h1 : cl1 T i ((T.ctxS (i + 1) τ).can (P' ++ v ++ S')) = cl1 T i (P' ++ v ++ S') :=
      cl1_of_cls T (T.cls_can hi _)
    have hZX : cl1 T i ((P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ (e₁ ++ M' ++ e₂) ++ blk ++
        (ω₂ ++ ρ₂ ++ Q')) = cl1 T i ((P ++ u ++ ρ₁ ++ ω₁) ++ blk ++
          (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++ blk ++ (ω₂ ++ ρ₂ ++ Q')) := by
      rw [eZ, eX, h1]
      simp only [cl1_append, hvu]
    simp only [cl1_append] at hZX ⊢
    have h2 := mul_right_cancel (mul_right_cancel hZX)
    exact mul_left_cancel h2
  refine ⟨b, e₁ ++ M' ++ e₂, P ++ u ++ ρ₁ ++ ω₁, ω₂ ++ ρ₂ ++ Q',
    k + (u ++ ρ₁ ++ ω₁ ++ y).length, hb, ?_, ?_, ?_⟩
  · have e : P ++ u ++ ρ₁ ++ ω₁ ++ (List.replicate (ℓ + ℓ) b).flatten ++ (e₁ ++ M' ++ e₂) ++
        (List.replicate (ℓ + ℓ) b).flatten ++ (ω₂ ++ ρ₂ ++ Q') =
        T.can i (P' ++ v ++ S') := eZ
    rw [e]; exact hcan
  · rw [← hy, hrot, hy3, hy3, hmid]
  · have hE := c1EstLowH T hℓ hC hcls hτ ht3 htn (Pz := P ++ u ++ ρ₁ ++ ω₁) (Qz := ω₂ ++ ρ₂ ++ Q')
      (e₁ := e₁) (e₂ := e₂) (M' := M') (T₁ := T₁) (T₂ := T₂) t hlong
      (by rw [ha'l]; exact hlow) hb hP'd hS'd hZd
    have hle := dArt_rotate_le T i A (k + (u ++ ρ₁ ++ ω₁ ++ y).length)
    rw [hrot] at hle
    rw [← hy] at hE ⊢
    linarith

end S72e

end BurnsideOdd
