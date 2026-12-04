import BurnsideOdd.Section72j

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

section DTools

variable {α : Type*} {C : RankCtx α}

open S47

theorem sum_ex_one (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k)
    (hk2 : 2 * ((C.τ : ℚ) + 1) ≤ k) (S P : List α)
    (hno : (∀ t ∈ occs C k (S ++ [] ++ P), ¬ LH C S t) ∨
      (∀ t ∈ occs C k (S ++ [] ++ P), ¬ RH C S [] t)) :
    ∑ t ∈ occs C k (S ++ [] ++ P), ex C k S [] t ≤ k + (C.τ + 1) := by
  classical
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  set B := S ++ [] ++ P with hBdef
  have parts : ∀ t ∈ occs C k B, ∀ c ∈ C.Root, FracPower c t.2.1 →
      ex C k S [] t * c.length ≤ min ((lpart S t).length : ℚ) (k * c.length) +
        min ((rpart S [] t).length : ℚ) (k * c.length) := by
    intro t ht c hc hf
    obtain ⟨hB, -, -⟩ := mem_occs.mp ht
    have e := ex_mul hC hk ht hc hf
    have hm : (mpart S [] t).length = 0 := by
      have := (mpart_infix hB).length_le
      simpa using this
    obtain ⟨u1, u2, u3, u4⟩ := uncharged_le hC hk ht hc hf
    rw [hm, Nat.cast_zero, zero_add] at e
    rw [e]
    exact add_le_add (le_min u2 u1) (le_min u4 u3)
  have crossing : ∀ t ∈ occs C k B, ex C k S [] t ≠ 0 →
      t.1.length < S.length ∧ S.length < t.1.length + t.2.1.length := by
    intro t ht hne
    by_contra hcon
    apply hne
    refine ex_zero hC hk ht ?_
    simp only [List.append_nil]
    by_cases h : t.1.length < S.length
    · left; exact not_lt.mp (fun h' => hcon ⟨h, h'⟩)
    · right; omega
  have lshort : ∀ t ∈ occs C k B, ¬ LH C S t → S.length < t.1.length + t.2.1.length →
      ∀ c ∈ C.Root, FracPower c t.2.1 → (lpart S t).length < (C.τ + 1) * c.length :=
    fun t _ hL hx c hc hf => by
      by_contra h; exact hL ⟨c, hc, hf, by omega, hx⟩
  have rshort : ∀ t ∈ occs C k B, ¬ RH C S [] t → t.1.length < S.length →
      ∀ c ∈ C.Root, FracPower c t.2.1 → (rpart S [] t).length < (C.τ + 1) * c.length :=
    fun t _ hR hx c hc hf => by
      by_contra h; exact hR ⟨c, hc, hf, by omega, by simpa using hx⟩
  have heavy : ∀ t ∈ occs C k B, t.1.length < S.length →
      S.length < t.1.length + t.2.1.length → LH C S t ∨ RH C S [] t := by
    intro t ht h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, -, -⟩ := mem_occs.mp ht
    obtain ⟨c, hc, hf, hl⟩ := occ_root hC hk ht
    have a1 := lshort t ht hcon.1 h2 c hc hf
    have a2 := rshort t ht hcon.2 h1 c hc hf
    have hm : (mpart S [] t).length = 0 := by
      have := (mpart_infix hB).length_le
      simpa using this
    have hw := congrArg List.length (parts_eq S [] t)
    simp only [List.length_append] at hw
    have : (t.2.1.length : ℚ) < 2 * ((C.τ : ℚ) + 1) * c.length := by
      have : t.2.1.length < 2 * ((C.τ + 1) * c.length) := by omega
      have h' : ((t.2.1.length : ℕ) : ℚ) < ((2 * ((C.τ + 1) * c.length) : ℕ) : ℚ) := by
        exact_mod_cast this
      push_cast at h'; linarith
    have := cast_mul_le hk2 c.length
    linarith
  have boundL : ∀ t ∈ occs C k B, ¬ RH C S [] t → ex C k S [] t ≤ k + (C.τ + 1) := by
    intro t ht hR
    by_cases hz : ex C k S [] t = 0
    · rw [hz]; linarith
    obtain ⟨h1, -⟩ := crossing t ht hz
    obtain ⟨-, hM, -⟩ := mem_occs.mp ht
    obtain ⟨c, hc, hf⟩ := hM.1
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have p := parts t ht c hc hf
    have r := rshort t ht hR h1 c hc hf
    have r' : ((rpart S [] t).length : ℚ) < ((C.τ : ℚ) + 1) * c.length := by
      exact_mod_cast r
    have m1 := min_le_right ((lpart S t).length : ℚ) (k * c.length)
    have m2 := min_le_left ((rpart S [] t).length : ℚ) (k * c.length)
    refine le_of_mul_le_mul_right ?_ hcp
    nlinarith
  have boundR : ∀ t ∈ occs C k B, ¬ LH C S t → ex C k S [] t ≤ k + (C.τ + 1) := by
    intro t ht hL
    by_cases hz : ex C k S [] t = 0
    · rw [hz]; linarith
    obtain ⟨-, h2⟩ := crossing t ht hz
    obtain ⟨-, hM, -⟩ := mem_occs.mp ht
    obtain ⟨c, hc, hf⟩ := hM.1
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have p := parts t ht c hc hf
    have l := lshort t ht hL h2 c hc hf
    have l' : ((lpart S t).length : ℚ) < ((C.τ : ℚ) + 1) * c.length := by
      exact_mod_cast l
    have m1 := min_le_left ((lpart S t).length : ℚ) (k * c.length)
    have m2 := min_le_right ((rpart S [] t).length : ℚ) (k * c.length)
    refine le_of_mul_le_mul_right ?_ hcp
    nlinarith
  rcases hno with hL | hR
  · rw [← Finset.sum_filter_of_ne (p := fun t => RH C S [] t) (fun t ht hz => by
      obtain ⟨h1, h2⟩ := crossing t ht hz
      exact (heavy t ht h1 h2).resolve_left (hL t ht))]
    refine sum_le_one (fun a ha b hb => ?_) (fun a ha => ?_) (by linarith)
    · simp only [Finset.mem_filter] at ha hb
      exact RH.uniq hC ha.1 hb.1 ha.2 hb.2
    · simp only [Finset.mem_filter] at ha
      exact boundR a ha.1 (hL a ha.1)
  · rw [← Finset.sum_filter_of_ne (p := fun t => LH C S t) (fun t ht hz => by
      obtain ⟨h1, h2⟩ := crossing t ht hz
      exact (heavy t ht h1 h2).resolve_right (hR t ht))]
    refine sum_le_one (fun a ha b hb => ?_) (fun a ha => ?_) (by linarith)
    · simp only [Finset.mem_filter] at ha hb
      exact LH.uniq hC ha.1 hb.1 ha.2 hb.2
    · simp only [Finset.mem_filter] at ha
      exact boundL a ha.1 (hR a ha.1)

theorem noLH_of_short (hC : C.Axioms) {k : ℚ} {S Q P : List α} (hS : Short C C.τ S) :
    ∀ t ∈ occs C k (S ++ Q ++ P), ¬ LH C S t := by
  intro t ht h
  obtain ⟨hB, -, -⟩ := mem_occs.mp ht
  obtain ⟨c, hc, hf, w₁, w₂, hw, hX, -, hl⟩ := h.heavyL hC (Q := Q) (R' := P) hB
  have hf1 : FracPower c w₁ := frac_sub hf ⟨[], w₂, by rw [hw, List.nil_append]⟩
  have h1 := hS c hc w₁ ⟨t.1, [], by rw [hX, List.append_nil]⟩ hf1
  have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
  omega

theorem noRH_of_short (hC : C.Axioms) {k : ℚ} {S P : List α} (hP : Short C C.τ P) :
    ∀ t ∈ occs C k (S ++ [] ++ P), ¬ RH C S [] t := by
  intro t ht h
  obtain ⟨hB, -, -⟩ := mem_occs.mp ht
  obtain ⟨c, hc, hf, w₁, w₂, hw, -, hY, hl⟩ := h.heavyR hC (R' := P) hB
  have hf2 : FracPower c w₂ := frac_sub hf ⟨w₁, [], by rw [hw, List.append_nil]⟩
  have h1 := hP c hc w₂ ⟨[], t.2.2, by rw [hY, List.nil_append]⟩ hf2
  have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
  omega

theorem dsum_short (_hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) ≤ k) {D : List α}
    (hD : Short C C.τ D) : dsum C k D = 0 := by
  unfold dsum
  refine Finset.sum_eq_zero (fun t ht => ?_)
  exfalso
  obtain ⟨hB, -, hb⟩ := mem_occs.mp ht
  obtain ⟨c, hc, hf, hl⟩ := hb
  have h1 := hD c hc t.2.1 ⟨t.1, t.2.2, hB.symm⟩ hf
  have h2 : ((t.2.1.length : ℕ) : ℚ) < ((C.τ * c.length : ℕ) : ℚ) := by exact_mod_cast h1
  push_cast at h2
  have := cast_mul_le hk c.length
  linarith

theorem dsum_left_short (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k)
    (hk2 : 2 * ((C.τ : ℚ) + 1) ≤ k) {E : List α} (hE : Short C C.τ E) (V : List α) :
    dsum C k (E ++ V) ≤ dsum C k V + (k + (C.τ + 1)) := by
  have h1 := dsum_cut hC hk E V
  have h2 := sum_ex_one hC hk hk2 E V (Or.inl (noLH_of_short hC hE))
  have h0 := dsum_short hC (k := k) (by linarith) hE
  rw [List.append_nil] at h1 h2
  linarith

theorem dsum_right_short (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k)
    (hk2 : 2 * ((C.τ : ℚ) + 1) ≤ k) (U : List α) {E : List α} (hE : Short C C.τ E) :
    dsum C k (U ++ E) ≤ dsum C k U + (k + (C.τ + 1)) := by
  have h1 := dsum_cut hC hk U E
  have h2 := sum_ex_one hC hk hk2 U E (Or.inr (noRH_of_short hC hE))
  have h0 := dsum_short hC (k := k) (by linarith) hE
  rw [List.append_nil] at h1 h2
  linarith

theorem dsum_mid_short (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k)
    (hk2 : 2 * ((C.τ : ℚ) + 1) ≤ k) (U : List α) {D : List α} (hD : Short C C.τ D)
    (V : List α) :
    dsum C k (U ++ D ++ V) ≤ dsum C k U + dsum C k V +
      ((2 * k + 2 * (C.τ + 1)) + (k + (C.τ + 1))) := by
  have h1 := dsum_cut hC hk U (D ++ V)
  have h2 := sum_ex_gen hC hk hk2 U (D ++ V)
  have h3 := dsum_left_short hC hk hk2 hD V
  rw [List.append_nil] at h1 h2
  rw [List.append_assoc]
  linarith

theorem dsum_infix (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {Y X : List α}
    (h : Y <:+: X) : dsum C k Y ≤ dsum C k X := by
  obtain ⟨s, t, rfl⟩ := h
  have h1 := dsum_glue hC hk s Y
  have h2 := dsum_glue hC hk (s ++ Y) t
  have h3 := dsum_nonneg (C := C) k s
  have h4 := dsum_nonneg (C := C) k t
  linarith

theorem dsum_pow (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) (B : List α) :
    ∀ L : ℕ, (L : ℚ) * dsum C k B ≤ dsum C k (List.replicate L B).flatten := by
  intro L
  induction L with
  | zero => simp [dsum_nonneg]
  | succ L ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    have h := dsum_glue hC hk (List.replicate L B).flatten B
    push_cast
    linarith

theorem dsum_root_pow (hC : C.Axioms) {k : ℚ} {c : List α} (hc : c ∈ C.Root) {N : ℕ}
    (hkN : k ≤ N) (hτN : C.τ + 1 ≤ N) :
    (N : ℚ) ≤ dsum C k (List.replicate N c).flatten := by
  classical
  set w := (List.replicate N c).flatten with hw
  have hcp := root_pos hC hc
  have hwl : w.length = N * c.length := length_flatten_replicate N c
  have hf : FracPower c w := ⟨N, List.infix_refl _⟩
  have hmax : C.MaxOcc [] w [] := by
    refine ⟨⟨c, hc, hf⟩, fun x y L₀ R₀ hL hR _ => ⟨?_, ?_⟩⟩
    · exact (List.append_eq_nil_iff.mp hL.symm).2
    · exact (List.append_eq_nil_iff.mp hR.symm).1
  have hbig : Big C k w := ⟨c, hc, hf, by
    rw [hwl]; push_cast
    exact mul_le_mul_of_nonneg_right hkN (Nat.cast_nonneg _)⟩
  have hmem : (([] : List α), w, ([] : List α)) ∈ occs C k w :=
    mem_occs.mpr ⟨by simp, hmax, hbig⟩
  have hl : (C.τ + 1) * c.length ≤ w.length := by rw [hwl]; exact Nat.mul_le_mul_right _ hτN
  have hm : meas C w = N := by
    rw [meas_eq hC hc hf hl, hwl]
    have : (0 : ℚ) < c.length := by exact_mod_cast hcp
    push_cast
    field_simp
  have h := Finset.single_le_sum (f := fun t : List α × List α × List α => meas C t.2.1)
    (fun t _ => meas_nonneg t.2.1) hmem
  unfold dsum
  simp only at h
  rw [hm] at h
  exact h

end DTools

theorem conj_rot {N : Subgroup (FreeGroup (Fin m))} (A : Wd m) (j : ℕ) : Conj N A (A.rotate j) := by
  obtain ⟨t, d, hA, hrot⟩ : ∃ t d : Wd m, A = t ++ d ∧ A.rotate j = d ++ t :=
    ⟨A.take (j % A.length), A.drop (j % A.length), (List.take_append_drop _ _).symm,
      List.rotate_eq_drop_append_take_mod⟩
  refine ⟨(FreeGroup.mk t)⁻¹, ?_⟩
  rw [hrot, hA, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have e : (FreeGroup.mk t)⁻¹ * (FreeGroup.mk t * FreeGroup.mk d) * (FreeGroup.mk t)⁻¹⁻¹ *
      (FreeGroup.mk d * FreeGroup.mk t)⁻¹ = 1 := by group
  rw [e]
  exact one_mem _

theorem dPrime_rotate_le (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) (j : ℕ) :
    dPrime T i (X.rotate j) ≤ dPrime T i X := by
  have h : ∀ l ∈ Finset.range ((X.rotate j).length + 1),
      dArt T i ((X.rotate j).rotate l) ≤ dPrime T i X :=
    fun l _ => by rw [List.rotate_rotate]; exact dArt_rotate_le T i X (j + l)
  exact Finset.sup'_le _ _ h

theorem hk_beta (τ' : ℕ) (h : τ' = τ) : (τ' : ℚ) + 1 ≤ ((3 * τ + 2 : ℕ) : ℚ) := by
  subst h; push_cast; linarith [(Nat.cast_nonneg τ' : (0 : ℚ) ≤ τ')]

theorem hk2_beta (τ' : ℕ) (h : τ' = τ) : 2 * ((τ' : ℚ) + 1) ≤ ((3 * τ + 2 : ℕ) : ℚ) := by
  subst h; push_cast; linarith [(Nat.cast_nonneg τ' : (0 : ℚ) ≤ τ')]

theorem can_pow_succ (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (Y : Wd m) (M : ℕ) :
    T.can i (List.replicate (M + 1) Y).flatten =
      T.can i (T.can i (List.replicate M Y).flatten ++ T.can i Y) := by
  apply (T.cls_eq_iff hi).mp
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, T.cls_append,
    T.cls_append, T.cls_can hi, T.cls_can hi]

theorem dArt_can_append (T : Tower m n τ 0 R) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) {A B : Wd m} (hA : A ∈ T.Can i) (hB : B ∈ T.Can i) :
    dArt T i (T.can i (A ++ B)) ≤ dArt T i A + dArt T i B + (12 * τ + 9) := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS : T.SideFree i := T.sideFree_zero i h3
  obtain ⟨tri, eA, eB, -, ec⟩ := T.ih10 i hi A B hA hB
  obtain ⟨-, -, fD₃⟩ := hS _ _ _ tri
  have sD : S47.Short (T.ctxS (i + 1) τ) (T.ctxS (i + 1) τ).τ (T.dec i A B).D₃ :=
    short_of_tfree T hC fD₃
  have hk := hk_beta (τ := τ) (T.ctxS (i + 1) τ).τ rfl
  have hk2 := hk2_beta (τ := τ) (T.ctxS (i + 1) τ).τ rfl
  have h1 := dsum_mid_short hC hk hk2 (T.dec i A B).A' sD (T.dec i A B).B'
  have h2 : S47.dsum (T.ctxS (i + 1) τ) ((3 * τ + 2 : ℕ) : ℚ) (T.dec i A B).A' ≤
      S47.dsum (T.ctxS (i + 1) τ) ((3 * τ + 2 : ℕ) : ℚ) A :=
    dsum_infix hC hk ⟨[], (T.dec i A B).D₁ ++ (T.dec i A B).X, by
      rw [List.nil_append, ← List.append_assoc]; exact eA.symm⟩
  have h4 : S47.dsum (T.ctxS (i + 1) τ) ((3 * τ + 2 : ℕ) : ℚ) (T.dec i A B).B' ≤
      S47.dsum (T.ctxS (i + 1) τ) ((3 * τ + 2 : ℕ) : ℚ) B :=
    dsum_infix hC hk ⟨FreeGroup.invRev (T.dec i A B).X ++ (T.dec i A B).D₂, [], by
      rw [List.append_nil]; exact eB.symm⟩
  have hτ' : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
  unfold dArt
  rw [ec]
  rw [hτ'] at h1
  push_cast at h1 h2 h4 ⊢
  linarith

theorem dArt_can_pow (T : Tower m n τ 0 R) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (Y : Wd m) :
    ∀ M : ℕ, 1 ≤ M → dArt T i (T.can i (List.replicate M Y).flatten) ≤
      M * (dArt T i (T.can i Y) + (12 * τ + 9)) := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have hτ0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0
      simp only [List.replicate_one, List.flatten_singleton, Nat.cast_one, zero_add, one_mul]
      linarith
    · have h1 := ih hpos
      rw [can_pow_succ T hi Y M]
      have h2 := dArt_can_append T hi1 hC (T.can_mem i hi (List.replicate M Y).flatten)
        (T.can_mem i hi Y)
      push_cast
      linarith

theorem can_sub (T : Tower m n τ 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    {P Y Q : Wd m} (hW : P ++ Y ++ Q ∈ T.Can i)
    (hY : ¬ S47.Short (T.ctxS (i + 1) τ) (2 * τ) Y) :
    ∃ E₃ Y₂ D₃ : Wd m, T.can i Y = E₃ ++ Y₂ ++ D₃ ∧ Y₂ <:+: Y ∧
      S47.Short (T.ctxS (i + 1) τ) τ E₃ ∧ S47.Short (T.ctxS (i + 1) τ) τ D₃ := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS : T.SideFree i := T.sideFree_zero i h3
  obtain ⟨G', D₁, D₃, tri, eG, ecan⟩ := h12 i hi _ (P ++ Y) hW ⟨Q, rfl⟩
  obtain ⟨fD₁, -, fD₃⟩ := hS D₁ [] D₃ tri
  have sD₁ := short_of_tfree T hC fD₁
  have sD₃ := short_of_tfree T hC fD₃
  have hD₁l : D₁.length ≤ Y.length := by
    by_contra hcon
    push Not at hcon
    apply hY
    have h1 : Y <:+ D₁ := List.suffix_of_suffix_length_le ⟨P, rfl⟩ ⟨G', eG.symm⟩ hcon.le
    exact (sD₁.infix h1.isInfix).mono (by omega)
  obtain ⟨Y₁, hG', hY₁⟩ := split_suf eG hD₁l
  have hmem : P ++ (Y₁ ++ D₃) ∈ T.Can i := by
    have := T.can_mem i hi (P ++ Y)
    rw [ecan, hG'] at this
    simpa only [List.append_assoc] using this
  obtain ⟨E₂, E₃, S'', tri2, e5, e6⟩ := T.ih12_suffix h7 h12 (i := i)
    (by rw [Nat.add_zero]; exact hi) hmem (List.suffix_append _ _)
  obtain ⟨-, fE₂, fE₃⟩ := hS [] E₂ E₃ tri2
  have sE₂ := short_of_tfree T hC fE₂
  have sE₃ := short_of_tfree T hC fE₃
  have hE₂l : E₂.length ≤ Y₁.length := by
    by_contra hcon
    push Not at hcon
    apply hY
    have h1 : Y₁ <+: E₂ := List.prefix_of_prefix_length_le ⟨D₃, rfl⟩ ⟨S'', e5.symm⟩ hcon.le
    rw [hY₁]
    exact ((sE₂.infix h1.isInfix).append sD₁).mono (by omega)
  obtain ⟨Y₂, hS'', hY₁'⟩ := split_pre e5 hE₂l
  have hD : T.cls i D₁ = T.cls i D₃ := by
    have hc := T.triAt_cls tri
    rw [T.cls_nil, mul_one] at hc
    exact hc
  have hcanY : T.can i Y = E₃ ++ Y₂ ++ D₃ := by
    have hcls : T.cls i Y = T.cls i (Y₁ ++ D₃) := by
      rw [hY₁, T.cls_append, T.cls_append, hD]
    rw [(T.cls_eq_iff hi).mp hcls, e6, hS'', List.append_assoc]
  refine ⟨E₃, Y₂, D₃, hcanY, ⟨E₂, D₁, ?_⟩, sE₃, sD₃⟩
  rw [hY₁, hY₁']

theorem dArt_can_sub (T : Tower m n τ 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    {P Y Q : Wd m} (hW : P ++ Y ++ Q ∈ T.Can i)
    (hY : ¬ S47.Short (T.ctxS (i + 1) τ) (2 * τ) Y) :
    dArt T i (T.can i Y) ≤ dArt T i Y + 2 * ((3 * τ + 2) + (τ + 1)) := by
  obtain ⟨E₃, Y₂, D₃, hc, hY₂, sE, sD⟩ := can_sub T h7 h12 hi1 hC hW hY
  have hk := hk_beta (τ := τ) (T.ctxS (i + 1) τ).τ rfl
  have hk2 := hk2_beta (τ := τ) (T.ctxS (i + 1) τ).τ rfl
  have sE' : S47.Short (T.ctxS (i + 1) τ) (T.ctxS (i + 1) τ).τ E₃ := sE
  have sD' : S47.Short (T.ctxS (i + 1) τ) (T.ctxS (i + 1) τ).τ D₃ := sD
  have h1 := dsum_left_short hC hk hk2 sE' (Y₂ ++ D₃)
  have h2 := dsum_right_short hC hk hk2 Y₂ sD'
  have h3 := dsum_infix hC hk hY₂
  have hτ' : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
  rw [hτ'] at h1 h2
  unfold dArt
  rw [hc, List.append_assoc]
  push_cast at h1 h2 h3 ⊢
  linarith

theorem ih13_rot (T : Tower m n τ δ R) {i : ℕ} {Y W Z At : Wd m} {K M₀ : ℕ} (hKM : K ≤ M₀)
    (hcan : ∀ M, M₀ ≤ M → T.can i (List.replicate M Y).flatten =
      W ++ (List.replicate (M - K) At).flatten ++ Z) (j : ℕ) :
    ∃ W' Z' : Wd m, ∀ M, M₀ + 1 ≤ M → T.can i (List.replicate M Y).flatten =
      W' ++ (List.replicate (M - (K + 1)) (At.rotate j)).flatten ++ Z' := by
  obtain ⟨t, d, hAt, hrot⟩ : ∃ t d : Wd m, At = t ++ d ∧ At.rotate j = d ++ t :=
    ⟨At.take (j % At.length), At.drop (j % At.length), (List.take_append_drop _ _).symm,
      List.rotate_eq_drop_append_take_mod⟩
  refine ⟨W ++ t, d ++ Z, fun M hM => ?_⟩
  rw [hcan M (by omega), show M - K = (M - (K + 1)) + 1 by omega, hrot, hAt, pow_rot]
  simp only [List.append_assoc]

theorem le_of_large {X D a : ℚ} {M₀ : ℕ} (h : ∀ M : ℕ, M₀ ≤ M → ((M : ℚ) - a) * X ≤ M * D) :
    X ≤ D := by
  by_contra hcon
  push Not at hcon
  have he : 0 < X - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (a * X / (X - D))
  have h1 := h (max M₀ N) (le_max_left _ _)
  have h2 : (N : ℚ) ≤ ((max M₀ N : ℕ) : ℚ) := by exact_mod_cast le_max_right _ _
  have h3 : a * X < N * (X - D) := (div_lt_iff₀ he).mp hN
  have h4 : (N : ℚ) * (X - D) ≤ ((max M₀ N : ℕ) : ℚ) * (X - D) :=
    mul_le_mul_of_nonneg_right h2 he.le
  nlinarith

theorem ih13_bound (T : Tower m n τ 0 R) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hUpper : IH13At T i) {Y : Wd m}
    (hYn : FreeGroup.mk Y ^ n ∉ relN T.Rel i) {D : ℚ}
    (hb : ∀ M : ℕ, 1 ≤ M → dArt T i (T.can i (List.replicate M Y).flatten) ≤ M * D) :
    ∃ At : Wd m, (∀ j, At.rotate j ∈ T.Cycl i) ∧ Conj (relN T.Rel i) Y At ∧
      dPrime T i At ≤ D := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  obtain ⟨K, M₀, W, Z, At, hKM, hcan, g, hg⟩ := hUpper Y hYn
  have hconj : Conj (relN T.Rel i) Y At := ⟨g, hg⟩
  have hk := hk_beta (τ := τ) (T.ctxS (i + 1) τ).τ rfl
  refine ⟨At, fun j => ?_, hconj, ?_⟩
  · obtain ⟨W', Z', h'⟩ := ih13_rot T hKM hcan j
    exact cycl_of_ihUpper T hi (by omega : K + 1 ≤ M₀ + 1) h' (fun h => hYn
      (conj_pow_mem (conj_trans hconj (conj_rot At j)) h))
  · have hb' : ∀ j ∈ Finset.range (At.length + 1), dArt T i (At.rotate j) ≤ D := by
      intro j _
      obtain ⟨W', Z', h'⟩ := ih13_rot T hKM hcan j
      refine le_of_large (a := (K : ℚ) + 1) (M₀ := M₀ + 1) (fun M hM => ?_)
      have e := h' M hM
      have h1 := dsum_pow hC hk (At.rotate j) (M - (K + 1))
      have h2 := dsum_infix hC hk (Y := (List.replicate (M - (K + 1)) (At.rotate j)).flatten)
        (X := T.can i (List.replicate M Y).flatten) (by rw [e]; exact ⟨W', Z', rfl⟩)
      have h3 := hb M (by omega)
      have hc : (((M - (K + 1) : ℕ) : ℕ) : ℚ) = (M : ℚ) - ((K : ℚ) + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      unfold dArt at h3 ⊢
      rw [hc] at h1
      linarith
    exact Finset.sup'_le _ _ hb'

theorem gapCase1_high (T : Tower m n τ 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hUpper : IH13At T i) (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n) {A : Wd m} {k : ℕ} {a u Rw : Wd m}
    (hA : A ∈ T.Cycl i) (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1))
    (L : Long725 T i A k a u Rw) (hsh : A.rotate k = u ++ Rw)
    (hnb : ¬ Bounded T (i + 1) (8 * τ) Rw) (hhigh : n * a.length ≤ u.length) :
    ∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dArt T i A' + ((n : ℚ) - 30 * τ - 12) ≤ dPrime T i A ∧
      dPrime T i A' < dArt T i A' + 2 * (3 * τ + 2) := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have hk := hk_beta (τ := τ) (T.ctxS (i + 1) τ).τ rfl
  have hal : 0 < a.length := (hC.root_primitive a L.root).length_pos
  obtain ⟨r, hr⟩ := L.frac.letters
  have hupre : u <+: (List.replicate u.length (a.rotate r)).flatten :=
    prefix_pow_of_letters (by rw [List.length_rotate]; exact hal)
      (fun j hj => by rw [hr j hj, pw_rotate hal])
  have hnu : n ≤ u.length := le_trans (Nat.le_mul_of_pos_right n hal) hhigh
  have hcn : (List.replicate n (a.rotate r)).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hnu) hupre
      (by rw [length_flatten_replicate, List.length_rotate]; exact hhigh)
  obtain ⟨x, hx⟩ := hcn
  obtain ⟨c, hcdef⟩ : ∃ c, c = a.rotate r := ⟨_, rfl⟩
  rw [← hcdef] at hx
  have hc : c ∈ Rt T (i + 1) := by rw [hcdef]; exact hC.root_rotate a L.root r
  have hrot : A.rotate k = (List.replicate n c).flatten ++ (x ++ Rw) := by
    rw [hsh, ← hx, List.append_assoc]
  obtain ⟨Lw, Rw₀, hw⟩ := cycl_witness T hA
  obtain ⟨P, Q, hW⟩ : ∃ P Q : Wd m, P ++ A.rotate k ++ Q ∈ T.Can i := by
    have h2 : (List.replicate 2 A).flatten <:+: (List.replicate τ A).flatten :=
      (TowerFull.pow_prefix_le hτ).isInfix
    rw [S41.pow_two] at h2
    obtain ⟨s, t, hst⟩ := ((rotate_infix_sq A k).trans h2).trans
      (⟨Lw, Rw₀, rfl⟩ : (List.replicate τ A).flatten <:+: Lw ++ (List.replicate τ A).flatten ++ Rw₀)
    exact ⟨s, t, by rw [hst]; exact hw⟩
  have hWY : (P ++ (List.replicate n c).flatten) ++ (x ++ Rw) ++ Q ∈ T.Can i := by
    rw [hrot] at hW
    simpa only [List.append_assoc] using hW
  have hY2 : ¬ S47.Short (T.ctxS (i + 1) τ) (2 * τ) (x ++ Rw) := by
    intro hs
    apply hnb
    intro c' w' hc' hf' hin
    have h1 := hs c' hc' w' (hin.trans ⟨x, [], by simp⟩) hf'
    have h2 : 2 * τ * c'.length ≤ 8 * τ * c'.length := Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1.le h2
  have hG := dArt_can_sub T h7 h12 hi1 hC hWY hY2
  have hb := dArt_can_pow T hi1 hC (x ++ Rw)
  have hconjY : Conj (relN T.Rel (i + 1)) A (x ++ Rw) :=
    conj_of_cl1_rotate T k (by rw [hrot, cl1_append T i (List.replicate n c).flatten,
      cl1_root_pow T hc, one_mul])
  have hYn : FreeGroup.mk (x ++ Rw) ^ n ∉ relN T.Rel i := fun h =>
    hAn (conj_pow_mem hconjY (T.N_mono (Nat.le_succ i) h))
  obtain ⟨At, hrotC, hcAt, hdAt⟩ := ih13_bound T hi1 hC hUpper hYn hb
  have hdY : dArt T i (x ++ Rw) + n ≤ dPrime T i A := by
    have h1 := dsum_glue hC hk (List.replicate n c).flatten (x ++ Rw)
    have h2 := dsum_root_pow hC (k := ((3 * τ + 2 : ℕ) : ℚ)) hc (N := n)
      (by exact_mod_cast (show 3 * τ + 2 ≤ n by omega)) (by show τ + 1 ≤ n; omega)
    have h3 := dArt_rotate_le T i A k
    rw [hrot] at h3
    unfold dArt at h3 ⊢
    linarith
  obtain ⟨j, -, hj⟩ := dPrime_attained T i At
  have hle := dPrime_rotate_le T i At j
  refine ⟨At.rotate j, hrotC j, conj_trans hconjY (conj_trans
    (conj_mono (T.N_mono (Nat.le_succ i)) hcAt) (conj_rot At j)), ?_, ?_⟩
  · rw [← hj]
    have hτq : (2 : ℚ) ≤ τ := by exact_mod_cast hτ
    linarith
  · rw [← hj]
    have hτq : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    linarith

end S72e

end BurnsideOdd
