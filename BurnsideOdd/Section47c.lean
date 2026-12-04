import BurnsideOdd.Section47b
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic

namespace BurnsideOdd

namespace S47

open Classical

variable {α : Type*} {C : RankCtx α}

def sub (X : List α) (i l : ℕ) : List α := (X.drop i).take l

theorem decomp_sub (X : List α) (i l : ℕ) : X = X.take i ++ sub X i l ++ X.drop (i + l) := by
  unfold sub
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

noncomputable def decs (X : List α) : Finset (List α × List α × List α) :=
  ((Finset.range (X.length + 1)) ×ˢ (Finset.range (X.length + 1))).image
    (fun p => (X.take p.1, sub X p.1 p.2, X.drop (p.1 + p.2)))

theorem mem_decs {X : List α} {t : List α × List α × List α} :
    t ∈ decs X ↔ X = t.1 ++ t.2.1 ++ t.2.2 := by
  constructor
  · intro h
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
    exact decomp_sub X p.1 p.2
  · intro h
    obtain ⟨P, w, S⟩ := t
    simp only at h
    refine Finset.mem_image.mpr ⟨(P.length, w.length), ?_, ?_⟩
    · have := congrArg List.length h
      simp only [List.length_append] at this
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · simp only [h, sub, List.append_assoc, List.take_left', List.drop_left', List.drop_append]
      simp

noncomputable def rlen (C : RankCtx α) (w : List α) : ℕ :=
  if h : ∃ c ∈ C.Root, FracPower c w then (Classical.choose h).length else 1

noncomputable def meas (C : RankCtx α) (w : List α) : ℚ := (w.length : ℚ) / (rlen C w)

theorem rlen_eq (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root) (hf : FracPower c w)
    (hl : (C.τ + 1) * c.length ≤ w.length) : rlen C w = c.length := by
  have h : ∃ c ∈ C.Root, FracPower c w := ⟨c, hc, hf⟩
  unfold rlen
  rw [dite_cond_eq_true (eq_true h)]
  obtain ⟨hc', hf'⟩ := Classical.choose_spec h
  exact hC.root_length_eq hc hc' hf hf' hl

theorem meas_eq (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root) (hf : FracPower c w)
    (hl : (C.τ + 1) * c.length ≤ w.length) : meas C w = w.length / c.length := by
  unfold meas
  rw [rlen_eq hC hc hf hl]

theorem meas_nonneg (w : List α) : 0 ≤ meas C w :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

noncomputable def occs (C : RankCtx α) (k : ℚ) (X : List α) :
    Finset (List α × List α × List α) :=
  (decs X).filter (fun t => C.MaxOcc t.1 t.2.1 t.2.2 ∧ Big C k t.2.1)

theorem mem_occs {k : ℚ} {X : List α} {t : List α × List α × List α} :
    t ∈ occs C k X ↔ X = t.1 ++ t.2.1 ++ t.2.2 ∧ C.MaxOcc t.1 t.2.1 t.2.2 ∧ Big C k t.2.1 := by
  unfold occs
  rw [Finset.mem_filter, mem_decs]

noncomputable def dsum (C : RankCtx α) (k : ℚ) (X : List α) : ℚ :=
  ∑ t ∈ occs C k X, meas C t.2.1

theorem dsum_nonneg (k : ℚ) (X : List α) : 0 ≤ dsum C k X :=
  Finset.sum_nonneg (fun t _ => meas_nonneg t.2.1)

theorem big_pos (hC : C.Axioms) {k : ℚ} (hk : 0 < k) {w : List α} (h : Big C k w) :
    w ≠ [] := by
  rintro rfl
  obtain ⟨c, hc, -, hl⟩ := h
  have : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
  simp only [List.length_nil, Nat.cast_zero] at hl
  nlinarith

theorem big_heavy (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {c w : List α}
    (hc : c ∈ C.Root) (hl : k * c.length ≤ w.length) : (C.τ + 1) * c.length ≤ w.length := by
  apply nat_le_of_rat
  push_cast
  have := cast_mul_le hk c.length
  linarith

theorem start_eq (hC : C.Axioms) {P₀ x ℓ yL wr S V : List α} {c cZ : List α}
    (hM : C.MaxOcc (P₀ ++ x) (ℓ ++ wr) S) (hc : c ∈ C.Root) (hfw : FracPower c (ℓ ++ wr))
    (hl : (C.τ + 1) * c.length ≤ ℓ.length) (hcZ : cZ ∈ C.Root)
    (hfZ : FracPower cZ (x ++ ℓ ++ yL)) (heq : yL ++ V = wr ++ S) : x = [] := by
  have hcl := root_pos hC hc
  have hlen : cZ.length = c.length :=
    hC.root_length_eq hc hcZ (frac_sub hfw ⟨[], wr, by simp⟩) (frac_sub hfZ ⟨x, yL, rfl⟩) hl
  rcases List.append_eq_append_iff.mp heq with ⟨a', hwr, hV⟩ | ⟨c', hyL, hS⟩
  ·
    have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
    have hg := frac_glue (c := cZ) (d := c) (x₁ := x) (x₂ := ℓ ++ yL) (y := a')
      (by rw [hlen]; exact hcl) hlen (by rw [← List.append_assoc]; exact hfZ)
      (by rw [List.append_assoc, ← hwr]; exact hfw)
      (by rw [hlen, List.length_append]; omega)
    have hfr : C.IsFrac (x ++ (ℓ ++ wr) ++ []) := ⟨cZ, hcZ, by
      rw [List.append_nil, hwr, ← List.append_assoc ℓ, ← List.append_assoc]; exact hg⟩
    exact (hM.2 x [] P₀ S rfl (by simp) hfr).1
  ·
    have hfr : C.IsFrac (x ++ (ℓ ++ wr) ++ c') := ⟨cZ, hcZ, by
      rw [← List.append_assoc x, List.append_assoc (x ++ ℓ), ← hyL]; exact hfZ⟩
    exact (hM.2 x c' P₀ V rfl hS hfr).1

theorem same_start (hC : C.Axioms) {P ℓ wr S ℓ' wr' S' c c' : List α}
    (hM : C.MaxOcc P (ℓ ++ wr) S) (hM' : C.MaxOcc P (ℓ' ++ wr') S')
    (heq : ℓ ++ wr ++ S = ℓ' ++ wr' ++ S') (hc : c ∈ C.Root) (hfw : FracPower c (ℓ ++ wr))
    (hl : (C.τ + 1) * c.length ≤ ℓ.length) (hc' : c' ∈ C.Root)
    (hfw' : FracPower c' (ℓ' ++ wr')) (hl' : (C.τ + 1) * c'.length ≤ ℓ'.length) :
    ℓ ++ wr = ℓ' ++ wr' ∧ S = S' := by
  have fin : ℓ ++ wr = ℓ' ++ wr' → ℓ ++ wr = ℓ' ++ wr' ∧ S = S' := by
    intro h
    refine ⟨h, ?_⟩
    rw [h] at heq
    exact List.append_cancel_left heq
  have heq' : ℓ ++ (wr ++ S) = ℓ' ++ (wr' ++ S') := by simpa [List.append_assoc] using heq
  rcases List.append_eq_append_iff.mp heq' with ⟨d, hℓ', hrest⟩ | ⟨d, hℓ, hrest⟩
  ·
    have g₁ : C.MaxOcc P ([] ++ ℓ ++ wr) S := by simpa using hM
    have g₂ : C.MaxOcc P ([] ++ ℓ ++ (d ++ wr')) S' := by
      rw [List.nil_append, ← List.append_assoc, ← hℓ']; exact hM'
    obtain ⟨-, h⟩ := hC.maxOcc_unique g₁ g₂ rfl (by rw [hrest, List.append_assoc]) hc
      (frac_sub hfw ⟨[], wr, by simp⟩) hl
    exact fin (by rw [h, hℓ', List.append_assoc])
  · have g₁ : C.MaxOcc P ([] ++ ℓ' ++ (d ++ wr)) S := by
      rw [List.nil_append, ← List.append_assoc, ← hℓ]; exact hM
    have g₂ : C.MaxOcc P ([] ++ ℓ' ++ wr') S' := by simpa using hM'
    obtain ⟨-, h⟩ := hC.maxOcc_unique g₁ g₂ rfl (by rw [hrest, List.append_assoc]) hc'
      (frac_sub hfw' ⟨[], wr', by simp⟩) hl'
    exact fin (by rw [hℓ, List.append_assoc, h])

theorem left_part {L' M P w S : List α} (h : L' ++ M = P ++ w ++ S) (hP : P.length ≤ L'.length) :
    ∃ T, L' = P ++ w.take (L'.length - P.length) ++ T ∧
      T ++ M = w.drop (L'.length - P.length) ++ S := by
  rcases cut2 h.symm with ⟨X₂, hX, hS⟩ | ⟨Y₁, hY, hM⟩ | ⟨w₁, w₂, hw, hX, hM⟩
  · have hl : P.length + w.length ≤ L'.length := by rw [hX]; simp
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    exact ⟨X₂, hX, by rw [hS]; simp⟩
  · have hl := congrArg List.length hY
    simp only [List.length_append] at hl
    have hY1 : Y₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hY1
    rw [List.append_nil] at hY
    subst hY
    simp only [Nat.sub_self, List.take_zero, List.drop_zero]
    exact ⟨[], by simp, by simpa using hM⟩
  · have hl : L'.length - P.length = w₁.length := by rw [hX, List.length_append]; omega
    rw [hl, hw, List.take_left' rfl, List.drop_left' rfl]
    exact ⟨[], by rw [hX]; simp, by rw [hM]; simp⟩

theorem x_nil (hC : C.Axioms) {L' K M P₀ Z S₀ P ℓ wr S x y T c : List α}
    (hA : L' ++ K = P₀ ++ Z ++ S₀) (hZ : C.IsFrac Z) (hT : L' = P ++ ℓ ++ T)
    (hB : T ++ M = wr ++ S) (hM : C.MaxOcc P (ℓ ++ wr) S) (hc : c ∈ C.Root)
    (hf : FracPower c (ℓ ++ wr)) (hl : (C.τ + 1) * c.length ≤ ℓ.length)
    (hP : P = P₀ ++ x) (hZx : Z = x ++ ℓ ++ y) : x = [] := by
  obtain ⟨cZ, hcZ, hfZ⟩ := hZ
  rw [hP] at hM hT
  have e : y ++ S₀ = T ++ K := by
    rw [hT, hZx] at hA
    simp only [List.append_assoc] at hA
    exact (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left hA))).symm
  rcases List.append_eq_append_iff.mp e with ⟨a', hTy, -⟩ | ⟨c', hy, -⟩
  · exact start_eq hC hM hc hf hl hcZ (V := a' ++ M) (by rw [← hZx]; exact hfZ)
      (by rw [← List.append_assoc, ← hTy, hB])
  · exact start_eq hC hM hc hf hl hcZ (yL := T) (V := M)
      (frac_sub hfZ ⟨[], c', by rw [hZx, hy]; simp⟩) hB

theorem left_inj (hC : C.Axioms) {L' K M P₀ Z S₀ : List α}
    (hA : L' ++ K = P₀ ++ Z ++ S₀) (hZ : C.IsFrac Z)
    {P ℓ wr S x y T c P' ℓ' wr' S' x' y' T' c' : List α}
    (hT : L' = P ++ ℓ ++ T) (hB : T ++ M = wr ++ S) (hM : C.MaxOcc P (ℓ ++ wr) S)
    (hc : c ∈ C.Root) (hf : FracPower c (ℓ ++ wr)) (hl : (C.τ + 1) * c.length ≤ ℓ.length)
    (hP : P = P₀ ++ x) (hZx : Z = x ++ ℓ ++ y)
    (hT' : L' = P' ++ ℓ' ++ T') (hB' : T' ++ M = wr' ++ S') (hM' : C.MaxOcc P' (ℓ' ++ wr') S')
    (hc' : c' ∈ C.Root) (hf' : FracPower c' (ℓ' ++ wr'))
    (hl' : (C.τ + 1) * c'.length ≤ ℓ'.length)
    (hP' : P' = P₀ ++ x') (hZx' : Z = x' ++ ℓ' ++ y') :
    P = P' ∧ ℓ ++ wr = ℓ' ++ wr' ∧ S = S' := by
  have h1 := x_nil hC hA hZ hT hB hM hc hf hl hP hZx
  have h2 := x_nil hC hA hZ hT' hB' hM' hc' hf' hl' hP' hZx'
  subst h1 h2
  rw [List.append_nil] at hP hP'
  subst hP hP'
  have heq : ℓ ++ wr ++ S = ℓ' ++ wr' ++ S' := by
    have e1 := congrArg (· ++ M) (hT.symm.trans hT')
    simp only [List.append_assoc] at e1
    have e2 := List.append_cancel_left e1
    rw [hB, hB'] at e2
    simpa [List.append_assoc] using e2
  obtain ⟨hw, hS⟩ := same_start hC hM hM' heq hc hf hl hc' hf' hl'
  exact ⟨rfl, hw, hS⟩

theorem winv_inj (hC : C.Axioms) {X Y : List α} (h : winv C.inv X = winv C.inv Y) : X = Y := by
  have := congrArg (winv C.inv) h
  rwa [winv_winv hC.inv_inv, winv_winv hC.inv_inv] at this

theorem right_inj (hC : C.Axioms) {R' K M P₀ Z S₀ : List α}
    (hA : K ++ R' = P₀ ++ Z ++ S₀) (hZ : C.IsFrac Z)
    {P wl ρ S x y T c P' wl' ρ' S' x' y' T' c' : List α}
    (hT : R' = T ++ ρ ++ S) (hB : M ++ T = P ++ wl) (hM : C.MaxOcc P (wl ++ ρ) S)
    (hc : c ∈ C.Root) (hf : FracPower c (wl ++ ρ)) (hl : (C.τ + 1) * c.length ≤ ρ.length)
    (hS : S = y ++ S₀) (hZy : Z = x ++ ρ ++ y)
    (hT' : R' = T' ++ ρ' ++ S') (hB' : M ++ T' = P' ++ wl') (hM' : C.MaxOcc P' (wl' ++ ρ') S')
    (hc' : c' ∈ C.Root) (hf' : FracPower c' (wl' ++ ρ'))
    (hl' : (C.τ + 1) * c'.length ≤ ρ'.length)
    (hS' : S' = y' ++ S₀) (hZy' : Z = x' ++ ρ' ++ y') :
    P = P' ∧ wl ++ ρ = wl' ++ ρ' ∧ S = S' := by
  have w3 : ∀ X Y Z : List α, winv C.inv (X ++ Y ++ Z) =
      winv C.inv Z ++ winv C.inv Y ++ winv C.inv X := by
    intro X Y Z; simp [winv_append, List.append_assoc]
  have hA' : winv C.inv R' ++ winv C.inv K =
      winv C.inv S₀ ++ winv C.inv Z ++ winv C.inv P₀ := by
    rw [← winv_append, hA, w3]
  have m1 := hC.maxOcc_winv hM
  have m2 := hC.maxOcc_winv hM'
  rw [winv_append] at m1 m2
  have f1 := fracPower_winv C.inv hf
  have f2 := fracPower_winv C.inv hf'
  rw [winv_append] at f1 f2
  obtain ⟨e1, e2, e3⟩ := left_inj hC hA' (hC.isFrac_winv hZ)
    (by rw [hT, w3]) (by rw [← winv_append, ← winv_append, hB])
    m1 (hC.root_inv c hc) f1 (by rw [winv_length, winv_length]; exact hl)
    (by rw [hS, winv_append]) (by rw [hZy, w3])
    (by rw [hT', w3]) (by rw [← winv_append, ← winv_append, hB'])
    m2 (hC.root_inv c' hc') f2 (by rw [winv_length, winv_length]; exact hl')
    (by rw [hS', winv_append]) (by rw [hZy', w3])
  refine ⟨winv_inj hC e3, winv_inj hC ?_, winv_inj hC e1⟩
  rw [winv_append, winv_append]
  exact e2

theorem right_part {M' R' P w S : List α} (h : M' ++ R' = P ++ w ++ S)
    (hS : S.length ≤ R'.length) :
    ∃ T, R' = T ++ w.drop (M'.length - P.length) ++ S ∧
      M' ++ T = P ++ w.take (M'.length - P.length) := by
  rcases cut2 h.symm with ⟨X₂, hX, hS₂⟩ | ⟨Y₁, hY, hR⟩ | ⟨w₁, w₂, hw, hX, hR⟩
  · have hl := congrArg List.length hS₂
    simp only [List.length_append] at hl
    have hX₂ : X₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hX₂
    simp only [List.nil_append] at hS₂
    subst hS₂
    have hl2 : M'.length - P.length = w.length := by rw [hX]; simp
    rw [hl2, List.drop_length, List.take_length]
    exact ⟨[], by simp, by rw [hX]; simp⟩
  · have hl : M'.length - P.length = 0 := by rw [hY]; simp
    rw [hl, List.drop_zero, List.take_zero]
    exact ⟨Y₁, hR, by rw [hY]; simp⟩
  · have hl : M'.length - P.length = w₁.length := by rw [hX, List.length_append]; omega
    rw [hl, hw, List.take_left' rfl, List.drop_left' rfl]
    exact ⟨[], by rw [hR]; simp, by rw [hX]; simp⟩

theorem not_strict {L u R P₀ Z S₀ : List α} (hmax : C.MaxOcc L u R)
    (h : L ++ u ++ R = P₀ ++ Z ++ S₀) (hZ : C.IsFrac Z) (h1 : P₀.length < L.length)
    (h2 : S₀.length < R.length) : False := by
  have e : L ++ (u ++ R) = P₀ ++ (Z ++ S₀) := by simpa [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp e with ⟨a', hP, -⟩ | ⟨c', hL, hZS⟩
  · have := congrArg List.length hP
    simp only [List.length_append] at this
    omega
  · have e2 : (c' ++ u) ++ R = Z ++ S₀ := by rw [hZS]; simp [List.append_assoc]
    rcases List.append_eq_append_iff.mp e2 with ⟨a'', hZ', hR⟩ | ⟨c'', -, hS⟩
    · have hfr : C.IsFrac (c' ++ u ++ a'') := by rw [← hZ']; exact hZ
      have h3 := (hmax.2 c' a'' P₀ S₀ hL hR hfr).1
      subst h3
      simp at hL
      subst hL
      omega
    · have := congrArg List.length hS
      simp only [List.length_append] at this
      omega

theorem meas_le (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {ℓ Z : List α}
    (hb : Big C k ℓ) (hZ : C.IsFrac Z) (hi : ℓ <:+: Z) :
    meas C ℓ ≤ meas C Z ∧ Big C k Z := by
  obtain ⟨c₁, hc₁, hf₁, hl₁⟩ := hb
  obtain ⟨cz, hcz, hfz⟩ := hZ
  have hh := big_heavy hC hk hc₁ hl₁
  have hlen := hC.root_length_eq hc₁ hcz hf₁ (frac_sub hfz hi) hh
  have hlZ := hi.length_le
  have hh2 : (C.τ + 1) * cz.length ≤ Z.length := by rw [hlen]; omega
  rw [meas_eq hC hc₁ hf₁ hh, meas_eq hC hcz hfz hh2, hlen]
  have hcp : (0 : ℚ) < c₁.length := by exact_mod_cast root_pos hC hc₁
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hlZ) hcp.le, cz, hcz, hfz, ?_⟩
  rw [hlen]
  have : (ℓ.length : ℚ) ≤ Z.length := by exact_mod_cast hlZ
  linarith

def lpart (L' : List α) (t : List α × List α × List α) : List α :=
  t.2.1.take (L'.length - t.1.length)

def rpart (L' Q : List α) (t : List α × List α × List α) : List α :=
  t.2.1.drop ((L' ++ Q).length - t.1.length)

noncomputable def fL (C : RankCtx α) (k : ℚ) (L' : List α) (t : List α × List α × List α) : ℚ :=
  if Big C k (lpart L' t) then meas C (lpart L' t) else 0

noncomputable def fR (C : RankCtx α) (k : ℚ) (L' Q : List α)
    (t : List α × List α × List α) : ℚ :=
  if Big C k (rpart L' Q t) then meas C (rpart L' Q t) else 0

noncomputable def ex (C : RankCtx α) (k : ℚ) (L' Q : List α) (t : List α × List α × List α) :
    ℚ :=
  meas C t.2.1 - fL C k L' t - fR C k L' Q t

theorem lp_data (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {L' Q R' : List α}
    {t : List α × List α × List α} (ht : t ∈ occs C k (L' ++ Q ++ R'))
    (hb : Big C k (lpart L' t)) :
    ∃ T c, L' = t.1 ++ lpart L' t ++ T ∧
      T ++ (Q ++ R') = t.2.1.drop (L'.length - t.1.length) ++ t.2.2 ∧
      C.MaxOcc t.1 (lpart L' t ++ t.2.1.drop (L'.length - t.1.length)) t.2.2 ∧
      c ∈ C.Root ∧ FracPower c (lpart L' t ++ t.2.1.drop (L'.length - t.1.length)) ∧
      (C.τ + 1) * c.length ≤ (lpart L' t).length ∧ t.1.length < L'.length := by
  obtain ⟨hB, hM, -⟩ := mem_occs.mp ht
  have hne := big_pos hC (by have := Nat.cast_nonneg (α := ℚ) C.τ; linarith) hb
  have hP : t.1.length < L'.length := by
    by_contra hn
    apply hne
    unfold lpart
    rw [show L'.length - t.1.length = 0 by omega, List.take_zero]
  obtain ⟨T, hT, hTS⟩ := left_part (M := Q ++ R') (by rw [← List.append_assoc]; exact hB)
    hP.le
  have hw : lpart L' t ++ t.2.1.drop (L'.length - t.1.length) = t.2.1 := List.take_append_drop _ _
  obtain ⟨c, hc, hf⟩ := hM.1
  obtain ⟨c₁, hc₁, hf₁, hl₁⟩ := hb
  have hh := big_heavy hC hk hc₁ hl₁
  have hlen := hC.root_length_eq hc₁ hc hf₁ (frac_sub hf ⟨[], _, hw⟩) hh
  refine ⟨T, c, hT, hTS, by rw [hw]; exact hM, hc, by rw [hw]; exact hf, by rw [hlen]; exact hh,
    hP⟩

theorem rp_data (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {L' Q R' : List α}
    {t : List α × List α × List α} (ht : t ∈ occs C k (L' ++ Q ++ R'))
    (hb : Big C k (rpart L' Q t)) :
    ∃ T c, R' = T ++ rpart L' Q t ++ t.2.2 ∧
      L' ++ Q ++ T = t.1 ++ t.2.1.take ((L' ++ Q).length - t.1.length) ∧
      C.MaxOcc t.1 (t.2.1.take ((L' ++ Q).length - t.1.length) ++ rpart L' Q t) t.2.2 ∧
      c ∈ C.Root ∧ FracPower c (t.2.1.take ((L' ++ Q).length - t.1.length) ++ rpart L' Q t) ∧
      (C.τ + 1) * c.length ≤ (rpart L' Q t).length ∧ t.2.2.length < R'.length := by
  obtain ⟨hB, hM, -⟩ := mem_occs.mp ht
  have hne := big_pos hC (by have := Nat.cast_nonneg (α := ℚ) C.τ; linarith) hb
  have hS : t.2.2.length < R'.length := by
    by_contra hn
    apply hne
    unfold rpart
    have hl := congrArg List.length hB
    simp only [List.length_append] at hl
    exact List.drop_of_length_le (by simp only [List.length_append]; omega)
  obtain ⟨T, hT, hTS⟩ := right_part (M' := L' ++ Q) hB hS.le
  have hw : t.2.1.take ((L' ++ Q).length - t.1.length) ++ rpart L' Q t = t.2.1 :=
    List.take_append_drop _ _
  obtain ⟨c, hc, hf⟩ := hM.1
  obtain ⟨c₁, hc₁, hf₁, hl₁⟩ := hb
  have hh := big_heavy hC hk hc₁ hl₁
  have hlen := hC.root_length_eq hc₁ hc hf₁ (frac_sub hf ⟨_, [], by rw [List.append_nil]; exact hw⟩) hh
  refine ⟨T, c, hT, hTS, by rw [hw]; exact hM, hc, by rw [hw]; exact hf, by rw [hlen]; exact hh,
    hS⟩

theorem assembleL {L' K P ℓ T y S₀ P₀ x : List α} (hT : L' = P ++ ℓ ++ T)
    (hS : T ++ K = y ++ S₀) (hP : P = P₀ ++ x) : L' ++ K = P₀ ++ (x ++ ℓ ++ y) ++ S₀ := by
  subst hT hP
  simp only [List.append_assoc] at hS ⊢
  rw [hS]

theorem assembleR {R' K T ρ S y S₀ P₀ x : List α} (hT : R' = T ++ ρ ++ S)
    (hP : K ++ T = P₀ ++ x) (hS : S = y ++ S₀) : K ++ R' = P₀ ++ (x ++ ρ ++ y) ++ S₀ := by
  subst hT hS
  rw [← List.append_assoc K, ← List.append_assoc K, hP]
  simp [List.append_assoc]

theorem account (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k)
    {L u R L' Q R' L₂ R₂ : List α}
    (hmax : C.MaxOcc L u R) (hu : Big C k u) (hL : L = L' ++ L₂) (hR : R = R₂ ++ R') :
    dsum C k (L' ++ Q ++ R') ≤ dsum C k (L ++ u ++ R) - meas C u +
      ∑ t ∈ occs C k (L' ++ Q ++ R'), ex C k L' Q t := by
  have huT : ((L, u, R) : List α × List α × List α) ∈ occs C k (L ++ u ++ R) :=
    mem_occs.mpr ⟨rfl, hmax, hu⟩
  have hAL : L ++ u ++ R = L' ++ (L₂ ++ u ++ R) := by rw [hL]; simp [List.append_assoc]
  have hAR : L ++ u ++ R = (L ++ u ++ R₂) ++ R' := by rw [hR]; simp [List.append_assoc]
  have hLl : L'.length ≤ L.length := by rw [hL, List.length_append]; omega
  have hRl : R'.length ≤ R.length := by rw [hR, List.length_append]; omega
  set A := L ++ u ++ R with hAdef
  set B := L' ++ Q ++ R' with hBdef
  set sL := (occs C k B).filter (fun t => Big C k (lpart L' t)) with hsL
  set sR := (occs C k B).filter (fun t => Big C k (rpart L' Q t)) with hsR
  have exL : ∀ t ∈ sL, ∃ z ∈ occs C k A, ∃ x y, t.1 = z.1 ++ x ∧
      z.2.1 = x ++ lpart L' t ++ y := by
    intro t ht
    obtain ⟨ht, hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨T, c, hT, -, -, -, -, -, -⟩ := lp_data hC hk ht hb
    have hb' := hb
    obtain ⟨c₁, hc₁, hf₁, -⟩ := hb
    obtain ⟨P₀, x, y, S₀, hP, hS, hM⟩ :=
      C.exists_maxOcc ⟨c₁, hc₁, hf₁⟩ t.1 (T ++ (L₂ ++ u ++ R))
    exact ⟨(P₀, x ++ lpart L' t ++ y, S₀), mem_occs.mpr ⟨by rw [hAL]; exact assembleL hT hS hP,
      hM, (meas_le hC hk hb' hM.1 ⟨x, y, rfl⟩).2⟩, x, y, hP, rfl⟩
  have exR : ∀ t ∈ sR, ∃ z ∈ occs C k A, ∃ x y, t.2.2 = y ++ z.2.2 ∧
      z.2.1 = x ++ rpart L' Q t ++ y := by
    intro t ht
    obtain ⟨ht, hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨T, c, hT, -, -, -, -, -, -⟩ := rp_data hC hk ht hb
    have hb' := hb
    obtain ⟨c₁, hc₁, hf₁, -⟩ := hb
    obtain ⟨P₀, x, y, S₀, hP, hS, hM⟩ :=
      C.exists_maxOcc ⟨c₁, hc₁, hf₁⟩ (L ++ u ++ R₂ ++ T) t.2.2
    exact ⟨(P₀, x ++ rpart L' Q t ++ y, S₀), mem_occs.mpr ⟨by rw [hAR]; exact assembleR hT hP hS,
      hM, (meas_le hC hk hb' hM.1 ⟨x, y, rfl⟩).2⟩, x, y, hS, rfl⟩
  let φL : List α × List α × List α → List α × List α × List α := fun t =>
    if h : ∃ z ∈ occs C k A, ∃ x y, t.1 = z.1 ++ x ∧ z.2.1 = x ++ lpart L' t ++ y then
      Classical.choose h else t
  let φR : List α × List α × List α → List α × List α × List α := fun t =>
    if h : ∃ z ∈ occs C k A, ∃ x y, t.2.2 = y ++ z.2.2 ∧ z.2.1 = x ++ rpart L' Q t ++ y then
      Classical.choose h else t
  have specL : ∀ t ∈ sL, φL t ∈ occs C k A ∧ ∃ x y, t.1 = (φL t).1 ++ x ∧
      (φL t).2.1 = x ++ lpart L' t ++ y := by
    intro t ht
    have h := exL t ht
    have e : φL t = Classical.choose h := dif_pos h
    rw [e]
    exact Classical.choose_spec h
  have specR : ∀ t ∈ sR, φR t ∈ occs C k A ∧ ∃ x y, t.2.2 = y ++ (φR t).2.2 ∧
      (φR t).2.1 = x ++ rpart L' Q t ++ y := by
    intro t ht
    have h := exR t ht
    have e : φR t = Classical.choose h := dif_pos h
    rw [e]
    exact Classical.choose_spec h
  have injL : Set.InjOn φL sL := by
    intro t ht t' ht' heq
    obtain ⟨hz, x, y, hPx, hZx⟩ := specL t ht
    obtain ⟨-, x', y', hPx', hZx'⟩ := specL t' ht'
    rw [← heq] at hPx' hZx'
    obtain ⟨hA, hM₀, -⟩ := mem_occs.mp hz
    obtain ⟨T, c, hT, hTS, hM, hc, hf, hl, -⟩ := lp_data hC hk (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp ht).2
    obtain ⟨T', c', hT', hTS', hM', hc', hf', hl', -⟩ := lp_data hC hk
      (Finset.mem_filter.mp ht').1 (Finset.mem_filter.mp ht').2
    obtain ⟨e1, e2, e3⟩ := left_inj hC (hAL.symm.trans hA) hM₀.1 hT hTS hM hc hf hl hPx hZx
      hT' hTS' hM' hc' hf' hl' hPx' hZx'
    unfold lpart at e2
    rw [List.take_append_drop, List.take_append_drop] at e2
    exact Prod.ext e1 (Prod.ext e2 e3)
  have injR : Set.InjOn φR sR := by
    intro t ht t' ht' heq
    obtain ⟨hz, x, y, hSy, hZy⟩ := specR t ht
    obtain ⟨-, x', y', hSy', hZy'⟩ := specR t' ht'
    rw [← heq] at hSy' hZy'
    obtain ⟨hA, hM₀, -⟩ := mem_occs.mp hz
    obtain ⟨T, c, hT, hTS, hM, hc, hf, hl, -⟩ := rp_data hC hk (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp ht).2
    obtain ⟨T', c', hT', hTS', hM', hc', hf', hl', -⟩ := rp_data hC hk
      (Finset.mem_filter.mp ht').1 (Finset.mem_filter.mp ht').2
    obtain ⟨e1, e2, e3⟩ := right_inj hC (hAR.symm.trans hA) hM₀.1 hT hTS hM hc hf hl hSy hZy
      hT' hTS' hM' hc' hf' hl' hSy' hZy'
    unfold rpart at e2
    rw [List.take_append_drop, List.take_append_drop] at e2
    exact Prod.ext e1 (Prod.ext e2 e3)
  have shortL : ∀ t ∈ sL, (φL t).1.length < L.length := by
    intro t ht
    obtain ⟨-, x, y, hPx, -⟩ := specL t ht
    obtain ⟨-, -, -, -, -, -, -, -, hP⟩ := lp_data hC hk (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp ht).2
    have := congrArg List.length hPx
    rw [List.length_append] at this
    omega
  have shortR : ∀ t ∈ sR, (φR t).2.2.length < R.length := by
    intro t ht
    obtain ⟨-, x, y, hSy, -⟩ := specR t ht
    obtain ⟨-, -, -, -, -, -, -, -, hS⟩ := rp_data hC hk (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp ht).2
    have := congrArg List.length hSy
    rw [List.length_append] at this
    omega
  have subL : sL.image φL ⊆ (occs C k A).erase (L, u, R) := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_erase.mpr ⟨fun h => ?_, (specL t ht).1⟩
    have := shortL t ht
    rw [h] at this
    exact lt_irrefl _ this
  have subR : sR.image φR ⊆ (occs C k A).erase (L, u, R) := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_erase.mpr ⟨fun h => ?_, (specR t ht).1⟩
    have := shortR t ht
    rw [h] at this
    exact lt_irrefl _ this
  have hdisj : Disjoint (sL.image φL) (sR.image φR) := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hzR
    have h1 := shortL t ht
    have h2 := shortR t' ht'
    rw [heq] at h2
    obtain ⟨hA, hM₀, -⟩ := mem_occs.mp (specL t ht).1
    exact not_strict hmax hA hM₀.1 h1 h2
  have sumL : ∑ t ∈ occs C k B, fL C k L' t ≤ ∑ z ∈ sL.image φL, meas C z.2.1 := by
    rw [Finset.sum_image injL]
    unfold fL
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum (fun t ht => ?_)
    obtain ⟨hz, x, y, -, hZx⟩ := specL t ht
    obtain ⟨-, hM₀, -⟩ := mem_occs.mp hz
    exact (meas_le hC hk (Finset.mem_filter.mp ht).2 hM₀.1 ⟨x, y, hZx.symm⟩).1
  have sumR : ∑ t ∈ occs C k B, fR C k L' Q t ≤ ∑ z ∈ sR.image φR, meas C z.2.1 := by
    rw [Finset.sum_image injR]
    unfold fR
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum (fun t ht => ?_)
    obtain ⟨hz, x, y, -, hZy⟩ := specR t ht
    obtain ⟨-, hM₀, -⟩ := mem_occs.mp hz
    exact (meas_le hC hk (Finset.mem_filter.mp ht).2 hM₀.1 ⟨x, y, hZy.symm⟩).1
  have sumU : ∑ z ∈ sL.image φL, meas C z.2.1 + ∑ z ∈ sR.image φR, meas C z.2.1 ≤
      dsum C k A - meas C u := by
    rw [← Finset.sum_union hdisj]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : List α × List α × List α =>
      meas C z.2.1) (Finset.union_subset subL subR) (fun z _ _ => meas_nonneg z.2.1)
    rw [Finset.sum_erase_eq_sub huT] at h
    exact h
  have split : dsum C k B = ∑ t ∈ occs C k B, fL C k L' t + ∑ t ∈ occs C k B, fR C k L' Q t +
      ∑ t ∈ occs C k B, ex C k L' Q t := by
    unfold dsum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    unfold ex
    ring
  rw [split]
  linarith

def mpart (L' Q : List α) (t : List α × List α × List α) : List α :=
  (t.2.1.drop (L'.length - t.1.length)).take
    ((L' ++ Q).length - t.1.length - (L'.length - t.1.length))

theorem parts_eq (L' Q : List α) (t : List α × List α × List α) :
    t.2.1 = lpart L' t ++ mpart L' Q t ++ rpart L' Q t := by
  unfold lpart mpart rpart
  have hab : L'.length - t.1.length ≤ (L' ++ Q).length - t.1.length := by
    simp only [List.length_append]; omega
  have e : (t.2.1.drop (L'.length - t.1.length)).take
      ((L' ++ Q).length - t.1.length - (L'.length - t.1.length)) ++
      t.2.1.drop ((L' ++ Q).length - t.1.length) = t.2.1.drop (L'.length - t.1.length) := by
    conv_rhs => rw [← List.take_append_drop ((L' ++ Q).length - t.1.length -
      (L'.length - t.1.length)) (t.2.1.drop (L'.length - t.1.length))]
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [List.append_assoc, e, List.take_append_drop]

theorem mpart_infix {L' Q R' : List α} {t : List α × List α × List α}
    (h : L' ++ Q ++ R' = t.1 ++ t.2.1 ++ t.2.2) : mpart L' Q t <:+: Q := by
  obtain ⟨P, w, S⟩ := t
  simp only at h
  unfold mpart
  simp only
  set a := L'.length - P.length with ha
  set b := (L' ++ Q).length - P.length with hb
  have h1 : (w.drop a).take (b - a) <+: ((w ++ S).drop a).take (b - a) := by
    rw [List.drop_append, List.take_append]
    exact List.prefix_append _ _
  have h2 : w ++ S = (L' ++ Q ++ R').drop P.length := by rw [h]; simp
  rw [h2, List.drop_drop] at h1
  refine List.IsInfix.trans h1.isInfix ?_
  by_cases hi : P.length ≤ L'.length
  · have e1 : P.length + a = L'.length := by omega
    have e2 : b - a = Q.length := by simp only [hb, ha, List.length_append]; omega
    rw [e1, e2, List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
  · have ha0 : a = 0 := by omega
    rw [ha0, Nat.add_zero, Nat.sub_zero]
    by_cases hq : P.length ≤ (L' ++ Q).length
    · rw [List.drop_append_of_le_length hq]
      have hlen : ((L' ++ Q).drop P.length).length = b := by simp [hb]
      rw [List.take_left' hlen, List.drop_append, List.drop_of_length_le (by omega),
        List.nil_append]
      exact (List.drop_suffix _ _).isInfix
    · have hb0 : b = 0 := by omega
      rw [hb0, List.take_zero]
      exact List.nil_infix

theorem ex_mul (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {L' Q R' : List α}
    {t : List α × List α × List α} (ht : t ∈ occs C k (L' ++ Q ++ R')) {c : List α}
    (hc : c ∈ C.Root) (hf : FracPower c t.2.1) :
    ex C k L' Q t * c.length = (mpart L' Q t).length +
      (if Big C k (lpart L' t) then 0 else ((lpart L' t).length : ℚ)) +
      (if Big C k (rpart L' Q t) then 0 else ((rpart L' Q t).length : ℚ)) := by
  obtain ⟨-, -, c₀, hc₀, hf₀, hl₀⟩ := mem_occs.mp ht
  have hh₀ := big_heavy hC hk hc₀ hl₀
  have hlen : c.length = c₀.length := hC.root_length_eq hc₀ hc hf₀ hf hh₀
  have hh : (C.τ + 1) * c.length ≤ t.2.1.length := by rw [hlen]; exact hh₀
  have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
  have hw := congrArg List.length (parts_eq L' Q t)
  simp only [List.length_append] at hw
  have hwq : (t.2.1.length : ℚ) = (lpart L' t).length + (mpart L' Q t).length +
      (rpart L' Q t).length := by exact_mod_cast hw
  have mL : Big C k (lpart L' t) → meas C (lpart L' t) = (lpart L' t).length / c.length := by
    intro hb
    obtain ⟨c₁, hc₁, hf₁, hl₁⟩ := hb
    have hh₁ := big_heavy hC hk hc₁ hl₁
    have hfc : FracPower c (lpart L' t) := frac_sub hf ⟨[], mpart L' Q t ++ rpart L' Q t, by
      rw [List.nil_append, ← List.append_assoc]; exact (parts_eq L' Q t).symm⟩
    have := hC.root_length_eq hc₁ hc hf₁ hfc hh₁
    exact meas_eq hC hc hfc (by rw [this]; exact hh₁)
  have mR : Big C k (rpart L' Q t) →
      meas C (rpart L' Q t) = (rpart L' Q t).length / c.length := by
    intro hb
    obtain ⟨c₁, hc₁, hf₁, hl₁⟩ := hb
    have hh₁ := big_heavy hC hk hc₁ hl₁
    have hfc : FracPower c (rpart L' Q t) := frac_sub hf ⟨lpart L' t ++ mpart L' Q t, [],
      by rw [List.append_nil]; exact (parts_eq L' Q t).symm⟩
    have := hC.root_length_eq hc₁ hc hf₁ hfc hh₁
    exact meas_eq hC hc hfc (by rw [this]; exact hh₁)
  have hc0 : (c.length : ℚ) ≠ 0 := hcp.ne'
  have d1 : (t.2.1.length : ℚ) / c.length * c.length = t.2.1.length := div_mul_cancel₀ _ hc0
  have d2 : ((lpart L' t).length : ℚ) / c.length * c.length = (lpart L' t).length :=
    div_mul_cancel₀ _ hc0
  have d3 : ((rpart L' Q t).length : ℚ) / c.length * c.length = (rpart L' Q t).length :=
    div_mul_cancel₀ _ hc0
  unfold ex fL fR
  rw [meas_eq hC hc hf hh]
  rcases Classical.em (Big C k (lpart L' t)) with b1 | b1 <;>
    rcases Classical.em (Big C k (rpart L' Q t)) with b2 | b2
  · simp only [b1, b2, ite_true]
    rw [mL b1, mR b2]
    linarith
  · simp only [b1, b2, ite_true, ite_false]
    rw [mL b1]
    linarith
  · simp only [b1, b2, ite_true, ite_false]
    rw [mR b2]
    linarith
  · simp only [b1, b2, ite_false]
    linarith

theorem not_big_lt {k : ℚ} {c x : List α} (hc : c ∈ C.Root) (hf : FracPower c x)
    (h : ¬ Big C k x) : (x.length : ℚ) < k * c.length := by
  by_contra hn
  exact h ⟨c, hc, hf, by linarith⟩

theorem sum_le_one {ι : Type*} {s : Finset ι} {f : ι → ℚ} {B : ℚ}
    (hs : ∀ a ∈ s, ∀ b ∈ s, a = b) (hb : ∀ a ∈ s, f a ≤ B) (h0 : 0 ≤ B) :
    ∑ a ∈ s, f a ≤ B := by
  have h1 := Finset.sum_le_card_nsmul s f B hb
  have h2 : s.card ≤ 1 := Finset.card_le_one.mpr hs
  have h3 : (s.card • B : ℚ) ≤ 1 • B := nsmul_le_nsmul_left h0 h2
  rw [one_nsmul] at h3
  linarith

theorem sum_three {ι : Type*} {s : Finset ι} {f : ι → ℚ} (v p q : ι → Prop)
    {bV bP bQ : ℚ} (h0V : 0 ≤ bV) (h0P : 0 ≤ bP) (h0Q : 0 ≤ bQ)
    (hzero : ∀ t ∈ s, ¬ v t → ¬ p t → ¬ q t → f t = 0)
    (uV : ∀ a ∈ s, ∀ b ∈ s, v a → v b → a = b) (uP : ∀ a ∈ s, ∀ b ∈ s, p a → p b → a = b)
    (uQ : ∀ a ∈ s, ∀ b ∈ s, q a → q b → a = b)
    (bdV : ∀ t ∈ s, v t → f t ≤ bV) (bdP : ∀ t ∈ s, ¬ v t → p t → f t ≤ bP)
    (bdQ : ∀ t ∈ s, ¬ v t → ¬ p t → q t → f t ≤ bQ) :
    ∑ t ∈ s, f t ≤ bV + bP + bQ := by
  rw [← Finset.sum_filter_add_sum_filter_not s v]
  have e1 : ∑ t ∈ s.filter v, f t ≤ bV := sum_le_one
    (fun a ha b hb => uV a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
    (fun a ha => bdV a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2) h0V
  rw [← Finset.sum_filter_add_sum_filter_not (s.filter (fun t => ¬ v t)) p]
  have e2 : ∑ t ∈ (s.filter (fun t => ¬ v t)).filter p, f t ≤ bP := by
    refine sum_le_one (fun a ha b hb => ?_) (fun a ha => ?_) h0P
    · simp only [Finset.mem_filter] at ha hb
      exact uP a ha.1.1 b hb.1.1 ha.2 hb.2
    · simp only [Finset.mem_filter] at ha
      exact bdP a ha.1.1 ha.1.2 ha.2
  rw [← Finset.sum_filter_add_sum_filter_not ((s.filter (fun t => ¬ v t)).filter
    (fun t => ¬ p t)) q]
  have e3 : ∑ t ∈ ((s.filter (fun t => ¬ v t)).filter (fun t => ¬ p t)).filter q, f t ≤ bQ := by
    refine sum_le_one (fun a ha b hb => ?_) (fun a ha => ?_) h0Q
    · simp only [Finset.mem_filter] at ha hb
      exact uQ a ha.1.1.1 b hb.1.1.1 ha.2 hb.2
    · simp only [Finset.mem_filter] at ha
      exact bdQ a ha.1.1.1 ha.1.1.2 ha.1.2 ha.2
  have e4 : ∑ t ∈ ((s.filter (fun t => ¬ v t)).filter (fun t => ¬ p t)).filter
      (fun t => ¬ q t), f t = 0 := by
    refine Finset.sum_eq_zero (fun t ht => ?_)
    simp only [Finset.mem_filter] at ht
    exact hzero t ht.1.1.1 ht.1.1.2 ht.1.2 ht.2
  linarith

theorem ex_zero (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {L' Q R' : List α}
    {t : List α × List α × List α} (ht : t ∈ occs C k (L' ++ Q ++ R'))
    (h : t.1.length + t.2.1.length ≤ L'.length ∨ (L' ++ Q).length ≤ t.1.length) :
    ex C k L' Q t = 0 := by
  obtain ⟨-, hM, hb⟩ := mem_occs.mp ht
  obtain ⟨c, hc, hf⟩ := hM.1
  have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
  have e := ex_mul hC hk ht hc hf
  have hnb : ¬ Big C k ([] : List α) :=
    fun h => big_pos hC (by have := Nat.cast_nonneg (α := ℚ) C.τ; linarith) h rfl
  rcases h with h | h
  · have hl : lpart L' t = t.2.1 := List.take_of_length_le (by omega)
    have hm : mpart L' Q t = [] := by
      unfold mpart
      rw [List.drop_of_length_le (by omega), List.take_nil]
    have hr : rpart L' Q t = [] := List.drop_of_length_le (by simp only [List.length_append]; omega)
    rw [hl, hm, hr, if_pos hb, if_neg hnb] at e
    simp only [List.length_nil, Nat.cast_zero, add_zero] at e
    rcases mul_eq_zero.mp e with h0 | h0
    · exact h0
    · exact absurd h0 hcp.ne'
  · have ha : L'.length - t.1.length = 0 := by simp only [List.length_append] at h; omega
    have hb0 : (L' ++ Q).length - t.1.length = 0 := by omega
    have hl : lpart L' t = [] := by unfold lpart; rw [ha, List.take_zero]
    have hm : mpart L' Q t = [] := by unfold mpart; rw [ha, hb0, List.take_zero]
    have hr : rpart L' Q t = t.2.1 := by unfold rpart; rw [hb0, List.drop_zero]
    rw [hl, hm, hr, if_neg hnb, if_pos hb] at e
    simp only [List.length_nil, Nat.cast_zero, add_zero] at e
    rcases mul_eq_zero.mp e with h0 | h0
    · exact h0
    · exact absurd h0 hcp.ne'

theorem uncharged_le (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {L' Q R' : List α}
    {t : List α × List α × List α} (ht : t ∈ occs C k (L' ++ Q ++ R')) {c : List α}
    (hc : c ∈ C.Root) (hf : FracPower c t.2.1) :
    (if Big C k (lpart L' t) then 0 else ((lpart L' t).length : ℚ)) ≤ k * c.length ∧
    (if Big C k (lpart L' t) then 0 else ((lpart L' t).length : ℚ)) ≤ (lpart L' t).length ∧
    (if Big C k (rpart L' Q t) then 0 else ((rpart L' Q t).length : ℚ)) ≤ k * c.length ∧
    (if Big C k (rpart L' Q t) then 0 else ((rpart L' Q t).length : ℚ)) ≤
      (rpart L' Q t).length := by
  have hk0 : (0 : ℚ) ≤ k * c.length := by
    have := Nat.cast_nonneg (α := ℚ) C.τ
    have := Nat.cast_nonneg (α := ℚ) c.length
    nlinarith
  have hfl : FracPower c (lpart L' t) := frac_sub hf ⟨[], mpart L' Q t ++ rpart L' Q t, by
    rw [List.nil_append, ← List.append_assoc]; exact (parts_eq L' Q t).symm⟩
  have hfr : FracPower c (rpart L' Q t) := frac_sub hf ⟨lpart L' t ++ mpart L' Q t, [],
    by rw [List.append_nil]; exact (parts_eq L' Q t).symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs with h
  all_goals first
    | exact hk0
    | exact Nat.cast_nonneg _
    | exact le_rfl
    | exact (not_big_lt hc hfl h).le
    | exact (not_big_lt hc hfr h).le

def LH (C : RankCtx α) (L' : List α) (t : List α × List α × List α) : Prop :=
  ∃ c ∈ C.Root, FracPower c t.2.1 ∧ (C.τ + 1) * c.length ≤ (lpart L' t).length ∧
    L'.length < t.1.length + t.2.1.length

def RH (C : RankCtx α) (L' Q : List α) (t : List α × List α × List α) : Prop :=
  ∃ c ∈ C.Root, FracPower c t.2.1 ∧ (C.τ + 1) * c.length ≤ (rpart L' Q t).length ∧
    t.1.length < (L' ++ Q).length

theorem LH.heavyL (hC : C.Axioms) {L' Q R' : List α} {t : List α × List α × List α}
    (hB : L' ++ Q ++ R' = t.1 ++ t.2.1 ++ t.2.2) (h : LH C L' t) :
    ∃ c ∈ C.Root, FracPower c t.2.1 ∧ HeavyL C L' (Q ++ R') t.1 t.2.1 t.2.2 c := by
  obtain ⟨c, hc, hf, hl, hx⟩ := h
  have hcp := root_pos hC hc
  have hne : 0 < (lpart L' t).length := lt_of_lt_of_le (Nat.mul_pos (by omega) hcp) hl
  have hP : t.1.length ≤ L'.length := by
    by_contra hn
    unfold lpart at hne
    rw [show L'.length - t.1.length = 0 by omega, List.take_zero] at hne
    simp at hne
  obtain ⟨T, hT, hTS⟩ := left_part (M := Q ++ R') (by rw [← List.append_assoc]; exact hB) hP
  have hlen : (lpart L' t).length = L'.length - t.1.length := by
    unfold lpart; rw [List.length_take]; omega
  have hT0 : T = [] := by
    have := congrArg List.length hT
    simp only [List.length_append] at this
    unfold lpart at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hT0
  rw [List.append_nil] at hT
  exact ⟨c, hc, hf, lpart L' t, t.2.1.drop (L'.length - t.1.length),
    (List.take_append_drop _ _).symm, hT, by simpa using hTS, hl⟩

theorem RH.heavyR (hC : C.Axioms) {L' Q R' : List α} {t : List α × List α × List α}
    (hB : L' ++ Q ++ R' = t.1 ++ t.2.1 ++ t.2.2) (h : RH C L' Q t) :
    ∃ c ∈ C.Root, FracPower c t.2.1 ∧ HeavyR C (L' ++ Q) R' t.1 t.2.1 t.2.2 c := by
  obtain ⟨c, hc, hf, hl, hx⟩ := h
  have hcp := root_pos hC hc
  have hne : 0 < (rpart L' Q t).length := lt_of_lt_of_le (Nat.mul_pos (by omega) hcp) hl
  have hBl := congrArg List.length hB
  simp only [List.length_append] at hBl
  have hrl : (rpart L' Q t).length = t.2.1.length - ((L' ++ Q).length - t.1.length) := by
    unfold rpart; rw [List.length_drop]
  have hS : t.2.2.length ≤ R'.length := by
    simp only [List.length_append] at hrl hx
    omega
  obtain ⟨T, hT, hTS⟩ := right_part (M' := L' ++ Q) hB hS
  have hT0 : T = [] := by
    have h1 := congrArg List.length hTS
    simp only [List.length_append, List.length_take] at h1 hrl hx
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hT0
  rw [List.append_nil] at hTS
  exact ⟨c, hc, hf, t.2.1.take ((L' ++ Q).length - t.1.length), rpart L' Q t,
    (List.take_append_drop _ _).symm, hTS, by rw [hT, List.nil_append]; rfl, hl⟩

theorem LH.uniq (hC : C.Axioms) {k : ℚ} {L' Q R' : List α} {t t' : List α × List α × List α}
    (ht : t ∈ occs C k (L' ++ Q ++ R')) (ht' : t' ∈ occs C k (L' ++ Q ++ R'))
    (h : LH C L' t) (h' : LH C L' t') : t = t' := by
  obtain ⟨hB, hM, -⟩ := mem_occs.mp ht
  obtain ⟨hB', hM', -⟩ := mem_occs.mp ht'
  obtain ⟨c, hc, hf, H⟩ := h.heavyL hC (Q := Q) (R' := R') hB
  obtain ⟨c', hc', hf', H'⟩ := h'.heavyL hC (Q := Q) (R' := R') hB'
  obtain ⟨e1, e2⟩ := HeavyL.uniq hC hM hM' hc hf hc' hf' H H'
  have e3 : t.2.2 = t'.2.2 := by
    have := hB.symm.trans hB'
    rw [e1, e2] at this
    exact List.append_cancel_left this
  exact Prod.ext e1 (Prod.ext e2 e3)

theorem RH.uniq (hC : C.Axioms) {k : ℚ} {L' Q R' : List α} {t t' : List α × List α × List α}
    (ht : t ∈ occs C k (L' ++ Q ++ R')) (ht' : t' ∈ occs C k (L' ++ Q ++ R'))
    (h : RH C L' Q t) (h' : RH C L' Q t') : t = t' := by
  obtain ⟨hB, hM, -⟩ := mem_occs.mp ht
  obtain ⟨hB', hM', -⟩ := mem_occs.mp ht'
  obtain ⟨c, hc, hf, H⟩ := h.heavyR hC (R' := R') hB
  obtain ⟨c', hc', hf', H'⟩ := h'.heavyR hC (R' := R') hB'
  obtain ⟨e1, e2⟩ := HeavyR.uniq hC hM hM' hc hf hc' hf' H H'
  have e3 : t.2.2 = t'.2.2 := by
    have := hB.symm.trans hB'
    rw [e1, e2] at this
    exact List.append_cancel_left this
  exact Prod.ext e1 (Prod.ext e2 e3)

theorem occ_root (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {X : List α}
    {t : List α × List α × List α} (ht : t ∈ occs C k X) :
    ∃ c ∈ C.Root, FracPower c t.2.1 ∧ k * c.length ≤ t.2.1.length := by
  obtain ⟨-, hM, c₀, hc₀, hf₀, hl₀⟩ := mem_occs.mp ht
  obtain ⟨c, hc, hf⟩ := hM.1
  have hlen := hC.root_length_eq hc₀ hc hf₀ hf (big_heavy hC hk hc₀ hl₀)
  exact ⟨c, hc, hf, by rw [hlen]; exact hl₀⟩

theorem div_lt_of {x B c : ℚ} (hc : 0 < c) (h : x * c < B * c) : x < B :=
  lt_of_mul_lt_mul_right h hc.le

theorem sum_ex_short (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {m : ℕ}
    (hm : (m : ℚ) + 2 * C.τ + 2 ≤ k) {L' Q R' : List α} (sQ : Short C m Q) :
    ∑ t ∈ occs C k (L' ++ Q ++ R'), ex C k L' Q t ≤ 0 + (m + 2 * k) + (C.τ + 1 + m + k) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg _
  have est : ∀ t ∈ occs C k (L' ++ Q ++ R'), ∀ c ∈ C.Root, FracPower c t.2.1 →
      ((mpart L' Q t).length : ℚ) < m * c.length := by
    intro t ht c hc hf
    obtain ⟨hB, -, -⟩ := mem_occs.mp ht
    have hmi := mpart_infix hB
    have hfm : FracPower c (mpart L' Q t) := frac_sub hf ⟨lpart L' t, rpart L' Q t,
      (parts_eq L' Q t).symm⟩
    exact_mod_cast sQ c hc _ hmi hfm
  refine sum_three (fun _ => False) (LH C L') (RH C L' Q) le_rfl (by linarith) (by linarith)
    ?_ (fun _ _ _ _ h => h.elim) (fun a ha b hb h h' => LH.uniq hC ha hb h h')
    (fun a ha b hb h h' => RH.uniq hC ha hb h h') (fun _ _ h => h.elim) ?_ ?_
  · intro t ht _ hL hR
    obtain ⟨c, hc, hf, hbig⟩ := occ_root hC hk ht
    by_cases hI : t.1.length + t.2.1.length ≤ L'.length ∨ (L' ++ Q).length ≤ t.1.length
    · exact ex_zero hC hk ht hI
    · exfalso
      push Not at hI
      have hw := congrArg List.length (parts_eq L' Q t)
      simp only [List.length_append] at hw
      have hwq : (t.2.1.length : ℚ) = (lpart L' t).length + (mpart L' Q t).length +
          (rpart L' Q t).length := by exact_mod_cast hw
      have e1 := est t ht c hc hf
      have hk' := cast_mul_le hm c.length
      have : (C.τ + 1) * c.length ≤ (lpart L' t).length ∨
          (C.τ + 1) * c.length ≤ (rpart L' Q t).length := by
        by_contra hn
        push Not at hn
        have h1 : ((lpart L' t).length : ℚ) < (C.τ + 1) * c.length := by exact_mod_cast hn.1
        have h2 : ((rpart L' Q t).length : ℚ) < (C.τ + 1) * c.length := by exact_mod_cast hn.2
        nlinarith
      rcases this with h | h
      · exact hL ⟨c, hc, hf, h, hI.1⟩
      · exact hR ⟨c, hc, hf, h, hI.2⟩
  · intro t ht _ hL
    obtain ⟨c, hc, hf, -⟩ := occ_root hC hk ht
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have e := ex_mul hC hk ht hc hf
    obtain ⟨u1, -, u3, -⟩ := uncharged_le hC hk ht hc hf
    have e1 := est t ht c hc hf
    refine (div_lt_of hcp ?_).le
    rw [e]
    nlinarith
  · intro t ht _ hL hR
    obtain ⟨c, hc, hf, -⟩ := occ_root hC hk ht
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have e := ex_mul hC hk ht hc hf
    obtain ⟨-, u2, u3, -⟩ := uncharged_le hC hk ht hc hf
    have e1 := est t ht c hc hf
    obtain ⟨c', hc', hf', hl', hx'⟩ := hR
    have hcross : L'.length < t.1.length + t.2.1.length := by
      have : 0 < (rpart L' Q t).length :=
        lt_of_lt_of_le (Nat.mul_pos (by omega) (root_pos hC hc')) hl'
      unfold rpart at this
      rw [List.length_drop] at this
      simp only [List.length_append] at this hx' ⊢
      omega
    have hsmall : ((lpart L' t).length : ℚ) < (C.τ + 1) * c.length := by
      by_contra hn
      push Not at hn
      exact hL ⟨c, hc, hf, by exact_mod_cast hn, hcross⟩
    refine (div_lt_of hcp ?_).le
    rw [e]
    nlinarith

theorem lemma_4_67_short (hC : C.Axioms) {L u R a L' Q₁ Q₂ Q₃ R' : List α}
    (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root) (hfa : FracPower a u)
    (hbig : (5 * C.τ + 3) * a.length ≤ u.length)
    (hL' : L' <+: L) (hR' : R' <:+ R) (sm : SmallMid C Q₁ Q₂ Q₃) :
    dsum C (5 * C.τ + 3) (L' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R') ≤
      dsum C (5 * C.τ + 3) (L ++ u ++ R) - u.length / a.length + (22 * C.τ + 12) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ 5 * C.τ + 3 := by linarith
  obtain ⟨L₂, hL⟩ := hL'
  obtain ⟨R₂, hR⟩ := hR'
  have hu : Big C (5 * C.τ + 3) u := ⟨a, ha, hfa, by exact_mod_cast hbig⟩
  have hh : (C.τ + 1) * a.length ≤ u.length := by
    have : (C.τ + 1) * a.length ≤ (5 * C.τ + 3) * a.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have h1 := account hC hk (Q := Q₁ ++ Q₂ ++ Q₃) hmax hu hL.symm hR.symm
  have h2 := sum_ex_short hC hk (m := 3 * C.τ + 1) (by push_cast; linarith)
    (L' := L') (R' := R') sm.short
  rw [meas_eq hC ha hfa hh] at h1
  push_cast at h2
  linarith

theorem lemma_4_67_short' (hC : C.Axioms) {L u R a L' Q₁ Q₂ Q₃ R' : List α}
    (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root) (hfa : FracPower a u)
    (hbig : (22 * C.τ + 13) * a.length ≤ u.length)
    (hL' : L' <+: L) (hR' : R' <:+ R) (sm : SmallMid C Q₁ Q₂ Q₃) :
    dsum C (5 * C.τ + 3) (L' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R') ≤
      dsum C (5 * C.τ + 3) (L ++ u ++ R) - 1 := by
  have hb5 : (5 * C.τ + 3) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hbig
  have h := lemma_4_67_short hC hmax ha hfa hb5 hL' hR' sm
  have hap : (0 : ℚ) < a.length := by exact_mod_cast root_pos hC ha
  have hq : (22 * C.τ + 13 : ℚ) ≤ u.length / a.length := by
    rw [le_div_iff₀ hap]
    exact_mod_cast hbig
  linarith

theorem mpart_add (L' Q₁ Q₂ : List α) (t : List α × List α × List α) :
    mpart L' (Q₁ ++ Q₂) t = mpart L' Q₁ t ++ mpart (L' ++ Q₁) Q₂ t := by
  unfold mpart
  simp only [List.length_append]
  have e1 : L'.length + (Q₁.length + Q₂.length) - t.1.length - (L'.length - t.1.length) =
      (L'.length + Q₁.length - t.1.length - (L'.length - t.1.length)) +
      (L'.length + Q₁.length + Q₂.length - t.1.length - (L'.length + Q₁.length - t.1.length)) := by
    omega
  rw [e1, List.take_add, List.drop_drop]
  congr 3
  omega

theorem mpart_length (L' Q : List α) (t : List α × List α × List α) :
    (mpart L' Q t).length = min ((L' ++ Q).length - t.1.length - (L'.length - t.1.length))
      (t.2.1.length - (L'.length - t.1.length)) := by
  unfold mpart
  rw [List.length_take, List.length_drop]

theorem lpart_length (L' : List α) (t : List α × List α × List α) :
    (lpart L' t).length = min (L'.length - t.1.length) t.2.1.length := by
  unfold lpart; rw [List.length_take]

theorem rpart_length (L' Q : List α) (t : List α × List α × List α) :
    (rpart L' Q t).length = t.2.1.length - ((L' ++ Q).length - t.1.length) := by
  unfold rpart; rw [List.length_drop]

def VC (X Y Z : List α) (t : List α × List α × List α) : Prop :=
  ∃ x₁ x₃, t.2.1 = x₁ ++ Y ++ x₃ ∧ X = t.1 ++ x₁ ∧ Z = x₃ ++ t.2.2

theorem big_overlap_V (hC : C.Axioms) {X Y Z : List α} {t : List α × List α × List α}
    (hB : X ++ Y ++ Z = t.1 ++ t.2.1 ++ t.2.2) (hM : C.MaxOcc t.1 t.2.1 t.2.2) {c d : List α}
    (hc : c ∈ C.Root) (hf : FracPower c t.2.1) (hd : d ∈ C.Root) (hfY : FracPower d Y)
    (hl : (C.τ + 1) * c.length ≤ (mpart X Y t).length) : VC X Y Z t := by
  obtain ⟨P, w, S⟩ := t
  simp only at hB hM hf hl ⊢
  have hcp := root_pos hC hc
  have hy0 : 0 < (mpart X Y (P, w, S)).length := lt_of_lt_of_le (Nat.mul_pos (by omega) hcp) hl
  have hyi := mpart_infix (t := (P, w, S)) hB
  have hfy : FracPower c (mpart X Y (P, w, S)) := frac_sub hf ⟨lpart X (P, w, S),
    rpart X Y (P, w, S), (parts_eq X Y (P, w, S)).symm⟩
  have hdc : d.length = c.length := hC.root_length_eq hc hd hfy (frac_sub hfY hyi) hl
  have hml := mpart_length X Y (P, w, S)
  simp only [List.length_append] at hml
  have e' : P ++ w ++ S = X ++ (Y ++ Z) := by rw [← hB, List.append_assoc]
  rcases cut2 e' with ⟨X₂, hX, -⟩ | ⟨Y₁, hP, hYZ⟩ | ⟨w₁, w₂, hw, hX, hYZ⟩
  · exfalso
    have := congrArg List.length hX
    simp only [List.length_append] at this
    omega
  · rcases cut2 hYZ.symm with ⟨X₃, hY, hS⟩ | ⟨Y₂, hY₁, -⟩ | ⟨q, w₃, hw, hY, hZ⟩
    · have hfr : C.IsFrac (Y₁ ++ w ++ X₃) := ⟨d, hd, by rw [← hY]; exact hfY⟩
      obtain ⟨h1, h3⟩ := hM.2 Y₁ X₃ X Z hP hS hfr
      subst h1 h3
      exact ⟨[], [], by simpa using hY.symm, by simpa using hP.symm, by simpa using hS.symm⟩
    · exfalso
      have := congrArg List.length hY₁
      have := congrArg List.length hP
      simp only [List.length_append] at *
      omega
    · have hlq : (C.τ + 1) * c.length ≤ q.length := by
        have h1 := congrArg List.length hP
        have h2 := congrArg List.length hY
        have h3 := congrArg List.length hw
        simp only [List.length_append] at h1 h2 h3
        omega
      have hg := frac_glue (c := d) (d := c) (x₁ := Y₁) (x₂ := q) (y := w₃)
        (by rw [hdc]; exact hcp) hdc (by rw [← hY]; exact hfY) (by rw [← hw]; exact hf)
        (by rw [hdc]; have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
            omega)
      have hfr : C.IsFrac (Y₁ ++ w ++ []) := ⟨d, hd, by
        rw [List.append_nil, hw, ← List.append_assoc]; exact hg⟩
      have h1 := (hM.2 Y₁ [] X S hP (by simp) hfr).1
      subst h1
      exact ⟨[], w₃, by rw [hw, hY]; simp, by simpa using hP.symm, hZ⟩
  · rcases List.append_eq_append_iff.mp hYZ with ⟨a', hw₂, hZ⟩ | ⟨c', hY, hS⟩
    · exact ⟨w₁, a', by rw [hw, hw₂, List.append_assoc], hX, hZ⟩
    · have hlw : (C.τ + 1) * c.length ≤ w₂.length := by
        have h1 := congrArg List.length hX
        have h2 := congrArg List.length hY
        have h3 := congrArg List.length hw
        simp only [List.length_append] at h1 h2 h3
        omega
      have hg := frac_glue (c := c) (d := d) (x₁ := w₁) (x₂ := w₂) (y := c')
        hcp hdc.symm (by rw [← hw]; exact hf) (by rw [← hY]; exact hfY)
        (by have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
            omega)
      have hfr : C.IsFrac ([] ++ w ++ c') := ⟨c, hc, by rw [List.nil_append, hw]; exact hg⟩
      have h3 := (hM.2 [] c' P Z (by simp) hS hfr).2
      subst h3
      exact ⟨w₁, [], by rw [hw, hY]; simp, hX, by simpa using hS.symm⟩

theorem VC.uniq (hC : C.Axioms) {k : ℚ} {X Y Z : List α} {t t' : List α × List α × List α}
    (ht : t ∈ occs C k (X ++ Y ++ Z)) (ht' : t' ∈ occs C k (X ++ Y ++ Z)) {d : List α}
    (hd : d ∈ C.Root) (hfY : FracPower d Y) (hlY : (C.τ + 1) * d.length ≤ Y.length)
    (h : VC X Y Z t) (h' : VC X Y Z t') : t = t' := by
  obtain ⟨-, hM, -⟩ := mem_occs.mp ht
  obtain ⟨-, hM', -⟩ := mem_occs.mp ht'
  obtain ⟨x₁, x₃, hw, hX, hZ⟩ := h
  obtain ⟨x₁', x₃', hw', hX', hZ'⟩ := h'
  rw [hw] at hM
  rw [hw'] at hM'
  obtain ⟨e1, e3⟩ := hC.maxOcc_unique hM hM' (hX.symm.trans hX') (hZ.symm.trans hZ') hd hfY hlY
  have eP : t.1 = t'.1 := by
    have := hX.symm.trans hX'
    rw [e1] at this
    exact List.append_cancel_right this
  have eS : t.2.2 = t'.2.2 := by
    have := hZ.symm.trans hZ'
    rw [e3] at this
    exact List.append_cancel_left this
  exact Prod.ext eP (Prod.ext (by rw [hw, hw', e1, e3]) eS)

theorem full_overlap_V (hC : C.Axioms) {X Y Z : List α} {t : List α × List α × List α}
    (hB : X ++ Y ++ Z = t.1 ++ t.2.1 ++ t.2.2) (hM : C.MaxOcc t.1 t.2.1 t.2.2) {c d : List α}
    (hc : c ∈ C.Root) (hf : FracPower c t.2.1) (hd : d ∈ C.Root) (hfY : FracPower d Y)
    (hlY : (C.τ + 1) * d.length ≤ Y.length) (hfull : Y.length ≤ (mpart X Y t).length) :
    VC X Y Z t := by
  have hyi := mpart_infix (t := t) hB
  have hy : mpart X Y t = Y := (hyi.eq_of_length (le_antisymm hyi.length_le hfull)).symm ▸ rfl
  have hfy : FracPower c Y := by
    rw [← hy]
    exact frac_sub hf ⟨lpart X t, rpart X Y t, (parts_eq X Y t).symm⟩
  have hcd : c.length = d.length := hC.root_length_eq hd hc hfY hfy hlY
  exact big_overlap_V hC hB hM hc hf hd hfY (by rw [hcd, hy]; exact hlY)

theorem ex_le_meas {k : ℚ} {L' Q : List α} (t : List α × List α × List α) :
    ex C k L' Q t ≤ meas C t.2.1 := by
  unfold ex fL fR
  have h1 : (0 : ℚ) ≤ (if Big C k (lpart L' t) then meas C (lpart L' t) else 0) := by
    split_ifs
    · exact meas_nonneg _
    · exact le_rfl
  have h2 : (0 : ℚ) ≤ (if Big C k (rpart L' Q t) then meas C (rpart L' Q t) else 0) := by
    split_ifs
    · exact meas_nonneg _
    · exact le_rfl
  linarith

theorem sum_ex_long (hC : C.Axioms) (hS : C.S ≤ C.τ) {L' D₃ v' E₃ R' d : List α}
    (sD : Short C C.S D₃) (sE : Short C C.S E₃) (hd : d ∈ C.Root) (hfv : FracPower d v')
    (hlv : (C.τ + 1) * d.length ≤ v'.length) {bV : ℚ} (h0V : 0 ≤ bV)
    (hV : ∀ t ∈ occs C (5 * C.τ + 3) (L' ++ (D₃ ++ v' ++ E₃) ++ R'),
      VC (L' ++ D₃) v' (E₃ ++ R') t → meas C t.2.1 ≤ bV) :
    ∑ t ∈ occs C (5 * C.τ + 3) (L' ++ (D₃ ++ v' ++ E₃) ++ R'), ex C (5 * C.τ + 3) L'
      (D₃ ++ v' ++ E₃) t ≤ bV + (C.S + C.τ + 1 + (5 * C.τ + 3)) +
        (C.τ + 1 + C.S + (5 * C.τ + 3)) := by
  set k : ℚ := 5 * C.τ + 3 with hkdef
  set Q := D₃ ++ v' ++ E₃ with hQ
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ k := by rw [hkdef]; linarith
  have hBX : ∀ t ∈ occs C k (L' ++ Q ++ R'),
      L' ++ D₃ ++ v' ++ (E₃ ++ R') = t.1 ++ t.2.1 ++ t.2.2 := by
    intro t ht
    rw [← (mem_occs.mp ht).1, hQ]
    simp [List.append_assoc]
  have facts : ∀ t ∈ occs C k (L' ++ Q ++ R'), ∀ c ∈ C.Root, FracPower c t.2.1 →
      t.2.1.length = (lpart L' t).length + (mpart L' D₃ t).length +
        (mpart (L' ++ D₃) v' t).length + (mpart (L' ++ D₃ ++ v') E₃ t).length +
        (rpart L' Q t).length ∧
      (mpart L' D₃ t).length < C.S * c.length ∧
      (mpart (L' ++ D₃ ++ v') E₃ t).length < C.S * c.length ∧
      (mpart L' Q t).length = (mpart L' D₃ t).length + (mpart (L' ++ D₃) v' t).length +
        (mpart (L' ++ D₃ ++ v') E₃ t).length := by
    intro t ht c hc hf
    have hB := (mem_occs.mp ht).1
    have hm : mpart L' Q t = mpart L' D₃ t ++ mpart (L' ++ D₃) v' t ++
        mpart (L' ++ D₃ ++ v') E₃ t := by
      rw [hQ, mpart_add, mpart_add, List.append_assoc L' D₃ v']
    have hpw := parts_eq L' Q t
    have hmi : FracPower c (mpart L' Q t) :=
      frac_sub hf ⟨lpart L' t, rpart L' Q t, hpw.symm⟩
    have hml := congrArg List.length hm
    simp only [List.length_append] at hml
    have hwl := congrArg List.length hpw
    simp only [List.length_append] at hwl
    refine ⟨by omega, ?_, ?_, hml⟩
    · have hi := mpart_infix (L' := L') (Q := D₃) (R' := v' ++ E₃ ++ R') (t := t)
        (by rw [← hB, hQ]; simp [List.append_assoc])
      exact sD c hc _ hi (frac_sub hmi ⟨[], mpart (L' ++ D₃) v' t ++
        mpart (L' ++ D₃ ++ v') E₃ t, by rw [hm]; simp [List.append_assoc]⟩)
    · have hi := mpart_infix (L' := L' ++ D₃ ++ v') (Q := E₃) (R' := R') (t := t)
        (by rw [← hB, hQ]; simp [List.append_assoc])
      exact sE c hc _ hi (frac_sub hmi ⟨mpart L' D₃ t ++ mpart (L' ++ D₃) v' t, [],
        by rw [hm, List.append_nil]⟩)
  have lens : ∀ t : List α × List α × List α,
      (lpart L' t).length = min (L'.length - t.1.length) t.2.1.length ∧
      (rpart L' Q t).length = t.2.1.length -
        (L'.length + D₃.length + v'.length + E₃.length - t.1.length) ∧
      (mpart (L' ++ D₃) v' t).length = min (L'.length + D₃.length + v'.length - t.1.length -
        (L'.length + D₃.length - t.1.length)) (t.2.1.length -
        (L'.length + D₃.length - t.1.length)) ∧
      (mpart L' D₃ t).length = min (L'.length + D₃.length - t.1.length -
        (L'.length - t.1.length)) (t.2.1.length - (L'.length - t.1.length)) ∧
      (mpart (L' ++ D₃ ++ v') E₃ t).length = min (L'.length + D₃.length + v'.length +
        E₃.length - t.1.length - (L'.length + D₃.length + v'.length - t.1.length))
        (t.2.1.length - (L'.length + D₃.length + v'.length - t.1.length)) := by
    intro t
    refine ⟨lpart_length _ _, ?_, ?_, ?_, ?_⟩
    · rw [rpart_length, hQ]; simp only [List.length_append]; congr 1; omega
    · rw [mpart_length]; simp only [List.length_append]
    · rw [mpart_length]; simp only [List.length_append]
    · rw [mpart_length]; simp only [List.length_append]
  have notV : ∀ t ∈ occs C k (L' ++ Q ++ R'), ∀ c ∈ C.Root, FracPower c t.2.1 →
      ¬ VC (L' ++ D₃) v' (E₃ ++ R') t →
      (mpart (L' ++ D₃) v' t).length < (C.τ + 1) * c.length ∧
      ¬ (t.1.length ≤ L'.length + D₃.length ∧
        L'.length + D₃.length + v'.length ≤ t.1.length + t.2.1.length) := by
    intro t ht c hc hf hnv
    have hM := (mem_occs.mp ht).2.1
    refine ⟨?_, fun ⟨h1, h2⟩ => hnv (full_overlap_V hC (hBX t ht) hM hc hf hd hfv hlv ?_)⟩
    · by_contra hn
      push Not at hn
      exact hnv (big_overlap_V hC (hBX t ht) hM hc hf hd hfv hn)
    · rw [(lens t).2.2.1]
      omega
  have hEq : L' ++ Q ++ R' = L' ++ D₃ ++ v' ++ (E₃ ++ R') := by
    simp [hQ, List.append_assoc]
  refine sum_three (VC (L' ++ D₃) v' (E₃ ++ R')) (LH C L') (RH C L' Q) h0V (by linarith)
    (by linarith) ?_ (fun a ha b hb h h' => VC.uniq hC (k := k) (by rw [← hEq]; exact ha)
      (by rw [← hEq]; exact hb) hd hfv hlv h h')
    (fun a ha b hb h h' => LH.uniq hC ha hb h h') (fun a ha b hb h h' => RH.uniq hC ha hb h h')
    (fun t ht hv => le_trans (ex_le_meas t) (hV t ht hv)) ?_ ?_
  ·
    intro t ht hnv hL hR
    obtain ⟨c, hc, hf, hbig⟩ := occ_root hC hk ht
    by_cases hI : t.1.length + t.2.1.length ≤ L'.length ∨ (L' ++ Q).length ≤ t.1.length
    · exact ex_zero hC hk ht hI
    · exfalso
      push Not at hI
      simp only [hQ, List.length_append] at hI
      obtain ⟨f1, f2, f3, -⟩ := facts t ht c hc hf
      obtain ⟨n1, n2⟩ := notV t ht c hc hf hnv
      have hcp := root_pos hC hc
      have hSc : C.S * c.length ≤ C.τ * c.length := Nat.mul_le_mul_right _ hS
      have hbig' : (5 * C.τ + 3) * c.length ≤ t.2.1.length := by
        apply nat_le_of_rat; push_cast; rw [hkdef] at hbig; linarith
      have e5 : (5 * C.τ + 3) * c.length = 5 * (C.τ * c.length) + 3 * c.length := by ring
      have e1 : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      by_cases hp : t.1.length < L'.length
      · have a1 : t.1.length + t.2.1.length < L'.length + D₃.length + v'.length := by omega
        have a2 : (rpart L' Q t).length = 0 := by rw [(lens t).2.1]; omega
        have a3 : (mpart (L' ++ D₃ ++ v') E₃ t).length = 0 := by
          rw [(lens t).2.2.2.2]; omega
        exact hL ⟨c, hc, hf, by omega, by omega⟩
      · have a0 : (lpart L' t).length = 0 := by rw [(lens t).1]; omega
        by_cases hp2 : t.1.length ≤ L'.length + D₃.length
        · have a1 : t.1.length + t.2.1.length < L'.length + D₃.length + v'.length := by omega
          have a2 : (rpart L' Q t).length = 0 := by rw [(lens t).2.1]; omega
          have a3 : (mpart (L' ++ D₃ ++ v') E₃ t).length = 0 := by
            rw [(lens t).2.2.2.2]; omega
          omega
        · have a3 : (mpart L' D₃ t).length = 0 := by rw [(lens t).2.2.2.1]; omega
          exact hR ⟨c, hc, hf, by omega, by simp only [hQ, List.length_append]; omega⟩
  · intro t ht hnv hL
    obtain ⟨c, hc, hf, -⟩ := occ_root hC hk ht
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have e := ex_mul hC hk ht hc hf
    obtain ⟨u1, -, -, u4⟩ := uncharged_le hC hk ht hc hf
    obtain ⟨f1, f2, f3, f4⟩ := facts t ht c hc hf
    obtain ⟨n1, n2⟩ := notV t ht c hc hf hnv
    obtain ⟨c', hc', -, hl', hx'⟩ := hL
    have hcp' := root_pos hC hc'
    have hℓ0 : 0 < (lpart L' t).length := lt_of_lt_of_le (Nat.mul_pos (by omega) hcp') hl'
    have hp : t.1.length < L'.length := by
      have := (lens t).1; omega
    have a1 : t.1.length + t.2.1.length < L'.length + D₃.length + v'.length := by omega
    have hρ : (rpart L' Q t).length = 0 := by rw [(lens t).2.1]; omega
    have he3 : (mpart (L' ++ D₃ ++ v') E₃ t).length = 0 := by rw [(lens t).2.2.2.2]; omega
    have q2 : ((mpart L' D₃ t).length : ℚ) < C.S * c.length := by exact_mod_cast f2
    have q1 : ((mpart (L' ++ D₃) v' t).length : ℚ) < (C.τ + 1) * c.length := by
      exact_mod_cast n1
    have q3 : ((mpart L' Q t).length : ℚ) = (mpart L' D₃ t).length +
        (mpart (L' ++ D₃) v' t).length := by
      rw [f4, he3]; push_cast; ring
    have q4 : ((rpart L' Q t).length : ℚ) = 0 := by rw [hρ]; simp
    refine (div_lt_of hcp ?_).le
    rw [e]
    nlinarith
  · intro t ht hnv hL hR
    obtain ⟨c, hc, hf, -⟩ := occ_root hC hk ht
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have e := ex_mul hC hk ht hc hf
    obtain ⟨-, u2, u3, -⟩ := uncharged_le hC hk ht hc hf
    obtain ⟨f1, f2, f3, f4⟩ := facts t ht c hc hf
    obtain ⟨n1, n2⟩ := notV t ht c hc hf hnv
    obtain ⟨c', hc', -, hl', hx'⟩ := hR
    have hcp' := root_pos hC hc'
    have hρ0 : 0 < (rpart L' Q t).length := lt_of_lt_of_le (Nat.mul_pos (by omega) hcp') hl'
    have a1 : L'.length + D₃.length + v'.length + E₃.length < t.1.length + t.2.1.length := by
      have := (lens t).2.1; omega
    have hp : L'.length + D₃.length < t.1.length := by omega
    have hℓ : (lpart L' t).length = 0 := by rw [(lens t).1]; omega
    have hd3 : (mpart L' D₃ t).length = 0 := by rw [(lens t).2.2.2.1]; omega
    have q2 : ((mpart (L' ++ D₃ ++ v') E₃ t).length : ℚ) < C.S * c.length := by
      exact_mod_cast f3
    have q1 : ((mpart (L' ++ D₃) v' t).length : ℚ) < (C.τ + 1) * c.length := by
      exact_mod_cast n1
    have q3 : ((mpart L' Q t).length : ℚ) = (mpart (L' ++ D₃) v' t).length +
        (mpart (L' ++ D₃ ++ v') E₃ t).length := by
      rw [f4, hd3]; push_cast; ring
    have q4 : ((lpart L' t).length : ℚ) = 0 := by rw [hℓ]; simp
    refine (div_lt_of hcp ?_).le
    rw [e]
    nlinarith

theorem type2_contains_raw (hC : C.Axioms)
    {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hhi : u.length < C.n * a.length)
    (hτu : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    {x₁ x₃ c : List α} (h1 : x₁ <:+ L' ++ D₃) (h3 : x₃ <+: E₃ ++ R') (hc : c ∈ C.Root)
    (hf : FracPower c (x₁ ++ v' ++ x₃)) :
    c.length = a.length ∧ (x₁ ++ v' ++ x₃).length < v'.length + 2 * (C.S * a.length) := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hv'f : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hfv : FracPower c v' := frac_sub hf ⟨x₁, x₃, rfl⟩
  have hl : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by rw [hbl]; exact hv'
  have hca : c.length = a.length := by
    have := hC.root_length_eq hb hc hv'f hfv hl
    rw [hbl] at this
    exact this
  have hfr1 : C.IsFrac (x₁ ++ v') := ⟨c, hc, frac_sub hf ⟨[], x₃, rfl⟩⟩
  have hfr2 : C.IsFrac (v' ++ x₃) := ⟨c, hc, frac_sub hf ⟨x₁, [], by simp⟩⟩
  have hs1 := hC.no_swallow ha hA hmax hv hτu hhi T hv' h1 hfr1
  have hs2 := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' h3 hfr2
  refine ⟨hca, ?_⟩
  simp only [List.length_append]
  omega

theorem lemma_4_67_long (hC : C.Axioms) (hS : C.S ≤ C.τ)
    {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hhi : u.length < C.n * a.length)
    (hbig : (5 * C.τ + 3) * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length) :
    dsum C (5 * C.τ + 3) (C.can (L ++ v ++ R)) ≤
      dsum C (5 * C.τ + 3) (L ++ u ++ R) - 2 * (u.length / a.length) +
        (C.n + 4 * C.S + 12 * C.τ + 8) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ 5 * C.τ + 3 := by linarith
  have hap : (0 : ℚ) < a.length := by exact_mod_cast root_pos hC ha
  have hτu : C.τ * a.length ≤ u.length := le_trans (Nat.mul_le_mul_right _ (by omega)) hbig
  have hh : (C.τ + 1) * a.length ≤ u.length := le_trans (Nat.mul_le_mul_right _ (by omega)) hbig
  have hfa := RankCtx.IsCompl.fracPower hv
  have hu : Big C (5 * C.τ + 3) u := ⟨a, ha, hfa, by exact_mod_cast hbig⟩
  have hres : C.can (L ++ v ++ R) = L' ++ (D₃ ++ v' ++ E₃) ++ R' := by
    rw [T.hres]; simp [List.append_assoc]
  have h1 := account hC hk (Q := D₃ ++ v' ++ E₃) hmax hu T.hL T.hR
  rw [meas_eq hC ha hfa hh] at h1
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hv'f : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hvl := hv.length
  have hvl2 := T.length_v
  have h0V : (0 : ℚ) ≤ (v'.length + 2 * (C.S * a.length)) / a.length :=
    div_nonneg (by positivity) (Nat.cast_nonneg _)
  have h2 := sum_ex_long hC hS (side_short hC T.side_D₃) (side_short hC T.side_E₃) hb hv'f
    (by rw [hbl]; exact hv') h0V (L' := L') (R' := R') (fun t ht hV => by
      obtain ⟨x₁, x₃, hw, hX, hZ⟩ := hV
      obtain ⟨-, hM, -⟩ := mem_occs.mp ht
      obtain ⟨c, hc, hf⟩ := hM.1
      rw [hw] at hf
      obtain ⟨hca, hlt⟩ := type2_contains_raw hC hA hmax ha hv hhi hτu T hv'
        ⟨t.1, hX.symm⟩ ⟨t.2.2, hZ.symm⟩ hc hf
      have hh' : (C.τ + 1) * c.length ≤ (x₁ ++ v' ++ x₃).length := by
        rw [hca]; simp only [List.length_append]; omega
      rw [hw, meas_eq hC hc hf hh', hca]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hap.le)
  rw [hres]
  have e1 : (u.length : ℚ) + v.length = C.n * a.length := by exact_mod_cast hvl
  have e2 : (v.length : ℚ) = D₂.length + v'.length + E₁.length := by exact_mod_cast hvl2
  have e3 : ((v'.length : ℚ) + 2 * (C.S * a.length)) / a.length =
      v'.length / a.length + 2 * C.S := by
    rw [add_div, ← mul_assoc, mul_div_assoc, div_self hap.ne', mul_one]
  have e4 : (v'.length : ℚ) / a.length ≤ C.n - u.length / a.length := by
    rw [div_le_iff₀ hap, sub_mul, div_mul_cancel₀ _ hap.ne']
    have : (0 : ℚ) ≤ D₂.length := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ E₁.length := Nat.cast_nonneg _
    linarith
  linarith

theorem lemma_4_67 (hC : C.Axioms) (hS : C.S ≤ C.τ) (hcl : Classif C) (hτ5 : 5 ≤ C.τ)
    (hn : 26 * C.τ + 26 ≤ C.n) {μ : ℚ} (hμ : (C.n : ℚ) / 2 + 9 * C.τ ≤ μ)
    {A B L u R a v : List α} (t : TurnData C A B L u R a v) (hu : μ * a.length < u.length) :
    dsum C (5 * C.τ + 3) B ≤ dsum C (5 * C.τ + 3) A - 1 := by
  have hap : (0 : ℚ) < a.length := by exact_mod_cast root_pos hC t.root
  have hτ0 : (5 : ℚ) ≤ C.τ := by exact_mod_cast hτ5
  have hn' : (26 * C.τ + 26 : ℚ) ≤ C.n := by exact_mod_cast hn
  have hΛ : μ < u.length / a.length := by rw [lt_div_iff₀ hap]; exact hu
  have h22 : (22 * C.τ + 13) * a.length ≤ u.length := by
    apply nat_le_of_rat; push_cast
    have := cast_mul_le (show (22 * C.τ + 13 : ℚ) ≤ μ by linarith) a.length
    linarith
  have h5 : (5 * C.τ + 3) * a.length ≤ u.length := le_trans (Nat.mul_le_mul_right _ (by omega)) h22
  have hτu : C.τ * a.length ≤ u.length := le_trans (Nat.mul_le_mul_right _ (by omega)) h22
  have hA := t.can
  rw [t.hA] at hA ⊢
  rw [t.hB]
  rcases turn_cases hC hS hcl hA t.max t.root t.compl hτu with
    ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T, hv'⟩ | ⟨L', Q₁, Q₂, Q₃, R', hres, hL', hR', sm⟩
  · have hhi : u.length < C.n * a.length := by
      have h1 := t.compl.length
      have h2 := T.length_v
      have h3 : 0 < v'.length := List.length_pos_iff.mpr T.hne
      omega
    have h := lemma_4_67_long hC hS hA t.max t.root t.compl hhi h5 T hv'
    have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
    linarith
  · rw [hres]
    exact lemma_4_67_short' hC t.max t.root (RankCtx.IsCompl.fracPower t.compl) h22 hL' hR' sm

def Step (C : RankCtx α) (μ : ℚ) (hi : List α → List α → Prop) (A B : List α) : Prop :=
  (∃ L u R a v, TurnData C A B L u R a v ∧ μ * a.length < u.length) ∨ hi A B

def HighDescent (C : RankCtx α) (hi : List α → List α → Prop) : Prop :=
  ∀ A ∈ C.Can, ∀ P w S c, A = P ++ w ++ S → C.MaxOcc P w S → c ∈ C.Root → FracPower c w →
    C.n * c.length < w.length →
    ∃ B ∈ C.Can, hi A B ∧ dsum C (5 * C.τ + 3) B ≤ dsum C (5 * C.τ + 3) A - 1

theorem cor_4_68 (hC : C.Axioms) (hS : C.S ≤ C.τ) (hcl : Classif C) (hτ5 : 5 ≤ C.τ)
    (hn : 26 * C.τ + 26 ≤ C.n) {μ : ℚ} (hμ : (C.n : ℚ) / 2 + 9 * C.τ ≤ μ)
    {hi : List α → List α → Prop} (hhi : HighDescent C hi) {A : List α} (hA : A ∈ C.Can) :
    ∃ A', A' ∈ SCan C μ ∧ Relation.ReflTransGen (Step C μ hi) A A' := by
  have hτ0 : (5 : ℚ) ≤ C.τ := by exact_mod_cast hτ5
  have hn0 : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  suffices H : ∀ N : ℕ, ∀ A ∈ C.Can, dsum C (5 * C.τ + 3) A ≤ N →
      ∃ A', A' ∈ SCan C μ ∧ Relation.ReflTransGen (Step C μ hi) A A' by
    obtain ⟨N, hN⟩ := exists_nat_ge (dsum C (5 * C.τ + 3) A)
    exact H N A hA hN
  intro N
  induction N with
  | zero =>
    intro A hA hd
    by_cases hb : Bounded C μ A
    · exact ⟨A, ⟨hA, hb⟩, Relation.ReflTransGen.refl⟩
    · exfalso
      obtain ⟨P, w, S, c, hAw, hM, hc, hf, hlt⟩ := exists_max_bigS hC (by linarith) hb
      have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
      by_cases hwn : w.length ≤ C.n * c.length
      · obtain ⟨a', ha', hal, v, hv⟩ := hC.exists_compl hc hf hwn
        have t : TurnData C A (C.can (P ++ v ++ S)) P w S a' v :=
          ⟨hAw, hA, hM, ha', hv, rfl⟩
        have := lemma_4_67 hC hS hcl hτ5 hn hμ t (by rw [hal]; exact hlt)
        have := dsum_nonneg (C := C) (5 * C.τ + 3) (C.can (P ++ v ++ S))
        push_cast at hd
        linarith
      · obtain ⟨B, -, -, hdB⟩ := hhi A hA P w S c hAw hM hc hf (by omega)
        have := dsum_nonneg (C := C) (5 * C.τ + 3) B
        push_cast at hd
        linarith
  | succ N ih =>
    intro A hA hd
    by_cases hb : Bounded C μ A
    · exact ⟨A, ⟨hA, hb⟩, Relation.ReflTransGen.refl⟩
    · obtain ⟨P, w, S, c, hAw, hM, hc, hf, hlt⟩ := exists_max_bigS hC (by linarith) hb
      by_cases hwn : w.length ≤ C.n * c.length
      · obtain ⟨a', ha', hal, v, hv⟩ := hC.exists_compl hc hf hwn
        have t : TurnData C A (C.can (P ++ v ++ S)) P w S a' v :=
          ⟨hAw, hA, hM, ha', hv, rfl⟩
        have hdB := lemma_4_67 hC hS hcl hτ5 hn hμ t (by rw [hal]; exact hlt)
        obtain ⟨A', hA', hrel⟩ := ih (C.can (P ++ v ++ S)) (hC.can_mem _)
          (by push_cast at hd ⊢; linarith)
        exact ⟨A', hA', Relation.ReflTransGen.head
          (Or.inl ⟨P, w, S, a', v, t, by rw [hal]; exact hlt⟩) hrel⟩
      · obtain ⟨B, hB, hiAB, hdB⟩ := hhi A hA P w S c hAw hM hc hf (by omega)
        obtain ⟨A', hA', hrel⟩ := ih B hB (by push_cast at hd ⊢; linarith)
        exact ⟨A', hA', Relation.ReflTransGen.head (Or.inr hiAB) hrel⟩

end S47

end BurnsideOdd
