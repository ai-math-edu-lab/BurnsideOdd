import BurnsideOdd.Section72k

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

section Two

variable {α : Type*} {C : RankCtx α}

open S47

theorem infix_of_left {P Q A w B : List α} (h : P ++ Q = A ++ w ++ B)
    (h1 : A.length + w.length ≤ P.length) : w <:+: P := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hA, -⟩ | ⟨c', hP, -⟩
  · have hl := congrArg List.length hA
    simp only [List.length_append] at hl
    have ha : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha
    rw [List.append_nil] at hA
    exact ⟨A, [], by rw [List.append_nil, hA]⟩
  · exact ⟨A, c', hP.symm⟩

theorem infix_of_right {P Q A w B : List α} (h : P ++ Q = A ++ w ++ B)
    (h1 : P.length ≤ A.length) : w <:+: Q := by
  have e : P ++ Q = A ++ (w ++ B) := by simpa only [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp e with ⟨a', -, hQ⟩ | ⟨c', hP, hQ⟩
  · exact ⟨a', B, by rw [hQ, List.append_assoc]⟩
  · have hl := congrArg List.length hP
    simp only [List.length_append] at hl
    have hc : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc
    exact ⟨[], B, by rw [List.nil_append]; simpa using hQ⟩

theorem cross_split {P Q A w B : List α} (h : P ++ Q = A ++ w ++ B)
    (h1 : A.length < P.length) (h2 : P.length < A.length + w.length) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ P = A ++ w₁ ∧ Q = w₂ ++ B := by
  have e : P ++ Q = A ++ (w ++ B) := by simpa only [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp e with ⟨a', hA, -⟩ | ⟨c', hP, hQ⟩
  · exfalso
    have hl := congrArg List.length hA
    simp only [List.length_append] at hl
    omega
  · rcases List.append_eq_append_iff.mp hQ with ⟨a'', hc', -⟩ | ⟨c'', hw, hQ'⟩
    · exfalso
      have hl := congrArg List.length hc'
      have hl2 := congrArg List.length hP
      simp only [List.length_append] at hl hl2
      omega
    · exact ⟨c', c'', hw, hP, hQ'⟩

theorem dsum_two_short (hC : C.Axioms) {kk a b : ℕ} (ha : a ≤ kk) (hb : b ≤ kk)
    (hab : a + C.τ + 1 ≤ kk) {P Q : List α} (sP : Short C a P) (sQ : Short C b Q) :
    dsum C (kk : ℚ) (P ++ Q) ≤ (a : ℚ) + b := by
  classical
  have key : ∀ t ∈ occs C (kk : ℚ) (P ++ Q), ∃ c ∈ C.Root, FracPower c t.2.1 ∧
      kk * c.length ≤ t.2.1.length ∧ t.1.length < P.length ∧
      P.length < t.1.length + t.2.1.length := by
    intro t ht
    obtain ⟨hX, -, c, hc, hf, hl⟩ := mem_occs.mp ht
    have hl' : kk * c.length ≤ t.2.1.length := by exact_mod_cast hl
    refine ⟨c, hc, hf, hl', ?_, ?_⟩
    · by_contra h
      push Not at h
      have h1 := sQ c hc _ (infix_of_right hX h) hf
      have h2 : b * c.length ≤ kk * c.length := Nat.mul_le_mul_right _ hb
      omega
    · by_contra h
      push Not at h
      have h1 := sP c hc _ (infix_of_left hX h) hf
      have h2 : a * c.length ≤ kk * c.length := Nat.mul_le_mul_right _ ha
      omega
  have partP : ∀ t ∈ occs C (kk : ℚ) (P ++ Q), ∀ c ∈ C.Root, FracPower c t.2.1 →
      t.1.length < P.length → P.length < t.1.length + t.2.1.length →
      P.length < t.1.length + a * c.length := by
    intro t ht c hc hf h1 h2
    obtain ⟨hX, -, -⟩ := mem_occs.mp ht
    obtain ⟨w₁, w₂, hw, hP, -⟩ := cross_split hX h1 h2
    have hl := congrArg List.length hP
    simp only [List.length_append] at hl
    have := sP c hc w₁ ⟨t.1, [], by rw [List.append_nil, hP]⟩
      (frac_sub hf ⟨[], w₂, by rw [List.nil_append, hw]⟩)
    omega
  have hmeas : ∀ t ∈ occs C (kk : ℚ) (P ++ Q), meas C t.2.1 ≤ (a : ℚ) + b := by
    intro t ht
    obtain ⟨c, hc, hf, hl, h1, h2⟩ := key t ht
    obtain ⟨hX, -, -⟩ := mem_occs.mp ht
    obtain ⟨w₁, w₂, hw, hP, hQ⟩ := cross_split hX h1 h2
    have s1 := sP c hc w₁ ⟨t.1, [], by rw [List.append_nil, hP]⟩
      (frac_sub hf ⟨[], w₂, by rw [List.nil_append, hw]⟩)
    have s2 := sQ c hc w₂ ⟨[], t.2.2, by rw [List.nil_append, hQ]⟩
      (frac_sub hf ⟨w₁, [], by rw [List.append_nil, hw]⟩)
    have hcp := root_pos hC hc
    have hτl : (C.τ + 1) * c.length ≤ t.2.1.length :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hl
    rw [meas_eq hC hc hf hτl]
    have hlen : t.2.1.length < (a + b) * c.length := by
      rw [hw, List.length_append, Nat.add_mul]; omega
    have hcq : (0 : ℚ) < c.length := by exact_mod_cast hcp
    rw [div_le_iff₀ hcq]
    have : (t.2.1.length : ℚ) < ((a + b) * c.length : ℕ) := by exact_mod_cast hlen
    push_cast at this
    linarith
  have hone : ∀ t ∈ occs C (kk : ℚ) (P ++ Q), ∀ t' ∈ occs C (kk : ℚ) (P ++ Q),
      t.1.length < t'.1.length → False := by
    intro t ht t' ht' hlt
    obtain ⟨c, hc, hf, hl, h1, h2⟩ := key t ht
    obtain ⟨-, -, -, -, h1', h2'⟩ := key t' ht'
    have hne : t ≠ t' := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hend : t.1.length + t.2.1.length < t'.1.length + t'.2.1.length := by
      by_contra hn
      push Not at hn
      exact hne (occ_nested ht ht' hlt.le hn)
    have ho := occ_overlap hC ht ht' hne hlt.le (by omega) hend.le hc (Or.inl hf)
    have hp := partP t ht c hc hf h1 h2
    have e : (a + C.τ + 1) * c.length ≤ kk * c.length := Nat.mul_le_mul_right _ hab
    have e2 : (a + C.τ + 1) * c.length = a * c.length + (C.τ + 1) * c.length := by ring
    omega
  have hcard : (occs C (kk : ℚ) (P ++ Q)).card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun t ht t' ht' => ?_)
    by_contra hne
    have hs : t.1.length ≠ t'.1.length := by
      intro heq
      rcases le_total (t.1.length + t.2.1.length) (t'.1.length + t'.2.1.length) with h | h
      · exact hne (occ_nested ht' ht heq.symm.le h).symm
      · exact hne (occ_nested ht ht' heq.le h)
    rcases Nat.lt_or_gt_of_ne hs with h | h
    · exact hone t ht t' ht' h
    · exact hone t' ht' t ht h
  have hsum := Finset.sum_le_card_nsmul (occs C (kk : ℚ) (P ++ Q)) (fun t => meas C t.2.1)
    ((a : ℚ) + b) hmeas
  rw [nsmul_eq_mul] at hsum
  have hc1 : ((occs C (kk : ℚ) (P ++ Q)).card : ℚ) ≤ 1 := by exact_mod_cast hcard
  have hab0 : (0 : ℚ) ≤ (a : ℚ) + b := by positivity
  unfold dsum
  nlinarith

theorem dsum_frac_ge (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {a u : List α}
    (ha : a ∈ C.Root) (hf : FracPower a u) (hl : k * a.length ≤ u.length) :
    (u.length : ℚ) / a.length ≤ dsum C k u := by
  classical
  have hmax : C.MaxOcc [] u [] := by
    refine ⟨⟨a, ha, hf⟩, fun x y L₀ R₀ hL hR _ => ⟨?_, ?_⟩⟩
    · exact (List.append_eq_nil_iff.mp hL.symm).2
    · exact (List.append_eq_nil_iff.mp hR.symm).1
  have hbig : Big C k u := ⟨a, ha, hf, hl⟩
  have hmem : (([] : List α), u, ([] : List α)) ∈ occs C k u :=
    mem_occs.mpr ⟨by simp, hmax, hbig⟩
  have hτl : (C.τ + 1) * a.length ≤ u.length := big_heavy hC hk ha hl
  have hm : meas C u = u.length / a.length := meas_eq hC ha hf hτl
  have h := Finset.single_le_sum (f := fun t : List α × List α × List α => meas C t.2.1)
    (fun t _ => meas_nonneg t.2.1) hmem
  unfold dsum
  simp only at h
  rw [hm] at h
  exact h

end Two

theorem invRev_infix' {x y : Wd m} (h : x <:+: y) :
    FreeGroup.invRev x <:+: FreeGroup.invRev y := by
  obtain ⟨s, t, hst⟩ := h
  refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
  rw [← hst, FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]

theorem short_invRev (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms) {k : ℕ}
    {X : Wd m} (h : S47.Short (T.ctxS (i + 1) τ) k X) :
    S47.Short (T.ctxS (i + 1) τ) k (FreeGroup.invRev X) := by
  intro c hc x hx hf
  have e : winv (T.ctxS (i + 1) τ).inv c = FreeGroup.invRev c := TowerGlue.winv_linv c
  have hc' : FreeGroup.invRev c ∈ (T.ctxS (i + 1) τ).Root := by
    have := hC.root_inv c hc
    rw [e] at this
    exact this
  obtain ⟨N, hN⟩ := hf
  have h1 : FreeGroup.invRev x <:+: X := by
    have := invRev_infix' hx
    rwa [FreeGroup.invRev_invRev] at this
  have h2 : FracPower (FreeGroup.invRev c) (FreeGroup.invRev x) :=
    ⟨N, by have := invRev_infix' hN; rwa [invRev_flatten_replicate] at this⟩
  have := h _ hc' _ h1 h2
  simpa only [FreeGroup.invRev_length] using this

theorem short_of_lt {α : Type*} {C : RankCtx α} (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root)
    (hf : FracPower c w) (hl : w.length < C.τ * c.length) : S47.Short C (C.τ + 1) w := by
  intro c' hc' x hx hf'
  by_contra hcon
  push Not at hcon
  have e := hC.root_length_eq hc' hc hf' (S47.frac_sub hf hx) hcon
  have := hx.length_le
  rw [e] at hl
  have e2 : (C.τ + 1) * c'.length = C.τ * c'.length + c'.length := by ring
  omega

theorem cancel_common' {X₀ Y₀ W A' G₁ Z G₂ B' : Wd m}
    (hX : X₀ ++ FreeGroup.invRev W = A' ++ G₁ ++ Z)
    (hY : W ++ Y₀ = FreeGroup.invRev Z ++ G₂ ++ B')
    (hred : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      (A' ++ G₁) ++ (G₂ ++ B')) :
    A' ++ G₁ <+: X₀ ∧ G₂ ++ B' <:+ Y₀ := by
  have hmk : FreeGroup.mk ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.mk (X₀ ++ Y₀) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hr : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.reduce (X₀ ++ Y₀) := by
    rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk]
  have hle : (FreeGroup.reduce (X₀ ++ Y₀)).length ≤ (X₀ ++ Y₀).length :=
    (FreeGroup.Red.sublist FreeGroup.reduce.red).length_le
  rw [hr] at hred
  have l1 := congrArg List.length hred
  have l2 := congrArg List.length hX
  have l3 := congrArg List.length hY
  simp only [List.length_append, FreeGroup.invRev_length] at l1 l2 l3 hle
  have hWZ : W.length ≤ Z.length := by omega
  have hs1 : FreeGroup.invRev W <:+ A' ++ G₁ ++ Z := by rw [← hX]; exact List.suffix_append _ _
  have hs2 : Z <:+ A' ++ G₁ ++ Z := List.suffix_append _ _
  have hs : FreeGroup.invRev W <:+ Z :=
    List.suffix_of_suffix_length_le hs1 hs2 (by rw [FreeGroup.invRev_length]; exact hWZ)
  obtain ⟨Z₀, hZ₀⟩ := hs
  constructor
  · refine ⟨Z₀, ?_⟩
    rw [← hZ₀, ← List.append_assoc] at hX
    exact (List.append_cancel_right hX).symm
  · refine ⟨FreeGroup.invRev Z₀, ?_⟩
    rw [← hZ₀, FreeGroup.invRev_append, FreeGroup.invRev_invRev] at hY
    simp only [List.append_assoc] at hY
    have := List.append_cancel_left hY
    exact this.symm

theorem can_sub_split (T : Tower m n τ 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    {A L U Rr : Wd m} (hA : A ∈ T.Can i) (he : A = L ++ U ++ Rr) {s : ℕ} (hs : τ ≤ s)
    (hU : S47.Short (T.ctxS (i + 1) τ) s U) :
    ∃ X₁ X₂ : Wd m, T.can i U = X₁ ++ X₂ ∧ S47.Short (T.ctxS (i + 1) τ) (τ + s) X₁ ∧
      S47.Short (T.ctxS (i + 1) τ) (τ + τ) X₂ := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS : T.SideFree i := T.sideFree_zero i h3
  have sh : ∀ {D : Wd m}, T.Free i D → S47.Short (T.ctxS (i + 1) τ) τ D :=
    fun hD => short_of_tfree T hC hD
  obtain ⟨P₁, D₁, D₃, triD, e1, e2⟩ := h12 i hi A (L ++ U) hA ⟨Rr, he.symm⟩
  obtain ⟨fD₁, -, fD₃⟩ := hS D₁ [] D₃ triD
  rcases List.append_eq_append_iff.mp e1 with ⟨U₁, hP, hU'⟩ | ⟨c', hL, hD⟩
  ·
    have hmem : L ++ (U₁ ++ D₃) ∈ T.Can i := by
      have := T.can_mem i hi (L ++ U)
      rw [e2, hP, List.append_assoc] at this
      exact this
    obtain ⟨E₂, E₃, S'', triE, f1, f2⟩ := T.ih12_suffix h7 h12 (i := i)
      (by rw [Nat.add_zero]; exact hi) hmem (List.suffix_append _ _)
    obtain ⟨-, -, fE₃⟩ := hS [] E₂ E₃ triE
    have hc : T.can i U = T.can i (U₁ ++ D₃) := by
      apply (T.cls_eq_iff hi).mp
      have ht := T.triAt_cls triD
      rw [T.cls_nil, mul_one] at ht
      rw [hU', T.cls_append, T.cls_append, ht]
    rcases List.append_eq_append_iff.mp f1 with ⟨a', -, hD₃⟩ | ⟨c', hU₁, hV⟩
    · refine ⟨E₃, S'', by rw [hc, f2], (sh fE₃).mono (by omega), ?_⟩
      exact ((sh fD₃).infix ⟨a', [], by rw [hD₃, List.append_nil]⟩).mono (by omega)
    · refine ⟨E₃ ++ c', D₃, by rw [hc, f2, hV, List.append_assoc], ?_,
        (sh fD₃).mono (by omega)⟩
      exact (sh fE₃).append (hU.infix ⟨E₂, D₁, by rw [hU', hU₁]⟩)
  ·
    obtain ⟨L₁, F₁, F₃, triF, g1, g2⟩ :=
      h12 i hi A L hA ⟨U ++ Rr, by rw [he, List.append_assoc]⟩
    obtain ⟨fF₁, -, fF₃⟩ := hS F₁ [] F₃ triF
    have hXm : FreeGroup.invRev (T.can i L) ∈ T.Can i :=
      T.invRev_mem_can h7 hi (T.can_mem i hi L)
    have hYm : T.can i (L ++ U) ∈ T.Can i := T.can_mem i hi _
    set d := T.dec i (FreeGroup.invRev (T.can i L)) (T.can i (L ++ U)) with hd
    obtain ⟨triG, hX', hY', hred, hcan⟩ := T.ih10 i hi _ _ hXm hYm
    obtain ⟨-, -, fG₃⟩ := hS _ _ _ triG
    have hc : T.can i U = T.can i (FreeGroup.invRev (T.can i L) ++ T.can i (L ++ U)) := by
      apply (T.cls_eq_iff hi).mp
      rw [T.cls_append, T.cls_invRev, T.cls_can hi, T.cls_can hi, T.cls_append]
      group
    have hL₁ : L₁ <+: L := ⟨F₁, g1.symm⟩
    have hP₁ : P₁ <+: L := ⟨c', hL.symm⟩
    rcases le_total L₁.length P₁.length with hl | hl
    · obtain ⟨Q, hQ⟩ := List.prefix_of_prefix_length_le hL₁ hP₁ hl
      have hF : F₁ = Q ++ c' := by
        have : L₁ ++ F₁ = L₁ ++ (Q ++ c') := by rw [← g1, hL, ← hQ, List.append_assoc]
        exact List.append_cancel_left this
      have sQ : S47.Short (T.ctxS (i + 1) τ) τ Q :=
        (sh fF₁).infix ⟨[], c', by rw [hF, List.nil_append]⟩
      have hXe : FreeGroup.invRev (T.can i L) = FreeGroup.invRev F₃ ++ FreeGroup.invRev L₁ := by
        rw [g2, FreeGroup.invRev_append]
      have hYe : T.can i (L ++ U) = L₁ ++ (Q ++ D₃) := by rw [e2, ← hQ, List.append_assoc]
      obtain ⟨h1, h2⟩ := cancel_common' (X₀ := FreeGroup.invRev F₃) (W := L₁) (Y₀ := Q ++ D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      refine ⟨d.A' ++ d.D₃, d.B', by rw [hc, hcan], ?_, ?_⟩
      · have sA : S47.Short (T.ctxS (i + 1) τ) τ d.A' :=
          (short_invRev T hC (sh fF₃)).infix ((List.prefix_append _ _).trans h1).isInfix
        exact (sA.append (sh fG₃)).mono (by omega)
      · exact (sQ.append (sh fD₃)).infix ((List.suffix_append _ _).trans h2).isInfix
    · obtain ⟨Q', hQ'⟩ := List.prefix_of_prefix_length_le hP₁ hL₁ hl
      have hc' : c' = Q' ++ F₁ := by
        have : P₁ ++ c' = P₁ ++ (Q' ++ F₁) := by rw [← hL, g1, ← hQ', List.append_assoc]
        exact List.append_cancel_left this
      have sQ' : S47.Short (T.ctxS (i + 1) τ) τ Q' :=
        (sh fD₁).infix ⟨[], F₁ ++ U, by rw [hD, hc']; simp⟩
      have hXe : FreeGroup.invRev (T.can i L) =
          (FreeGroup.invRev F₃ ++ FreeGroup.invRev Q') ++ FreeGroup.invRev P₁ := by
        rw [g2, ← hQ', FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]
      have hYe : T.can i (L ++ U) = P₁ ++ D₃ := e2
      obtain ⟨h1, h2⟩ := cancel_common' (X₀ := FreeGroup.invRev F₃ ++ FreeGroup.invRev Q')
        (W := P₁) (Y₀ := D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      refine ⟨d.A', d.D₃ ++ d.B', by rw [hc, hcan, List.append_assoc], ?_, ?_⟩
      · have s2 : S47.Short (T.ctxS (i + 1) τ) (τ + τ)
            (FreeGroup.invRev F₃ ++ FreeGroup.invRev Q') :=
          (short_invRev T hC (sh fF₃)).append (short_invRev T hC sQ')
        exact (s2.infix ((List.prefix_append _ _).trans h1).isInfix).mono (by omega)
      · exact (sh fG₃).append ((sh fD₃).infix ((List.suffix_append _ _).trans h2).isInfix)

theorem gapCase1_low (T : Tower m n τ 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hUpper : IH13At T i) (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hτ : 3 ≤ τ) (hn : 36 * τ + 17 ≤ n) {A : Wd m} {k : ℕ} {a u Rw : Wd m}
    (hA : A ∈ T.Cycl i) (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1))
    (L : Long725 T i A k a u Rw) (hsh : A.rotate k = u ++ Rw)
    (hnb : ¬ Bounded T (i + 1) (8 * τ) Rw) (hlo : n * a.length < u.length + τ * a.length)
    (hhi : u.length < n * a.length) :
    ∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dPrime T i A' + ((n : ℚ) - 36 * τ - 16) ≤ dPrime T i A := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS : T.SideFree i := T.sideFree_zero i h3
  have hk := hk_beta (τ := τ) (T.ctxS (i + 1) τ).τ rfl
  have hk2 := hk2_beta (τ := τ) (T.ctxS (i + 1) τ).τ rfl
  have hτ' : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
  have hal : 0 < a.length := (hC.root_primitive a L.root).length_pos
  have hτn : τ ≤ n := by omega
  have h2a : 2 * τ * a.length ≤ n * a.length := Nat.mul_le_mul_right _ (by omega)
  have e2a : 2 * τ * a.length = 2 * (τ * a.length) := by ring
  obtain ⟨r, hr⟩ := L.frac.letters
  obtain ⟨c, hcdef⟩ : ∃ c, c = a.rotate r := ⟨_, rfl⟩
  have hcl : c.length = a.length := by rw [hcdef, List.length_rotate]
  have hc : c ∈ Rt T (i + 1) := by rw [hcdef]; exact hC.root_rotate a L.root r
  have hupre : u <+: (List.replicate u.length c).flatten := by
    rw [hcdef]
    exact prefix_pow_of_letters (by rw [List.length_rotate]; exact hal)
      (fun j hj => by rw [hr j hj, pw_rotate hal])
  have hu1 : u <+: (List.replicate (u.length + n) c).flatten :=
    hupre.trans (TowerFull.pow_prefix_le (by omega))
  have hcn1 : (List.replicate n c).flatten <+: (List.replicate (u.length + n) c).flatten :=
    TowerFull.pow_prefix_le (by omega)
  obtain ⟨w, hw⟩ : u <+: (List.replicate n c).flatten :=
    List.prefix_of_prefix_length_le hu1 hcn1 (by rw [length_flatten_replicate, hcl]; omega)
  have hwl : w.length + u.length = n * a.length := by
    have := congrArg List.length hw
    rw [List.length_append, length_flatten_replicate, hcl] at this
    omega
  have hwτ : w.length < τ * c.length := by rw [hcl]; omega
  have hfw : FracPower c w := ⟨n, ⟨u, [], by rw [List.append_nil, hw]⟩⟩
  have hsplit : (List.replicate n c).flatten =
      (List.replicate (n - τ) c).flatten ++ (List.replicate τ c).flatten := by
    rw [← flatten_replicate_add, Nat.sub_add_cancel hτn]
  have hwsuf : w <:+ (List.replicate τ c).flatten :=
    List.suffix_of_suffix_length_le ⟨u, hw⟩ ⟨_, hsplit.symm⟩
      (by rw [length_flatten_replicate]; omega)
  have hτu : (List.replicate τ c).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτn) ⟨w, hw⟩
      (by rw [length_flatten_replicate, hcl]; omega)
  have hwu : w <:+: u := hwsuf.isInfix.trans hτu.isInfix
  obtain ⟨Lw, Rw₀, hwit⟩ := cycl_witness T hA
  obtain ⟨P, Q, hW⟩ : ∃ P Q : Wd m, P ++ A.rotate k ++ Q ∈ T.Can i := by
    have h2 : (List.replicate 2 A).flatten <:+: (List.replicate τ A).flatten :=
      (TowerFull.pow_prefix_le (by omega)).isInfix
    rw [S41.pow_two] at h2
    obtain ⟨s, t, hst⟩ := ((rotate_infix_sq A k).trans h2).trans
      (⟨Lw, Rw₀, rfl⟩ : (List.replicate τ A).flatten <:+: Lw ++ (List.replicate τ A).flatten ++ Rw₀)
    exact ⟨s, t, by rw [hst]; exact hwit⟩
  have hwW : w <:+: P ++ A.rotate k ++ Q :=
    hwu.trans ⟨P, Rw ++ Q, by rw [hsh]; simp only [List.append_assoc]⟩
  have hWinv : FreeGroup.invRev (P ++ A.rotate k ++ Q) ∈ T.Can i := T.invRev_mem_can h7 hi hW
  obtain ⟨L', R', hLR⟩ := invRev_infix' hwW
  have sv : S47.Short (T.ctxS (i + 1) τ) (τ + 1) (FreeGroup.invRev w) :=
    short_invRev T hC (short_of_lt hC hc hfw hwτ)
  obtain ⟨X₁, X₂, hX, sX₁, sX₂⟩ := can_sub_split T h7 h12 hi1 hC hWinv hLR.symm
    (by omega) sv
  have hWR : (P ++ u) ++ Rw ++ Q ∈ T.Can i := by
    rw [hsh] at hW; simpa only [List.append_assoc] using hW
  have hY2 : ¬ S47.Short (T.ctxS (i + 1) τ) (2 * τ) Rw := by
    intro hs
    apply hnb
    intro c' w' hc' hf' hin
    have h1 := hs c' hc' w' hin hf'
    have h2 : 2 * τ * c'.length ≤ 8 * τ * c'.length := Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1.le h2
  have hG := dArt_can_sub T h7 h12 hi1 hC hWR hY2
  set v := FreeGroup.invRev w with hvdef
  set d := T.dec i (T.can i v) (T.can i Rw) with hd
  obtain ⟨tri, eA, eB, -, ec⟩ := T.ih10 i hi _ _ (T.can_mem i hi v) (T.can_mem i hi Rw)
  obtain ⟨-, -, fD₃⟩ := hS _ _ _ tri
  have sD₃ : S47.Short (T.ctxS (i + 1) τ) τ d.D₃ := short_of_tfree T hC fD₃
  have hcY : T.can i (v ++ Rw) = d.A' ++ d.D₃ ++ d.B' := by
    rw [← ec]
    apply (T.cls_eq_iff hi).mp
    rw [T.cls_append, T.cls_append, T.cls_can hi, T.cls_can hi]
  have hApre : d.A' <+: X₁ ++ X₂ := by
    rw [← hX]
    exact ⟨d.D₁ ++ d.X, by rw [eA, List.append_assoc]⟩
  obtain ⟨Pp, Qq, hPQ, sPp, sQq⟩ : ∃ Pp Qq : Wd m, d.A' ++ d.D₃ = Pp ++ Qq ∧
      S47.Short (T.ctxS (i + 1) τ) (2 * τ + 1) Pp ∧
      S47.Short (T.ctxS (i + 1) τ) (3 * τ) Qq := by
    rcases le_total d.A'.length X₁.length with hl | hl
    · have h1 : d.A' <+: X₁ := List.prefix_of_prefix_length_le hApre (List.prefix_append _ _) hl
      exact ⟨d.A', d.D₃, rfl, (sX₁.infix h1.isInfix).mono (by omega), sD₃.mono (by omega)⟩
    · obtain ⟨y, hy⟩ := List.prefix_of_prefix_length_le (List.prefix_append X₁ X₂) hApre hl
      have hyX : y <+: X₂ := by
        have h1 : X₁ ++ y <+: X₁ ++ X₂ := by rw [hy]; exact hApre
        exact (List.prefix_append_right_inj X₁).mp h1
      exact ⟨X₁, y ++ d.D₃, by rw [← hy, List.append_assoc], sX₁.mono (by omega),
        ((sX₂.infix hyX.isInfix).append sD₃).mono (by omega)⟩
  have hAD := dsum_two_short hC (kk := 3 * τ + 2) (a := 2 * τ + 1) (b := 3 * τ)
    (by omega) (by omega) (by show 2 * τ + 1 + τ + 1 ≤ 3 * τ + 2; omega) sPp sQq
  rw [← hPQ] at hAD
  have hcut := dsum_cut hC hk (d.A' ++ d.D₃) d.B'
  have hex := sum_ex_gen hC hk hk2 (d.A' ++ d.D₃) d.B'
  rw [List.append_nil] at hcut hex
  have hBZ : S47.dsum (T.ctxS (i + 1) τ) ((3 * τ + 2 : ℕ) : ℚ) d.B' ≤
      S47.dsum (T.ctxS (i + 1) τ) ((3 * τ + 2 : ℕ) : ℚ) (T.can i Rw) :=
    dsum_infix hC hk ⟨FreeGroup.invRev d.X ++ d.D₂, [], by rw [List.append_nil]; exact eB.symm⟩
  have hdY : dArt T i (T.can i (v ++ Rw)) ≤ dArt T i Rw + (21 * τ + 13) := by
    unfold dArt at hG ⊢
    rw [hcY]
    rw [hτ'] at hex
    push_cast at hAD hcut hex hBZ hG ⊢
    linarith
  have hb : ∀ M : ℕ, 1 ≤ M → dArt T i (T.can i (List.replicate M (v ++ Rw)).flatten) ≤
      M * (dArt T i Rw + (33 * τ + 22)) := by
    intro M hM
    have h1 := dArt_can_pow T hi1 hC (v ++ Rw) M hM
    have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg _
    have h2 : (M : ℚ) * (dArt T i (T.can i (v ++ Rw)) + (12 * τ + 9)) ≤
        M * (dArt T i Rw + (33 * τ + 22)) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0
    linarith
  have hconjY : Conj (relN T.Rel (i + 1)) A (v ++ Rw) :=
    conj_of_cl1_rotate T k (by
      rw [hsh, cl1_append, cl1_append, cl1_compl T ⟨w, hw, (TowerGlue.winv_linv w).symm⟩ hc])
  have hYn : FreeGroup.mk (v ++ Rw) ^ n ∉ relN T.Rel i := fun h =>
    hAn (conj_pow_mem hconjY (T.N_mono (Nat.le_succ i) h))
  obtain ⟨At, hrotC, hcAt, hdAt⟩ := ih13_bound T hi1 hC hUpper hYn hb
  have hul : (3 * τ + 2) * a.length ≤ u.length := by
    have : (3 * τ + 2) * a.length ≤ n * a.length - τ * a.length := by
      have e : (3 * τ + 2) * a.length + τ * a.length ≤ n * a.length := by
        have := Nat.mul_le_mul_right a.length (show 4 * τ + 2 ≤ n by omega)
        have e3 : (4 * τ + 2) * a.length = (3 * τ + 2) * a.length + τ * a.length := by ring
        omega
      omega
    omega
  have hdu := dsum_frac_ge hC hk L.root L.frac (by exact_mod_cast hul)
  have hglue := dsum_glue hC hk u Rw
  have hrot := dArt_rotate_le T i A k
  rw [hsh] at hrot
  have hΛ : (n : ℚ) - 3 * τ + 6 ≤ (u.length : ℚ) / a.length := by
    have haq : (0 : ℚ) < a.length := by exact_mod_cast hal
    rw [le_div_iff₀ haq]
    have h1 : ((n * a.length : ℕ) : ℚ) < ((u.length + τ * a.length : ℕ) : ℚ) := by
      exact_mod_cast hlo
    have hτq : (3 : ℚ) ≤ τ := by exact_mod_cast hτ
    push_cast at h1
    nlinarith
  refine ⟨At, by simpa using hrotC 0,
    conj_trans hconjY (conj_mono (T.N_mono (Nat.le_succ i)) hcAt), ?_⟩
  unfold dArt at hrot
  unfold dArt at hdAt
  linarith

end S72e

end BurnsideOdd
