import BurnsideOdd.Section72c
import BurnsideOdd.Section47c
import Mathlib.Data.Rat.Floor

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

noncomputable def dArt (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) : ℚ :=
  S47.dsum (T.ctxS (i + 1) τ) ((3 * τ + 2 : ℕ) : ℚ) X

noncomputable def dPrime (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) : ℚ :=
  (Finset.range (X.length + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun j => dArt T i (X.rotate j))

theorem dArt_nonneg (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) : 0 ≤ dArt T i X :=
  S47.dsum_nonneg _ _

theorem dArt_le_dPrime (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) : dArt T i X ≤ dPrime T i X := by
  have h := Finset.le_sup' (fun j => dArt T i (X.rotate j)) (Finset.mem_range.mpr
    (Nat.succ_pos X.length))
  simp only [List.rotate_zero] at h
  exact h

theorem dPrime_nonneg (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) : 0 ≤ dPrime T i X :=
  le_trans (dArt_nonneg T i X) (dArt_le_dPrime T i X)

structure Long725 (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) (k : ℕ) (a u Rw : Wd m) :
    Prop where
  root : a ∈ Rt T (i + 1)
  frac : FracPower a u
  long : (mu n τ - τ) * a.length < u.length
  maxl : ∀ (K : ℕ) (a' u' : Wd m), a' ∈ Rt T (i + 1) → FracPower a' u' →
    u' <:+: (List.replicate K A).flatten → (mu n τ - τ) * a'.length < u'.length →
    u'.length ≤ u.length
  occ : ∃ K : ℕ, u <:+: (List.replicate K A).flatten
  shape : A.rotate k = u ++ Rw ∨ (Rw = [] ∧ A.length < u.length ∧ A.rotate k <+: u)

def cl1 (T : Tower m n τ δ R) (i : ℕ) (w : Wd m) : FreeGroup (Fin m) ⧸ T.N (i + 1) :=
  QuotientGroup.mk' (T.N (i + 1)) (FreeGroup.mk w)

theorem cl1_append (T : Tower m n τ δ R) (i : ℕ) (x y : Wd m) :
    cl1 T i (x ++ y) = cl1 T i x * cl1 T i y := by
  unfold cl1
  rw [← FreeGroup.mul_mk, map_mul]

theorem cl1_invRev (T : Tower m n τ δ R) (i : ℕ) (x : Wd m) :
    cl1 T i (FreeGroup.invRev x) = (cl1 T i x)⁻¹ := by
  unfold cl1
  rw [← FreeGroup.inv_mk, map_inv]

theorem cl1_of_cls (T : Tower m n τ δ R) {i : ℕ} {x y : Wd m} (h : T.cls i x = T.cls i y) :
    cl1 T i x = cl1 T i y :=
  QuotientGroup.eq.mpr (T.N_mono (Nat.le_succ i) (QuotientGroup.eq.mp h))

theorem cl1_root_pow (T : Tower m n τ δ R) {i : ℕ} {a : Wd m} (ha : a ∈ Rt T (i + 1)) :
    cl1 T i (List.replicate n a).flatten = 1 :=
  (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i + 1, le_refl _, ha⟩))

theorem rotate_infix_sq {α : Type*} (A : List α) (k : ℕ) : A.rotate k <:+: A ++ A := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨A.take (k % A.length), A.drop (k % A.length), ?_⟩
  have e := List.take_append_drop (k % A.length) A
  calc A.take (k % A.length) ++ (A.drop (k % A.length) ++ A.take (k % A.length)) ++
        A.drop (k % A.length)
      = (A.take (k % A.length) ++ A.drop (k % A.length)) ++
          (A.take (k % A.length) ++ A.drop (k % A.length)) := by simp only [List.append_assoc]
    _ = A ++ A := by rw [e]

theorem conj_of_cl1_rotate (T : Tower m n τ δ R) {i : ℕ} {A B : Wd m} (k : ℕ)
    (h : cl1 T i B = cl1 T i (A.rotate k)) : Conj (relN T.Rel (i + 1)) A B := by
  obtain ⟨t, d, hA, hrot⟩ : ∃ t d : Wd m, A = t ++ d ∧ A.rotate k = d ++ t := by
    refine ⟨A.take (k % A.length), A.drop (k % A.length), (List.take_append_drop _ _).symm, ?_⟩
    rw [List.rotate_eq_drop_append_take_mod]
  refine conj_of_quot (N := T.N (i + 1)) (FreeGroup.mk t)⁻¹ ?_
  have e1 : QuotientGroup.mk' (T.N (i + 1)) (FreeGroup.mk B) = cl1 T i B := rfl
  rw [e1, h, hrot, cl1_append, hA, ← FreeGroup.mul_mk, map_inv, map_mul, inv_inv]
  unfold cl1
  group

theorem long_lt (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms) {A a u : Wd m}
    {K : ℕ} (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (ha : a ∈ Rt T (i + 1))
    (hu : FracPower a u) (hin : u <:+: (List.replicate K A).flatten) :
    u.length < A.length + a.length := by
  by_contra hc
  obtain ⟨c, s, hcs⟩ := S72.fw_power (hC.root_primitive a ha) (ne_nil_of_pow_not_mem hAn) hu hin
    (by omega)
  apply hAn
  rw [hcs]
  exact pow_mem_of_root (le_refl _) (hC.root_rotate a ha c)

section Core

variable {α : Type*} {C : RankCtx α}

theorem type2_core' (hC : C.Axioms) {κ : ℚ} {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hhi : u.length < C.n * a.length)
    (hτu : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    (key : (v'.length : ℚ) + 2 * (C.S * a.length) ≤ κ * a.length)
    {X Z : List α} {kX kZ : ℚ} (hX : X <:+ L' ++ D₃) (hZ : Z <+: E₃ ++ R')
    (bX : S47.Bounded C kX X) (bZ : S47.Bounded C kZ Z) :
    S47.Bounded C (max κ (max (kX + C.τ + 1) (kZ + C.τ + 1))) (X ++ v' ++ Z) := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hv'f : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  set M := max κ (max (kX + C.τ + 1) (kZ + C.τ + 1)) with hM
  have m1 : κ ≤ M := le_max_left _ _
  have m2 : kX + C.τ + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have m3 : kZ + C.τ + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hlenA : ∀ c ∈ C.Root, ∀ y, FracPower c y → y <:+: v' → (C.τ + 1) * c.length ≤ y.length →
      c.length = a.length := by
    intro c hc y hyc hyv hl
    have := hC.root_length_eq hc hb hyc (S47.frac_sub hv'f hyv) hl
    rw [hbl] at this
    exact this.symm
  intro c hc x hx hf
  have hcl := S47.root_pos hC hc
  have c0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have cS : (0 : ℚ) ≤ C.S * c.length := by positivity
  have viaK : ∀ (k : ℕ), c.length = a.length → k ≤ v'.length + 2 * (C.S * a.length) →
      (k : ℚ) ≤ M * c.length := by
    intro k hca hk
    have h1 : (k : ℚ) ≤ v'.length + 2 * (C.S * a.length) := by exact_mod_cast hk
    have h2 := S47.cast_mul_le m1 c.length
    rw [hca] at h2
    rw [hca]
    linarith
  rcases S47.infix3_cases hx with h | h | h | ⟨x₁, x₂, rfl, h1, h2⟩ | ⟨x₂, x₃, rfl, h2, h3⟩ |
      ⟨x₁, x₃, rfl, h1, h3⟩
  · have := bX c hc x h hf
    have := S47.cast_mul_le (le_trans (by linarith) m2 : kX ≤ M) c.length
    linarith
  · by_cases hl : (C.τ + 1) * c.length ≤ x.length
    · exact viaK _ (hlenA c hc x hf h hl) (by have := h.length_le; omega)
    · have h1 : (x.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x.length < (C.τ + 1) * c.length)
      have := S47.cast_mul_le m2 c.length
      have h0 := bX c hc [] List.nil_infix ⟨0, List.nil_infix⟩
      simp only [List.length_nil, Nat.cast_zero] at h0
      linarith
  · have := bZ c hc x h hf
    have := S47.cast_mul_le (le_trans (by linarith) m3 : kZ ≤ M) c.length
    linarith
  · have hf2 : FracPower c x₂ := S47.frac_sub hf ⟨x₁, [], by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have hca := hlenA c hc x₂ hf2 h2.isInfix hl
      obtain ⟨y, hy⟩ := h2
      have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      have hg := S47.frac_glue (d := winv C.inv a) hcl (by rw [hca, hbl]) hf
        (by rw [hy]; exact hv'f) (by omega)
      have hfr : C.IsFrac (x₁ ++ v') := ⟨c, hc, by rw [← hy, ← List.append_assoc]; exact hg⟩
      have hs := hC.no_swallow ha hA hmax hv hτu hhi T hv' (h1.trans hX) hfr
      have := congrArg List.length hy
      rw [List.length_append] at this
      exact viaK _ hca (by rw [List.length_append]; omega)
    · have h1' : (x₂.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x₂.length < (C.τ + 1) * c.length)
      have b1 := bX c hc x₁ h1.isInfix (S47.frac_sub hf ⟨[], x₂, by simp⟩)
      have := S47.cast_mul_le m2 c.length
      rw [List.length_append, Nat.cast_add]
      linarith
  · have hf2 : FracPower c x₂ := S47.frac_sub hf ⟨[], x₃, by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have hca := hlenA c hc x₂ hf2 h2.isInfix hl
      obtain ⟨p, hp⟩ := h2
      have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      have hg := S47.frac_glue (c := winv C.inv a) (d := c) (x₁ := p) (x₂ := x₂) (y := x₃)
        (by rw [hbl]; exact (S47.root_pos hC ha)) (by rw [hca, hbl]) (by rw [hp]; exact hv'f) hf
        (by rw [hbl, ← hca]; omega)
      have hfr : C.IsFrac (v' ++ x₃) := ⟨winv C.inv a, hb, by rw [← hp]; exact hg⟩
      have hs := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' (h3.trans hZ) hfr
      have := congrArg List.length hp
      rw [List.length_append] at this
      exact viaK _ hca (by rw [List.length_append]; omega)
    · have h1' : (x₂.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x₂.length < (C.τ + 1) * c.length)
      have b1 := bZ c hc x₃ h3.isInfix (S47.frac_sub hf ⟨x₂, [], by simp⟩)
      have := S47.cast_mul_le m3 c.length
      rw [List.length_append, Nat.cast_add]
      linarith
  · have hfv : FracPower c v' := S47.frac_sub hf ⟨x₁, x₃, rfl⟩
    have hl : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by rw [hbl]; exact hv'
    have hca : c.length = a.length := by
      have := hC.root_length_eq hb hc hv'f hfv hl
      rw [hbl] at this
      exact this
    have hfr1 : C.IsFrac (x₁ ++ v') := ⟨c, hc, S47.frac_sub hf ⟨[], x₃, rfl⟩⟩
    have hfr2 : C.IsFrac (v' ++ x₃) := ⟨c, hc, S47.frac_sub hf ⟨x₁, [], by simp⟩⟩
    have hs1 := hC.no_swallow ha hA hmax hv hτu hhi T hv' (h1.trans hX) hfr1
    have hs2 := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' (h3.trans hZ) hfr2
    exact viaK _ hca (by simp only [List.length_append]; omega)

end Core

section TowerCore

theorem short_of_tfree (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {D : Wd m} (hD : T.Free i D) : S47.Short (T.ctxS (i + 1) τ) τ D :=
  (S47.free_iff_short hC τ D).mp (fun c hc => hD c hc)

theorem short_of_bounded (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {κ : ℕ} {X : Wd m} (h : S72c.Bounded T (i + 1) κ X) :
    S47.Short (T.ctxS (i + 1) τ) (κ + 1) X := by
  intro c hc x hx hf
  have h1 := h c x hc hf hx
  have h2 := S47.root_pos hC hc
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem bounded_of_short (T : Tower m n τ δ R) {i : ℕ} {k κ : ℕ} {X : Wd m}
    (h : S47.Short (T.ctxS (i + 1) τ) k X) (hk : k ≤ κ) : S72c.Bounded T (i + 1) κ X := by
  intro a u ha hu hin
  have h1 := h a ha u hin hu
  have h2 : k * a.length ≤ κ * a.length := Nat.mul_le_mul_right _ hk
  omega

theorem bounded_of_S47 (T : Tower m n τ δ R) {i : ℕ} {M : ℚ} {κ : ℕ} {X : Wd m}
    (h : S47.Bounded (T.ctxS (i + 1) τ) M X) (hk : M ≤ κ) : S72c.Bounded T (i + 1) κ X := by
  intro a u ha hu hin
  have h1 := h a ha u hin hu
  have h2 := S47.cast_mul_le hk a.length
  have h3 : (u.length : ℚ) ≤ (κ * a.length : ℕ) := by push_cast; linarith
  exact_mod_cast h3

theorem cl1_compl (T : Tower m n τ δ R) {i : ℕ} {c u v : Wd m}
    (hv : (T.ctxS (i + 1) τ).IsCompl c u v) (hc : c ∈ Rt T (i + 1)) :
    cl1 T i v = cl1 T i u := by
  obtain ⟨w, hw, hvw⟩ := hv
  have hv' : v = FreeGroup.invRev w := hvw.trans (TowerGlue.winv_linv w)
  have h1 : cl1 T i u * cl1 T i w = 1 := by
    rw [← cl1_append]
    have hw' : u ++ w = (List.replicate n c).flatten := hw
    rw [hw']
    exact cl1_root_pow T hc
  rw [hv', cl1_invRev, inv_eq_of_mul_eq_one_left h1]

end TowerCore

theorem maxR_of_long (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {A : Wd m} {k : ℕ} {a u Rw : Wd m} (L : Long725 T i A k a u Rw)
    (hsh : A.rotate k = u ++ Rw) (hμ : τ + 1 ≤ mu n τ - τ) :
    ∀ x : Wd m, x <+: Rw → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (u ++ x) := by
  rintro x ⟨t, ht⟩ hx ⟨c, hc, hf⟩
  have hl : (τ + 1) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ hμ) L.long.le
  have hca : c.length = a.length :=
    hC.root_length_eq L.root hc L.frac (S47.frac_sub hf ⟨[], x, by simp⟩) hl
  have hin : u ++ x <:+: (List.replicate 2 A).flatten := by
    rw [S41.pow_two]
    refine List.IsInfix.trans ?_ (rotate_infix_sq A k)
    rw [hsh]
    exact ⟨[], t, by rw [← ht]; simp⟩
  have h1 := L.maxl 2 c (u ++ x) hc hf hin (by
    rw [hca, List.length_append]; have := L.long; omega)
  rw [List.length_append] at h1
  exact hx (List.eq_nil_of_length_eq_zero (by omega))

end S72e

end BurnsideOdd
