import BurnsideOdd.Section72

namespace BurnsideOdd

namespace S72c

open S72

variable {m n τ δ : ℕ} {R : ℕ∞}

def Conj (N : Subgroup (FreeGroup (Fin m))) (A B : Wd m) : Prop :=
  ∃ g : FreeGroup (Fin m), g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk B)⁻¹ ∈ N

def IH13At (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN T.Rel i →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → T.can i (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN T.Rel i

def mu (n τ : ℕ) : ℕ := n - (8 * τ + 3)

def Bounded (T : Tower m n τ δ R) (r κ : ℕ) (w : Wd m) : Prop :=
  ∀ a u : Wd m, a ∈ Rt T r → FracPower a u → u <:+: w → u.length ≤ κ * a.length

def SCanAt (T : Tower m n τ δ R) (κ i : ℕ) : Set (Wd m) :=
  {A | A ∈ T.Can i ∧ Bounded T (i + 1) κ A}

instance relN_normal (Rel : ℕ → Set (Wd m)) (i : ℕ) : (relN Rel i).Normal := by
  unfold relN; infer_instance

section Conjugacy

variable {N : Subgroup (FreeGroup (Fin m))} [hN : N.Normal]

theorem conj_trans {A B C : Wd m} (h₁ : Conj N A B) (h₂ : Conj N B C) : Conj N A C := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨h, hh⟩ := h₂
  refine ⟨h * g, ?_⟩
  have e : h * g * FreeGroup.mk A * (h * g)⁻¹ * (FreeGroup.mk C)⁻¹ =
      (h * (g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk B)⁻¹) * h⁻¹) *
        (h * FreeGroup.mk B * h⁻¹ * (FreeGroup.mk C)⁻¹) := by group
  rw [e]
  exact mul_mem (hN.conj_mem _ hg _) hh

omit hN in
theorem conj_mono {N' : Subgroup (FreeGroup (Fin m))} (hle : N ≤ N') {A B : Wd m}
    (h : Conj N A B) : Conj N' A B := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, hle hg⟩

theorem conj_quot {A B : Wd m} (h : Conj N A B) :
    ∃ g : FreeGroup (Fin m), QuotientGroup.mk' N (FreeGroup.mk B) =
      QuotientGroup.mk' N g * QuotientGroup.mk' N (FreeGroup.mk A) *
        (QuotientGroup.mk' N g)⁻¹ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  have h1 : QuotientGroup.mk' N (g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk B)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hg
  rw [map_mul, map_inv, map_mul, map_mul, map_inv] at h1
  exact (mul_inv_eq_one.mp h1).symm

theorem conj_of_quot {A B : Wd m} (g : FreeGroup (Fin m))
    (h : QuotientGroup.mk' N (FreeGroup.mk B) =
      QuotientGroup.mk' N g * QuotientGroup.mk' N (FreeGroup.mk A) *
        (QuotientGroup.mk' N g)⁻¹) : Conj N A B := by
  refine ⟨g, (QuotientGroup.eq_one_iff _).mp ?_⟩
  show QuotientGroup.mk' N (g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk B)⁻¹) = 1
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, ← h, mul_inv_cancel]

theorem conj_pow_mem {A B : Wd m} (h : Conj N A B) {k : ℕ}
    (hB : FreeGroup.mk B ^ k ∈ N) : FreeGroup.mk A ^ k ∈ N := by
  obtain ⟨g, hg⟩ := conj_quot h
  have h2 : QuotientGroup.mk' N (FreeGroup.mk B ^ k) = 1 := (QuotientGroup.eq_one_iff _).mpr hB
  rw [map_pow, hg, conj_pow, conj_eq_one_iff, ← map_pow] at h2
  exact (QuotientGroup.eq_one_iff _).mp h2

theorem conj_pow' {C Y : Wd m} (h : Conj N C Y) (k : ℕ) :
    Conj N (List.replicate k C).flatten (List.replicate k Y).flatten := by
  obtain ⟨g, hg⟩ := conj_quot h
  refine conj_of_quot g ?_
  rw [mk_pow_flatten, mk_pow_flatten, map_pow, map_pow, hg, conj_pow]

omit hN in
theorem conj_conj_decomp (X W : Wd m) : Conj N (X ++ W ++ FreeGroup.invRev X) W := by
  refine ⟨(FreeGroup.mk X)⁻¹, ?_⟩
  have e : (FreeGroup.mk X)⁻¹ * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) *
      (FreeGroup.mk X)⁻¹⁻¹ * (FreeGroup.mk W)⁻¹ = 1 := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  rw [e]
  exact one_mem _

end Conjugacy

theorem ne_nil_of_pow_not_mem {Rel : ℕ → Set (Wd m)} {j : ℕ} {A : Wd m}
    (h : FreeGroup.mk A ^ n ∉ relN Rel j) : A ≠ [] := by
  rintro rfl
  apply h
  show (1 : FreeGroup (Fin m)) ^ n ∈ _
  rw [one_pow]
  exact one_mem _

theorem pow_mem_of_root {Rel : ℕ → Set (Wd m)} {j l k : ℕ} {ρ : Wd m} (hl : l ≤ j)
    (hρ : (List.replicate n ρ).flatten ∈ Rel l) :
    FreeGroup.mk (List.replicate k ρ).flatten ^ n ∈ relN Rel j := by
  rw [mk_pow_flatten, ← pow_mul, mul_comm, pow_mul, ← mk_pow_flatten]
  apply Subgroup.pow_mem
  exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨l, hl, hρ⟩)

theorem stab (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {j : ℕ} (hj : (j : ℕ∞) ≤ R) {ρ Lw Rw : Wd m} (hρ : Primitive ρ)
    (hρρ : FreeGroup.IsReduced (ρ ++ ρ))
    (hρrel : ∀ l, l ≤ j → (List.replicate n ρ).flatten ∉ T.Rel l)
    (hw : Lw ++ (List.replicate τ ρ).flatten ++ Rw ∈ T.Can j) (P Q : Wd m) :
    ∃ (N₂ : ℕ) (W₀ W₁ : Wd m), ∀ e,
      T.can j (P ++ (List.replicate (N₂ + e) ρ).flatten ++ Q) =
        W₀ ++ (List.replicate e ρ).flatten ++ W₁ := by
  classical
  have hρl : 0 < ρ.length := hρ.length_pos
  have hρfree : ∀ (D : Wd m) (κ : ℕ), FreeMod n T.Rel τ κ D → κ ≤ j →
      ¬ (List.replicate τ ρ).flatten <:+: D :=
    fun D κ hD hκ => hD.2 ρ hρ (fun l _ hl => hρrel l (by omega))
  have hfam : ∀ N, τ ≤ N → Lw ++ (List.replicate N ρ).flatten ++ Rw ∈ T.Can j :=
    fun N hN => h11 j hj ρ Lw Rw Lw Rw hρ hρρ hρrel hw hw N hN
  obtain ⟨Xr, Yr, -, -, -, -, hmid⟩ := T.cor_3_7 h7 h11 h12 j
    (by rw [Nat.add_zero]; exact hj) hρ hρρ (fun l hl => hρrel l (by omega))
  have hVN : ∀ N, 4 * τ ≤ N → T.can j (List.replicate N ρ).flatten =
      Yr ++ (List.replicate (N - 2 * τ) ρ).flatten ++ Xr := by
    intro N hN
    have hm : Lw ++ (List.replicate (2 * τ) ρ).flatten ++ [] ++
        (List.replicate (N - 2 * τ) ρ).flatten ++ Rw ∈ T.Can j := by
      rw [List.append_nil, List.append_assoc Lw, ← rp_add,
        Nat.add_sub_cancel' (by omega : 2 * τ ≤ N)]
      exact hfam N (by omega)
    have h := hmid Lw [] Rw (2 * τ) (N - 2 * τ) (le_refl _) (by omega) hm
    rw [List.append_nil, ← rp_add, Nat.add_sub_cancel' (by omega : 2 * τ ≤ N)] at h
    rw [h, List.append_nil, List.append_assoc Yr, ← rp_add,
      show 2 * τ - τ + (N - 2 * τ - τ) = N - 2 * τ by omega]
  obtain ⟨U, hU⟩ : ∃ U, U = T.can j P := ⟨_, rfl⟩
  have hUmem : U ∈ T.Can j := by rw [hU]; exact T.can_mem j hj _
  obtain ⟨p, hp⟩ : ∃ p, p = U.length := ⟨_, rfl⟩
  have hρp : p ≤ (List.replicate p ρ).flatten.length := by
    rw [length_flatten_replicate]; exact Nat.le_mul_of_pos_right _ hρl
  have hV0 : T.can j (List.replicate (p + 5 * τ) ρ).flatten =
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [hVN _ (by omega), show p + 5 * τ - 2 * τ = p + 3 * τ by omega]
  have hV0mem : Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr ∈ T.Can j := by
    rw [← hV0]; exact T.can_mem j hj _
  obtain ⟨tri3, eU, eV, -, ecan⟩ := T.ih10 j hj U _ hUmem hV0mem
  obtain ⟨d, hd⟩ : ∃ d, d = T.dec j U (Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr) :=
    ⟨_, rfl⟩
  rw [← hd] at tri3 eU eV ecan
  have hXl : d.X.length ≤ p := by
    have := congrArg List.length eU
    simp only [List.length_append] at this
    omega
  have eV0 : Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr =
      (Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (2 * τ) ρ).flatten ++ Xr) := by
    rw [show p + 3 * τ = p + τ + 2 * τ by omega, rp_add, rp_add]
    simp only [List.append_assoc]
  have q2 : FreeGroup.invRev d.X ++ d.D₂ <+:
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [eV]; exact List.prefix_append _ _
  have q1 : (Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten <+:
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [eV0]; exact List.prefix_append _ _
  have hshort : (FreeGroup.invRev d.X ++ d.D₂).length <
      ((Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten).length := by
    by_contra hc
    obtain ⟨Q', hQ⟩ := List.prefix_of_prefix_length_le q1 q2 (by omega)
    have q3 : FreeGroup.invRev d.X <+: Yr ++ (List.replicate p ρ).flatten := by
      have r1 : FreeGroup.invRev d.X <+: Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
        rw [eV, List.append_assoc]; exact List.prefix_append _ _
      have r2 : Yr ++ (List.replicate p ρ).flatten <+:
          Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
        rw [eV0]
        exact ⟨(List.replicate τ ρ).flatten ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr),
          by simp only [List.append_assoc]⟩
      apply List.prefix_of_prefix_length_le r1 r2
      rw [FreeGroup.invRev_length, List.length_append]
      omega
    obtain ⟨H₂, hH₂⟩ := q3
    rw [← hH₂, List.append_assoc, List.append_assoc] at hQ
    have hQ' := List.append_cancel_left hQ
    apply hρfree d.D₂ (j + 0) tri3.2.1 (by omega)
    exact ⟨H₂, Q', by rw [← hQ', List.append_assoc]⟩
  obtain ⟨J, hJ⟩ := List.prefix_of_prefix_length_le q2 q1 (Nat.le_of_lt hshort)
  have hB' : d.B' = J ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr) := by
    have h5 : FreeGroup.invRev d.X ++ d.D₂ ++ d.B' =
        FreeGroup.invRev d.X ++ d.D₂ ++ (J ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr)) := by
      rw [← eV, eV0, ← hJ]; simp only [List.append_assoc]
    exact List.append_cancel_left h5
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = d.A' ++ d.D₃ ++ J := ⟨_, rfl⟩
  have hout : T.can j ((U ++ Yr ++ (List.replicate p ρ).flatten ++
      (List.replicate τ ρ).flatten) ++ (List.replicate τ ρ).flatten ++
      ((List.replicate τ ρ).flatten ++ Xr)) =
      W₀ ++ (List.replicate τ ρ).flatten ++ ((List.replicate τ ρ).flatten ++ Xr) := by
    have e7 : (U ++ Yr ++ (List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten) ++
        (List.replicate τ ρ).flatten ++ ((List.replicate τ ρ).flatten ++ Xr) =
        U ++ (Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr) := by
      rw [show p + 3 * τ = p + τ + τ + τ by omega, rp_add, rp_add, rp_add]
      simp only [List.append_assoc]
    rw [e7, ecan, hB', hW₀, show 2 * τ = τ + τ by omega, rp_add]
    simp only [List.append_assoc]
  have hR1 : ∀ e, T.can j (P ++ (List.replicate (p + 5 * τ + e) ρ).flatten) =
      W₀ ++ (List.replicate (2 * τ + e) ρ).flatten ++ Xr := by
    intro e
    have hmem' : (Yr ++ (List.replicate (p + τ) ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (τ + e) ρ).flatten ++ Xr) ∈ T.Can j := by
      have := T.can_mem j hj (List.replicate (p + 5 * τ + e) ρ).flatten
      rw [hVN _ (by omega), show p + 5 * τ + e - 2 * τ = p + τ + τ + (τ + e) by omega,
        rp_add ρ (p + τ + τ), rp_add ρ (p + τ)] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    have hb := Tower.can_block_right T h11 hj hρ hρρ hρrel hout hmem'
    rw [← T.can_append_can hj, ← hU, hVN _ (by omega),
      show p + 5 * τ + e - 2 * τ = p + τ + τ + (τ + e) by omega,
      rp_add ρ (p + τ + τ), rp_add ρ (p + τ), rp_add ρ p]
    have e8 : U ++ (Yr ++ ((List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten ++
        (List.replicate τ ρ).flatten ++ (List.replicate (τ + e) ρ).flatten) ++ Xr) =
        (U ++ Yr ++ (List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten) ++
          (List.replicate τ ρ).flatten ++ ((List.replicate (τ + e) ρ).flatten ++ Xr) := by
      simp only [List.append_assoc]
    rw [e8, hb, show 2 * τ + e = τ + (τ + e) by omega, rp_add ρ τ (τ + e)]
    simp only [List.append_assoc]
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = T.can j Q := ⟨_, rfl⟩
  have hS₂mem : S₂ ∈ T.Can j := by rw [hS₂]; exact T.can_mem j hj _
  obtain ⟨p', hp'⟩ : ∃ p', p' = S₂.length := ⟨_, rfl⟩
  have hρp' : p' ≤ (List.replicate p' ρ).flatten.length := by
    rw [length_flatten_replicate]; exact Nat.le_mul_of_pos_right _ hρl
  have hHmem : W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr ∈ T.Can j := by
    rw [← hR1]; exact T.can_mem j hj _
  obtain ⟨tri4, eH, eS, -, ecan2⟩ := T.ih10 j hj _ S₂ hHmem hS₂mem
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = T.dec j
      (W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr) S₂ := ⟨_, rfl⟩
  rw [← hd2] at tri4 eH eS ecan2
  have hX2l : d2.X.length ≤ p' := by
    have := congrArg List.length eS
    simp only [List.length_append, FreeGroup.invRev_length] at this
    omega
  have eH0 : W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr =
      (W₀ ++ (List.replicate τ ρ).flatten) ++ ((List.replicate τ ρ).flatten ++
        ((List.replicate p' ρ).flatten ++ Xr)) := by
    rw [show 2 * τ + p' = τ + τ + p' by omega, rp_add, rp_add]
    simp only [List.append_assoc]
  have s1 : (List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) <:+
      W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
    rw [eH0]; exact List.suffix_append _ _
  have s2 : d2.D₁ ++ d2.X <:+ W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
    rw [eH, List.append_assoc]; exact List.suffix_append _ _
  have hshort2 : (d2.D₁ ++ d2.X).length <
      ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr)).length := by
    by_contra hc
    obtain ⟨K₁, hK₁⟩ := List.suffix_of_suffix_length_le s1 s2 (by omega)
    have s3 : d2.X <:+ (List.replicate p' ρ).flatten ++ Xr := by
      have r1 : d2.X <:+ W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
        rw [eH]; exact List.suffix_append _ _
      have r2 : (List.replicate p' ρ).flatten ++ Xr <:+
          W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
        rw [eH0]
        exact ⟨W₀ ++ (List.replicate τ ρ).flatten ++ (List.replicate τ ρ).flatten,
          by simp only [List.append_assoc]⟩
      apply List.suffix_of_suffix_length_le r1 r2
      rw [List.length_append]
      omega
    obtain ⟨G₂, hG₂⟩ := s3
    rw [← hG₂] at hK₁
    have hK₁' : K₁ ++ (List.replicate τ ρ).flatten ++ G₂ = d2.D₁ := by
      apply List.append_cancel_right (bs := d2.X)
      rw [← hK₁]; simp only [List.append_assoc]
    apply hρfree d2.D₁ (j + 0) tri4.1 (by omega)
    exact ⟨K₁, G₂, hK₁'⟩
  obtain ⟨J', hJ'⟩ := List.suffix_of_suffix_length_le s2 s1 (Nat.le_of_lt hshort2)
  have hA'' : d2.A' = W₀ ++ (List.replicate τ ρ).flatten ++ J' := by
    apply List.append_cancel_right (bs := d2.D₁ ++ d2.X)
    rw [← List.append_assoc, ← eH, eH0, ← hJ']
    simp only [List.append_assoc]
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = J' ++ d2.D₃ ++ d2.B' := ⟨_, rfl⟩
  have hout2 : T.can j (W₀ ++ (List.replicate τ ρ).flatten ++
      ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂)) =
      W₀ ++ (List.replicate τ ρ).flatten ++ W₁ := by
    have eBase : W₀ ++ (List.replicate τ ρ).flatten ++
        ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂) =
        (W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr) ++ S₂ := by
      rw [eH0]; simp only [List.append_assoc]
    rw [eBase, ecan2, hA'', hW₁]
    simp only [List.append_assoc]
  have hR2 : ∀ e, T.can j (P ++ (List.replicate (p + 5 * τ + p' + e) ρ).flatten ++ Q) =
      W₀ ++ (List.replicate (e + τ) ρ).flatten ++ W₁ := by
    intro e
    have hmem' : (W₀ ++ (List.replicate e ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr)) ∈
          T.Can j := by
      have := T.can_mem j hj (P ++ (List.replicate (p + 5 * τ + (p' + e)) ρ).flatten)
      rw [hR1, show 2 * τ + (p' + e) = e + τ + τ + p' by omega, rp_add ρ (e + τ + τ),
        rp_add ρ (e + τ), rp_add ρ e] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    have hb := Tower.can_block_left T h11 hj hρ hρρ hρrel hout2 hmem'
    rw [← T.can_append_can hj, ← hS₂, show p + 5 * τ + p' + e = p + 5 * τ + (p' + e) by omega,
      hR1, show 2 * τ + (p' + e) = e + τ + τ + p' by omega, rp_add ρ (e + τ + τ),
      rp_add ρ (e + τ), rp_add ρ e]
    have eMid : W₀ ++ ((List.replicate e ρ).flatten ++ (List.replicate τ ρ).flatten ++
        (List.replicate τ ρ).flatten ++ (List.replicate p' ρ).flatten) ++ Xr ++ S₂ =
        (W₀ ++ (List.replicate e ρ).flatten) ++ (List.replicate τ ρ).flatten ++
          ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂) := by
      simp only [List.append_assoc]
    rw [eMid, hb]
    simp only [List.append_assoc]
  refine ⟨p + 5 * τ + p', W₀, (List.replicate τ ρ).flatten ++ W₁, fun e => ?_⟩
  rw [hR2, rp_add]
  simp only [List.append_assoc]

theorem shape_of_conj (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {j : ℕ} (hj : (j : ℕ∞) ≤ R) {A B Xt Lw Rw : Wd m} {γ : ℕ}
    (hB : ∀ K, γ ≤ K → T.can j (List.replicate K B).flatten =
      Lw ++ (List.replicate (K - γ) Xt).flatten ++ Rw)
    (hXn : FreeGroup.mk Xt ^ n ∉ relN T.Rel j)
    (hconj : Conj (relN T.Rel j) A B) :
    ∃ (K₀ : ℕ) (W Z : Wd m), ∀ M, K₀ ≤ M →
      T.can j (List.replicate M A).flatten = W ++ (List.replicate (M - K₀) Xt).flatten ++ Z := by
  classical
  have hXne : Xt ≠ [] := ne_nil_of_pow_not_mem hXn
  obtain ⟨ρ, k, hρ, hk, hXρ⟩ := S41.exists_primitive_root _ Xt (le_refl _) hXne
  have hpowk : ∀ L, (List.replicate L Xt).flatten = (List.replicate (L * k) ρ).flatten := by
    intro L; rw [hXρ, S41.pow_mul]
  have hρrel : ∀ l, l ≤ j → (List.replicate n ρ).flatten ∉ T.Rel l := by
    intro l hl hmem
    apply hXn
    rw [hXρ]
    exact pow_mem_of_root hl hmem
  have hρρ : FreeGroup.IsReduced (ρ ++ ρ) := by
    have h := T.mem_can_isReduced hj (T.can_mem j hj (List.replicate (γ + 2) B).flatten)
    rw [hB _ (by omega), show γ + 2 - γ = 2 by omega, hpowk] at h
    apply h.infix
    rw [← S41.pow_two]
    exact ((TowerFull.pow_prefix_le (by omega)).isInfix).trans ⟨Lw, Rw, rfl⟩
  have hτk : τ ≤ τ * k := Nat.le_mul_of_pos_right τ hk
  have hw : Lw ++ (List.replicate τ ρ).flatten ++
      ((List.replicate (τ * k - τ) ρ).flatten ++ Rw) ∈ T.Can j := by
    have h := T.can_mem j hj (List.replicate (γ + τ) B).flatten
    rw [hB _ (by omega), show γ + τ - γ = τ by omega, hpowk,
      show τ * k = τ + (τ * k - τ) by omega, rp_add] at h
    simpa only [List.append_assoc] using h
  have hconj' : Conj (T.N j) A B := hconj
  obtain ⟨g, hg⟩ := conj_quot hconj'
  obtain ⟨Yw, hYw⟩ : ∃ Yw : Wd m, FreeGroup.mk Yw = g⁻¹ := ⟨(g⁻¹).toWord, FreeGroup.mk_toWord⟩
  have hcls : ∀ M, T.cls j (List.replicate M A).flatten =
      T.cls j (Yw ++ (List.replicate M B).flatten ++ FreeGroup.invRev Yw) := by
    intro M
    simp only [T.cls_append, T.cls_pow, T.cls_invRev]
    have e1 : T.cls j Yw = (QuotientGroup.mk' (T.N j) g)⁻¹ := by
      unfold Tower.cls; rw [hYw, map_inv]
    have e2 : T.cls j B = QuotientGroup.mk' (T.N j) g * T.cls j A *
        (QuotientGroup.mk' (T.N j) g)⁻¹ := hg
    rw [e1, e2, conj_pow]
    group
  have hAM : ∀ M, γ ≤ M → T.can j (List.replicate M A).flatten =
      T.can j ((Yw ++ Lw) ++ (List.replicate ((M - γ) * k) ρ).flatten ++
        (Rw ++ FreeGroup.invRev Yw)) := by
    intro M hM
    apply (T.cls_eq_iff hj).mp
    rw [hcls M]
    have e3 : (Yw ++ Lw) ++ (List.replicate ((M - γ) * k) ρ).flatten ++
        (Rw ++ FreeGroup.invRev Yw) = Yw ++ T.can j (List.replicate M B).flatten ++
          FreeGroup.invRev Yw := by
      rw [hB M hM, hpowk]; simp only [List.append_assoc]
    rw [e3]
    simp only [T.cls_append, T.cls_can hj]
  obtain ⟨N₂, W₀, W₁, hst⟩ := stab T h7 h11 h12 hj hρ hρρ hρrel hw (Yw ++ Lw)
    (Rw ++ FreeGroup.invRev Yw)
  refine ⟨γ + N₂, W₀, (List.replicate (N₂ * k - N₂) ρ).flatten ++ W₁, ?_⟩
  intro M hM
  have hMk : (M - γ) * k = (M - (γ + N₂)) * k + N₂ * k := by
    rw [← Nat.add_mul]; congr 1; omega
  have hN₂k : N₂ ≤ N₂ * k := Nat.le_mul_of_pos_right _ hk
  rw [hAM M (by omega), show (M - γ) * k = N₂ + ((M - (γ + N₂)) * k + (N₂ * k - N₂)) by omega,
    hst, rp_add, hpowk]
  simp only [List.append_assoc]

theorem bounded_infix {T : Tower m n τ δ R} {r κ : ℕ} {w w' : Wd m}
    (h : Bounded T r κ w) (hw : w' <:+: w) : Bounded T r κ w' :=
  fun a u ha hu hin => h a u ha hu (hin.trans hw)

theorem pow_form (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) {ρ Lw Rw : Wd m} (hρ : Primitive ρ)
    (hρρ : FreeGroup.IsReduced (ρ ++ ρ))
    (hρrel : ∀ l, l ≤ i + 1 → (List.replicate n ρ).flatten ∉ T.Rel l)
    (hw : Lw ++ (List.replicate τ ρ).flatten ++ Rw ∈ T.Can i) :
    ∃ E₃ V P D₃ : Wd m, T.Free i E₃ ∧ T.Free i D₃ ∧
      V.length ≤ τ * ρ.length ∧ P.length ≤ τ * ρ.length ∧
      (∀ N, V ++ (List.replicate N ρ).flatten ++ P <:+: (List.replicate (N + 2 * τ) ρ).flatten) ∧
      ∀ N, τ ≤ N → T.can i (List.replicate (N + 2 * τ) ρ).flatten =
        (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∧
        (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∈ T.Can i := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS0 : T.SideFree i := T.sideFree_zero i h3
  have hρrel' : ∀ l, l ≤ i → (List.replicate n ρ).flatten ∉ T.Rel l :=
    fun l hl => hρrel l (by omega)
  have hρfree : ∀ (D : Wd m) (κ : ℕ), FreeMod n T.Rel τ κ D → κ ≤ i + 1 →
      ¬ (List.replicate τ ρ).flatten <:+: D :=
    fun D κ hD hκ => hD.2 ρ hρ (fun l _ hl => hρrel l (by omega))
  have hfam0 : ∀ N, τ ≤ N → Lw ++ (List.replicate N ρ).flatten ++ Rw ∈ T.Can i :=
    fun N hN => h11 i hi ρ Lw Rw Lw Rw hρ hρρ hρrel' hw hw N hN
  have hmemK0 := hfam0 (3 * τ) (by omega)
  have hpre : Lw ++ (List.replicate (3 * τ) ρ).flatten <+:
      Lw ++ (List.replicate (3 * τ) ρ).flatten ++ Rw := List.prefix_append _ _
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ := h12 i hi _ _ hmemK0 hpre
  obtain ⟨P, hP, hA₁'⟩ := suffix_pow_split (N := 3 * τ) (t := τ) (by omega) e1
    (hρfree D₁ (i + 0) tri.1 (by omega))
  rw [show 3 * τ - τ = 2 * τ by omega] at hA₁'
  have hG : T.can i (Lw ++ (List.replicate (3 * τ) ρ).flatten) =
      Lw ++ ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) := by
    rw [e2, hA₁']; simp only [List.append_assoc]
  have hGmem : Lw ++ ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) ∈ T.Can i := by
    rw [← hG]; exact T.can_mem i hi _
  obtain ⟨E₂, E₃, G', tri2, e3, e4⟩ := T.ih12_suffix h7 h12 (i := i)
    (by rw [Nat.add_zero]; exact hi) hGmem (List.suffix_append _ _)
  obtain ⟨V, hV, hG'⟩ := prefix_pow_split (N := 2 * τ) (t := τ) (Rr := P ++ D₃) (by omega)
    (by rw [← List.append_assoc]; exact e3) (hρfree E₂ (i + 0) tri2.2.1 (by omega))
  rw [show 2 * τ - τ = τ by omega] at hG'
  have hD₃D₁ : T.cls i D₃ = T.cls i D₁ := by
    have hc := T.triAt_cls tri
    rw [T.cls_nil, mul_one] at hc
    exact hc.symm
  have hPD : T.cls i (P ++ D₃) = T.cls i ρ ^ τ := by
    rw [T.cls_append, hD₃D₁, ← T.cls_append, hP, T.cls_pow]
  have hcls : T.cls i ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) =
      T.cls i (List.replicate (3 * τ) ρ).flatten := by
    rw [List.append_assoc, T.cls_append, hPD, T.cls_pow, T.cls_pow, ← pow_add,
      show 2 * τ + τ = 3 * τ by omega]
  have hZ : T.can i (List.replicate (3 * τ) ρ).flatten =
      (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) := by
    rw [← (T.cls_eq_iff hi).mp hcls, e4, hG']; simp only [List.append_assoc]
  obtain ⟨-, -, fE₃⟩ := hS0 [] E₂ E₃ tri2
  obtain ⟨-, -, fD₃⟩ := hS0 D₁ [] D₃ tri
  have hZmem : (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) ∈ T.Can i := by
    rw [← hZ]; exact T.can_mem i hi _
  have hfam : ∀ N, τ ≤ N →
      (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∈ T.Can i :=
    fun N hN => h11 i hi ρ (E₃ ++ V) (P ++ D₃) (E₃ ++ V) (P ++ D₃) hρ hρρ hρrel'
      hZmem hZmem N hN
  have hEV : T.cls i (E₃ ++ V) = T.cls i ρ ^ τ := by
    have h1 := congrArg (T.cls i) hZ
    rw [T.cls_can hi, T.cls_append, T.cls_append, hPD, T.cls_pow, T.cls_pow,
      show 3 * τ = τ + τ + τ by omega, pow_add, pow_add] at h1
    exact (mul_right_cancel (mul_right_cancel h1)).symm
  refine ⟨E₃, V, P, D₃, fE₃, fD₃, ?_, ?_, ?_, ?_⟩
  · have := congrArg List.length hV
    rw [List.length_append, length_flatten_replicate] at this
    omega
  · have := congrArg List.length hP
    rw [List.length_append, length_flatten_replicate] at this
    omega
  · intro N
    refine ⟨E₂, D₁, ?_⟩
    calc E₂ ++ (V ++ (List.replicate N ρ).flatten ++ P) ++ D₁
        = (E₂ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₁) := by
          simp only [List.append_assoc]
      _ = (List.replicate τ ρ).flatten ++ (List.replicate N ρ).flatten ++
          (List.replicate τ ρ).flatten := by rw [hV, hP]
      _ = (List.replicate (N + 2 * τ) ρ).flatten := by
          rw [← rp_add, ← rp_add, show τ + N + τ = N + 2 * τ by omega]
  · intro N hN
    refine ⟨T.can_eq_of_cls_mem hi (hfam N hN) ?_, hfam N hN⟩
    rw [T.cls_append, T.cls_append, hEV, hPD, T.cls_pow, T.cls_pow, ← pow_add, ← pow_add]
    congr 1
    omega

theorem bounded_mid (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) {ρ E₃ V P D₃ : Wd m}
    {κ N : ℕ} (hρ : ρ ≠ []) (hρN : FreeGroup.mk ρ ^ n ∉ relN T.Rel (i + 1))
    (fE : T.Free i E₃) (fD : T.Free i D₃) (hVl : V.length ≤ τ * ρ.length)
    (hPl : P.length ≤ τ * ρ.length)
    (hmid : V ++ (List.replicate N ρ).flatten ++ P <:+: (List.replicate (N + 2 * τ) ρ).flatten)
    (hbd : Bounded T (i + 1) κ (List.replicate (N + 2 * τ) ρ).flatten)
    (hκ : 3 * τ + 2 ≤ κ) (hN : 2 ≤ N) :
    Bounded T (i + 1) (κ + τ) (E₃ ++ (V ++ (List.replicate N ρ).flatten ++ P) ++ D₃) := by
  intro a u ha hu hin
  have bE := Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i E₃).mp fE)
  have bD := Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i D₃).mp fD)
  have bM : ∀ v, v <:+: V ++ (List.replicate N ρ).flatten ++ P → FracPower a v →
      v.length ≤ κ * a.length := fun v hv hf => hbd a v ha hf (hv.trans hmid)
  have e1 : (κ + τ) * a.length = κ * a.length + τ * a.length := by ring
  rw [e1]
  rcases infix3_cases hin with h | h | ⟨u₁, u₃, hu', hu₁, hu₃⟩
  · obtain ⟨u₁, u₂, hu', hu₁, hu₂⟩ := infix_append_split h
    have b1 := bE u₁ hu₁ (S44.frac_infix hu ⟨[], u₂, by rw [hu']; simp⟩)
    have b2 := bM u₂ hu₂ (S44.frac_infix hu ⟨u₁, [], by rw [hu']; simp⟩)
    rw [hu', List.length_append]
    omega
  · obtain ⟨u₂, u₃, hu', hu₂, hu₃⟩ := infix_append_split h
    have b2 := bM u₂ hu₂ (S44.frac_infix hu ⟨[], u₃, by rw [hu']; simp⟩)
    have b3 := bD u₃ hu₃ (S44.frac_infix hu ⟨u₂, [], by rw [hu']; simp⟩)
    rw [hu', List.length_append]
    omega
  ·
    have b1 := bE u₁ hu₁.isInfix
      (S44.frac_infix hu ⟨[], V ++ (List.replicate N ρ).flatten ++ P ++ u₃, by
        rw [hu']; simp only [List.append_assoc, List.nil_append]⟩)
    have b3 := bD u₃ hu₃.isInfix
      (S44.frac_infix hu ⟨u₁ ++ (V ++ (List.replicate N ρ).flatten ++ P), [], by
        rw [hu']; simp only [List.append_nil]⟩)
    have hρN' : FracPower a (List.replicate N ρ).flatten := S44.frac_infix hu
      ⟨u₁ ++ V, P ++ u₃, by rw [hu']; simp only [List.append_assoc]⟩
    rcases Nat.lt_or_ge (N * ρ.length) (ρ.length + a.length) with hsm | hbig
    · have m3 : 2 * ρ.length ≤ N * ρ.length := Nat.mul_le_mul_right _ hN
      have m4 : τ * ρ.length ≤ τ * a.length := Nat.mul_le_mul_left _ (by omega)
      have m5 : (3 * τ + 2) * a.length ≤ κ * a.length := Nat.mul_le_mul_right _ hκ
      have m6 : (3 * τ + 2) * a.length = 3 * (τ * a.length) + 2 * a.length := by ring
      rw [hu']
      simp only [List.length_append, length_flatten_replicate]
      omega
    · exfalso
      obtain ⟨c, s', hcs⟩ := fw_power (L := N) (rt_prim T h3 a ha) hρ hρN' (List.infix_refl _)
        (by rw [length_flatten_replicate]; exact hbig)
      apply hρN
      rw [hcs]
      exact pow_mem_of_root (le_refl _) (rt_rot T h3 a ha c)

theorem cycRed_of_cycl (T : Tower m n τ δ R) {i : ℕ} {A : Wd m} (h : A ∈ T.Cycl i) :
    CycRed A := by
  cases i with
  | zero => exact h
  | succ i => exact h.1

theorem cycl_witness (T : Tower m n τ δ R) {i : ℕ} {A : Wd m} (h : A ∈ T.Cycl i) :
    ∃ Lw Rw : Wd m, Lw ++ (List.replicate τ A).flatten ++ Rw ∈ T.Can i := by
  cases i with
  | zero =>
    have hc : FreeGroup.IsCyclicallyReduced A := isCyclicallyReduced_of_cycRed h
    refine ⟨[], [], ?_⟩
    rw [List.nil_append, List.append_nil]
    exact T.mem_can_zero_of_isReduced (hc.flatten_replicate τ).isReduced
  | succ i =>
    obtain ⟨-, ⟨B, hB, s, t, hst⟩, -⟩ := h
    exact ⟨s, t, by rw [hst]; exact hB⟩

theorem cycl_of_ihUpper (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A W Z At : Wd m}
    {K M₀ : ℕ} (hKM : K ≤ M₀)
    (hcan : ∀ M, M₀ ≤ M → T.can i (List.replicate M A).flatten =
      W ++ (List.replicate (M - K) At).flatten ++ Z)
    (hAt : FreeGroup.mk At ^ n ∉ relN T.Rel i) : At ∈ T.Cycl i := by
  have hpow : ∀ t, (List.replicate t At).flatten <:+: T.can i (List.replicate (M₀ + t) A).flatten := by
    intro t
    rw [hcan _ (by omega)]
    refine List.IsInfix.trans ?_ ⟨W, Z, rfl⟩
    exact (TowerFull.pow_prefix_le (by omega)).isInfix
  have hcyc : CycRed At := by
    have h := T.mem_can_isReduced hi (T.can_mem i hi (List.replicate (M₀ + 2) A).flatten)
    apply h.infix
    rw [← S41.pow_two]
    exact hpow 2
  cases i with
  | zero => exact hcyc
  | succ i =>
    have hne : At ≠ [] := ne_nil_of_pow_not_mem hAt
    obtain ⟨A₁, K', hA₁, hK', hdef⟩ := S41.exists_primitive_root _ At (le_refl _) hne
    refine ⟨hcyc, ⟨_, T.can_mem (i + 1) hi (List.replicate (M₀ + τ) A).flatten, hpow τ⟩,
      A₁, K', hK', hA₁, hdef, fun j hj hmem => hAt ?_⟩
    rw [hdef]
    exact pow_mem_of_root hj hmem

theorem case_one (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hUpper : IH13At T i) {X W : Wd m} (hBc : X ++ W ++ FreeGroup.invRev X ∈ T.Can i)
    (hW : CycRed W) (hWf : FreeOf n T.Rel (3 * τ) (i + 1) W)
    (hBn : FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) ^ n ∉ relN T.Rel (i + 1)) :
    ∃ (γ : ℕ) (Lw Rw Xt : Wd m),
      (∀ K, γ ≤ K → T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Lw ++ (List.replicate (K - γ) Xt).flatten ++ Rw) ∧
      Conj (relN T.Rel (i + 1)) (X ++ W ++ FreeGroup.invRev X) Xt := by
  have hBn_i : FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) ^ n ∉ relN T.Rel i :=
    fun h => hBn (T.N_mono (Nat.le_succ i) h)
  obtain ⟨K₁, M₁, W', Z', At, hK, hcan, hconjAt⟩ := hUpper _ hBn_i
  have hcan' : ∀ K, M₁ ≤ K →
      T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        (W' ++ (List.replicate (M₁ - K₁) At).flatten) ++
          (List.replicate (K - M₁) At).flatten ++ Z' := by
    intro K hKM
    rw [hcan K hKM, show K - K₁ = (M₁ - K₁) + (K - M₁) by omega, rp_add]
    simp only [List.append_assoc]
  have hWn : FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) := fun h =>
    hBn (conj_pow_mem (conj_conj_decomp X W) h)
  obtain ⟨-, γ', Tw', S', hcan2⟩ := lemma_7_24_at T h7 h11 h12 hτ hn hi1 X W hBc hW hWf hWn
    M₁ _ Z' At hcan' hconjAt
  exact ⟨γ', Tw', S', At, hcan2, conj_mono (T.N_mono (Nat.le_succ i)) hconjAt⟩

theorem conj_refl' {N : Subgroup (FreeGroup (Fin m))} (A : Wd m) : Conj N A A :=
  ⟨1, by rw [one_mul, inv_one, mul_one, mul_inv_cancel]; exact one_mem _⟩

end S72c

end BurnsideOdd
