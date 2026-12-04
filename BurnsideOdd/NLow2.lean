import BurnsideOdd.IH13B

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

section PairWords

variable {α : Type*}

theorem bnd_rot_pair {b M D : List α} {κ K τ : ℕ} (hbl : 0 < b.length) (hτ : 1 ≤ τ)
    (hκK : κ + τ ≤ K)
    (hM : ∀ v, v <:+: M → FracPower b v → v.length ≤ κ * b.length)
    (hP : ∀ M₁ M₂ x₁ x₂ : List α, M₁ ++ M₂ = M → x₁ <:+: M₁ → x₂ <:+: M₂ →
      FracPower b x₁ → FracPower b x₂ → x₁.length + x₂.length ≤ K * b.length)
    (hD : Sec72.Bnd b (τ * b.length) D) (j : ℕ) :
    Sec72.Bnd b ((K + τ) * b.length) ((M ++ D).rotate j) := by
  have e1 : (K + τ) * b.length = K * b.length + τ * b.length := by ring
  have e2 : κ * b.length + τ * b.length ≤ K * b.length := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hκK
  have e3 : b.length ≤ τ * b.length := Nat.le_mul_of_pos_left _ hτ
  have hMb : Sec72.Bnd b (κ * b.length + 1) M := fun v hv hf => by
    have := hM v hv hf; omega
  rcases Nat.eq_zero_or_pos (M ++ D).length with h0 | hpos
  · rw [List.eq_nil_of_length_eq_zero h0, List.rotate_nil]
    intro v hv _
    have := hv.length_le
    rw [List.length_nil] at this
    omega
  rw [← List.rotate_mod]
  obtain ⟨j', hj'⟩ : ∃ j', j' = j % (M ++ D).length := ⟨_, rfl⟩
  rw [← hj']
  have hj : j' < (M ++ D).length := by rw [hj']; exact Nat.mod_lt _ hpos
  have hMD : (M ++ D).length = M.length + D.length := List.length_append
  rcases Nat.le_total j' M.length with hle | hle
  · rw [Sec72.rotate_append_le hle]
    intro v hv hf
    rcases S47.infix3_cases hv with h | h | h | ⟨x₁, x₂, rfl, h1, h2⟩ | ⟨x₂, x₃, rfl, h2, h3⟩ |
        ⟨x₁, x₃, rfl, h1, h3⟩
    · have := hM v (h.trans (List.drop_suffix _ _).isInfix) hf; omega
    · have := hD v h hf; omega
    · have := hM v (h.trans (List.take_prefix _ _).isInfix) hf; omega
    · have a1 := hM x₁ (h1.isInfix.trans (List.drop_suffix _ _).isInfix)
        (Sec72.fracPower_infix hf ⟨[], x₂, by simp⟩)
      have a2 := hD x₂ h2.isInfix (Sec72.fracPower_infix hf ⟨x₁, [], by simp⟩)
      rw [List.length_append]; omega
    · have a2 := hD x₂ h2.isInfix (Sec72.fracPower_infix hf ⟨[], x₃, by simp⟩)
      have a3 := hM x₃ (h3.isInfix.trans (List.take_prefix _ _).isInfix)
        (Sec72.fracPower_infix hf ⟨x₂, [], by simp⟩)
      rw [List.length_append]; omega
    · have a := hP (M.take j') (M.drop j') x₃ x₁ (List.take_append_drop _ _) h3.isInfix
        h1.isInfix (Sec72.fracPower_infix hf ⟨x₁ ++ D, [], by simp⟩)
        (Sec72.fracPower_infix hf ⟨[], D ++ x₃, by simp [List.append_assoc]⟩)
      have a2 := hD D (List.infix_refl _) (Sec72.fracPower_infix hf ⟨x₁, x₃, rfl⟩)
      simp only [List.length_append]; omega
  · rw [Sec72.rotate_append_ge hle, Sec72.rotate_append_le (by omega)]
    have b1 := bnd_append_sharp (hD.mono_infix (List.drop_suffix (j' - M.length) D).isInfix) hMb
    have b2 := bnd_append_sharp b1 (hD.mono_infix (List.take_prefix (j' - M.length) D).isInfix)
    exact b2.mono (by omega)

theorem furthermore_pair {Rt : Set (List α)} (hprim : ∀ b ∈ Rt, Primitive b)
    {M D b u : List α} {κ K τ N : ℕ} (hτ : 1 ≤ τ) (hκK : κ + τ ≤ K)
    (hM : ∀ v, v <:+: M → FracPower b v → v.length ≤ κ * b.length)
    (hP : ∀ M₁ M₂ x₁ x₂ : List α, M₁ ++ M₂ = M → x₁ <:+: M₁ → x₂ <:+: M₂ →
      FracPower b x₁ → FracPower b x₂ → x₁.length + x₂.length ≤ K * b.length)
    (hD : Sec72.Bnd b (τ * b.length) D) (hb : b ∈ Rt)
    (hu : FracPower b u) (hlen : (K + τ + 1) * b.length ≤ u.length)
    (hocc : u <:+: (List.replicate N (M ++ D)).flatten) :
    ∃ c s, M ++ D = (List.replicate s (b.rotate c)).flatten := by
  have hbl := (hprim b hb).length_pos
  have m3 : (K + τ + 1) * b.length = (K + τ) * b.length + b.length := by ring
  have hrotC : ∀ j, Sec72.Bnd b ((K + τ) * b.length) ((M ++ D).rotate j) :=
    fun j => bnd_rot_pair hbl hτ hκK hM hP hD j
  have hCne : M ++ D ≠ [] := by
    intro e
    rw [e, TowerGlue.flatten_replicate_nil] at hocc
    have := hocc.length_le
    rw [List.length_nil] at this
    omega
  have hlong : (M ++ D).length + b.length ≤ u.length := by
    rcases Nat.le_total (M ++ D).length u.length with h | h
    · have hinf : u.take (M ++ D).length <:+: u := (List.take_prefix _ _).isInfix
      have hl : (u.take (M ++ D).length).length = (M ++ D).length := by
        rw [List.length_take]; omega
      have := Sec72.Bnd.of_infix_pow hrotC (hinf.trans hocc) (by omega)
        (Sec72.fracPower_infix hu hinf)
      omega
    · have := Sec72.Bnd.of_infix_pow hrotC hocc h hu
      omega
  exact fw_power (hprim b hb) hCne hu hocc hlong

end PairWords

def PairBd (T : Tower m n τ δ R) (r K : ℕ) (w : Wd m) : Prop :=
  ∀ c ∈ Rt T r, ∀ w₁ w₂ x₁ x₂ : Wd m, w₁ ++ w₂ <:+: w → x₁ <:+: w₁ → x₂ <:+: w₂ →
    FracPower c x₁ → FracPower c x₂ → x₁.length + x₂.length ≤ K * c.length

theorem PairBd.infix {T : Tower m n τ δ R} {r K : ℕ} {w w' : Wd m} (h : PairBd T r K w)
    (hw : w' <:+: w) : PairBd T r K w' :=
  fun c hc w₁ w₂ x₁ x₂ h12 h1 h2 f1 f2 => h c hc w₁ w₂ x₁ x₂ (h12.trans hw) h1 h2 f1 f2

theorem PairBd.mono {T : Tower m n τ δ R} {r K K' : ℕ} {w : Wd m} (h : PairBd T r K w)
    (hK : K ≤ K') : PairBd T r K' w :=
  fun c hc w₁ w₂ x₁ x₂ h12 h1 h2 f1 f2 =>
    le_trans (h c hc w₁ w₂ x₁ x₂ h12 h1 h2 f1 f2) (Nat.mul_le_mul_right _ hK)

theorem pairBd_of_bounded {T : Tower m n τ δ R} {r κ : ℕ} {w : Wd m} (h : Bounded T r κ w) :
    PairBd T r (2 * κ) w := by
  intro c hc w₁ w₂ x₁ x₂ h12 h1 h2 f1 f2
  have a1 := h c x₁ hc f1 (h1.trans (List.IsInfix.trans ⟨[], w₂, by simp⟩ h12))
  have a2 := h c x₂ hc f2 (h2.trans (List.IsInfix.trans ⟨w₁, [], by simp⟩ h12))
  have e : 2 * κ * c.length = κ * c.length + κ * c.length := by ring
  omega

theorem pairBd_of_split {T : Tower m n τ δ R} {r K : ℕ} {w : Wd m}
    (h : ∀ c ∈ Rt T r, ∀ w₁ w₂ x₁ x₂ : Wd m, w₁ ++ w₂ = w → x₁ <:+: w₁ → x₂ <:+: w₂ →
      FracPower c x₁ → FracPower c x₂ → x₁.length + x₂.length ≤ K * c.length) :
    PairBd T r K w := by
  rintro c hc w₁ w₂ x₁ x₂ ⟨s, t, hst⟩ h1 h2 f1 f2
  exact h c hc (s ++ w₁) (w₂ ++ t) x₁ x₂ (by rw [← hst]; simp only [List.append_assoc])
    (h1.trans ⟨s, [], by simp⟩) (h2.trans ⟨[], t, by simp⟩) f1 f2

theorem pairBd_of_short2 (T : Tower m n τ δ R) {i : ℕ} {U V : Wd m} {kU kV : ℕ}
    (hU : S47.Short (T.ctxS (i + 1) τ) kU U) (hV : S47.Short (T.ctxS (i + 1) τ) kV V)
    (hk : kU ≤ kV) : PairBd T (i + 1) (kU + 2 * kV) (U ++ V) := by
  refine pairBd_of_split fun c hc w₁ w₂ x₁ x₂ hw h1 h2 f1 f2 => ?_
  have hUV := hU.append hV
  have m1 : kU * c.length ≤ kV * c.length := Nat.mul_le_mul_right _ hk
  have e : (kU + 2 * kV) * c.length = kU * c.length + 2 * (kV * c.length) := by ring
  have e' : (kU + kV) * c.length = kU * c.length + kV * c.length := by ring
  rcases List.append_eq_append_iff.mp hw with ⟨a', hX, hR⟩ | ⟨c', hw1, hX'⟩
  · have a1 := hU c hc x₁ (h1.trans ⟨[], a', by rw [hX]; simp⟩) f1
    have a2 := hUV c hc x₂ (h2.trans ⟨w₁, [], by rw [← hw]; simp⟩) f2
    omega
  · have a2 := hV c hc x₂ (h2.trans ⟨c', [], by rw [hX']; simp⟩) f2
    have a1 := hUV c hc x₁ (h1.trans ⟨[], w₂, by rw [← hw]; simp⟩) f1
    omega

theorem lemma_7_23_pair (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) (hS : T.SideFree i) {X W u b : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i) (hW : CycRed W)
    (hb : b ∈ Rt T (i + 1)) (hu : FracPower b u) (hlen : 3 * τ * b.length ≤ u.length)
    (hin : u <:+: W) {κ K : ℕ} (hτ : 1 ≤ τ) (hκK : κ + τ ≤ K)
    (hbd : ∀ c ∈ Rt T (i + 1), ∀ v, v <:+: W → FracPower c v → v.length ≤ κ * c.length)
    (hpair : PairBd T (i + 1) K W) :
    ∃ D₁ D₂ D₃ M : Wd m, T.Tri i D₁ D₂ D₃ ∧ W = D₂ ++ M ++ D₁ ∧ M ≠ [] ∧
      T.cls i (M ++ D₃) = (T.cls i D₂)⁻¹ * T.cls i W * T.cls i D₂ ∧
      (∀ N, 1 ≤ N → T.can i (List.replicate N (X ++ W ++ FreeGroup.invRev X)).flatten =
        X ++ D₂ ++ (List.replicate (N - 1) (M ++ D₃)).flatten ++ M ++ D₁ ++
          FreeGroup.invRev X) ∧
      ((∀ N, Sec72.Free (Rt T (i + 1)) (K + τ + 1) (List.replicate N (M ++ D₃)).flatten) ∨
        ∃ (a : Wd m) (s : ℕ), a ∈ Rt T (i + 1) ∧ M ++ D₃ = (List.replicate s a).flatten) := by
  obtain ⟨D₁, D₂, D₃, M, tri, hWdec, hMne, hcls, hpow⟩ :=
    lemma_7_23 T h11 hi h3 hS hA hW hb hu hlen hin
  refine ⟨D₁, D₂, D₃, M, tri, hWdec, hMne, hcls, hpow, ?_⟩
  by_cases h : ∀ N, Sec72.Free (Rt T (i + 1)) (K + τ + 1) (List.replicate N (M ++ D₃)).flatten
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨N, hN⟩ := h
    unfold Sec72.Free at hN
    push Not at hN
    obtain ⟨c, hc, hcin⟩ := hN
    obtain ⟨-, -, f3⟩ := hS D₁ D₂ D₃ tri
    have hMW : M <:+: W := ⟨D₂, D₁, hWdec.symm⟩
    have hM : ∀ v, v <:+: M → FracPower c v → v.length ≤ κ * c.length :=
      fun v hv hf => hbd c hc v (hv.trans hMW) hf
    have hP : ∀ M₁ M₂ x₁ x₂ : Wd m, M₁ ++ M₂ = M → x₁ <:+: M₁ → x₂ <:+: M₂ →
        FracPower c x₁ → FracPower c x₂ → x₁.length + x₂.length ≤ K * c.length :=
      fun M₁ M₂ x₁ x₂ e h1 h2 f1 f2 =>
        hpair c hc M₁ M₂ x₁ x₂ (by rw [e]; exact hMW) h1 h2 f1 f2
    have hD := Sec72.Free.bnd (rt_rot T h3) hc ((tfree_iff T i D₃).mp f3)
    obtain ⟨c', s, hcs⟩ := furthermore_pair (rt_prim T h3) hτ hκK hM hP hD hc
      ⟨_, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hcin
    exact ⟨c.rotate c', s, rt_rot T h3 c hc c', hcs⟩

theorem case23_endP2 (T : Tower m n τ 0 R) (h11 : T.H11) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) {κ K th : ℕ} (hτ : 1 ≤ τ) (hκK : κ + τ ≤ K)
    (hth : K + τ + 1 ≤ th) {A B : Wd m}
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (hB : B ∈ T.Can i)
    (hconj : Conj (relN T.Rel (i + 1)) A B) (hbd : Bounded T (i + 1) κ B)
    (hpair : PairBd T (i + 1) K B) :
    ∃ Bt : Wd m, Conj (relN T.Rel (i + 1)) A Bt ∧
      ((Bt ∈ T.Can i ∧ ∃ X W : Wd m, Bt = X ++ W ++ FreeGroup.invRev X ∧ CycRed W ∧
          FreeOf n T.Rel (3 * τ) (i + 1) W) ∨
        (Bt ∈ T.Cycl i ∧
          ∀ K, 1 ≤ K → Bounded T (i + 1) th (List.replicate K Bt).flatten)) := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS : T.SideFree i := T.sideFree_zero i h3
  obtain ⟨X, W, hBdef, hW⟩ := exists_conj_decomp (T.mem_can_isReduced hi hB)
  by_cases hf : FreeOf n T.Rel (3 * τ) (i + 1) W
  · exact ⟨B, hconj, Or.inl ⟨hB, X, W, hBdef, hW, hf⟩⟩
  have hWred : FreeGroup.IsReduced W := FreeGroup.IsReduced.infix hW ⟨[], W, by simp⟩
  obtain ⟨a, ha, hin⟩ : ∃ a : Wd m, a ∈ Rt T (i + 1) ∧
      (List.replicate (3 * τ) a).flatten <:+: W := by
    by_contra hc
    push Not at hc
    exact hf ⟨hWred, fun a ha => hc a ha⟩
  have hWB : W <:+: B := ⟨X, FreeGroup.invRev X, hBdef.symm⟩
  have hWbd : ∀ c ∈ Rt T (i + 1), ∀ v, v <:+: W → FracPower c v → v.length ≤ κ * c.length :=
    fun c hc v hv hf => hbd c v hc hf (hv.trans hWB)
  have hWp : PairBd T (i + 1) K W := hpair.infix hWB
  rw [hBdef] at hB hconj
  obtain ⟨D₁, D₂, D₃, M, -, -, -, hcls, hpow, hfur⟩ := lemma_7_23_pair T h11 hi h3 hS hB hW ha
    ⟨3 * τ, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hin hτ hκK hWbd hWp
  have hconjW : Conj (relN T.Rel (i + 1)) A W := conj_trans hconj (conj_conj_decomp X W)
  have hWMD : Conj (T.N i) W (M ++ D₃) := by
    refine conj_of_quot (FreeGroup.mk D₂)⁻¹ ?_
    have e : QuotientGroup.mk' (T.N i) (FreeGroup.mk (M ++ D₃)) = T.cls i (M ++ D₃) := rfl
    rw [e, hcls, map_inv, inv_inv]
    rfl
  have hconjM : Conj (relN T.Rel (i + 1)) A (M ++ D₃) :=
    conj_trans hconjW (conj_mono (T.N_mono (Nat.le_succ i)) hWMD)
  have hMn : FreeGroup.mk (M ++ D₃) ^ n ∉ relN T.Rel (i + 1) := fun h =>
    hAn (conj_pow_mem hconjM h)
  rcases hfur with hfree | ⟨b, s, hb, hbs⟩
  · refine ⟨M ++ D₃, hconjM, Or.inr ⟨?_, ?_⟩⟩
    · refine cycl_of_ihUpper T hi (A := X ++ W ++ FreeGroup.invRev X) (K := 1) (M₀ := 1)
        (W := X ++ D₂) (Z := M ++ D₁ ++ FreeGroup.invRev X)
        (le_refl _) (fun N hN => ?_) (fun h => hMn (T.N_mono (Nat.le_succ i) h))
      rw [hpow N hN]
      simp only [List.append_assoc]
    · intro K' _ c v hc hv hvin
      have hb' := Sec72.Free.bnd (rt_rot T h3) hc (hfree K') v hvin hv
      have m1 : (K + τ + 1) * c.length ≤ th * c.length := Nat.mul_le_mul_right _ hth
      omega
  · exfalso
    apply hMn
    rw [hbs]
    exact pow_mem_of_root (le_refl _) hb

section PairCore

variable {α : Type*} {C : RankCtx α}

theorem half_left (hC : C.Axioms) {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hhi : u.length < C.n * a.length)
    (hτu : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    {kX : ℚ} (hkX : 0 ≤ kX) (bX : S47.Bounded C kX (L' ++ D₃)) {v₁ v₂ : List α}
    (hv12 : v' = v₁ ++ v₂) {c x : List α} (hc : c ∈ C.Root) (hx : x <:+: (L' ++ D₃) ++ v₁)
    (hf : FracPower c x) :
    (c.length = a.length ∧ x.length ≤ v₁.length + C.S * a.length) ∨
      (x.length : ℚ) < (kX + C.τ + 1) * c.length := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hv'f : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hlenA : ∀ y, FracPower c y → y <:+: v' → (C.τ + 1) * c.length ≤ y.length →
      c.length = a.length := by
    intro y hyc hyv hl
    have := hC.root_length_eq hc hb hyc (S47.frac_sub hv'f hyv) hl
    rw [hbl] at this
    exact this.symm
  have hcl := S47.root_pos hC hc
  have hcq : (0 : ℚ) < c.length := by exact_mod_cast hcl
  have hτq : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have e0 : (kX + C.τ + 1) * (c.length : ℚ) = kX * c.length + C.τ * c.length + c.length := by
    ring
  have p0 : (0 : ℚ) ≤ C.τ * c.length := mul_nonneg hτq hcq.le
  have p1 : (0 : ℚ) ≤ kX * c.length := mul_nonneg hkX hcq.le
  have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
  have hv1 : v₁ <+: v' := ⟨v₂, hv12.symm⟩
  rcases S47.infix2_cases hx with h | h | ⟨x₁, x₂, rfl, h1, h2⟩
  · right
    have := bX c hc x h hf
    linarith
  · by_cases hl : (C.τ + 1) * c.length ≤ x.length
    · left
      exact ⟨hlenA x hf (h.trans hv1.isInfix) hl, by have := h.length_le; omega⟩
    · right
      have h' : x.length < C.τ * c.length + c.length := by omega
      have : (x.length : ℚ) < C.τ * c.length + c.length := by exact_mod_cast h'
      linarith
  · have hf2 : FracPower c x₂ := S47.frac_sub hf ⟨x₁, [], by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · left
      have hx2v : x₂ <+: v' := h2.trans hv1
      have hca := hlenA x₂ hf2 hx2v.isInfix hl
      obtain ⟨y, hy⟩ := hx2v
      have hg := S47.frac_glue (d := winv C.inv a) hcl (by rw [hca, hbl]) hf
        (by rw [hy]; exact hv'f) (by omega)
      have hfr : C.IsFrac (x₁ ++ v') := ⟨c, hc, by rw [← hy, ← List.append_assoc]; exact hg⟩
      have hs := hC.no_swallow ha hA hmax hv hτu hhi T hv' h1 hfr
      refine ⟨hca, ?_⟩
      rw [List.length_append]
      have := h2.length_le
      omega
    · right
      have b1 := bX c hc x₁ h1.isInfix (S47.frac_sub hf ⟨[], x₂, by simp⟩)
      have h' : x₂.length < C.τ * c.length + c.length := by omega
      have h1' : (x₂.length : ℚ) < C.τ * c.length + c.length := by exact_mod_cast h'
      rw [List.length_append, Nat.cast_add]
      linarith

theorem half_right (hC : C.Axioms) {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hhi : u.length < C.n * a.length)
    (hτu : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    {kZ : ℚ} (hkZ : 0 ≤ kZ) (bZ : S47.Bounded C kZ (E₃ ++ R')) {v₁ v₂ : List α}
    (hv12 : v' = v₁ ++ v₂) {c x : List α} (hc : c ∈ C.Root) (hx : x <:+: v₂ ++ (E₃ ++ R'))
    (hf : FracPower c x) :
    (c.length = a.length ∧ x.length ≤ v₂.length + C.S * a.length) ∨
      (x.length : ℚ) < (kZ + C.τ + 1) * c.length := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hv'f : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hlenA : ∀ y, FracPower c y → y <:+: v' → (C.τ + 1) * c.length ≤ y.length →
      c.length = a.length := by
    intro y hyc hyv hl
    have := hC.root_length_eq hc hb hyc (S47.frac_sub hv'f hyv) hl
    rw [hbl] at this
    exact this.symm
  have hcl := S47.root_pos hC hc
  have hcq : (0 : ℚ) < c.length := by exact_mod_cast hcl
  have hτq : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have e0 : (kZ + C.τ + 1) * (c.length : ℚ) = kZ * c.length + C.τ * c.length + c.length := by
    ring
  have p0 : (0 : ℚ) ≤ C.τ * c.length := mul_nonneg hτq hcq.le
  have p1 : (0 : ℚ) ≤ kZ * c.length := mul_nonneg hkZ hcq.le
  have hv2 : v₂ <:+ v' := ⟨v₁, hv12.symm⟩
  rcases S47.infix2_cases hx with h | h | ⟨x₂, x₃, rfl, h2, h3⟩
  · by_cases hl : (C.τ + 1) * c.length ≤ x.length
    · left
      exact ⟨hlenA x hf (h.trans hv2.isInfix) hl, by have := h.length_le; omega⟩
    · right
      have h' : x.length < C.τ * c.length + c.length := by
        have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
        omega
      have : (x.length : ℚ) < C.τ * c.length + c.length := by exact_mod_cast h'
      linarith
  · right
    have := bZ c hc x h hf
    linarith
  · have hf2 : FracPower c x₂ := S47.frac_sub hf ⟨[], x₃, by simp⟩
    have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · left
      have hx2v : x₂ <:+ v' := h2.trans hv2
      have hca := hlenA x₂ hf2 hx2v.isInfix hl
      obtain ⟨p, hp⟩ := hx2v
      have hg := S47.frac_glue (c := winv C.inv a) (d := c) (x₁ := p) (x₂ := x₂) (y := x₃)
        (by rw [hbl]; exact (S47.root_pos hC ha)) (by rw [hca, hbl]) (by rw [hp]; exact hv'f) hf
        (by rw [hbl, ← hca]; omega)
      have hfr : C.IsFrac (v' ++ x₃) := ⟨winv C.inv a, hb, by rw [← hp]; exact hg⟩
      have hs := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' h3 hfr
      refine ⟨hca, ?_⟩
      rw [List.length_append]
      have := h2.length_le
      omega
    · right
      have b1 := bZ c hc x₃ h3.isInfix (S47.frac_sub hf ⟨x₂, [], by simp⟩)
      have h' : x₂.length < C.τ * c.length + c.length := by omega
      have h1' : (x₂.length : ℚ) < C.τ * c.length + c.length := by exact_mod_cast h'
      rw [List.length_append, Nat.cast_add]
      linarith

theorem type2_pair (hC : C.Axioms) {κ : ℚ} {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hhi : u.length < C.n * a.length)
    (hτu : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    (key : (v'.length : ℚ) + 2 * (C.S * a.length) ≤ κ * a.length)
    {kX kZ : ℚ} (hkX : 0 ≤ kX) (hXZ : kX ≤ kZ) (hkZ : kZ + C.τ + 1 ≤ κ)
    (bX : S47.Bounded C kX (L' ++ D₃)) (bZ : S47.Bounded C kZ (E₃ ++ R'))
    {c w₁ w₂ x₁ x₂ : List α} (hc : c ∈ C.Root)
    (hw : w₁ ++ w₂ = (L' ++ D₃) ++ v' ++ (E₃ ++ R'))
    (h1 : x₁ <:+: w₁) (h2 : x₂ <:+: w₂) (f1 : FracPower c x₁) (f2 : FracPower c x₂) :
    ((x₁.length : ℚ) + x₂.length) ≤ (κ + kZ + C.τ + 1) * c.length := by
  have hτq : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hkZ0 : 0 ≤ kZ := le_trans hkX hXZ
  have hBd := type2_core' hC hA hmax ha hv hhi hτu T hv' key (List.suffix_refl _)
    (List.prefix_refl _) bX bZ
  have hM : max κ (max (kX + C.τ + 1) (kZ + C.τ + 1)) = κ :=
    max_eq_left (max_le (by linarith) hkZ)
  rw [hM] at hBd
  have hcl := S47.root_pos hC hc
  have hcq : (0 : ℚ) < c.length := by exact_mod_cast hcl
  have p0 : (0 : ℚ) ≤ C.τ * c.length := mul_nonneg hτq hcq.le
  have p1 : (0 : ℚ) ≤ kZ * c.length := mul_nonneg hkZ0 hcq.le
  have p2 : kX * (c.length : ℚ) ≤ kZ * c.length := mul_le_mul_of_nonneg_right hXZ hcq.le
  have pk : (kZ + C.τ + 1) * (c.length : ℚ) ≤ κ * c.length := mul_le_mul_of_nonneg_right hkZ hcq.le
  have e0 : (κ + kZ + C.τ + 1) * (c.length : ℚ) =
      κ * c.length + kZ * c.length + C.τ * c.length + c.length := by ring
  have e1 : (kZ + C.τ + 1) * (c.length : ℚ) = kZ * c.length + C.τ * c.length + c.length := by
    ring
  have e2 : (kX + C.τ + 1) * (c.length : ℚ) = kX * c.length + C.τ * c.length + c.length := by
    ring
  have hB1 : x₁ <:+: (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    rw [← hw]; exact h1.trans ⟨[], w₂, by simp⟩
  have hB2 : x₂ <:+: (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    rw [← hw]; exact h2.trans ⟨w₁, [], by simp⟩
  have a1 := hBd c hc x₁ hB1 f1
  have a2 := hBd c hc x₂ hB2 f2
  have hw' : w₁ ++ w₂ = (L' ++ D₃) ++ (v' ++ (E₃ ++ R')) := by rw [hw, List.append_assoc]
  rcases List.append_eq_append_iff.mp hw' with ⟨a', hX, -⟩ | ⟨c', hw1, hX'⟩
  ·
    have b1 := bX c hc x₁ (h1.trans ⟨[], a', by rw [hX]; simp⟩) f1
    linarith
  rcases List.append_eq_append_iff.mp hX' with ⟨a'', hc', hZ⟩ | ⟨c'', hv12, hw2⟩
  ·
    have b2 := bZ c hc x₂ (h2.trans ⟨a'', [], by rw [hZ]; simp⟩) f2
    linarith
  have hx1 : x₁ <:+: (L' ++ D₃) ++ c' := by rw [← hw1]; exact h1
  have hx2 : x₂ <:+: c'' ++ (E₃ ++ R') := by rw [← hw2]; exact h2
  have hvl : v'.length = c'.length + c''.length := by rw [hv12, List.length_append]
  rcases half_left hC hA hmax ha hv hhi hτu T hv' hkX bX hv12 hc hx1 f1 with
    ⟨hca, l1⟩ | l1 <;>
  rcases half_right hC hA hmax ha hv hhi hτu T hv' hkZ0 bZ hv12 hc hx2 f2 with
    ⟨hca', l2⟩ | l2
  · have hq : ((x₁.length + x₂.length : ℕ) : ℚ) ≤
        ((c'.length + c''.length : ℕ) : ℚ) + 2 * (C.S * a.length) := by
      push_cast
      have : x₁.length + x₂.length ≤ c'.length + c''.length + 2 * (C.S * a.length) := by omega
      exact_mod_cast this
    rw [← hvl] at hq
    push_cast at hq
    have hac : (a.length : ℚ) = c.length := by exact_mod_cast hca.symm
    rw [hac] at key hq
    linarith
  · have hq : (x₁.length : ℚ) ≤ v'.length + C.S * a.length := by
      have : x₁.length ≤ v'.length + C.S * a.length := by omega
      exact_mod_cast this
    have hac : (a.length : ℚ) = c.length := by exact_mod_cast hca.symm
    rw [hac] at key hq
    have p3 : (0 : ℚ) ≤ C.S * c.length := mul_nonneg (Nat.cast_nonneg _) hcq.le
    linarith
  · have hq : (x₂.length : ℚ) ≤ v'.length + C.S * a.length := by
      have : x₂.length ≤ v'.length + C.S * a.length := by omega
      exact_mod_cast this
    have hac : (a.length : ℚ) = c.length := by exact_mod_cast hca'.symm
    rw [hac] at key hq
    have p3 : (0 : ℚ) ≤ C.S * c.length := mul_nonneg (Nat.cast_nonneg _) hcq.le
    linarith
  · linarith

end PairCore

theorem coreP2 (T : Tower m n τ 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    (hτ : 1 ≤ τ) (hn : 14 * τ + 7 ≤ n)
    {P Q u Rw a : Wd m} (hW : P ++ (u ++ Rw) ++ Q ∈ T.Can i)
    (ha : a ∈ Rt T (i + 1)) (hfu : FracPower a u)
    (hlo : (n - (10 * τ + 6)) * a.length < u.length)
    (hup : u.length + 2 * (τ * a.length) ≤ n * a.length)
    (hmaxR : ∀ x : Wd m, x <+: Rw → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (u ++ x))
    (hRw : S72c.Bounded T (i + 1) (10 * τ + 4) Rw) :
    ∃ B : Wd m, B ∈ T.Can i ∧ cl1 T i B = cl1 T i (u ++ Rw) ∧
      S72c.Bounded T (i + 1) (15 * τ + 6) B ∧ PairBd T (i + 1) (27 * τ + 12) B := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS : T.SideFree i := T.sideFree_zero i h3
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  have e1 : (n - (10 * τ + 6)) * a.length + (10 * τ + 6) * a.length = n * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e2 : (10 * τ + 6) * a.length = 10 * (τ * a.length) + 6 * a.length := by ring
  have e3 : (14 * τ + 7) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hn
  have e4 : (14 * τ + 7) * a.length = 14 * (τ * a.length) + 7 * a.length := by ring
  have hτa : a.length ≤ τ * a.length := Nat.le_mul_of_pos_left _ hτ
  have hu3 : 3 * (τ * a.length) + a.length < u.length := by omega
  have hfree : ∀ {D x c : Wd m}, T.Free i D → x <:+: D → c ∈ Rt T (i + 1) → FracPower c x →
      x.length < τ * c.length :=
    fun hD hx hc hf => short_of_tfree T hC hD _ hc _ hx hf
  obtain ⟨G', D₁, D₃, tri, eG, ecan⟩ := h12 i hi _ (P ++ (u ++ Rw)) hW (List.prefix_append _ _)
  obtain ⟨fD₁, -, fD₃⟩ := hS D₁ [] D₃ tri
  obtain ⟨u₀, u₃, Rw', hu, hu₃, hG', hRw', hA', hor⟩ : ∃ u₀ u₃ Rw' : Wd m, u = u₀ ++ u₃ ∧
      u₃.length < τ * a.length ∧ G' = P ++ (u₀ ++ Rw') ∧ Rw' <+: Rw ∧
      u ++ Rw = u₀ ++ Rw' ++ D₁ ∧ (Rw' = [] ∨ u₃ = []) := by
    rcases List.append_eq_append_iff.mp eG with ⟨a', hG, hx⟩ | ⟨c', -, hD⟩
    · rcases List.append_eq_append_iff.mp hx with ⟨a'', ha', hR⟩ | ⟨c'', hu', hD⟩
      · refine ⟨u, [], a'', by simp, by simp only [List.length_nil]; omega, by rw [hG, ha'],
          ⟨D₁, hR.symm⟩, by rw [hR]; simp, Or.inr rfl⟩
      · have hc'' : c''.length < τ * a.length :=
          hfree fD₁ ⟨[], Rw, by rw [hD]; simp⟩ ha (S47.frac_sub hfu ⟨a', [], by rw [hu']; simp⟩)
        exact ⟨a', c'', [], hu', hc'', by rw [hG]; simp, List.nil_prefix, by rw [hu', hD]; simp,
          Or.inl rfl⟩
    · exfalso
      have := hfree fD₁ ⟨c', Rw, by rw [hD]; simp⟩ ha hfu
      omega
  have hGmem : P ++ (u₀ ++ Rw' ++ D₃) ∈ T.Can i := by
    have := T.can_mem i hi (P ++ (u ++ Rw))
    rw [ecan, hG'] at this
    simpa only [List.append_assoc] using this
  obtain ⟨E₂, E₃, S'', tri2, e5, e6⟩ := T.ih12_suffix h7 h12 (i := i)
    (by rw [Nat.add_zero]; exact hi) hGmem (List.suffix_append _ _)
  obtain ⟨-, fE₂, fE₃⟩ := hS [] E₂ E₃ tri2
  have hu₀l : u₀.length + u₃.length = u.length := by rw [hu, List.length_append]
  obtain ⟨u₂, hu₀, hS''⟩ : ∃ u₂ : Wd m, u₀ = E₂ ++ u₂ ∧ S'' = u₂ ++ (Rw' ++ D₃) := by
    have e5' : u₀ ++ (Rw' ++ D₃) = E₂ ++ S'' := by rw [← List.append_assoc]; exact e5
    rcases List.append_eq_append_iff.mp e5' with ⟨a', hE, -⟩ | ⟨c', hu', hS'⟩
    · exfalso
      have := hfree (x := u₀) fE₂ ⟨[], a', by rw [hE]; simp⟩ ha
        (S47.frac_sub hfu ⟨[], u₃, by rw [hu]; simp⟩)
      omega
    · exact ⟨c', hu', hS'⟩
  have hE₂ : E₂.length < τ * a.length :=
    hfree fE₂ (List.infix_refl _) ha (S47.frac_sub hfu ⟨[], u₂ ++ u₃, by rw [hu, hu₀]; simp⟩)
  have hu₂l : E₂.length + u₂.length = u₀.length := by rw [hu₀, List.length_append]
  have hD₁D₃ : T.cls i D₁ = T.cls i D₃ := by
    have hc := T.triAt_cls tri
    rw [T.cls_nil, mul_one] at hc
    exact hc
  have hX : T.can i (u ++ Rw) = E₃ ++ (u₂ ++ (Rw' ++ D₃)) := by
    have hcls : T.cls i (u ++ Rw) = T.cls i (u₀ ++ Rw' ++ D₃) := by
      rw [hA', T.cls_append, T.cls_append _ _ D₃, hD₁D₃]
    rw [(T.cls_eq_iff hi).mp hcls, e6, hS'']
  have hfu₂ : FracPower a u₂ := S47.frac_sub hfu ⟨E₂, u₃, by rw [hu, hu₀]⟩
  have hu₂big : (τ + 1) * a.length ≤ u₂.length := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨P₀, x, w, S₀, hE₃, hRD, hM⟩ :=
    (T.ctxS (i + 1) τ).exists_maxOcc ⟨a, ha, hfu₂⟩ E₃ (Rw' ++ D₃)
  obtain ⟨c, hc, hfc⟩ := hM.1
  have hca : c.length = a.length :=
    hC.root_length_eq ha hc hfu₂ (S47.frac_sub hfc ⟨x, w, rfl⟩) hu₂big
  have hx : x.length < τ * a.length := by
    rw [← hca]
    exact hfree fE₃ ⟨P₀, [], by rw [hE₃]; simp⟩ hc
      (S47.frac_sub hfc ⟨[], u₂ ++ w, by simp [List.append_assoc]⟩)
  have hw : w.length < τ * a.length := by
    by_cases hR0 : Rw' = []
    · rw [hR0, List.nil_append] at hRD
      rw [← hca]
      exact hfree fD₃ ⟨[], S₀, by rw [hRD]; simp⟩ hc
        (S47.frac_sub hfc ⟨x ++ u₂, [], by simp [List.append_assoc]⟩)
    · have hu₃0 : u₃ = [] := hor.resolve_left hR0
      rcases w with _ | ⟨y, w'⟩
      · simp only [List.length_nil]
        exact Nat.mul_pos (by omega) hal
      · exfalso
        obtain ⟨y', r', hr⟩ := List.exists_cons_of_ne_nil hR0
        have hy : y' = y := by
          rw [hr] at hRD
          simp only [List.cons_append, List.cons.injEq] at hRD
          exact hRD.1
        apply hmaxR [y] (List.IsPrefix.trans (⟨r', by rw [hr, hy]; rfl⟩ : [y] <+: Rw') hRw')
          (List.cons_ne_nil _ _)
        refine ⟨a, ha, ?_⟩
        have g := S47.frac_glue (c := a) (d := c) (x₁ := E₂) (x₂ := u₂) (y := [y]) hal hca.symm
          (S47.frac_sub hfu ⟨[], u₃, by rw [hu, hu₀]; simp⟩)
          (S47.frac_sub hfc ⟨x, w', by simp [List.append_assoc]⟩) (by omega)
        rw [hu, hu₃0, hu₀, List.append_nil]
        exact g
  have hXeq : T.can i (u ++ Rw) = P₀ ++ (x ++ u₂ ++ w) ++ S₀ := by
    rw [hX, hE₃, hRD]; simp only [List.append_assoc]
  have hũl : (x ++ u₂ ++ w).length < n * c.length := by
    rw [hca]
    simp only [List.length_append]
    omega
  obtain ⟨c', hc', hc'l, v, hv⟩ := hC.exists_compl hc hfc hũl.le
  have hXmem : P₀ ++ (x ++ u₂ ++ w) ++ S₀ ∈ (T.ctxS (i + 1) τ).Can := by
    rw [← hXeq]; exact T.can_mem i hi _
  have hτu : (T.ctxS (i + 1) τ).τ * c'.length ≤ (x ++ u₂ ++ w).length := by
    show τ * c'.length ≤ _
    rw [hc'l, hca]; simp only [List.length_append]; omega
  have hhi' : (x ++ u₂ ++ w).length < (T.ctxS (i + 1) τ).n * c'.length := by
    rw [hc'l]; exact hũl
  have sP₀ : S47.Short (T.ctxS (i + 1) τ) τ P₀ :=
    (short_of_tfree T hC fE₃).infix ⟨[], x, by rw [hE₃]; simp⟩
  have sS₀ : S47.Short (T.ctxS (i + 1) τ) (10 * τ + 4 + 1 + τ) S₀ := by
    have h1 := ((short_of_bounded T hC hRw).infix hRw'.isInfix).append (short_of_tfree T hC fD₃)
    exact h1.infix ⟨w, [], by rw [hRD]; simp⟩
  have hcls : cl1 T i (T.can i (P₀ ++ v ++ S₀)) = cl1 T i (u ++ Rw) := by
    rw [cl1_of_cls T (T.cls_can hi _), cl1_append, cl1_append, cl1_compl T hv hc',
      ← cl1_append, ← cl1_append, ← hXeq, cl1_of_cls T (T.cls_can hi _)]
  refine ⟨T.can i (P₀ ++ v ++ S₀), T.can_mem i hi _, hcls, ?_⟩
  rcases S47.turn_cases hC le_rfl hcl hXmem hM hc' hv hτu with
    ⟨L', D₁t, D₂t, D₃t, v', E₁t, E₂t, E₃t, R', T2, hv'⟩ | ⟨L', Q₁, Q₂, Q₃, R', hres, hL', hR', sm⟩
  ·
    have hvl := hv.length
    have hvl2 := T2.length_v
    have key : ((v'.length : ℕ) : ℚ) + 2 * ((T.ctxS (i + 1) τ).S * c'.length) ≤
        ((14 * τ + 6 : ℕ) : ℚ) * c'.length := by
      have hn' : (T.ctxS (i + 1) τ).n = n := rfl
      have hS' : (T.ctxS (i + 1) τ).S = τ := rfl
      rw [hn'] at hvl
      rw [hS']
      have hk : v'.length + 2 * (τ * c'.length) ≤ (14 * τ + 6) * c'.length := by
        rw [hc'l, hca] at hvl ⊢
        have e7 : (14 * τ + 6) * a.length = 14 * (τ * a.length) + 6 * a.length := by ring
        simp only [List.length_append] at hvl
        omega
      exact_mod_cast hk
    have bX : S47.Bounded (T.ctxS (i + 1) τ) ((τ + τ : ℕ) : ℚ) (L' ++ D₃t) :=
      ((sP₀.infix ⟨[], D₁t, by rw [T2.hL]; simp⟩).append (S47.side_short hC T2.side_D₃)).bounded
    have bZ : S47.Bounded (T.ctxS (i + 1) τ) ((τ + (10 * τ + 4 + 1 + τ) : ℕ) : ℚ) (E₃t ++ R') :=
      ((S47.side_short hC T2.side_E₃).append (sS₀.infix ⟨E₂t, [], by rw [T2.hR]; simp⟩)).bounded
    have hb := type2_core' hC hXmem hM hc' hv hhi' hτu T2 hv' key (List.suffix_refl _)
      (List.prefix_refl _) bX bZ
    have e8 : T.can i (P₀ ++ v ++ S₀) = (L' ++ D₃t) ++ v' ++ (E₃t ++ R') := by
      have := T2.hres
      simp only [List.append_assoc] at this ⊢
      exact this
    rw [e8]
    have hτ0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    have hSτ : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
    refine ⟨bounded_of_S47 T hb ?_, ?_⟩
    · push_cast
      rw [hSτ]
      refine max_le (by linarith) (max_le (by linarith) (by linarith))
    · refine pairBd_of_split fun c₀ hc₀ w₁ w₂ x₁ x₂ hw12 h1 h2 f1 f2 => ?_
      have hp := type2_pair hC hXmem hM hc' hv hhi' hτu T2 hv' key (Nat.cast_nonneg _)
        (by push_cast; linarith) (by push_cast; rw [hSτ]; linarith) bX bZ hc₀ hw12 h1 h2 f1 f2
      rw [hSτ] at hp
      have hq : ((x₁.length + x₂.length : ℕ) : ℚ) ≤ (((27 * τ + 12) * c₀.length : ℕ) : ℚ) := by
        have hcq : (0 : ℚ) ≤ c₀.length := Nat.cast_nonneg _
        push_cast at hp ⊢
        nlinarith
      exact_mod_cast hq
  ·
    have e8 : T.can i (P₀ ++ v ++ S₀) = L' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R' := hres
    rw [e8]
    have hU := (sP₀.infix hL'.isInfix).append sm.short
    have hV := sS₀.infix hR'.isInfix
    have h1 := hU.append hV
    refine ⟨bounded_of_short T h1 ?_, (pairBd_of_short2 T hU hV ?_).mono ?_⟩
    · show τ + (3 * τ + 1) + (10 * τ + 4 + 1 + τ) ≤ 15 * τ + 6
      omega
    · show τ + (3 * τ + 1) ≤ 10 * τ + 4 + 1 + τ
      omega
    · show τ + (3 * τ + 1) + 2 * (10 * τ + 4 + 1 + τ) ≤ 27 * τ + 12
      omega

end S72e

end BurnsideOdd
