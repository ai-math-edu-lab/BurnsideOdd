import BurnsideOdd.InvTurn

namespace BurnsideOdd

namespace Seam69

open Classical S47 S47h S47i

variable {α : Type*} {C : RankCtx α}

abbrev pw (C : RankCtx α) (a : List α) : List α := (List.replicate C.n a).flatten

theorem phase (hC : C.Axioms) (hn : 1 ≤ C.n) {b x y : List α} {M : ℕ} (hb : b ∈ C.Root)
    (hxy : x ++ y <+: (List.replicate M b).flatten) (hl : b.length ≤ y.length) :
    x ++ pw C (y.take b.length) = pw C b ++ x := by
  have hlen : (y.take b.length).length = b.length := by
    rw [List.length_take]; omega
  have hpos : 0 < (y.take b.length).length := by rw [hlen]; exact root_pos hC hb
  have hxu : x ++ y.take b.length <+: (List.replicate M b).flatten :=
    ((List.prefix_append_right_inj x).mpr (List.take_prefix _ _)).trans hxy
  have hu : y.take b.length <+: pw C (y.take b.length) := by
    obtain ⟨k, hk⟩ : ∃ k, C.n = k + 1 := ⟨C.n - 1, by omega⟩
    unfold pw
    rw [hk, List.replicate_succ, List.flatten_cons]
    exact List.prefix_append _ _
  exact shift_pow_n hlen hpos hxu hu le_rfl

theorem cls_phase (hC : C.Axioms) (hn : 1 ≤ C.n) {b x y : List α} {M : ℕ} (hb : b ∈ C.Root)
    (hxy : x ++ y <+: (List.replicate M b).flatten) (hl : b.length ≤ y.length) :
    C.cls (pw C b) = C.cls x * C.cls (pw C (y.take b.length)) * (C.cls x)⁻¹ := by
  have h := congrArg C.cls (phase hC hn hb hxy hl)
  rw [hC.cls_append, hC.cls_append] at h
  rw [h]
  group

theorem cls_turnG (hC : C.Axioms) {X Y L u R a v : List α} (t : TurnG C X Y L u R a v) :
    C.cls Y = C.cls L * (C.cls (pw C a))⁻¹ * (C.cls L)⁻¹ * C.cls X := by
  rw [t.hB, hC.can_cls, t.hA]
  simp only [hC.cls_append]
  rw [cls_complG hC t.compl]
  group

theorem cls_turn_anchor (hC : C.Axioms) (hn : 1 ≤ C.n) {X Y L u R a v u₁ u₂ u₃ : List α}
    (t : TurnG C X Y L u R a v) (hu : u = u₁ ++ u₂ ++ u₃) (hl : a.length ≤ u₂.length) :
    C.cls Y = C.cls (L ++ u₁) * (C.cls (pw C (u₂.take a.length)))⁻¹ *
      (C.cls (L ++ u₁))⁻¹ * C.cls X := by
  obtain ⟨N, hN⟩ := compl_prefix t.compl
  have hxy : u₁ ++ u₂ <+: (List.replicate N a).flatten := by
    refine List.IsPrefix.trans ?_ hN
    rw [hu]; exact List.prefix_append _ _
  rw [cls_turnG hC t, cls_phase hC hn t.root hxy hl, hC.cls_append]
  group

def AnchorL (k₁ k₂ : ℕ) (X Y Z L u a P w b : List α) : Prop :=
  ∃ u₁ u₂ u₃ w₁ w₂ w₃ M₀ R₀ Yp Zs : List α,
    u = u₁ ++ u₂ ++ u₃ ∧ w = w₁ ++ w₂ ++ w₃ ∧
    X = L ++ u₁ ++ u₂ ++ M₀ ++ w₂ ++ R₀ ∧ P ++ w₁ = L ++ u₁ ++ u₂ ++ M₀ ∧
    Y = Yp ++ w₂ ++ R₀ ∧ Z = L ++ u₁ ++ u₂ ++ Zs ∧
    u.length < u₂.length + k₁ * a.length ∧ w.length < w₂.length + k₂ * b.length

def Corr (C : RankCtx α) (k : ℕ) (Z W u a : List α) : Prop :=
  ∃ L' u' R' a' v', TurnG C Z W L' u' R' a' v' ∧ a'.length = a.length ∧
    u.length < u'.length + k * a.length

theorem corr_occ (hC : C.Axioms) {Y Yp y₂ R₀ b : List α} (hY : Y = Yp ++ y₂ ++ R₀)
    (hYc : Y ∈ C.Can) (hb : b ∈ C.Root) (hf : FracPower b y₂)
    (hl : (C.τ + 1) * b.length ≤ y₂.length) :
    ∃ P₀ x z S₀ b' v', Yp = P₀ ++ x ∧ R₀ = z ++ S₀ ∧
      TurnG C Y (C.can (P₀ ++ v' ++ S₀)) P₀ (x ++ y₂ ++ z) S₀ b' v' ∧ b'.length = b.length := by
  obtain ⟨P₀, x, z, S₀, h1, h2, hM⟩ := C.exists_maxOcc ⟨b, hb, hf⟩ Yp R₀
  obtain ⟨c, hc, hfc⟩ := hM.1
  obtain ⟨b', hb', hb'c, v', hv'⟩ := exists_complG hC hc hfc
  have hcb : c.length = b.length :=
    hC.root_length_eq hb hc hf (frac_sub hfc ⟨x, z, rfl⟩) hl
  refine ⟨P₀, x, z, S₀, b', v', h1, h2, ⟨?_, hYc, hM, hb', hv', rfl⟩, by rw [hb'c, hcb]⟩
  rw [hY, h1, h2]
  simp only [List.append_assoc]

theorem square (hC : C.Axioms) (hn : 1 ≤ C.n) {k₁ k₂ : ℕ}
    {X Y Z L u R a v P w S b vw : List α}
    (tu : TurnG C X Y L u R a v) (tw : TurnG C X Z P w S b vw)
    (hA : AnchorL k₁ k₂ X Y Z L u a P w b)
    (hu : (C.τ + 1 + k₁) * a.length ≤ u.length) (hw : (C.τ + 1 + k₂) * b.length ≤ w.length) :
    ∃ W, Corr C k₁ Z W u a ∧ Corr C k₂ Y W w b := by
  obtain ⟨u₁, u₂, u₃, w₁, w₂, w₃, M₀, R₀, Yp, Zs, eu, ew, eX, ePw, eY, eZ, lu, lw⟩ := hA
  have hal := root_pos hC tu.root
  have hbl := root_pos hC tw.root
  have e1 : (C.τ + 1 + k₁) * a.length = (C.τ + 1) * a.length + k₁ * a.length := by ring
  have e2 : (C.τ + 1 + k₂) * b.length = (C.τ + 1) * b.length + k₂ * b.length := by ring
  have hu₂ : (C.τ + 1) * a.length ≤ u₂.length := by omega
  have hw₂ : (C.τ + 1) * b.length ≤ w₂.length := by omega
  have ea : a.length ≤ (C.τ + 1) * a.length := Nat.le_mul_of_pos_left _ (by omega)
  have eb : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
  have hfu₂ : FracPower a u₂ := frac_sub (compl_fracPower tu.compl) ⟨u₁, u₃, eu.symm⟩
  have hfw₂ : FracPower b w₂ := frac_sub (compl_fracPower tw.compl) ⟨w₁, w₃, ew.symm⟩
  have hYc : Y ∈ C.Can := by rw [tu.hB]; exact hC.can_mem _
  have hZc : Z ∈ C.Can := by rw [tw.hB]; exact hC.can_mem _
  obtain ⟨P₀, x, z, S₀, b', vw', hP₀, hR₀, tw', hb'⟩ := corr_occ hC eY hYc tw.root hfw₂ hw₂
  obtain ⟨L₁, x', z', R₁, a', v', hL₁, hZs, tu', ha'⟩ :=
    corr_occ hC (Yp := L ++ u₁) (by rw [eZ]) hZc tu.root hfu₂ hu₂
  refine ⟨C.can (P₀ ++ vw' ++ S₀), ⟨L₁, x' ++ u₂ ++ z', R₁, a', v', ?_, ha', ?_⟩,
    ⟨P₀, x ++ w₂ ++ z, S₀, b', vw', tw', hb', ?_⟩⟩
  ·
    have hW : C.can (L₁ ++ v' ++ R₁) = C.can (P₀ ++ vw' ++ S₀) := by
      apply hC.can_eq_of_cls
      have c1 := cls_turn_anchor hC hn tw' rfl (by rw [hb']; omega)
      have c2 := cls_turn_anchor hC hn tu' rfl (by rw [ha']; omega)
      have c3 := cls_turn_anchor hC hn tu eu (by omega)
      have c4 := cls_turn_anchor hC hn tw ew (by omega)
      rw [hC.can_cls] at c1 c2
      rw [c1, c2, hb', ha', hP₀.symm, hL₁.symm, c4, ePw, c3]
      have hX : C.cls X = C.cls (L ++ u₁ ++ u₂ ++ M₀) * C.cls (w₂ ++ R₀) := by
        rw [← hC.cls_append, eX]; simp only [List.append_assoc]
      have hYY : C.cls Y = C.cls Yp * C.cls (w₂ ++ R₀) := by
        rw [← hC.cls_append, eY]; simp only [List.append_assoc]
      have hYp : C.cls Yp = C.cls Y * (C.cls (w₂ ++ R₀))⁻¹ := by
        rw [hYY]; group
      rw [hYp, c3, hX]
      group
    rw [← hW]; exact tu'
  · simp only [List.length_append]
    omega
  · simp only [List.length_append]
    omega

theorem type2_core' (hC : C.Axioms) {κ : ℚ} {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hhi : u.length < C.n * a.length)
    (hτu : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    (key : (v'.length : ℚ) + 2 * (C.S * a.length) ≤ κ * a.length)
    {X Z : List α} {kX kZ : ℚ} (hX : X <:+ L' ++ D₃) (hZ : Z <+: E₃ ++ R')
    (bX : Bounded C kX X) (bZ : Bounded C kZ Z) :
    Bounded C (max κ (max (kX + C.τ + 1) (kZ + C.τ + 1))) (X ++ v' ++ Z) := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvl := hv.length
  have hvl2 := T.length_v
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
    have := hC.root_length_eq hc hb hyc (frac_sub hv'f hyv) hl
    rw [hbl] at this
    exact this.symm
  intro c hc x hx hf
  have hcl := root_pos hC hc
  have c0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have cS : (0 : ℚ) ≤ C.S * c.length := by positivity
  have viaK : ∀ (k : ℕ), c.length = a.length → k ≤ v'.length + 2 * (C.S * a.length) →
      (k : ℚ) ≤ M * c.length := by
    intro k hca hk
    have h1 : (k : ℚ) ≤ v'.length + 2 * (C.S * a.length) := by exact_mod_cast hk
    have h2 := cast_mul_le m1 c.length
    rw [hca] at h2
    rw [hca]
    linarith
  rcases infix3_cases hx with h | h | h | ⟨x₁, x₂, rfl, h1, h2⟩ | ⟨x₂, x₃, rfl, h2, h3⟩ |
      ⟨x₁, x₃, rfl, h1, h3⟩
  · have := bX c hc x h hf
    have := cast_mul_le (le_trans (by linarith) m2 : kX ≤ M) c.length
    linarith
  · by_cases hl : (C.τ + 1) * c.length ≤ x.length
    · exact viaK _ (hlenA c hc x hf h hl) (by have := h.length_le; omega)
    · have h1 : (x.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x.length < (C.τ + 1) * c.length)
      have := cast_mul_le m2 c.length
      have h0 := bX c hc [] List.nil_infix ⟨0, List.nil_infix⟩
      simp only [List.length_nil, Nat.cast_zero] at h0
      linarith
  · have := bZ c hc x h hf
    have := cast_mul_le (le_trans (by linarith) m3 : kZ ≤ M) c.length
    linarith
  ·
    have hf2 : FracPower c x₂ := frac_sub hf ⟨x₁, [], by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have hca := hlenA c hc x₂ hf2 h2.isInfix hl
      obtain ⟨y, hy⟩ := h2
      have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      have hg := frac_glue (d := winv C.inv a) hcl (by rw [hca, hbl]) hf (by rw [hy]; exact hv'f)
        (by omega)
      have hfr : C.IsFrac (x₁ ++ v') := ⟨c, hc, by rw [← hy, ← List.append_assoc]; exact hg⟩
      have hs := hC.no_swallow ha hA hmax hv hτu hhi T hv' (h1.trans hX) hfr
      have := congrArg List.length hy
      rw [List.length_append] at this
      exact viaK _ hca (by rw [List.length_append]; omega)
    · have h1' : (x₂.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x₂.length < (C.τ + 1) * c.length)
      have b1 := bX c hc x₁ h1.isInfix (frac_sub hf ⟨[], x₂, by simp⟩)
      have := cast_mul_le m2 c.length
      rw [List.length_append, Nat.cast_add]
      linarith
  ·
    have hf2 : FracPower c x₂ := frac_sub hf ⟨[], x₃, by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have hca := hlenA c hc x₂ hf2 h2.isInfix hl
      obtain ⟨p, hp⟩ := h2
      have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      have hg := frac_glue (c := winv C.inv a) (d := c) (x₁ := p) (x₂ := x₂) (y := x₃)
        (by rw [hbl]; exact (root_pos hC ha)) (by rw [hca, hbl]) (by rw [hp]; exact hv'f) hf
        (by rw [hbl, ← hca]; omega)
      have hfr : C.IsFrac (v' ++ x₃) := ⟨winv C.inv a, hb, by rw [← hp]; exact hg⟩
      have hs := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' (h3.trans hZ) hfr
      have := congrArg List.length hp
      rw [List.length_append] at this
      exact viaK _ hca (by rw [List.length_append]; omega)
    · have h1' : (x₂.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x₂.length < (C.τ + 1) * c.length)
      have b1 := bZ c hc x₃ h3.isInfix (frac_sub hf ⟨x₂, [], by simp⟩)
      have := cast_mul_le m3 c.length
      rw [List.length_append, Nat.cast_add]
      linarith
  ·
    have hfv : FracPower c v' := frac_sub hf ⟨x₁, x₃, rfl⟩
    have hl : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by rw [hbl]; exact hv'
    have hca : c.length = a.length := by
      have := hC.root_length_eq hb hc hv'f hfv hl
      rw [hbl] at this
      exact this
    have hfr1 : C.IsFrac (x₁ ++ v') := ⟨c, hc, frac_sub hf ⟨[], x₃, rfl⟩⟩
    have hfr2 : C.IsFrac (v' ++ x₃) := ⟨c, hc, frac_sub hf ⟨x₁, [], by simp⟩⟩
    have hs1 := hC.no_swallow ha hA hmax hv hτu hhi T hv' (h1.trans hX) hfr1
    have hs2 := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' (h3.trans hZ) hfr2
    exact viaK _ hca (by simp only [List.length_append]; omega)

theorem bnd_turn (hC : C.Axioms) (hS : C.S ≤ C.τ) {K : ℚ} {Z W L u R a v : List α}
    (hZ : Z ∈ SCan C (K + eps C)) (t : TurnG C Z W L u R a v)
    (hq : (9 * C.τ + 5) * a.length ≤ u.length)
    (hK : K + eps C + 2 * C.τ + 1 ≤ (C.n : ℚ) - 7 * C.τ - 3) :
    W ∈ SCan C ((C.n : ℚ) - 7 * C.τ - 3) := by
  have ha := t.root
  have hal := root_pos hC ha
  have hτ1 := hC.tau_pos ha
  have hA : L ++ u ++ R ∈ C.Can := t.hA ▸ t.can
  have hb : (u.length : ℚ) ≤ (K + eps C) * a.length :=
    hZ.2 a ha u ⟨L, R, t.hA.symm⟩ (compl_fracPower t.compl)
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hap : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
  have hrange : u.length + 2 * (C.τ * a.length) ≤ C.n * a.length := by
    have h1 := cast_mul_le (show K + eps C + 2 * C.τ ≤ (C.n : ℚ) by unfold eps at hK ⊢; linarith)
      a.length
    have : ((u.length + 2 * (C.τ * a.length) : ℕ) : ℚ) ≤ ((C.n * a.length : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  have hτa : 0 < C.τ * a.length := Nat.mul_pos (by omega) hal
  have hhi : u.length < C.n * a.length := by omega
  have hvl : C.IsCompl a u v := by
    rcases t.compl with h | h
    · exact h
    · have := h.length; omega
  have hτu : C.τ * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hq
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ :=
    hC.lemma_4_25 a ha L u R v hA t.max hvl hτu hrange
  have hcost := hC.cost_remainder ha hvl T
  have hlen := hvl.length
  have hlv := T.length_v
  have c1 : (u.length : ℚ) + v.length = C.n * a.length := by exact_mod_cast hlen
  have c2 : (v.length : ℚ) < v'.length + 2 * (C.S * a.length) := by exact_mod_cast hcost
  have c3 : (v.length : ℚ) = D₂.length + v'.length + E₁.length := by exact_mod_cast hlv
  have c4 : ((9 * C.τ + 5 : ℕ) : ℚ) * a.length ≤ u.length := by exact_mod_cast hq
  push_cast at c4
  have cS := cast_mul_le hS' a.length
  have hv' : (C.τ + 1) * a.length ≤ v'.length := by
    have h1 := cast_mul_le (show (C.τ : ℚ) + 1 ≤ C.n - (K + eps C) - 2 * C.τ by
      unfold eps at hK ⊢; linarith) a.length
    have : (((C.τ + 1) * a.length : ℕ) : ℚ) ≤ v'.length := by
      push_cast; nlinarith
    exact_mod_cast this
  have key : (v'.length : ℚ) + 2 * (C.S * a.length) ≤ ((C.n : ℚ) - 7 * C.τ - 3) * a.length := by
    have : (0 : ℚ) ≤ D₂.length := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ E₁.length := Nat.cast_nonneg _
    nlinarith
  refine ⟨by rw [t.hB]; exact hC.can_mem _, ?_⟩
  have bZ0 := hZ.2
  have bL : Bounded C (K + eps C) L' := bZ0.infix ⟨[], D₁ ++ u ++ R, by rw [t.hA, T.hL]; simp⟩
  have bR : Bounded C (K + eps C) R' := bZ0.infix ⟨L ++ u ++ E₂, [], by rw [t.hA, T.hR]; simp⟩
  have bX : Bounded C (K + eps C + C.S) (L' ++ D₃) := bL.append (side_short hC T.side_D₃).bounded
  have bZ : Bounded C (C.S + (K + eps C)) (E₃ ++ R') := (side_short hC T.side_E₃).bounded.append bR
  have h := type2_core' hC hA t.max ha hvl hhi hτu T hv' key
    (List.suffix_refl _) (List.prefix_refl _) bX bZ
  rw [t.hB, T.hres]
  have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    simp only [List.append_assoc]
  rw [e]
  refine h.mono (max_le le_rfl (max_le ?_ ?_)) <;> unfold eps at hK ⊢ <;> linarith

inductive SRun (C : RankCtx α) (κ : ℚ) (m : ℕ) : Bool → List α → List α → ℕ → Prop
  | stop {b : Bool} {Z : List α} : Z ∈ SCan C (thr C κ m b) → SRun C κ m b Z Z 0
  | step {b : Bool} {Z Z' E P w S a v : List α} {k : ℕ} : SeamAt C (thr C κ m b) Z P w S →
      TurnG C Z Z' P w S a v →
      (Z' ∈ SCan C (κ + eps C) ∨ ((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length) →
      SRun C κ m false Z' E k → SRun C κ m b Z E (k + 1)

namespace SRun

variable {κ : ℚ} {m : ℕ}

theorem ofRunS (hm : 2 * C.τ + 1 ≤ m) {b : Bool} {L' Qa Qb R' E : List α}
    (h : RunS C κ m b L' Qa Qb R' E) : ∃ k, SRun C κ m b (L' ++ (Qa ++ Qb) ++ R') E k := by
  induction h with
  | stop hZ => exact ⟨0, SRun.stop hZ⟩
  | last hs ht _ _ _ _ _ _ hB =>
    exact ⟨1, SRun.step hs ht (Or.inl hB) (SRun.stop (scan_mono (thr_ge hm _ false) hB))⟩
  | next hs ht _ _ _ _ _ _ hbnd hres _ _ _ _ _ _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, SRun.step hs ht (Or.inr hbnd) (by rw [hres]; exact hk)⟩

theorem toRun {b : Bool} {Z E : List α} {k : ℕ} (h : SRun C κ m b Z E k) : Run C κ m b Z E := by
  induction h with
  | stop hZ => exact Run.stop hZ
  | step hs ht _ _ ih => exact Run.step hs ht ih

theorem det (hC : C.Axioms) (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ) (hm : 2 * C.τ + 1 ≤ m) {b : Bool}
    {Z E E' : List α} {k k' : ℕ} (h : SRun C κ m b Z E k) (h' : SRun C κ m b Z E' k') :
    E = E' :=
  Run.det hC (thr_tau hκ hm) h.toRun h'.toRun

theorem stopped {b : Bool} {Z E : List α} {k : ℕ} (hZ : Z ∈ SCan C (thr C κ m b))
    (h : SRun C κ m b Z E k) : E = Z ∧ k = 0 := by
  cases h with
  | stop _ => exact ⟨rfl, rfl⟩
  | step hs _ _ _ => exact absurd hZ hs.not_mem

theorem end_mem (hm : 2 * C.τ + 1 ≤ m) {b : Bool} {Z E : List α} {k : ℕ}
    (h : SRun C κ m b Z E k) : E ∈ SCan C (κ + m) :=
  h.toRun.end_mem hm

theorem seam_meas (hC : C.Axioms) (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ) (hm : 2 * C.τ + 1 ≤ m)
    {b : Bool} {Z Z' P w S a v : List α} (hs : SeamAt C (thr C κ m b) Z P w S)
    (ht : TurnG C Z Z' P w S a v) :
    (C.τ + 1) * a.length ≤ w.length ∧ thr C κ m b * a.length < w.length :=
  big_root hC (thr_tau hκ hm b) hs.2.2.1 ht.root (compl_fracPower ht.compl)

theorem path (hC : C.Axioms) (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ) (hm : 2 * C.τ + 1 ≤ m) {b : Bool}
    {Z E : List α} {k : ℕ} (h : SRun C κ m b Z E k) :
    Relation.ReflTransGen (fun X Y => ∃ q, κ + eps C < q ∧ TurnGR C X Y q) Z E := by
  induction h with
  | stop _ => exact Relation.ReflTransGen.refl
  | @step b Z Z' E P w S a v k hs ht _ _ ih =>
    refine Relation.ReflTransGen.head ⟨(w.length : ℚ) / a.length, ?_, ?_⟩ ih
    · obtain ⟨-, h2⟩ := seam_meas hC hκ hm hs ht
      have hal : (0 : ℚ) < a.length := by exact_mod_cast root_pos hC ht.root
      rw [lt_div_iff₀ hal]
      have := cast_mul_le (thr_ge hm κ b) a.length
      linarith
    · refine ⟨P, w, S, a, v, ht, ?_, rfl⟩
      intro h0
      have := (seam_meas hC hκ hm hs ht).1
      have hal := root_pos hC ht.root
      rw [h0] at this
      simp only [List.length_nil] at this
      have : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
      omega

end SRun

theorem seam_other {θ : ℚ} {X P w S L u R a : List α} (hs : SeamAt C θ X P w S)
    (hX : X = L ++ u ++ R) (hM : C.MaxOcc L u R) (hne : ¬ (L = P ∧ u = w)) (ha : a ∈ C.Root)
    (hf : FracPower a u) : (u.length : ℚ) ≤ θ * a.length := by
  by_contra h
  exact hne (hs.2.2.2 L u R hX hM ⟨a, ha, hf, by linarith⟩)

theorem same_occ (hC : C.Axioms) {X Y Y' L u R a v P w S b vw : List α}
    (t : TurnG C X Y L u R a v) (t' : TurnG C X Y' P w S b vw) (h : L = P ∧ u = w)
    (hl : (C.τ + 1) * a.length ≤ u.length) : Y = Y' := by
  obtain ⟨rfl, rfl⟩ := h
  have hR : R = S := List.append_cancel_left (t.hA.symm.trans t'.hA)
  subst hR
  exact TurnG.det hC t t' hl

theorem srun_flags (hC : C.Axioms) {κ : ℚ} {m : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hm : 2 * C.τ + 1 ≤ m) {b₁ b₂ : Bool} {Z E₁ E₂ : List α} {k₁ k₂ : ℕ}
    (h₁ : SRun C κ m b₁ Z E₁ k₁) (h₂ : SRun C κ m b₂ Z E₂ k₂) :
    Relation.ReflTransGen (fun X Y => ∃ q, κ + eps C < q ∧ TurnGR C X Y q) E₁ E₂ ∨
    Relation.ReflTransGen (fun X Y => ∃ q, κ + eps C < q ∧ TurnGR C X Y q) E₂ E₁ := by
  cases h₁ with
  | stop hZ => exact Or.inl (h₂.path hC hκ hm)
  | @step _ _ Z₁ _ P₁ w₁ S₁ a₁ v₁ _ hs₁ ht₁ _ hr₁ =>
    cases h₂ with
    | stop _ => exact Or.inr ((SRun.step hs₁ ht₁ ‹_› hr₁).path hC hκ hm)
    | @step _ _ Z₂ _ P₂ w₂ S₂ a₂ v₂ _ hs₂ ht₂ _ hr₂ =>
      have m₁ := SRun.seam_meas hC hκ hm hs₁ ht₁
      have m₂ := SRun.seam_meas hC hκ hm hs₂ ht₂
      have hpos : P₁ = P₂ ∧ w₁ = w₂ := by
        rcases le_total (thr C κ m b₁) (thr C κ m b₂) with hle | hle
        · obtain ⟨e1, e2⟩ := hs₁.2.2.2 P₂ w₂ S₂ hs₂.1 hs₂.2.1
            ⟨a₂, ht₂.root, compl_fracPower ht₂.compl,
              lt_of_le_of_lt (cast_mul_le hle a₂.length) m₂.2⟩
          exact ⟨e1.symm, e2.symm⟩
        · exact hs₂.2.2.2 P₁ w₁ S₁ hs₁.1 hs₁.2.1
            ⟨a₁, ht₁.root, compl_fracPower ht₁.compl,
              lt_of_le_of_lt (cast_mul_le hle a₁.length) m₁.2⟩
      have hZ : Z₁ = Z₂ := same_occ hC ht₁ ht₂ hpos m₁.1
      subst hZ
      have := SRun.det hC hκ hm hr₁ hr₂
      subst this
      exact Or.inl Relation.ReflTransGen.refl

theorem srun_corr (hC : C.Axioms) {κ : ℚ} {m : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hm : 2 * C.τ + 1 ≤ m) {b : Bool} {Y E W P₀ w' S₀ b' v' : List α} {k : ℕ}
    (h : SRun C κ m b Y E k) (t : TurnG C Y W P₀ w' S₀ b' v')
    (hbig : thr C κ m b * b'.length < w'.length) :
    ∃ k', k = k' + 1 ∧ SRun C κ m false W E k' := by
  cases h with
  | stop hY =>
    exfalso
    have := hY.2 b' t.root w' ⟨P₀, S₀, t.hA.symm⟩ (compl_fracPower t.compl)
    linarith
  | @step _ _ Z' _ P w S a v k' hs ht _ hr =>
    have hpos := hs.2.2.2 P₀ w' S₀ t.hA t.max ⟨b', t.root, compl_fracPower t.compl, hbig⟩
    have hl := (big_root hC (thr_tau hκ hm b) ⟨b', t.root, compl_fracPower t.compl, hbig⟩
      t.root (compl_fracPower t.compl)).1
    have := same_occ hC t ht hpos hl
    subst this
    exact ⟨k', rfl, hr⟩

def PBase (C : RankCtx α) : List α → List α → Prop :=
  Relation.ReflTransGen (fun X Y => ∃ q, 9 * (C.τ : ℚ) + 5 ≤ q ∧ TurnGR C X Y q)

def DescG (C : RankCtx α) (E F : List α) : Prop :=
  ∃ V ∈ SCan C ((C.n : ℚ) - 7 * C.τ - 3), PBase C E V ∧ PBase C F V

theorem DescG.symm {E F : List α} (h : DescG C E F) : DescG C F E := by
  obtain ⟨V, hV, h1, h2⟩ := h
  exact ⟨V, hV, h2, h1⟩

theorem pBase_step (hC : C.Axioms) {X Y L u R a v : List α} (t : TurnG C X Y L u R a v)
    (h : (9 * (C.τ : ℚ) + 5) * a.length ≤ u.length) : PBase C X Y := by
  have hal : (0 : ℚ) < a.length := by exact_mod_cast root_pos hC t.root
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  refine Relation.ReflTransGen.single ⟨(u.length : ℚ) / a.length, ?_, L, u, R, a, v, t, ?_, rfl⟩
  · rw [le_div_iff₀ hal]; exact h
  · intro h0
    rw [h0] at h
    simp only [List.length_nil, Nat.cast_zero] at h
    nlinarith

theorem pBase_of_path {κ : ℚ} (hBase : 9 * (C.τ : ℚ) + 5 ≤ κ + eps C) {Z E : List α}
    (h : Relation.ReflTransGen (fun X Y => ∃ q, κ + eps C < q ∧ TurnGR C X Y q) Z E) :
    PBase C Z E := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨q, hq, ht⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨q, by linarith, ht⟩

theorem corr_q {k : ℕ} {Z W u a : List α} (h : Corr C k Z W u a) :
    ∃ L' u' R' a' v', TurnG C Z W L' u' R' a' v' ∧ a'.length = a.length ∧
      (u.length : ℚ) - k * a.length < u'.length := by
  obtain ⟨L', u', R', a', v', t, ha, hl⟩ := h
  refine ⟨L', u', R', a', v', t, ha, ?_⟩
  have : ((u.length : ℕ) : ℚ) < ((u'.length + k * a.length : ℕ) : ℚ) := by exact_mod_cast hl
  push_cast at this
  linarith

theorem lt_of_coef {c₁ c₂ x : ℚ} {n : ℕ} (h : c₁ ≤ c₂) (hx : c₂ * n < x) : c₁ * n < x :=
  lt_of_le_of_lt (cast_mul_le h n) hx

theorem le_of_coef {c₁ c₂ x : ℚ} {n : ℕ} (h : c₁ ≤ c₂) (hx : c₂ * n ≤ x) : c₁ * n ≤ x :=
  le_trans (cast_mul_le h n) hx

theorem nat_lt_of_coef {k : ℕ} {c x : ℚ} {n : ℕ} (h : (k : ℚ) ≤ c) (hx : c * n < x) :
    ((k * n : ℕ) : ℚ) < x := by
  push_cast; exact lt_of_coef h hx

theorem nat_le_of_coef {k : ℕ} {c : ℚ} {n x : ℕ} (h : (k : ℚ) ≤ c) (hx : c * n < x) :
    k * n ≤ x := by
  have := nat_lt_of_coef h hx
  have : k * n < x := by exact_mod_cast this
  omega

theorem range_of {u a : List α} {c : ℚ} (h : (u.length : ℚ) ≤ c * a.length)
    (hc : c + 2 * C.τ ≤ C.n) : u.length + 2 * (C.τ * a.length) ≤ C.n * a.length := by
  have h1 := cast_mul_le hc a.length
  have : ((u.length + 2 * (C.τ * a.length) : ℕ) : ℚ) ≤ ((C.n * a.length : ℕ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast this

end Seam69

end BurnsideOdd
