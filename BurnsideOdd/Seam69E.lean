import BurnsideOdd.Cut34

namespace BurnsideOdd

namespace Seam69

open Classical S47 S47h S47i

variable {α : Type*} {C : RankCtx α}

def Rel476 (C : RankCtx α) (A B : List α) : Prop :=
  (∃ q, (C.τ : ℚ) + 1 ≤ q ∧ TurnGR C A B q) ∨
  (∃ q, (C.n : ℚ) - (3 * C.τ + 1) < q ∧ TurnGR C B A q)

theorem rel476 (hC : C.Axioms) (hS : C.S ≤ C.τ) (hMid : IH10I C) (h424 : Lem424M C)
    (hn : 2 * C.τ + 2 + 2 * C.S ≤ C.n) {X Y L u R a v D : List α}
    (t : TurnG C X Y L u R a v) (hv : C.IsCompl a u v)
    (hu : (2 * C.τ + 2 + C.S) * a.length ≤ u.length) (hD : D ∈ C.Can) :
    Rel476 C (C.can (X ++ D)) (C.can (Y ++ D)) := by
  have hal := root_pos hC t.root
  have hap : (0 : ℚ) < a.length := by exact_mod_cast hal
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  rcases lemma_4_76 hC hMid h424 ⟨t.hA, t.can, t.max, t.root, hv, t.hB⟩ hD hu hn with
    ⟨Lt, ut, Rt, b, w, tG, hb, hl⟩ | ⟨P, ŵ, Q, c, w, tG, hc, hl⟩
  · left
    have hpos : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
    refine ⟨(ut.length : ℚ) / b.length, ?_, ⟨Lt, ut, Rt, b, w, tG, ?_, rfl⟩⟩
    · rw [hb, le_div_iff₀ hap]; exact_mod_cast hl
    · intro h0; rw [h0, List.length_nil] at hl; omega
  · right
    have hl' : ((C.n * a.length : ℕ) : ℚ) < ((ŵ.length + (C.τ + 1 + 2 * C.S) * a.length : ℕ) : ℚ) := by
      exact_mod_cast hl
    push_cast at hl'
    refine ⟨(ŵ.length : ℚ) / c.length, ?_, ⟨P, ŵ, Q, c, w, tG, ?_, rfl⟩⟩
    · rw [hc, lt_div_iff₀ hap]
      have := cast_mul_le hS' a.length
      nlinarith
    · intro h0; rw [h0] at hl; simp at hl
      have : C.n * a.length ≥ (2 * C.τ + 2 + 2 * C.S) * a.length := Nat.mul_le_mul_right _ hn
      have e : (2 * C.τ + 2 + 2 * C.S) * a.length = (C.τ + 1 + 2 * C.S) * a.length +
        (C.τ + 1) * a.length := by ring
      have : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
      omega

theorem anchorW_left (hC : C.Axioms) {X Y Z L u R a v P w S b vw L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' :
    List α} (tu : TurnG C X Y L u R a v) (tw : TurnG C X Z P w S b vw)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hlt : L.length < P.length)
    (hu : (C.τ + 2) * a.length ≤ u.length) (hw : (C.τ + 1 + C.S) * b.length ≤ w.length) :
    ∃ w₁ w₂ w₃ Yp R₀, w = w₁ ++ w₂ ++ w₃ ∧ X = P ++ w₁ ++ w₂ ++ R₀ ∧ Y = Yp ++ w₂ ++ R₀ ∧
      w.length < w₂.length + (C.τ + 1 + C.S) * b.length := by
  have hfa := compl_fracPower tu.compl
  have hfb := compl_fracPower tw.compl
  obtain ⟨y, c, q, M, hu', hw', hP, hR, hca, hcb⟩ :=
    two_occ hC tu.hA tw.hA hlt tu.max tw.max tu.root hfa tw.root hfb
  have hY : Y = L' ++ (D₃ ++ v' ++ E₃) ++ R' := by
    rw [tu.hB, T.hres]; simp only [List.append_assoc]
  have sE₂ : Short C C.S E₂ := side_short hC ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩
  have hA := anchor_of_cuts_left (Z := P) (P₁ := P) (T₁ := []) (Zs' := []) (k₁ := 1)
    (k₂ := C.S) tw.hA hu' hw' hP hR hca hcb hfa hfb tu.root tw.root T.hR hY sE₂ (by simp)
    (by simp) (short_nil hC le_rfl) hu hw
  obtain ⟨u₁, u₂, u₃, w₁, w₂, w₃, M₀, R₀, Yp, Zs, -, e2, e3, e4, e5, -, -, l2⟩ := hA
  refine ⟨w₁, w₂, w₃, Yp, R₀, e2, ?_, e5, l2⟩
  rw [e3, ← e4]

theorem square476_left (hC : C.Axioms) (hS : C.S ≤ C.τ) (hn1 : 1 ≤ C.n) (hMid : IH10I C)
    (h424 : Lem424M C) (hn : 2 * C.τ + 2 + 2 * C.S ≤ C.n) {k : ℕ}
    {X Y Z L u R a v P w S b vw w₁ w₂ w₃ Yp R₀ : List α}
    (tu : TurnG C X Y L u R a v) (tw : TurnG C X Z P w S b vw) (hv : C.IsCompl a u v)
    (hu : (2 * C.τ + 2 + C.S) * a.length ≤ u.length)
    (hw : w = w₁ ++ w₂ ++ w₃) (hX : X = P ++ w₁ ++ w₂ ++ R₀) (hY : Y = Yp ++ w₂ ++ R₀)
    (hw₂ : (C.τ + 1) * b.length ≤ w₂.length) (hk : w.length < w₂.length + k * b.length) :
    ∃ W, Corr C k Y W w b ∧ Rel476 C Z W := by
  have hbl := root_pos hC tw.root
  have ebl : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨C', hC'⟩ : ∃ C', C' = C.can (winv C.inv S ++ winv C.inv w ++ vw ++ S) := ⟨_, rfl⟩
  have hZ : Z = C.can (X ++ C') := by
    rw [tw.hB]
    apply hC.can_eq_of_cls
    rw [tw.hA, hC']
    simp only [hC.cls_append, hC.can_cls, hC.cls_winv]
    group
  have hYc : Y ∈ C.Can := by rw [tu.hB]; exact hC.can_mem _
  obtain ⟨P₀, x, z, S₀, b', v', hP₀, -, t', hb'⟩ :=
    corr_occ hC hY hYc tw.root (frac_sub (compl_fracPower tw.compl) ⟨w₁, w₃, hw.symm⟩) hw₂
  have hres : C.can (P₀ ++ v' ++ S₀) = C.can (Y ++ C') := by
    apply hC.can_eq_of_cls
    have c1 := cls_turn_anchor hC hn1 t' rfl (show b'.length ≤ w₂.length by rw [hb']; omega)
    have c4 := cls_turn_anchor hC hn1 tw hw (by omega)
    rw [hC.can_cls] at c1
    have hcz : C.cls Z = C.cls (X ++ C') := by rw [hZ, hC.can_cls]
    rw [hC.cls_append] at hcz
    have hC'c : C.cls C' = (C.cls X)⁻¹ * C.cls Z := by rw [hcz]; group
    have hXc : C.cls X = C.cls (P ++ w₁) * C.cls (w₂ ++ R₀) := by
      rw [← hC.cls_append, hX]; simp only [List.append_assoc]
    have hYc' : C.cls Y = C.cls Yp * C.cls (w₂ ++ R₀) := by
      rw [← hC.cls_append, hY]; simp only [List.append_assoc]
    rw [c1, hC.cls_append Y C', hC'c, c4, hb', hP₀.symm, hXc, hYc']
    group
  refine ⟨C.can (Y ++ C'), ⟨P₀, x ++ w₂ ++ z, S₀, b', v', by rw [← hres]; exact t', hb', ?_⟩, ?_⟩
  · simp only [List.length_append]; omega
  · rw [hZ]
    exact rel476 hC hS hMid h424 hn tu hv hu (by rw [hC']; exact hC.can_mem _)

open RankR Ind

variable {m n τ k : ℕ}

theorem turnGR_inv (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    {A B : Wd m} {q : ℚ} (h : TurnGR (ctxR T) A B q) :
    TurnGR (ctxR T) (winv (ctxR T).inv A) (winv (ctxR T).inv B) q := by
  obtain ⟨L, u, R, a, v, t, hu, rfl⟩ := h
  obtain ⟨b, hbl, t'⟩ := turnG_inv T hτ hn t
  refine ⟨_, _, _, b, _, t', ?_, by rw [winv_length, hbl]⟩
  intro e
  apply hu
  have := congrArg List.length e
  rw [winv_length, List.length_nil] at this
  exact List.length_eq_zero_iff.mp this

theorem winv_winvR (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    (X : Wd m) : winv (ctxR T).inv (winv (ctxR T).inv X) = X :=
  winv_winv (hyps T (by omega) hτ (by omega)).1.inv_inv X

theorem square476 (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    {X Y Z L u R a v P w S b vw : Wd m}
    (tu : TurnG (ctxR T) X Y L u R a v) (tw : TurnG (ctxR T) X Z P w S b vw)
    (hne : ¬ (L = P ∧ u = w)) (hτu : τ * a.length ≤ u.length)
    (hr : u.length + 2 * (τ * a.length) ≤ n * a.length)
    (hu : (4 * τ + 2) * a.length ≤ u.length) (hw : (3 * τ + 2) * b.length ≤ w.length) :
    ∃ W, Corr (ctxR T) (2 * τ + 1) Y W w b ∧ Rel476 (ctxR T) Z W := by
  have H := hyps T (by omega) hτ (by omega)
  have hC := H.1
  have hS : (ctxR T).S ≤ (ctxR T).τ := H.2.2
  have hMid : IH10I (ctxR T) := (setData T (D0 T)).ih10I (k + 1) τ (by omega) (sub_cast k)
  have h424 : Lem424M (ctxR T) :=
    (setData T (D0 T)).lem424M_zero (k + 1) τ (by omega) (sub_cast k) (ih3 T (by omega))
  have hn1 : 1 ≤ (ctxR T).n := show 1 ≤ n by omega
  have hnS : 2 * (ctxR T).τ + 2 + 2 * (ctxR T).S ≤ (ctxR T).n := show 2 * τ + 2 + 2 * τ ≤ n by omega
  have hal := root_pos hC tu.root
  have hbl := root_pos hC tw.root
  have hτa : 0 < τ * a.length := Nat.mul_pos (by omega) hal
  have hvl : (ctxR T).IsCompl a u v := by
    rcases tu.compl with h | h
    · exact h
    · have h' := h.length
      change u.length = n * a.length + v.length at h'
      omega
  have hu' : (2 * (ctxR T).τ + 2 + (ctxR T).S) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (show 2 * τ + 2 + τ ≤ 4 * τ + 2 by omega)) hu
  have hu2 : ((ctxR T).τ + 2) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (show τ + 2 ≤ 4 * τ + 2 by omega)) hu
  have hw1 : ((ctxR T).τ + 1 + (ctxR T).S) * b.length ≤ w.length :=
    le_trans (Nat.mul_le_mul_right _ (show τ + 1 + τ ≤ 3 * τ + 2 by omega)) hw
  rcases lt_trichotomy L.length P.length with hlt | heq | hgt
  · obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ :=
      hC.lemma_4_25 a tu.root L u R v (tu.hA ▸ tu.can) tu.max hvl hτu hr
    obtain ⟨w₁, w₂, w₃, Yp, R₀, hw', hX, hY, hlen⟩ := anchorW_left hC tu tw T2 hlt hu2 hw1
    have hlen' : w.length < w₂.length + (2 * τ + 1) * b.length := by
      have e : ((ctxR T).τ + 1 + (ctxR T).S) = 2 * τ + 1 := show τ + 1 + τ = 2 * τ + 1 by ring
      rw [e] at hlen; exact hlen
    have hw₂ : ((ctxR T).τ + 1) * b.length ≤ w₂.length := by
      show (τ + 1) * b.length ≤ w₂.length
      have e1 : (3 * τ + 2) * b.length = (2 * τ + 1) * b.length + (τ + 1) * b.length := by ring
      omega
    exact square476_left hC hS hn1 hMid h424 hnS tu tw hvl hu' hw' hX hY hw₂ hlen'
  · exfalso
    have e : L ++ (u ++ R) = P ++ (w ++ S) := by
      rw [← List.append_assoc, ← tu.hA, tw.hA, List.append_assoc]
    obtain ⟨hLP, he⟩ := List.append_inj e heq
    subst hLP
    rcases List.append_eq_append_iff.mp he with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · have := (tu.max.2 [] a' L S (by simp) h2 ⟨b, tw.root, by
        rw [List.nil_append, ← h1]; exact compl_fracPower tw.compl⟩).2
      subst this
      exact hne ⟨rfl, by rw [h1, List.append_nil]⟩
    · have := (tw.max.2 [] c' L R (by simp) h2 ⟨a, tu.root, by
        rw [List.nil_append, ← h1]; exact compl_fracPower tu.compl⟩).2
      subst this
      exact hne ⟨rfl, by rw [h1, List.append_nil]⟩
  ·
    obtain ⟨y, c, q, M, hw', hu'', hL, hS', hcb, hca⟩ :=
      two_occ hC tw.hA tu.hA hgt tw.max tu.max tw.root (compl_fracPower tw.compl) tu.root
        (compl_fracPower tu.compl)
    have hRS : (winv (ctxR T).inv R).length < (winv (ctxR T).inv S).length := by
      simp only [winv_length]
      have h1 := congrArg List.length hu''
      have h2 := congrArg List.length hS'
      simp only [List.length_append] at h1 h2
      have e : (4 * τ + 2) * a.length = (τ + 1) * a.length + (3 * τ + 1) * a.length := by ring
      change c.length < (τ + 1) * a.length at hca
      omega
    obtain ⟨a₁, ha₁, tu₁⟩ := turnG_inv T hτ (by omega) tu
    obtain ⟨b₁, hb₁, tw₁⟩ := turnG_inv T hτ (by omega) tw
    have ha₁p := root_pos hC tu₁.root
    have hv₁ : (ctxR T).IsCompl a₁ (winv (ctxR T).inv u) (winv (ctxR T).inv v) := by
      rcases tu₁.compl with h | h
      · exact h
      · have h' := h.length
        rw [winv_length, ha₁] at h'
        change u.length = n * a.length + _ at h'
        omega
    have hlu : (winv (ctxR T).inv u).length = u.length := winv_length _ _
    have hlw : (winv (ctxR T).inv w).length = w.length := winv_length _ _
    obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ :=
      hC.lemma_4_25 a₁ tu₁.root _ _ _ _ (tu₁.hA ▸ tu₁.can) tu₁.max hv₁
        (by rw [hlu, ha₁]; exact hτu) (by rw [hlu, ha₁]; exact hr)
    obtain ⟨w₁, w₂, w₃, Yp, R₀, hw₁', hX, hY, hlen⟩ := anchorW_left hC tu₁ tw₁ T2 hRS
      (by rw [hlu, ha₁]; exact hu2) (by rw [hlw, hb₁]; exact hw1)
    have e : ((ctxR T).τ + 1 + (ctxR T).S) = 2 * τ + 1 := show τ + 1 + τ = 2 * τ + 1 by ring
    rw [hlw, hb₁, e] at hlen
    have hlen' : (winv (ctxR T).inv w).length < w₂.length + (2 * τ + 1) * b₁.length := by
      rw [hlw, hb₁]; exact hlen
    have hw₂ : ((ctxR T).τ + 1) * b₁.length ≤ w₂.length := by
      show (τ + 1) * b₁.length ≤ w₂.length
      rw [hb₁]
      have e1 : (3 * τ + 2) * b.length = (2 * τ + 1) * b.length + (τ + 1) * b.length := by ring
      omega
    obtain ⟨W₁, ⟨L₂, u₂, R₂, a₂, v₂, t₂, ha₂, hl₂⟩, hrel⟩ :=
      square476_left hC hS hn1 hMid h424 hnS tu₁ tw₁ hv₁ (by rw [hlu, ha₁]; exact hu') hw₁' hX hY
        hw₂ hlen'
    have hii : ∀ X : Wd m, winv (ctxR T).inv (winv (ctxR T).inv X) = X :=
      winv_winvR T hτ (by omega)
    obtain ⟨a₃, ha₃, t₃⟩ := turnG_inv T hτ (by omega) t₂
    rw [hii] at t₃
    refine ⟨winv (ctxR T).inv W₁, ⟨_, _, _, a₃, _, t₃, by rw [ha₃, ha₂, hb₁], ?_⟩, ?_⟩
    · rw [winv_length]; rw [hlw, hb₁] at hl₂; exact hl₂
    · rcases hrel with ⟨q', hq', ht'⟩ | ⟨q', hq', ht'⟩
      · left; have := turnGR_inv T hτ (by omega) ht'; rw [hii] at this; exact ⟨q', hq', this⟩
      · right; have := turnGR_inv T hτ (by omega) ht'; rw [hii] at this; exact ⟨q', hq', this⟩

end Seam69

end BurnsideOdd
