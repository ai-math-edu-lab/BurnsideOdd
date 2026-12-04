import BurnsideOdd.TurnCorrB

namespace BurnsideOdd

namespace TC

variable {α ι κ : Type*} {C : RankCtx α}

theorem sorted_ext : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => rfl
    | cons b l => exact absurd ((h b).mpr (by simp)) (by simp)
  | cons a l₁ ih =>
    intro l₂ h₁ h₂ h
    cases l₂ with
    | nil => exact absurd ((h a).mp (by simp)) (by simp)
    | cons b l₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha := (h a).mp (by simp)
        have hb := (h b).mpr (by simp)
        rcases List.mem_cons.mp ha with e | e
        · exact e
        · rcases List.mem_cons.mp hb with e' | e'
          · exact e'.symm
          · have := h₂.1 a e
            have := h₁.1 b e'
            omega
      subst hab
      congr 1
      apply ih l₂ h₁.2 h₂.2
      intro x
      constructor
      · intro hx
        rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with e | e
        · subst e
          have := h₁.1 x hx
          omega
        · exact e
      · intro hx
        rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with e | e
        · subst e
          have := h₂.1 x hx
          omega
        · exact e

theorem occ_transfer [DecidableEq ι] [DecidableEq κ] (K : Std C) {s : TState ι α}
    {t : TState κ α} (hs : s.InvG C) {a : ι} {b : κ} (ha : a ∈ s.labels)
    (h : SameOcc C s a t b) (Φ : List α → List α → List α → ℕ → Prop) :
    (∃ P x k y S c, s.Occ C a P x k y S c ∧ Φ P (x ++ k ++ y) S c.length) ↔
      (∃ P x k y S c, t.Occ C b P x k y S c ∧ Φ P (x ++ k ++ y) S c.length) := by
  have rl : ∀ {P x k y S c x' k' y' S' c' : List α}, s.Occ C a P x k y S c →
      t.Occ C b P x' k' y' S' c' → x ++ k ++ y = x' ++ k' ++ y' → c'.length = c.length := by
    intro P x k y S c x' k' y' S' c' h1 h2 hw
    obtain ⟨-, hc, hfc, hkc⟩ := occAux_data _ _ _ h1
    obtain ⟨-, hc', hfc', -⟩ := occAux_data _ _ _ h2
    rw [← hw] at hfc'
    exact K.ax.root_length_eq hc hc' hfc hfc' (by simp only [List.length_append]; omega)
  constructor
  · rintro ⟨P, x, k, y, S, c, h1, hΦ⟩
    obtain ⟨x', k', y', c', h2, hw⟩ := h P x k y S c h1
    refine ⟨P, x', k', y', S, c', h2, ?_⟩
    rw [← hw, rl h1 h2 hw]
    exact hΦ
  · rintro ⟨P', x', k', y', S', c', h2, hΦ⟩
    obtain ⟨P, x, k, y, S, c, h1⟩ := TState.occ_exists hs ha
    obtain ⟨x'', k'', y'', c'', h3, hw⟩ := h P x k y S c h1
    obtain ⟨eP, ex, ek, ey, eS, ec⟩ := TState.occ_unique K.ax h3 h2
    refine ⟨P, x, k, y, S, c, h1, ?_⟩
    rw [hw, ex, ek, ey, eP, eS, ← rl h1 h3 hw, ← ec]
    exact hΦ

theorem side_iff_not_mem [DecidableEq ι] [DecidableEq κ] (K : Std C) {s : TState ι α}
    {t : TState κ α} {σ : List ι} {σ' : List κ} {a : ι} {b : κ} (haσ : a ∉ σ) (hbσ : b ∉ σ')
    (hs : (s.run C σ).InvG C) (ha : a ∈ (s.run C σ).labels)
    (h : SameOcc C (s.run C σ) a (t.run C σ') b) (z : List α) (B : ℕ) :
    s.Side C σ a z B ↔ t.Side C σ' b z B := by
  rw [TState.side_of_not_mem haσ, TState.side_of_not_mem hbσ]
  exact occ_transfer K hs ha h (fun _ w _ n => z = w ∧ B = n)

theorem side_iff_mem [DecidableEq ι] [DecidableEq κ] (K : Std C) {s : TState ι α}
    {t : TState κ α} {σ : List ι} {σ' : List κ} {a : ι} {b : κ} (haσ : a ∈ σ) (hbσ : b ∈ σ')
    (hs : (s.run C (σ.erase a)).InvG C) (ha : a ∈ (s.run C (σ.erase a)).labels)
    (h : SameOcc C (s.run C (σ.erase a)) a (t.run C (σ'.erase b)) b) (z : List α) (B : ℕ) :
    s.Side C σ a z B ↔ t.Side C σ' b z B := by
  rw [TState.side_of_mem haσ, TState.side_of_mem hbσ]
  have key := occ_transfer K hs ha h (fun P w S n => ∃ P' S', C.HatOcc P w S P' z S' ∧ B = n)
  constructor
  · rintro ⟨P, x, k, y, S, c, P', S', h1, h2, h3⟩
    obtain ⟨P₀, x₀, k₀, y₀, S₀, c₀, h4, P'', S'', h5, h6⟩ :=
      key.mp ⟨P, x, k, y, S, c, h1, P', S', h2, h3⟩
    exact ⟨P₀, x₀, k₀, y₀, S₀, c₀, P'', S'', h4, h5, h6⟩
  · rintro ⟨P, x, k, y, S, c, P', S', h1, h2, h3⟩
    obtain ⟨P₀, x₀, k₀, y₀, S₀, c₀, h4, P'', S'', h5, h6⟩ :=
      key.mpr ⟨P, x, k, y, S, c, h1, P', S', h2, h3⟩
    exact ⟨P₀, x₀, k₀, y₀, S₀, c₀, P'', S'', h4, h5, h6⟩

theorem Half.hat_iff [DecidableEq ι] [DecidableEq κ] (K : Std C) {s : TState ι α}
    {t : TState κ α} {u : ι} {g : κ} {D : ι → Prop} {f : ι → κ} (H : Half C s t u g D f)
    (z : List α) (B : ℕ) :
    (∃ P x k y S c P' S', s.Occ C u P x k y S c ∧ C.HatOcc P (x ++ k ++ y) S P' z S' ∧
        B = c.length) ↔
      (∃ P x k y S c, t.Occ C g P x k y S c ∧ z = x ++ k ++ y ∧ B = c.length) := by
  have hb0 : ∀ P x k y S c, s.Occ C u P x k y S c →
      (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * c.length ≤ C.n * c.length :=
    fun P x k y S c h => H.bound [] (by simp) (by simp) P x k y S c h
  have aux : ∀ {P x k y S c P' w S'}, s.Occ C u P x k y S c →
      C.HatOcc P (x ++ k ++ y) S P' w S' → ∀ {c' : List α}, c' ∈ C.Root → FracPower c' w →
      c'.length = c.length := by
    intro P x k y S c P' w S' h1 hh c' hc' hfc'
    obtain ⟨-, hc, hfc, hkc⟩ := occAux_data _ _ _ h1
    have hbd := hb0 P x k y S c h1
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ c.length
    have e21 : (2 * C.S + C.τ + 1) * c.length = 2 * (C.S * c.length) + C.τ * c.length +
        c.length := by ring
    exact hatOcc_root_len K.ax hc hfc (by simp only [List.length_append]; omega) (by omega) hh hc'
      hfc'
  constructor
  · rintro ⟨P, x, k, y, S, c, P', S', h1, h2, h3⟩
    obtain ⟨x', k', y', c', h4, hw⟩ := H.base P x k y S c h1 P' z S' h2
    obtain ⟨-, hc', hfc', -⟩ := occAux_data _ _ _ h4
    rw [← hw] at hfc'
    exact ⟨P', x', k', y', S', c', h4, hw, by rw [h3, aux h1 h2 hc' hfc']⟩
  · rintro ⟨P₀, x₀, k₀, y₀, S₀, c₀, h4, hw, h3⟩
    obtain ⟨P, x, k, y, S, c, h1⟩ := TState.occ_exists H.hs H.hu
    obtain ⟨hM, hc, hfc, hkc⟩ := occAux_data _ _ _ h1
    have hbd := hb0 P x k y S c h1
    have hbud := TState.occ_budget K.ax H.hs h1
    have ebud : (2 * C.S + C.τ + 2) * c.length =
        2 * (C.S * c.length) + C.τ * c.length + 2 * c.length := by ring
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ c.length
    have hτc := tauS_mul K.τS c.length
    have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
      rw [← TState.occ_word h1]
      exact H.hs.1
    obtain ⟨P', w, S', hh⟩ := K.ax.hatOcc_exists hA hM hc hfc
      (by simp only [List.length_append]; omega) (by omega)
    obtain ⟨x', k', y', c', h5, hw'⟩ := H.base P x k y S c h1 P' w S' hh
    obtain ⟨-, hc', hfc', -⟩ := occAux_data _ _ _ h5
    rw [← hw'] at hfc'
    have hcl := aux h1 hh hc' hfc'
    obtain ⟨eP, ex, ek, ey, eS, ec⟩ := TState.occ_unique K.ax h5 h4
    have hwz : w = z := by rw [hw', ex, ek, ey, hw]
    rw [eP, eS, hwz] at hh
    exact ⟨P, x, k, y, S, c, P₀, S₀, h1, hh, by rw [h3, ec, hcl]⟩

theorem longIn_iff (K : Std C) {θ : ℕ} {W : List α} (hθ : C.τ + 1 ≤ θ) {st : TState ℕ α}
    (hw : st.word = W) {m : ℕ} {P x k y S c : List α} (h : st.Occ C m P x k y S c) :
    LongIn C θ st m ↔ C.LongOcc θ W P (x ++ k ++ y) S := by
  obtain ⟨hM, hc, hfc, hkc⟩ := occAux_data _ _ _ h
  constructor
  · rintro ⟨P', x', k', y', S', c', h', hθ'⟩
    obtain ⟨eP, ex, ek, ey, eS, ec⟩ := TState.occ_unique K.ax h h'
    subst eP ex ek ey eS
    exact ⟨by rw [← hw]; exact TState.occ_word h, hM, c', (occAux_data _ _ _ h').2.1,
      (occAux_data _ _ _ h').2.2.1, hθ'⟩
  · rintro ⟨-, -, a₀, ha₀, hfa₀, hθa⟩
    refine ⟨P, x, k, y, S, c, h, ?_⟩
    have hθ' : (C.τ + 1) * a₀.length ≤ θ * a₀.length := Nat.mul_le_mul_right _ hθ
    have := K.ax.root_length_eq ha₀ hc hfa₀ hfc (by omega)
    rw [this]
    exact hθa

theorem hatOcc_inverse (hC : C.Axioms) {P w S Pg g Sg b c' ŵ : List α}
    (hA : P ++ w ++ S ∈ C.Can) (hb : b ∈ C.Root) (hfb : FracPower b w)
    (hwb : (C.τ + 1) * b.length ≤ w.length)
    (hμ : w.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (hh : C.HatOcc P w S Pg g Sg) (hc' : c' ∈ C.Root) (hŵ : C.IsCompl c' g ŵ) :
    C.can (Pg ++ ŵ ++ Sg) = P ++ w ++ S := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hLh, hRh, hgw, hMg⟩ := hh
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) hwb
  have hcost := hC.cost_remainder ha hv T
  have hlen := hv.length
  have hvl := T.length_v
  rw [hal] at hcost hlen
  have e1 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + (C.τ + 1) * b.length := by
    ring
  have hv' : (C.τ + 1) * a.length ≤ v'.length := by rw [hal]; omega
  rw [hgw] at hMg hŵ
  exact hC.inverse_turn_maxOcc ha hA hv T hv' hLh hRh
    (RankCtx.isFrac_infix hMg.1 ⟨[], w₁, by simp⟩) hc' hŵ

theorem hatOcc_word_eq (hC : C.Axioms) {P w S Pg g Sg a v : List α} (ha : a ∈ C.Root)
    (hv : C.IsCompl a w v) (hwa : (C.τ + 1) * a.length ≤ w.length)
    (hh : C.HatOcc P w S Pg g Sg) : C.can (P ++ v ++ S) = Pg ++ g ++ Sg := by
  obtain ⟨r, v₂, hr, hv₂, hcan⟩ := hh.word
  have hrl : r.length = a.length := hC.root_length_eq ha hr (RankCtx.IsCompl.fracPower hv)
    (RankCtx.IsCompl.fracPower hv₂) hwa
  obtain ⟨w₁, hw₁, hv₁⟩ := hv
  obtain ⟨w₂, hw₂, hv₂'⟩ := hv₂
  have hal := (hC.root_primitive a ha).length_pos
  have hra : r = a := prefix_root_eq (p := w) (r := w₁) (r' := w₂) hw₁ hw₂ hrl (by
    have : a.length ≤ (C.τ + 1) * a.length := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  subst hra
  have hww : w₁ = w₂ := List.append_cancel_left (hw₁.trans hw₂.symm)
  rw [hv₁, hww, ← hv₂']
  exact hcan

end TC

end BurnsideOdd
