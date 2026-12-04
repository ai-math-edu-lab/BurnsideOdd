import BurnsideOdd.HighTurn

namespace BurnsideOdd

namespace S47h

open Classical S47 S47d

variable {α : Type*} {C : RankCtx α}

theorem bounded_around_max (hC : C.Axioms) {κ : ℚ} (hκ0 : 0 ≤ κ) {P v S a : List α}
    (bP : Bounded C κ P) (bS : Bounded C κ S) (hM : C.MaxOcc P v S) (ha : a ∈ C.Root)
    (hfv : FracPower a v) (hvl : (v.length : ℚ) ≤ κ * a.length) :
    Bounded C (κ + C.τ + 1) (P ++ v ++ S) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hal := root_pos hC ha
  intro c hc x hx hf
  have hcl := root_pos hC hc
  have c0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have hk := cast_mul_le (show κ ≤ κ + C.τ + 1 by linarith) c.length
  have inV : ∀ y, y <:+: v → FracPower c y → (y.length : ℚ) ≤ (κ + C.τ + 1) * c.length := by
    intro y hy hfy
    by_cases hl : (C.τ + 1) * c.length ≤ y.length
    · have e := hC.root_length_eq hc ha hfy (frac_sub hfv hy) hl
      have h1 : (y.length : ℚ) ≤ v.length := by exact_mod_cast hy.length_le
      rw [e] at hvl
      linarith
    · have h1 : (y.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : y.length < (C.τ + 1) * c.length)
      have h2 := cast_mul_le (show (C.τ : ℚ) + 1 ≤ κ + C.τ + 1 by linarith) c.length
      linarith
  have hcle : c.length ≤ (C.τ + 1) * c.length := Nat.le_mul_of_pos_left _ (by omega)
  rcases infix3_cases hx with h | h | h | ⟨x₁, x₂, rfl, h1, h2⟩ | ⟨x₂, x₃, rfl, h2, h3⟩ |
      ⟨x₁, x₃, rfl, h1, h3⟩
  · have := bP c hc x h hf; linarith
  · exact inV x h hf
  · have := bS c hc x h hf; linarith
  · have hf2 : FracPower c x₂ := frac_sub hf ⟨x₁, [], by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have e := hC.root_length_eq hc ha hf2 (frac_sub hfv h2.isInfix) hl
      obtain ⟨y, hy⟩ := h2
      have hg := frac_glue (c := c) (d := a) (x₁ := x₁) (x₂ := x₂) (y := y) hcl e.symm hf
        (by rw [hy]; exact hfv) (by omega)
      obtain ⟨P₀, hP₀⟩ := h1
      have h0 := (hM.2 x₁ [] P₀ S hP₀.symm (by simp) ⟨c, hc, by
        rw [List.append_nil, ← hy, ← List.append_assoc]; exact hg⟩).1
      subst h0
      rw [List.nil_append]
      exact inV x₂ ⟨[], y, by rw [List.nil_append, hy]⟩ hf2
    · have b1 := bP c hc x₁ h1.isInfix (frac_sub hf ⟨[], x₂, by simp⟩)
      have b2 : (x₂.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x₂.length < (C.τ + 1) * c.length)
      rw [List.length_append, Nat.cast_add]
      linarith
  · have hf2 : FracPower c x₂ := frac_sub hf ⟨[], x₃, by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have e := hC.root_length_eq hc ha hf2 (frac_sub hfv h2.isInfix) hl
      obtain ⟨p, hp⟩ := h2
      have hg := frac_glue (c := a) (d := c) (x₁ := p) (x₂ := x₂) (y := x₃) hal e
        (by rw [hp]; exact hfv) hf (by rw [e]; omega)
      obtain ⟨S₀, hS₀⟩ := h3
      have h0 := (hM.2 [] x₃ P S₀ (by simp) hS₀.symm ⟨a, ha, by
        rw [List.nil_append, ← hp]; exact hg⟩).2
      subst h0
      rw [List.append_nil]
      exact inV x₂ ⟨p, [], by rw [List.append_nil, hp]⟩ hf2
    · have b1 := bS c hc x₃ h3.isInfix (frac_sub hf ⟨x₂, [], by simp⟩)
      have b2 : (x₂.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x₂.length < (C.τ + 1) * c.length)
      rw [List.length_append, Nat.cast_add]
      linarith
  · obtain ⟨P₀, hP₀⟩ := h1
    obtain ⟨S₀, hS₀⟩ := h3
    obtain ⟨e1, e3⟩ := hM.2 x₁ x₃ P₀ S₀ hP₀.symm hS₀.symm ⟨c, hc, hf⟩
    subst e1 e3
    simp only [List.nil_append, List.append_nil] at hf ⊢
    exact inV v (List.infix_refl _) hf

theorem lemma_4_65_gen (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hcl : Classif C)
    (hch : ClassifHigh C) {κ : ℚ} {m : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hm1 : 3 * C.τ + 1 ≤ m) (hm2 : 2 * C.S + 2 * C.τ ≤ m)
    {P w S a v : List α} (hZ : P ++ w ++ S ∈ C.Can) (hM : C.MaxOcc P w S) (ha : a ∈ C.Root)
    (hv : C.IsCompl a w v ∨ ComplHigh C a w v) (bP : Bounded C κ P) (bS : Bounded C κ S)
    (hlo : κ * a.length ≤ w.length) (hhi : (w.length : ℚ) ≤ (C.n + κ) * a.length) :
    C.can (P ++ v ++ S) ∈ SCan C (κ + eps C) ∨
    (((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length ∧
      ∃ L' Qa Qb R', C.can (P ++ v ++ S) = L' ++ (Qa ++ Qb) ++ R' ∧ L' <+: P ∧ R' <:+ S ∧
        Short C C.τ Qa ∧ Short C m (Qa ++ Qb)) := by
  have hal := root_pos hC ha
  have hap : (0 : ℚ) < a.length := by exact_mod_cast hal
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hn0 : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  by_cases hge : C.n * a.length ≤ w.length
  · have hvh := compl_high_of_ge hv hge
    have hbnd : ((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length := by
      have h1 : (C.n : ℚ) * a.length ≤ w.length := by exact_mod_cast hge
      nlinarith
    rcases turn_high_cases hC hS hτ1 hch hZ hM ha hvh with ⟨hbig, hres⟩ |
      ⟨L', Qa, Qb, R', hres, h1, h2, s1, s2⟩
    · left
      obtain ⟨a', -, hal', v', hw', -, -, -, hcanv, hMv⟩ :=
        high_type1 hC rfl hZ hM ha hvh.fracPower hbig
      have hvv : v' = v := by
        have := hw'.symm.trans hvh.1
        exact (List.append_inj this (by simp [hal'])).2
      subst hvv
      rw [hres]
      refine ⟨hcanv, (bounded_around_max hC (by linarith) bP bS hMv ha hvh.fracPower_v ?_).mono
        (by unfold eps; linarith)⟩
      have hwl : (w.length : ℚ) = C.n * a.length + v'.length := by exact_mod_cast hvh.length
      nlinarith
    · right
      exact ⟨hbnd, L', Qa, Qb, R', by rw [hres, List.append_assoc L'], h1, h2, s1,
        s2.mono hm2⟩
  · have hlt := Nat.lt_of_not_le hge
    have hvl : C.IsCompl a w v := by
      rcases hv with h | h
      · exact h
      · exfalso; have := h.length; omega
    by_cases hB : C.can (P ++ v ++ S) ∈ SCan C (κ + eps C)
    · exact Or.inl hB
    right
    have hii := lemma_4_65_ii hC hS hκ hZ bP bS hM ha hvl hlo hlt hB
    refine ⟨?_, ?_⟩
    · have : (C.n : ℚ) * a.length < w.length + (3 * C.τ + 1) * a.length := by exact_mod_cast hii
      nlinarith
    have hτu : C.τ * a.length ≤ w.length := tau_le_of_kappa (by linarith) hlo
    rcases turn_cases hC hS hcl hZ hM ha hvl hτu with
      ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T, hv'⟩ | ⟨L', Q₁, Q₂, Q₃, R', hres, hL', hR', sm⟩
    · exact (hB (lemma_4_65_i hC hS hκ hZ bP bS hM ha hvl hlo hlt T hv')).elim
    · refine ⟨L', Q₁, Q₂ ++ Q₃, R', by rw [hres]; simp [List.append_assoc], hL', hR', sm.s1, ?_⟩
      rw [← List.append_assoc]
      exact sm.short.mono hm1

theorem cross (_hC : C.Axioms) {κ θ : ℚ} {m' : ℕ} {L' Q R' P w S c : List α}
    (bL : Bounded C κ L') (bR : Bounded C κ R') (sQ : Short C m' Q) (hθ : κ + m' ≤ θ)
    (e : L' ++ Q ++ R' = P ++ w ++ S) (hc : c ∈ C.Root) (hfc : FracPower c w)
    (hbig : θ * c.length < w.length) :
    ∃ x y, w = x ++ Q ++ y ∧ L' = P ++ x ∧ R' = y ++ S ∧ x ≠ [] ∧ y ≠ [] := by
  have hθc := cast_mul_le hθ c.length
  have hm0 : (0 : ℚ) ≤ m' := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have e' : P ++ w ++ S = L' ++ (Q ++ R') := by rw [← e, List.append_assoc]
  rcases cut2 e' with ⟨X₂, hX, -⟩ | ⟨Y₁, -, hY⟩ | ⟨w₁, w₂, hw, hX, hY⟩
  · exfalso
    have h1 := bL c hc w ⟨P, X₂, hX.symm⟩ hfc
    have h2 : κ * c.length ≤ (κ + m') * c.length := cast_mul_le (by linarith) _
    linarith
  · exfalso
    have := lt_short_bounded sQ bR hc ⟨Y₁, S, by simp [hY, List.append_assoc]⟩ hfc
    linarith
  · rcases List.append_eq_append_iff.mp hY with ⟨a', hw₂, hR⟩ | ⟨c', hQ, -⟩
    · refine ⟨w₁, a', by rw [hw, hw₂, List.append_assoc], hX, hR, ?_, ?_⟩
      · rintro rfl
        have := lt_short_bounded sQ bR hc (x := w) ⟨[], S, by rw [hw, hw₂, hR]; simp⟩ hfc
        linarith
      · rintro rfl
        have := lt_bounded_short bL sQ hc (x := w) ⟨P, [], by rw [hX, hw, hw₂]; simp⟩ hfc
        linarith
    · exfalso
      have := lt_bounded_short bL sQ hc (x := w) ⟨P, c', by rw [hX, hQ, hw]; simp⟩ hfc
      linarith

theorem heavy_cut (hC : C.Axioms) {κ θ : ℚ} {m' : ℕ} {L' Qa Qb R' P w S c : List α}
    (bL : Bounded C κ L') (bR : Bounded C κ R') (sa : Short C C.τ Qa)
    (sQ : Short C m' (Qa ++ Qb)) (hθ : κ + m' ≤ θ) (hθ2 : κ + eps C ≤ θ)
    (e : L' ++ (Qa ++ Qb) ++ R' = P ++ w ++ S) (hc : c ∈ C.Root) (hfc : FracPower c w)
    (hbig : θ * c.length < w.length) : HeavyR C (L' ++ Qa) (Qb ++ R') P w S c := by
  obtain ⟨x, y, hw, hL, hR, -, -⟩ := cross hC bL bR sQ hθ e hc hfc hbig
  refine ⟨x ++ Qa, Qb ++ y, by rw [hw]; simp [List.append_assoc], by rw [hL, List.append_assoc],
    by rw [hR, List.append_assoc], ?_⟩
  have b1 := bL c hc x ⟨P, [], by rw [hL]; simp⟩
    (frac_sub hfc ⟨[], Qa ++ Qb ++ y, by rw [hw]; simp [List.append_assoc]⟩)
  have b2 : (Qa.length : ℚ) < C.τ * c.length := by
    exact_mod_cast sa c hc Qa (List.infix_refl _)
      (frac_sub hfc ⟨x, Qb ++ y, by rw [hw]; simp [List.append_assoc]⟩)
  have hl := congrArg List.length hw
  simp only [List.length_append] at hl
  have hl' : (w.length : ℚ) = x.length + Qa.length + (Qb.length + y.length) := by
    exact_mod_cast (by omega : w.length = x.length + Qa.length + (Qb.length + y.length))
  have h2 := cast_mul_le hθ2 c.length
  unfold eps at h2
  apply nat_le_of_rat
  push_cast
  simp only [List.length_append]
  push_cast
  linarith

def SeamAt (C : RankCtx α) (θ : ℚ) (Z P w S : List α) : Prop :=
  Z = P ++ w ++ S ∧ C.MaxOcc P w S ∧ BigS C θ w ∧
    ∀ P₂ w₂ S₂, Z = P₂ ++ w₂ ++ S₂ → C.MaxOcc P₂ w₂ S₂ → BigS C θ w₂ → P₂ = P ∧ w₂ = w

theorem SeamAt.not_mem {θ : ℚ} {Z P w S : List α} (h : SeamAt C θ Z P w S) :
    Z ∉ SCan C θ := by
  intro hZ
  obtain ⟨c, hc, hf, hl⟩ := h.2.2.1
  have := hZ.2 c hc w ⟨P, S, h.1.symm⟩ hf
  linarith

theorem seam_exists (hC : C.Axioms) {κ θ : ℚ} {m' : ℕ} {Z L' Qa Qb R' : List α}
    (hZ : Z = L' ++ (Qa ++ Qb) ++ R') (bL : Bounded C κ L') (bR : Bounded C κ R')
    (sa : Short C C.τ Qa) (sQ : Short C m' (Qa ++ Qb)) (hθ : κ + m' ≤ θ)
    (hθ2 : κ + eps C ≤ θ) (hθτ : (C.τ : ℚ) + 1 ≤ θ) (hnb : ¬ Bounded C θ Z) :
    ∃ P w S c, SeamAt C θ Z P w S ∧ c ∈ C.Root ∧ FracPower c w ∧ θ * c.length < w.length := by
  obtain ⟨P, w, S, c, hZw, hM, hc, hf, hlt⟩ := exists_max_bigS hC hθτ hnb
  refine ⟨P, w, S, c, ⟨hZw, hM, ⟨c, hc, hf, hlt⟩, ?_⟩, hc, hf, hlt⟩
  intro P₂ w₂ S₂ hZ₂ hM₂ ⟨c₂, hc₂, hf₂, hb₂⟩
  have H₁ := heavy_cut hC bL bR sa sQ hθ hθ2 (by rw [← hZ, hZw]) hc hf hlt
  have H₂ := heavy_cut hC bL bR sa sQ hθ hθ2 (by rw [← hZ, hZ₂]) hc₂ hf₂ hb₂
  exact HeavyR.uniq hC hM₂ hM hc₂ hf₂ hc hf H₂ H₁

theorem big_root (hC : C.Axioms) {θ : ℚ} (hθ : (C.τ : ℚ) + 1 ≤ θ) {w a : List α}
    (hb : BigS C θ w) (ha : a ∈ C.Root) (hfa : FracPower a w) :
    (C.τ + 1) * a.length ≤ w.length ∧ θ * a.length < w.length := by
  obtain ⟨c, hc, hf, hl⟩ := hb
  have hh : (C.τ + 1) * c.length ≤ w.length := by
    apply nat_le_of_rat; push_cast
    have := cast_mul_le hθ c.length
    linarith
  have e := hC.root_length_eq hc ha hf hfa hh
  rw [e]
  exact ⟨hh, hl⟩

def thr (C : RankCtx α) (κ : ℚ) (m : ℕ) (b : Bool) : ℚ := if b then κ + eps C else κ + m

theorem thr_ge {m : ℕ} (hm : 2 * C.τ + 1 ≤ m) (κ : ℚ) (b : Bool) : κ + eps C ≤ thr C κ m b := by
  have : (2 * C.τ + 1 : ℚ) ≤ m := by exact_mod_cast hm
  cases b <;> simp only [thr, eps, Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem thr_le {m : ℕ} (hm : 2 * C.τ + 1 ≤ m) (κ : ℚ) (b : Bool) : thr C κ m b ≤ κ + m := by
  have : (2 * C.τ + 1 : ℚ) ≤ m := by exact_mod_cast hm
  cases b <;> simp only [thr, eps, Bool.false_eq_true, ↓reduceIte] <;> linarith

inductive Run (C : RankCtx α) (κ : ℚ) (m : ℕ) : Bool → List α → List α → Prop
  | stop {b : Bool} {Z : List α} : Z ∈ SCan C (thr C κ m b) → Run C κ m b Z Z
  | step {b : Bool} {Z Z' E P w S a v : List α} : SeamAt C (thr C κ m b) Z P w S →
      TurnG C Z Z' P w S a v → Run C κ m false Z' E → Run C κ m b Z E

theorem Run.det (hC : C.Axioms) {κ : ℚ} {m : ℕ} (hθ : ∀ b, (C.τ : ℚ) + 1 ≤ thr C κ m b)
    {b : Bool} {Z E E' : List α} (h1 : Run C κ m b Z E) (h2 : Run C κ m b Z E') : E = E' := by
  induction h1 generalizing E' with
  | stop hZ =>
    cases h2 with
    | stop _ => rfl
    | step hs _ _ => exact absurd hZ hs.not_mem
  | @step b Z Z' E P w S a v hs ht _ ih =>
    cases h2 with
    | stop hZ => exact absurd hZ hs.not_mem
    | @step _ _ Z'' _ P' w' S' a' v' hs' ht' hr' =>
      obtain ⟨e1, e2⟩ := hs.2.2.2 P' w' S' hs'.1 hs'.2.1 hs'.2.2.1
      subst e1 e2
      have e3 : S' = S := List.append_cancel_left (hs'.1.symm.trans hs.1)
      subst e3
      have hl := (big_root hC (hθ b) hs.2.2.1 ht.root (compl_fracPower ht.compl)).1
      have := TurnG.det hC ht ht' hl
      subst this
      exact ih hr'

noncomputable def prod (C : RankCtx α) (κ : ℚ) (m : ℕ) (A B : List α) : List α :=
  if h : ∃ E, Run C κ m true (C.can (A ++ B)) E then Classical.choose h else C.can (A ++ B)

theorem prod_eq (hC : C.Axioms) {κ : ℚ} {m : ℕ} (hθ : ∀ b, (C.τ : ℚ) + 1 ≤ thr C κ m b)
    {A B E : List α} (h : Run C κ m true (C.can (A ++ B)) E) : prod C κ m A B = E := by
  have hex : ∃ E, Run C κ m true (C.can (A ++ B)) E := ⟨E, h⟩
  unfold prod
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Run.det hC hθ (Classical.choose_spec hex) h

inductive RunS (C : RankCtx α) (κ : ℚ) (m : ℕ) :
    Bool → List α → List α → List α → List α → List α → Prop
  | stop {b : Bool} {L' Qa Qb R' : List α} :
      L' ++ (Qa ++ Qb) ++ R' ∈ SCan C (thr C κ m b) →
      RunS C κ m b L' Qa Qb R' (L' ++ (Qa ++ Qb) ++ R')
  | last {b : Bool} {L' Qa Qb R' P w S a v x y : List α} :
      SeamAt C (thr C κ m b) (L' ++ (Qa ++ Qb) ++ R') P w S →
      TurnG C (L' ++ (Qa ++ Qb) ++ R') (C.can (P ++ v ++ S)) P w S a v →
      thr C κ m b * a.length < w.length →
      w = x ++ (Qa ++ Qb) ++ y → L' = P ++ x → R' = y ++ S → x ≠ [] → y ≠ [] →
      C.can (P ++ v ++ S) ∈ SCan C (κ + eps C) →
      RunS C κ m b L' Qa Qb R' (C.can (P ++ v ++ S))
  | next {b : Bool} {L' Qa Qb R' P w S a v x y L'' Qa' Qb' R'' E : List α} :
      SeamAt C (thr C κ m b) (L' ++ (Qa ++ Qb) ++ R') P w S →
      TurnG C (L' ++ (Qa ++ Qb) ++ R') (C.can (P ++ v ++ S)) P w S a v →
      thr C κ m b * a.length < w.length →
      w = x ++ (Qa ++ Qb) ++ y → L' = P ++ x → R' = y ++ S → x ≠ [] → y ≠ [] →
      ((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length →
      C.can (P ++ v ++ S) = L'' ++ (Qa' ++ Qb') ++ R'' → L'' <+: P → R'' <:+ S →
      Bounded C κ L'' → Bounded C κ R'' → Short C C.τ Qa' → Short C m (Qa' ++ Qb') →
      RunS C κ m false L'' Qa' Qb' R'' E → RunS C κ m b L' Qa Qb R' E

theorem RunS.toRun {κ : ℚ} {m : ℕ} (hm : 2 * C.τ + 1 ≤ m) {b : Bool} {L' Qa Qb R' E : List α}
    (h : RunS C κ m b L' Qa Qb R' E) : Run C κ m b (L' ++ (Qa ++ Qb) ++ R') E := by
  induction h with
  | stop hZ => exact Run.stop hZ
  | last hs ht _ _ _ _ _ _ hB =>
    exact Run.step hs ht (Run.stop (scan_mono (thr_ge hm _ false) hB))
  | next hs ht _ _ _ _ _ _ _ hres _ _ _ _ _ _ _ ih =>
    exact Run.step hs ht (by rw [hres]; exact ih)

theorem Run.end_mem {κ : ℚ} {m : ℕ} (hm : 2 * C.τ + 1 ≤ m) {b : Bool} {Z E : List α}
    (h : Run C κ m b Z E) : E ∈ SCan C (κ + m) := by
  induction h with
  | stop hZ => exact scan_mono (thr_le hm _ _) hZ
  | step _ _ _ ih => exact ih

theorem seam_step (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hcl : Classif C)
    (hch : ClassifHigh C) {κ θ : ℚ} {m m' : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hκn : κ + m ≤ C.n) (hm1 : 3 * C.τ + 1 ≤ m) (hm2 : 2 * C.S + 2 * C.τ ≤ m) (hm' : m' ≤ m)
    {L' Qa Qb R' : List α} (hZ : L' ++ (Qa ++ Qb) ++ R' ∈ C.Can) (bL : Bounded C κ L')
    (bR : Bounded C κ R') (sa : Short C C.τ Qa) (sQ : Short C m' (Qa ++ Qb))
    (hθ : κ + m' ≤ θ) (hθ2 : κ + eps C ≤ θ) (hnb : ¬ Bounded C θ (L' ++ (Qa ++ Qb) ++ R')) :
    ∃ P w S a v x y, SeamAt C θ (L' ++ (Qa ++ Qb) ++ R') P w S ∧
      TurnG C (L' ++ (Qa ++ Qb) ++ R') (C.can (P ++ v ++ S)) P w S a v ∧
      θ * a.length < w.length ∧
      w = x ++ (Qa ++ Qb) ++ y ∧ L' = P ++ x ∧ R' = y ++ S ∧ x ≠ [] ∧ y ≠ [] ∧
      (C.can (P ++ v ++ S) ∈ SCan C (κ + eps C) ∨
        (((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length ∧
          ∃ L'' Qa' Qb' R'', C.can (P ++ v ++ S) = L'' ++ (Qa' ++ Qb') ++ R'' ∧ L'' <+: P ∧
            R'' <:+ S ∧ Short C C.τ Qa' ∧ Short C m (Qa' ++ Qb'))) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hn0 : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  have hκ0 : 0 ≤ κ := by linarith
  have hθτ : (C.τ : ℚ) + 1 ≤ θ := by unfold eps at hθ2; linarith
  obtain ⟨P, w, S, c, hs, hc, hf, hlt⟩ := seam_exists hC rfl bL bR sa sQ hθ hθ2 hθτ hnb
  obtain ⟨x, y, hw, hL, hR, hx, hy⟩ := cross hC bL bR sQ hθ hs.1 hc hf hlt
  obtain ⟨a, ha, hal, v, hv⟩ := exists_complG hC hc hf
  have t : TurnG C (L' ++ (Qa ++ Qb) ++ R') (C.can (P ++ v ++ S)) P w S a v :=
    ⟨hs.1, hZ, hs.2.1, ha, hv, rfl⟩
  have hlt' : θ * a.length < w.length := by rw [hal]; exact hlt
  refine ⟨P, w, S, a, v, x, y, hs, t, hlt', hw, hL, hR, hx, hy, ?_⟩
  have hZw : P ++ w ++ S ∈ C.Can := hs.1 ▸ hZ
  have bP : Bounded C κ P := bL.infix ⟨[], x, by rw [hL]; simp⟩
  have bS : Bounded C κ S := bR.infix ⟨y, [], by rw [hR]; simp⟩
  have hlo : κ * a.length ≤ w.length := by
    have := cast_mul_le (show κ ≤ θ by linarith) a.length
    linarith
  have hhi : (w.length : ℚ) ≤ (C.n + κ) * a.length := by
    have b1 := bL c hc x ⟨P, [], by rw [hL]; simp⟩
      (frac_sub hf ⟨[], Qa ++ Qb ++ y, by rw [hw]; simp [List.append_assoc]⟩)
    have b3 := bR c hc y ⟨[], S, by rw [hR]; simp⟩
      (frac_sub hf ⟨x ++ (Qa ++ Qb), [], by rw [hw]; simp⟩)
    have b2 : ((Qa ++ Qb).length : ℚ) < m' * c.length := by
      exact_mod_cast sQ c hc _ (List.infix_refl _)
        (frac_sub hf ⟨x, y, by rw [hw]⟩)
    have hl := congrArg List.length hw
    simp only [List.length_append] at hl
    have hl' : (w.length : ℚ) = x.length + (Qa ++ Qb).length + y.length := by
      simp only [List.length_append]
      exact_mod_cast hl
    have hmm : (m' : ℚ) ≤ m := by exact_mod_cast hm'
    have h4 := cast_mul_le (show κ + m' ≤ (C.n : ℚ) by linarith) c.length
    rw [hal]
    nlinarith
  exact lemma_4_65_gen hC hS hτ1 hcl hch hκ hm1 hm2 hZw hs.2.1 ha hv bP bS hlo hhi

theorem exists_runS (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hcl : Classif C)
    (hch : ClassifHigh C) {κ : ℚ} {m : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hκn : κ + m ≤ C.n) (hm1 : 3 * C.τ + 1 ≤ m) (hm2 : 2 * C.S + 2 * C.τ ≤ m) :
    ∀ N (b : Bool) (L' Qa Qb R' : List α) (m' : ℕ), L'.length < N →
      L' ++ (Qa ++ Qb) ++ R' ∈ C.Can → Bounded C κ L' → Bounded C κ R' → Short C C.τ Qa →
      Short C m' (Qa ++ Qb) → κ + m' ≤ thr C κ m b → m' ≤ m →
      ∃ E, RunS C κ m b L' Qa Qb R' E := by
  have hm : 2 * C.τ + 1 ≤ m := by omega
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ N ih =>
    intro b L' Qa Qb R' m' hN hZ bL bR sa sQ hθ hm'
    by_cases hb : Bounded C (thr C κ m b) (L' ++ (Qa ++ Qb) ++ R')
    · exact ⟨_, RunS.stop ⟨hZ, hb⟩⟩
    obtain ⟨P, w, S, a, v, x, y, hs, t, hlt, hw, hL, hR, hx, hy, hout⟩ :=
      seam_step hC hS hτ1 hcl hch hκ hκn hm1 hm2 hm' hZ bL bR sa sQ hθ (thr_ge hm κ b) hb
    rcases hout with hB | ⟨hbnd, L'', Qa', Qb', R'', hres, h1, h2, s1, s2⟩
    · exact ⟨_, RunS.last hs t hlt hw hL hR hx hy hB⟩
    · have bP : Bounded C κ P := bL.infix ⟨[], x, by rw [hL]; simp⟩
      have bS : Bounded C κ S := bR.infix ⟨y, [], by rw [hR]; simp⟩
      have bL'' : Bounded C κ L'' := bP.infix h1.isInfix
      have bR'' : Bounded C κ R'' := bS.infix h2.isInfix
      have hlen : L''.length < N := by
        have := h1.length_le
        have h3 := congrArg List.length hL
        have h4 := List.length_pos_iff.mpr hx
        simp only [List.length_append] at h3
        omega
      have hZ' : L'' ++ (Qa' ++ Qb') ++ R'' ∈ C.Can := by rw [← hres]; exact hC.can_mem _
      obtain ⟨E, hE⟩ := ih false L'' Qa' Qb' R'' m hlen hZ' bL'' bR'' s1 s2
        (by simp [thr]) le_rfl
      exact ⟨E, RunS.next hs t hlt hw hL hR hx hy hbnd hres h1 h2 bL'' bR'' s1 s2 hE⟩

theorem thr_tau {κ : ℚ} {m : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ) (hm : 2 * C.τ + 1 ≤ m)
    (b : Bool) : (C.τ : ℚ) + 1 ≤ thr C κ m b := by
  have h := thr_ge (κ := κ) hm b
  have hn0 : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  unfold eps at h
  linarith

theorem lemma_4_70 (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hcl : Classif C)
    (hch : ClassifHigh C) {κ : ℚ} {m : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hκn : κ + m ≤ C.n) (hm1 : 3 * C.τ + 1 ≤ m) (hm2 : 2 * C.S + 2 * C.τ ≤ m)
    {A B A₁ D C₁ : List α} (hA : A ∈ SCan C κ) (hB : B ∈ SCan C κ)
    (hZ : C.can (A ++ B) = A₁ ++ D ++ C₁) (hA₁ : A₁ <+: A) (hC₁ : C₁ <:+ B) (hD : C.Side D) :
    RunS C κ m true A₁ [] D C₁ (prod C κ m A B) ∧
      Run C κ m true (C.can (A ++ B)) (prod C κ m A B) ∧ prod C κ m A B ∈ SCan C (κ + m) := by
  have hm : 2 * C.τ + 1 ≤ m := by omega
  have hZ' : C.can (A ++ B) = A₁ ++ ([] ++ D) ++ C₁ := by rw [hZ, List.nil_append]
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  obtain ⟨E, hE⟩ := exists_runS hC hS hτ1 hcl hch hκ hκn hm1 hm2 (A₁.length + 1) true A₁ [] D C₁
    C.S (by omega) (by rw [← hZ']; exact hC.can_mem _) (hA.2.infix hA₁.isInfix)
    (hB.2.infix hC₁.isInfix) (short_nil hC hτ1) (by rw [List.nil_append]; exact side_short hC hD)
    (by simp [thr, eps]; linarith) (by omega)
  have hR : Run C κ m true (C.can (A ++ B)) E := by rw [hZ']; exact hE.toRun hm
  have hp := prod_eq hC (thr_tau hκ hm) hR
  rw [hp]
  exact ⟨hE, hR, hR.end_mem hm⟩

theorem prod_triv (hC : C.Axioms) {κ : ℚ} {m : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hm : 2 * C.τ + 1 ≤ m) {A B : List α} (h : C.can (A ++ B) ∈ SCan C (κ + eps C)) :
    prod C κ m A B = C.can (A ++ B) :=
  prod_eq hC (thr_tau hκ hm) (Run.stop (by simpa [thr] using h))

theorem seam_first (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) {κ : ℚ} {m : ℕ}
    (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ) (hm : 2 * C.τ + 1 ≤ m)
    {A B A₁ D C₁ Y P u S a v : List α} (hA : A ∈ SCan C κ) (hB : B ∈ SCan C κ)
    (hZ : C.can (A ++ B) = A₁ ++ D ++ C₁) (hA₁ : A₁ <+: A) (hC₁ : C₁ <:+ B) (hD : C.Side D)
    (t : TurnG C (C.can (A ++ B)) Y P u S a v) (hk : (κ + eps C) * a.length < u.length)
    (hY : Y ∈ SCan C (κ + m)) : prod C κ m A B = Y := by
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hZ' : C.can (A ++ B) = A₁ ++ ([] ++ D) ++ C₁ := by rw [hZ, List.nil_append]
  have bA : Bounded C κ A₁ := hA.2.infix hA₁.isInfix
  have bB : Bounded C κ C₁ := hB.2.infix hC₁.isInfix
  have sD : Short C C.S ([] ++ D) := by rw [List.nil_append]; exact side_short hC hD
  have hθ : κ + C.S ≤ κ + eps C := by unfold eps; linarith
  have hs : SeamAt C (thr C κ m true) (C.can (A ++ B)) P u S := by
    simp only [thr, ite_true]
    refine ⟨t.hA, t.max, ⟨a, t.root, compl_fracPower t.compl, hk⟩, ?_⟩
    intro P₂ w₂ S₂ hZ₂ hM₂ ⟨c₂, hc₂, hf₂, hb₂⟩
    have H₁ := heavy_cut hC bA bB (short_nil hC hτ1) sD hθ le_rfl (by rw [← hZ', t.hA])
      t.root (compl_fracPower t.compl) hk
    have H₂ := heavy_cut hC bA bB (short_nil hC hτ1) sD hθ le_rfl (by rw [← hZ', hZ₂])
      hc₂ hf₂ hb₂
    exact HeavyR.uniq hC hM₂ t.max hc₂ hf₂ t.root (compl_fracPower t.compl) H₂ H₁
  exact prod_eq hC (thr_tau hκ hm) (Run.step hs t (Run.stop (by simpa [thr] using hY)))

end S47h

namespace TowerFull

open S47 S47h

variable {m n τ : ℕ} {R : ℕ∞}

theorem lemma_4_70_tower (T : TowerFull m n τ 0 R) (r : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hτ : 2 ≤ τ) (hτn : τ ≤ n)
    (hspec : T.toTower.RelSpecAt r) {κ : ℚ} (hκ : (n : ℚ) / 2 + τ ≤ κ)
    (hκn : κ + (4 * τ : ℕ) ≤ n) {A B : Wd m}
    (hA : A ∈ SCan (T.toTower.ctxS r τ) κ) (hB : B ∈ SCan (T.toTower.ctxS r τ) κ) :
    ∃ A₁ D C₁, T.can (r - 1) (A ++ B) = A₁ ++ D ++ C₁ ∧ A₁ <+: A ∧ C₁ <:+ B ∧
      (T.toTower.ctxS r τ).Side D ∧
      RunS (T.toTower.ctxS r τ) κ (4 * τ) true A₁ [] D C₁ (prod (T.toTower.ctxS r τ) κ (4 * τ) A B) ∧
      Run (T.toTower.ctxS r τ) κ (4 * τ) true (T.can (r - 1) (A ++ B))
        (prod (T.toTower.ctxS r τ) κ (4 * τ) A B) ∧
      prod (T.toTower.ctxS r τ) κ (4 * τ) A B ∈ SCan (T.toTower.ctxS r τ) (κ + (4 * τ : ℕ)) := by
  obtain ⟨hC, hcl, hS⟩ := T.s47_hyps r hr hR (by omega) hτ hτn hspec
  have hch := T.classifHigh_zero r τ hr hR (T.ih3At_of_relSpec hspec hR (by omega) hr) hτn
  obtain ⟨A', D₁, D₂, D₃, B', X, htri, hA', hB', -, hcan⟩ :=
    T.toTower.ih10_exists hR hA.1 hB.1
  have hD : (T.toTower.ctxS r τ).Side D₃ := ⟨D₁, D₂, D₃, htri, Or.inr (Or.inr rfl)⟩
  have hA₁ : A' <+: A := ⟨D₁ ++ X, by rw [hA', List.append_assoc]⟩
  have hC₁ : B' <:+ B := ⟨FreeGroup.invRev X ++ D₂, by rw [hB']⟩
  refine ⟨A', D₃, B', hcan, hA₁, hC₁, hD, ?_⟩
  exact lemma_4_70 hC hS (show 1 ≤ τ by omega) hcl hch hκ hκn (show 3 * τ + 1 ≤ 4 * τ by omega)
    (show 2 * τ + 2 * τ ≤ 4 * τ by omega) hA hB hcan hA₁ hC₁ hD

end TowerFull

end BurnsideOdd
