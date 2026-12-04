import BurnsideOdd.Shifts12

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd.Shifts12

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls

theorem combBase' : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    (if b0 = false then 1 else 0) + (if b1 = false then 1 else 0) + (if b2 = false then 1 else 0) +
      (if b3 = false then 1 else 0) + (if b4 = false then 1 else 0) + (if b5 = false then 1 else 0) +
      (if b6 = false then 1 else 0) + (if b7 = false then 1 else 0) + (if b8 = false then 1 else 0)
      ≤ 3 →
    (b0 && b1 && b2) = false → (b1 && b2 && b3) = false → (b2 && b3 && b4) = false →
    (b3 && b4 && b5) = false → (b4 && b5 && b6) = false → (b5 && b6 && b7) = false →
    (b6 && b7 && b8) = false →
    ((b0 && b1 && !b2 && b3) || (b1 && b2 && !b3 && b4) || (b2 && b3 && !b4 && b5) ||
      (b3 && b4 && !b5 && b6) || (b4 && b5 && !b6 && b7) || (b5 && b6 && !b7 && b8) ||
      (b0 && !b1 && b2 && b3) || (b1 && !b2 && b3 && b4) || (b2 && !b3 && b4 && b5) ||
      (b3 && !b4 && b5 && b6) || (b4 && !b5 && b6 && b7) || (b5 && !b6 && b7 && b8)) = true := by
  decide

theorem combBase (g : ℕ → Bool)
    (hcnt : ((Finset.range 9).filter (fun i => g i = false)).card ≤ 3)
    (h3 : ∀ i, i + 2 < 9 → ¬ (g i = true ∧ g (i + 1) = true ∧ g (i + 2) = true)) :
    ∃ i, 1 ≤ i ∧ i ≤ 7 ∧ g (i - 1) = true ∧ g i = false ∧ g (i + 1) = true ∧
      ((2 ≤ i ∧ g (i - 2) = true) ∨ (i ≤ 6 ∧ g (i + 2) = true)) := by
  have hc : (if g 0 = false then 1 else 0) + (if g 1 = false then 1 else 0) +
      (if g 2 = false then 1 else 0) + (if g 3 = false then 1 else 0) +
      (if g 4 = false then 1 else 0) + (if g 5 = false then 1 else 0) +
      (if g 6 = false then 1 else 0) + (if g 7 = false then 1 else 0) +
      (if g 8 = false then 1 else 0) ≤ 3 := by
    rw [Finset.card_filter] at hcnt
    simpa [Finset.sum_range_succ] using hcnt
  have t : ∀ i, i + 2 < 9 → (g i && g (i + 1) && g (i + 2)) = false := by
    intro i hi
    have := h3 i hi
    cases h0 : g i <;> cases h1 : g (i + 1) <;> cases h2 : g (i + 2) <;> simp_all
  have key := combBase' (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) hc
    (t 0 (by omega)) (t 1 (by omega)) (t 2 (by omega)) (t 3 (by omega)) (t 4 (by omega))
    (t 5 (by omega)) (t 6 (by omega))
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at key
  rcases key with ((((((((((( h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact ⟨2, by omega, by omega, h.1.1.2, h.1.2, h.2, Or.inl ⟨le_rfl, h.1.1.1⟩⟩
  · exact ⟨3, by omega, by omega, h.1.1.2, h.1.2, h.2, Or.inl ⟨by omega, h.1.1.1⟩⟩
  · exact ⟨4, by omega, by omega, h.1.1.2, h.1.2, h.2, Or.inl ⟨by omega, h.1.1.1⟩⟩
  · exact ⟨5, by omega, by omega, h.1.1.2, h.1.2, h.2, Or.inl ⟨by omega, h.1.1.1⟩⟩
  · exact ⟨6, by omega, by omega, h.1.1.2, h.1.2, h.2, Or.inl ⟨by omega, h.1.1.1⟩⟩
  · exact ⟨7, by omega, by omega, h.1.1.2, h.1.2, h.2, Or.inl ⟨by omega, h.1.1.1⟩⟩
  · exact ⟨1, by omega, by omega, h.1.1.1, h.1.1.2, h.1.2, Or.inr ⟨by omega, h.2⟩⟩
  · exact ⟨2, by omega, by omega, h.1.1.1, h.1.1.2, h.1.2, Or.inr ⟨by omega, h.2⟩⟩
  · exact ⟨3, by omega, by omega, h.1.1.1, h.1.1.2, h.1.2, Or.inr ⟨by omega, h.2⟩⟩
  · exact ⟨4, by omega, by omega, h.1.1.1, h.1.1.2, h.1.2, Or.inr ⟨by omega, h.2⟩⟩
  · exact ⟨5, by omega, by omega, h.1.1.1, h.1.1.2, h.1.2, Or.inr ⟨by omega, h.2⟩⟩
  · exact ⟨6, by omega, by omega, h.1.1.1, h.1.1.2, h.1.2, Or.inr ⟨by omega, h.2⟩⟩

section Struct

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def Allow (W : Wd m) (Tu : ℕ → Prop) (c' : ℕ) (a : Wd m) (e : ℕ) : Prop :=
  Tu c' → ∀ w', OccAt (RankR.ctxR T) (5 * τ + 3) W c' w' →
    ((∃ a' ∈ (RankR.ctxR T).Root, FracPower a' w' ∧ a'.length = a.length) → τ + 1 ≤ e) ∧
    ((¬ ∃ a' ∈ (RankR.ctxR T).Root, FracPower a' w' ∧ a'.length = a.length) → 2 * τ + 1 ≤ e)

theorem allow_big {W : Wd m} {Tu : ℕ → Prop} {c' : ℕ} {a : Wd m} {e : ℕ} (h : 2 * τ + 1 ≤ e) :
    Allow T W Tu c' a e :=
  fun _ _ _ => ⟨fun _ => by omega, fun _ => h⟩

theorem allow_not {W : Wd m} {Tu : ℕ → Prop} {c' : ℕ} {a : Wd m} {e : ℕ} (h : ¬ Tu c') :
    Allow T W Tu c' a e :=
  fun ht => absurd ht h

theorem allow_same {W : Wd m} {Tu : ℕ → Prop} {c' : ℕ} {a u : Wd m} {e : ℕ}
    (hu : ∀ w', OccAt (RankR.ctxR T) (5 * τ + 3) W c' w' → w' = u)
    (ha : a ∈ (RankR.ctxR T).Root) (hf : FracPower a u) (h : τ + 1 ≤ e) :
    Allow T W Tu c' a e :=
  fun _ w' ho => ⟨fun _ => h, fun hn => absurd ⟨a, ha, by rw [hu w' ho]; exact hf, rfl⟩ hn⟩

structure HStruct (W : Wd m) (q q₁ : ℕ) (Tu Nw : ℕ → Prop) (eA eB : ℕ) : Prop where
  turned : ∀ c w a, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Tu c → a ∈ (RankR.ctxR T).Root →
    FracPower a w → ∀ eL eR, (∀ c', Adj T W c' c → Allow T W Tu c' a eL) →
      (∀ c', Adj T W c c' → Allow T W Tu c' a eR) →
      (9 * τ + 6) * a.length < w.length + (eL + eR) * a.length
  new : ∀ c w a, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Nw c → a ∈ (RankR.ctxR T).Root →
    FracPower a w → ¬ Tu c ∧ (∃ c', Tu c' ∧ (Adj T W c' c ∨ Adj T W c c')) ∧
      ∀ eL eR, (∀ c', Adj T W c' c → Allow T W Tu c' a eL) →
        (∀ c', Adj T W c c' → Allow T W Tu c' a eR) →
        w.length < (5 * τ + 3 + eL + eR) * a.length
  zoneL : (∃ c w c' w' c'' w'', OccAt (RankR.ctxR T) (5 * τ + 3) W c w ∧
      OccAt (RankR.ctxR T) (5 * τ + 3) W c' w' ∧ OccAt (RankR.ctxR T) (5 * τ + 3) W c'' w'' ∧
      q < c ∧ c < c' ∧ c' < c'' ∧ c'' ≤ eA) →
    ZoneSide T W q eA
  zoneR : (∃ c w c' w' c'' w'', OccAt (RankR.ctxR T) (5 * τ + 3) W c w ∧
      OccAt (RankR.ctxR T) (5 * τ + 3) W c' w' ∧ OccAt (RankR.ctxR T) (5 * τ + 3) W c'' w'' ∧
      c < c' ∧ c' < c'' ∧ c'' + w''.length < q₁ ∧ W.length ≤ c + w.length + eB) →
    ZoneSide T (winv (RankR.ctxR T).inv W) (W.length - q₁) eB
  bridge : ∀ s : Finset ℕ, (∀ c ∈ s, ¬ Nw c ∧ ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w ∧
      q < c ∧ eA < c ∧ c + w.length < q₁ ∧ c + w.length + eB < W.length) → s.card ≤ 3

def LemmaF : Prop :=
  ∀ (W Pre Y Post u a : Wd m) (N p r : ℕ) (kind : Bool) (seq σ : List ℕ),
    W = Pre ++ GapMid.pw Y N ++ Post → Primitive Y → Y ∉ (RankR.ctxR T).Root →
    W ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) →
    (RankR.ctxR T).WordHyp (5 * τ + 3) W →
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
      kind seq σ →
    Pre.length < p → p ≤ Pre.length + Y.length →
    p + 3 * Y.length + u.length < Pre.length + N * Y.length →
    (∀ s, s ≤ 3 → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u) →
    u.length < 2 * Y.length →
    r + 4 < seq.length → pt seq (r + 1) = p → pt seq (r + 2) = p + Y.length →
    pt seq (r + 3) = p + 2 * Y.length → pt seq (r + 4) = p + 3 * Y.length →
    pt seq r ≤ Pre.length → RankR.mSeq (r + 2) = RankR.mSeq (r + 3) → r % 2 = 1 →
    a ∈ (RankR.ctxR T).Root → FracPower a u →
    (8 * τ + 4) * a.length < u.length ∧
      p - Pre.length < (Y.length - u.length) + (4 * τ + 1) * a.length

theorem adj_of_allSh (hC : (RankR.ctxR T).Axioms) (hτ1 : 1 ≤ τ) {W u : Wd m} {q N v p M : ℕ}
    (hv : 0 < v)
    (hocc : ∀ j, j < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + j * v) u)
    (hq : q < p) (hend : p + (M - 1) * v + u.length < q + N * v)
    (hall : AllSh T W q N v p M) {i : ℕ} (hi : i + 1 < M) :
    Adj T W (p + i * v) (p + (i + 1) * v) := by
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  have e1 : (i + 1) * v = i * v + v := by ring
  refine ⟨by omega, ⟨u, hocc i (by omega)⟩, ⟨u, hocc (i + 1) hi⟩, ?_⟩
  rintro x wx hx ⟨hx1, hx2⟩
  have hend' := OccAt.lt_end hC hθ hx (hocc (i + 1) hi) hx2
  have hm : (i + 1) * v ≤ (M - 1) * v := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨j, hj, hxj⟩ := hall x wx hx (by omega) (by omega)
  have g1 : i < j := by
    by_contra hc
    have : j * v ≤ i * v := Nat.mul_le_mul_right _ (by omega)
    omega
  have g2 : (i + 1) * v ≤ j * v := Nat.mul_le_mul_right _ (by omega)
  omega

theorem interior_not_new (hC : (RankR.ctxR T).Axioms) (hτ1 : 1 ≤ τ) {W u a : Wd m}
    {q q₁ N v p M eA eB : ℕ} {Tu Nw : ℕ → Prop}
    (HS : HStruct T W q q₁ Tu Nw eA eB) (hv : 0 < v)
    (hocc : ∀ j, j < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + j * v) u)
    (hq : q < p) (hend : p + (M - 1) * v + u.length < q + N * v)
    (hall : AllSh T W q N v p M)
    (ha : a ∈ (RankR.ctxR T).Root) (hfa : FracPower a u)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < M) : ¬ Nw (p + j * v) := by
  intro hNw
  have adjL : Adj T W (p + (j - 1) * v) (p + j * v) := by
    have := adj_of_allSh T hC hτ1 hv hocc hq hend hall (i := j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj1] at this
  have adjR : Adj T W (p + j * v) (p + (j + 1) * v) :=
    adj_of_allSh T hC hτ1 hv hocc hq hend hall (i := j) hj2
  obtain ⟨hnT, ⟨c', hTc', hadj⟩, hmeas⟩ := HS.new _ u a (hocc j (by omega)) hNw ha hfa
  have hlen := hmeas (τ + 1) (τ + 1)
    (fun c'' hA => by
      have e := Adj.left_unique T hA adjL
      subst e
      exact allow_same T (fun w' ho => OccAt.unique ho (hocc (j - 1) (by omega))) ha hfa le_rfl)
    (fun c'' hA => by
      have e := Adj.right_unique T hA adjR
      subst e
      exact allow_same T (fun w' ho => OccAt.unique ho (hocc (j + 1) hj2)) ha hfa le_rfl)
  have e1 : (5 * τ + 3 + (τ + 1) + (τ + 1)) * a.length = 7 * (τ * a.length) + 5 * a.length := by
    ring
  have e2 : (9 * τ + 6) * a.length = 9 * (τ * a.length) + 6 * a.length := by ring
  rcases hadj with hL | hR
  · have e := Adj.left_unique T hL adjL
    subst e
    have hT := HS.turned _ u a (hocc (j - 1) (by omega)) hTc' ha hfa (2 * τ + 1) 0
      (fun c'' _ => allow_big T le_rfl)
      (fun c'' hA => by
        have e := Adj.right_unique T hA adjL
        subst e
        exact allow_not T hnT)
    have e3 : (2 * τ + 1 + 0) * a.length = 2 * (τ * a.length) + a.length := by ring
    omega
  · have e := Adj.right_unique T hR adjR
    subst e
    have hT := HS.turned _ u a (hocc (j + 1) hj2) hTc' ha hfa 0 (2 * τ + 1)
      (fun c'' hA => by
        have e := Adj.left_unique T hA adjR
        subst e
        exact allow_not T hnT)
      (fun c'' _ => allow_big T le_rfl)
    have e3 : (0 + (2 * τ + 1)) * a.length = 2 * (τ * a.length) + a.length := by ring
    omega

theorem bridge_run_le {W : Wd m} {q q₁ v p eA eB : ℕ} {Tu Nw : ℕ → Prop}
    (HS : HStruct T W q q₁ Tu Nw eA eB) (hv : 0 < v) {lo hi : ℕ} (hlh : lo ≤ hi)
    (h : ∀ j, lo ≤ j → j ≤ hi → ¬ Nw (p + j * v) ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) W (p + j * v) w ∧ q < p + j * v ∧ eA < p + j * v ∧
        p + j * v + w.length < q₁ ∧ p + j * v + w.length + eB < W.length) :
    hi + 1 ≤ lo + 3 := by
  have hinj : Function.Injective (fun j : ℕ => p + j * v) := by
    intro i j hij
    have : i * v = j * v := by simpa using hij
    exact Nat.eq_of_mul_eq_mul_right hv this
  have hcard := HS.bridge ((Finset.Icc lo hi).image (fun j => p + j * v)) (by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact h j h1 h2)
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc] at hcard
  omega

set_option maxHeartbeats 1600000 in
theorem no_five_bridge (hC : (RankR.ctxR T).Axioms) (hτ1 : 1 ≤ τ)
    {W Pre Y Post u : Wd m} {N t eA eB : ℕ} {Tu Nw : ℕ → Prop}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post) (hY : 0 < Y.length)
    (HS : HStruct T W Pre.length (Pre.length + N * Y.length) Tu Nw eA eB)
    (hocc : ∀ j, j ≤ 4 → OccAt (RankR.ctxR T) (5 * τ + 3) W (t + j * Y.length) u)
    (hq : Pre.length < t) (hend : t + 4 * Y.length + u.length < Pre.length + N * Y.length)
    (heA : eA < t) (heB : t + 4 * Y.length + u.length + eB < W.length)
    {c : ℕ} {w : Wd m} (hns : OccAt (RankR.ctxR T) (5 * τ + 3) W c w) (h1 : Pre.length < c)
    (h2 : c + w.length < Pre.length + N * Y.length) (hw2 : w.length < 2 * Y.length)
    (hne : c % Y.length ≠ t % Y.length) : False := by
  classical
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  obtain ⟨y0, hy0, hy0l, hy0h⟩ := between_of_nonshift T hW hY hns h1 h2 hw2 hq (by omega) hne
  have hP : ∃ x, t < x ∧ ∃ wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx := ⟨y0, hy0l, w, hy0⟩
  obtain ⟨y, ⟨hyt, wy, hy⟩, hymin⟩ :
      ∃ y, (t < y ∧ ∃ wx, OccAt (RankR.ctxR T) (5 * τ + 3) W y wx) ∧
        ∀ x, (t < x ∧ ∃ wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx) → y ≤ x :=
    ⟨Nat.find hP, Nat.find_spec hP, fun x hx => Nat.find_min' hP hx⟩
  have hyv : y < t + Y.length := lt_of_le_of_lt (hymin y0 ⟨hy0l, w, hy0⟩) hy0h
  have hno1 : ∀ x wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx → ¬ (t < x ∧ x < y) := by
    rintro x wx hx ⟨g1, g2⟩
    have := hymin x ⟨g1, wx, hx⟩
    omega
  have o0 := hocc 0 (by omega)
  rw [Nat.zero_mul, Nat.add_zero] at o0
  have o1 := hocc 1 (by omega)
  rw [Nat.one_mul] at o1
  have hyend := OccAt.lt_end hC hθ hy o1 hyv
  obtain ⟨a, ha, hfa, -⟩ := o0.root
  obtain ⟨ay, hay, hfay, -⟩ := hy.root
  have hjv : ∀ j, j ≤ 3 → j * Y.length ≤ 3 * Y.length := fun j hj => Nat.mul_le_mul_right _ hj
  have oy : ∀ j, j ≤ 3 → OccAt (RankR.ctxR T) (5 * τ + 3) W (y + j * Y.length) wy := by
    intro j hj
    have := hjv j hj
    exact OccAt.shift hW hy (by omega) (by omega) (by omega) (by omega)
      (Nat.add_mul_mod_self_right _ _ _)
  have adjTY : ∀ j, j ≤ 3 → Adj T W (t + j * Y.length) (y + j * Y.length) := by
    intro j hj
    have := hjv j hj
    exact ⟨by omega, ⟨u, hocc j (by omega)⟩, ⟨wy, oy j hj⟩,
      adj_shift T hC hθ hW o0 hy hyt hno1 hq (oy j hj) (by omega)⟩
  by_cases hex : ∃ x wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx ∧ y < x ∧ x < t + Y.length
  ·
    obtain ⟨x0, wx0, hx0, hx0l, hx0h⟩ := hex
    have hP' : ∃ x, y < x ∧ ∃ wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx := ⟨x0, hx0l, wx0, hx0⟩
    obtain ⟨y', ⟨hy'y, wy', hy'⟩, hy'min⟩ :
        ∃ y', (y < y' ∧ ∃ wx, OccAt (RankR.ctxR T) (5 * τ + 3) W y' wx) ∧
          ∀ x, (y < x ∧ ∃ wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx) → y' ≤ x :=
      ⟨Nat.find hP', Nat.find_spec hP', fun x hx => Nat.find_min' hP' hx⟩
    have hy'v : y' < t + Y.length := lt_of_le_of_lt (hy'min x0 ⟨hx0l, wx0, hx0⟩) hx0h
    have hno2 : ∀ x wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx → ¬ (y < x ∧ x < y') := by
      rintro x wx hx ⟨g1, g2⟩
      have := hy'min x ⟨g1, wx, hx⟩
      omega
    have hy'end := OccAt.lt_end hC hθ hy' o1 hy'v
    obtain ⟨ay', hay', hfay', -⟩ := hy'.root
    have oy' : ∀ j, j ≤ 3 → OccAt (RankR.ctxR T) (5 * τ + 3) W (y' + j * Y.length) wy' := by
      intro j hj
      have := hjv j hj
      exact OccAt.shift hW hy' (by omega) (by omega) (by omega) (by omega)
        (Nat.add_mul_mod_self_right _ _ _)
    have adjYY : ∀ j, j ≤ 3 → Adj T W (y + j * Y.length) (y' + j * Y.length) := by
      intro j hj
      have := hjv j hj
      exact ⟨by omega, ⟨wy, oy j hj⟩, ⟨wy', oy' j hj⟩,
        adj_shift T hC hθ hW hy hy' hy'y hno2 (by omega) (oy' j hj) (by omega)⟩
    have key : ∀ j, j ≤ 3 → ∃ x wx, t + j * Y.length ≤ x ∧ x < t + (j + 1) * Y.length ∧ ¬ Nw x ∧
        OccAt (RankR.ctxR T) (5 * τ + 3) W x wx ∧
        x + wx.length < t + (j + 1) * Y.length + u.length := by
      intro j hj
      have e1 : (j + 1) * Y.length = j * Y.length + Y.length := by ring
      by_cases n1 : Nw (t + j * Y.length)
      swap
      · exact ⟨_, u, le_rfl, by omega, n1, hocc j (by omega), by omega⟩
      by_cases n2 : Nw (y + j * Y.length)
      swap
      · exact ⟨_, wy, by omega, by omega, n2, oy j hj, by omega⟩
      by_cases n3 : Nw (y' + j * Y.length)
      swap
      · exact ⟨_, wy', by omega, by omega, n3, oy' j hj, by omega⟩
      exfalso
      obtain ⟨-, ⟨c', hTc', hadj⟩, -⟩ := HS.new _ wy ay (oy j hj) n2 hay hfay
      rcases hadj with hL | hR
      · have e := Adj.left_unique T hL (adjTY j hj)
        subst e
        exact (HS.new _ u a (hocc j (by omega)) n1 ha hfa).1 hTc'
      · have e := Adj.right_unique T hR (adjYY j hj)
        subst e
        exact (HS.new _ wy' ay' (oy' j hj) n3 hay' hfay').1 hTc'
    choose! f g hf using key
    have hinj : Set.InjOn f (Finset.range 4 : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have := Nat.mul_le_mul_right Y.length (show i + 1 ≤ j by omega)
        have a1 := (hf i (by omega)).2.1
        have a2 := (hf j (by omega)).1
        omega
      · have := Nat.mul_le_mul_right Y.length (show j + 1 ≤ i by omega)
        have a1 := (hf j (by omega)).2.1
        have a2 := (hf i (by omega)).1
        omega
    have hcard := HS.bridge ((Finset.range 4).image f) (by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      have hj' : j ≤ 3 := by have := Finset.mem_range.mp hj; omega
      obtain ⟨b1, b2, b3, b4, b5⟩ := hf j hj'
      have := Nat.mul_le_mul_right Y.length (show j + 1 ≤ 4 by omega)
      exact ⟨b3, g j, b4, by omega, by omega, by omega, by omega⟩)
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega
  ·
    push Not at hex
    have hno3 : ∀ x wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx →
        ¬ (y < x ∧ x < t + Y.length) := by
      rintro x wx hx ⟨g1, g2⟩
      have := hex x wx hx g1
      omega
    have adjYT : ∀ j, j ≤ 3 → Adj T W (y + j * Y.length) (t + (j + 1) * Y.length) := by
      intro j hj
      have e1 : (j + 1) * Y.length = j * Y.length + Y.length := by ring
      have e2 : t + (j + 1) * Y.length = t + Y.length + j * Y.length := by ring
      have oj1 := hocc (j + 1) (by omega)
      have := Nat.mul_le_mul_right Y.length (show j + 1 ≤ 4 by omega)
      refine ⟨by omega, ⟨wy, oy j hj⟩, ⟨u, oj1⟩, ?_⟩
      rw [e2]
      exact adj_shift T hC hθ hW hy o1 hyv hno3 (by omega) (by rw [← e2]; exact oj1) (by omega)
    obtain ⟨pos, hpos⟩ : ∃ pos : ℕ → ℕ, ∀ i, pos i =
        if i % 2 = 0 then t + (i / 2) * Y.length else y + (i / 2) * Y.length := ⟨_, fun _ => rfl⟩
    obtain ⟨wd, hwd⟩ : ∃ wd : ℕ → Wd m, ∀ i, wd i = if i % 2 = 0 then u else wy :=
      ⟨_, fun _ => rfl⟩
    have pe : ∀ j, pos (2 * j) = t + j * Y.length := by
      intro j
      have h1 : 2 * j % 2 = 0 := by omega
      have h2 : 2 * j / 2 = j := by omega
      simp [hpos, h1, h2]
    have po : ∀ j, pos (2 * j + 1) = y + j * Y.length := by
      intro j
      have h1 : (2 * j + 1) % 2 = 1 := by omega
      have h2 : (2 * j + 1) / 2 = j := by omega
      simp [hpos, h1, h2]
    have we : ∀ j, wd (2 * j) = u := fun j => by
      have h1 : 2 * j % 2 = 0 := by omega
      simp [hwd, h1]
    have wo : ∀ j, wd (2 * j + 1) = wy := fun j => by
      have h1 : (2 * j + 1) % 2 = 1 := by omega
      simp [hwd, h1]
    have wd2 : ∀ i, wd (i + 2) = wd i := by
      intro i
      rw [hwd, hwd, show (i + 2) % 2 = i % 2 by omega]
    have occP : ∀ i, i < 9 → OccAt (RankR.ctxR T) (5 * τ + 3) W (pos i) (wd i) := by
      intro i hi
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [pe, we]; exact hocc j (by omega)
      · rw [po, wo]; exact oy j (by omega)
    have adjP : ∀ i, i < 8 → Adj T W (pos i) (pos (i + 1)) := by
      intro i hi
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [pe, po]; exact adjTY j (by omega)
      · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, po, pe]; exact adjYT j (by omega)
    have bnd : ∀ i, i < 9 → t ≤ pos i ∧ pos i + (wd i).length ≤ t + 4 * Y.length + u.length := by
      intro i hi
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [pe, we]
        have := Nat.mul_le_mul_right Y.length (show j ≤ 4 by omega)
        omega
      · rw [po, wo]
        have := hjv j (by omega)
        omega
    have mono' : ∀ d i, i + d + 1 < 9 → pos i < pos (i + d + 1) := by
      intro d
      induction d with
      | zero => intro i hi; exact (adjP i (by omega)).1
      | succ d ih =>
        intro i hi
        exact lt_trans (ih i (by omega)) (adjP (i + d + 1) (by omega)).1
    have mono : ∀ i j, i < j → j < 9 → pos i < pos j := by
      intro i j hij hj
      have := mono' (j - i - 1) i (by omega)
      rwa [show i + (j - i - 1) + 1 = j by omega] at this
    have rt : ∀ i, i < 9 → ∃ b ∈ (RankR.ctxR T).Root, FracPower b (wd i) := by
      intro i hi
      obtain ⟨b, hb, hfb, -⟩ := (occP i hi).root
      exact ⟨b, hb, hfb⟩
    have notTu : ∀ i, i < 9 → Nw (pos i) → ¬ Tu (pos i) := by
      intro i hi hN
      obtain ⟨b, hb, hfb⟩ := rt i hi
      exact (HS.new _ _ b (occP i hi) hN hb hfb).1
    have F2 : ∀ i, 1 ≤ i → i ≤ 7 → Nw (pos i) → Tu (pos (i - 1)) ∨ Tu (pos (i + 1)) := by
      intro i hi1 hi7 hN
      obtain ⟨b, hb, hfb⟩ := rt i (by omega)
      obtain ⟨-, ⟨c', hTc', hadj⟩, -⟩ := HS.new _ _ b (occP i (by omega)) hN hb hfb
      have hA := adjP (i - 1) (by omega)
      rw [Nat.sub_add_cancel hi1] at hA
      rcases hadj with hL | hR
      · have e := Adj.left_unique T hL hA
        subst e
        exact Or.inl hTc'
      · have e := Adj.right_unique T hR (adjP i (by omega))
        subst e
        exact Or.inr hTc'
    obtain ⟨g, hg⟩ : ∃ g : ℕ → Bool, ∀ i, g i = true ↔ Nw (pos i) :=
      ⟨fun i => decide (Nw (pos i)), fun i => by simp⟩
    have hgf : ∀ i, g i = false → ¬ Nw (pos i) := by
      intro i h hN
      rw [(hg i).2 hN] at h
      exact Bool.noConfusion h
    have hinj : Set.InjOn pos (((Finset.range 9).filter (fun i => g i = false) : Finset ℕ) : Set ℕ) := by
      intro i hi j hj hij
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have := mono i j h hj'
        omega
      · have := mono j i h hi'
        omega
    have hcnt : ((Finset.range 9).filter (fun i => g i = false)).card ≤ 3 := by
      have hc := HS.bridge (((Finset.range 9).filter (fun i => g i = false)).image pos) (by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hiBase, hgi⟩ := Finset.mem_filter.mp hi
        have hiBase' := Finset.mem_range.mp hiBase
        obtain ⟨b1, b2⟩ := bnd i hiBase'
        exact ⟨hgf i hgi, wd i, occP i hiBase', by omega, by omega, by omega, by omega⟩)
      rwa [Finset.card_image_of_injOn hinj] at hc
    have h3 : ∀ i, i + 2 < 9 → ¬ (g i = true ∧ g (i + 1) = true ∧ g (i + 2) = true) := by
      rintro i hi ⟨g0, g1, g2⟩
      have N0 := (hg i).1 g0
      have N1 := (hg (i + 1)).1 g1
      have N2 := (hg (i + 2)).1 g2
      rcases F2 (i + 1) (by omega) (by omega) N1 with h | h
      · rw [Nat.add_sub_cancel] at h
        exact notTu i (by omega) N0 h
      · exact notTu (i + 2) (by omega) N2 h
    obtain ⟨i, hi1, hi7, g1, g0, g2, hside⟩ := combBase g hcnt h3
    have N1 := (hg (i - 1)).1 g1
    have N2 := (hg (i + 1)).1 g2
    obtain ⟨i', hi', N3, hw', hTu⟩ : ∃ i', i' < 9 ∧ Nw (pos i') ∧ wd i' = wd i ∧ Tu (pos i) := by
      rcases hside with ⟨h2i, g3⟩ | ⟨h6, g3⟩
      · have N3 := (hg (i - 2)).1 g3
        refine ⟨i - 2, by omega, N3, ?_, ?_⟩
        · have := wd2 (i - 2)
          rw [Nat.sub_add_cancel h2i] at this
          exact this.symm
        · rcases F2 (i - 1) (by omega) (by omega) N1 with h | h
          · rw [show i - 1 - 1 = i - 2 by omega] at h
            exact absurd h (notTu (i - 2) (by omega) N3)
          · rwa [Nat.sub_add_cancel hi1] at h
      · have N3 := (hg (i + 2)).1 g3
        refine ⟨i + 2, by omega, N3, wd2 i, ?_⟩
        rcases F2 (i + 1) (by omega) (by omega) N2 with h | h
        · rwa [Nat.add_sub_cancel] at h
        · exact absurd h (notTu (i + 2) (by omega) N3)
    obtain ⟨b, hb, hfb⟩ := rt i (by omega)
    have hAl := adjP (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi1] at hAl
    have hT := HS.turned _ _ b (occP i (by omega)) hTu hb hfb 0 0
      (fun c'' hA => by
        have e := Adj.left_unique T hA hAl
        subst e
        exact allow_not T (notTu (i - 1) (by omega) N1))
      (fun c'' hA => by
        have e := Adj.right_unique T hA (adjP i (by omega))
        subst e
        exact allow_not T (notTu (i + 1) (by omega) N2))
    have hN := (HS.new _ _ b (occP i' hi') N3 hb (by rw [hw']; exact hfb)).2.2
      (2 * τ + 1) (2 * τ + 1) (fun _ _ => allow_big T le_rfl) (fun _ _ => allow_big T le_rfl)
    rw [hw'] at hN
    have e1 : (9 * τ + 6) * b.length = 9 * (τ * b.length) + 6 * b.length := by ring
    have e2 : (5 * τ + 3 + (2 * τ + 1) + (2 * τ + 1)) * b.length =
        9 * (τ * b.length) + 5 * b.length := by ring
    have e3 : (0 + 0) * b.length = 0 := by ring
    omega

end Struct

end BurnsideOdd.Shifts12
