import BurnsideOdd.Section71e2

namespace BurnsideOdd

namespace S71c

variable {α : Type*}

open S71 S71b

section Shift2

variable {C : RankCtx α} {θ : ℕ}

def SideShift2 (C : RankCtx α) (θ : ℕ) (A Pre X : List α) (N : ℕ) : Prop :=
  (∃ Post, A = Pre ++ (List.replicate N X).flatten ++ Post) →
  ∀ σ σ' : List ℕ, σ.Nodup → σ'.Nodup → (∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels) →
  (∀ c ∈ σ', c ∈ (TState.ofWord C θ A).labels) →
  ∀ (p a q : ℕ) (up ua uq : List α),
    succOf p (TState.ofWord C θ A).labels = some a →
    succOf a (TState.ofWord C θ A).labels = some q →
    succOf (p + X.length) (TState.ofWord C θ A).labels = some (a + X.length) →
    succOf (a + X.length) (TState.ofWord C θ A).labels = some (q + X.length) →
    OccAt C θ A p up → OccAt C θ A a ua → OccAt C θ A q uq →
    OccAt C θ A (p + X.length) up → OccAt C θ A (a + X.length) ua →
    OccAt C θ A (q + X.length) uq →
    Pre.length < p → q + X.length + uq.length < Pre.length + N * X.length →
    (p ∈ σ ↔ p + X.length ∈ σ') → (a ∈ σ ↔ a + X.length ∈ σ') →
    (q ∈ σ ↔ q + X.length ∈ σ') →
    ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C σ a z B →
      (TState.ofWord C θ A).Side C σ' (a + X.length) z' B' → z.length = z'.length

theorem SideShift2.toSideShift {A Pre X : List α} {N : ℕ} (h : SideShift2 C θ A Pre X N) :
    SideShift C θ A Pre X N := by
  intro hA σ hσ hσl p a q up ua uq h1 h2 h3 h4 o1 o2 o3 o4 o5 o6 b1 b2 c1 c2 c3 z z' B B' s1 s2
  exact h hA σ σ hσ hσ hσl hσl p a q up ua uq h1 h2 h3 h4 o1 o2 o3 o4 o5 o6 b1 b2 c1 c2 c3
    z z' B B' s1 s2

end Shift2

section End

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem mem_toggle_self {ι : Type*} [DecidableEq ι] {j : ι} {σ : List ι} (h : σ.Nodup) :
    j ∈ toggle j σ ↔ j ∉ σ := by
  by_cases hj : j ∈ σ
  · have e : toggle j σ = σ.erase j := by simp [toggle, hj]
    rw [e]
    exact ⟨fun hm => absurd hm (not_mem_erase_self h j), fun hn => absurd hj hn⟩
  · have e : toggle j σ = j :: σ := by simp [toggle, hj]
    rw [e]
    simp [hj]

theorem succ_cand (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ} {kind : Bool}
    {seq σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ) {j : ℕ}
    (hj : j + 1 < seq.length) :
    succOf (pt seq j) (TState.ofWord C θ A).labels = some (pt seq (j + 1)) := by
  obtain ⟨d, hd⟩ := getElem?_of_infix hc.common.consecutive
  have h1 := hd j (pt seq j) (get_pt (by omega))
  have h2 := hd (j + 1) (pt seq (j + 1)) (get_pt hj)
  rw [← Nat.add_assoc] at h2
  exact succOf_of_getElem? _ (d + j) (TState.ofWord_nodup hC H) h1 h2

theorem side_B (hC : C.Axioms) (H : C.WordHyp θ A) {ρ : List ℕ} (hρ : ρ.Nodup) {a : ℕ}
    {P x k y S b : List α} (ho : (TState.ofWord C θ A).Occ C a P x k y S b) {z : List α} {B : ℕ}
    (h : (TState.ofWord C θ A).Side C ρ a z B) : B = b.length := by
  have hs := TState.ofWord_invG hC H
  by_cases ha : a ∈ ρ
  · exact (TState.side_v_bound hC H.S_pos H.S_le H.τ_le _ hs hρ ha ho h).1
  · exact (TState.side_u_bound hC H.S_pos H.S_le H.τ_le _ hs hρ ha ho h).1

theorem label_eq_side (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    {p q : ℕ} (hp1 : 1 ≤ p) (hp : p + 1 < seq.length) (hq1 : 1 ≤ q) (hq : q + 1 < seq.length)
    {u : List α} (ho : OccAt C θ A (pt seq p) u) (ho' : OccAt C θ A (pt seq q) u)
    (hzz : ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C σ (pt seq p) z B →
      (TState.ofWord C θ A).Side C σ (pt seq q) z' B' → z.length = z'.length) :
    m p = m q := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hcc := hc.common
  obtain ⟨P1, x1, k1, y1, S1, b1, hu1, hoc1, hb1, hfb1, hl1⟩ := ho.state hC H
  obtain ⟨P2, x2, k2, y2, S2, b2, hu2, hoc2, hb2, hfb2, -⟩ := ho'.state hC H
  have hbl : b2.length = b1.length := hC.root_length_eq hb1 hb2 hfb1 hfb2 hl1
  obtain ⟨z, B, hz, hz2⟩ := hc.c2 p (pt seq p) hp1 hp (get_pt (by omega))
  obtain ⟨z', B', hz', hz2'⟩ := hc.c2 q (pt seq q) hq1 hq (get_pt (by omega))
  have hzl := hzz z z' B B' hz hz'
  have hlab1 := ho.mem_labels hC H
  have hlab2 := ho'.mem_labels hC H
  obtain ⟨hB1, hI1⟩ := hcc.interval hC H.S_pos H.S_le H.τ_le hs hnd (p := p) hp1
    (get_pt (by omega)) (get_pt hp) hoc1 (hBd _ hlab1 _ _ _ _ _ _ hoc1) hz
  obtain ⟨hB2, hI2⟩ := hcc.interval hC H.S_pos H.S_le H.τ_le hs hnd (p := q) hq1
    (get_pt (by omega)) (get_pt hq) hoc2 (hBd _ hlab2 _ _ _ _ _ _ hoc2) hz'
  subst hB1 hB2
  have e1 : C.S * b1.length + (C.τ + 1) * b1.length = (C.S + C.τ + 1) * b1.length := by ring
  have e2 : C.S * b2.length + (C.τ + 1) * b2.length = (C.S + C.τ + 1) * b2.length := by ring
  rw [e1] at hI1
  rw [e2] at hI2
  exact label_eq_of_interval (μ := C.S + C.τ + 1) hm hgap
    (hC.root_primitive b1 hb1).length_pos (hC.root_primitive b2 hb2).length_pos
    hI1 hz2 hI2 hz2' (by rw [hzl, hbl])

theorem choice_eq (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    {p q : ℕ} (hp1 : 1 ≤ p) (hp : p + 1 < seq.length) (hq1 : 1 ≤ q) (hq : q + 1 < seq.length)
    {u : List α} (ho : OccAt C θ A (pt seq p) u) (ho' : OccAt C θ A (pt seq q) u) :
    (pt seq p ∈ σ ↔ pt seq q ∈ σ) := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  obtain ⟨P1, x1, k1, y1, S1, b1, hu1, hoc1, hb1, hfb1, hl1⟩ := ho.state hC H
  obtain ⟨P2, x2, k2, y2, S2, b2, hu2, hoc2, hb2, hfb2, -⟩ := ho'.state hC H
  have hbl : b2.length = b1.length := hC.root_length_eq hb1 hb2 hfb1 hfb2 hl1
  exact hc.common.lemma_7_4 hC H.S_pos H.S_le H.τ_le hs hnd hm h21 hlam (i := p) (j := q)
    hp1 hq1 (get_pt (by omega)) (get_pt (by omega)) hoc1 hoc2
    (by rw [← hu1, ← hu2, hbl]) (fun h => absurd h (by omega))

theorem core_end (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    {b : ℕ} {u : List α} (hb : 1 ≤ b) (hT : b + 5 = seq.length)
    (hocc : ∀ q, b ≤ q → q ≤ b + 4 → OccAt C θ A (pt seq q) u)
    (hside2 : ∀ q, b + 1 ≤ q → q ≤ b + 2 → ∀ σ₁ σ₂ : List ℕ, σ₁.Nodup → σ₂.Nodup →
      (∀ c ∈ σ₁, c ∈ (TState.ofWord C θ A).labels) →
      (∀ c ∈ σ₂, c ∈ (TState.ofWord C θ A).labels) →
      (pt seq (q - 1) ∈ σ₁ ↔ pt seq q ∈ σ₂) → (pt seq q ∈ σ₁ ↔ pt seq (q + 1) ∈ σ₂) →
      (pt seq (q + 1) ∈ σ₁ ↔ pt seq (q + 2) ∈ σ₂) →
      ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C σ₁ (pt seq q) z B →
        (TState.ofWord C θ A).Side C σ₂ (pt seq (q + 1)) z' B' → z.length = z'.length) :
    False := by
  have hnd := TState.ofWord_nodup hC H
  have hcc := hc.common
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
    fun c hcσ => hcc.consecutive.subset (hcc.sub c hcσ)
  have hlab : ∀ q, q < seq.length → pt seq q ∈ (TState.ofWord C θ A).labels :=
    fun q hq => hcc.consecutive.subset (pt_mem hq)
  have hsorted : seq.Pairwise (· < ·) :=
    (TState.ofWord_sorted hC H).sublist hcc.consecutive.sublist
  have hne : ∀ i j, i < seq.length → j < seq.length → i ≠ j → pt seq i ≠ pt seq j := by
    intro i j hi hj hij e
    exact hij (eq_of_pt_eq hsorted hi hj e)
  have ch : ∀ q, b ≤ q → q ≤ b + 2 → (pt seq q ∈ σ ↔ pt seq (q + 1) ∈ σ) := fun q h1 h2 =>
    choice_eq hC H hm h21 hlam hc (by omega) (by omega) (by omega) (by omega)
      (hocc q h1 (by omega)) (hocc (q + 1) (by omega) (by omega))
  obtain ⟨P0, x0, k0, y0, S0, β, hu0, hoc0, hβ, hfβ, hlβ⟩ := (hocc b le_rfl (by omega)).state hC H
  have hBβ : ∀ q, b ≤ q → q ≤ b + 4 → ∀ ρ : List ℕ, ρ.Nodup → ∀ z B,
      (TState.ofWord C θ A).Side C ρ (pt seq q) z B → B = β.length := by
    intro q h1 h2 ρ hρ z B hz
    obtain ⟨P1, x1, k1, y1, S1, b1, hu1, hoc1, hb1, hfb1, -⟩ := (hocc q h1 h2).state hC H
    rw [side_B hC H hρ hoc1 hz]
    exact hC.root_length_eq hβ hb1 hfβ hfb1 hlβ
  have hβpos : 0 < β.length := (hC.root_primitive β hβ).length_pos
  have tn : ∀ ρ : List ℕ, ρ.Nodup → ∀ j, j < seq.length → (toggle (pt seq j) ρ).Nodup :=
    fun ρ hρ j _ => toggle_nodup hρ
  have tl : ∀ j, j < seq.length → ∀ c ∈ toggle (pt seq j) σ, c ∈ (TState.ofWord C θ A).labels := by
    intro j hj c hc'
    by_cases e : c = pt seq j
    · rw [e]
      exact hlab j hj
    · exact hσl c ((mem_toggle_of_ne e).mp hc')
  by_cases hd : (pt seq (b + 3) ∈ σ ↔ pt seq (b + 4) ∈ σ)
  ·
    have m12 : m (b + 1) = m (b + 2) := by
      apply label_eq_side hC H hm hgap hc (by omega) (by omega) (by omega) (by omega)
        (hocc (b + 1) (by omega) (by omega)) (hocc (b + 2) (by omega) (by omega))
      intro z z' B B' hz hz'
      exact hside2 (b + 1) le_rfl (by omega) σ σ hcc.nodup hcc.nodup hσl hσl
        (by rw [show b + 1 - 1 = b by omega]; exact ch b le_rfl (by omega))
        (ch (b + 1) (by omega) (by omega))
        (by rw [show b + 1 + 1 = b + 2 by omega, show b + 1 + 2 = b + 3 by omega]
            exact ch (b + 2) (by omega) le_rfl) z z' B B' hz hz'
    have m23 : m (b + 2) = m (b + 3) := by
      apply label_eq_side hC H hm hgap hc (by omega) (by omega) (by omega) (by omega)
        (hocc (b + 2) (by omega) (by omega)) (hocc (b + 3) (by omega) (by omega))
      intro z z' B B' hz hz'
      exact hside2 (b + 2) (by omega) le_rfl σ σ hcc.nodup hcc.nodup hσl hσl
        (by rw [show b + 2 - 1 = b + 1 by omega]; exact ch (b + 1) (by omega) (by omega))
        (ch (b + 2) (by omega) le_rfl)
        (by rw [show b + 2 + 1 = b + 3 by omega, show b + 2 + 2 = b + 4 by omega]; exact hd)
        z z' B B' hz hz'
    apply hbbb (b + 1) 1 (by omega)
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      simpa using m12
    · have : j = 1 := by omega
      subst this
      simpa [show b + 1 + 1 = b + 2 by omega, show b + 1 + 1 + 1 = b + 3 by omega] using m23
  ·
    have i2 : pt seq (b + 2) ≠ pt seq (b + 4) := hne _ _ (by omega) (by omega) (by omega)
    have i1 : pt seq (b + 1) ≠ pt seq (b + 4) := hne _ _ (by omega) (by omega) (by omega)
    have i3 : pt seq (b + 3) ≠ pt seq (b + 4) := hne _ _ (by omega) (by omega) (by omega)
    have j1 : pt seq (b + 1) ≠ pt seq (b + 3) := hne _ _ (by omega) (by omega) (by omega)
    have j2 : pt seq (b + 2) ≠ pt seq (b + 3) := hne _ _ (by omega) (by omega) (by omega)
    obtain ⟨z1, B1, hz1, hz1c⟩ := hc.c2 (b + 2) (pt seq (b + 2)) (by omega) (by omega)
      (get_pt (by omega))
    obtain ⟨z2, B2, hz2, hz2c⟩ := hcc.c4 (b + 4) (pt seq (b + 4)) (pt seq (b + 3)) (by omega)
      (get_pt (by omega)) (by rw [show b + 4 - 1 = b + 3 by omega]; exact get_pt (by omega))
    rw [show b + 4 - 1 = b + 3 by omega] at hz2c
    have e12 : z1.length = z2.length := by
      apply hside2 (b + 2) (by omega) le_rfl σ (toggle (pt seq (b + 4)) σ) hcc.nodup
        (tn σ hcc.nodup (b + 4) (by omega)) hσl (tl (b + 4) (by omega))
      · rw [show b + 2 - 1 = b + 1 by omega, mem_toggle_of_ne i2]
        exact ch (b + 1) (by omega) (by omega)
      · rw [show b + 2 + 1 = b + 3 by omega, mem_toggle_of_ne i3]
        exact ch (b + 2) (by omega) le_rfl
      · rw [show b + 2 + 1 = b + 3 by omega, show b + 2 + 2 = b + 4 by omega,
          mem_toggle_self hcc.nodup]
        tauto
      · exact hz1
      · rw [show b + 2 + 1 = b + 3 by omega]
        exact hz2
    have hB1 := hBβ (b + 2) (by omega) (by omega) σ hcc.nodup z1 B1 hz1
    have hB2 := hBβ (b + 3) (by omega) (by omega) _ (tn σ hcc.nodup (b + 4) (by omega)) z2 B2 hz2
    subst hB1 hB2
    have lt1 : lam (m (b + 3)) < lam (m (b + 2)) := by
      have : lam (m (b + 3)) * β.length < lam (m (b + 2)) * β.length := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    obtain ⟨z3, B3, hz3, hz3c⟩ := hc.c2 (b + 3) (pt seq (b + 3)) (by omega) (by omega)
      (get_pt (by omega))
    obtain ⟨z4, B4, hz4, hz4c⟩ := hcc.c4 (b + 3) (pt seq (b + 3)) (pt seq (b + 2)) (by omega)
      (get_pt (by omega)) (by rw [show b + 3 - 1 = b + 2 by omega]; exact get_pt (by omega))
    rw [show b + 3 - 1 = b + 2 by omega] at hz4c
    have e43 : z4.length = z3.length := by
      apply hside2 (b + 2) (by omega) le_rfl (toggle (pt seq (b + 3)) σ) σ
        (tn σ hcc.nodup (b + 3) (by omega)) hcc.nodup (tl (b + 3) (by omega)) hσl
      · rw [show b + 2 - 1 = b + 1 by omega, mem_toggle_of_ne j1]
        exact ch (b + 1) (by omega) (by omega)
      · rw [show b + 2 + 1 = b + 3 by omega, mem_toggle_of_ne j2]
        exact ch (b + 2) (by omega) le_rfl
      · rw [show b + 2 + 1 = b + 3 by omega, show b + 2 + 2 = b + 4 by omega,
          mem_toggle_self hcc.nodup]
        tauto
      · exact hz4
      · rw [show b + 2 + 1 = b + 3 by omega]
        exact hz3
    have hB3 := hBβ (b + 3) (by omega) (by omega) σ hcc.nodup z3 B3 hz3
    have hB4 := hBβ (b + 2) (by omega) (by omega) _ (tn σ hcc.nodup (b + 3) (by omega)) z4 B4 hz4
    subst hB3 hB4
    have lt2 : lam (m (b + 2)) < lam (m (b + 3)) := by
      have : lam (m (b + 2)) * β.length < lam (m (b + 3)) * β.length := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    omega

def EndRun (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (W Pre X : List α) : Prop :=
  (∃ Post, W = Pre ++ (List.replicate 7 X).flatten ++ Post) →
  ∀ (kind : Bool) (seq σ : List ℕ), (TState.ofWord C θ W).Cand C lam m kind seq σ →
  ∀ (b : ℕ) (u : List α), 1 ≤ b → b + 5 = seq.length → Pre.length < pt seq b →
  pt seq (b + 4) + u.length < Pre.length + 7 * X.length →
  (∀ q, b ≤ q → q ≤ b + 4 → OccAt C θ W (pt seq q) u) →
  (∀ q, b ≤ q → q ≤ b + 3 → pt seq (q + 1) = pt seq q + X.length) → False

theorem endRun_of_shift2 (hC : C.Axioms) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {W Pre X : List α} (H : C.WordHyp θ W) (hsh2 : SideShift2 C θ W Pre X 7) :
    EndRun C θ lam m W Pre X := by
  intro hW kind seq σ hc b u hb hT hpre hend hocc hpt
  have hsorted : seq.Pairwise (· < ·) :=
    (TState.ofWord_sorted hC H).sublist hc.common.consecutive.sublist
  apply core_end hC H hm h21 hlam hgap hbbb hc hb hT hocc
  intro q hq1 hq2 σ₁ σ₂ n₁ n₂ l₁ l₂ c₁ c₂ c₃ z z' B B' s₁ s₂
  have e0 : pt seq q = pt seq (q - 1) + X.length := by
    have := hpt (q - 1) (by omega) (by omega)
    rwa [show q - 1 + 1 = q by omega] at this
  have e1 : pt seq (q + 1) = pt seq q + X.length := hpt q (by omega) (by omega)
  have e2 : pt seq (q + 2) = pt seq (q + 1) + X.length := hpt (q + 1) (by omega) (by omega)
  have sc0 : succOf (pt seq (q - 1)) (TState.ofWord C θ W).labels = some (pt seq q) := by
    have := succ_cand hC H hc (j := q - 1) (by omega)
    rwa [show q - 1 + 1 = q by omega] at this
  have sc1 := succ_cand hC H hc (j := q) (by omega)
  have sc2 := succ_cand hC H hc (j := q + 1) (by omega)
  have hp0 : pt seq b ≤ pt seq (q - 1) := pt_le hsorted (by omega) (by omega)
  have hp4 : pt seq (q + 2) ≤ pt seq (b + 4) := pt_le hsorted (by omega) (by omega)
  apply hsh2 hW σ₁ σ₂ n₁ n₂ l₁ l₂ (pt seq (q - 1)) (pt seq q) (pt seq (q + 1)) u u u sc0 sc1
    (by rw [← e0, ← e1]; exact sc1)
    (by rw [← e1, ← e2]; rw [show q + 1 + 1 = q + 2 by omega] at sc2; exact sc2)
    (hocc (q - 1) (by omega) (by omega)) (hocc q (by omega) (by omega))
    (hocc (q + 1) (by omega) (by omega))
    (by rw [← e0]; exact hocc q (by omega) (by omega))
    (by rw [← e1]; exact hocc (q + 1) (by omega) (by omega))
    (by rw [← e2]; exact hocc (q + 2) (by omega) (by omega))
    (by omega) (by omega)
    (by rw [← e0]; exact c₁) (by rw [← e1]; exact c₂) (by rw [← e2]; exact c₃) z z' B B' s₁
  rw [← e1]
  exact s₂

end End

section C712b

variable {C : RankCtx α}

theorem R78.strongIso4 {X : List α} (h78 : R78 C X) (hX : 0 < X.length) :
    C.StrongIsoIn (List.replicate 4 X).flatten := by
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := h78
  set r := kr % X.length with hr
  set P := (List.replicate C.τ (a₀ ++ a₁)).flatten with hP
  set M := (List.replicate (mm - C.τ) (a₀ ++ a₁)).flatten ++ a₀ ++ X₁ with hM
  have hpm : X.rotate kr = P ++ M := by
    rw [hrot, hP, hM, show mm = C.τ + (mm - C.τ) by omega, flatten_replicate_add,
      Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
  have hrot' : X.rotate kr = X.drop r ++ X.take r := by
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt _ hX))]
  have key : ∀ T D : List α, (List.replicate 4 (T ++ D)).flatten =
      T ++ ((D ++ T) ++ (D ++ T) ++ (D ++ T)) ++ D := by
    intro T D
    simp [List.replicate_succ, List.flatten_cons, List.append_assoc]
  have h4 : (List.replicate 4 X).flatten =
      X.take r ++ (X.rotate kr ++ X.rotate kr ++ X.rotate kr) ++ X.drop r := by
    have := key (X.take r) (X.drop r)
    rw [List.take_append_drop] at this
    rw [this, hrot']
  refine ⟨a₀ ++ a₁, ha, a₀ ++ a₁, ha, a₀ ++ a₁, ha, M, M, ?_⟩
  rw [h4, hpm]
  exact ⟨X.take r, M ++ X.drop r, by simp only [hP, List.append_assoc]⟩

variable {θ : ℕ}

theorem last_period (hC : C.Axioms) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {W Pre X Post : List α} (hW : W = Pre ++ (List.replicate 7 X).flatten ++ Post)
    (H : C.WordHyp θ W) (hX : Primitive X) (hXR : X ∉ C.Root)
    (hsh : SideShift C θ W Pre X 6) (hend : EndRun C θ lam m W Pre X)
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ W).Cand C lam m kind seq σ)
    (h0 : pt seq 0 ≤ Pre.length) {ut : List α}
    (hot : OccAt C θ W (pt seq (seq.length - 1)) ut)
    (hin : Pre.length < pt seq (seq.length - 1))
    (hlt : pt seq (seq.length - 1) + ut.length < Pre.length + 7 * X.length)
    (hfit : Pre.length + 7 * X.length ≤ pt seq (seq.length - 1) + X.length + ut.length) :
    False := by
  have hXl := hX.length_pos
  have hθ := θ_ge H
  have hlen2 := hc.common.two
  have hpos : 0 < seq.length := by omega
  have hsorted : seq.Pairwise (· < ·) :=
    (TState.ofWord_sorted hC H).sublist hc.common.consecutive.sublist
  obtain ⟨T, hTdef⟩ : ∃ T, seq.length - 1 = T := ⟨_, rfl⟩
  rw [hTdef] at hot hin hlt hfit
  have hl2 : ut.length < 2 * X.length :=
    hot.len_lt_two hC (by omega) hW hX hXR (by omega) (by omega)
  obtain ⟨c, hcT⟩ : ∃ c, pt seq T = c + 4 * X.length := ⟨pt seq T - 4 * X.length, by omega⟩
  have hmodj : ∀ j, (c + j * X.length) % X.length = c % X.length :=
    fun j => Nat.add_mul_mod_self_right c j X.length
  have back : ∀ j, j ≤ 4 → OccAt C θ W (c + j * X.length) ut ∧
      ∃ i, i < seq.length ∧ pt seq i = c + j * X.length := by
    intro j hj
    have hjl : j * X.length ≤ 4 * X.length := Nat.mul_le_mul_right _ hj
    have ho : OccAt C θ W (c + j * X.length) ut := by
      apply hot.shift hW hin hlt (by omega) (by omega)
      rw [hmodj, hcT, Nat.add_mul_mod_self_right]
    refine ⟨ho, ?_⟩
    exact exists_pt_of_between hc.common.consecutive (TState.ofWord_sorted hC H) hpos
      (ho.mem_labels hC H) (by omega) (by rw [hTdef]; omega)
  obtain ⟨-, i0, hi0, hp0⟩ := back 0 (by omega)
  obtain ⟨-, i1, hi1, hp1⟩ := back 1 (by omega)
  obtain ⟨-, i2, hi2, hp2⟩ := back 2 (by omega)
  obtain ⟨-, i3, hi3, hp3⟩ := back 3 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hp0 hp1
  have l01 : i0 < i1 := lt_of_pt_lt hsorted hi0 (by omega)
  have l12 : i1 < i2 := lt_of_pt_lt hsorted hi1 (by omega)
  have l23 : i2 < i3 := lt_of_pt_lt hsorted hi2 (by omega)
  have l3T : i3 < T := lt_of_pt_lt hsorted hi3 (by omega)
  have hb1 : 1 ≤ i0 := by
    rcases Nat.eq_zero_or_pos i0 with h | h
    · rw [h] at hp0
      omega
    · exact h
  have R6 : Reg C θ W seq Pre X 6 := by
    refine ⟨⟨X ++ Post, ?_⟩, hX, hXR, hc.common.consecutive, hpos,
      ⟨ut, by rw [hTdef]; exact hot, by rw [hTdef]; omega⟩, fun h => absurd h (by omega)⟩
    rw [hW, show (7 : ℕ) = 6 + 1 from rfl, flatten_replicate_add]
    simp [List.append_assoc]
  have o : ∀ j, j ≤ 4 → OccAt C θ W (c + j * X.length) ut := fun j hj => (back j hj).1
  have hPZ0 : PZ C θ W seq Pre X 6 i0 :=
    ⟨hi0, ut, by rw [hp0]; simpa using o 0 (by omega), by rw [hp0]; omega, by rw [hp0]; omega⟩
  have hPZ2 : PZ C θ W seq Pre X 6 i2 :=
    ⟨hi2, ut, by rw [hp2]; exact o 2 (by omega), by rw [hp2]; omega, by rw [hp2]; omega⟩
  set k := i1 - i0 with hkdef
  have hrun := R6.run hC H (b := i0) (k := k) (K := i2 - i0) (by omega)
    (by rw [show i0 + k = i1 by omega, hp1, hp0])
    (fun d hd => R6.pz_between hC H hPZ0 hPZ2 (by omega) (by omega))
  have r1 := hrun k (by omega)
  rw [show i0 + k = i1 by omega, hp1] at r1
  have e2 : i1 + k = i2 := eq_of_pt_eq hsorted r1.1 hi2 (by rw [r1.2, hp2]; omega)
  have r2 := hrun (k + k) (by omega)
  rw [show i0 + (k + k) = i2 by omega, hp2] at r2
  have e3 : i2 + k = i3 := eq_of_pt_eq hsorted r2.1 hi3 (by rw [r2.2, hp3]; omega)
  by_cases hk2 : 2 ≤ k
  · have := run_bound hC H hm h21 hlam hgap hbbb hc R6 hsh (b := i0) (k := k) (K := k + k)
      (by omega) hb1 (by omega)
      (fun d hd => ⟨R6.pz_between hC H hPZ0 hPZ2 (by omega) (by omega), (hrun d (by omega)).2⟩)
    omega
  ·
    have hTe : T = i0 + 4 := by
      by_contra hne
      have hlt' : i3 + 1 < T := by omega
      obtain ⟨w, how⟩ := OccAt.of_label hC H
        (hc.common.consecutive.subset (pt_mem (show i3 + 1 < seq.length by omega)))
      have hp'1 : pt seq i3 < pt seq (i3 + 1) := pt_lt hsorted (by omega) (by omega)
      have hp'2 : pt seq (i3 + 1) < pt seq T := pt_lt hsorted hlt' (by omega)
      have hwend := how.lt_end hC (by omega) hot hp'2
      have hmod : (pt seq (i3 + 1) - X.length) % X.length = pt seq (i3 + 1) % X.length := by
        rw [← Nat.add_mod_right (pt seq (i3 + 1) - X.length) X.length,
          Nat.sub_add_cancel (by omega)]
      have hsh' : OccAt C θ W (pt seq (i3 + 1) - X.length) w :=
        how.shift hW (by omega) (by omega) (by omega) (by omega) hmod
      obtain ⟨i', hi', hpi'⟩ := exists_pt_of_between hc.common.consecutive
        (TState.ofWord_sorted hC H) hpos (hsh'.mem_labels hC H) (by omega)
        (by rw [hTdef]; omega)
      have a1 : i2 < i' := lt_of_pt_lt hsorted hi2 (by rw [hpi', hp2]; omega)
      have a2 : i' < i3 := lt_of_pt_lt hsorted hi' (by rw [hpi', hp3]; omega)
      omega
    have hpq : ∀ j, j ≤ 4 → pt seq (i0 + j) = c + j * X.length := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with h | h | h | h | h <;>
        subst h
      · simpa using hp0
      · rw [show i0 + 1 = i1 by omega, hp1]
        ring
      · rw [show i0 + 2 = i2 by omega, hp2]
      · rw [show i0 + 3 = i3 by omega, hp3]
      · rw [show i0 + 4 = T by omega, hcT]
    apply hend ⟨Post, hW⟩ kind seq σ hc i0 ut hb1 (by omega) (by rw [hp0]; omega)
      (by rw [show i0 + 4 = T by omega]; omega)
    · intro q h1 h2
      have e := hpq (q - i0) (by omega)
      rw [show i0 + (q - i0) = q by omega] at e
      rw [e]
      exact o (q - i0) (by omega)
    · intro q h1 h2
      have e := hpq (q - i0) (by omega)
      have e' := hpq (q - i0 + 1) (by omega)
      rw [show i0 + (q - i0) = q by omega] at e
      rw [show i0 + (q - i0 + 1) = q + 1 by omega] at e'
      rw [e, e', Nat.add_mul, Nat.one_mul, Nat.add_assoc]

def Right712At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) (N₀ : ℕ) :
    Prop :=
  ∀ (P u M R Pre : List α), C.WordHyp θ (P ++ u ++ (M ++ R)) →
    C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R) →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    Pre ++ (List.replicate N₀ X).flatten = P ++ u ++ M → P.length ≤ Pre.length →
    C.RightContext θ lam m lo hi P u M R

end C712b

end S71c

end BurnsideOdd
