import BurnsideOdd.ZoneY

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719C

open RankCtx Ind S71 S71b S71c S71d L510 GapMid

section Gen

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem shift_extra2 (hC : C.Axioms) (hθ : C.τ + 1 ≤ θ) {A Pre V Post u : List α}
    {N p s t eA f B : ℕ} (hA : A = Pre ++ (List.replicate N V).flatten ++ Post)
    (hΛ : 0 < V.length) (hp : Pre.length < p + s * V.length)
    (hend : p + t * V.length + u.length < Pre.length + N * V.length) (hst : s ≤ t)
    (hocc : ∀ i, s ≤ i → i ≤ t → OccAt C θ A (p + i * V.length) u)
    (hsA : eA < p + s * V.length) (htB : p + t * V.length + u.length < f)
    (hB : ∀ S : Finset ℕ, (∀ c ∈ S, ∃ w, OccAt C θ A c w ∧ eA < c ∧ c + w.length < f) →
      S.card ≤ B)
    {c : ℕ} {w : List α} (hc : OccAt C θ A c w) (hc1 : p + s * V.length ≤ c)
    (hc2 : c + w.length ≤ p + t * V.length + u.length)
    (hcm : c % V.length ≠ p % V.length) :
    2 * (t - s + 1) ≤ B + 1 := by
  classical
  obtain ⟨Λ, hΛe⟩ : ∃ L, L = V.length := ⟨_, rfl⟩
  rw [← hΛe] at hΛ hp hend hocc hsA htB hc1 hc2 hcm
  obtain ⟨j, hj⟩ : ∃ x, x = (c - p) / Λ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ x, x = (c - p) % Λ := ⟨_, rfl⟩
  have hrl : r < Λ := by rw [hr]; exact Nat.mod_lt _ hΛ
  have hdm : Λ * ((c - p) / Λ) + (c - p) % Λ = c - p := Nat.div_add_mod (c - p) Λ
  rw [← hj, ← hr] at hdm
  have hcomm : Λ * j = j * Λ := Nat.mul_comm _ _
  have hps : p ≤ p + s * Λ := Nat.le_add_right _ _
  have hcE : c = p + j * Λ + r := by omega
  have hmodr : ∀ i, (p + i * Λ + r) % Λ = (p + r) % Λ := by
    intro i
    rw [show p + i * Λ + r = (p + r) + i * Λ by ring, Nat.add_mul_mod_self_right]
  have hmodp : ∀ i, (p + i * Λ) % Λ = p % Λ := fun i => Nat.add_mul_mod_self_right _ _ _
  have hcr : (p + r) % Λ ≠ p % Λ := by
    intro h
    apply hcm
    rw [hcE, hmodr j, h]
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso; apply hcr; rw [h, Nat.add_zero]
    · exact h
  have hsj : s ≤ j := by
    by_contra h
    have := Nat.mul_le_mul_right Λ (show j + 1 ≤ s by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hjt : j + 1 ≤ t := by
    by_contra h
    have m := Nat.mul_le_mul_right Λ (show t ≤ j by omega)
    have := OccAt.lt_end hC hθ (hocc t hst le_rfl) hc (by omega)
    omega
  have hnext := OccAt.lt_end hC hθ hc (hocc (j + 1) (by omega) hjt)
    (by rw [Nat.add_mul, Nat.one_mul]; omega)
  rw [Nat.add_mul, Nat.one_mul] at hnext
  have hkey : r + w.length < Λ + u.length := by omega
  have hcΛ : c + w.length < Pre.length + N * Λ := by omega
  obtain ⟨S₁, hS₁⟩ : ∃ S : Finset ℕ, S = (Finset.Icc s t).image (fun i => p + i * Λ) :=
    ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : Finset ℕ, S = (Finset.Ico s t).image (fun i => p + i * Λ + r) :=
    ⟨_, rfl⟩
  have hinj₁ : Function.Injective (fun i => p + i * Λ) := by
    intro i i' h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hΛ (by omega)
  have hinj₂ : Function.Injective (fun i => p + i * Λ + r) := by
    intro i i' h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hΛ (by omega)
  have hc₁ : S₁.card = t + 1 - s := by
    rw [hS₁, Finset.card_image_of_injective _ hinj₁, Nat.card_Icc]
  have hc₂ : S₂.card = t - s := by
    rw [hS₂, Finset.card_image_of_injective _ hinj₂, Nat.card_Ico]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [hS₁, Finset.mem_image] at ha
    rw [hS₂, Finset.mem_image] at hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨i', -, hi'⟩ := hb
    apply hcr
    rw [← hmodr i', hi', hmodp i]
  have hcard : (S₁ ∪ S₂).card = (t + 1 - s) + (t - s) := by
    rw [Finset.card_union_of_disjoint hdisj, hc₁, hc₂]
  have hle := hB (S₁ ∪ S₂) (by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rw [hS₁, Finset.mem_image] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      rw [Finset.mem_Icc] at hi
      have m1 : s * Λ ≤ i * Λ := Nat.mul_le_mul_right _ hi.1
      have m2 : i * Λ ≤ t * Λ := Nat.mul_le_mul_right _ hi.2
      exact ⟨u, hocc i hi.1 hi.2, by omega, by omega⟩
    · rw [hS₂, Finset.mem_image] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      rw [Finset.mem_Ico] at hi
      have m1 : s * Λ ≤ i * Λ := Nat.mul_le_mul_right _ hi.1
      have m2 := Nat.mul_le_mul_right Λ (show i + 1 ≤ t by omega)
      rw [Nat.add_mul, Nat.one_mul] at m2
      refine ⟨w, ?_, by omega, by omega⟩
      have hA' : A = Pre ++ (List.replicate N V).flatten ++ Post := hA
      have hsh := OccAt.shift (c' := p + i * Λ + r) hA' hc (by omega) (by rw [← hΛe]; omega)
        (by omega) (by rw [← hΛe]; omega) (by rw [← hΛe, hmodr i, hcE, hmodr j])
      exact hsh)
  omega

theorem cover_rho (hC : C.Axioms) {W P ρ Q w a r : List α} {c i : ℕ}
    (hW : W = P ++ ρ ++ Q) (hr : r ∈ C.Root) (hρ : FracPower r ρ)
    (o : OccAt C θ W c w) (ha : a ∈ C.Root) (hf : FracPower a w)
    (h1 : c ≤ i) (h2 : P.length ≤ i) (h3 : i + (C.τ + 1) * a.length ≤ c + w.length)
    (h4 : i + (C.τ + 1) * a.length ≤ P.length + ρ.length) :
    c ≤ P.length ∧ P.length + ρ.length ≤ c + w.length := by
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  have hrl : 0 < r.length := (hC.root_primitive r hr).length_pos
  have hWl : W.length = P.length + ρ.length + Q.length := by
    rw [hW]; simp only [List.length_append]
  have hτa : a.length ≤ (C.τ + 1) * a.length := Nat.le_mul_of_pos_left _ (by omega)
  have hπρ : win W i ((C.τ + 1) * a.length) <:+: ρ := TurnProp.win_in hW h2 h4
  obtain ⟨Po, So, hlo, hPo⟩ := o
  have hπw : win W i ((C.τ + 1) * a.length) <:+: w :=
    TurnProp.win_in hlo.1 (by omega) (by omega)
  have hπl : (win W i ((C.τ + 1) * a.length)).length = (C.τ + 1) * a.length :=
    win_length (by omega)
  have hra : r.length = a.length :=
    hC.root_length_eq ha hr (S71.fracPower_infix hf hπw) (S71.fracPower_infix hρ hπρ)
      (by rw [hπl])
  have inρ : ∀ j l, P.length ≤ j → j + l ≤ P.length + ρ.length → FracPower r (win W j l) :=
    fun j l g1 g2 => S71.fracPower_infix hρ (TurnProp.win_in hW g1 g2)
  have hmax := hlo.2.1
  have hW' := hlo.1
  have hWlen : W.length = Po.length + w.length + So.length := by
    rw [hW']; simp only [List.length_append]
  refine ⟨?_, ?_⟩
  · by_contra hcA
    push Not at hcA
    have hPne : Po ≠ [] := by intro h; rw [h] at hPo; simp at hPo; omega
    obtain ⟨P₀, z, hPz⟩ : ∃ P₀ z, Po = P₀ ++ [z] :=
      ⟨Po.dropLast, Po.getLast hPne, (List.dropLast_append_getLast hPne).symm⟩
    have hP₀ : P₀.length + 1 = Po.length := by rw [hPz]; simp
    have hw2 : w = w.take r.length ++ w.drop r.length := (List.take_append_drop _ _).symm
    have htl : (w.take r.length).length = r.length := by rw [List.length_take]; omega
    have e : W = P₀ ++ ([z] ++ w.take r.length) ++ (w.drop r.length ++ So) := by
      rw [hW', hPz]
      conv_lhs => rw [hw2]
      simp only [List.append_assoc]
    have g1 : FracPower r ([z] ++ w.take r.length) := by
      rw [← win_of_eq e]
      apply inρ
      · omega
      · simp only [List.length_append, List.length_singleton, htl]; omega
    have g2 : FracPower a (w.take r.length ++ w.drop r.length) := by rw [← hw2]; exact hf
    have hg := S47.frac_glue hrl hra g1 g2 (by rw [htl])
    have := hmax.2 [z] [] P₀ So hPz rfl ⟨r, hr, by
      rw [List.append_assoc, ← hw2] at hg
      rw [List.append_nil]; exact hg⟩
    simp at this
  · by_contra heB
    push Not at heB
    have hSne : So ≠ [] := by intro h; rw [h] at hWlen; simp at hWlen; omega
    obtain ⟨z, S₀, hSz⟩ : ∃ z S₀, So = z :: S₀ := by
      cases So with
      | nil => exact absurd rfl hSne
      | cons z S₀ => exact ⟨z, S₀, rfl⟩
    have hw2 : w = w.take (w.length - r.length) ++ w.drop (w.length - r.length) :=
      (List.take_append_drop _ _).symm
    have hdl : (w.drop (w.length - r.length)).length = r.length := by
      rw [List.length_drop]; omega
    have htl : (Po ++ w.take (w.length - r.length)).length = c + w.length - r.length := by
      rw [List.length_append, List.length_take, hPo]; omega
    have e : W = (Po ++ w.take (w.length - r.length)) ++ (w.drop (w.length - r.length) ++ [z]) ++
        S₀ := by
      rw [hW', hSz]
      conv_lhs => rw [hw2]
      simp only [List.append_assoc, List.singleton_append]
    have g2 : FracPower r (w.drop (w.length - r.length) ++ [z]) := by
      rw [← win_of_eq e, htl]
      apply inρ
      · omega
      · simp only [List.length_append, List.length_singleton, hdl]; omega
    have g1 : FracPower a (w.take (w.length - r.length) ++ w.drop (w.length - r.length)) := by
      rw [← hw2]; exact hf
    have hg := S47.frac_glue hal hra.symm g1 g2 (by rw [hdl, hra])
    have := hmax.2 [] [z] Po S₀ (by simp) (by rw [hSz]; rfl) ⟨a, ha, by
      rw [List.nil_append]
      rw [← hw2] at hg
      exact hg⟩
    simp at this

def Deep (C : RankCtx α) (l Q c : ℕ) (w : List α) : Prop :=
  ∃ a ∈ C.Root, FracPower a w ∧ ∃ i, l ≤ i ∧ c ≤ i ∧ i + (4 * C.τ + 1) * a.length ≤ Q ∧
    i + (4 * C.τ + 1) * a.length ≤ c + w.length

theorem two_of_card {s : Finset ℕ} (h : 2 ≤ s.card) : ∃ a ∈ s, ∃ b ∈ s, a < b := by
  obtain ⟨a, ha, b, hb, hab⟩ := (Finset.one_lt_card (s := s)).mp (by omega)
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · exact ⟨a, ha, b, hb, h'⟩
  · exact ⟨b, hb, a, ha, h'⟩

theorem meet3_core (hC : C.Axioms) (hθ : 5 * C.τ + 3 ≤ θ) {W : List α} {l Q : ℕ}
    (hD : ∀ c c' w w', OccAt C θ W c w → OccAt C θ W c' w' → c < c' → Deep C l Q c w →
      Deep C l Q c' w' → False)
    (s : Finset ℕ) (hs : ∀ c ∈ s, ∃ w, OccAt C θ W c w ∧ l ≤ c + w.length ∧ c ≤ Q) :
    s.card ≤ 3 := by
  classical
  have hθ2 : 2 * (C.τ + 1) ≤ θ := by omega
  have hθ1 : C.τ + 1 ≤ θ := by omega
  have F3 : ∀ y w, OccAt C θ W y w → l ≤ y → y + w.length ≤ Q → Deep C l Q y w := by
    intro y w o h1 h2
    obtain ⟨a, ha, hf, hθa⟩ := o.root
    have : (4 * C.τ + 1) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ (by omega)
    exact ⟨a, ha, hf, y, h1, le_rfl, by omega, by omega⟩
  have F1 : ∀ x₁ x₂ w₁ w₂, OccAt C θ W x₁ w₁ → OccAt C θ W x₂ w₂ → x₁ < x₂ →
      l ≤ x₁ + w₁.length → x₂ < l → x₂ + w₂.length ≤ Q → Deep C l Q x₂ w₂ := by
    intro x₁ x₂ w₁ w₂ o₁ o₂ h12 h1 h2 h3
    obtain ⟨a₁, ha₁, hf₁, -⟩ := o₁.root
    obtain ⟨a₂, ha₂, hf₂, hθ₂⟩ := o₂.root
    have ov := o₁.overlap hC o₂ h12 ha₁ hf₁ ha₂ hf₂
    have m1 : (C.τ + 1) * min a₁.length a₂.length ≤ (C.τ + 1) * a₂.length :=
      Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    have m2 : (5 * C.τ + 3) * a₂.length ≤ θ * a₂.length := Nat.mul_le_mul_right _ hθ
    have e : (5 * C.τ + 3) * a₂.length =
        (4 * C.τ + 1) * a₂.length + (C.τ + 1) * a₂.length + a₂.length := by ring
    refine ⟨a₂, ha₂, hf₂, l, le_rfl, h2.le, ?_, ?_⟩ <;> omega
  have F2 : ∀ z₁ z₂ w₁ w₂, OccAt C θ W z₁ w₁ → OccAt C θ W z₂ w₂ → z₁ < z₂ →
      l ≤ z₁ → z₂ ≤ Q → Q < z₁ + w₁.length →
      Deep C l Q z₁ w₁ ∧ ∃ a ∈ C.Root, FracPower a w₁ ∧
        z₁ + (C.τ + 1) * a.length < Q := by
    intro z₁ z₂ w₁ w₂ o₁ o₂ h12 h1 h2 h3
    obtain ⟨a₁, ha₁, hf₁, hθ₁⟩ := o₁.root
    obtain ⟨a₂, ha₂, hf₂, -⟩ := o₂.root
    have ov := o₁.overlap hC o₂ h12 ha₁ hf₁ ha₂ hf₂
    have m1 : (C.τ + 1) * min a₁.length a₂.length ≤ (C.τ + 1) * a₁.length :=
      Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    have m2 : (5 * C.τ + 3) * a₁.length ≤ θ * a₁.length := Nat.mul_le_mul_right _ hθ
    have e : (5 * C.τ + 3) * a₁.length =
        (4 * C.τ + 1) * a₁.length + (C.τ + 1) * a₁.length + a₁.length := by ring
    have hal : 0 < a₁.length := (hC.root_primitive a₁ ha₁).length_pos
    have m3 : (C.τ + 1) * a₁.length ≤ (4 * C.τ + 1) * a₁.length := Nat.mul_le_mul_right _ (by omega)
    exact ⟨⟨a₁, ha₁, hf₁, z₁, h1, le_rfl, by omega, by omega⟩, a₁, ha₁, hf₁, by omega⟩
  obtain ⟨s1, hs1⟩ : ∃ t : Finset ℕ, t = s.filter (fun c => c < l) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ t : Finset ℕ, t = s.filter (fun c => l ≤ c ∧
      ∃ w, OccAt C θ W c w ∧ Q < c + w.length) := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ t : Finset ℕ, t = s.filter (fun c => l ≤ c ∧
      ∃ w, OccAt C θ W c w ∧ c + w.length ≤ Q) := ⟨_, rfl⟩
  have m1 : ∀ c ∈ s1, c ∈ s ∧ c < l := by
    intro c hc; rw [hs1, Finset.mem_filter] at hc; exact hc
  have m2 : ∀ c ∈ s2, c ∈ s ∧ l ≤ c ∧ ∃ w, OccAt C θ W c w ∧ Q < c + w.length := by
    intro c hc; rw [hs2, Finset.mem_filter] at hc; exact hc
  have m3 : ∀ c ∈ s3, c ∈ s ∧ l ≤ c ∧ ∃ w, OccAt C θ W c w ∧ c + w.length ≤ Q := by
    intro c hc; rw [hs3, Finset.mem_filter] at hc; exact hc
  have hsub : s ⊆ s1 ∪ s2 ∪ s3 := by
    intro c hc
    obtain ⟨w, ow, -, -⟩ := hs c hc
    simp only [Finset.mem_union, hs1, hs2, hs3, Finset.mem_filter]
    rcases Nat.lt_or_ge c l with h | h
    · exact Or.inl (Or.inl ⟨hc, h⟩)
    rcases Nat.lt_or_ge Q (c + w.length) with h' | h'
    · exact Or.inl (Or.inr ⟨hc, h, w, ow, h'⟩)
    · exact Or.inr ⟨hc, h, w, ow, h'⟩
  have c1 : s1.card ≤ 2 := by
    apply GapMid.card_le_two_of
    intro a ha b hb c hc hab hbc
    obtain ⟨ha1, -⟩ := m1 a ha
    obtain ⟨hb1, -⟩ := m1 b hb
    obtain ⟨hc1, hcl⟩ := m1 c hc
    obtain ⟨wa, oa, ea, -⟩ := hs a ha1
    obtain ⟨wb, ob, -, -⟩ := hs b hb1
    obtain ⟨wc, oc, -, -⟩ := hs c hc1
    exact GapMid.three_cover hC hθ2 oa ob oc hab hbc (P := l - 1) (by omega) (by omega)
  have c2 : s2.card ≤ 2 := by
    apply GapMid.card_le_two_of
    intro a ha b hb c hc hab hbc
    obtain ⟨-, -, wa, oa, ea⟩ := m2 a ha
    obtain ⟨hb1, -⟩ := m2 b hb
    obtain ⟨hc1, -⟩ := m2 c hc
    obtain ⟨wb, ob, -, -⟩ := hs b hb1
    obtain ⟨wc, oc, -, hcl⟩ := hs c hc1
    exact GapMid.three_cover hC hθ2 oa ob oc hab hbc (P := Q) hcl ea
  have c3 : s3.card ≤ 1 := by
    by_contra h
    obtain ⟨y, hy, y', hy', hyy⟩ := two_of_card (s := s3) (by omega)
    obtain ⟨-, hl1, w, o, he⟩ := m3 y hy
    obtain ⟨-, hl2, w', o', he'⟩ := m3 y' hy'
    exact hD y y' w w' o o' hyy (F3 y w o hl1 he) (F3 y' w' o' hl2 he')
  have kUpper : 1 ≤ s3.card → s1.card ≤ 1 := by
    intro h3
    by_contra h
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < s3.card by omega)
    obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := two_of_card (s := s1) (by omega)
    obtain ⟨-, hly, wy, oy, hey⟩ := m3 y hy
    obtain ⟨hx₁s, -⟩ := m1 x₁ hx₁
    obtain ⟨hx₂s, hx₂l⟩ := m1 x₂ hx₂
    obtain ⟨w₁, o₁, e₁, -⟩ := hs x₁ hx₁s
    obtain ⟨w₂, o₂, -, -⟩ := hs x₂ hx₂s
    have := o₂.lt_end hC hθ1 oy (by omega)
    exact hD x₂ y w₂ wy o₂ oy (by omega) (F1 x₁ x₂ w₁ w₂ o₁ o₂ h12 e₁ hx₂l (by omega))
      (F3 y wy oy hly hey)
  have k23 : 1 ≤ s3.card → s2.card ≤ 1 := by
    intro h3
    by_contra h
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < s3.card by omega)
    obtain ⟨z₁, hz₁, z₂, hz₂, h12⟩ := two_of_card (s := s2) (by omega)
    obtain ⟨-, hly, wy, oy, hey⟩ := m3 y hy
    obtain ⟨-, hlz, w₁, o₁, e₁⟩ := m2 z₁ hz₁
    obtain ⟨hz₂s, -⟩ := m2 z₂ hz₂
    obtain ⟨w₂, o₂, -, hz₂Q⟩ := hs z₂ hz₂s
    have hyz : y < z₁ := by
      rcases Nat.lt_trichotomy y z₁ with h' | h' | h'
      · exact h'
      · subst h'; rw [OccAt.unique oy o₁] at hey; omega
      · have := o₁.lt_end hC hθ1 oy h'; omega
    exact hD y z₁ wy w₁ oy o₁ hyz (F3 y wy oy hly hey)
      (F2 z₁ z₂ w₁ w₂ o₁ o₂ h12 hlz hz₂Q e₁).1
  have k12 : ¬ (2 ≤ s1.card ∧ 2 ≤ s2.card) := by
    rintro ⟨h1, h2⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := two_of_card h1
    obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := two_of_card h2
    obtain ⟨hx₁s, -⟩ := m1 x₁ hx₁
    obtain ⟨hx₂s, hx₂l⟩ := m1 x₂ hx₂
    obtain ⟨w₁, o₁, e₁, -⟩ := hs x₁ hx₁s
    obtain ⟨w₂, o₂, -, -⟩ := hs x₂ hx₂s
    obtain ⟨-, hlz, v₁, p₁, f₁⟩ := m2 z₁ hz₁
    obtain ⟨hz₂s, -⟩ := m2 z₂ hz₂
    obtain ⟨v₂, p₂, -, hz₂Q⟩ := hs z₂ hz₂s
    obtain ⟨hDz, a, ha, hfa, hza⟩ := F2 z₁ z₂ v₁ v₂ p₁ p₂ hz12 hlz hz₂Q f₁
    obtain ⟨b, hb, hfb, -⟩ := o₂.root
    have ov := o₂.overlap hC p₁ (show x₂ < z₁ by omega) hb hfb ha hfa
    have mm : (C.τ + 1) * min b.length a.length ≤ (C.τ + 1) * a.length :=
      Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    exact hD x₂ z₁ w₂ v₁ o₂ p₁ (by omega) (F1 x₁ x₂ w₁ w₂ o₁ o₂ hx12 e₁ hx₂l (by omega)) hDz
  have := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (s1 ∪ s2) s3
  have u2 := Finset.card_union_le s1 s2
  rcases Nat.eq_zero_or_pos s3.card with h0 | h0
  · by_cases h1 : 2 ≤ s1.card
    · have : s2.card ≤ 1 := by by_contra h; exact k12 ⟨h1, by omega⟩
      omega
    · omega
  · have := kUpper h0
    have := k23 h0
    omega

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem rho_window (hC : (RankR.ctxR T).Axioms) (hτ : 1 ≤ τ)
    {W L s₁ s₂ ρ s₃ R w a : Wd m} {c i₀ : ℕ} (hW : W = L ++ s₁ ++ s₂ ++ ρ ++ s₃ ++ R)
    (b1 : P719a.SideBitC (RankR.ctxR T) s₁) (b2 : P719a.SideBitC (RankR.ctxR T) s₂)
    (b3 : P719a.SideBitC (RankR.ctxR T) s₃)
    (o : OccAt (RankR.ctxR T) (5 * τ + 3) W c w) (ha : a ∈ (RankR.ctxR T).Root)
    (hf : FracPower a w) (hi1 : L.length ≤ i₀) (hi2 : c ≤ i₀)
    (hi3 : i₀ + (4 * τ + 1) * a.length ≤
      L.length + s₁.length + s₂.length + ρ.length + s₃.length)
    (hi4 : i₀ + (4 * τ + 1) * a.length ≤ c + w.length) :
    ∃ i, c ≤ i ∧ L.length + s₁.length + s₂.length ≤ i ∧
      i + (τ + 1) * a.length ≤ c + w.length ∧
      i + (τ + 1) * a.length ≤ L.length + s₁.length + s₂.length + ρ.length := by
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  obtain ⟨t, ht⟩ : ∃ x, x = τ * a.length := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; exact Nat.mul_pos (by omega) hal
  have e4 : (4 * τ + 1) * a.length = 4 * t + a.length := by rw [ht]; ring
  have e1 : (τ + 1) * a.length = t + a.length := by rw [ht]; ring
  rw [e4] at hi3 hi4
  rw [e1]
  have W1 : W = L ++ s₁ ++ (s₂ ++ ρ ++ s₃ ++ R) := by rw [hW]; simp only [List.append_assoc]
  have W2 : W = (L ++ s₁) ++ s₂ ++ (ρ ++ s₃ ++ R) := by rw [hW]; simp only [List.append_assoc]
  have W3 : W = (L ++ s₁ ++ s₂ ++ ρ) ++ s₃ ++ R := hW
  have l2 : (L ++ s₁).length = L.length + s₁.length := by simp only [List.length_append]
  have l3 : (L ++ s₁ ++ s₂ ++ ρ).length = L.length + s₁.length + s₂.length + ρ.length := by
    simp only [List.length_append]
  have sp1 := fun i => side_piece T hC W1 b1 o ha hf hal hτ (i := i)
  have sp2 := fun i => side_piece T hC W2 b2 o ha hf hal hτ (i := i)
  have sp3 := fun i => side_piece T hC W3 b3 o ha hf hal hτ (i := i)
  rw [← ht] at sp1 sp2 sp3
  rw [l2] at sp2
  rw [l3] at sp3
  have h1 : L.length + s₁.length < i₀ + t := by
    by_contra h; exact sp1 i₀ hi2 hi1 (by omega) (by omega)
  have h2 : L.length + s₁.length + s₂.length < i₀ + 2 * t := by
    by_contra h
    rcases Nat.lt_or_ge i₀ (L.length + s₁.length) with h' | h'
    · exact sp2 (L.length + s₁.length) (by omega) le_rfl (by omega) (by omega)
    · exact sp2 i₀ hi2 h' (by omega) (by omega)
  obtain ⟨i, hi⟩ : ∃ x, x = max i₀ (L.length + s₁.length + s₂.length) := ⟨_, rfl⟩
  have hm1 : i₀ ≤ i := hi ▸ le_max_left _ _
  have hm2 : L.length + s₁.length + s₂.length ≤ i := hi ▸ le_max_right _ _
  have hm3 : i = i₀ ∨ i = L.length + s₁.length + s₂.length := hi ▸ max_choice _ _
  have hi5 : i < i₀ + 2 * t := by rcases hm3 with h | h <;> omega
  have h3 : i + t + a.length ≤ L.length + s₁.length + s₂.length + ρ.length := by
    by_contra h
    rcases Nat.lt_or_ge i₀ (L.length + s₁.length + s₂.length + ρ.length) with h' | h'
    · exact sp3 (L.length + s₁.length + s₂.length + ρ.length) (by omega) le_rfl (by omega)
        (by omega)
    · exact sp3 i₀ hi2 h' (by omega) (by omega)
  exact ⟨i, by omega, hm2, by omega, by omega⟩

theorem deep_seam (hC : (RankR.ctxR T).Axioms) (hτ : 1 ≤ τ) {W L Mid R : Wd m}
    (hW : W = L ++ Mid ++ R) (hM : P719a.MidForm (RankR.ctxR T) Mid) :
    ∀ c c' w w', OccAt (RankR.ctxR T) (5 * τ + 3) W c w →
      OccAt (RankR.ctxR T) (5 * τ + 3) W c' w' → c < c' →
      Deep (RankR.ctxR T) L.length (L.length + Mid.length) c w →
      Deep (RankR.ctxR T) L.length (L.length + Mid.length) c' w' → False := by
  obtain ⟨s₁, s₂, ρ, s₃, r, hMe, -, b1, b2, b3, hr, hρ⟩ := hM
  have hMl : Mid.length = s₁.length + s₂.length + ρ.length + s₃.length := by
    rw [hMe]; simp only [List.length_append]
  have W' : W = L ++ s₁ ++ s₂ ++ ρ ++ s₃ ++ R := by rw [hW, hMe]; simp only [List.append_assoc]
  have W4 : W = (L ++ s₁ ++ s₂) ++ ρ ++ (s₃ ++ R) := by rw [hW, hMe]; simp only [List.append_assoc]
  have l4 : (L ++ s₁ ++ s₂).length = L.length + s₁.length + s₂.length := by
    simp only [List.length_append]
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have cov : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w →
      Deep (RankR.ctxR T) L.length (L.length + Mid.length) c w →
      ∃ a ∈ (RankR.ctxR T).Root, FracPower a w ∧ c ≤ L.length + s₁.length + s₂.length ∧
        L.length + s₁.length + s₂.length + ρ.length ≤ c + w.length ∧
        (τ + 1) * a.length ≤ ρ.length := by
    intro c w o hD
    obtain ⟨a, ha, hf, i₀, hi1, hi2, hi3, hi4⟩ := hD
    rw [hττ] at hi3 hi4
    obtain ⟨i, g1, g2, g3, g4⟩ := rho_window T hC hτ W' b1 b2 b3 o ha hf hi1 hi2
      (by rw [hMl] at hi3; omega) hi4
    have := cover_rho hC W4 hr hρ o ha hf g1 (by rw [l4]; exact g2) (by rw [hττ]; exact g3)
      (by rw [l4, hττ]; exact g4)
    rw [l4] at this
    exact ⟨a, ha, hf, this.1, this.2, by omega⟩
  intro c c' w w' o o' hlt hD hD'
  obtain ⟨a, ha, hf, h1, h2, h3⟩ := cov c w o hD
  obtain ⟨a', ha', hf', h1', -, -⟩ := cov c' w' o' hD'
  have ov := o.overlap hC o' hlt ha hf ha' hf'
  rw [hττ] at ov
  have mm : (τ + 1) * min a.length a'.length ≤ (τ + 1) * a.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  omega

theorem deep_free (hC : (RankR.ctxR T).Axioms) {W L Mid R : Wd m} (hW : W = L ++ Mid ++ R)
    (hfree : ∀ a ∈ (RankR.ctxR T).Root, ¬ (List.replicate τ a).flatten <:+: Mid) :
    ∀ c c' w w', OccAt (RankR.ctxR T) (5 * τ + 3) W c w →
      OccAt (RankR.ctxR T) (5 * τ + 3) W c' w' → c < c' →
      Deep (RankR.ctxR T) L.length (L.length + Mid.length) c w →
      Deep (RankR.ctxR T) L.length (L.length + Mid.length) c' w' → False := by
  intro c _ w _ o _ _ hD _
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  obtain ⟨a, ha, hf, i, hi1, hi2, hi3, hi4⟩ := hD
  rw [hττ] at hi3 hi4
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  have hWl : W.length = L.length + Mid.length + R.length := by
    rw [hW]; simp only [List.length_append]
  have hπM : win W i ((4 * τ + 1) * a.length) <:+: Mid := TurnProp.win_in hW hi1 hi3
  obtain ⟨Po, So, hlo, hPo⟩ := o
  have hπw : win W i ((4 * τ + 1) * a.length) <:+: w :=
    TurnProp.win_in hlo.1 (by omega) (by omega)
  have hπl : (win W i ((4 * τ + 1) * a.length)).length = (4 * τ + 1) * a.length :=
    win_length (by omega)
  have hle : (τ + 1) * a.length ≤ (win W i ((4 * τ + 1) * a.length)).length := by
    rw [hπl]; exact Nat.mul_le_mul_right _ (by omega)
  exact hfree a ha ((pow_infix_of_frac hal (S71.fracPower_infix hf hπw) hle).trans hπM)

theorem meet3_seam (hC : (RankR.ctxR T).Axioms) (hτ : 1 ≤ τ) {W L Mid R : Wd m}
    (hW : W = L ++ Mid ++ R) (hM : P719a.MidForm (RankR.ctxR T) Mid) (s : Finset ℕ)
    (hs : ∀ c ∈ s, ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w ∧ L.length ≤ c + w.length ∧
      c ≤ L.length + Mid.length) : s.card ≤ 3 :=
  meet3_core hC (by rw [RankR.ctxR_τ]) (deep_seam T hC hτ hW hM) s hs

theorem meet3_free (hC : (RankR.ctxR T).Axioms) {W L Mid R : Wd m}
    (hW : W = L ++ Mid ++ R)
    (hfree : ∀ a ∈ (RankR.ctxR T).Root, ¬ (List.replicate τ a).flatten <:+: Mid) (s : Finset ℕ)
    (hs : ∀ c ∈ s, ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w ∧ L.length ≤ c + w.length ∧
      c ≤ L.length + Mid.length) : s.card ≤ 3 :=
  meet3_core hC (by rw [RankR.ctxR_τ]) (deep_free T hC hW hfree) s hs

end Tower

end P719C

end BurnsideOdd
