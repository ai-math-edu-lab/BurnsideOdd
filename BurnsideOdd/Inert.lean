import BurnsideOdd.BlockD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Inert

open RankCtx L510 S71 S71b S71c Blk

variable {α ι : Type*}

section State

variable [DecidableEq ι] {C : RankCtx α}

theorem hat_lower (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) {a : ι} {ρ : List ι}
    (hρ : ρ.Nodup) (haρ : a ∈ ρ) {P x k y S b : List α} (ho : s.Occ C a P x k y S b)
    (hy : ∀ P₁ x₁ y₁ S₁ b₁, (s.run C (ρ.erase a)).Occ C a P₁ x₁ k y₁ S₁ b₁ →
      y₁.length = y.length)
    {z : List α} {B : ℕ} (h : s.Side C ρ a z B) :
    B = b.length ∧
      C.n * b.length < (x ++ k ++ y).length + z.length + (3 * C.S + C.τ + 1) * b.length := by
  obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hB, hlo, -⟩ :=
    TState.side_hat_data hC hS1 hSle hτS hs hρ haρ ho h
  obtain ⟨P', x', y', S', b', ho', -, hnx, -, -, -⟩ :=
    TState.occ_run hC hS1 hSle hτS (hρ.erase a) (not_mem_erase_self hρ a) s hs ho
  obtain ⟨-, ex, -, -, -, -⟩ := TState.occ_unique hC ho' ho₁
  have hy₁ := hy P₁ x₁ y₁ S₁ b₁ ho₁
  refine ⟨hB, ?_⟩
  have e1 : (3 * C.S + C.τ + 1) * b.length =
      2 * (C.S * b.length) + (C.S * b.length + (C.τ + 1) * b.length) := by ring
  rw [e1]
  simp only [List.length_append] at hlo ⊢
  rw [← ex] at hlo
  obtain ⟨-, hx2⟩ := hnx
  omega

end State

section Word

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem sep_ne_nil (hC : C.Axioms) (hS1 : 1 ≤ C.S) : ¬ C.Sep ([] : List α) := by
  rintro ⟨w, c, hc, -, hw, hl⟩
  have h1 := hw.length_le
  have := (hC.root_primitive c hc).length_pos
  have : 1 * c.length ≤ C.S * c.length := Nat.mul_le_mul_right _ hS1
  simp only [List.length_nil] at h1
  omega

theorem le_of_sep_win (hC : C.Axioms) (hS1 : 1 ≤ C.S) {p f : ℕ}
    (h : C.Sep (win A p (f - p))) : p ≤ f := by
  by_contra hc
  rw [show f - p = 0 by omega] at h
  unfold win at h
  rw [List.take_zero] at h
  exact sep_ne_nil hC hS1 h

theorem hat_lower_sep (hC : C.Axioms) (H : C.WordHyp θ A) {a f : ℕ}
    (haf : succOf a (TState.ofWord C θ A).labels = some f) {u : List α} (hou : OccAt C θ A a u)
    (hsep : C.Sep (win A (a + u.length) (f - (a + u.length))))
    {ρ : List ℕ} (hρ : ρ.Nodup) (haρ : a ∈ ρ) {z : List α} {B : ℕ}
    (h : (TState.ofWord C θ A).Side C ρ a z B) :
    ∃ b ∈ C.Root, FracPower b u ∧ B = b.length ∧
      C.n * b.length < u.length + z.length + (3 * C.S + C.τ + 1) * b.length := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  obtain ⟨P, x, k, y, S, b, hu, hoa, hb, hfb, -⟩ := hou.state hC H
  obtain ⟨Pf, xf, kf, yf, Sf, bf, hof⟩ := TState.occ_exists hs (succOf_mem _ haf)
  have hle := le_of_sep_win hC H.S_pos hsep
  rw [hu] at hle hsep
  have hS := h71_gap_split hC H hoa hof hle
  obtain ⟨hB, hlt⟩ := hat_lower hC H.S_pos H.S_le H.τ_le hs hρ haρ hoa
    (fun P₁ x₁ y₁ S₁ b₁ ho₁ => TState.y_len_of_sep hC H.S_pos H.S_le H.τ_le hs hnd haf hoa hof
      hsep hS (hρ.erase a) (not_mem_erase_self hρ a) ho₁) h
  exact ⟨b, hb, hfb, hB, by rw [hu]; exact hlt⟩

theorem hat_lower_nosucc (hC : C.Axioms) (H : C.WordHyp θ A) {a : ℕ} {u : List α}
    (hou : OccAt C θ A a u) {ρ : List ℕ} (hρ : ρ.Nodup) (haρ : a ∈ ρ)
    (hsucc : ∀ ℓ ∈ ρ, succOf a (TState.ofWord C θ A).labels ≠ some ℓ) {z : List α} {B : ℕ}
    (h : (TState.ofWord C θ A).Side C ρ a z B) :
    ∃ b ∈ C.Root, FracPower b u ∧ B = b.length ∧
      C.n * b.length < u.length + z.length + (3 * C.S + C.τ + 1) * b.length := by
  have hs := TState.ofWord_invG hC H
  obtain ⟨P, x, k, y, S, b, hu, hoa, hb, hfb, -⟩ := hou.state hC H
  obtain ⟨hB, hlt⟩ := hat_lower hC H.S_pos H.S_le H.τ_le hs hρ haρ hoa
    (fun P₁ x₁ y₁ S₁ b₁ ho₁ => by
      obtain ⟨P', x', y', S', b', ho', -, -, -, -, hey⟩ :=
        TState.occ_run hC H.S_pos H.S_le H.τ_le (hρ.erase a) (not_mem_erase_self hρ a) _ hs hoa
      obtain ⟨-, -, -, ey, -, -⟩ := TState.occ_unique hC ho' ho₁
      rw [← ey]
      exact hey (fun ℓ hℓ => hsucc ℓ (List.mem_of_mem_erase hℓ))) h
  exact ⟨b, hb, hfb, hB, by rw [hu]; exact hlt⟩

theorem succOf_of_cand [DecidableEq ι] {s : TState ι α} (hnd : s.labels.Nodup)
    {lam m : ℕ → ℕ} {seq σ : List ι} (h : s.CertCommon C lam m seq σ) {p : ℕ} {z f : ι}
    (hz : seq[p]? = some z) (hf : seq[p + 1]? = some f) : succOf z s.labels = some f := by
  obtain ⟨d, hd⟩ := getElem?_of_infix h.consecutive
  have hd' := hd (p + 1) f hf
  rw [← Nat.add_assoc] at hd'
  exact succOf_of_getElem? s.labels (d + p) hnd (hd p z hz) hd'

end Word

end Inert

end BurnsideOdd
