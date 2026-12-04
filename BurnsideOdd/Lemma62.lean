import BurnsideOdd.Frozen

namespace BurnsideOdd

variable {α ι : Type*}

theorem TState.side_occ_data [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) {a : ι} {ρ : List ι} (hρ : ρ.Nodup) (ha : a ∉ ρ)
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b) {z : List α} {B : ℕ}
    (h : s.Side C ρ a z B) :
    ∃ P₁ x₁ y₁ S₁ b₁, (s.run C ρ).Occ C a P₁ x₁ k y₁ S₁ b₁ ∧ z = x₁ ++ k ++ y₁ ∧
      B = b.length := by
  rw [TState.side_of_not_mem ha] at h
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁, hz, hB⟩ := h
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbr, -⟩ := TState.occ_run hC hS1 hSle hτS hρ ha s hs ho
  obtain ⟨-, hx, hk, hy, -, hbl⟩ := TState.occ_unique hC hor ho₁
  refine ⟨Pr, xr, yr, Sr, br, hor, ?_, ?_⟩
  · rw [hz, hx, hk, hy]
  · rw [hB, hbl, hbr]

theorem TState.side_hat_data [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) {a : ι} {ρ : List ι} (hρ : ρ.Nodup) (ha : a ∈ ρ)
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b) {z : List α} {B : ℕ}
    (h : s.Side C ρ a z B) :
    ∃ P₁ x₁ y₁ S₁ b₁, (s.run C (ρ.erase a)).Occ C a P₁ x₁ k y₁ S₁ b₁ ∧ B = b.length ∧
      C.n * b.length < (x₁ ++ k ++ y₁).length + z.length + 2 * (C.S * b.length) ∧
      (x₁ ++ k ++ y₁).length + z.length < C.n * b.length + 2 * (C.S * b.length) := by
  rw [TState.side_of_mem ha] at h
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P', S', ho₁, hhat, hB⟩ := h
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbr, -⟩ :=
    TState.occ_run hC hS1 hSle hτS (hρ.erase a) (not_mem_erase_self hρ a) s hs ho
  obtain ⟨hP, hx, hk, hy, hS, hbl⟩ := TState.occ_unique hC hor ho₁
  rw [← hP, ← hx, ← hk, ← hy, ← hS] at hhat
  have hs₁ := TState.invG_run hC hS1 hSle hτS (ρ.erase a) s hs
  obtain ⟨hMr, hbrr, hfbr, hkbr⟩ := occAux_data _ _ _ hor
  have hbud := TState.occ_budget hC hs₁ hor
  have hAr : Pr ++ (xr ++ k ++ yr) ++ Sr ∈ C.Can := by
    rw [← TState.occ_word hor]
    exact hs₁.1
  have hur : (xr ++ k ++ yr).length = xr.length + k.length + yr.length := by
    simp only [List.length_append]
  have e1r : (C.τ + 1) * br.length = C.τ * br.length + br.length := by ring
  obtain ⟨hlo, hup⟩ := hC.hatOcc_length hAr hMr hbrr hfbr (by omega) (budget_le (by omega) hbud) hhat
  rw [hbr] at hlo hup
  exact ⟨Pr, xr, yr, Sr, br, hor, by rw [hB, hbl, hbr], hlo, hup⟩

theorem TState.side_two_uu [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {a : ι} {σ γ : List ι}
    (hσ : σ.Nodup) (hγ : γ.Nodup) (haσ : a ∉ σ) (haγ : a ∉ γ)
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b) {z₁ z₂ : List α} {B₁ B₂ : ℕ}
    (h₁ : s.Side C σ a z₁ B₁) (h₂ : s.Side C γ a z₂ B₂) :
    B₁ = b.length ∧ B₂ = b.length ∧
      z₁.length < z₂.length + 2 * (C.S * b.length + (C.τ + 1) * b.length) := by
  have hbr := occAux_root _ _ _ ho
  have hτ1 := hC.tau_pos hbr
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hz₁, hB₁⟩ := TState.side_occ_data hC hS1 hSle hτS hs hσ haσ ho h₁
  obtain ⟨P₂, x₂, y₂, S₂, b₂, ho₂, hz₂, hB₂⟩ := TState.side_occ_data hC hS1 hSle hτS hs hγ haγ ho h₂
  obtain ⟨-, -, -, -, ⟨hx, -⟩, ⟨hy, -⟩⟩ :=
    TState.occ_run_two hC hS1 hSle hτS hs hnd hσ hγ haσ haγ ho ho₁ ho₂
  refine ⟨hB₁, hB₂, ?_⟩
  rw [hz₁, hz₂]
  simp only [List.length_append]
  omega

theorem TState.side_two_vv [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {a : ι} {σ γ : List ι}
    (hσ : σ.Nodup) (hγ : γ.Nodup) (haσ : a ∈ σ) (haγ : a ∈ γ)
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b) {z₁ z₂ : List α} {B₁ B₂ : ℕ}
    (h₁ : s.Side C σ a z₁ B₁) (h₂ : s.Side C γ a z₂ B₂) :
    B₁ = b.length ∧ B₂ = b.length ∧
      z₁.length + 4 * b.length < z₂.length + (6 * C.S + 2 * C.τ + 6) * b.length := by
  have e6 : (6 * C.S + 2 * C.τ + 6) * b.length =
      6 * (C.S * b.length) + 2 * (C.τ * b.length) + 6 * b.length := by ring
  have hbr := occAux_root _ _ _ ho
  have hτ1 := hC.tau_pos hbr
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hB₁, -, hup₁⟩ :=
    TState.side_hat_data hC hS1 hSle hτS hs hσ haσ ho h₁
  obtain ⟨P₂, x₂, y₂, S₂, b₂, ho₂, hB₂, hlo₂, -⟩ :=
    TState.side_hat_data hC hS1 hSle hτS hs hγ haγ ho h₂
  obtain ⟨-, -, -, -, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ :=
    TState.occ_run_two hC hS1 hSle hτS hs hnd (hσ.erase a) (hγ.erase a) (not_mem_erase_self hσ a)
      (not_mem_erase_self hγ a) ho ho₁ ho₂
  refine ⟨hB₁, hB₂, ?_⟩
  simp only [List.length_append] at hup₁ hlo₂
  omega

end BurnsideOdd
