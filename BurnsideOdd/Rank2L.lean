import BurnsideOdd.Rank2K

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c L510 Blk

variable {m n τ : ℕ}

section Transfer

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

variable {ι : Type*} [DecidableEq ι]

include hT hcan1 in
theorem hat_transfer_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s t : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T))
    (hnd : s.labels.Nodup) (ht : t.InvG (ctxR T)) (hndt : t.labels.Nodup) (hBs : s.Bounded (ctxR T))
    {D : ι → Prop} {Z : Wd m} (h : PSim (ctxR T) s t D Z) {γ : List ι} (hγ : γ.Nodup)
    (hγD : ∀ a ∈ γ, D a) {mL : ι} (hm : D mL) (hmγ : mL ∉ γ)
    (hbefγ : ∀ ℓ ∈ γ, Before ℓ mL s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : Wd m} (ho₀ : s.Occ (ctxR T) mL P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ (ctxR T) mL P₀ x₀' k₀' y₀' S₀' b₀')
    {N₁ Z₁ Z₂ : Wd m} {x0 : Fin m × Bool} {e : ℕ} (he : τ ≤ e) (hN₁ : N₁ ≠ [])
    (hl : ∀ z ∈ N₁.getLast?, z.1 ≠ x0.1)
    (hS₀ : S₀ = N₁ ++ List.replicate e x0 ++ Z₁)
    (hS₀' : S₀' = N₁ ++ List.replicate e x0 ++ Z₂)
    {P x k y S b x' k' y' S' b' : Wd m} (ho : (s.run (ctxR T) γ).Occ (ctxR T) mL P x k y S b)
    (ho' : (t.run (ctxR T) γ).Occ (ctxR T) mL P x' k' y' S' b') (hu : x ++ k ++ y = x' ++ k' ++ y')
    {P₁ w₁ S₁ P₂ w₂ S₂ : Wd m}
    (H₁ : (ctxR T).HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (H₂ : (ctxR T).HatOcc P (x' ++ k' ++ y') S' P₂ w₂ S₂) :
    w₂ = w₁ := by
  have K : TC.Std (ctxR T) := ctxR_std T (by omega) (by omega)
  have hSτ : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have hms : mL ∈ s.labels := (h.mem mL hm).1
  have hmt : mL ∈ t.labels := (h.mem mL hm).2
  have hnosucc : ∀ ℓ ∈ γ, succOf mL s.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hnd (before_of_succOf _ e) (hbefγ ℓ hℓ)
  obtain ⟨ek, eyS⟩ := run_keep_right K γ s hs hnd hγ hmγ hbefγ ho₀ ho
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, -, hyr⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ s hs ho₀
  obtain ⟨-, -, -, hyy, -, -⟩ := TState.occ_unique K.ax ho hor
  have hyl : y.length = y₀.length := by rw [hyy]; exact hyr hnosucc
  obtain ⟨-, hSS⟩ := List.append_inj eyS hyl
  have hbefγt : ∀ ℓ ∈ γ, Before ℓ mL t.labels := by
    intro ℓ hℓ
    obtain ⟨Pℓ, xℓ, kℓ, yℓ, Sℓ, bℓ, hoℓ⟩ := TState.occ_exists hs (h.mem ℓ (hγD ℓ hℓ)).1
    obtain ⟨-, xℓ', kℓ', yℓ', Sℓ', bℓ', hoℓ', -⟩ := h.occ ℓ (hγD ℓ hℓ) Pℓ xℓ kℓ yℓ Sℓ bℓ hoℓ
    have hne : ℓ ≠ mL := fun e => hmγ (e ▸ hℓ)
    exact TC.before_transfer K hs hnd ht hndt (hbefγ ℓ hℓ) (h.mem ℓ (hγD ℓ hℓ)).2 hmt hne hoℓ
      ho₀ hoℓ' ho₀'
  have hnosucct : ∀ ℓ ∈ γ, succOf mL t.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hndt (before_of_succOf _ e) (hbefγt ℓ hℓ)
  obtain ⟨ek', eyS'⟩ := run_keep_right K γ t ht hndt hγ hmγ hbefγt ho₀' ho'
  obtain ⟨Pr', xr', yr', Sr', br', hor', -, -, -, -, hyr'⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ t ht ho₀'
  obtain ⟨-, -, -, hyy', -, -⟩ := TState.occ_unique K.ax ho' hor'
  have hyl' : y'.length = y₀'.length := by rw [hyy']; exact hyr' hnosucct
  obtain ⟨-, hSS'⟩ := List.append_inj eyS' hyl'
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho]
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs).1
  have h1 : ((ctxR T).τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hμ := mu_run K.ax K.S1 K.Sle K.τS hs hnd hBs ho₀ hγ hmγ ho
  have hA₂ : P ++ (x' ++ k' ++ y') ++ S' ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho']
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ t ht).1
  rw [hSS, hS₀] at hA hM H₁
  rw [hSS', hS₀', ← hu] at H₂ hA₂
  exact hat_local_right_letter T hT hcan1 hodd hτ hτn he hN₁ hl hA hA₂ hM hcr hfc h1 hμ H₁ H₂

include hT hcan1 in
theorem side_succ_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ}
    {A : Wd m} (H : (ctxR T).WordHyp θ A) {a f : ℕ}
    (haf : succOf a (TState.ofWord (ctxR T) θ A).labels = some f) {u : Wd m}
    (ho : OccAt (ctxR T) θ A a u)
    (hblk : LBlock τ (win A (a + u.length) (f - (a + u.length))))
    {σ : List ℕ} (hσ : σ.Nodup) (_hσl : ∀ c ∈ σ, c ∈ (TState.ofWord (ctxR T) θ A).labels)
    (hfσ : f ∉ σ) {z : Wd m} {B : ℕ} (hz : (TState.ofWord (ctxR T) θ A).Side (ctxR T) σ a z B) :
    ∃ z' B', (TState.ofWord (ctxR T) θ A).Side (ctxR T) (f :: σ) a z' B' ∧
      z'.length = z.length ∧ B' = B := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hal : a ∈ (TState.ofWord (ctxR T) θ A).labels := succOf_mem_self _ haf
  have hσf : (f :: σ).Nodup := List.nodup_cons.mpr ⟨hfσ, hσ⟩
  obtain ⟨z', B', hz'⟩ := TState.side_exists hC H.S_pos H.S_le H.τ_le hs hnd hBd hal hσf
  have et : toggle f σ = f :: σ := by simp [toggle, hfσ]
  obtain ⟨i1, -⟩ := letter_inert T hT hcan1 hodd hτ hτn H haf ho hblk hσ
  have hlen := i1 z z' B B' hz (by rw [et]; exact hz')
  obtain ⟨P, x, k, y, S, b, hoa⟩ := TState.occ_exists hs hal
  have hB := Blk.side_B hC H.S_pos H.S_le H.τ_le hs hσ hoa hz
  have hB' := Blk.side_B hC H.S_pos H.S_le H.τ_le hs hσf hoa hz'
  exact ⟨z', B', hz', hlen.symm, by rw [hB, hB']⟩

end Transfer

end Rank2

end BurnsideOdd
