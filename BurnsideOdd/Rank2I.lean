import BurnsideOdd.Rank2H

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c

variable {m n τ : ℕ}

section Kept

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

variable {ι : Type*} [DecidableEq ι]

include hT hcan1 in
theorem y_len_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup) {a f : ι}
    (haf : succOf a s.labels = some f)
    {Pa xa ka ya Sa ba Pf xf kf yf Sf bf M₁ M₂ : Wd m} (hoa : s.Occ (ctxR T) a Pa xa ka ya Sa ba)
    (hof : s.Occ (ctxR T) f Pf xf kf yf Sf bf) (hb : Bdry M₁ M₂)
    (hS : Sa = (M₁ ++ M₂) ++ ((xf ++ kf ++ yf) ++ Sf)) {σ : List ι} (hσ : σ.Nodup) (haσ : a ∉ σ)
    {P x k y S b : Wd m} (h : (s.run (ctxR T) σ).Occ (ctxR T) a P x k y S b) : y.length = ya.length := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  have hfa : f ≠ a := (succOf_ne s.labels hnd haf).symm
  by_cases hfσ : f ∈ σ
  · have hs₁ := TState.invG_step hC hS1 hSle hτS f s hs
    have hm₁ : a ∈ (s.step (ctxR T) f).labels :=
      TState.mem_labels_step (ctxR T) (succOf_mem_self _ haf) (Ne.symm hfa)
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, h₀⟩ := TState.occ_exists hs₁ hm₁
    have ea := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase hfσ) hσ s hs
    have ea' : s.run (ctxR T) (f :: σ.erase f) = (s.step (ctxR T) f).run (ctxR T) (σ.erase f) := rfl
    rw [ea, ea'] at h
    have f1 := TState.frozen_right hC hS1 hSle hτS hs hnd haf (hσ.erase f)
      (fun hm => haσ (List.mem_of_mem_erase hm)) h₀ h
    have f2 := iso_left_letter T hT hcan1 hodd hτ hτn hs hnd haf hoa hof hb hS h₀
    rw [f1, f2]
  · obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, -, hyr⟩ := TState.occ_run hC hS1 hSle hτS hσ haσ s hs hoa
    obtain ⟨-, -, -, hy, -, -⟩ := TState.occ_unique hC hor h
    rw [← hy]
    exact hyr (fun ℓ hℓ e => hfσ (by rw [haf] at e; rw [Option.some.inj e]; exact hℓ))

include hT hcan1 in
theorem x_len_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup) {a f : ι}
    (haf : succOf a s.labels = some f)
    {Pa xa ka ya Sa ba Pf xf kf yf Sf bf M₁ M₂ : Wd m} (hoa : s.Occ (ctxR T) a Pa xa ka ya Sa ba)
    (hof : s.Occ (ctxR T) f Pf xf kf yf Sf bf) (hb : Bdry M₁ M₂)
    (hS : Sa = (M₁ ++ M₂) ++ ((xf ++ kf ++ yf) ++ Sf)) {σ : List ι} (hσ : σ.Nodup) (hfσ : f ∉ σ)
    {P x k y S b : Wd m} (h : (s.run (ctxR T) σ).Occ (ctxR T) f P x k y S b) : x.length = xf.length := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  have hfa : f ≠ a := (succOf_ne s.labels hnd haf).symm
  by_cases haσ : a ∈ σ
  · have hs₁ := TState.invG_step hC hS1 hSle hτS a s hs
    have hm₁ : f ∈ (s.step (ctxR T) a).labels := TState.mem_labels_step (ctxR T) (succOf_mem _ haf) hfa
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, h₀⟩ := TState.occ_exists hs₁ hm₁
    have ea := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase haσ) hσ s hs
    have ea' : s.run (ctxR T) (a :: σ.erase a) = (s.step (ctxR T) a).run (ctxR T) (σ.erase a) := rfl
    rw [ea, ea'] at h
    have f1 := TState.frozen_left hC hS1 hSle hτS hs hnd haf (hσ.erase a)
      (fun hm => hfσ (List.mem_of_mem_erase hm)) h₀ h
    have f2 := iso_right_letter T hT hcan1 hodd hτ hτn hs hnd haf hoa hof hb hS h₀
    rw [f1, f2]
  · obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, hxr, -⟩ := TState.occ_run hC hS1 hSle hτS hσ hfσ s hs hof
    obtain ⟨-, hx, -, -, -, -⟩ := TState.occ_unique hC hor h
    rw [← hx]
    exact hxr (fun ℓ hℓ e => haσ (by
      have e' := succOf_of_predOf hnd e
      rw [succOf_inj s.labels hnd e' haf] at hℓ
      exact hℓ))

include hT hcan1 in
theorem letter_inert_kept (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup) {a f : ι}
    (haf : succOf a s.labels = some f)
    {Pa xa ka ya Sa ba Pf xf kf yf Sf bf M₁ M₂ : Wd m} (hoa : s.Occ (ctxR T) a Pa xa ka ya Sa ba)
    (hof : s.Occ (ctxR T) f Pf xf kf yf Sf bf) (hb : Bdry M₁ M₂)
    (hS : Sa = (M₁ ++ M₂) ++ ((xf ++ kf ++ yf) ++ Sf)) :
    (∀ (γ : List ι) (z z' : Wd m) (B B' : ℕ), γ.Nodup → a ∉ γ → s.Side (ctxR T) γ a z B →
      s.Side (ctxR T) (toggle f γ) a z' B' → z.length = z'.length) ∧
    (∀ (γ : List ι) (z z' : Wd m) (B B' : ℕ), γ.Nodup → f ∉ γ → s.Side (ctxR T) γ f z B →
      s.Side (ctxR T) (toggle a γ) f z' B' → z.length = z'.length) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  have haf' : a ≠ f := succOf_ne s.labels hnd haf
  have hfa : succOf f s.labels ≠ some a := succOf_asymm s.labels hnd haf
  constructor
  · intro γ z z' B B' hγ haγ h h'
    have haγ' : a ∉ toggle f γ := fun hm => haγ ((mem_toggle_of_ne haf').mp hm)
    obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hz₁, -⟩ := TState.side_occ_data hC hS1 hSle hτS hs hγ haγ hoa h
    obtain ⟨P₂, x₂, y₂, S₂, b₂, ho₂, hz₂, -⟩ :=
      TState.side_occ_data hC hS1 hSle hτS hs (toggle_nodup hγ) haγ' hoa h'
    have ends := TState.occ_run_ends hC hS1 hSle hτS hs hnd hγ (toggle_nodup hγ) haγ haγ' hoa ho₁ ho₂
    have hx : x₁.length = x₂.length := by
      apply ends.1
      constructor
      · rintro ⟨p, hp, e⟩
        have hpf : p ≠ f := fun e' => hfa (e' ▸ e)
        exact ⟨p, (mem_toggle_of_ne hpf).mpr hp, e⟩
      · rintro ⟨p, hp, e⟩
        have hpf : p ≠ f := fun e' => hfa (e' ▸ e)
        exact ⟨p, (mem_toggle_of_ne hpf).mp hp, e⟩
    have hy₁ := y_len_letter T hT hcan1 hodd hτ hτn hs hnd haf hoa hof hb hS hγ haγ ho₁
    have hy₂ := y_len_letter T hT hcan1 hodd hτ hτn hs hnd haf hoa hof hb hS (toggle_nodup hγ) haγ' ho₂
    rw [hz₁, hz₂]
    simp only [List.length_append]
    omega
  · intro γ z z' B B' hγ hfγ h h'
    have hfγ' : f ∉ toggle a γ := fun hm => hfγ ((mem_toggle_of_ne (Ne.symm haf')).mp hm)
    obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hz₁, -⟩ := TState.side_occ_data hC hS1 hSle hτS hs hγ hfγ hof h
    obtain ⟨P₂, x₂, y₂, S₂, b₂, ho₂, hz₂, -⟩ :=
      TState.side_occ_data hC hS1 hSle hτS hs (toggle_nodup hγ) hfγ' hof h'
    have ends := TState.occ_run_ends hC hS1 hSle hτS hs hnd hγ (toggle_nodup hγ) hfγ hfγ' hof ho₁ ho₂
    have hy : y₁.length = y₂.length := by
      apply ends.2
      constructor
      · rintro ⟨q, hq, e⟩
        have hqa : q ≠ a := fun e' => hfa (e' ▸ e)
        exact ⟨q, (mem_toggle_of_ne hqa).mpr hq, e⟩
      · rintro ⟨q, hq, e⟩
        have hqa : q ≠ a := fun e' => hfa (e' ▸ e)
        exact ⟨q, (mem_toggle_of_ne hqa).mp hq, e⟩
    have hx₁ := x_len_letter T hT hcan1 hodd hτ hτn hs hnd haf hoa hof hb hS hγ hfγ ho₁
    have hx₂ := x_len_letter T hT hcan1 hodd hτ hτn hs hnd haf hoa hof hb hS (toggle_nodup hγ) hfγ' ho₂
    rw [hz₁, hz₂]
    simp only [List.length_append]
    omega

include hT hcan1 in
theorem occ_gap_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup)
    {i q : ι} (hiq : succOf i s.labels = some q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ M₁ M₂ : Wd m}
    (ho : s.Occ (ctxR T) i P x k y S b) (ho₂ : s.Occ (ctxR T) q P₂ x₂ k₂ y₂ S₂ b₂)
    (hb : Bdry M₁ M₂) (hS : S = (M₁ ++ M₂) ++ ((x₂ ++ k₂ ++ y₂) ++ S₂))
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hqσ : q ∉ σ)
    {P' x' k' y' S' b' P₂' x₂' k₂' y₂' S₂' b₂' : Wd m}
    (ho' : (s.run (ctxR T) σ).Occ (ctxR T) i P' x' k' y' S' b')
    (ho₂' : (s.run (ctxR T) σ).Occ (ctxR T) q P₂' x₂' k₂' y₂' S₂' b₂') :
    S' = (M₁ ++ M₂) ++ ((x₂' ++ k₂' ++ y₂') ++ S₂') := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  have hG : y ++ S = (y ++ (M₁ ++ M₂) ++ x₂) ++ (k₂ ++ (y₂ ++ S₂)) := by
    rw [hS]
    simp [List.append_assoc]
  have hG' := Blk.gap_run hC hS1 hSle hτS σ s hs hnd hiσ hqσ hiq ho ho₂ hG ho' ho₂'
  have hy := y_len_letter T hT hcan1 hodd hτ hτn hs hnd hiq ho ho₂ hb hS hσ hiσ ho'
  have hx := x_len_letter T hT hcan1 hodd hτ hτn hs hnd hiq ho ho₂ hb hS hσ hqσ ho₂'
  have hG'' : y' ++ S' = y ++ ((M₁ ++ M₂) ++ x₂ ++ (k₂' ++ (y₂' ++ S₂'))) := by
    rw [hG']
    simp [List.append_assoc]
  obtain ⟨hyy, hSS⟩ := List.append_inj hG'' hy
  have hw := (TState.occ_word ho₂').symm.trans (TState.occ_word ho')
  have h1 : (P₂' ++ x₂') ++ (k₂' ++ (y₂' ++ S₂')) =
      (P' ++ x' ++ k' ++ y' ++ (M₁ ++ M₂)) ++ x₂ ++ (k₂' ++ (y₂' ++ S₂')) := by
    rw [hSS] at hw
    simpa [List.append_assoc] using hw
  have h2 := List.append_cancel_right h1
  obtain ⟨-, hxx⟩ := List.append_inj' h2 hx
  rw [hSS, hxx]
  simp [List.append_assoc]

end Kept

end Rank2

end BurnsideOdd
