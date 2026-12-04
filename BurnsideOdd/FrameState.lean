import BurnsideOdd.FrameLen

namespace BurnsideOdd

variable {α ι : Type*}

theorem TState.y_len_of_sep [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {a f : ι}
    (haf : succOf a s.labels = some f)
    {Pa xa ka ya Sa ba Pf xf kf yf Sf bf M : List α} (hoa : s.Occ C a Pa xa ka ya Sa ba)
    (hof : s.Occ C f Pf xf kf yf Sf bf) (hsep : C.Sep M)
    (hS : Sa = M ++ ((xf ++ kf ++ yf) ++ Sf)) {σ : List ι} (hσ : σ.Nodup) (haσ : a ∉ σ)
    {P x k y S b : List α} (h : (s.run C σ).Occ C a P x k y S b) : y.length = ya.length := by
  have hfa : f ≠ a := (succOf_ne s.labels hnd haf).symm
  by_cases hfσ : f ∈ σ
  · have hs₁ := TState.invG_step hC hS1 hSle hτS f s hs
    have hm₁ : a ∈ (s.step C f).labels :=
      TState.mem_labels_step C (succOf_mem_self _ haf) (Ne.symm hfa)
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, h₀⟩ := TState.occ_exists hs₁ hm₁
    have ea := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase hfσ) hσ s hs
    have ea' : s.run C (f :: σ.erase f) = (s.step C f).run C (σ.erase f) := rfl
    rw [ea, ea'] at h
    have f1 := TState.frozen_right hC hS1 hSle hτS hs hnd haf (hσ.erase f)
      (fun hm => haσ (List.mem_of_mem_erase hm)) h₀ h
    have f2 := TState.iso_left_of_sep hC hS1 hSle hτS hs hnd haf hoa hof hsep hS h₀
    rw [f1, f2]
  · obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, -, hyr⟩ := TState.occ_run hC hS1 hSle hτS hσ haσ s hs hoa
    obtain ⟨-, -, -, hy, -, -⟩ := TState.occ_unique hC hor h
    rw [← hy]
    exact hyr (fun ℓ hℓ e => hfσ (by rw [haf] at e; rw [Option.some.inj e]; exact hℓ))

theorem TState.x_len_of_sep [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {a f : ι}
    (haf : succOf a s.labels = some f)
    {Pa xa ka ya Sa ba Pf xf kf yf Sf bf M : List α} (hoa : s.Occ C a Pa xa ka ya Sa ba)
    (hof : s.Occ C f Pf xf kf yf Sf bf) (hsep : C.Sep M)
    (hS : Sa = M ++ ((xf ++ kf ++ yf) ++ Sf)) {σ : List ι} (hσ : σ.Nodup) (hfσ : f ∉ σ)
    {P x k y S b : List α} (h : (s.run C σ).Occ C f P x k y S b) : x.length = xf.length := by
  have hfa : f ≠ a := (succOf_ne s.labels hnd haf).symm
  by_cases haσ : a ∈ σ
  · have hs₁ := TState.invG_step hC hS1 hSle hτS a s hs
    have hm₁ : f ∈ (s.step C a).labels := TState.mem_labels_step C (succOf_mem _ haf) hfa
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, h₀⟩ := TState.occ_exists hs₁ hm₁
    have ea := TState.run_perm_of_invG hC hS1 hSle hτS (List.perm_cons_erase haσ) hσ s hs
    have ea' : s.run C (a :: σ.erase a) = (s.step C a).run C (σ.erase a) := rfl
    rw [ea, ea'] at h
    have f1 := TState.frozen_left hC hS1 hSle hτS hs hnd haf (hσ.erase a)
      (fun hm => hfσ (List.mem_of_mem_erase hm)) h₀ h
    have f2 := TState.iso_right_of_sep hC hS1 hSle hτS hs hnd haf hoa hof hsep hS h₀
    rw [f1, f2]
  · obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, hxr, -⟩ := TState.occ_run hC hS1 hSle hτS hσ hfσ s hs hof
    obtain ⟨-, hx, -, -, -, -⟩ := TState.occ_unique hC hor h
    rw [← hx]
    exact hxr (fun ℓ hℓ e => haσ (by
      have e' := succOf_of_predOf hnd e
      rw [succOf_inj s.labels hnd e' haf] at hℓ
      exact hℓ))

theorem TState.sep_inert_kept [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {a f : ι}
    (haf : succOf a s.labels = some f)
    {Pa xa ka ya Sa ba Pf xf kf yf Sf bf M : List α} (hoa : s.Occ C a Pa xa ka ya Sa ba)
    (hof : s.Occ C f Pf xf kf yf Sf bf) (hsep : C.Sep M)
    (hS : Sa = M ++ ((xf ++ kf ++ yf) ++ Sf)) :
    (∀ (γ : List ι) (z z' : List α) (B B' : ℕ), γ.Nodup → a ∉ γ → s.Side C γ a z B →
      s.Side C (toggle f γ) a z' B' → z.length = z'.length) ∧
    (∀ (γ : List ι) (z z' : List α) (B B' : ℕ), γ.Nodup → f ∉ γ → s.Side C γ f z B →
      s.Side C (toggle a γ) f z' B' → z.length = z'.length) := by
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
    have hy₁ := TState.y_len_of_sep hC hS1 hSle hτS hs hnd haf hoa hof hsep hS hγ haγ ho₁
    have hy₂ := TState.y_len_of_sep hC hS1 hSle hτS hs hnd haf hoa hof hsep hS (toggle_nodup hγ) haγ' ho₂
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
    have hx₁ := TState.x_len_of_sep hC hS1 hSle hτS hs hnd haf hoa hof hsep hS hγ hfγ ho₁
    have hx₂ := TState.x_len_of_sep hC hS1 hSle hτS hs hnd haf hoa hof hsep hS (toggle_nodup hγ) hfγ' ho₂
    rw [hz₁, hz₂]
    simp only [List.length_append]
    omega

end BurnsideOdd
