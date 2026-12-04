import BurnsideOdd.Rank2I

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c

variable {m n τ : ℕ}

def LBlock (τ : ℕ) (W : Wd m) : Prop :=
  ∃ (M₁ M₂ : Wd m) (x : Fin m × Bool) (e : ℕ), W = M₁ ++ List.replicate e x ++ M₂ ∧ τ ≤ e ∧
    M₁ ≠ [] ∧ M₂ ≠ [] ∧ (∀ z ∈ M₁.getLast?, z.1 ≠ x.1) ∧ (∀ z ∈ M₂.head?, z.1 ≠ x.1)

theorem rep_ne_nil {e : ℕ} (he : 1 ≤ e) (x : Fin m × Bool) : List.replicate e x ≠ [] := by
  intro h; have := congrArg List.length h; simp at this; omega

theorem rep_head {e : ℕ} (he : 1 ≤ e) (x : Fin m × Bool) : (List.replicate e x).head? = some x := by
  obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
  simp [List.replicate_succ]

theorem rep_last {e : ℕ} (he : 1 ≤ e) (x : Fin m × Bool) :
    (List.replicate e x).getLast? = some x := by
  obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
  rw [List.replicate_succ', List.getLast?_append]; simp

theorem LBlock.bdry₁ {M₁ M₂ : Wd m} {x : Fin m × Bool} {e : ℕ} (he : 1 ≤ e) (h1 : M₁ ≠ [])
    (hl : ∀ z ∈ M₁.getLast?, z.1 ≠ x.1) : Bdry M₁ (List.replicate e x ++ M₂) := by
  refine ⟨h1, by simp [rep_ne_nil he x], fun a ha b hb => ?_⟩
  rw [List.head?_append, rep_head he x] at hb
  obtain rfl : b = x := by simp at hb; first | exact hb | exact hb.symm
  exact hl a ha

theorem LBlock.bdry₂ {M₁ M₂ : Wd m} {x : Fin m × Bool} {e : ℕ} (he : 1 ≤ e) (h2 : M₂ ≠ [])
    (hh : ∀ z ∈ M₂.head?, z.1 ≠ x.1) : Bdry (M₁ ++ List.replicate e x) M₂ := by
  refine ⟨by simp [rep_ne_nil he x], h2, fun a ha b hb => ?_⟩
  rw [List.getLast?_append_of_ne_nil _ (rep_ne_nil he x), rep_last he x] at ha
  simp at ha
  rw [← ha]; exact fun e' => hh b hb e'.symm

theorem LBlock.bdry₃ {M₂ : Wd m} {x : Fin m × Bool} {e : ℕ} (he : 1 ≤ e) (h2 : M₂ ≠ [])
    (hh : ∀ z ∈ M₂.head?, z.1 ≠ x.1) : Bdry (List.replicate e x) M₂ := by
  have := LBlock.bdry₂ (M₁ := []) he h2 hh
  simpa using this

theorem LBlock.bdry₄ {M₁ : Wd m} {x : Fin m × Bool} {e : ℕ} (he : 1 ≤ e) (h1 : M₁ ≠ [])
    (hl : ∀ z ∈ M₁.getLast?, z.1 ≠ x.1) : Bdry M₁ (List.replicate e x) := by
  have := LBlock.bdry₁ (M₂ := []) he h1 hl
  simpa using this

section Hat

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

variable {ι : Type*} [DecidableEq ι]

include hT hcan1 in
theorem hat_iso_right_step_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {t : TState ι (Fin m × Bool)} (ht : t.InvG (ctxR T)) (hnd : t.labels.Nodup)
    {i q : ι} (hiq : succOf i t.labels = some q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : Wd m}
    (ho : t.Occ (ctxR T) i P x k y S b) (ho₂ : t.Occ (ctxR T) q P₂ x₂ k₂ y₂ S₂ b₂)
    (hblk : LBlock τ W) (hS : S = W ++ ((x₂ ++ k₂ ++ y₂) ++ S₂))
    (hμ : (x ++ k ++ y).length + (2 * (ctxR T).S + (ctxR T).τ + 1) * b.length ≤
      (ctxR T).n * b.length)
    {P' w S' : Wd m} (hhat : (ctxR T).HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : Wd m} (hq : (t.step (ctxR T) q).Occ (ctxR T) i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : Wd m} (hhatq : (ctxR T).HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  obtain ⟨M₁, M₂, x0, e, hW, he, hM₁, hM₂, hl, hh⟩ := hblk
  have he1 : 1 ≤ e := by omega
  have hiq' : i ≠ q := succOf_ne _ hnd hiq
  have hS' : S = (M₁ ++ (List.replicate e x0 ++ M₂)) ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) := by
    rw [hS, hW]; simp [List.append_assoc]
  have hyq : yq = y := iso_left_letter T hT hcan1 hodd hτ hτn ht hnd hiq ho ho₂
    (LBlock.bdry₁ he1 hM₁ hl) hS' hq
  obtain ⟨hkq, hPxq⟩ := occAux_step_pred t.tail [] t.head hnd hiq ho hq
  obtain ⟨Po, xo, yo, So, bo, hoo, -, -, -, hxo, -⟩ := TState.occ_step hC hS1 hSle hτS hiq' t ht ho
  obtain ⟨-, hxe, -, -, -, -⟩ := TState.occ_unique hC hq hoo
  have hxl : xq.length = x.length := by
    rw [hxe]
    refine hxo (fun hp => ?_)
    exact succOf_asymm _ hnd hiq (succOf_of_predOf hnd hp)
  obtain ⟨hPq, hxq⟩ := List.append_inj' hPxq hxl
  have hP₂ : P₂ = (P ++ (x ++ k ++ y) ++ M₁) ++ List.replicate e x0 ++ M₂ := by
    have h1 := (TState.occ_word ho₂).symm.trans (TState.occ_word ho)
    rw [hS, hW] at h1
    have h2 : P₂ ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) =
        ((P ++ (x ++ k ++ y) ++ M₁) ++ List.replicate e x0 ++ M₂) ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  obtain ⟨Y, hword⟩ := step_prefix T hT hcan1 hodd hτ hτn ht ho₂ hP₂ (LBlock.bdry₃ he1 hM₂ hh)
  have hSq : Sq = M₁ ++ List.replicate e x0 ++ Y := by
    have h1 := (TState.occ_word hq).symm.trans hword
    rw [hPq, hxq, hkq, hyq] at h1
    have h2 : (P ++ (x ++ k ++ y)) ++ Sq = (P ++ (x ++ k ++ y)) ++ (M₁ ++ List.replicate e x0 ++ Y) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_left h2
  have hSform : S = M₁ ++ List.replicate e x0 ++ (M₂ ++ ((x₂ ++ k₂ ++ y₂) ++ S₂)) := by
    rw [hS, hW]; simp [List.append_assoc]
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho]; exact ht.1
  have hA₂ : P ++ (x ++ k ++ y) ++ (M₁ ++ List.replicate e x0 ++ Y) ∈ (ctxR T).Can := by
    have := (TState.invG_step hC hS1 hSle hτS q t ht).1
    rw [hword] at this
    simpa [List.append_assoc] using this
  have h1 : ((ctxR T).τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]; omega
  rw [hPq, hxq, hkq, hyq, hSq] at hhatq
  rw [hSform] at hhat hA hM
  exact hat_local_right_letter T hT hcan1 hodd hτ hτn he hM₁ hl hA hA₂ hM hb hfb h1 hμ hhat hhatq

include hT hcan1 in
theorem hat_iso_left_step_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {t : TState ι (Fin m × Bool)} (ht : t.InvG (ctxR T)) (hnd : t.labels.Nodup)
    {p i : ι} (hpi : succOf p t.labels = some i)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : Wd m}
    (ho : t.Occ (ctxR T) i P x k y S b) (ho₂ : t.Occ (ctxR T) p P₂ x₂ k₂ y₂ S₂ b₂)
    (hblk : LBlock τ W) (hS₂ : S₂ = W ++ ((x ++ k ++ y) ++ S))
    (hμ : (x ++ k ++ y).length + (2 * (ctxR T).S + (ctxR T).τ + 1) * b.length ≤
      (ctxR T).n * b.length)
    {P' w S' : Wd m} (hhat : (ctxR T).HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : Wd m} (hq : (t.step (ctxR T) p).Occ (ctxR T) i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : Wd m} (hhatq : (ctxR T).HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  obtain ⟨M₁, M₂, x0, e, hW, he, hM₁, hM₂, hl, hh⟩ := hblk
  have he1 : 1 ≤ e := by omega
  have hip : i ≠ p := (succOf_ne _ hnd hpi).symm
  have hS₂' : S₂ = ((M₁ ++ List.replicate e x0) ++ M₂) ++ ((x ++ k ++ y) ++ S) := by
    rw [hS₂, hW]
  have hxq : xq = x := iso_right_letter T hT hcan1 hodd hτ hτn ht hnd hpi ho₂ ho
    (LBlock.bdry₂ he1 hM₂ hh) hS₂' hq
  obtain ⟨hkq, hySq⟩ := occAux_step_succ t.tail [] t.head hnd hpi ho hq
  obtain ⟨Po, xo, yo, So, bo, hoo, -, -, -, -, hyo⟩ := TState.occ_step hC hS1 hSle hτS hip t ht ho
  obtain ⟨-, -, -, hye, -, -⟩ := TState.occ_unique hC hq hoo
  have hyl : yq.length = y.length := by
    rw [hye]
    exact hyo (succOf_asymm _ hnd hpi)
  obtain ⟨hyq, hSq⟩ := List.append_inj hySq hyl
  have hS₂'' : S₂ = M₁ ++ List.replicate e x0 ++ (M₂ ++ ((x ++ k ++ y) ++ S)) := by
    rw [hS₂, hW]; simp [List.append_assoc]
  obtain ⟨Y, hword⟩ := step_suffix T hT hcan1 hodd hτ hτn ht ho₂ hS₂''
    (LBlock.bdry₄ he1 hM₁ hl)
  have hPq : Pq = Y ++ List.replicate e x0 ++ M₂ := by
    have h1 := (TState.occ_word hq).symm.trans hword
    rw [hxq, hkq, hyq, hSq] at h1
    have h2 : Pq ++ ((x ++ k ++ y) ++ S) = (Y ++ List.replicate e x0 ++ M₂) ++ ((x ++ k ++ y) ++ S) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  have hPform : P = (P₂ ++ (x₂ ++ k₂ ++ y₂) ++ M₁) ++ List.replicate e x0 ++ M₂ := by
    have h1 := (TState.occ_word ho).symm.trans (TState.occ_word ho₂)
    rw [hS₂, hW] at h1
    have h2 : P ++ ((x ++ k ++ y) ++ S) =
        ((P₂ ++ (x₂ ++ k₂ ++ y₂) ++ M₁) ++ List.replicate e x0 ++ M₂) ++ ((x ++ k ++ y) ++ S) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho]; exact ht.1
  have hA₂ : (Y ++ List.replicate e x0 ++ M₂) ++ (x ++ k ++ y) ++ S ∈ (ctxR T).Can := by
    have := (TState.invG_step hC hS1 hSle hτS p t ht).1
    rw [hword] at this
    simpa [List.append_assoc] using this
  have h1 : ((ctxR T).τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]; omega
  rw [hPq, hxq, hkq, hyq, hSq] at hhatq
  rw [hPform] at hhat hA hM
  exact hat_local_left_letter T hT hcan1 hodd hτ hτn he hM₂ hh hA hA₂ hM hb hfb h1 hμ hhat hhatq

include hT hcan1 in
theorem hat_iso_right_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup)
    (hBd : s.Bounded (ctxR T)) {i q : ι} (hiq : succOf i s.labels = some q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : Wd m}
    (ho : s.Occ (ctxR T) i P x k y S b) (ho₂ : s.Occ (ctxR T) q P₂ x₂ k₂ y₂ S₂ b₂)
    (hblk : LBlock τ W) (hS : S = W ++ ((x₂ ++ k₂ ++ y₂) ++ S₂))
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hqσ : q ∉ σ) {w wq : Wd m}
    (h₁ : s.HatAt (ctxR T) i σ w) (h₂ : s.HatAt (ctxR T) i (σ ++ [q]) wq) : wq = w := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  have ht := TState.invG_run hC hS1 hSle hτS σ s hs
  have hndt := TState.labels_run_nodup (ctxR T) σ s hnd
  have hiqt : succOf i (s.run (ctxR T) σ).labels = some q := TState.succOf_run (ctxR T) σ s hiσ hqσ hiq
  obtain ⟨P', x', k', y', S', b', Pa, Sa, ho', hhat⟩ := h₁
  obtain ⟨P₂', x₂', k₂', y₂', S₂', b₂', ho₂'⟩ := TState.occ_exists ht (succOf_mem _ hiqt)
  obtain ⟨M₁, M₂, x0, e, hW, he, hM₁, hM₂, hl, hh⟩ := hblk
  have hS'' : S = (M₁ ++ (List.replicate e x0 ++ M₂)) ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) := by
    rw [hS, hW]; simp [List.append_assoc]
  have hS' := occ_gap_letter T hT hcan1 hodd hτ hτn hs hnd hiq ho ho₂
    (LBlock.bdry₁ (by omega) hM₁ hl) hS'' hσ hiσ hqσ ho' ho₂'
  have hμ := Blk.mu_run hC hS1 hSle hτS hs hnd hBd ho hσ hiσ ho'
  obtain ⟨Pq, xq, kq, yq, Sq, bq, Pq', Sq', hq, hhatq⟩ := h₂
  rw [TState.run_append_singleton] at hq
  refine hat_iso_right_step_letter T hT hcan1 hodd hτ hτn ht hndt hiqt ho' ho₂'
    ⟨M₁, M₂, x0, e, rfl, he, hM₁, hM₂, hl, hh⟩ ?_ hμ hhat hq hhatq
  rw [hS']; simp [List.append_assoc]

include hT hcan1 in
theorem hat_iso_left_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup)
    (hBd : s.Bounded (ctxR T)) {p i : ι} (hpi : succOf p s.labels = some i)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : Wd m}
    (ho : s.Occ (ctxR T) i P x k y S b) (ho₂ : s.Occ (ctxR T) p P₂ x₂ k₂ y₂ S₂ b₂)
    (hblk : LBlock τ W) (hS₂ : S₂ = W ++ ((x ++ k ++ y) ++ S))
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hpσ : p ∉ σ) {w wq : Wd m}
    (h₁ : s.HatAt (ctxR T) i σ w) (h₂ : s.HatAt (ctxR T) i (σ ++ [p]) wq) : wq = w := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
  have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_S, ctxR_τ]; omega
  have ht := TState.invG_run hC hS1 hSle hτS σ s hs
  have hndt := TState.labels_run_nodup (ctxR T) σ s hnd
  have hpit : succOf p (s.run (ctxR T) σ).labels = some i := TState.succOf_run (ctxR T) σ s hpσ hiσ hpi
  obtain ⟨P', x', k', y', S', b', Pa, Sa, ho', hhat⟩ := h₁
  obtain ⟨P₂', x₂', k₂', y₂', S₂', b₂', ho₂'⟩ := TState.occ_exists ht (succOf_mem_self _ hpit)
  obtain ⟨M₁, M₂, x0, e, hW, he, hM₁, hM₂, hl, hh⟩ := hblk
  have hS₂'' : S₂ = (M₁ ++ (List.replicate e x0 ++ M₂)) ++ ((x ++ k ++ y) ++ S) := by
    rw [hS₂, hW]; simp [List.append_assoc]
  have hS₂' := occ_gap_letter T hT hcan1 hodd hτ hτn hs hnd hpi ho₂ ho
    (LBlock.bdry₁ (by omega) hM₁ hl) hS₂'' hσ hpσ hiσ ho₂' ho'
  have hμ := Blk.mu_run hC hS1 hSle hτS hs hnd hBd ho hσ hiσ ho'
  obtain ⟨Pq, xq, kq, yq, Sq, bq, Pq', Sq', hq, hhatq⟩ := h₂
  rw [TState.run_append_singleton] at hq
  refine hat_iso_left_step_letter T hT hcan1 hodd hτ hτn ht hndt hpit ho' ho₂'
    ⟨M₁, M₂, x0, e, rfl, he, hM₁, hM₂, hl, hh⟩ ?_ hμ hhat hq hhatq
  rw [hS₂']; simp [List.append_assoc]

end Hat

end Rank2

end BurnsideOdd
