import BurnsideOdd.Sp12AZStep

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

variable {ι α : Type*} [DecidableEq ι] {C : RankCtx α}

theorem gapSepAux (hC : C.Axioms) {q m : ι} :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool),
      InvG C pre g yp cl t → (t.map (fun r => r.1)).Nodup →
      succOf q (t.map (fun r => r.1)) = some m →
      ∀ Pq xq kq yq Sq bq Pm xm km ym Sm bm,
        OccAux C q Pq xq kq yq Sq bq pre g t → OccAux C m Pm xm km ym Sm bm pre g t →
        ∃ N₁, C.Sep N₁ ∧ Sq = N₁ ++ (km ++ ym ++ Sm) := by
  intro t
  induction t with
  | nil => intro pre g yp cl _ _ h; simp [succOf] at h
  | cons r t ih =>
    obtain ⟨ℓ, k, G⟩ := r
    intro pre g yp cl hinv hnd hqm Pq xq kq yq Sq bq Pm xm km ym Sm bm hoq hom
    have hnd' := hnd
    simp only [List.map_cons, List.nodup_cons] at hnd'
    obtain ⟨hℓt, hndt⟩ := hnd'
    simp only [InvG] at hinv
    obtain ⟨xc, yc, cr, hcore, -, -, hN₁, -, hi⟩ := hinv
    by_cases hℓ : ℓ = q
    · subst hℓ
      simp only [List.map_cons, succOf, ↓reduceIte] at hqm
      cases t with
      | nil => simp at hqm
      | cons r₁ t₁ =>
        obtain ⟨ℓ₁, km₀, Gm⟩ := r₁
        have hℓ₁ : ℓ₁ = m := by simpa using hqm
        subst hℓ₁
        have hne : ℓ ≠ ℓ₁ := fun e => hℓt (by simp [e])
        rw [occAux_head] at hoq
        obtain ⟨hPx, hk, hGS, hMq, hbq, hfq, hkq⟩ := hoq
        subst hk
        rw [occAux_tail C hne, occAux_head] at hom
        obtain ⟨-, hkm, hGm, -⟩ := hom
        subst hkm
        obtain ⟨hx, hy⟩ := hC.coreG_occ_eq hcore hPx hGS hMq hbq hfq hkq
        obtain ⟨N₁, hG, hsep⟩ := hN₁ (by simp)
        refine ⟨N₁, hsep, ?_⟩
        have e : yq ++ Sq = yq ++ (N₁ ++ (km₀ ++ ym ++ Sm)) := by
          rw [← hGS, hG, hy]
          simp only [flat, List.append_assoc, hGm]
        exact List.append_cancel_left e
    · have hmℓ : ℓ ≠ m := by
        rintro rfl
        simp only [List.map_cons, succOf, hℓ, ↓reduceIte] at hqm
        exact hℓt (succOf_mem _ hqm)
      simp only [List.map_cons, succOf, hℓ, ↓reduceIte] at hqm
      rw [occAux_tail C hℓ] at hoq
      rw [occAux_tail C hmℓ] at hom
      exact ih _ _ _ _ hi hndt hqm _ _ _ _ _ _ _ _ _ _ _ _ hoq hom

theorem gap_sep (hC : C.Axioms) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {q m : ι} (hqm : succOf q s.labels = some m) {Pq xq kq yq Sq bq Pm xm km ym Sm bm : List α}
    (hoq : s.Occ C q Pq xq kq yq Sq bq) (hom : s.Occ C m Pm xm km ym Sm bm) :
    ∃ N₁, C.Sep N₁ ∧ Sq = N₁ ++ (km ++ ym ++ Sm) := by
  obtain ⟨-, yp, cl, hi⟩ := hs
  exact gapSepAux hC s.tail [] s.head yp cl hi hnd hqm _ _ _ _ _ _ _ _ _ _ _ _ hoq hom

end BurnsideOdd.Sp12AZ
