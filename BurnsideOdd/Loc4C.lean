import BurnsideOdd.Loc4B

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Loc4

open RankCtx S71 S71b S71c S71d L510

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem patD_rotV (hC : (RankR.ctxR T).Axioms) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : GapMid.NonRoot T V) (hR : GapMid.R78Data T V a₀ a₁ X₁ kr mm) :
    PatD (RankR.ctxR T) (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) X₁ (a₀ ++ a₁) where
  eq := hR.2.2.2.1
  prim := S71.primitive_rotate hV.1 kr
  notRoot := by
    intro hY
    obtain ⟨j, hj⟩ := GapMid.rot_back V kr
    have := hC.root_rotate _ hY j
    rw [hj] at this
    exact hV.2.2.2 ((RankR.mem_root T).1 this)
  root := hR.1
  pow := GapMid.pw_infix_of_le _ hR.2.2.1 a₀

theorem winv_inf {α : Type*} (inv : α → α) {x y : List α} (h : x <:+: y) :
    winv inv x <:+: winv inv y := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨winv inv t, winv inv s, by simp [winv_append, List.append_assoc]⟩

theorem patD_inv (hC : (RankR.ctxR T).Axioms) {Y w₀ X₁ a : Wd m}
    (D : PatD (RankR.ctxR T) Y w₀ X₁ a) :
    PatD (RankR.ctxR T) (winv (RankR.ctxR T).inv (X₁ ++ w₀)) (winv (RankR.ctxR T).inv w₀)
      (winv (RankR.ctxR T).inv X₁) (winv (RankR.ctxR T).inv a) where
  eq := winv_append _ _ _
  prim := by
    rw [RankR.ctxR_winv]
    apply S41.primitive_invRev
    have e : (w₀ ++ X₁).rotate w₀.length = X₁ ++ w₀ := List.rotate_append_length_eq w₀ X₁
    rw [← e, ← D.eq]
    exact S71.primitive_rotate D.prim _
  notRoot := by
    intro h
    have h2 := hC.root_inv _ h
    rw [winv_winv hC.inv_inv] at h2
    apply D.notRoot
    have h3 := hC.root_rotate _ h2 X₁.length
    rwa [List.rotate_append_length_eq, ← D.eq] at h3
  root := hC.root_inv _ D.root
  pow := by
    rw [← winv_pow]
    exact winv_inf _ D.pow

theorem decTransfer6L (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (D : PatD (RankR.ctxR T) Y w₀ X₁ a) {L M u M' R R' Pre : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 6 = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v →
      Pre.length < b → b + v.length < (L ++ M ++ u ++ M').length → False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  letI := RankR.fbOrd m
  obtain ⟨h1, -, -⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransfer6_word (RankR.ctxR_std T (by omega) (by omega))
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]) D
    (by rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; exact h1) H H' hl hl' hreg hpre hno

theorem decTransfer6R (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (Di : PatD (RankR.ctxR T) Y w₀ X₁ a) {L L' M u R Suf₀ : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L' ++ M ++ u ++ R) (L' ++ M) u R)
    (hreg : winv (RankR.ctxR T).inv (GapMid.Pat Y w₀ 6) ++ Suf₀ = M ++ u ++ R)
    (hsuf : R.length ≤ Suf₀.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) b v → L.length < b →
      b + v.length < L.length + (6 * Y.length + w₀.length) → False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ R)) (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L' ++ M ++ u ++ R)) (L' ++ M ++ u ++ R)) := by
  letI := RankR.fbOrd m
  obtain ⟨h1, -, -⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransfer6R_word (RankR.ctxR_std T (by omega) (by omega))
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]) Di
    (by rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; exact h1) (RankR.ctxR_can_winv T)
    (RankR.ctxR_tri_winv T) (by rw [RankR.ctxR_n]; omega) H H' hl hl' hreg hsuf hno

end Tower

end Loc4

end BurnsideOdd
