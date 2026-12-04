import BurnsideOdd.SeamShapeB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c L510 GapMid L718

section Core

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem frac_pat {α : Type*} {Y w₀ X₁ : List α} (hY : Y = w₀ ++ X₁) (j : ℕ) :
    FracPower Y (Pat Y w₀ j) := by
  refine ⟨j + 1, ?_⟩
  have h : Pat Y w₀ j <+: GapMid.pw Y (j + 1) := by
    rw [GapMid.pw_succ', Pat]
    exact (List.prefix_append_right_inj _).mpr (by rw [hY]; exact List.prefix_append _ _)
  exact h.isInfix

theorem run_noOcc (hC : (RankR.ctxR T).Axioms) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) (ht : Tight T V)
    {W v : Wd m} {x₀ b : ℕ}
    (hW : W = W.take x₀ ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 6 ++
      W.drop (x₀ + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length))
    (hx : x₀ + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length ≤ W.length)
    (hv : OccAt (RankR.ctxR T) (5 * τ + 3) W b v)
    (hcase : (x₀ ≤ b ∧ b + v.length ≤ x₀ + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length) ∨
      max b x₀ + ((V.rotate kr).length + (w0 a₀ a₁ mm).length) ≤
        min (b + v.length) (x₀ + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length)) : False := by
  have D := Loc4.patD_rotV T hC hV hR
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  generalize hYd : V.rotate kr = Y at hW hx hcase D
  generalize hGd : Pat Y (w0 a₀ a₁ mm) 6 = G at hW hx hcase
  have hG : FracPower Y G := by rw [← hGd]; exact frac_pat D.eq 6
  have hwin : win W x₀ G.length = G := by
    have := win_of_eq hW
    rwa [List.length_take, Nat.min_eq_left (by omega)] at this
  have hvW := hv.win
  have hvend := hv.end_le
  obtain ⟨c, hc, hfc, hlc⟩ := hv.root
  rcases hcase with ⟨h1, h2⟩ | h
  · apply not_tight_of_occ T hC hV.1 hVR kr (by omega : τ + 2 ≤ 5 * τ + 3) hv ?_ ht
    rw [hYd, ← hvW]
    have hsub : win W b v.length <:+: win W x₀ G.length := win_sub W h1 h2 (by omega)
    rw [hwin] at hsub
    exact S71.fracPower_infix hG hsub
  · obtain ⟨lo, hlo⟩ : ∃ lo, lo = max b x₀ := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ hi, hi = min (b + v.length) (x₀ + G.length) := ⟨_, rfl⟩
    rw [← hlo, ← hhi] at h
    have hp1 : win W lo (hi - lo) <:+: v := by
      have := win_sub W (i := b) (l := v.length) (j := lo) (m := hi - lo) (by omega) (by omega)
        hvend
      rwa [hvW] at this
    have hp2 : win W lo (hi - lo) <:+: G := by
      have := win_sub W (i := x₀) (l := G.length) (j := lo) (m := hi - lo) (by omega) (by omega)
        (by omega)
      rwa [hwin] at this
    have hlt := S71b.frac_window_lt hC D.prim D.notRoot D.root (k := 0)
      (by rw [List.rotate_zero, D.eq]; exact D.pow.trans (List.prefix_append _ _).isInfix) hc
      (S71.fracPower_infix hG hp2) (S71.fracPower_infix hfc hp1)
    have hpl : (win W lo (hi - lo)).length = hi - lo := win_length (by omega)
    have hw0 := D.pow.length_le
    rw [length_flatten_replicate] at hw0
    rw [hpl, RankR.ctxR_τ] at hlt
    rw [RankR.ctxR_τ] at hw0
    have e : (w0 a₀ a₁ mm).length = (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length := rfl
    have hlo1 : b ≤ lo := by rw [hlo]; exact Nat.le_max_left _ _
    have hhi1 : hi ≤ b + v.length := by rw [hhi]; exact Nat.min_le_left _ _
    omega

theorem noFarX_left (hC : (RankR.ctxR T).Axioms) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) (ht : Tight T V) {W : Wd m} {x : ℕ}
    (hW : W = W.take x ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 6 ++
      W.drop (x + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length))
    (hx : x + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length ≤ W.length) :
    ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) W b v → x < b →
      b < x + (4 * (V.rotate kr).length + (w0 a₀ a₁ mm).length) →
      x + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 5).length ≤ b + v.length → False := by
  intro b v hv hb1 hb2 hb3
  have h6 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ mm) 6
  have h5 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ mm) 5
  refine run_noOcc T hC hV hR ht hW hx hv ?_
  by_cases hin : b + v.length ≤ x + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length
  · exact Or.inl ⟨by omega, hin⟩
  · right
    have hw : (w0 a₀ a₁ mm).length ≤ (V.rotate kr).length := by
      rw [hR.2.2.2.1]; simp only [w0, List.length_append]; omega
    rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)]
    omega

theorem noFarX_right (hC : (RankR.ctxR T).Axioms) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) (ht : Tight T V) {W : Wd m} {x₀ : ℕ}
    (hW : W = W.take x₀ ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 6 ++
      W.drop (x₀ + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length))
    (hx : x₀ + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length ≤ W.length) :
    ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) W b v → b ≤ x₀ + (V.rotate kr).length →
      x₀ + (V.rotate kr).length + (V.rotate kr).length < b + v.length →
      b + v.length < x₀ + (V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 5).length →
      False := by
  intro b v hv hb1 hb2 hb3
  have h6 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ mm) 6
  have h5 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ mm) 5
  refine run_noOcc T hC hV hR ht hW hx hv ?_
  by_cases hin : x₀ ≤ b
  · exact Or.inl ⟨hin, by omega⟩
  · right
    have hw : (w0 a₀ a₁ mm).length ≤ (V.rotate kr).length := by
      rw [hR.2.2.2.1]; simp only [w0, List.length_append]; omega
    rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega)]
    omega

end Core

end RunCls

end BurnsideOdd
