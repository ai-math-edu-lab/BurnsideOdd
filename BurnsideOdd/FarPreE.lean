import BurnsideOdd.FarPreC

namespace BurnsideOdd.FarPre

open RankCtx Ind S71 S71b S71c L510 GapMid L718 Loc4

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

private theorem transferL (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (D : Loc4.PatD (RankR.ctxR T) Y w₀ X₁ a) {L M u M' R R' Pre : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = L ++ M ++ u ++ M')
    (hpu : (L ++ M ++ u).length ≤ Pre.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v →
      Pre.length < b → b + v.length < (L ++ M ++ u ++ M').length → False)
    (hre : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → (L ++ M ++ u ++ M').length ≤ b + v.length →
        False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  apply Dying.decTransfer5DL T hτ hn D H H' hl hl' hreg hpu hno hre
  have hC := (RankR.ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)).ax
  have eqW : ∀ Z : Wd m, (L ++ M ++ u ++ M') ++ Z = L ++ M ++ u ++ (M' ++ Z) :=
    fun _ => by simp only [List.append_assoc]
  have HX : (RankR.ctxR T).WordHyp (5*τ+3) ((L ++ M ++ u ++ M') ++ R) := by rw [eqW]; exact H
  have HX' : (RankR.ctxR T).WordHyp (5*τ+3) ((L ++ M ++ u ++ M') ++ R') := by rw [eqW]; exact H'
  apply TwoPow.resD_of_resT hC (by rw [RankR.ctxR_S, RankR.ctxR_τ]) D hreg HX HX'
  · simpa only [eqW] using hno
  · simpa only [eqW] using hre
  · simp only [List.length_append] at hpu ⊢; omega
  · apply TwoPowY.resT_of_resTH hC HX HX'
    exact pattern_hat T hC (by omega) D hreg.symm HX HX' (by simpa only [eqW] using hno)

theorem decTransfer5R_after (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (Di : Loc4.PatD (RankR.ctxR T) Y w₀ X₁ a) {L L' M u R Suf₀ : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L' ++ M ++ u ++ R) (L' ++ M) u R)
    (hreg : winv (RankR.ctxR T).inv (GapMid.Pat Y w₀ 5) ++ Suf₀ = M ++ u ++ R)
    (hsuf : u.length + R.length ≤ Suf₀.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) b v → L.length < b →
      b + v.length < L.length + (5 * Y.length + w₀.length) → False)
    (hle : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) b v → b ≤ L.length →
      L.length + Y.length < b + v.length → b + v.length < L.length + (5 * Y.length + w₀.length) →
        False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ R)) (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L' ++ M ++ u ++ R)) (L' ++ M ++ u ++ R)) := by
  let := RankR.fbOrd m
  let C := RankR.ctxR T
  let θ := 5*τ+3
  let K₀ := RankR.ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K₀.ax
  change winv C.inv (Pat Y w₀ 5) ++ Suf₀ = M ++ u ++ R at hreg
  have eA : ∀ L₀ : Wd m, winv C.inv (L₀ ++ M ++ u ++ R) =
      [] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀; simp [winv_append, List.append_assoc]
  have H₄ : ∀ L₀ : Wd m, C.WordHyp θ (L₀ ++ M ++ u ++ R) →
      C.WordHyp θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀)) := by
    intro L₀ HL; rw [← eA]; exact wordHyp_winv hC (RankR.ctxR_can_winv T) HL
  have hl₄ : ∀ L₀ : Wd m, C.LongOcc θ (L₀ ++ M ++ u ++ R) (L₀ ++ M) u R →
      C.LongOcc θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀))
        ([] ++ winv C.inv R) (winv C.inv u) (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀ hL
    have := RankR.longOcc_winv hC hL
    rw [eA, winv_append] at this
    simpa using this
  have hGl : (winv C.inv (GapMid.Pat Y w₀ 5)).length = 5 * Y.length + w₀.length := by
    rw [winv_length, GapMid.length_pat]
  have hlreg := congrArg List.length hreg
  simp only [List.length_append, hGl] at hlreg
  have hregi : winv C.inv Suf₀ ++ GapMid.Pat Y w₀ 5 =
      [] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M := by
    have := congrArg (winv C.inv) hreg
    rw [winv_append, winv_winv hC.inv_inv] at this
    rw [this]
    simp [winv_append, List.append_assoc]
  have hnoi : ∀ b v, OccAt C θ ([] ++ winv C.inv R ++ winv C.inv u ++
      (winv C.inv M ++ winv C.inv L)) b v → (winv C.inv Suf₀).length < b →
      b + v.length < ([] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M).length → False := by
    intro b v hov hb hend
    rw [← eA] at hov
    have h1 := occAt_of_winv hC hov
    simp only [winv_length, List.length_append, List.nil_append] at hb hend h1
    have hAl : (L ++ M ++ u ++ R).length = L.length + M.length + u.length + R.length := by
      simp only [List.length_append]
    exact hno _ _ h1 (by omega) (by simp only [winv_length]; omega)
  have hrei : ∀ L₀ : Wd m, (∀ b v, OccAt C θ (L₀ ++ M ++ u ++ R) b v → b ≤ L₀.length →
      L₀.length + Y.length < b + v.length →
        b + v.length < L₀.length + (5 * Y.length + w₀.length) → False) →
      ∀ b v, OccAt C θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀)) b v →
        (winv C.inv Suf₀).length < b →
        b < (winv C.inv Suf₀).length + (4 * Y.length + w₀.length) →
        ([] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M).length ≤ b + v.length → False := by
    intro L₀ hle₀ b v hov hb1 hb2 hend
    have hvl := hov.end_le
    rw [← eA] at hov
    have h1 := occAt_of_winv hC hov
    simp only [winv_length, List.length_append, List.nil_append] at hb1 hb2 hend h1 hvl
    exact hle₀ _ _ h1 (by omega) (by simp only [winv_length]; omega)
      (by simp only [winv_length]; omega)
  have core := transferL T hτ hn Di (H₄ L H) (H₄ L' H') (hl₄ L hl) (hl₄ L' hl')
    hregi (by simp only [List.length_append, List.nil_append, winv_length]; omega) hnoi (hrei L hle)
  have h2n : 2 ≤ C.n := by change 2 ≤ (RankR.ctxR T).n; rw [RankR.ctxR_n]; omega
  have m₁ := Thin.canCfgW_winv (lam := RankR.thr n τ) (m := RankR.mSeq) K₀ (RankR.ctxR_can_winv T)
    (RankR.ctxR_tri_winv T) h2n H hl
  have m₂ := Thin.canCfgW_winv (lam := RankR.thr n τ) (m := RankR.mSeq) K₀ (RankR.ctxR_can_winv T)
    (RankR.ctxR_tri_winv T) h2n H' hl'
  rw [eA] at m₁ m₂
  have e : R.length = ([] ++ winv C.inv R).length := by simp [winv_length]
  rw [e] at m₁ m₂
  exact m₁.trans (core.trans m₂.symm)

def RightCrossingAgreement : Prop :=
  let C := RankR.ctxR T
  let θ := 5*τ+3
  ∀ (Y w X₁ a L L' M u R Suf : Wd m), 5 ≤ τ → 36*τ+14 ≤ n → PatD C Y w X₁ a →
    let A := L ++ M ++ u ++ R
    let B := L' ++ M ++ u ++ R
    let e := 5*Y.length + w.length
    C.WordHyp θ A → C.WordHyp θ B →
    C.LongOcc θ A (L ++ M) u R → C.LongOcc θ B (L' ++ M) u R →
    winv C.inv (Pat Y w 5) ++ Suf = M ++ u ++ R →
    R.length ≤ Suf.length → Suf.length < u.length + R.length →
    (∀ b v, OccAt C θ A b v → L.length < b → b + v.length < L.length + e → False) →
    (∀ b v, OccAt C θ A b v → b ≤ L.length → L.length + Y.length < b + v.length →
      b + v.length < L.length + e → False) →
    (∃ b v, OccAt C θ B b v ∧ b ≤ L'.length ∧ L'.length + Y.length < b + v.length ∧
      b + v.length < L'.length + e) →
    ((L ++ M).length ∈ C.canCfgW θ (RankR.thr n τ) RankR.mSeq (RankR.tieCR T A) A ↔
      (L' ++ M).length ∈ C.canCfgW θ (RankR.thr n τ) RankR.mSeq (RankR.tieCR T B) B)

theorem decTransfer5R_of_crossing (hc : RightCrossingAgreement T) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (Di : Loc4.PatD (RankR.ctxR T) Y w₀ X₁ a) {L L' M u R Suf₀ : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L' ++ M ++ u ++ R) (L' ++ M) u R)
    (hreg : winv (RankR.ctxR T).inv (GapMid.Pat Y w₀ 5) ++ Suf₀ = M ++ u ++ R)
    (hsuf : R.length ≤ Suf₀.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) b v → L.length < b →
      b + v.length < L.length + (5 * Y.length + w₀.length) → False)
    (hle : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) b v → b ≤ L.length →
      L.length + Y.length < b + v.length → b + v.length < L.length + (5 * Y.length + w₀.length) →
        False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ R)) (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L' ++ M ++ u ++ R)) (L' ++ M ++ u ++ R)) := by
  classical
  by_cases after : u.length + R.length ≤ Suf₀.length
  · exact decTransfer5R_after T hτ hn Di H H' hl hl' hreg after hno hle
  by_cases far : ∃ b v, OccAt (RankR.ctxR T) (5*τ+3) (L' ++ M ++ u ++ R) b v ∧ b ≤ L'.length ∧
      L'.length + Y.length < b + v.length ∧ b + v.length < L'.length + (5*Y.length + w₀.length)
  · exact hc Y w₀ X₁ a L L' M u R Suf₀ hτ hn Di H H' hl hl' hreg hsuf (by omega) hno hle far
  · exact RunCls.decTransfer5R T hτ hn Di H H' hl hl' hreg hsuf hno hle
      (fun b v hv hb lo hi => far ⟨b, v, hv, hb, lo, hi⟩)

end BurnsideOdd.FarPre
