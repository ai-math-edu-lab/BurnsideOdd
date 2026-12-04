import BurnsideOdd.Align
import BurnsideOdd.L718

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Align

open RankCtx S71 S71b S71c L510 Loc4 GapMid

variable {α : Type*}

section Near

variable {C : RankCtx α} {θ : ℕ} {Y w₀ X₁ a : List α}

theorem near_bound (hC : C.Axioms) (hτ : 2 ≤ C.τ) (hSτ : C.S ≤ C.τ) (hθ : 5 * C.τ + 2 ≤ θ)
    (D : PatD C Y w₀ X₁ a) {Z P u E₂ Rz : List α} {δ : ℕ}
    (hδY : δ ≤ Y.length) (hδ : δ < C.τ * a.length)
    (hZ : Z = P ++ u ++ E₂ ++ (Y.drop δ ++ GapMid.Pat Y w₀ 5) ++ Rz)
    (hu : OccAt C θ Z P.length u) (hE₂ : C.Side E₂)
    {b : ℕ} {v : List α} (ho : OccAt C θ Z b v) (hb : b ≤ (P ++ u ++ E₂).length) :
    b + v.length ≤ (P ++ u ++ E₂).length + (Y.length - δ) + Y.length := by
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have hpp : (P ++ u ++ E₂).length = P.length + u.length + E₂.length := by
    simp only [List.length_append]
  have h1 := occ_left_tail hC D hδY hZ ho hb
  by_contra hgt
  by_cases hgood : δ + C.τ * a.length ≤ Y.length
  · omega
  have hZl : (P ++ u ++ E₂).length + (Y.length - δ + (5 * Y.length + w₀.length)) ≤ Z.length := by
    rw [hZ]; simp only [List.length_append, List.length_drop, GapMid.length_pat]; omega
  obtain ⟨c, hc, hfc, hθc⟩ := ho.root
  obtain ⟨bu, hbu, hfbu, hθbu⟩ := hu.root
  have hvZ := ho.end_le
  rcases lt_trichotomy b P.length with hlt | heq | hgt'
  · have hov := OccAt.overlap hC ho hu hlt hc hfc hbu hfbu
    have hm : (C.τ + 1) * min c.length bu.length ≤ θ * bu.length :=
      Nat.mul_le_mul (by omega) (Nat.min_le_right _ _)
    omega
  · rw [heq] at ho
    have e := ho.unique hu
    subst e
    omega
  · have hov := OccAt.overlap hC hu ho hgt' hbu hfbu hc hfc
    have hm : (C.τ + 1) * min bu.length c.length ≤ C.τ * c.length + c.length := by
      have := Nat.mul_le_mul_left (C.τ + 1) (Nat.min_le_right bu.length c.length)
      have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      omega
    have hE₂piece : (win Z (max b (P.length + u.length))
        ((P ++ u ++ E₂).length - max b (P.length + u.length))).length < C.S * c.length := by
      apply CanAlt.frac_in_side hC hE₂ hc
      · apply S71.fracPower_infix hfc
        rw [← ho.win]
        exact win_sub Z (le_max_left _ _) (by omega) hvZ
      · have hE := win_of_eq (show Z = (P ++ u) ++ E₂ ++
            ((Y.drop δ ++ GapMid.Pat Y w₀ 5) ++ Rz) by rw [hZ]; simp only [List.append_assoc])
        have hs1a : P.length + u.length ≤ max b (P.length + u.length) := le_max_right _ _
        have hs1b : max b (P.length + u.length) ≤ (P ++ u ++ E₂).length := max_le hb (by omega)
        have hPu' : (P ++ u).length = P.length + u.length := List.length_append
        have hsub := win_sub Z (i := (P ++ u).length) (l := E₂.length)
          (j := max b (P.length + u.length))
          (m := (P ++ u ++ E₂).length - max b (P.length + u.length)) (by omega) (by omega)
          (by omega)
        rw [hE] at hsub
        exact hsub
    rw [win_length (by omega)] at hE₂piece
    have hcore : (List.replicate C.τ a).flatten <:+: v := by
      have e5 : GapMid.Pat Y w₀ 5 = w₀ ++ (X₁ ++ GapMid.Pat Y w₀ 4) := by
        rw [RunCls.pat_suf Y w₀ (show 1 ≤ 5 by omega)]
        simp only [GapMid.pw, List.replicate_one, List.flatten_cons, List.flatten_nil,
          List.append_nil, D.eq, List.append_assoc]
      have hw := win_of_eq (show Z = ((P ++ u ++ E₂) ++ Y.drop δ) ++ w₀ ++
          ((X₁ ++ GapMid.Pat Y w₀ 4) ++ Rz) by rw [hZ, e5]; simp only [List.append_assoc])
      refine D.pow.trans ?_
      rw [← hw, ← ho.win]
      exact win_sub Z (by simp only [List.length_append, List.length_drop]; omega)
        (by simp only [List.length_append, List.length_drop]; omega) hvZ
    have hRS := Blk.rootSep_of_axioms hC hτ a D.root c hc v hfc hcore
    have hS : C.S * c.length ≤ C.τ * c.length := Nat.mul_le_mul_right _ hSτ
    have hθ' : 5 * (C.τ * c.length) + 2 * c.length ≤ v.length := by
      have := le_trans (Nat.mul_le_mul_right c.length hθ) hθc
      have e : (5 * C.τ + 2) * c.length = 5 * (C.τ * c.length) + 2 * c.length := by ring
      omega
    rcases hRS with ⟨kk, hk⟩ | ⟨h2, h3⟩
    · have hac : a.length = c.length := by rw [hk, List.length_rotate]
      rw [hac] at hδ hgood h1 ht
      omega
    · have h2c : 2 * c.length ≤ C.τ * c.length := Nat.mul_le_mul_right _ hτ
      omega

end Near

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem decTransferNL (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (D : PatD (RankR.ctxR T) Y w₀ X₁ a) {L M u M' R R' Pre : Wd m} {x : ℕ}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ x) (hxP : x ≤ Pre.length)
    (hnear : ∀ (Q : Wd m) b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ M' ++ Q) b v →
      b ≤ x → b + v.length ≤ Pre.length + Y.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v → x < b →
      b + v.length < (L ++ M ++ u ++ M').length → False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  letI := RankR.fbOrd m
  obtain ⟨h1, -, -⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransferN_word (RankR.ctxR_std T (by omega) (by omega))
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]) D
    (by rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; exact h1) H H' hl hl' hreg hpre hxP hnear
    hno

theorem oldWindowLN (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {A L₀ M R₀ : Wd m} (hAc : A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hL₀A : L₀ <+: A)
    (hZ : L₀ ++ M ++ R₀ ∈ S47.SCan (RankR.ctxR T) κ) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) (L₀ ++ M ++ R₀) P u S) {x δ : ℕ}
    (hδ : δ ≤ (V.rotate kr).length) (hPu : P.length + u.length ≤ x)
    (hxe : x + ((V.rotate kr).drop δ ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length ≤ L₀.length)
    (hZx : L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++ ((V.rotate kr).drop δ ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5) ++
      (L₀ ++ M ++ R₀).drop (x + ((V.rotate kr).drop δ ++
        GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length))
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
      b + v.length < x + ((V.rotate kr).drop δ ++
        GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length → False)
    (hnear : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → b ≤ x →
      b + v.length ≤ x + ((V.rotate kr).length - δ) + (V.rotate kr).length) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  generalize hZdef : L₀ ++ M ++ R₀ = Z at hl hmem HZ hZx hno hnear
  obtain ⟨HA, hfix⟩ := GapMid.canon_data T dec hT hodd hτ hn hAc
  obtain ⟨A₁, hA₁⟩ := hL₀A
  have D := Loc4.patD_rotV T hC hV hR
  generalize hYd : V.rotate kr = Y at hZx hno hnear hxe hδ D
  generalize hwd : GapMid.pw (a₀ ++ a₁) mm ++ a₀ = w₀ at hZx hno hxe D
  have hy := D.ypos
  have ht := D.t_le
  have hwy := D.w_le
  generalize hGdef : Y.drop δ ++ GapMid.Pat Y w₀ 5 = G at hZx hno hxe
  have hGl : G.length = Y.length - δ + (5 * Y.length + w₀.length) := by
    rw [← hGdef, length_tail]
  have hlZ0 := congrArg List.length hl.1
  simp only [List.length_append] at hlZ0
  have hZlen : x + G.length ≤ Z.length := by
    rw [← hZdef]; simp only [List.length_append]; omega
  obtain ⟨e, he⟩ : ∃ e, e = x + G.length := ⟨_, rfl⟩
  rw [← he] at hZx hno hZlen hxe
  have hxZ : (Z.take x).length = x := by rw [List.length_take]; omega
  have hQ : Z.take e = Z.take x ++ G := by
    conv_lhs => rw [hZx]
    rw [List.take_left' (by rw [List.length_append, hxZ, he])]
  have hZe : Z.take e = L₀.take e := by
    rw [← hZdef, List.append_assoc, List.take_append_of_le_length hxe]
  have hAe : A.take e = L₀.take e := by
    rw [← hA₁, List.take_append_of_le_length hxe]
  have eZQ : Z = Z.take e ++ Z.drop e := (List.take_append_drop e _).symm
  have eAQ : A = Z.take e ++ A.drop e := by
    rw [hZe, ← hAe, List.take_append_drop]
  have hPuQ : P ++ u <+: Z.take e :=
    List.prefix_of_prefix_length_le ⟨S, hl.1.symm⟩ (List.take_prefix e _)
      (by simp only [List.length_append, List.length_take]; omega)
  obtain ⟨M', hM'⟩ := hPuQ
  have eZ : Z = P ++ u ++ (M' ++ Z.drop e) := by
    conv_lhs => rw [eZQ, ← hM']
    simp only [List.append_assoc]
  have hA2 : Z.take e ++ A.drop e = P ++ u ++ (M' ++ A.drop e) := by
    rw [← hM']; simp only [List.append_assoc]
  have hSeq : S = M' ++ Z.drop e := by
    have h2 := hl.1.symm.trans eZ
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hSeq] at hl
  have hlt : P.length + u.length < (Z.take e).length := by
    simp only [List.length_take]; omega
  have hlQ : (RankR.ctxR T).LongOcc (5 * τ + 3)
      (Z.take e ++ Z.drop e) P u (M' ++ Z.drop e) := by
    rw [← eZQ]; exact hl
  obtain ⟨S', hS'⟩ := L519.longOcc_common_prefix (R' := A.drop e) hlQ hlt
  have hS'eq : S' = M' ++ A.drop e := by
    have h2 := hS'.1.symm.trans hA2
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hS'eq, hA2] at hS'
  have hreg : (Z.take x ++ Y.drop δ) ++ GapMid.Pat Y w₀ 5 = [] ++ P ++ u ++ M' := by
    rw [List.nil_append, hM', List.append_assoc, hGdef]; exact hQ.symm
  have hpre : ([] ++ P).length ≤ x := by rw [List.nil_append]; omega
  have hxP : x ≤ (Z.take x ++ Y.drop δ).length := by
    rw [List.length_append, hxZ]; omega
  have hlZ : (RankR.ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) P u
      (M' ++ Z.drop e) := by
    rw [← eZ]; exact hl
  have HZ' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) := by
    rw [List.nil_append, ← eZ]; exact HZ
  have HA' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ A.drop e)) := by
    rw [List.nil_append, ← hA2, ← eAQ]; exact HA
  have hPl : ([] ++ P ++ u ++ M').length = e := by
    rw [List.nil_append, hM', List.length_take]; omega
  have hno' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) b v →
      x < b → b + v.length < ([] ++ P ++ u ++ M').length → False := by
    intro b v hov hb hend
    rw [List.nil_append, ← eZ] at hov
    rw [hPl] at hend
    exact hno b v hov hb hend
  have hnear' : ∀ (Q : Wd m) b v, OccAt (RankR.ctxR T) (5 * τ + 3) ([] ++ P ++ u ++ M' ++ Q) b v →
      b ≤ x → b + v.length ≤ (Z.take x ++ Y.drop δ).length + Y.length := by
    intro Q b v hov hb
    have hWQ : [] ++ P ++ u ++ M' ++ Q = Z.take x ++ (Y.drop δ ++ GapMid.Pat Y w₀ 5) ++ Q := by
      rw [List.nil_append, hM', hQ, hGdef]
    have h1 := occ_left_tail hC D hδ hWQ hov (by rw [hxZ]; exact hb)
    rw [hxZ, RankR.ctxR_τ] at h1
    have ht' : τ * (a₀ ++ a₁).length ≤ w₀.length := by
      have := D.t_le; rwa [RankR.ctxR_τ] at this
    have hback : OccAt (RankR.ctxR T) (5 * τ + 3) (([] ++ P ++ u ++ M') ++ Z.drop e) b v :=
      Inert.occAt_back hov (by rw [hPl]; omega)
    have hZ2 : ([] ++ P ++ u ++ M') ++ Z.drop e = Z := by
      rw [List.nil_append, hM', List.take_append_drop]
    rw [hZ2] at hback
    have := hnear b v hback hb
    rw [List.length_append, hxZ, List.length_drop]
    omega
  have key := decTransferNL T hτ (by omega) D (L := []) HZ' HA' (by simpa using hlZ)
    (by simpa using hS') hreg hpre hxP hnear' hno'
  simp only [List.nil_append] at key
  rw [← eZ, ← hA2, ← eAQ, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end Tower

section Sides

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem left_sideN {Cw X S₀ Y w₀ X₁ A₀ : Wd m} {s₀ s₁ g₀ g₁ t₀ t₁ q₀ q₁ : ℕ}
    (hY : Y = w₀ ++ X₁) (hYpos : 0 < Y.length) (hA : A₀ <+: w₀) (hS : ¬ A₀ <:+: S₀)
    (e0 : S71d.seg Cw s₀ s₁ = S₀ ++ S71d.seg X g₀ g₁) (hg₁ : g₁ ≤ X.length)
    (hlt : t₀ < t₁ → s₀ ≤ t₀ ∧ t₁ ≤ s₁) (hq₀ : q₀ ≤ t₀) (hq₁ : t₁ ≤ q₁) (hC : t₁ ≤ Cw.length)
    (hl : ¬ LongIn T Cw q₀ q₁)
    (hold : ∀ x, g₀ ≤ x → x + (Pat Y w₀ 6).length ≤ g₁ →
      X = X.take x ++ Pat Y w₀ 6 ++ X.drop (x + (Pat Y w₀ 6).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → x < b →
        b + v.length < x + (Pat Y w₀ 6).length → False) → False)
    (holdS : ∀ δ, 0 < δ → δ < A₀.length → g₀ + (Y.drop δ ++ Pat Y w₀ 5).length ≤ g₁ →
      X = X.take g₀ ++ (Y.drop δ ++ Pat Y w₀ 5) ++ X.drop (g₀ + (Y.drop δ ++ Pat Y w₀ 5).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → g₀ < b →
        b + v.length < g₀ + (Y.drop δ ++ Pat Y w₀ 5).length → False) → False) :
    ¬ Pat Y w₀ 6 <:+: S71d.seg Cw t₀ t₁ := by
  intro hpat
  have hP6 : (Pat Y w₀ 6).length = 6 * Y.length + w₀.length := GapMid.length_pat Y w₀ 6
  have hYw : Y.length = w₀.length + X₁.length := by rw [hY, List.length_append]
  have hAw : A₀.length ≤ w₀.length := hA.length_le
  have hTl : ∀ δ, (Y.drop δ ++ Pat Y w₀ 5).length = Y.length - δ + (5 * Y.length + w₀.length) :=
    fun δ => length_tail Y w₀ δ
  obtain ⟨y, hy0, hy1, hCy⟩ := GapMid.pat_window (w := []) (Y := Pat Y w₀ 6)
    (by omega) hC (by rw [List.append_nil]; exact hpat)
  obtain ⟨hs0, hs1⟩ := hlt (by omega)
  have hCl : y + (Pat Y w₀ 6).length ≤ Cw.length := by omega
  have e0' : S71d.seg Cw s₀ (min s₁ Cw.length) = S₀ ++ S71d.seg X g₀ g₁ := by
    rw [L718.seg_min_len]; exact e0
  obtain ⟨h1, h2⟩ := GapMid.seg_split Cw S₀ (S71d.seg X g₀ g₁)
    (show s₀ ≤ min s₁ Cw.length by omega) (Nat.min_le_right _ _) e0'
  have hOl : (S71d.seg X g₀ g₁).length = g₁ - g₀ := S71d.length_seg X hg₁
  have hsl : (S71d.seg Cw s₀ (min s₁ Cw.length)).length = min s₁ Cw.length - s₀ :=
    S71d.length_seg Cw (Nat.min_le_right _ _)
  rw [e0', List.length_append, hOl] at hsl
  have eP : Pat Y w₀ 6 = Y ++ Pat Y w₀ 5 := by simp only [Pat, pw_succ, List.append_assoc]
  have hty : (Cw.take y).length = y := by rw [List.length_take]; omega
  by_cases hc : y + A₀.length ≤ s₀ + S₀.length
  · apply hS
    obtain ⟨tA, htA⟩ := hA
    have hA0 : S71d.seg Cw y (y + A₀.length) = A₀ := by
      refine S71d.seg_eq (P := Cw.take y)
        (Q := tA ++ X₁ ++ Pat Y w₀ 5 ++ Cw.drop (y + (Pat Y w₀ 6).length)) ?_ hty.symm
        (by rw [hty])
      refine hCy.trans ?_
      rw [eP, hY, ← htA]; simp only [List.append_assoc]
    rw [← h1, ← hA0]
    exact S71d.seg_sub Cw (by omega) (by omega)
  by_cases hc2 : s₀ + S₀.length ≤ y
  · have hg01 : g₀ ≤ g₁ := by omega
    have heq : S71d.seg Cw (s₀ + S₀.length) (min s₁ Cw.length) =
        S71d.seg X g₀ (g₀ + (min s₁ Cw.length - (s₀ + S₀.length))) := by
      rw [h2, show g₀ + (min s₁ Cw.length - (s₀ + S₀.length)) = g₁ by omega]
    have hG6 : S71d.seg Cw y (y + (Pat Y w₀ 6).length) = Pat Y w₀ 6 :=
      S71d.seg_eq hCy hty.symm (by rw [hty])
    have hal := L718.seg_aligned (Nat.min_le_right _ _) (by omega) (by omega) heq
      (i := y) (ℓ := (Pat Y w₀ 6).length) (by omega) (by omega)
    generalize hx : g₀ + (y - (s₀ + S₀.length)) = x at hal
    have hxl : x + (Pat Y w₀ 6).length ≤ g₁ := by omega
    refine hold x (by omega) hxl (L718.eq_of_seg (by rw [← hal, hG6]) (by omega)) ?_
    exact L718.noLong_transfer T hal (by omega) (by omega) (by omega) (by omega) hl
  ·
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = s₀ + S₀.length - y := ⟨_, rfl⟩
    have hδY : δ ≤ Y.length := by omega
    have hg01 : g₀ ≤ g₁ := by have := hTl δ; omega
    have heq : S71d.seg Cw (s₀ + S₀.length) (min s₁ Cw.length) =
        S71d.seg X g₀ (g₀ + (min s₁ Cw.length - (s₀ + S₀.length))) := by
      rw [h2, show g₀ + (min s₁ Cw.length - (s₀ + S₀.length)) = g₁ by omega]
    have hGt : S71d.seg Cw (s₀ + S₀.length) (s₀ + S₀.length + (Y.drop δ ++ Pat Y w₀ 5).length) =
        Y.drop δ ++ Pat Y w₀ 5 := by
      refine S71d.seg_eq (P := Cw.take y ++ Y.take δ)
        (Q := Cw.drop (y + (Pat Y w₀ 6).length)) ?_
        (by simp only [List.length_append, List.length_take, List.length_drop]; omega) (by
          simp only [List.length_append, List.length_take, List.length_drop, GapMid.length_pat]; omega)
      refine hCy.trans ?_
      rw [eP]
      simp only [List.append_assoc]
      rw [← List.append_assoc (Y.take δ) (Y.drop δ), List.take_append_drop]
    have hal := L718.seg_aligned (Nat.min_le_right _ _) (by omega) (by omega) heq
      (i := s₀ + S₀.length) (ℓ := (Y.drop δ ++ Pat Y w₀ 5).length) le_rfl
      (by have := hTl δ; omega)
    rw [Nat.sub_self, Nat.add_zero] at hal
    have hl5 := hTl δ
    refine holdS δ (by omega) (by omega) (by omega)
      (L718.eq_of_seg (by rw [← hal, hGt]) (by omega)) ?_
    exact L718.noLong_transfer T hal (by omega) (by omega) (by omega) (by omega) hl

end Sides

end Align

end BurnsideOdd
