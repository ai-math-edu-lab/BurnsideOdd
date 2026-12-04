import BurnsideOdd.RunClsH
import BurnsideOdd.RunClsF

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Loc4H

open RankCtx Ind S71 S71b S71c L510 GapMid L718

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem patD1_rotV (hC : (RankR.ctxR T).Axioms) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : GapMid.NonRoot T V) (hR : GapMid.R78Data T V a₀ a₁ X₁ kr mm) (hm : τ + 1 ≤ mm) :
    PatD1 (RankR.ctxR T) (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) X₁ (a₀ ++ a₁) where
  base := Loc4.patD_rotV T hC hV hR
  pow1 := GapMid.pw_infix_of_le _ hm a₀

theorem patD1_inv (hC : (RankR.ctxR T).Axioms) {Y w₀ X₁ a : Wd m}
    (D : PatD1 (RankR.ctxR T) Y w₀ X₁ a) :
    PatD1 (RankR.ctxR T) (winv (RankR.ctxR T).inv (X₁ ++ w₀)) (winv (RankR.ctxR T).inv w₀)
      (winv (RankR.ctxR T).inv X₁) (winv (RankR.ctxR T).inv a) where
  base := Loc4.patD_inv T hC D.base
  pow1 := by
    rw [← winv_pow]
    exact Loc4.winv_inf _ D.pow1

theorem decTransfer4L (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (D : PatD1 (RankR.ctxR T) Y w₀ X₁ a) {L M u M' R R' Pre : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 4 = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v →
      Pre.length < b → b + v.length < (L ++ M ++ u ++ M').length → False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  letI := RankR.fbOrd m
  obtain ⟨h1, -, -⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransfer4_word (RankR.ctxR_std T (by omega) (by omega))
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]) (by rw [RankR.ctxR_τ]; omega) D
    (by rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; exact h1) H H' hl hl' hreg hpre hno

theorem decTransfer4R (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (Di : PatD1 (RankR.ctxR T) Y w₀ X₁ a) {L L' M u R Suf₀ : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L' ++ M ++ u ++ R) (L' ++ M) u R)
    (hreg : winv (RankR.ctxR T).inv (GapMid.Pat Y w₀ 4) ++ Suf₀ = M ++ u ++ R)
    (hsuf : R.length ≤ Suf₀.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) b v → L.length < b →
      b + v.length < L.length + (4 * Y.length + w₀.length) → False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ R)) (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L' ++ M ++ u ++ R)) (L' ++ M ++ u ++ R)) := by
  letI := RankR.fbOrd m
  obtain ⟨h1, -, -⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransfer4R_word (RankR.ctxR_std T (by omega) (by omega))
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]) (by rw [RankR.ctxR_τ]; omega) Di
    (by rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; exact h1) (RankR.ctxR_can_winv T)
    (RankR.ctxR_tri_winv T) (by rw [RankR.ctxR_n]; omega) H H' hl hl' hreg hsuf hno

end Tower

section Old

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem oldWindowL4s (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {A L₀ M R₀ : Wd m} (hAc : A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hL₀A : L₀ <+: A)
    (hZ : L₀ ++ M ++ R₀ ∈ S47.SCan (RankR.ctxR T) κ) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) (hm : τ + 1 ≤ mm) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) (L₀ ++ M ++ R₀) P u S) {x : ℕ}
    (hPu : P.length + u.length ≤ x)
    (hxe : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length ≤ L₀.length)
    (hZx : L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 ++
      (L₀ ++ M ++ R₀).drop (x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length))
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
      b + v.length < x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length →
      False) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have heA : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length ≤
      L₀.length := hxe
  generalize hZdef : L₀ ++ M ++ R₀ = Z at hl hmem HZ hZx hno
  obtain ⟨HA, hfix⟩ := GapMid.canon_data T dec hT hodd hτ hn hAc
  obtain ⟨A₁, hA₁⟩ := hL₀A
  have D := patD1_rotV T hC hV hR hm
  generalize hGdef : GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 = G
    at hZx hno heA
  have hlZ0 := congrArg List.length hl.1
  simp only [List.length_append] at hlZ0
  have hZlen : x + G.length ≤ Z.length := by
    rw [← hZdef]; simp only [List.length_append]; omega
  obtain ⟨e, he⟩ : ∃ e, e = x + G.length := ⟨_, rfl⟩
  rw [← he] at hZx hno heA hZlen
  have hxZ : (Z.take x).length = x := by rw [List.length_take]; omega
  have hQ : Z.take e = Z.take x ++ G := by
    conv_lhs => rw [hZx]
    rw [List.take_left' (by rw [List.length_append, hxZ, he])]
  have hZe : Z.take e = L₀.take e := by
    rw [← hZdef, List.append_assoc, List.take_append_of_le_length heA]
  have hAe : A.take e = L₀.take e := by
    rw [← hA₁, List.take_append_of_le_length heA]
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
    have hG0 : 0 < G.length := by
      rw [← hGdef, GapMid.length_pat]; have := D.base.ypos; omega
    simp only [List.length_take]; omega
  have hlQ : (RankR.ctxR T).LongOcc (5 * τ + 3)
      (Z.take e ++ Z.drop e) P u (M' ++ Z.drop e) := by
    rw [← eZQ]; exact hl
  obtain ⟨S', hS'⟩ := L519.longOcc_common_prefix (R' := A.drop e) hlQ hlt
  have hS'eq : S' = M' ++ A.drop e := by
    have h2 := hS'.1.symm.trans hA2
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hS'eq, hA2] at hS'
  have hreg : Z.take x ++ GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 =
      [] ++ P ++ u ++ M' := by
    rw [List.nil_append, hM', hGdef]; exact hQ.symm
  have hpre : ([] ++ P).length ≤ (Z.take x).length := by
    rw [List.nil_append, hxZ]; omega
  have HZ' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) := by
    rw [List.nil_append, ← eZ]; exact HZ
  have HA' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ A.drop e)) := by
    rw [List.nil_append, ← hA2, ← eAQ]; exact HA
  have hPl : ([] ++ P ++ u ++ M').length = e := by
    rw [List.nil_append, hM', List.length_take]; omega
  have hno' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) b v →
      (Z.take x).length < b → b + v.length < ([] ++ P ++ u ++ M').length → False := by
    intro b v hov hb hend
    rw [List.nil_append, ← eZ] at hov
    rw [hxZ] at hb
    rw [hPl] at hend
    exact hno b v hov hb hend
  have hlZ : (RankR.ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) P u
      (M' ++ Z.drop e) := by
    rw [← eZ]; exact hl
  have key := decTransfer4L T hτ (by omega) D (L := []) HZ' HA' (by simpa using hlZ)
    (by simpa using hS') hreg hpre hno'
  simp only [List.nil_append] at key
  rw [← eZ, ← hA2, ← eAQ, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

theorem oldWindowR4s (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {B L₀ Mm R₀ : Wd m} (hBc : B ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hR₀B : R₀ <:+ B)
    (hZ : L₀ ++ Mm ++ R₀ ∈ S47.SCan (RankR.ctxR T) κ) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) (hm : τ + 1 ≤ mm) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) (L₀ ++ Mm ++ R₀) P u S) {x : ℕ}
    (hd : (L₀ ++ Mm).length ≤ x) (hxP : x < P.length)
    (hxe : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length ≤
      P.length + u.length)
    (hZx : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take x ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 ++
      (L₀ ++ Mm ++ R₀).drop (x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length))
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ Mm ++ R₀) b v → x < b →
      b + v.length < x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length →
      False) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have hd' := hd
  generalize hZdef : L₀ ++ Mm ++ R₀ = Z at hl hmem HZ hZx hno
  obtain ⟨HB, hfix⟩ := GapMid.canon_data T dec hT hodd hτ hn hBc
  obtain ⟨B₀, hB₀⟩ := hR₀B
  have D := patD1_rotV T hC hV hR hm
  have Di := patD1_inv T hC D
  have hGinv : winv (RankR.ctxR T).inv (GapMid.Pat (winv (RankR.ctxR T).inv
      (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))) (winv (RankR.ctxR T).inv
      (GapMid.pw (a₀ ++ a₁) mm ++ a₀)) 4) =
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 := by
    rw [Loc4.winv_pat _ hC.inv_inv, ← D.base.eq]
  generalize hGdef : GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 = G
    at hZx hno hGinv hxe
  have hGl : G.length = 4 * (V.rotate kr).length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length := by
    rw [← hGdef, GapMid.length_pat]
  have hlZ := congrArg List.length hl.1
  simp only [List.length_append] at hlZ
  have hxZ : (Z.take x).length = x := by
    rw [List.length_take]; omega
  have hPZ : P <+: Z := ⟨u ++ S, by rw [hl.1]; simp only [List.append_assoc]⟩
  have hxP' : Z.take x <+: P :=
    List.prefix_of_prefix_length_le (List.take_prefix x _) hPZ (by rw [hxZ]; omega)
  obtain ⟨M, hM⟩ := hxP'
  have eZ : Z = Z.take x ++ M ++ u ++ S := by rw [hM]; exact hl.1
  have hG : Z.drop x = M ++ u ++ S := by
    have h2 : Z.take x ++ Z.drop x =
        Z.take x ++ (M ++ u ++ S) := by
      rw [List.take_append_drop]
      conv_lhs => rw [eZ]
      simp only [List.append_assoc]
    exact List.append_cancel_left h2
  have hreg0 : G ++ Z.drop (x + G.length) = M ++ u ++ S := by
    rw [← hG]
    conv_rhs => rw [hZx]
    rw [List.append_assoc, List.drop_left' hxZ]
  have hreg : winv (RankR.ctxR T).inv (GapMid.Pat (winv (RankR.ctxR T).inv
      (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))) (winv (RankR.ctxR T).inv
      (GapMid.pw (a₀ ++ a₁) mm ++ a₀)) 4) ++ Z.drop (x + G.length) = M ++ u ++ S := by
    rw [hGinv]; exact hreg0
  have hsuf : S.length ≤ (Z.drop (x + G.length)).length := by
    rw [List.length_drop]; omega
  have hZd : Z.drop x = R₀.drop (x - (L₀ ++ Mm).length) := by
    rw [← hZdef]
    obtain ⟨d, hdx⟩ : ∃ d, x = (L₀ ++ Mm).length + d := ⟨x - (L₀ ++ Mm).length, by omega⟩
    rw [hdx, List.drop_append, Nat.add_sub_cancel_left]
    simp
  have eB : B = (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S := by
    rw [← hB₀]
    conv_lhs => rw [← List.take_append_drop (x - (L₀ ++ Mm).length) R₀, ← hZd, hG]
    simp only [List.append_assoc]
  have hlZ' : (RankR.ctxR T).LongOcc (5 * τ + 3)
      (Z.take x ++ (M ++ u ++ S)) P u S := by
    rw [← hG, List.take_append_drop]; exact hl
  have hlt : (Z.take x).length < P.length := by rw [hxZ]; omega
  obtain ⟨P', hP', hPl⟩ := L510.longOcc_common_suffix
    (L' := B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) hC hlZ' hlt
  have hPM := congrArg List.length hM
  simp only [List.length_append, hxZ] at hPM
  rw [hxZ] at hPl
  have hP'eq : P' = (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M := by
    have h1 := hP'.prefix_eq
    have hlen : P'.length = ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M).length := by
      rw [List.length_append]; omega
    rw [hlen, show (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ (M ++ u ++ S) =
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M) ++ (u ++ S) by simp only [List.append_assoc],
      List.take_left' rfl] at h1
    exact h1.symm
  rw [hP'eq, show (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ (M ++ u ++ S) =
    (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S by simp only [List.append_assoc],
    ← eB] at hP'
  have HZ' : (RankR.ctxR T).WordHyp (5 * τ + 3) (Z.take x ++ M ++ u ++ S) := by
    rw [← eZ]; exact HZ
  have HB' : (RankR.ctxR T).WordHyp (5 * τ + 3)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S) := by
    rw [← eB]; exact HB
  have hlZ2 : (RankR.ctxR T).LongOcc (5 * τ + 3) (Z.take x ++ M ++ u ++ S)
      (Z.take x ++ M) u S := by
    rw [← eZ, hM]; exact hl
  have hlB2 : (RankR.ctxR T).LongOcc (5 * τ + 3)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M) u S := by
    rw [← eB]; exact hP'
  have hYi : (winv (RankR.ctxR T).inv (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))).length =
      (V.rotate kr).length := by
    rw [winv_length, D.base.eq]; simp only [List.length_append]; omega
  have hno' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (Z.take x ++ M ++ u ++ S) b v →
      (Z.take x).length < b → b + v.length < (Z.take x).length +
        (4 * (winv (RankR.ctxR T).inv (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))).length +
          (winv (RankR.ctxR T).inv (GapMid.pw (a₀ ++ a₁) mm ++ a₀)).length) → False := by
    intro b v hov hb hend
    rw [← eZ] at hov
    rw [hxZ] at hb hend
    rw [hYi, winv_length] at hend
    exact hno b v hov hb (by rw [hGl]; exact hend)
  have key := decTransfer4R T hτ (by omega) Di HZ' HB' hlZ2 hlB2 hreg hsuf hno'
  rw [← eZ, hM, ← eB, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end Old

end Loc4H

end BurnsideOdd
