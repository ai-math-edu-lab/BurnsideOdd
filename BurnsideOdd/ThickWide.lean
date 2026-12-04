import BurnsideOdd.CoreWideE

namespace BurnsideOdd.ThickWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

variable (dec : Wd m → Wd m → Dec10 m)

theorem oldL4D (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {A Z L₀ M R₀ : Wd m} (hZe : Z = L₀ ++ M ++ R₀)
    (hAc : A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hL₀A : L₀ <+: A)
    (hZ : Z ∈ S47.SCan (RankR.ctxR T) κ) {Y w₀ X₁ a : Wd m}
    (D : Loc4H.PatD1 (RankR.ctxR T) Y w₀ X₁ a) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) Z P u S) {x : ℕ}
    (hPu : P.length + u.length ≤ x)
    (hxe : x + (Pat Y w₀ 4).length ≤ L₀.length)
    (hZx : Z = Z.take x ++ Pat Y w₀ 4 ++ Z.drop (x + (Pat Y w₀ 4).length))
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) Z b v → x < b →
      b + v.length < x + (Pat Y w₀ 4).length → False) : False := by
  subst hZe
  obtain ⟨hl, hmem⟩ := hTu
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have heA : x + (Pat Y w₀ 4).length ≤ L₀.length := hxe
  generalize hZdef : L₀ ++ M ++ R₀ = Z at hl hmem HZ hZx hno
  obtain ⟨HA, hfix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn hAc
  obtain ⟨A₁, hA₁⟩ := hL₀A
  generalize hGdef : Pat Y w₀ 4 = G at hZx hno heA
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
  have hreg : Z.take x ++ Pat Y w₀ 4 = [] ++ P ++ u ++ M' := by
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
  have key := Loc4H.decTransfer4L T hτ (by omega) D (L := []) HZ' HA' (by simpa using hlZ)
    (by simpa using hS') hreg hpre hno'
  simp only [List.nil_append] at key
  rw [← eZ, ← hA2, ← eAQ, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end Tower

end BurnsideOdd.ThickWide
