import BurnsideOdd.Tau10.UnpreparedAndEmpty_row

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E WindowBranches

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem long_common_sides {a : Layout w} (floor : 377 ≤ n) (h : PrepInput a.cuts a.ops)
    {d₁ d₃ e₁ e₂ K₁ rem : Wd m}
    (parent : h.P = a.cuts.left ++ (e₁ ++ K₁) ++ d₁)
    (right : rem ++ h.S = FreeGroup.invRev (K₁ ++ d₃) ++ e₂ ++ a.cuts.right)
    (suffix : rem <:+ h.u)
    (bound : rem.length + n*h.a.length < h.u.length + 10*h.a.length)
    :
    a.cuts.left ++ e₁ ++ K₁ ++ d₁ <+: a.ops.A ∧
    FreeGroup.invRev a.cuts.right ++ FreeGroup.invRev e₂ ++ K₁ ++ d₃ <+: FreeGroup.invRev a.ops.B := by
  obtain ⟨_,_,_,_,_,A,B,_,_,lEq,rEq,_,_,root,frac,_,word,short,_,lx,_,_⟩ := h.seam
  have sub : h.core <:+: h.u := ⟨h.x,h.y,word.symm⟩
  have cost := short h.a root h.core (List.infix_refl _) (S47.frac_sub frac sub)
  have length := congrArg List.length word
  simp only [List.length_append] at length
  have endFit : rem.length ≤ h.y.length := by
    have cost' : (h.core.length : ℚ) < 40*h.a.length := by exact_mod_cast cost
    have b' : (rem.length : ℚ) + n*h.a.length < h.u.length+10*(h.a.length : ℚ) := by exact_mod_cast bound
    have lens : (h.u.length : ℚ) = h.x.length + h.core.length + h.y.length := by exact_mod_cast length
    have ns : (377 : ℚ) ≤ n := by exact_mod_cast floor
    have hh : (rem.length : ℚ) ≤ h.y.length := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ns) (Nat.cast_nonneg (α:=ℚ) h.a.length)]
    exact_mod_cast hh
  have ysub : h.y <:+ h.u := ⟨h.x ++ h.core,word.symm⟩
  obtain ⟨z,hz⟩ := List.suffix_of_suffix_length_le suffix ysub endFit
  constructor
  · apply List.IsPrefix.trans _ A
    rw [lEq,parent]
    exact ⟨h.x ++ h.t,by simp only [List.append_assoc]⟩
  · obtain ⟨ext,hB⟩ := B
    have spelling : FreeGroup.invRev a.ops.B =
        (FreeGroup.invRev a.cuts.right ++ FreeGroup.invRev e₂ ++ K₁ ++ d₃) ++
          (FreeGroup.invRev z ++ FreeGroup.invRev h.z ++ FreeGroup.invRev ext) := by
      have ee := congrArg FreeGroup.invRev right
      simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] at ee
      rw [←hB,rEq,←hz]
      simp only [FreeGroup.invRev_append,List.append_assoc]
      simpa only [List.append_assoc] using congrArg
        (fun v => v ++ FreeGroup.invRev z ++ FreeGroup.invRev h.z ++ FreeGroup.invRev ext) ee
    exact ⟨_,spelling.symm⟩

theorem long_common {a : Layout w} (floor : 377 ≤ n) (h : PrepInput a.cuts a.ops)
    {d₁ d₃ e₁ e₂ K₁ rem : Wd m}
    (parent : h.P = a.cuts.left ++ (e₁ ++ K₁) ++ d₁)
    (right : rem ++ h.S = FreeGroup.invRev (K₁ ++ d₃) ++ e₂ ++ a.cuts.right)
    (suffix : rem <:+ h.u)
    (bound : rem.length + n*h.a.length < h.u.length + 10*h.a.length)
    :
    a.cuts.left ++ e₁ ++ K₁ <+: a.ops.A ∧
    FreeGroup.invRev a.cuts.right ++ FreeGroup.invRev e₂ ++ K₁ <+: FreeGroup.invRev a.ops.B := by
  have ⟨l,r⟩ := long_common_sides floor h parent right suffix bound
  exact ⟨(List.prefix_append _ _).trans l,(List.prefix_append _ _).trans r⟩

theorem translated_grid {q c v : ℕ} (inside : q ≤ c) (positive : 0 < v) :
    let h := (c-q)%v
    let z := fun i => q+h+i*v
    ((Finset.range 10).filter (fun i => z i+v ≤ q+10*v)) =
      Finset.range (if h=0 then 10 else 9) ∧
    ∀ i, ¬ (z i < c ∧ c < z i+v) := by
  dsimp only
  let h := (c-q)%v
  have small := Nat.mod_lt (c-q) positive
  change h < v at small
  constructor
  · ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    change (i < 10 ∧ q+h+i*v+v ≤ q+10*v) ↔ i < (if h=0 then 10 else 9)
    by_cases low : i < 9
    · have bd := Nat.mul_le_mul_right v (show i+2 ≤ 10 by omega)
      rw [Nat.add_mul] at bd
      split <;> omega
    by_cases last : i = 9
    · subst i
      split <;> omega
    split <;> omega
  · intro i ⟨lo,hi⟩
    have cut := Nat.mod_add_div (c-q) v
    rw [Nat.mul_comm v] at cut
    by_cases bef : i < (c-q)/v
    · have bd := Nat.mul_le_mul_right v (show i+1 ≤ (c-q)/v by omega)
      rw [Nat.add_mul,Nat.one_mul] at bd
      omega
    · have bd := Nat.mul_le_mul_right v (show (c-q)/v ≤ i by omega)
      omega

end

end BurnsideOdd.TenRows.UnpreparedAndEmpty
