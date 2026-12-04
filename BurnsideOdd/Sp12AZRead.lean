import BurnsideOdd.Sp12AZCross

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P Sp12W

section Window

variable {m n r : ℕ}

def LeftReadA (d : Sp12P.Window m n r) : Prop :=
  ∃ D tail, d.A = d.l₀ ++ D ++ tail ∧ S47.Short (ctxR d.T) 12 D ∧
    ¬ ReadsInto (ctxR d.T) (d.l₀ ++ D) tail

theorem leftReadA_of_24 {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q p : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (lgx : 13 * a.length ≤ x.length)
    (loss : P = d.l₀ ++ p) (sp : S47.Short (ctxR d.T) 24 p) : LeftReadA d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := d.fw.1.1.2.2.1
  have hA₀ : d.A = d.l₀ ++ [] ++ (p ++ x ++ (t ++ restA)) := by
    rw [← hrestA, eA, loss]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [loss] at hmax
  have nr := Sp12Q.noread_pre ax rfl (rest := t ++ restA) sp ⟨Q ++ y, by rw [hw, List.append_assoc]⟩
    hmax ha hfw lgx
  rw [← List.append_nil d.l₀] at nr
  exact ⟨[], _, hA₀, S47.short_nil ax (by decide), nr⟩

theorem leftReadA_of_K {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q E₁ K₁ D₁ : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (lgx : 13 * a.length ≤ x.length)
    (loss : P = d.l₀ ++ E₁ ++ K₁ ++ D₁) (sE : S47.Short (ctxR d.T) 12 E₁)
    (sD : S47.Short (ctxR d.T) 12 D₁) (hK : FracPower (winv (ctxR d.T).inv a) K₁)
    (hKl : K₁.length < 24 * a.length) : LeftReadA d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have hred : ∀ b ∈ (ctxR d.T).Root, L515.PwRed (ctxR d.T).inv b :=
    fun b hb => L515.PwRed.of_cycRed (RankR.ctxR_root_red d.T (by omega) (by omega) hb)
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := d.fw.1.1.2.2.1
  have hA₀ : d.A = d.l₀ ++ E₁ ++ (K₁ ++ (D₁ ++ (x ++ (t ++ restA)))) := by
    rw [← hrestA, eA, loss]; simp only [List.append_assoc]
  have hmax' : (ctxR d.T).MaxOcc ((d.l₀ ++ E₁) ++ (K₁ ++ D₁)) w S := by
    rw [loss] at hmax; simpa only [List.append_assoc] using hmax
  have nr := noread_K ax rfl hred (rest := t ++ restA) sD hmax' ha hfw
    ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ lgx hK hKl
  exact ⟨E₁, _, hA₀, sE, nr⟩

theorem leftReadA_of_shape {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (lgx : 13 * a.length ≤ x.length)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) : LeftReadA d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have side (p : Wd m) (D₂ D₃ : Wd m) (tri : (ctxR d.T).Tri p D₂ D₃) : S47.Short (ctxR d.T) 12 p :=
    FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
      (Or.inr ⟨p, ⟨p, D₂, D₃, tri, Or.inl rfl⟩, List.infix_refl _⟩)
  have hfw : FracPower a w := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hfw, -⟩ := seam; exact hfw
  rcases left24_or_K ax sh with ⟨p, hP, sp⟩ | -
  · exact leftReadA_of_24 hn seam lgx hP sp
  rcases sh with hA | hB3 | hB4
  · rcases hA with ⟨hL, -⟩ | ⟨D₁, D₂, E₁, E₂, T2, -⟩ | ⟨p, hP, hM, hW2, hR, hW4, -, -, hwl, hpt⟩
    · exact leftReadA_of_24 hn seam lgx (p := []) (by rw [hL, List.append_nil]) (S47.short_nil ax (by decide))
    · exact leftReadA_of_24 hn seam lgx T2.hL (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side D₁ D₂ W₁ T2.triD))
    · rcases hpt with ⟨D₂, D₃, t', E₁, E₂, triD, -, -, -⟩ |
        ⟨hQ1, e', D₁, D₂, D₃, E₁, E₂, triD, triE, hpe, he' | ⟨K, s, hK, hs, hsS, hsl, -⟩⟩
      · exact leftReadA_of_24 hn seam lgx hP (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side p D₂ D₃ triD))
      · have se : S47.Short (ctxR d.T) 12 e' :=
          FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
            (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
        exact leftReadA_of_24 hn seam lgx hP (by rw [hpe]; exact se.append (side D₁ D₂ D₃ triD))
      · rcases List.append_eq_append_iff.mp hK with ⟨a', hE, -⟩ | ⟨c', he', hKc⟩
        · have se : S47.Short (ctxR d.T) 12 e' :=
            FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
              (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, ⟨[], a', by rw [hE]; simp⟩⟩)
          exact leftReadA_of_24 hn seam lgx hP (by rw [hpe]; exact se.append (side D₁ D₂ D₃ triD))
        · have e3 : s ++ S = (winv (ctxR d.T).inv K ++ E₂ ++ W₄) ++ S := by
            rw [hsS, hR]; simp only [List.append_assoc]
          have hs' := List.append_cancel_right e3
          have Kw : winv (ctxR d.T).inv K <:+: w :=
            (show winv (ctxR d.T).inv K <+: s from ⟨E₂ ++ W₄, by rw [hs']; simp only [List.append_assoc]⟩).isInfix.trans
              hs.isInfix
          have fK : FracPower (winv (ctxR d.T).inv a) K := by
            have := fracPower_winv (ctxR d.T).inv (S47.frac_sub hfw Kw)
            rwa [winv_winv ax.inv_inv] at this
          have fK₁ : FracPower (winv (ctxR d.T).inv a) c' :=
            S47.frac_sub fK (by rw [hKc]; exact (List.prefix_append _ _).isInfix)
          have lK : c'.length ≤ s.length := by
            have l1 := congrArg List.length hs'
            have l2 := congrArg List.length hKc
            simp only [List.length_append, winv_length] at l1 l2
            omega
          rw [Nat.add_mul, ctxR_τ] at hwl
          rw [ctxR_τ] at hsl
          have sE : S47.Short (ctxR d.T) 12 E₁ := side E₁ E₂ W₃ triE
          exact leftReadA_of_K hn seam lgx (E₁ := E₁) (K₁ := c') (D₁ := D₁)
            (by rw [hP, hpe, he']; simp only [List.append_assoc]) sE (side D₁ D₂ D₃ triD) fK₁ (by omega)
  · obtain ⟨p, D₂, D₃, t', E₁, E₂, hP, -, -, -, -, -, triD, -⟩ := hB3
    exact leftReadA_of_24 hn seam lgx hP (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side p D₂ D₃ triD))
  · obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP, -, -, -, -, -, -, triD, triE, hp, he'⟩ := hB4
    have se : S47.Short (ctxR d.T) 12 e' :=
      FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
    exact leftReadA_of_24 hn seam lgx hP (by rw [hp]; exact se.append (side D₁ D₂ D₃ triD))

end Window

end BurnsideOdd.Sp12AZ
