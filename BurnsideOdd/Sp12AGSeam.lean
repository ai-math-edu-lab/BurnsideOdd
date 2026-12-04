import BurnsideOdd.Sp12AGArm

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AG

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P
  Sp12W

section Words

variable {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)}

theorem tail_short (ax : (ctxR T).Axioms) {X P' u' S' a : Wd m} {f qq e : ℕ}
    (ha : a ∈ (ctxR T).Root) (fq : f < qq) (qe : qq ≤ e) (eX : e ≤ X.length)
    (hW : FracPower a (seg X f e))
    (occ : (ctxR T).LongOcc 63 X P' u' S') (after : qq ≤ P'.length)
    (gap : S47.Short (ctxR T) 12 (seg X qq P'.length)) :
    e - qq < 25 * a.length := by
  obtain ⟨hX, hmax, a', ha', fu, big⟩ := occ
  have hal := (ax.root_primitive a ha).length_pos
  have hal' := (ax.root_primitive a' ha').length_pos
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have g1 : min e P'.length - qq < 12 * a.length := by
    have sub : seg X qq (min e P'.length) <:+: seg X qq P'.length :=
      S71d.seg_sub X le_rfl (Nat.min_le_right _ _)
    have fr : FracPower a (seg X qq (min e P'.length)) :=
      S47.frac_sub hW (S71d.seg_sub X fq.le (Nat.min_le_left _ _))
    have := gap a ha _ sub fr
    rwa [GapMid.length_seg X (by omega) (by omega)] at this
  by_cases eg : e ≤ P'.length
  · rw [min_eq_left eg] at g1; omega
  rw [min_eq_right (by omega)] at g1
  have g0 : 1 ≤ P'.length := by omega
  have eP : seg X 0 P'.length = P' := by
    have := GapMid.seg_eq (C := X) (U := []) (M := P') (W := u' ++ S') (by rw [hX]; simp)
    simpa using this
  have eu : seg X P'.length (P'.length + u'.length) = u' := GapMid.seg_eq hX
  have sP := GapMid.seg_append X (show 0 ≤ P'.length - 1 by omega)
    (show P'.length - 1 ≤ P'.length by omega) (show P'.length ≤ X.length by omega)
  rw [eP] at sP
  have q0ne : seg X (P'.length - 1) P'.length ≠ [] := by
    intro h0
    have := GapMid.length_seg X (show P'.length - 1 ≤ P'.length by omega) (show P'.length ≤ X.length by omega)
    rw [h0] at this; simp at this; omega
  let h := min e (P'.length + u'.length)
  have su := GapMid.seg_append X (show P'.length ≤ h by omega) (show h ≤ P'.length + u'.length by omega)
    (show P'.length + u'.length ≤ X.length by omega)
  rw [eu] at su
  have hmax' : (ctxR T).MaxOcc (seg X 0 (P'.length - 1) ++ seg X (P'.length - 1) P'.length)
      (seg X P'.length h ++ seg X h (P'.length + u'.length)) S' := by
    rw [sP, su]; exact hmax
  have fu' : FracPower a' (seg X P'.length h ++ seg X h (P'.length + u'.length)) := by
    rw [su]; exact fu
  have fq' : FracPower a (seg X (P'.length - 1) P'.length ++ seg X P'.length h) := by
    rw [GapMid.seg_append X (show P'.length - 1 ≤ P'.length by omega) (show P'.length ≤ h by omega)
      (show h ≤ X.length by omega)]
    exact S47.frac_sub hW (S71d.seg_sub X (by omega) (by omega))
  have key := (ax.overlap_lt_left hmax' q0ne ha' fu' ha fq').2
  rw [ctxR_τ, GapMid.length_seg X (show P'.length ≤ h by omega) (show h ≤ X.length by omega)] at key
  have m1 := Nat.mul_le_mul_left (12+1) (Nat.min_le_left a'.length a.length)
  have m2 := Nat.mul_le_mul_left (12+1) (Nat.min_le_right a'.length a.length)
  by_cases eu' : e ≤ P'.length + u'.length
  · have : h = e := min_eq_left eu'
    omega
  · have : h = P'.length + u'.length := min_eq_right (by omega)
    omega

theorem mid_short2 {X L₀ M R₀ : Wd m} (hX : X = L₀ ++ M ++ R₀) {s k₁ k₂ : ℕ}
    (ls : L₀.length ≤ s) (se : s ≤ L₀.length + M.length)
    (h1 : S47.Short (ctxR T) k₁ (seg X L₀.length s))
    (h2 : S47.Short (ctxR T) k₂ (seg X s (L₀.length + M.length))) :
    S47.Short (ctxR T) (k₁ + k₂) M := by
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have eM : seg X L₀.length (L₀.length + M.length) = M := GapMid.seg_eq hX
  rw [← eM, ← GapMid.seg_append X ls se (by omega)]
  exact h1.append h2

end Words

theorem seamUpper_of {m n r : ℕ} {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (hv : ∀ v' b, v' <:+: d.mid → b ∈ (ctxR d.T).Root → FracPower b v' → b.length = a.length →
      v'.length < 39 * a.length) :
    13 * a.length ≤ x.length ∧ 13 * a.length ≤ y.length := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, eZ, -, -, -, -, -, ha, hfw, -, hw, hQ, -, lx, ly, -, hsh, -⟩ := seam
  have hal := (ax.root_primitive a ha).length_pos
  have hw63 : n * a.length < w.length + 63 * a.length := by
    rcases hsh with ⟨D₁, D₃, v', E₃, b, hM, -, -, -, -, hb, fb, hbl, hlo⟩ | ⟨p, -, -, hlo⟩ |
        ⟨E₁, x₁, D₁, t₁, t₂, ρ, -, -, -, -, -, -, -, -, hlo⟩
    · have := hv v' b ⟨D₃, E₃, hM.symm⟩ hb fb hbl
      change n * a.length < w.length + v'.length + 2 * 12 * a.length at hlo
      omega
    · change n * a.length < w.length + 2 * 12 * a.length at hlo
      omega
    · change n * a.length < w.length + 2 * 12 * a.length at hlo
      omega
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 4 * 12 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have qw : ((n * a.length : ℕ) : ℚ) < (w.length : ℚ) + 63 * a.length := by exact_mod_cast hw63
  have qQ : (Q.length : ℚ) < 48 * a.length := by exact_mod_cast (by omega : Q.length < 48 * a.length)
  have qwl : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have h449 : (449 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) < a.length := by exact_mod_cast hal
  push_cast at lx ly qw
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have h' : (x.length : ℚ) < 13 * a.length := by exact_mod_cast h
    nlinarith
  · by_contra h
    push Not at h
    have h' : (y.length : ℚ) < 13 * a.length := by exact_mod_cast h
    nlinarith

section Window

variable {m n r : ℕ}

theorem leftRead_of_24X {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q p : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (lgx : 13 * a.length ≤ x.length)
    (loss : P = d.l₀ ++ p) (sp : S47.Short (ctxR d.T) 24 p) : LeftRead d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = d.l₀ ++ [] ++ (p ++ x ++ (t ++ restA)) := by
    rw [← hrestA, eA, loss]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [loss] at hmax
  have nr := Sp12Q.noread_pre ax rfl (rest := t ++ restA) sp ⟨Q ++ y, by rw [hw, List.append_assoc]⟩
    hmax ha hfw lgx
  rw [← List.append_nil d.l₀] at nr
  exact ⟨A₀, [], _, cA, hA₀, S47.short_nil ax (by decide), nr⟩

theorem leftRead_of_KX {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q E₁ K₁ D₁ : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (lgx : 13 * a.length ≤ x.length)
    (loss : P = d.l₀ ++ E₁ ++ K₁ ++ D₁) (sE : S47.Short (ctxR d.T) 12 E₁)
    (sD : S47.Short (ctxR d.T) 12 D₁) (hK : FracPower (winv (ctxR d.T).inv a) K₁)
    (hKl : K₁.length < 24 * a.length) : LeftRead d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have hred : ∀ b ∈ (ctxR d.T).Root, L515.PwRed (ctxR d.T).inv b :=
    fun b hb => L515.PwRed.of_cycRed (RankR.ctxR_root_red d.T (by omega) (by omega) hb)
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = d.l₀ ++ E₁ ++ (K₁ ++ (D₁ ++ (x ++ (t ++ restA)))) := by
    rw [← hrestA, eA, loss]; simp only [List.append_assoc]
  have hmax' : (ctxR d.T).MaxOcc ((d.l₀ ++ E₁) ++ (K₁ ++ D₁)) w S := by
    rw [loss] at hmax; simpa only [List.append_assoc] using hmax
  have nr := noread_K ax rfl hred (rest := t ++ restA) sD hmax' ha hfw
    ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ lgx hK hKl
  exact ⟨A₀, E₁, _, cA, hA₀, sE, nr⟩

theorem leftRead_of_shapeX {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (lgx : 13 * a.length ≤ x.length)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) : LeftRead d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have side (p : Wd m) (D₂ D₃ : Wd m) (tri : (ctxR d.T).Tri p D₂ D₃) : S47.Short (ctxR d.T) 12 p :=
    FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
      (Or.inr ⟨p, ⟨p, D₂, D₃, tri, Or.inl rfl⟩, List.infix_refl _⟩)
  have hfw : FracPower a w := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hfw, -⟩ := seam; exact hfw
  rcases left24_or_K ax sh with ⟨p, hP, sp⟩ | -
  · exact leftRead_of_24X hn seam lgx hP sp
  rcases sh with hA | hB3 | hB4
  · rcases hA with ⟨hL, -⟩ | ⟨D₁, D₂, E₁, E₂, T2, -⟩ | ⟨p, hP, hM, hW2, hR, hW4, -, -, hwl, hpt⟩
    · exact leftRead_of_24X hn seam lgx (p := []) (by rw [hL, List.append_nil]) (S47.short_nil ax (by decide))
    · exact leftRead_of_24X hn seam lgx T2.hL (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side D₁ D₂ W₁ T2.triD))
    · rcases hpt with ⟨D₂, D₃, t', E₁, E₂, triD, -, -, -⟩ |
        ⟨hQ1, e', D₁, D₂, D₃, E₁, E₂, triD, triE, hpe, he' | ⟨K, s, hK, hs, hsS, hsl, -⟩⟩
      · exact leftRead_of_24X hn seam lgx hP (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side p D₂ D₃ triD))
      · have se : S47.Short (ctxR d.T) 12 e' :=
          FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
            (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
        exact leftRead_of_24X hn seam lgx hP (by rw [hpe]; exact se.append (side D₁ D₂ D₃ triD))
      · rcases List.append_eq_append_iff.mp hK with ⟨a', hE, -⟩ | ⟨c', he', hKc⟩
        · have se : S47.Short (ctxR d.T) 12 e' :=
            FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
              (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, ⟨[], a', by rw [hE]; simp⟩⟩)
          exact leftRead_of_24X hn seam lgx hP (by rw [hpe]; exact se.append (side D₁ D₂ D₃ triD))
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
          exact leftRead_of_KX hn seam lgx (E₁ := E₁) (K₁ := c') (D₁ := D₁)
            (by rw [hP, hpe, he']; simp only [List.append_assoc]) sE (side D₁ D₂ D₃ triD) fK₁ (by omega)
  · obtain ⟨p, D₂, D₃, t', E₁, E₂, hP, -, -, -, -, -, triD, -⟩ := hB3
    exact leftRead_of_24X hn seam lgx hP (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side p D₂ D₃ triD))
  · obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP, -, -, -, -, -, -, triD, triE, hp, he'⟩ := hB4
    have se : S47.Short (ctxR d.T) 12 e' :=
      FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
    exact leftRead_of_24X hn seam lgx hP (by rw [hp]; exact se.append (side D₁ D₂ D₃ triD))

theorem protect_rightWX {d : Sp12P.Window m n r} (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q F : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (lgy : 13 * a.length ≤ y.length) (rcut : d.near ≤ d.l₀.length + d.mid.length)
    (loss : S = F ++ d.r₀) (sF : S47.Short (ctxR d.T) 12 F) {K : ℕ} (pair : d.orr+1 ≤ K)
    (blk : ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c+(d.k₂-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-(d.orr*d.Y.length+d.Y.length)-d.w.length)) :
    d.nr ≤ K := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨-, cB, -, -, -, -, sB, -, -, -, eB, -, -, ha, hfw, hmax, hw, -⟩ := seam
  set inv := (ctxR d.T).inv with hinv
  obtain ⟨preB, hpreB⟩ := sB
  have hB₀ : winv inv B₀ = winv inv d.r₀ ++ winv inv F ++ (winv inv y ++ (winv inv u ++ winv inv preB)) := by
    rw [← hpreB, eB, loss]; simp only [winv_append, List.append_assoc]
  have hyw : winv inv y <+: winv inv w := ⟨winv inv Q ++ winv inv x, by
    rw [hw]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 13 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have nr := Sp12Q.noread ax rfl (rest := winv inv u ++ winv inv preB) hyw (ax.maxOcc_winv hmax)
    (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'
  have eS : winv inv S = winv inv d.r₀ ++ winv inv F := by rw [loss, winv_append]
  rw [eS] at nr
  exact Sp12W.Win.right_testW d odd hn cB hB₀ pair rcut blk (LayLarge.short_winv d.T ax sF) nr

end Window

end BurnsideOdd.Sp12AG
