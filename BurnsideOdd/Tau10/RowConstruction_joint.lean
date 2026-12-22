import BurnsideOdd.Tau10.RowConstruction_reader

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h

variable {m n k : ℕ}

theorem joint_seam (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW T A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q)
    (hC : ShapeC (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄)
    (rl : Reader (ctxR T) A₀ L₀)
    (rr : Reader (ctxR T) (winv (ctxR T).inv B₀) (winv (ctxR T).inv R₀)) : False := by
  have ax : (ctxR T).Axioms := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨cA, cB, -, -, -, pA, sB, -, -, eA, eB, lP, rS, ha, hfw, hmax, hw, hQ, -, lx, ly, -, -, -⟩ :=
    seam
  obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, K, s', hP, hM, h1, h2, h4, hR, hwl, triD, triE, hp, heK, hs,
    hsS, hsl, hmaxK⟩ := hC
  have hal := (ax.root_primitive a ha).length_pos
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 40 * a.length := hQ a ha Q (List.infix_refl _) fQ
  obtain ⟨lgx, lgy⟩ := long_xy10 hn hw hQl lx ly (by simpa [ctxR_n, ctxR_τ] using hsl)
  have sE₁ : S47.Short (ctxR T) 10 E₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 10; decide) le_rfl
      (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, List.infix_refl _⟩)
  have sE₂ : S47.Short (ctxR T) 10 E₂ :=
    FinWide.sideBit_short ax (by change 1 ≤ 10; decide) le_rfl
      (Or.inr ⟨E₂, ⟨E₁, E₂, W₃, triE, Or.inr (Or.inl rfl)⟩, List.infix_refl _⟩)
  have sD₁ : S47.Short (ctxR T) 10 D₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 10; decide) le_rfl
      (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩)
  have sD₃ : S47.Short (ctxR T) 10 D₃ :=
    FinWide.sideBit_short ax (by change 1 ≤ 10; decide) le_rfl
      (Or.inr ⟨D₃, ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩)

  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = P ++ x ++ (t ++ restA) := by rw [← hrestA, eA]; simp only [List.append_assoc]
  have spellL : P = L₀ ++ e' ++ D₁ := by rw [hP, hp, List.append_assoc]
  have hxw : x <+: w := ⟨Q ++ y, by rw [hw, List.append_assoc]⟩
  obtain ⟨c, hc, st, z, sl, zA, fc, price, stream⟩ := id rl
  have hcl := (ax.root_primitive c hc).length_pos
  have cutL : e' <+: E₁ ++ K := ⟨D₃, heK⟩
  by_cases le : e'.length ≤ E₁.length
  · have pre : e' <+: E₁ := List.prefix_of_prefix_length_le cutL (List.prefix_append _ _) le
    have hA : A₀ = L₀ ++ e' ++ [] ++ D₁ ++ x ++ (t ++ restA) := by
      rw [hA₀, spellL, List.append_nil]
    have hm : (ctxR T).MaxOcc (L₀ ++ e' ++ [] ++ D₁) w S := by
      rw [List.append_nil, ← spellL]; exact hmax
    obtain ⟨U, xl, l, s₃, -, ll, -, s3, -, bd, -⟩ := read_K ax rfl hA (sE₁.infix pre.isInfix) sD₁
      hxw hm ha hfw lgx hc sl zA fc price stream
    simp only [List.length_nil] at ll
    omega
  obtain ⟨K₁, hK₁⟩ : E₁ <+: e' := List.prefix_of_prefix_length_le (List.prefix_append _ _)
    (⟨D₃, heK⟩ : e' <+: E₁ ++ K) (by omega)
  have spellK : K = K₁ ++ D₃ := by
    rw [← hK₁, List.append_assoc] at heK; exact (List.append_cancel_left heK).symm
  have hA : A₀ = L₀ ++ E₁ ++ K₁ ++ D₁ ++ x ++ (t ++ restA) := by
    rw [hA₀, spellL, ← hK₁]; simp only [List.append_assoc]
  have hm : (ctxR T).MaxOcc (L₀ ++ E₁ ++ K₁ ++ D₁) w S := by
    rw [List.append_assoc L₀ E₁ K₁, hK₁, ← spellL]; exact hmax
  obtain ⟨U, xl, l, s₃, hU, ll, fl, s3, -, bd, inside⟩ := read_K ax rfl hA sE₁ sD₁ hxw hm ha hfw
    lgx hc sl zA fc price stream
  have l11 : 10 * c.length < l := by omega

  obtain ⟨S', hS'⟩ := rS
  set inv := (ctxR T).inv with hinv
  have ii : ∀ z, inv (inv z) = z := ax.inv_inv
  have eqR : winv inv S' ++ winv inv s' = winv inv E₂ ++ K := by
    have h := congrArg (winv inv) hsS
    rw [← hS'] at h
    simp only [winv_append, winv_winv ii, List.append_assoc] at h
    exact List.append_cancel_left h
  obtain ⟨preB, hpreB⟩ := sB
  have hB₀ : winv inv B₀ = winv inv S ++ winv inv y ++ (winv inv u ++ winv inv preB) := by
    rw [← hpreB, eB]; simp only [winv_append, List.append_assoc]
  have hyw : y <:+ w := ⟨x ++ Q, by rw [hw]⟩
  obtain ⟨c', U', yl, r, hc', hU', rk, fr, r22⟩ := right_read T hn ax hS' eqR sE₂ hB₀ hyw hmax ha
    hfw lgy rr

  have different : xl ≠ yl := by
    intro hxy
    have e2 : E₂ ++ R₀ = inv xl :: winv inv U' := by
      have h := congrArg (winv inv) hU'
      rw [← winv_append, winv_winv ii, winv_append] at h
      rw [h, hxy]; simp [winv]
    exact hmaxK U (winv inv U') xl hU e2
  have fl' : FracPower c ([xl] ++ K.take l) := by
    rw [spellK, List.take_append_of_le_length ll]; exact fl (by omega)
  exact type4_at_cancel ax rfl different hc hc' spellK sD₃ ll rk fl' fr l11 r22 inside

theorem noReader_B4 (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW T A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q)
    (hB : ShapeB4 (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) (lgx : 11 * a.length ≤ x.length) :
    ¬ Reader (ctxR T) A₀ L₀ := by
  intro rl
  have ax : (ctxR T).Axioms := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨cA, cB, -, -, -, pA, sB, -, -, eA, eB, lP, rS, ha, hfw, hmax, hw, hQ, -, lx, ly, -, -, -⟩ :=
    seam
  obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP, hM, h1, h2, h4, hR, hwl, triD, triE, hp, he'⟩ := hB
  have sE₁ : S47.Short (ctxR T) 10 E₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 10; decide) le_rfl
      (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, List.infix_refl _⟩)
  have sD₁ : S47.Short (ctxR T) 10 D₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 10; decide) le_rfl
      (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩)
  obtain ⟨restA, hrestA⟩ := pA
  have spellL : P = L₀ ++ e' ++ D₁ := by rw [hP, hp, List.append_assoc]
  have hA : A₀ = L₀ ++ e' ++ [] ++ D₁ ++ x ++ (t ++ restA) := by
    rw [← hrestA, eA, spellL]; simp only [List.append_assoc, List.append_nil]
  have hm : (ctxR T).MaxOcc (L₀ ++ e' ++ [] ++ D₁) w S := by
    rw [List.append_nil, ← spellL]; exact hmax
  have hxw : x <+: w := ⟨Q ++ y, by rw [hw, List.append_assoc]⟩
  obtain ⟨c, hc, st, z, sl, zA, fc, price, stream⟩ := rl
  obtain ⟨U, xl, l, s₃, -, ll, -, s3, -, bd, -⟩ := read_K ax rfl hA (sE₁.infix he'.isInfix) sD₁
    hxw hm ha hfw lgx hc sl zA fc price stream
  simp only [List.length_nil] at ll
  omega

end BurnsideOdd.TenRows.RowConstruction
