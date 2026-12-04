import BurnsideOdd.Sp12AZOffC
import BurnsideOdd.Sp12AGOneArm

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P Sp12W Sp12AG

theorem oneR_arith' {m : ℕ} {q e s₀ sl pp qq w1 : ℕ} {L₀ M : Wd m} (pq : pp ≤ qq)
    (vr : clamp q e (s₀ + sl + (WinLow.cut2 L₀ M pp qq - pp)) < clamp q e (s₀ + sl + (qq - pp)))
    (m1 : clamp q e (s₀ + (sl + (WinLow.cut1 L₀ pp qq - pp))) <
      clamp q e (s₀ + sl + (max pp (min (L₀.length + w1) qq) - pp))) :
    pp + (max q (s₀ + sl) - (s₀ + sl)) < L₀.length + w1 ∧ L₀.length + M.length < qq := by
  have e1 : WinLow.cut1 L₀ pp qq = max pp (min L₀.length qq) := rfl
  have e2 : WinLow.cut2 L₀ M pp qq = max (max pp (min L₀.length qq)) (min (L₀.length + M.length) qq) := rfl
  rw [e2] at vr
  rw [e1] at m1
  unfold clamp at vr m1
  omega

section Window

variable {m n r : ℕ}

theorem leftReadA_one (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (g : Guards d.T d.dec d.left d.middle d.right d.V d.L d.X d.s₀ d.s₃ d.pp d.qq)
    (hs : d.s₃ < d.ev)
    (vl : VisL d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.s₀ d.pp d.qq d.S₀)
    (nvr : ¬ VisR d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (mf : MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄ d.s₀ d.pp d.qq d.S₀)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) :
    LeftReadA d ∧ d.l₀.length < d.qq := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩, sl⟩ := slot
  obtain ⟨hMW, sW₁, sW₃, -, -⟩ := sl
  have hM : d.mid.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMW]; simp only [List.length_append]
  have hX : d.X = d.l₀ ++ d.mid ++ d.r₀ := d.fw.2.2.2.2.2.1.1
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have pq := d.stretch.1.2.2.1
  have qX := d.stretch.1.2.2.2.1
  have bs := Sp12W.Win.b_le_s₃ d
  have anch : d.b ≤ d.ev := by omega
  obtain ⟨m1, m2, m3⟩ := mf
  obtain ⟨nl0, lq, a2q, qe, w2a3⟩ := oneL_arith (w1 := W₁.length) (w2 := W₂.length)
    (w3 := W₃.length) (w4 := W₄.length) pq hM vl nvr m1 m2 m3 anch
  have far : d.far = d.qq := by
    dsimp only [Sp12P.Window.far]; rw [min_eq_right anch]
    dsimp only [Sp12P.Window.b]; omega
  have live : d.near < d.far := by
    change d.pp + (max d.q d.c - d.c) < d.l₀.length at nl0
    dsimp only [Sp12P.Window.near]; omega
  have nlz : d.near < d.l₀.length := nl0
  obtain ⟨g4, hg4, gl4, gr4⟩ := d.raw_four hn
  have pl := d.grid_place hn (j := g4) (K := 3) (by omega) gl4 gr4
  obtain ⟨ppf, fe, -⟩ := d.bounds
  have pos := Nat.mul_pos (by omega : 0 < 1) (d.patData hn).ypos
  have len1 := length_pat d.Y d.w 1
  rcases g.1 with ⟨P', u', S', tr, side, hpos⟩ | hge
  swap
  · change d.ev ≤ d.s₃ at hge; omega
  have bf : d.pp < P'.length := by
    by_contra! bad
    rcases hpos with h | ⟨_, _, c, hc, fc⟩
    · omega
    · apply not_fraction ax (d.patData hn) (by decide : 1 ≤ 3) hc
      rw [← pl.spell]
      exact S47.frac_sub fc (S71d.seg_sub _ (by have := pl.near_le; omega) (by have := pl.le_far; omega))
  obtain ⟨after, sd⟩ := side bf
  have ha : a ∈ (ctxR d.T).Root := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := seam; exact ha
  have hal := (ax.root_primitive a ha).length_pos
  have rawTop : S47.Short (ctxR d.T) 14 (seg d.X d.l₀.length d.qq) :=
    (d.raw_short hn live).infix (S71d.seg_sub _ nlz.le far.ge)
  have case : W₄ = [] ∨ (W₂ = [] ∧ FracPower a W₄) := by
    rcases sh with hA | hB3 | hB4
    · rcases hA with ⟨-, -, -, -, -, -, -, -, h⟩ | ⟨-, -, -, -, -, -, h⟩ | ⟨-, -, -, h2', -, -, -, hf, -⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr ⟨h2', hf⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hB3; exact Or.inl h
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB4; exact Or.inl h
  have hv : ∀ v' b, v' <:+: d.mid → b ∈ (ctxR d.T).Root → FracPower b v' → b.length = a.length →
      v'.length < 39 * a.length := by
    intro v' b hv' hb fb hbl
    have eM : seg d.X d.l₀.length (d.l₀.length + d.mid.length) = d.mid := GapMid.seg_eq hX
    have sM := GapMid.seg_append d.X (show d.l₀.length ≤ d.qq by omega) qe (by omega)
    rcases case with h4 | ⟨h2', f4⟩
    · have e3 : seg d.X (d.l₀.length + W₁.length + W₂.length)
          (d.l₀.length + W₁.length + W₂.length + W₃.length) = W₃ := by
        have := GapMid.seg_eq (C := d.X) (U := d.l₀ ++ W₁ ++ W₂) (M := W₃) (W := W₄ ++ d.r₀)
          (by rw [hX, hMW]; simp only [List.append_assoc])
        simpa only [List.length_append, Nat.add_assoc] using this
      have s3 : S47.Short (ctxR d.T) 12 W₃ :=
        FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl sW₃
      have h4l : W₄.length = 0 := by rw [h4]; rfl
      have t12 : S47.Short (ctxR d.T) 12 (seg d.X d.qq (d.l₀.length + d.mid.length)) := by
        rw [← e3] at s3
        exact s3.infix (S71d.seg_sub _ (by omega) (by omega))
      have := (mid_short2 (T := d.T) hX (s := d.qq) (by omega) qe rawTop t12) b hb v' hv' fb
      omega
    · have h2l : W₂.length = 0 := by rw [h2']; rfl
      have a3q : d.l₀.length + W₁.length + W₂.length + W₃.length < d.qq := by
        rcases w2a3 with h | h
        · omega
        · exact h
      have e4 : seg d.X (d.l₀.length + W₁.length + W₂.length + W₃.length)
          (d.l₀.length + d.mid.length) = W₄ := by
        have := GapMid.seg_eq (C := d.X) (U := d.l₀ ++ W₁ ++ W₂ ++ W₃) (M := W₄) (W := d.r₀)
          (by rw [hX, hMW]; simp only [List.append_assoc])
        rw [hM]
        simpa only [List.length_append, Nat.add_assoc] using this
      have tl := tail_short ax ha (f := d.l₀.length + W₁.length + W₂.length + W₃.length)
        a3q qe (by omega) (by rw [e4]; exact f4) tr.1 after
        (FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl sd)
      rw [← eM, ← sM] at hv'
      obtain ⟨v₁, v₂, rfl, i1, i2⟩ := S44b.infix_append_split hv'
      have b1 := rawTop b hb v₁ i1 (S47.frac_sub fb ⟨[], v₂, by simp⟩)
      have b2 := i2.length_le
      rw [GapMid.length_seg d.X qe (by omega)] at b2
      rw [List.length_append]
      omega
  obtain ⟨lgx, -⟩ := seamUpper_of hn seam hv
  exact ⟨leftReadA_of_shape hn seam lgx sh, lq⟩

theorem rightReadB_one (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (vr : VisR d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (nvl : ¬ VisL d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.s₀ d.pp d.qq d.S₀)
    (mf : MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄ d.s₀ d.pp d.qq d.S₀)
    (anch : d.b ≤ d.ev)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) :
    RightReadB d ∧ d.near < d.l₀.length + d.mid.length ∧ d.l₀.length + d.mid.length < d.qq := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have slot' := slot
  obtain ⟨-, -, -, ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩, sl⟩ := slot'
  obtain ⟨hMW, sW₁, sW₃, -, -⟩ := sl
  have hM : d.mid.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMW]; simp only [List.length_append]
  have hX : d.X = d.l₀ ++ d.mid ++ d.r₀ := d.fw.2.2.2.2.2.1.1
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have pq := d.stretch.1.2.2.1
  have qX := d.stretch.1.2.2.2.1
  obtain ⟨m1, -, -⟩ := mf
  have key : d.near < d.l₀.length + W₁.length ∧ d.l₀.length + d.mid.length < d.qq :=
    oneR_arith' (w1 := W₁.length) pq vr m1
  obtain ⟨k1, k2⟩ := key
  have far : d.far = d.qq := by
    dsimp only [Sp12P.Window.far]; rw [min_eq_right anch]
    dsimp only [Sp12P.Window.b]; omega
  have live : d.near < d.far := by omega
  let s := max d.l₀.length d.near
  have e1 : seg d.X d.l₀.length (d.l₀.length + W₁.length) = W₁ := by
    have := GapMid.seg_eq (C := d.X) (U := d.l₀) (M := W₁) (W := W₂ ++ W₃ ++ W₄ ++ d.r₀)
      (by rw [hX, hMW]; simp only [List.append_assoc])
    exact this
  have s1 : S47.Short (ctxR d.T) 12 (seg d.X d.l₀.length s) := by
    have := FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl sW₁
    rw [← e1] at this
    exact this.infix (S71d.seg_sub _ le_rfl (by dsimp [s]; omega))
  have s2 : S47.Short (ctxR d.T) 14 (seg d.X s (d.l₀.length + d.mid.length)) :=
    (d.raw_short hn live).infix (S71d.seg_sub _ (by dsimp [s]; omega) (by omega))
  have sM := mid_short2 (T := d.T) hX (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) s1 s2
  have ha : a ∈ (ctxR d.T).Root := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := seam; exact ha
  have hal := (ax.root_primitive a ha).length_pos
  have hv : ∀ v' b, v' <:+: d.mid → b ∈ (ctxR d.T).Root → FracPower b v' → b.length = a.length →
      v'.length < 39 * a.length := by
    intro v' b hv' hb fb hbl
    have := sM b hb v' hv' fb
    omega
  obtain ⟨-, lgy⟩ := seamUpper_of hn seam hv
  exact ⟨rightReadB_of_shapeA hn seam lgy sh, by omega, k2⟩

end Window

end BurnsideOdd.Sp12AZ
