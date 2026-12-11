import BurnsideOdd.Tau11.LayoutOneCore_seam

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLONE

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E AssemblyGeometry CLPREP CLK7

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

theorem near_eq (t : Tight s.val w.V) : (pwin w g t).near = g.pp + (max w.q (g.s₀ + g.sL.length) - (g.s₀ + g.sL.length)) := by
  show g.pp + (max w.q (g.s₀ + g.sL.length) - (g.s₀ + g.sL.length)) = _
  rfl

theorem far_eq (t : Tight s.val w.V) : (pwin w g t).far = g.pp + (min (w.q + 11*w.V.length)
      (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length)) := by
  show g.pp + (min (w.q + 11*w.V.length) (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length)) = _
  rfl

theorem A1 {q e c pp qq L : ℕ} (aL : max q c < min e (c + (max pp (min L qq) - pp))) :
    pp + (max q c - c) < L := by omega

theorem A2 {q e c pp qq L E : ℕ} (aL : max q c < min e (c + (max pp (min L qq) - pp))) (LE : L ≤ E)
    (naR : ¬ max q (c + (max pp (min E qq) - pp)) < min e (c + (qq - pp))) :
    pp + (min e (c + (qq - pp)) - c) ≤ E := by omega

theorem A3 {q e c pp qq x y : ℕ} (pq : pp ≤ qq)
    (v : min (max (c + (max pp (min x qq) - pp)) q) e < min (max (c + (max pp (min y qq) - pp)) q) e) :
    x < pp + (min e (c + (qq - pp)) - c) ∧ x < qq := by omega

theorem A4 {q e c pp qq x y : ℕ} (pq : pp ≤ qq)
    (v : min (max (c + (max pp (min x qq) - pp)) q) e < min (max (c + (max pp (min y qq) - pp)) q) e) :
    pp + (max q c - c) < y ∧ pp < y := by omega

theorem A5 {q e c pp qq L E : ℕ} (pq : pp ≤ qq)
    (naL : ¬ max q c < min e (c + (max pp (min L qq) - pp)))
    (aR : max q (c + (max pp (min E qq) - pp)) < min e (c + (qq - pp))) (LE : L ≤ E) :
    L ≤ pp + (max q c - c) := by omega

theorem A6 {q e c pp qq E : ℕ} (pq : pp ≤ qq)
    (aR : max q (c + (max pp (min E qq) - pp)) < min e (c + (qq - pp))) :
    E ≤ pp + (min e (c + (qq - pp)) - c) ∧ pp + (max q c - c) < pp + (min e (c + (qq - pp)) - c) := by
  omega

theorem notR_of_one {W₁ W₂ W₃ W₄ : Wd m} (few : natArms w g W₁ W₂ W₃ W₄ ≤ 1) (aL : ArmL w g) :
    ¬ ArmR w g W₁ W₂ W₃ W₄ := by
  intro aR; unfold natArms at few; unfold ArmL at aL; unfold ArmR at aR
  simp only [aL, aR, if_true] at few; omega

theorem notL_of_one {W₁ W₂ W₃ W₄ : Wd m} (few : natArms w g W₁ W₂ W₃ W₄ ≤ 1)
    (aR : ArmR w g W₁ W₂ W₃ W₄) : ¬ ArmL w g := fun aL => notR_of_one w g few aL aR

theorem side_zero {W₁ W₂ W₃ : Wd m} (h1 : W₁ = []) (h3 : W₃ = []) :
    natSides w g W₁ W₂ W₃ = 0 := by
  subst h1; subst h3
  simp [natSides, c0, c1, c2, c3]

theorem seamL_side (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (aL : ArmL w g) (naR : ¬ ArmR w g W₁ W₂ W₃ W₄)
    (h4 : W₄ = []) (v3 : cw11 w (c2 g W₁ W₂) < cw11 w (c3 g W₁ W₂ W₃)) :
    CLONE.OneSeam11 w g P wd S a v := by
  intro A₀ B₀ x t y u Y Q seam
  have tight : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have sW₃ := slot.1.2.2.2.2.2.2.1
  have hX : g.X = g.left ++ g.middle ++ g.right := (pwin w g tight).fw.2.2.2.2.2.1.1
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have hlen : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  have h4l : W₄.length = 0 := by rw [h4]; rfl
  have pq : g.pp ≤ g.qq := (pwin w g tight).stretch.1.2.2.1
  have qX : g.qq ≤ g.X.length := (pwin w g tight).stretch.1.2.2.2.1
  unfold ArmL at aL; unfold ArmR at naR
  simp only [AssemblyGeometry.ProductCuts.raw, AssemblyGeometry.ProductCuts.rawEnd, c0, c4, cutAt, Sp12E.mPos] at aL naR
  simp only [cw11, c2, c3, cutAt, Sp12E.mPos, clamp] at v3
  have LE : g.left.length ≤ g.left.length + W₁.length + W₂.length + W₃.length + W₄.length := by
    simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
  have nL : (pwin w g tight).near < g.left.length := by rw [near_eq w g tight]; exact A1 aL
  have FE0 := A2 aL LE naR
  have x2F0 := (A3 pq v3).1
  clear aL naR v3
  have x2F : g.left.length + W₁.length + W₂.length ≤ (pwin w g tight).far := by rw [far_eq w g tight]; omega
  have FE : (pwin w g tight).far ≤ g.left.length + g.middle.length := by rw [far_eq w g tight]; omega
  have LF : g.left.length ≤ (pwin w g tight).far := by omega
  have raw := (pwin w g tight).raw_short floor (by omega)
  have s1 : S47.Short (ctxR s.val) 13 (seg g.X g.left.length (pwin w g tight).far) :=
    raw.infix (S71d.seg_sub _ nL.le le_rfl)
  have e3 : seg g.X (g.left.length + W₁.length + W₂.length)
      (g.left.length + W₁.length + W₂.length + W₃.length) = W₃ := by
    have := GapMid.seg_eq (C := g.X) (U := g.left ++ W₁ ++ W₂) (M := W₃) (W := W₄ ++ g.right)
      (by rw [hX, hMe]; simp only [List.append_assoc])
    simpa only [List.length_append, Nat.add_assoc] using this
  have s3 : S47.Short (ctxR s.val) 11 W₃ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl sW₃
  have s2 : S47.Short (ctxR s.val) 11 (seg g.X (pwin w g tight).far (g.left.length + g.middle.length)) := by
    rw [← e3] at s3
    exact s3.infix (S71d.seg_sub _ x2F (by omega))
  have sM := mid_short11 (T := s.val) hX LF FE s1 s2
  apply seam12_of floor seam
  intro v' b hv' hb fb hbl
  have := sM b hb v' hv' fb
  omega

theorem seamR_side (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (aR : ArmR w g W₁ W₂ W₃ W₄) (naL : ¬ ArmL w g)
    (v1 : cw11 w (c0 g) < cw11 w (c1 g W₁)) :
    CLONE.OneSeam11 w g P wd S a v := by
  intro A₀ B₀ x t y u Y Q seam
  have tight : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have sW₁ := slot.1.2.2.2.2.2.1
  have hX : g.X = g.left ++ g.middle ++ g.right := (pwin w g tight).fw.2.2.2.2.2.1.1
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have hlen : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  have pq : g.pp ≤ g.qq := (pwin w g tight).stretch.1.2.2.1
  have qX : g.qq ≤ g.X.length := (pwin w g tight).stretch.1.2.2.2.1
  unfold ArmL at naL; unfold ArmR at aR
  simp only [AssemblyGeometry.ProductCuts.raw, AssemblyGeometry.ProductCuts.rawEnd, c0, c4, cutAt, Sp12E.mPos] at naL aR
  simp only [cw11, c0, c1, cutAt, Sp12E.mPos, clamp] at v1
  have LE : g.left.length ≤ g.left.length + W₁.length + W₂.length + W₃.length + W₄.length := by
    simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
  have LN0 := A5 pq naL aR LE
  have NMid := (A4 pq v1).1
  have EF0 := A6 pq aR
  clear naL aR v1
  have LN : g.left.length ≤ (pwin w g tight).near := by rw [near_eq w g tight]; omega
  have N1 : (pwin w g tight).near ≤ g.left.length + W₁.length := by rw [near_eq w g tight]; omega
  have EF : g.left.length + g.middle.length ≤ (pwin w g tight).far := by rw [far_eq w g tight]; omega
  have NE : (pwin w g tight).near ≤ g.left.length + g.middle.length := by omega
  have raw := (pwin w g tight).raw_short floor (by rw [near_eq w g tight, far_eq w g tight]; omega)
  have s2 : S47.Short (ctxR s.val) 13 (seg g.X (pwin w g tight).near (g.left.length + g.middle.length)) :=
    raw.infix (S71d.seg_sub _ le_rfl EF)
  have e1 : seg g.X g.left.length (g.left.length + W₁.length) = W₁ := by
    have := GapMid.seg_eq (C := g.X) (U := g.left) (M := W₁) (W := W₂ ++ W₃ ++ W₄ ++ g.right)
      (by rw [hX, hMe]; simp only [List.append_assoc])
    exact this
  have s1' : S47.Short (ctxR s.val) 11 W₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl sW₁
  have s1 : S47.Short (ctxR s.val) 11 (seg g.X g.left.length (pwin w g tight).near) := by
    rw [← e1] at s1'
    exact s1'.infix (S71d.seg_sub _ le_rfl N1)
  have sM := mid_short11 (T := s.val) hX LN NE s1 s2
  apply seam12_of floor seam
  intro v' b hv' hb fb hbl
  have := sM b hb v' hv' fb
  omega

theorem seamR_W3 (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (aR : ArmR w g W₁ W₂ W₃ W₄) (naL : ¬ ArmL w g)
    (h2 : W₂ = []) (v3 : cw11 w (c2 g W₁ W₂) < cw11 w (c3 g W₁ W₂ W₃)) :
    CLONE.OneSeam11 w g P wd S a v := by
  intro A₀ B₀ x t y u Y Q seam
  have tight : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have sW₁ := slot.1.2.2.2.2.2.1
  have sW₃ := slot.1.2.2.2.2.2.2.1
  have hX : g.X = g.left ++ g.middle ++ g.right := (pwin w g tight).fw.2.2.2.2.2.1.1
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have hlen : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  have h2l : W₂.length = 0 := by rw [h2]; rfl
  have pq : g.pp ≤ g.qq := (pwin w g tight).stretch.1.2.2.1
  have qX : g.qq ≤ g.X.length := (pwin w g tight).stretch.1.2.2.2.1
  unfold ArmL at naL; unfold ArmR at aR
  simp only [AssemblyGeometry.ProductCuts.raw, AssemblyGeometry.ProductCuts.rawEnd, c0, c4, cutAt, Sp12E.mPos] at naL aR
  simp only [cw11, c2, c3, cutAt, Sp12E.mPos, clamp] at v3
  have LE : g.left.length ≤ g.left.length + W₁.length + W₂.length + W₃.length + W₄.length := by
    simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
  have LN0 := A5 pq naL aR LE
  have N30 := (A4 pq v3).1
  have EF0 := A6 pq aR
  clear naL aR v3
  have LN : g.left.length ≤ (pwin w g tight).near := by rw [near_eq w g tight]; omega
  have N3 : (pwin w g tight).near ≤ g.left.length + W₁.length + W₂.length + W₃.length := by rw [near_eq w g tight]; omega
  have EF : g.left.length + g.middle.length ≤ (pwin w g tight).far := by rw [far_eq w g tight]; omega
  have NE : (pwin w g tight).near ≤ g.left.length + g.middle.length := by omega
  have raw := (pwin w g tight).raw_short floor (by rw [near_eq w g tight, far_eq w g tight]; omega)
  have s2 : S47.Short (ctxR s.val) 13 (seg g.X (pwin w g tight).near (g.left.length + g.middle.length)) :=
    raw.infix (S71d.seg_sub _ le_rfl EF)
  have eUpper : seg g.X g.left.length (g.left.length + W₁.length + W₂.length + W₃.length) = W₁ ++ W₂ ++ W₃ := by
    have := GapMid.seg_eq (C := g.X) (U := g.left) (M := W₁ ++ W₂ ++ W₃) (W := W₄ ++ g.right)
      (by rw [hX, hMe]; simp only [List.append_assoc])
    simpa only [List.length_append, Nat.add_assoc] using this
  have sUpper : S47.Short (ctxR s.val) (11 + 11) (W₁ ++ W₂ ++ W₃) := by
    rw [h2, List.append_nil]
    exact (FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl sW₁).append
      (FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl sW₃)
  have s1 : S47.Short (ctxR s.val) (11 + 11) (seg g.X g.left.length (pwin w g tight).near) := by
    rw [← eUpper] at sUpper
    exact sUpper.infix (S71d.seg_sub _ le_rfl N3)
  have sM := mid_short11 (T := s.val) hX LN NE s1 s2
  apply seam12_of floor seam
  intro v' b hv' hb fb hbl
  have := sM b hb v' hv' fb
  omega

theorem seamL_rem (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (aL : ArmL w g) (naR : ¬ ArmR w g W₁ W₂ W₃ W₄)
    (h2 : W₂ = []) (f4 : FracPower a W₄)
    (v4 : cw11 w (c3 g W₁ W₂ W₃) < cw11 w (c4 g W₁ W₂ W₃ W₄))
    (hs : g.s₃ < w.q + 11*w.V.length) :
    CLONE.OneSeam11 w g P wd S a v := by
  intro A₀ B₀ x t y u Y Q seam
  have tight : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hX : g.X = g.left ++ g.middle ++ g.right := (pwin w g tight).fw.2.2.2.2.2.1.1
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have hlen : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  have pq : g.pp ≤ g.qq := (pwin w g tight).stretch.1.2.2.1
  have qX : g.qq ≤ g.X.length := (pwin w g tight).stretch.1.2.2.2.1
  have bs := b_le_s3 (pwin w g tight)
  change g.s₀ + g.sL.length + (g.qq - g.pp) ≤ g.s₃ at bs
  unfold ArmL at aL; unfold ArmR at naR
  simp only [AssemblyGeometry.ProductCuts.raw, AssemblyGeometry.ProductCuts.rawEnd, c0, c4, cutAt, Sp12E.mPos] at aL naR
  simp only [cw11, c3, c4, cutAt, Sp12E.mPos, clamp] at v4
  have LE : g.left.length ≤ g.left.length + W₁.length + W₂.length + W₃.length + W₄.length := by
    simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
  have nL : (pwin w g tight).near < g.left.length := by rw [near_eq w g tight]; exact A1 aL
  have FE0 := A2 aL LE naR
  have x3q := (A3 pq v4).2
  clear aL naR v4
  have far : (pwin w g tight).far = g.qq := by rw [far_eq w g tight]; omega
  have qE : g.qq ≤ g.left.length + g.middle.length := by omega
  have LQ : g.left.length ≤ g.qq := by omega
  have live : (pwin w g tight).near < (pwin w g tight).far := by omega
  have raw := (pwin w g tight).raw_short floor live
  rw [far] at raw
  have ha : a ∈ (ctxR s.val).Root := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := seam; exact ha
  have hal := (ax.root_primitive a ha).length_pos
  obtain ⟨g4, hg4, gl4, gr4⟩ := (pwin w g tight).raw_four floor
  have pl := (pwin w g tight).grid_place floor (j := g4) (K := 3) (by omega) gl4 gr4
  obtain ⟨ppf, fe, -⟩ := (pwin w g tight).bounds
  have len3 := length_pat (pwin w g tight).Y (pwin w g tight).w 3
  have ypos := ((pwin w g tight).patData floor).ypos
  have pos3 := Nat.mul_pos (by omega : 0 < 3) ypos
  have plo := pl.near_le
  have phi := pl.le_far
  have epp : (pwin w g tight).pp = g.pp := rfl
  rcases g.guards.1.1.1 with ⟨P', u', S', tr, side, hpos⟩ | hge
  swap
  · change w.q + 11*w.V.length ≤ g.s₃ at hge; omega
  have bf : g.pp < P'.length := by
    by_contra! bad
    rcases hpos with h | ⟨_, _, c, hc, fc⟩
    · rw [far] at phi
      omega
    · apply CLPREP.Sp11.not_fraction ax ((pwin w g tight).patData floor) (by decide : 1 ≤ 3) hc
      rw [← pl.spell]
      rw [far] at phi
      exact S47.frac_sub fc (S71d.seg_sub _ (by omega) phi)
  obtain ⟨after, sd⟩ := side bf
  have gap : S47.Short (ctxR s.val) 11 (seg g.X g.qq P'.length) :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl sd
  have e4 : seg g.X (g.left.length + W₁.length + W₂.length + W₃.length)
      (g.left.length + g.middle.length) = W₄ := by
    have := GapMid.seg_eq (C := g.X) (U := g.left ++ W₁ ++ W₂ ++ W₃) (M := W₄) (W := g.right)
      (by rw [hX, hMe]; simp only [List.append_assoc])
    rw [hlen]
    simpa only [List.length_append, Nat.add_assoc] using this
  have tl := tail_short11 (T := s.val) ax ha (f := g.left.length + W₁.length + W₂.length + W₃.length)
    x3q qE (by omega) (by rw [e4]; exact f4) tr.1 after gap
  have eM : seg g.X g.left.length (g.left.length + g.middle.length) = g.middle := GapMid.seg_eq hX
  have sM := GapMid.seg_append g.X LQ qE (by omega)
  apply seam12_of floor seam
  intro v' b hv' hb fb hbl
  rw [← eM, ← sM] at hv'
  obtain ⟨v₁, v₂, rfl, i1, i2⟩ := S44b.infix_append_split hv'
  have rUpper : S47.Short (ctxR s.val) 13 (seg g.X g.left.length g.qq) :=
    raw.infix (S71d.seg_sub _ nL.le le_rfl)
  have b1 := rUpper b hb v₁ i1 (S47.frac_sub fb ⟨[], v₂, by simp⟩)
  have b2 := i2.length_le
  rw [GapMid.length_seg g.X qE (by omega)] at b2
  rw [List.length_append]
  omega

end BurnsideOdd.CLONE
