import BurnsideOdd.Tau11.LayoutOneCore_main

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLSEAM

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E AssemblyGeometry CLPREP CLK7 CLONE

section Words

variable {m n k : ℕ} {T : TowerFull m n 11 0 (k : ℕ∞)}

theorem low_rem (ax : (ctxR T).Axioms) {Y Z P w S a v L₀ D₁ D₂ D₃ v' E₁ E₂ E₃ R₀ : Wd m}
    (tg : S47h.TurnG (ctxR T) Y Z P w S a v)
    (T2 : (ctxR T).Type2 P S v L₀ D₁ D₂ D₃ v' E₁ E₂ E₃ R₀) :
    n * a.length < w.length + v'.length + 22 * a.length ∧
      ∃ b ∈ (ctxR T).Root, b.length = a.length ∧ FracPower b v' := by
  have ha := tg.root
  have hap := (ax.root_primitive a ha).length_pos
  have sD2 : (ctxR T).Side D₂ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inl rfl)⟩
  have sE1 : (ctxR T).Side E₁ := ⟨E₁, E₂, E₃, T2.triE, Or.inl rfl⟩
  have lv : v.length = D₂.length + v'.length + E₁.length := by
    rw [T2.hv]; simp only [List.length_append]
  rcases tg.compl with hv | hv
  · have hvl := hv.length
    have hb := ax.root_inv a ha
    have hbl : (winv (ctxR T).inv a).length = a.length := winv_length _ _
    have hvb : v <+: (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten :=
      ⟨_, hv.append_winv⟩
    have hvf : FracPower (winv (ctxR T).inv a) v := ⟨(ctxR T).n, hvb.isInfix⟩
    have lD2 : D₂.length < (ctxR T).S * a.length := by
      have := CanAlt.frac_in_side ax sD2 hb (S47.frac_sub hvf ⟨[], v' ++ E₁, by
        rw [T2.hv]; simp only [List.nil_append, List.append_assoc]⟩) (List.infix_refl _)
      rwa [hbl] at this
    have lE1 : E₁.length < (ctxR T).S * a.length := by
      have := CanAlt.frac_in_side ax sE1 hb (S47.frac_sub hvf ⟨D₂ ++ v', [], by
        rw [T2.hv]; simp only [List.append_nil]⟩) (List.infix_refl _)
      rwa [hbl] at this
    change w.length + v.length = n * a.length at hvl
    change D₂.length < 11 * a.length at lD2
    change E₁.length < 11 * a.length at lE1
    exact ⟨by omega, winv (ctxR T).inv a, hb, hbl, S47.frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
  · obtain ⟨hw, N, hN⟩ := hv
    have hvf : FracPower a v := ⟨N, hN.isInfix⟩
    have hwl : w.length = (ctxR T).n * a.length + v.length := by
      rw [hw, List.length_append, length_flatten_replicate]
    change w.length = n * a.length + v.length at hwl
    exact ⟨by omega, a, ha, rfl, S47.frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩

theorem seam12_of_w82 (hn : 413 ≤ n) {A'' E B'' Z L M R P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW T A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q)
    (hw82 : n * a.length < w.length + 82 * a.length) :
    12 * a.length ≤ x.length ∧ 12 * a.length ≤ y.length := by
  have ax : (ctxR T).Axioms := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, eZ, -, -, -, -, -, ha, hfw, -, hw, hQ, -, lx, ly, -, -, -⟩ := seam
  have hal := (ax.root_primitive a ha).length_pos
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 4 * 11 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have qw : ((n * a.length : ℕ) : ℚ) < (w.length : ℚ) + 82 * a.length := by exact_mod_cast hw82
  have qQ : (Q.length : ℚ) < 44 * a.length := by exact_mod_cast (by omega : Q.length < 44 * a.length)
  have qwl : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have h413 : (413 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) < a.length := by exact_mod_cast hal
  push_cast at lx ly qw
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have h' : (x.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith
  · by_contra h
    push Not at h
    have h' : (y.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith

theorem head_short11 (ax : (ctxR T).Axioms) {X P' u' S' b : Wd m} {f pp e : ℕ}
    (hb : b ∈ (ctxR T).Root) (fp : f ≤ pp) (pe : pp < e) (eX : e ≤ X.length)
    (hW : FracPower b (seg X f e))
    (occ : (ctxR T).LongOcc 58 X P' u' S') (stop : P'.length + u'.length ≤ pp)
    (gap : S47.Short (ctxR T) 11 (seg X (P'.length + u'.length) pp)) :
    pp - f < 23 * b.length := by
  obtain ⟨hX, hmax, a', ha', fu, big⟩ := occ
  have hbl := (ax.root_primitive b hb).length_pos
  have hal' := (ax.root_primitive a' ha').length_pos
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have g1 : pp - max f (P'.length + u'.length) < 11 * b.length := by
    have sub : seg X (max f (P'.length + u'.length)) pp <:+: seg X (P'.length + u'.length) pp :=
      S71d.seg_sub X (le_max_right _ _) le_rfl
    have fr : FracPower b (seg X (max f (P'.length + u'.length)) pp) :=
      S47.frac_sub hW (S71d.seg_sub X (le_max_left _ _) pe.le)
    have := gap b hb _ sub fr
    rwa [GapMid.length_seg X (by omega) (by omega)] at this
  by_cases fE : P'.length + u'.length ≤ f
  · rw [max_eq_left fE] at g1; omega
  rw [max_eq_right (by omega)] at g1
  have eu : seg X P'.length (P'.length + u'.length) = u' := GapMid.seg_eq hX
  have eS : seg X (P'.length + u'.length) X.length = S' := by
    have := GapMid.seg_eq (C := X) (U := P' ++ u') (M := S') (W := []) (by rw [hX]; simp)
    rw [lX]; simpa only [List.length_append] using this
  let h := max f P'.length
  have su := GapMid.seg_append X (show P'.length ≤ h by omega)
    (show h ≤ P'.length + u'.length by omega) (show P'.length + u'.length ≤ X.length by omega)
  rw [eu] at su
  have sS := GapMid.seg_append X (show P'.length + u'.length ≤ P'.length + u'.length + 1 by omega)
    (show P'.length + u'.length + 1 ≤ X.length by omega) le_rfl
  rw [eS] at sS
  have qne : seg X (P'.length + u'.length) (P'.length + u'.length + 1) ≠ [] := by
    intro h0
    have := GapMid.length_seg X (show P'.length + u'.length ≤ P'.length + u'.length + 1 by omega)
      (show P'.length + u'.length + 1 ≤ X.length by omega)
    rw [h0] at this; simp at this
  have hmax' : (ctxR T).MaxOcc P' (seg X P'.length h ++ seg X h (P'.length + u'.length))
      (seg X (P'.length + u'.length) (P'.length + u'.length + 1) ++
        seg X (P'.length + u'.length + 1) X.length) := by
    rw [su, sS]; exact hmax
  have fu' : FracPower a' (seg X P'.length h ++ seg X h (P'.length + u'.length)) := by
    rw [su]; exact fu
  have fq' : FracPower b (seg X h (P'.length + u'.length) ++
      seg X (P'.length + u'.length) (P'.length + u'.length + 1)) := by
    rw [GapMid.seg_append X (show h ≤ P'.length + u'.length by omega)
      (show P'.length + u'.length ≤ P'.length + u'.length + 1 by omega)
      (show P'.length + u'.length + 1 ≤ X.length by omega)]
    exact S47.frac_sub hW (S71d.seg_sub X (by omega) (by omega))
  have key := (ax.overlap_lt hmax' qne ha' fu' hb fq').2
  rw [ctxR_τ, GapMid.length_seg X (show h ≤ P'.length + u'.length by omega)
    (show P'.length + u'.length ≤ X.length by omega)] at key
  have m1 := Nat.mul_le_mul_left (11+1) (Nat.min_le_left a'.length b.length)
  have m2 := Nat.mul_le_mul_left (11+1) (Nat.min_le_right a'.length b.length)
  by_cases fP : P'.length ≤ f
  · have : h = f := max_eq_left fP
    omega
  · have : h = P'.length := max_eq_right (by omega)
    omega

end Words

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

theorem guardR_of {W₁ W₂ W₃ W₄ : Wd m} (oc : OneCond w g W₁ W₂ W₃ W₄)
    (naR : ¬ ArmR w g W₁ W₂ W₃ W₄) (nv3 : ¬ cw11 w (c2 g W₁ W₂) < cw11 w (c3 g W₁ W₂ W₃)) :
    g.s₃ < w.q + 11*w.V.length := by
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have eraw : g.raw = g.s₀ + g.sL.length := rfl
  unfold ArmR at naR
  rcases oc.2 with ⟨h, -, -⟩ | ⟨h, -⟩
  · unfold natFlanks natClips at h
    by_contra hs
    simp only [hs, if_false] at h
    split_ifs at h <;> omega
  · unfold natSides at h
    simp only [nv3, if_false] at h
    split_ifs at h <;> omega

theorem guardL_of {W₁ W₂ W₃ W₄ : Wd m} (oc : OneCond w g W₁ W₂ W₃ W₄)
    (naL : ¬ ArmL w g) (nv1 : ¬ cw11 w (c0 g) < cw11 w (c1 g W₁)) (bs : g.rawEnd ≤ g.s₃) :
    w.q < g.s₀ := by
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have eraw : g.raw = g.s₀ + g.sL.length := rfl
  unfold ArmL at naL
  rcases oc.2 with ⟨h, -, -⟩ | ⟨h, -⟩
  · unfold natFlanks natClips at h
    by_contra hs
    simp only [hs, if_false] at h
    split_ifs at h <;> omega
  · unfold natSides at h
    simp only [nv1, if_false] at h
    split_ifs at h <;> omega

theorem vis_W2 {W₁ W₂ W₃ W₄ : Wd m} (oc : OneCond w g W₁ W₂ W₃ W₄) (h4 : W₄ = []) :
    cw11 w (c1 g W₁) < cw11 w (c2 g W₁ W₂) := by
  have hp := per_pos w g oc
  have e34 : c3 g W₁ W₂ W₃ = c4 g W₁ W₂ W₃ W₄ := by subst h4; simp [c3, c4]
  unfold natPeriodic at hp
  rw [← e34] at hp
  by_contra h
  simp only [h, lt_irrefl, if_false] at hp

theorem seamS1L_of (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) : SeamS1L w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro oc aL h4 nv3
  have naR := notR_of_one w g oc.1 aL
  have hs := guardR_of w g oc naR nv3
  have v2 := vis_W2 w g oc h4
  intro A₀ B₀ x t y u Y Q seam
  have tight : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨D₁, D₂, E₁, E₂, T2, -, -⟩ : ∃ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right ∧
      g.middle = W₁ ++ W₂ ++ W₃ ∧ W₄ = [] := by
    rcases shapeA_of_cond w g slot oc with ⟨-, -, -, -, -, h1, -, h3, -⟩ | h | ⟨-, -, -, -, -, h4', -⟩
    · have := sides_pos w g oc
      rw [side_zero w g h1 h3] at this; omega
    · exact h
    · exact absurd h4 h4'
  have tg := seam.2.2.2.2.2.2.2.2.1
  obtain ⟨lo, b, hb, hbl, fb⟩ := low_rem ax tg T2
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
  simp only [cw11, c1, c2, cutAt, Sp12E.mPos, clamp] at v2
  have LE : g.left.length ≤ g.left.length + W₁.length + W₂.length + W₃.length + W₄.length := by
    simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
  have nL : (pwin w g tight).near < g.left.length := by rw [near_eq w g tight]; exact A1 aL
  have FE0 := A2 aL LE naR
  have i2q := (A3 pq v2).2
  clear aL naR v2
  have far : (pwin w g tight).far = g.qq := by rw [far_eq w g tight]; omega
  have qE : g.qq ≤ g.left.length + g.middle.length := by omega
  have live : (pwin w g tight).near < (pwin w g tight).far := by omega
  have raw := (pwin w g tight).raw_short floor live
  rw [far] at raw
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
  have e2 : seg g.X (g.left.length + W₁.length) (g.left.length + W₁.length + W₂.length) = W₂ := by
    have := GapMid.seg_eq (C := g.X) (U := g.left ++ W₁) (M := W₂) (W := W₃ ++ W₄ ++ g.right)
      (by rw [hX, hMe]; simp only [List.append_assoc])
    simpa only [List.length_append] using this
  have fW : FracPower b (seg g.X (g.left.length + W₁.length) (g.left.length + W₁.length + W₂.length)) := by
    rw [e2]; exact fb
  have hbp := (ax.root_primitive b hb).length_pos
  have rUpper : S47.Short (ctxR s.val) 13 (seg g.X g.left.length g.qq) :=
    raw.infix (S71d.seg_sub _ nL.le le_rfl)
  have W2b : W₂.length < 36 * a.length := by
    rw [← hbl]
    by_cases jq : g.left.length + W₁.length + W₂.length ≤ g.qq
    · have := rUpper b hb _ (S71d.seg_sub _ (by omega) jq) fW
      rw [GapMid.length_seg g.X (by omega) (by omega)] at this
      omega
    · have tl := tail_short11 (T := s.val) ax hb (f := g.left.length + W₁.length)
        i2q (by omega) (by omega) fW tr.1 after gap
      have fv : FracPower b (seg g.X (g.left.length + W₁.length) g.qq) :=
        S47.frac_sub fW (S71d.seg_sub _ le_rfl (by omega))
      have := rUpper b hb _ (S71d.seg_sub _ (by omega) le_rfl) fv
      rw [GapMid.length_seg g.X (by omega) (by omega)] at this
      omega
  exact seam12_of_w82 floor seam (by omega)

theorem seamS1R_of (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) : SeamS1R w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro oc aR h4 nv1
  have tight : Tight s.val w.V := slot.1.2.1
  have naL := notL_of_one w g oc.1 aR
  have hq := guardL_of w g oc naL nv1 (b_le_s3 (pwin w g tight))
  have v2 := vis_W2 w g oc h4
  intro A₀ B₀ x t y u Y Q seam
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨D₁, D₂, E₁, E₂, T2, -, -⟩ : ∃ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right ∧
      g.middle = W₁ ++ W₂ ++ W₃ ∧ W₄ = [] := by
    rcases shapeA_of_cond w g slot oc with ⟨-, -, -, -, -, h1, -, h3, -⟩ | h | ⟨-, -, -, -, -, h4', -⟩
    · have := sides_pos w g oc
      rw [side_zero w g h1 h3] at this; omega
    · exact h
    · exact absurd h4 h4'
  have tg := seam.2.2.2.2.2.2.2.2.1
  obtain ⟨lo, b, hb, hbl, fb⟩ := low_rem ax tg T2
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hX : g.X = g.left ++ g.middle ++ g.right := (pwin w g tight).fw.2.2.2.2.2.1.1
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have hlen : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  have pq : g.pp ≤ g.qq := (pwin w g tight).stretch.1.2.2.1
  have qX : g.qq ≤ g.X.length := (pwin w g tight).stretch.1.2.2.2.1
  unfold ArmL at naL; unfold ArmR at aR
  simp only [AssemblyGeometry.ProductCuts.raw, AssemblyGeometry.ProductCuts.rawEnd, c0, c4, cutAt, Sp12E.mPos] at naL aR
  simp only [cw11, c1, c2, cutAt, Sp12E.mPos, clamp] at v2
  have LE : g.left.length ≤ g.left.length + W₁.length + W₂.length + W₃.length + W₄.length := by
    simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
  have LN0 := A5 pq naL aR LE
  have j2p := (A4 pq v2).2
  have EF0 := A6 pq aR
  clear naL aR v2
  have nearpp : (pwin w g tight).near = g.pp := by rw [near_eq w g tight]; omega
  have EF : g.left.length + g.middle.length ≤ (pwin w g tight).far := by rw [far_eq w g tight]; omega
  have live : (pwin w g tight).near < (pwin w g tight).far := by omega
  have raw := (pwin w g tight).raw_short floor live
  rw [nearpp] at raw
  rcases g.guards.1.1.2 with ⟨P', u', S', E₂', tr, side, eqS⟩ | hle
  swap
  · change g.s₀ ≤ w.q at hle; omega
  have hl := congrArg List.length tr.1.1
  rw [eqS] at hl
  simp only [List.length_append, List.length_drop] at hl
  have stop : P'.length + u'.length + E₂'.length = g.pp := by omega
  have old : seg g.X (P'.length + u'.length) g.pp = E₂' := by
    have := GapMid.seg_eq (C := g.X) (U := P' ++ u') (M := E₂') (W := g.X.drop g.pp)
      (tr.1.1.trans (by rw [eqS]; simp only [List.append_assoc]))
    rw [← stop]; simpa only [List.length_append] using this
  have gap : S47.Short (ctxR s.val) 11 (seg g.X (P'.length + u'.length) g.pp) :=
    old ▸ FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl (Or.inr ⟨E₂', side, List.infix_refl _⟩)
  have e2 : seg g.X (g.left.length + W₁.length) (g.left.length + W₁.length + W₂.length) = W₂ := by
    have := GapMid.seg_eq (C := g.X) (U := g.left ++ W₁) (M := W₂) (W := W₃ ++ W₄ ++ g.right)
      (by rw [hX, hMe]; simp only [List.append_assoc])
    simpa only [List.length_append] using this
  have fW : FracPower b (seg g.X (g.left.length + W₁.length) (g.left.length + W₁.length + W₂.length)) := by
    rw [e2]; exact fb
  have hbp := (ax.root_primitive b hb).length_pos
  have rUpper : S47.Short (ctxR s.val) 13 (seg g.X g.pp (g.left.length + g.middle.length)) :=
    raw.infix (S71d.seg_sub _ le_rfl EF)
  have W2b : W₂.length < 36 * a.length := by
    rw [← hbl]
    by_cases ip : g.pp ≤ g.left.length + W₁.length
    · have := rUpper b hb _ (S71d.seg_sub _ ip (by omega)) fW
      rw [GapMid.length_seg g.X (by omega) (by omega)] at this
      omega
    · have hd := head_short11 (T := s.val) ax hb (f := g.left.length + W₁.length) (pp := g.pp)
        (by omega) j2p (by omega) fW tr.1 (by omega) gap
      have fv : FracPower b (seg g.X g.pp (g.left.length + W₁.length + W₂.length)) :=
        S47.frac_sub fW (S71d.seg_sub _ (by omega) le_rfl)
      have := rUpper b hb _ (S71d.seg_sub _ le_rfl (by omega)) fv
      rw [GapMid.length_seg g.X (by omega) (by omega)] at this
      omega
  exact seam12_of_w82 floor seam (by omega)

end BurnsideOdd.CLSEAM
