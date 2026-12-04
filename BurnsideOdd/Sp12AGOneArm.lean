import BurnsideOdd.Sp12AGSeam
import BurnsideOdd.Sp12VMatched
import BurnsideOdd.Sp12WFinal2
import BurnsideOdd.Sp12QFinal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AG

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P
  Sp12W

def PrepOneArmG (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    Guards s.val (s.val.dec (k+1+1)) A'' E B'' V L X s₀ s₃ pp qq →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    ((ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) →
      (¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length →
        VisL s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ s₀ pp qq S₀ →
        ¬ VisR s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ ≤ 3 ∧
        (armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = 3 →
          LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm))) ∧
    (ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
      (¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ →
        VisR s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
        ¬ VisL s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ s₀ pp qq S₀ →
        armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 3 ∧
        (armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 3 →
          RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr)))

section Window

variable {m n r : ℕ}

theorem oneArm_left (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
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
    d.nl ≤ 3 ∧ (d.nl = 3 → d.leftEnd) := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have o2 : d.ol ≤ 2 := Sp12Q.outer_le _ _
  have o1 : ¬ d.leftEnd → d.ol ≤ 1 := fun h => Sp12Q.outer_le_one _ h
  by_cases h2 : d.nl ≤ 2
  · exact ⟨by omega, fun h => by omega⟩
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
  obtain ⟨p, pl, room⟩ := d.left_place hn (K := 1) (by omega)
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
    · apply not_fraction ax (d.patData hn) (le_rfl : 1 ≤ 1) hc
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
  obtain ⟨A₁, D, tail, cA, eqA, sD, nr⟩ := leftRead_of_shapeX hn seam lgx sh
  have b := Sp12W.Win.left_testW d odd hn cA eqA (le_rfl : d.ol+1 ≤ d.ol+1) (by omega)
    (Win.blk_left_farG d hn tr after sd anch live le_rfl) sD nr
  refine ⟨by omega, fun h3 => ?_⟩
  by_contra ne; have := o1 ne; omega

theorem oneArm_right (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (g : Guards d.T d.dec d.left d.middle d.right d.V d.L d.X d.s₀ d.s₃ d.pp d.qq)
    (hs : d.q < d.s₀)
    (vr : VisR d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (nvl : ¬ VisL d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.s₀ d.pp d.qq d.S₀)
    (mf : MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄ d.s₀ d.pp d.qq d.S₀)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) :
    d.nr ≤ 3 ∧ (d.nr = 3 → d.rightEnd) := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have o2 : d.orr ≤ 2 := Sp12Q.outer_le _ _
  have o1 : ¬ d.rightEnd → d.orr ≤ 1 := fun h => Sp12Q.outer_le_one _ h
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
  have anch : d.q ≤ d.c := by dsimp only [Sp12P.Window.c]; omega
  obtain ⟨m1, -, -⟩ := mf
  obtain ⟨nr0, lp, pw1, emq, emf⟩ := oneR_arith (w1 := W₁.length) pq (by omega) nvl vr m1 anch
  have near : d.near = d.pp := nr0
  have emfar : d.l₀.length + d.mid.length ≤ d.far := emf
  have live : d.near < d.far := by omega
  rcases g.2 with ⟨P₁, u₁, S₂, E₂, tr, side, eqS⟩ | hle
  swap
  · change d.s₀ ≤ d.q at hle; omega
  have hlen := congrArg List.length tr.1.1
  rw [eqS] at hlen
  simp only [List.length_append, List.length_drop] at hlen
  have stop : P₁.length + u₁.length + E₂.length = d.pp := by omega
  have old : seg d.X (P₁.length + u₁.length) d.pp = E₂ := by
    apply S71d.seg_eq (P := P₁ ++ u₁) (Q := d.X.drop d.pp)
    · simpa only [List.append_assoc, eqS] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  have gap : S47.Short (ctxR d.T) 12 (seg d.X (P₁.length + u₁.length) d.pp) :=
    old ▸ FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl (Or.inr ⟨E₂, side, List.infix_refl _⟩)
  have e1 : seg d.X d.l₀.length (d.l₀.length + W₁.length) = W₁ := by
    have := GapMid.seg_eq (C := d.X) (U := d.l₀) (M := W₁) (W := W₂ ++ W₃ ++ W₄ ++ d.r₀)
      (by rw [hX, hMW]; simp only [List.append_assoc])
    exact this
  have s1 : S47.Short (ctxR d.T) 12 (seg d.X d.l₀.length d.pp) := by
    have := FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl sW₁
    rw [← e1] at this
    exact this.infix (S71d.seg_sub _ le_rfl (by omega))
  have s2 : S47.Short (ctxR d.T) 14 (seg d.X d.pp (d.l₀.length + d.mid.length)) :=
    (d.raw_short hn live).infix (S71d.seg_sub _ near.le emfar)
  have sM := mid_short2 (T := d.T) hX (s := d.pp) lp (by omega) s1 s2
  have ha : a ∈ (ctxR d.T).Root := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := seam; exact ha
  have hal := (ax.root_primitive a ha).length_pos
  have hv : ∀ v' b, v' <:+: d.mid → b ∈ (ctxR d.T).Root → FracPower b v' → b.length = a.length →
      v'.length < 39 * a.length := by
    intro v' b hv' hb fb hbl
    have := sM b hb v' hv' fb
    omega
  obtain ⟨-, lgy⟩ := seamUpper_of hn seam hv
  obtain ⟨F, hF, sF⟩ := Sp12Q.lossR_of_shapeA d hn sh
  have b := protect_rightWX odd hn seam lgy (by omega) hF sF (le_rfl : d.orr+1 ≤ d.orr+1)
    (Win.blk_right_farG d hn tr (by omega) gap anch live le_rfl)
  refine ⟨by omega, fun h3 => ?_⟩
  by_contra ne; have := o1 ne; omega

end Window

theorem prepOneArmG {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) : PrepOneArmG m n := by
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot g fl vm
  let d : Sp12P.Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  refine ⟨fun sh hA hs vl nvr => ?_, fun sh hA hs vr nvl => ?_⟩
  · have mf : MidFull s.val (s.val.dec (r+1+1)) left mid right V L l₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀ := by
      rcases vm with h | h
      · exact absurd h.2 nvr
      · exact h
    exact oneArm_left d odd hn slot g hs vl nvr mf sh
  · have mf : MidFull s.val (s.val.dec (r+1+1)) left mid right V L l₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀ := by
      rcases vm with h | h
      · exact absurd h.1 nvl
      · exact h
    exact oneArm_right d odd hn slot g hs vr nvl mf sh

end BurnsideOdd.Sp12AG
