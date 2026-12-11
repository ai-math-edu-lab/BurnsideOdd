import BurnsideOdd.Tau11.LayoutPrepared_reduceD
import BurnsideOdd.Tau11.LayoutPrepared_recut
import BurnsideOdd.Tau11.LayoutPrepared_threemarks

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry

section
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

abbrev recutL {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (D₁ W₁ : Wd m) : Wd m := g.left ++ P719.lcp W₁ D₁
abbrev recut1 (D₁ D₂ W₁ : Wd m) : Wd m := P719.dM W₁ D₁ D₂
abbrev recut2 (D₁ D₂ E₁ W₁ W₂ W₃ : Wd m) : Wd m := P719.dQ W₁ D₁ D₂ ++ W₂ ++ P719.lcp W₃ E₁
abbrev recut3 (E₁ E₂ W₃ : Wd m) : Wd m := P719.dM W₃ E₁ E₂
abbrev recutR {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (E₁ E₂ W₃ : Wd m) : Wd m := P719.dQ W₃ E₁ E₂ ++ g.right

def SaturatedD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArmsD w g L' W₁ W₂ W₃ W₄ = 2 ∧ natFlanks w g + natClipsD w g L' W₁ W₂ W₃ W₄ = 2 ∧
    natSidesD w g L' W₁ W₂ W₃ = 2 ∧ natPeriodicD w g L' W₁ W₂ W₃ W₄ = 1 ∧
    natMarksD w g L' W₁ W₂ W₃ W₄ = 2 * natClipsD w g L' W₁ W₂ W₃ W₄

def TwoArmProtectR (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
    g.middle = W₁ ++ W₂ ++ W₃ → W₄ = [] →
    natArmsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 2 →
    natMarksD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ≤
      2 * natClipsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []

def SatType2R (Sat : SatP m n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
    g.middle = W₁ ++ W₂ ++ W₃ → W₄ = [] →
    SaturatedD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
    Sat k s w g

end

section
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem dslot_recut (floor : 413 ≤ n) {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w}
    {P wd S a v W₁ W₂ W₃ W₄ D₁ D₂ E₁ E₂ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (ty : (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right)
    (hM : g.middle = W₁ ++ W₂ ++ W₃) :
    DSlot w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
      (recutR g E₁ E₂ W₃) := by
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, B₀, x, t₀, y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  obtain ⟨-,-,-,-,-,-,-,hZ,tg,-⟩ := seam
  obtain ⟨dec, s1, s3, f2, f4⟩ := type2_recut ax tg (by rw [hZ, hM]) ty
  exact ⟨dec, s1, s3, f2, f4, Or.inr rfl⟩

theorem arms_recut {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w}
    {W₁ W₂ W₃ D₁ D₂ E₁ E₂ : Wd m} :
    natArms w g W₁ W₂ W₃ [] = 2 →
    natArmsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 2 := by
  intro h
  have d1 := P719.decomp W₁ D₁ D₂
  have d3 := P719.decomp W₃ E₁ E₂
  have l1 := congrArg List.length d1
  have l3 := congrArg List.length d3
  simp only [List.length_append] at l1 l3
  have lo : c0 g ≤ c0D g (recutL g D₁ W₁) := by
    unfold c0 c0D cutAt
    exact mPos_mono (by simp only [recutL, List.length_append]; omega)
  have hi : c4D g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ≤
      c4 g W₁ W₂ W₃ [] := by
    unfold c4 c4D cutAt
    exact mPos_mono (by simp only [recutL, recut1, recut2, recut3, List.length_append, List.length_nil]; omega)
  unfold natArms at h
  unfold natArmsD
  split_ifs at h ⊢ <;> omega

end

set_option maxHeartbeats 1600000 in
theorem caps_at {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)} {Sat : SatP m n} (floor : 413 ≤ n)
    {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w} {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (un : UnresCaps w g W₁ W₂ W₃ W₄)
    (one : OneArmProtect w g W₁ W₂ W₃ W₄) (two : TwoArmProtect w g P wd S a v W₁ W₂ W₃ W₄)
    (joint : TwoArmJoint w g P wd S a v W₁ W₂ W₃ W₄) (sat : Saturation Sat w g P wd S a v W₁ W₂ W₃ W₄) :
    Caps (natFlanks w g) (natClips w g W₁ W₂ W₃ W₄) (natArms w g W₁ W₂ W₃ W₄)
      (natSides w g W₁ W₂ W₃) (natPeriodic w g W₁ W₂ W₃ W₄) (natMarks w g W₁ W₂ W₃ W₄)
      (Sat (k+1) s w g) := by
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have wpos : 0 < w.mark.length := by
    have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have len := pat.t_le
    have pos := (ax.root_primitive _ pat.root).length_pos
    change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
    omega
  have noL : ¬ ArmL w g → cntL w g = 0 := fun h => inside_empty wpos (not_lt.mp h)
  have noR : ¬ ArmR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ = 0 := fun h =>
    inside_empty wpos (not_lt.mp h)
  have cAL : ClipL w g → ArmL w g := fun h => by
    unfold ClipL at h; unfold ArmL; omega
  have cAR : ClipR w g W₁ W₂ W₃ W₄ → ArmR w g W₁ W₂ W₃ W₄ := fun h => by
    unfold ClipR at h; unfold ArmR; omega
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClips w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g) ∧ (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄) := pair
  obtain ⟨xA, yA, eA, hxA, hyA, iA, jA⟩ : ∃ x y, natArms w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ArmL w g) ∧ (y = 1 ↔ ArmR w g W₁ W₂ W₃ W₄) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natCharge w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g ∧ LE w ∧ 0 < cntL w g) ∧
      (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄ ∧ REx w g W₁ W₂ W₃ W₄ ∧ 0 < cntR w g W₁ W₂ W₃ W₄) := pair
  have eM : natMarks w g W₁ W₂ W₃ W₄ =
      cntL w g + cntR w g W₁ W₂ W₃ W₄ - natCharge w g W₁ W₂ W₃ W₄ := rfl
  have kL : xK ≤ cntL w g := by
    by_cases h : xK = 1
    · have := (iK.mp h).2.2; omega
    · omega
  have kR : yK ≤ cntR w g W₁ W₂ W₃ W₄ := by
    by_cases h : yK = 1
    · have := (jK.mp h).2.2; omega
    · omega
  have uL : natArms w g W₁ W₂ W₃ W₄ ≤ 1 → cntL w g - xK ≤ 2*xA + 2*xC := fun few => by
    have un' := un few
    by_cases ha : ArmL w g
    · have a1 := iA.mpr ha
      by_cases hc : ClipL w g
      · have c1 := iC.mpr hc
        obtain ⟨b5, e5⟩ := un'.2.1 hc
        by_cases h5 : cntL w g = 5
        · have := iK.mpr ⟨hc, e5 h5, by omega⟩; omega
        · omega
      · have := un'.1 ha hc
        omega
    · have := noL ha; omega
  have uR : natArms w g W₁ W₂ W₃ W₄ ≤ 1 → cntR w g W₁ W₂ W₃ W₄ - yK ≤ 2*yA + 2*yC := fun few => by
    have un' := un few
    by_cases ha : ArmR w g W₁ W₂ W₃ W₄
    · have a1 := jA.mpr ha
      by_cases hc : ClipR w g W₁ W₂ W₃ W₄
      · have c1 := jC.mpr hc
        obtain ⟨b5, e5⟩ := un'.2.2.2 hc
        by_cases h5 : cntR w g W₁ W₂ W₃ W₄ = 5
        · have := jK.mpr ⟨hc, e5 h5, by omega⟩; omega
        · omega
      · have := un'.2.2.1 ha hc
        omega
    · have := noR ha; omega
  have pL : ProtL w g → cntL w g - xK ≤ 2*xC := fun pr => by
    by_cases ha : ArmL w g
    · by_cases hc : ClipL w g
      · have c1 := iC.mpr hc
        obtain ⟨b3, e3⟩ := pr.2 hc
        by_cases h3 : cntL w g = 3
        · have := iK.mpr ⟨hc, e3 h3, by omega⟩; omega
        · omega
      · have := pr.1 ha hc
        omega
    · have := noL ha; omega
  have pR : ProtR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ - yK ≤ 2*yC := fun pr => by
    by_cases ha : ArmR w g W₁ W₂ W₃ W₄
    · by_cases hc : ClipR w g W₁ W₂ W₃ W₄
      · have c1 := jC.mpr hc
        obtain ⟨b3, e3⟩ := pr.2 hc
        by_cases h3 : cntR w g W₁ W₂ W₃ W₄ = 3
        · have := jK.mpr ⟨hc, e3 h3, by omega⟩; omega
        · omega
      · have := pr.1 ha hc
        omega
    · have := noR ha; omega
  obtain ⟨xS, yS, eS, hxS, hyS, iS, jS⟩ : ∃ x y, natSides w g W₁ W₂ W₃ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ cw11 w (c0 g) < cw11 w (c1 g W₁)) ∧
      (y = 1 ↔ cw11 w (c2 g W₁ W₂) < cw11 w (c3 g W₁ W₂ W₃)) := pair
  obtain ⟨xP, yP, eP, hxP, hyP, iP, jP⟩ : ∃ x y, natPeriodic w g W₁ W₂ W₃ W₄ = x + y ∧
      x ≤ 1 ∧ y ≤ 1 ∧ (x = 1 ↔ cw11 w (c1 g W₁) < cw11 w (c2 g W₁ W₂)) ∧
      (y = 1 ↔ cw11 w (c3 g W₁ W₂ W₃) < cw11 w (c4 g W₁ W₂ W₃ W₄)) := pair
  have s1 : W₁ = [] → xS = 0 := fun h => by
    subst h
    simp only [c0, c1, List.length_nil, Nat.add_zero, lt_self_iff_false, iff_false] at iS
    omega
  have s3 : W₃ = [] → yS = 0 := fun h => by
    subst h
    simp only [c2, c3, List.length_nil, Nat.add_zero, lt_self_iff_false, iff_false] at jS
    omega
  have p2 : W₂ = [] → xP = 0 := fun h => by
    subst h
    simp only [c1, c2, List.length_nil, Nat.add_zero, lt_self_iff_false, iff_false] at iP
    omega
  have p4 : W₄ = [] → yP = 0 := fun h => by
    subst h
    simp only [c3, c4, List.length_nil, Nat.add_zero, lt_self_iff_false, iff_false] at jP
    omega
  have b3 : ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ →
      natPeriodic w g W₁ W₂ W₃ W₄ = 0 := fun ⟨_,_,_,_,_,_,_,_,h2,h4,_⟩ => by
    have := p2 h2; have := p4 h4; omega
  have b4 : (ShapeB4 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeC (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) →
      natSides w g W₁ W₂ W₃ ≤ 1 ∧ natPeriodic w g W₁ W₂ W₃ W₄ = 0 := by
    intro hs
    have nil : W₁ = [] ∧ W₂ = [] ∧ W₄ = [] := by
      rcases hs with ⟨_,_,_,_,_,_,_,_,_,h1,h2,h4,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,h1,h2,h4,_⟩
      · exact ⟨h1, h2, h4⟩
      · exact ⟨h1, h2, h4⟩
    have := s1 nil.1; have := p2 nil.2.1; have := p4 nil.2.2
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro few
    refine ⟨by have := uL few; have := uR few; omega, fun h1 h2 h3 => ?_, fun h1 h2 => ?_⟩
    · have := one few (Or.inl ⟨h1, h2, h3⟩); omega
    · have := one few (Or.inr ⟨h1, h2⟩); omega
  · intro two2
    rcases slot.2 with sh | sh | sh | sh
    · exact Or.inl (two two2 (Or.inl sh))
    · exact Or.inl (two two2 (Or.inr sh))
    · have := joint two2 (Or.inl sh); have := b4 (Or.inl sh); right; omega
    · have := joint two2 (Or.inr sh); have := b4 (Or.inr sh); right; omega
  · intro two2 fe s2 j1 m2
    have w1 : W₁ ≠ [] := fun h => by have := s1 h; omega
    have w3 : W₃ ≠ [] := fun h => by have := s3 h; omega
    rcases slot.2 with sh | sh | sh | sh
    · exact sat sh w1 w3 two2 fe s2 j1 m2
    · have := b3 sh; omega
    · have := b4 (Or.inl sh); omega
    · have := b4 (Or.inr sh); omega

end BurnsideOdd.CLPREP
