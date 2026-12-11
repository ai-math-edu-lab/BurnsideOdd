import BurnsideOdd.Tau11.LayoutProtected_final

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLONE

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry CLPREP CLJOINT CLK7
open CLPROT (LeftRead11 RightRead11 OneArmRes11)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

def OneCond (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ ≤ 1 ∧
    ((natFlanks w g + natClips w g W₁ W₂ W₃ W₄ = 2 ∧ 0 < natPeriodic w g W₁ W₂ W₃ W₄ ∧
        0 < natSides w g W₁ W₂ W₃) ∨
      (natSides w g W₁ W₂ W₃ = 2 ∧ natPeriodic w g W₁ W₂ W₃ W₄ = 1))

theorem per_pos {W₁ W₂ W₃ W₄ : Wd m} (h : OneCond w g W₁ W₂ W₃ W₄) :
    0 < natPeriodic w g W₁ W₂ W₃ W₄ := by
  rcases h.2 with ⟨-, h, -⟩ | ⟨-, h⟩ <;> omega

theorem per_zero {W₁ W₂ W₃ W₄ : Wd m} (h2 : W₂ = []) (h4 : W₄ = []) :
    natPeriodic w g W₁ W₂ W₃ W₄ = 0 := by
  subst h2; subst h4
  simp [natPeriodic, c1, c2, c3, c4]

theorem shapeA_of_cond {P wd S a v W₁ W₂ W₃ W₄ : Wd m} (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (oc : OneCond w g W₁ W₂ W₃ W₄) :
    ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ := by
  have hp := per_pos w g oc
  rcases slot.2 with hA | hB3 | hB4 | hC
  · exact hA
  · obtain ⟨-, -, -, -, -, -, -, -, h2, h4, -⟩ := hB3
    rw [per_zero w g h2 h4] at hp; omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, h2, h4, -⟩ := hB4
    rw [per_zero w g h2 h4] at hp; omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h2, h4, -⟩ := hC
    rw [per_zero w g h2 h4] at hp; omega

theorem lf_of_per (t : Tight s.val w.V) {W₁ W₂ W₃ W₄ : Wd m}
    (hp : 0 < natPeriodic w g W₁ W₂ W₃ W₄) :
    (pwin w g t).l₀.length ≤ (pwin w g t).far := by
  have pq : g.pp ≤ g.qq := (pwin w g t).stretch.1.2.2.1
  unfold natPeriodic at hp
  change g.left.length ≤ g.pp + (min (w.q + 11*w.V.length) (g.s₀ + g.sL.length + (g.qq - g.pp)) -
    (g.s₀ + g.sL.length))
  by_cases h1 : cw11 w (c1 g W₁) < cw11 w (c2 g W₁ W₂)
  · simp only [cw11, c1, c2, cutAt, Sp12E.mPos, clamp] at h1; omega
  · by_cases h2 : cw11 w (c3 g W₁ W₂ W₃) < cw11 w (c4 g W₁ W₂ W₃ W₄)
    · simp only [cw11, c3, c4, cutAt, Sp12E.mPos, clamp] at h2; omega
    · simp only [h1, h2, if_false] at hp; omega

theorem mf_of_per (t : Tight s.val w.V) {W₁ W₂ W₃ W₄ : Wd m}
    (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (hp : 0 < natPeriodic w g W₁ W₂ W₃ W₄) :
    (pwin w g t).near ≤ (pwin w g t).l₀.length + (pwin w g t).mid.length := by
  have pq : g.pp ≤ g.qq := (pwin w g t).stretch.1.2.2.1
  unfold natPeriodic at hp
  change g.pp + (max w.q (g.s₀ + g.sL.length) - (g.s₀ + g.sL.length)) ≤ g.left.length + g.middle.length
  by_cases h1 : cw11 w (c1 g W₁) < cw11 w (c2 g W₁ W₂)
  · simp only [cw11, c1, c2, cutAt, Sp12E.mPos, clamp] at h1; omega
  · by_cases h2 : cw11 w (c3 g W₁ W₂ W₃) < cw11 w (c4 g W₁ W₂ W₃ W₄)
    · simp only [cw11, c3, c4, cutAt, Sp12E.mPos, clamp] at h2; omega
    · simp only [h1, h2, if_false] at hp; omega

theorem anchZeroL_one (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (hp : 0 < natPeriodic w g W₁ W₂ W₃ W₄)
    (rd : LeftRead11 w g) : ArmL w g → ¬ ClipL w g → cntL w g = 0 := by
  classical
  intro aL cL
  by_contra hne
  have tight : Tight s.val w.V := slot.1.2.1
  have lf := lf_of_per w g tight hp
  obtain ⟨A₀, D, tail, cA, hA, sD, nr⟩ := rd
  have fl : (pwin w g tight).q ≤ (pwin w g tight).c := by
    unfold ArmL at aL; unfold ClipL at cL
    change w.q ≤ g.s₀ + g.sL.length
    simp only [AssemblyGeometry.ProductCuts.raw] at aL cL; omega
  have core : CoreL (pwin w g tight) := by
    have sL := cntL_split w g tight
    by_cases hn : 0 < (pwin w g tight).nl
    · exact coreL_of_nl _ floor hn
    · split_ifs at sL with hMid
      · exact coreL_of_ten floor w g tight hMid
      · omega
  exact anchZero_left (pwin w g tight) odd floor fl core g.guards cA hA sD nr lf

theorem anchZeroR_one (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (hp : 0 < natPeriodic w g W₁ W₂ W₃ W₄)
    (rd : RightRead11 w g) :
    ArmR w g W₁ W₂ W₃ W₄ → ¬ ClipR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ = 0 := by
  classical
  intro aR cR
  by_contra hne
  have tight : Tight s.val w.V := slot.1.2.1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  have mf := mf_of_per w g tight hM hp
  obtain ⟨B₀, F, tail, cB, hB, sF, nr⟩ := rd
  have fr : (pwin w g tight).b ≤ (pwin w g tight).ev := by
    unfold ArmR at aR; unfold ClipR at cR
    change g.s₀ + g.sL.length + (g.qq - g.pp) ≤ w.q + 11*w.V.length
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at aR cR; omega
  have core : CoreR (pwin w g tight) := by
    have sR := cntR_split w g tight hM
    by_cases hMid : MMidR w g W₁ W₂ W₃ W₄
    · exact coreR_of_ten floor w g tight hM aR cR hMid
    · simp only [hMid, if_false] at sR
      exact coreR_of_nr _ floor (by omega)
  exact anchZero_right (pwin w g tight) odd floor fr core g.guards cB hB sF nr mf

def OneSeam11 (P wd S a v : Wd m) : Prop :=
  ∀ A₀ B₀ x t y u Y Q : Wd m,
    SeamEW s.val w.left w.side w.right g.X g.left g.middle g.right A₀ B₀ P x t wd S y u a v Y Q →
    12 * a.length ≤ x.length ∧ 12 * a.length ≤ y.length

theorem leftRead_x (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (sl : OneSeam11 w g P wd S a v)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) :
    LeftRead11 w g := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  have lgx := (sl A₀ B₀ x t' y u Y Q seam).1
  rcases CLPROT.lossL_of_shape11 ax sh with ⟨p, hP, sp⟩ |
      ⟨E₁, E₂, K₁, D₁, D₂, D₃, s', hP, triD, triE, hs, hsS, hsl, hW4, hR, hwl⟩
  · obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
    obtain ⟨restA, hrestA⟩ := pA
    have hA₀ : A₀ = g.left ++ [] ++ (p ++ x ++ (t' ++ restA)) := by
      rw [← hrestA, eA, hP]; simp only [List.append_assoc, List.append_nil]
    rw [hP] at hmax
    have nr := CLPROT.noread_pre11 ax rfl (rest := t' ++ restA) sp
      ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ hmax ha hfw lgx
    exact ⟨A₀, [], _, cA, hA₀, S47.short_nil ax (by decide), by rw [List.append_nil]; exact nr⟩
  · have hred : ∀ b ∈ (ctxR s.val).Root, L515.PwRed (ctxR s.val).inv b :=
      fun b hb => L515.PwRed.of_cycRed (RankR.ctxR_root_red s.val (by omega) (by omega) hb)
    obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
    obtain ⟨restA, hrestA⟩ := pA
    set inv := (ctxR s.val).inv with hinv
    have e3 : s' ++ S = (winv inv (K₁ ++ D₃) ++ E₂ ++ W₄) ++ S := by
      rw [hsS, hR]; simp only [List.append_assoc]
    have hs' := List.append_cancel_right e3
    have Kw : winv inv (K₁ ++ D₃) <:+: wd :=
      (show winv inv (K₁ ++ D₃) <+: s' from ⟨E₂ ++ W₄, by rw [hs']; simp only [List.append_assoc]⟩).isInfix.trans
        hs.isInfix
    have fK : FracPower (winv inv a) (K₁ ++ D₃) := by
      have := fracPower_winv inv (S47.frac_sub hfw Kw)
      rwa [winv_winv ax.inv_inv] at this
    have fK₁ : FracPower (winv inv a) K₁ := S47.frac_sub fK (List.prefix_append _ _).isInfix
    have lK : K₁.length ≤ s'.length := by
      have l1 := congrArg List.length hs'
      simp only [List.length_append, winv_length] at l1
      omega
    rw [Nat.add_mul, ctxR_τ] at hwl
    rw [ctxR_τ] at hsl
    have hmax' : (ctxR s.val).MaxOcc ((g.left ++ E₁) ++ (K₁ ++ D₁)) wd S := by
      rw [hP] at hmax; simpa only [List.append_assoc] using hmax
    have nr := CLPROT.noread_K11 ax rfl hred (rest := t' ++ restA) (CLPROT.side11 ax triD) hmax' ha hfw
      ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ lgx fK₁ (by omega)
    have hA₀ : A₀ = g.left ++ E₁ ++ (K₁ ++ (D₁ ++ (x ++ (t' ++ restA)))) := by
      rw [← hrestA, eA, hP]; simp only [List.append_assoc]
    exact ⟨A₀, E₁, _, cA, hA₀, CLPROT.side11 ax triE, nr⟩

theorem rightRead_y (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (sl : OneSeam11 w g P wd S a v)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) :
    RightRead11 w g := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨F, hF, sF⟩ := CLPROT.lossR_of_shapeA11 ax sh
  obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  have lgy := (sl A₀ B₀ x t' y u Y Q seam).2
  obtain ⟨-, cB, -, -, -, -, sB, -, -, -, eB, -, -, ha, hfw, hmax, hw, -⟩ := seam
  set inv := (ctxR s.val).inv with hinv
  obtain ⟨preB, hpreB⟩ := sB
  have hB₀ : winv inv B₀ = winv inv g.right ++ [] ++
      (winv inv F ++ winv inv y ++ (winv inv u ++ winv inv preB)) := by
    rw [← hpreB, eB, hF]; simp only [winv_append, List.append_assoc, List.append_nil]
  have hyw : winv inv y <+: winv inv wd := ⟨winv inv Q ++ winv inv x, by
    rw [hw]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 12 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have hmax' := ax.maxOcc_winv hmax
  have eS : winv inv S = winv inv g.right ++ winv inv F := by rw [hF, winv_append]
  rw [eS] at hmax'
  have sF' : S47.Short (ctxR s.val) 22 (winv inv F) :=
    CLPROT.short_mono11 (by norm_num) (LayLarge.short_winv s.val ax sF)
  exact ⟨B₀, [], _, cB, hB₀, S47.short_nil ax (by decide), by
    rw [List.append_nil]
    exact CLPROT.noread_pre11 ax rfl (rest := winv inv u ++ winv inv preB)
      sF' hyw hmax' (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'⟩

def OneClipL11 (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ClipL w g → cntL w g ≤ 3 ∧ (cntL w g = 3 → CLPREP.LE w)

def OneClipR11 (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ClipR w g W₁ W₂ W₃ W₄ →
    cntR w g W₁ W₂ W₃ W₄ ≤ 3 ∧ (cntR w g W₁ W₂ W₃ W₄ = 3 → CLPREP.REx w g W₁ W₂ W₃ W₄)

end BurnsideOdd.CLONE
