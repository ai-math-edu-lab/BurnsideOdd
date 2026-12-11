import BurnsideOdd.Tau11.LayoutKernel_core
import BurnsideOdd.Tau11.LayoutPrepared_threemarks
import BurnsideOdd.Tau11.LayoutProtected_main
import BurnsideOdd.Tau11.LayoutKernel_joint

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry CLPREP CLJOINT

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem wpos11 (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) : 0 < w.mark.length := by
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have len := pat.t_le
  have pos := (ax.root_primitive _ pat.root).length_pos
  change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
  omega

theorem coreL_of_ten (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V)
    (hMid : max w.q g.raw ≤ w.q + w.kr % w.V.length + 10*w.V.length ∧
      w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤ min (w.q + 11*w.V.length) (c0 g)) :
    CoreL (pwin w g tight) := by
  let d := pwin w g tight
  have wp := wpos11 floor w
  obtain ⟨h1, h2⟩ := hMid
  simp only [c0, cutAt, Sp12E.mPos, AssemblyGeometry.ProductCuts.raw] at h1 h2
  have pq : g.pp ≤ g.qq := d.stretch.1.2.2.1
  have lo : d.c ≤ d.start 10 := by
    change g.s₀ + g.sL.length ≤ w.q + w.kr % w.V.length + 10*w.V.length; omega
  have hi : d.start 10 + d.w.length ≤ d.b := by
    change w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤ g.s₀ + g.sL.length + (g.qq - g.pp)
    omega
  have fits : d.start 10 + (Pat d.Y d.w 0).length ≤ d.ev := by
    rw [length_pat]
    change w.q + w.kr % w.V.length + 10*w.V.length + (0*d.Y.length + w.mark.length) ≤ w.q + 11*w.V.length
    omega
  have sp := d.pat_spell floor fits
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at sp
  have al := d.align lo hi
  refine ⟨d.pp + (d.start 10 - d.c), Nat.le_add_right _ _, ?_, by rw [← al]; exact sp⟩
  change g.pp + (w.q + w.kr % w.V.length + 10*w.V.length - (g.s₀ + g.sL.length)) + w.mark.length ≤
    min g.qq g.left.length
  omega

theorem vis_two (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (tight : Tight s.val w.V)
    {W₁ W₂ W₃ W₄ : Wd m} (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (hl : ArmL w g) (hr : ArmR w g W₁ W₂ W₃ W₄) :
    (pwin w g tight).l₀.length ≤ (pwin w g tight).far ∧
      (pwin w g tight).near ≤ (pwin w g tight).l₀.length + (pwin w g tight).mid.length := by
  have pq : g.pp ≤ g.qq := (pwin w g tight).stretch.1.2.2.1
  have hlen : g.left.length + W₁.length + W₂.length + W₃.length + W₄.length =
      g.left.length + g.middle.length := by omega
  unfold ArmL at hl
  unfold ArmR at hr
  simp only [AssemblyGeometry.ProductCuts.raw, AssemblyGeometry.ProductCuts.rawEnd, c0, c4, cutAt, Sp12E.mPos, hlen] at hl hr
  change g.left.length ≤ g.pp + (min (w.q + 11*w.V.length) (g.s₀ + g.sL.length + (g.qq - g.pp)) -
      (g.s₀ + g.sL.length)) ∧
    g.pp + (max w.q (g.s₀ + g.sL.length) - (g.s₀ + g.sL.length)) ≤ g.left.length + g.middle.length
  omega

theorem anchOneReader_prep (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) : AnchOneReader w g P wd S a v W₁ W₂ W₃ W₄ := by
  classical
  intro two sh A₀ B₀ x t y u Y Q seam
  have tight : Tight s.val w.V := slot.1.2.1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  have wp := wpos11 floor w
  obtain ⟨al, ar⟩ := CLPROT.arms_of_two w g two
  obtain ⟨lf, mf⟩ := vis_two w g tight hM al ar
  obtain ⟨cA, cB, -, -, -, pA, sB, -, -, eA, eB, lP, rS, -⟩ := seam
  have la : g.left <+: A₀ := lP.trans (List.IsPrefix.trans ⟨x ++ t, by rw [eA, List.append_assoc]⟩ pA)
  have rb : g.right <:+ B₀ := rS.trans (List.IsSuffix.trans ⟨u ++ y, by rw [eB]⟩ sB)
  refine ⟨fun aL cL one => ?_, fun aR cR one => ?_⟩
  · have fl : (pwin w g tight).q ≤ (pwin w g tight).c := by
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
    exact anchReader_left (pwin w g tight) odd floor fl core g.guards cA la lf
  · have fr : (pwin w g tight).b ≤ (pwin w g tight).ev := by
      unfold ArmR at aR; unfold ClipR at cR
      change g.s₀ + g.sL.length + (g.qq - g.pp) ≤ w.q + 11*w.V.length
      simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at aR cR; omega
    have core : CoreR (pwin w g tight) := by
      have sR := cntR_split w g tight hM
      by_cases hMid : MMidR w g W₁ W₂ W₃ W₄
      · exact coreR_of_ten floor w g tight hM aR cR hMid
      · simp only [if_neg hMid] at sR
        exact coreR_of_nr _ floor (by omega)
    exact anchReader_right (pwin w g tight) odd floor fr core g.guards cB rb mf

theorem twoArmJoint11 (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) : TwoArmJoint w g P wd S a v W₁ W₂ W₃ W₄ :=
  twoArmJoint_of_anchOne odd floor w g slot (anchOneReader_prep odd floor w g slot)

theorem anchZeroL_cuts (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (rd : CLPROT.LeftRead11 w g) : ArmL w g → ¬ ClipL w g → cntL w g = 0 := by
  classical
  intro aL cL
  by_contra hne
  have tight : Tight s.val w.V := slot.1.2.1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  obtain ⟨al, ar⟩ := CLPROT.arms_of_two w g two
  obtain ⟨lf, mf⟩ := vis_two w g tight hM al ar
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

theorem anchZeroR_cuts (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (rd : CLPROT.RightRead11 w g) :
    ArmR w g W₁ W₂ W₃ W₄ → ¬ ClipR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ = 0 := by
  classical
  intro aR cR
  by_contra hne
  have tight : Tight s.val w.V := slot.1.2.1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  obtain ⟨al, ar⟩ := CLPROT.arms_of_two w g two
  obtain ⟨lf, mf⟩ := vis_two w g tight hM al ar
  obtain ⟨B₀, F, tail, cB, hB, sF, nr⟩ := rd
  have fr : (pwin w g tight).b ≤ (pwin w g tight).ev := by
    unfold ArmR at aR; unfold ClipR at cR
    change g.s₀ + g.sL.length + (g.qq - g.pp) ≤ w.q + 11*w.V.length
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at aR cR; omega
  have core : CoreR (pwin w g tight) := by
    have sR := cntR_split w g tight hM
    by_cases hMid : MMidR w g W₁ W₂ W₃ W₄
    · exact coreR_of_ten floor w g tight hM aR cR hMid
    · simp only [if_neg hMid] at sR
      exact coreR_of_nr _ floor (by omega)
  exact anchZero_right (pwin w g tight) odd floor fr core g.guards cB hB sF nr mf

theorem anchZero11_of (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (trace : natArms w g W₁ W₂ W₃ W₄ = 2 →
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ →
      LossStageNs.RightTrace s.val (k+1+1) a wd S g.right) :
    CLPROT.AnchZero11 w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro two sh
  refine ⟨anchZeroL_cuts odd floor w g slot two (CLPROT.leftRead_of_shape11 w g floor slot two sh), ?_⟩
  have rr : CLPROT.RightRead11 w g := by
    rcases sh with hA | hB
    · exact CLPROT.rightRead_of_shape11 w g floor slot two (Or.inl hA)
    · exact CLPROT.rightRead_of_shape11 w g floor slot two (Or.inr ⟨hB, trace two hB⟩)
  exact anchZeroR_cuts odd floor w g slot two rr

end BurnsideOdd.CLK7
