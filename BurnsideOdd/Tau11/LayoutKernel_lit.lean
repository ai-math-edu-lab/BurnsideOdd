import BurnsideOdd.Tau11.LayoutKernel_recut
import BurnsideOdd.Tau11.LayoutProtected_literal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry
open CLPREP (Slot natArms ArmL ArmR c0D c4D cntLD cntRD ClipLD ClipRD MMidRD natArmsD)
open CLPROT (ArmLD ArmRD TenLD)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem anchZeroLit11_of (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) :
    CLPROT.AnchZeroLit11 w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro hX hw two0 twoR
  have t : Tight s.val w.V := slot.1.2.1
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have wp := wpos11 floor w
  obtain ⟨al, ar⟩ := CLPROT.arms_of_two w g two0
  have vis := CLPROT.arms_vis w g t hM al ar
  have strictO := CLPROT.strict_of_armR w g t hM ar
  obtain ⟨alR, arR⟩ := CLPROT.arms_of_twoD w g twoR
  have pq : g.pp ≤ g.qq := (CLPROT.pw w g t).stretch.1.2.2.1
  have hEq : CLPROT.EcG P [] v [] [] < (CLPROT.pw w g t).qq := by
    have h := arR; unfold ArmRD at h
    rw [CLPROT.c4D_eq w g t rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change CLPROT.EcG P [] v [] [] < g.qq
    simp only [CLPROT.EcG, List.length_nil, Nat.add_zero] at h ⊢
    dsimp only [CLPROT.pw] at h
    omega
  have lfar : CLPROT.EcG P [] v [] [] ≤ (CLPROT.pw w g t).far := by
    have h := arR; unfold ArmRD at h
    rw [CLPROT.c4D_eq w g t rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change CLPROT.EcG P [] v [] [] ≤ g.pp + (min (w.q + 11*w.V.length)
      (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length))
    simp only [CLPROT.EcG, List.length_nil, Nat.add_zero] at h ⊢
    dsimp only [CLPROT.pw] at h
    omega
  have nearL : (CLPROT.pw w g t).near < (P).length := by
    have h := alR; unfold ArmLD at h
    rw [CLPROT.c0D_eq w g t] at h
    simp only [AssemblyGeometry.ProductCuts.raw] at h
    change g.pp + (max w.q (g.s₀ + g.sL.length) - (g.s₀ + g.sL.length)) < (P).length
    dsimp only [CLPROT.pw] at h
    omega
  have hLE : (P).length ≤ CLPROT.EcG P [] v [] [] := by
    simp only [CLPROT.EcG]; omega
  have lz : P <+: (CLPROT.pw w g t).X :=
    ⟨v ++ S, by rw [show (CLPROT.pw w g t).X = g.X from rfl, hX, List.append_assoc]⟩
  have hR : (CLPROT.pw w g t).X = (P ++ [] ++ v ++
      [] ++ []) ++ S := by change g.X = _; rw [hX]; simp only [List.append_nil]
  have hEc : CLPROT.EcG P [] v [] [] + (S).length = (CLPROT.pw w g t).X.length := by
    rw [hR]; simp only [CLPROT.EcG, List.length_append, List.length_nil]
  have hl0 : (CLPROT.pw w g t).pp < (CLPROT.pw w g t).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  refine ⟨fun aL cL => ?_, fun aR cR => ?_⟩
  · by_contra hne
    obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := CLPROT.leftReadLit w g floor slot hw
    have fl : (CLPROT.pw w g t).q ≤ (CLPROT.pw w g t).c := by
      unfold ArmLD at aL; unfold ClipLD at cL
      change w.q ≤ g.s₀ + g.sL.length
      simp only [AssemblyGeometry.ProductCuts.raw] at aL cL; omega
    have core : CoreLG (CLPROT.pw w g t) (P).length := by
      obtain ⟨c1, c2⟩ := CLPROT.cntLD_le w g t (P)
      by_cases ten : TenLD w g (P)
      · exact coreLG_of_ten floor w g t ten
      · have hn := c2 ten
        obtain ⟨p, pl, room⟩ := CLPROT.left_place_gen (CLPROT.pw w g t) floor (Lc := (P).length) (K := 0) (by omega)
        have e0 : Pat (CLPROT.pw w g t).Y (CLPROT.pw w g t).w 0 = (CLPROT.pw w g t).w := by
          simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
        have sp := pl.spell
        have hf := pl.le_far
        have hn' := pl.near_le
        rw [e0] at sp hf room
        obtain ⟨ppf, fe, qe⟩ := (CLPROT.pw w g t).bounds
        exact ⟨p, by omega, by omega, sp⟩
    exact anchZero_leftG (CLPROT.pw w g t) odd floor fl hl0 lz core g.guards cA hA₀ sD nrd (by omega)
  · by_contra hne
    obtain ⟨B₀, F, tail, cB, hB₀, sF, nrd⟩ := CLPROT.rightReadLit w g floor slot hw
    have fr : (CLPROT.pw w g t).b ≤ (CLPROT.pw w g t).ev := by
      unfold ArmRD at aR; unfold ClipRD at cR
      change g.s₀ + g.sL.length + (g.qq - g.pp) ≤ w.q + 11*w.V.length
      simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at aR cR; omega
    have eE : (CLPROT.pw w g t).X.length - (S).length = CLPROT.EcG P [] v [] [] := by
      omega
    have core : CoreRG (CLPROT.pw w g t) ((CLPROT.pw w g t).X.length - (S).length) := by
      rw [eE]
      obtain ⟨c1, c2⟩ := CLPROT.cntRD_le w g t (L' := P) (W₁ := [])
        (W₂ := v) (W₃ := []) (W₄ := []) (Ec := CLPROT.EcG P [] v [] []) rfl
      by_cases ten : MMidRD w g (P) ([]) (v)
          ([]) []
      · exact coreRG_of_ten floor w g t rfl hEq.le ten
      · have hn := c2 ten
        obtain ⟨p, pl, after⟩ := CLPROT.right_place_gen (CLPROT.pw w g t) floor (Ec := CLPROT.EcG P [] v [] []) (K := 0) hEq.le (by omega)
        have e0 : Pat (CLPROT.pw w g t).Y (CLPROT.pw w g t).w 0 = (CLPROT.pw w g t).w := by
          simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
        have sp := pl.spell
        have hf := pl.le_far
        have hn' := pl.near_le
        rw [e0] at sp hf
        obtain ⟨ppf, fe, qe⟩ := (CLPROT.pw w g t).bounds
        exact ⟨p, by omega, by omega, sp⟩
    exact anchZero_rightG (CLPROT.pw w g t) odd floor fr hR strictO core g.guards cB hB₀ sF nrd (by omega)

end BurnsideOdd.CLK7
