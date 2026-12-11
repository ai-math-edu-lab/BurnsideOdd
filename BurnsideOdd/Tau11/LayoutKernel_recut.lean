import BurnsideOdd.Tau11.LayoutKernel_inner
import BurnsideOdd.Tau11.LayoutProtected_protR

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry
open CLPREP (Slot natArms ArmL ArmR c0D c4D cntLD cntRD ClipLD ClipRD MMidRD natArmsD recutL recut1
  recut2 recut3 recutR dslot_recut)
open CLPROT (ArmLD ArmRD TenLD EcR)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem coreLG_of_ten (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (t : Tight s.val w.V) {L' : Wd m} (ten : TenLD w g L') : CoreLG (CLPROT.pw w g t) L'.length := by
  let d := CLPROT.pw w g t
  have wp := wpos11 floor w
  obtain ⟨h1, h2⟩ := ten
  rw [CLPROT.c0D_eq w g t] at h2
  simp only [CLPROT.zf, AssemblyGeometry.ProductCuts.raw] at h1 h2
  have pq : g.pp ≤ g.qq := d.stretch.1.2.2.1
  change w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤
    min (w.q + 11*w.V.length) (g.s₀ + (g.sL.length + (max g.pp (min L'.length g.qq) - g.pp))) at h2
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
    min g.qq L'.length
  omega

theorem coreRG_of_ten (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (t : Tight s.val w.V) {L' W₁ W₂ W₃ W₄ : Wd m} {Ec : ℕ}
    (hE : L'.length + W₁.length + W₂.length + W₃.length + W₄.length = Ec) (hEq : Ec ≤ g.qq)
    (ten : MMidRD w g L' W₁ W₂ W₃ W₄) : CoreRG (CLPROT.pw w g t) Ec := by
  let d := CLPROT.pw w g t
  have wp := wpos11 floor w
  obtain ⟨h1, h2⟩ := ten
  rw [CLPROT.c4D_eq w g t hE] at h1
  simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h2
  have pq : g.pp ≤ g.qq := d.stretch.1.2.2.1
  change max w.q (g.s₀ + g.sL.length + (max g.pp (min Ec g.qq) - g.pp)) ≤
    w.q + w.kr % w.V.length + 10*w.V.length at h1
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
  refine ⟨d.pp + (d.start 10 - d.c), ?_, ?_, by rw [← al]; exact sp⟩
  · change max g.pp Ec ≤ g.pp + (w.q + w.kr % w.V.length + 10*w.V.length - (g.s₀ + g.sL.length))
    omega
  · change g.pp + (w.q + w.kr % w.V.length + 10*w.V.length - (g.s₀ + g.sL.length)) + w.mark.length ≤ g.qq
    omega

theorem anchZeroR11_of (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two0 : natArms w g W₁ W₂ W₃ W₄ = 2) :
    CLPROT.AnchZeroR11 w g P S v W₁ W₂ W₃ := by
  intro D₁ D₂ E₁ E₂ ty hM3 twoR
  have hMs : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have W4 : W₄ = [] := by
    have h := congrArg List.length (hM3.symm.trans hMs)
    simp only [List.length_append] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst W4
  have t : Tight s.val w.V := slot.1.2.1
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ [] := hMs
  have wp := wpos11 floor w
  obtain ⟨al, ar⟩ := CLPROT.arms_of_two w g two0
  have vis := CLPROT.arms_vis w g t hM al ar
  have strictO := CLPROT.strict_of_armR w g t hM ar
  obtain ⟨alR, arR⟩ := CLPROT.arms_of_twoD w g twoR
  obtain ⟨dec, -⟩ := dslot_recut floor slot ty hM3
  have pq : g.pp ≤ g.qq := (CLPROT.pw w g t).stretch.1.2.2.1
  have hEq : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < (CLPROT.pw w g t).qq := by
    have h := arR; unfold ArmRD at h
    rw [CLPROT.c4D_eq w g t rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < g.qq
    simp only [EcR, List.length_nil, Nat.add_zero] at h ⊢
    dsimp only [CLPROT.pw] at h
    omega
  have lfar : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ ≤ (CLPROT.pw w g t).far := by
    have h := arR; unfold ArmRD at h
    rw [CLPROT.c4D_eq w g t rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ ≤ g.pp + (min (w.q + 11*w.V.length)
      (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length))
    simp only [EcR, List.length_nil, Nat.add_zero] at h ⊢
    dsimp only [CLPROT.pw] at h
    omega
  have nearL : (CLPROT.pw w g t).near < (recutL g D₁ W₁).length := by
    have h := alR; unfold ArmLD at h
    rw [CLPROT.c0D_eq w g t] at h
    simp only [AssemblyGeometry.ProductCuts.raw] at h
    change g.pp + (max w.q (g.s₀ + g.sL.length) - (g.s₀ + g.sL.length)) < (recutL g D₁ W₁).length
    dsimp only [CLPROT.pw] at h
    omega
  have hLE : (recutL g D₁ W₁).length ≤ EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ := by
    simp only [EcR]; omega
  have lz : recutL g D₁ W₁ <+: (CLPROT.pw w g t).X :=
    ⟨recut1 D₁ D₂ W₁ ++ recut2 D₁ D₂ E₁ W₁ W₂ W₃ ++ recut3 E₁ E₂ W₃ ++ [] ++ recutR g E₁ E₂ W₃,
      by rw [show (CLPROT.pw w g t).X = g.X from rfl, dec]; simp only [List.append_assoc]⟩
  have hR : (CLPROT.pw w g t).X = (recutL g D₁ W₁ ++ recut1 D₁ D₂ W₁ ++ recut2 D₁ D₂ E₁ W₁ W₂ W₃ ++
      recut3 E₁ E₂ W₃ ++ []) ++ recutR g E₁ E₂ W₃ := by change g.X = _; rw [dec]
  have hEc : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ + (recutR g E₁ E₂ W₃).length = (CLPROT.pw w g t).X.length := by
    rw [hR]; simp only [EcR, List.length_append]
  have hl0 : (CLPROT.pw w g t).pp < (CLPROT.pw w g t).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  refine ⟨fun aL cL => ?_, fun aR cR => ?_⟩
  · by_contra hne
    obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := CLPROT.leftReadR w g floor slot two0 ty
    have fl : (CLPROT.pw w g t).q ≤ (CLPROT.pw w g t).c := by
      unfold ArmLD at aL; unfold ClipLD at cL
      change w.q ≤ g.s₀ + g.sL.length
      simp only [AssemblyGeometry.ProductCuts.raw] at aL cL; omega
    have core : CoreLG (CLPROT.pw w g t) (recutL g D₁ W₁).length := by
      obtain ⟨c1, c2⟩ := CLPROT.cntLD_le w g t (recutL g D₁ W₁)
      by_cases ten : TenLD w g (recutL g D₁ W₁)
      · exact coreLG_of_ten floor w g t ten
      · have hn := c2 ten
        obtain ⟨p, pl, room⟩ := CLPROT.left_place_gen (CLPROT.pw w g t) floor (Lc := (recutL g D₁ W₁).length) (K := 0) (by omega)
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
    obtain ⟨B₀, F, tail, cB, hB₀, sF, nrd⟩ := CLPROT.rightReadR w g floor slot two0 ty
    have fr : (CLPROT.pw w g t).b ≤ (CLPROT.pw w g t).ev := by
      unfold ArmRD at aR; unfold ClipRD at cR
      change g.s₀ + g.sL.length + (g.qq - g.pp) ≤ w.q + 11*w.V.length
      simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at aR cR; omega
    have eE : (CLPROT.pw w g t).X.length - (recutR g E₁ E₂ W₃).length = EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ := by
      omega
    have core : CoreRG (CLPROT.pw w g t) ((CLPROT.pw w g t).X.length - (recutR g E₁ E₂ W₃).length) := by
      rw [eE]
      obtain ⟨c1, c2⟩ := CLPROT.cntRD_le w g t (L' := recutL g D₁ W₁) (W₁ := recut1 D₁ D₂ W₁)
        (W₂ := recut2 D₁ D₂ E₁ W₁ W₂ W₃) (W₃ := recut3 E₁ E₂ W₃) (W₄ := []) (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) rfl
      by_cases ten : MMidRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)
          (recut3 E₁ E₂ W₃) []
      · exact coreRG_of_ten floor w g t rfl hEq.le ten
      · have hn := c2 ten
        obtain ⟨p, pl, after⟩ := CLPROT.right_place_gen (CLPROT.pw w g t) floor (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) (K := 0) hEq.le (by omega)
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
