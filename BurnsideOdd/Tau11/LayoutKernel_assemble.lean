import BurnsideOdd.Tau11.LayoutKernel_joint
import BurnsideOdd.Tau11.LayoutKernel_anchone

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry CLPREP CLJOINT

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem coreR_of_ten (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (tight : Tight s.val w.V)
    {W₁ W₂ W₃ W₄ : Wd m} (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (ar : ArmR w g W₁ W₂ W₃ W₄) (nc : ¬ ClipR w g W₁ W₂ W₃ W₄) (hMid : MMidR w g W₁ W₂ W₃ W₄) :
    CoreR (pwin w g tight) := by
  let d := pwin w g tight
  have wp : 0 < w.mark.length := by
    have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have len := pat.t_le
    have pos := (ax.root_primitive _ pat.root).length_pos
    change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
    omega
  obtain ⟨h1, h2⟩ := hMid
  simp only [c4, cutAt, Sp12E.mPos, AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h1 h2
  have hx : g.left.length + W₁.length + W₂.length + W₃.length + W₄.length =
      g.left.length + g.middle.length := by omega
  rw [hx] at h1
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
  refine ⟨d.pp + (d.start 10 - d.c), ?_, ?_, ?_⟩
  · change max g.pp (g.left.length + g.middle.length) ≤
      g.pp + (w.q + w.kr % w.V.length + 10*w.V.length - (g.s₀ + g.sL.length))
    omega
  · change g.pp + (w.q + w.kr % w.V.length + 10*w.V.length - (g.s₀ + g.sL.length)) + w.mark.length ≤ g.qq
    omega
  · rw [← al]; exact sp

end BurnsideOdd.CLK7
