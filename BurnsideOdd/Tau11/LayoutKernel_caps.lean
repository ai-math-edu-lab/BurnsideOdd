import BurnsideOdd.Tau11.LayoutKernel_arm
import BurnsideOdd.Tau11.LayoutPrepared_unres

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry CLPREP

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem kernel_anchL (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) (arm : ArmL w g) (nc : ¬ ClipL w g) : cntL w g ≤ 2 :=
  anch_left odd floor w g tight arm nc

theorem kernel_anchR (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) {W₁ W₂ W₃ W₄ : Wd m}
    (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (arm : ArmR w g W₁ W₂ W₃ W₄) (nc : ¬ ClipR w g W₁ W₂ W₃ W₄) : cntR w g W₁ W₂ W₃ W₄ ≤ 2 :=
  anch_right odd floor w g tight hM arm nc

theorem kernel_clipL (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) (clip : ClipL w g) : cntL w g ≤ 5 ∧ (cntL w g = 5 → LE w) :=
  clip_left odd floor w g tight clip

theorem kernel_clipR (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) {W₁ W₂ W₃ W₄ : Wd m}
    (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (clip : ClipR w g W₁ W₂ W₃ W₄) :
    cntR w g W₁ W₂ W₃ W₄ ≤ 5 ∧ (cntR w g W₁ W₂ W₃ W₄ = 5 → REx w g W₁ W₂ W₃ W₄) :=
  clip_right odd floor w g tight hM clip

theorem kernel_protR (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) {W₁ W₂ W₃ W₄ B₀ : Wd m}
    (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (can : B₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can) (rb : g.right <:+ B₀)
    (clip : ClipR w g W₁ W₂ W₃ W₄)
    (opp : 1 < (pwin w g tight).nl ∨ (¬ (pwin w g tight).c < (pwin w g tight).q ∧ 0 < (pwin w g tight).nl))
    (noR : ¬ CLJOINT.Reader (ctxR s.val) (winv (ctxR s.val).inv B₀) (winv (ctxR s.val).inv g.right)) :
    cntR w g W₁ W₂ W₃ W₄ ≤ 3 ∧ (cntR w g W₁ W₂ W₃ W₄ = 3 → REx w g W₁ W₂ W₃ W₄) := by
  classical
  let d := pwin w g tight
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨pre, hpre⟩ := rb
  have rhs : d.inv B₀ = d.inv d.r₀ ++ [] ++ d.inv pre := by
    rw [← hpre]; simp [Sp11.PWin.inv, winv_append]; rfl
  have test := right_test_reader d odd floor can rhs (K := CLPROT.orr d + 1) le_rfl (Or.inr ⟨opp, noR⟩)
  have hnr : d.nr = (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 9
      (clamp w.q (w.q+11*w.V.length) (c4 g W₁ W₂ W₃ W₄))
      (clamp w.q (w.q+11*w.V.length) g.rawEnd)).card := by
    show (inside _ _ (11 - 2) (clamp _ _ (g.s₀ + g.sL.length + (WinLow.cut2 g.left g.middle g.pp g.qq - g.pp)))
      (clamp _ _ (g.s₀ + g.sL.length + (g.qq - g.pp)))).card = _
    rw [Sp12E.mPos_cut2 g.left g.middle W₁ W₂ W₃ W₄ hM]; rfl
  unfold ClipR at clip
  have db : d.ev < d.b := clip.2
  have orv : CLPROT.orr d = if RE w then 2 else 1 := by
    simp only [CLPROT.orr, CLUnprep.outer, if_pos db]; rfl
  have le := inside_le_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length) (c := c4 g W₁ W₂ W₃ W₄)
    (l := g.rawEnd)
  change cntR w g W₁ W₂ W₃ W₄ ≤ _ at le
  rw [← hnr] at le
  split_ifs at le with hMid
  · have mMid : MMidR w g W₁ W₂ W₃ W₄ := hMid
    have nRE : ¬ RE w := by
      rintro ⟨y, hy, b, hb, fr⟩
      have D := d.patData floor
      have yl : d.Y.length = w.V.length := List.length_rotate ..
      have l1 := length_pat d.Y d.w 1
      rw [yl] at l1
      have dw : d.w.length = w.mark.length := rfl
      have fits : d.start 9 + (Pat d.Y d.w 1).length ≤ d.ev := by
        have ds : d.start 9 = w.q + w.kr % w.V.length + 9*w.V.length := rfl
        have dev : d.ev = w.q + 11*w.V.length := rfl
        rw [ds, dev, l1, dw]; obtain ⟨_, h2⟩ := hMid; omega
      have sp := d.pat_spell floor fits
      apply Sp11.not_fraction ax D (le_refl 1) hb
      rw [← sp]
      apply S47.frac_sub fr (seg_sub _ ?_ ?_)
      · have ds : d.start 9 = w.q + w.kr % w.V.length + 9*w.V.length := rfl
        change y ≤ _ at hy; rw [ds]; omega
      · exact fits
    rw [if_neg nRE] at orv
    exact ⟨by omega, fun _ => Or.inr mMid⟩
  · split_ifs at orv with hre
    · exact ⟨by omega, fun _ => Or.inl hre⟩
    · exact ⟨by omega, fun h => by omega⟩

end BurnsideOdd.CLK7
