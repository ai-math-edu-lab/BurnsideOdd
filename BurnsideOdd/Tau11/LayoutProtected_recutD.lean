import BurnsideOdd.Tau11.LayoutProtected_gen
import BurnsideOdd.Tau11.LayoutProtected_main
import BurnsideOdd.Tau11.LayoutPrepared_type2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cutAt c0D c4D cntLD cntRD ClipLD ClipRD MMidRD RExD natArmsD natClipsD natMarksD
  natChargeD inside_clamp_le pair)

section D

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (t : Tight s.val w.V)

def ArmLD (L' : Wd m) : Prop := max w.q g.raw < min (w.q + 11*w.V.length) (c0D g L')
def ArmRD (L' W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  max w.q (c4D g L' W₁ W₂ W₃ W₄) < min (w.q + 11*w.V.length) g.rawEnd
def TenLD (L' : Wd m) : Prop := max w.q g.raw ≤ zf w 10 ∧
  zf w 10 + w.mark.length ≤ min (w.q + 11*w.V.length) (c0D g L')

theorem c0D_eq (L' : Wd m) :
    c0D g L' = (pw w g t).s₀ + ((pw w g t).S₀.length + (max (pw w g t).pp (min L'.length (pw w g t).qq) - (pw w g t).pp)) := by
  simp only [c0D, cutAt, CLPREP.cutAt, Sp12E.mPos, pw, Nat.add_assoc]

theorem c4D_eq {L' W₁ W₂ W₃ W₄ : Wd m} {Ec : ℕ}
    (hE : L'.length + W₁.length + W₂.length + W₃.length + W₄.length = Ec) :
    c4D g L' W₁ W₂ W₃ W₄ = (pw w g t).s₀ + (pw w g t).S₀.length + (max (pw w g t).pp (min Ec (pw w g t).qq) - (pw w g t).pp) := by
  simp only [c4D, CLPREP.cutAt, Sp12E.mPos, pw, hE]

theorem nlG_eq (L' : Wd m) : nlG (pw w g t) L'.length = (Sp12D.inside (zf w) w.mark.length 9
    (clamp w.q (w.q + 11*w.V.length) g.raw) (clamp w.q (w.q + 11*w.V.length) (c0D g L'))).card := by
  rw [c0D_eq w g t]; rfl

theorem nrG_eq {L' W₁ W₂ W₃ W₄ : Wd m} {Ec : ℕ}
    (hE : L'.length + W₁.length + W₂.length + W₃.length + W₄.length = Ec) :
    nrG (pw w g t) Ec = (Sp12D.inside (zf w) w.mark.length 9
    (clamp w.q (w.q + 11*w.V.length) (c4D g L' W₁ W₂ W₃ W₄))
    (clamp w.q (w.q + 11*w.V.length) g.rawEnd)).card := by
  rw [c4D_eq w g t hE]; rfl

theorem nlG_le_cntLD (floor : 413 ≤ n) (L' : Wd m) : nlG (pw w g t) L'.length ≤ cntLD w g L' := by
  rw [nlG_eq w g t]; exact inside_clamp_le (by norm_num) (wpos floor w)

theorem nrG_le_cntRD (floor : 413 ≤ n) {L' W₁ W₂ W₃ W₄ : Wd m} {Ec : ℕ}
    (hE : L'.length + W₁.length + W₂.length + W₃.length + W₄.length = Ec) :
    nrG (pw w g t) Ec ≤ cntRD w g L' W₁ W₂ W₃ W₄ := by
  rw [nrG_eq w g t hE]; exact inside_clamp_le (by norm_num) (wpos floor w)

theorem cntLD_le (L' : Wd m) : cntLD w g L' ≤ nlG (pw w g t) L'.length + 1 ∧
    (¬ TenLD w g L' → cntLD w g L' ≤ nlG (pw w g t) L'.length) := by
  have h := inside_ten (z := zf w) (ℓ := w.mark.length) (q := w.q) (e := w.q + 11*w.V.length)
    (a := g.raw) (b := c0D g L')
  rw [← nlG_eq w g t] at h
  change cntLD w g L' ≤ _ at h
  split_ifs at h with hh
  · exact ⟨by omega, fun hn => absurd hh hn⟩
  · exact ⟨by omega, fun _ => by omega⟩

theorem cntRD_le {L' W₁ W₂ W₃ W₄ : Wd m} {Ec : ℕ}
    (hE : L'.length + W₁.length + W₂.length + W₃.length + W₄.length = Ec) :
    cntRD w g L' W₁ W₂ W₃ W₄ ≤ nrG (pw w g t) Ec + 1 ∧
      (¬ MMidRD w g L' W₁ W₂ W₃ W₄ → cntRD w g L' W₁ W₂ W₃ W₄ ≤ nrG (pw w g t) Ec) := by
  have h := inside_ten (z := zf w) (ℓ := w.mark.length) (q := w.q) (e := w.q + 11*w.V.length)
    (a := c4D g L' W₁ W₂ W₃ W₄) (b := g.rawEnd)
  rw [← nrG_eq w g t hE] at h
  change cntRD w g L' W₁ W₂ W₃ W₄ ≤ _ at h
  split_ifs at h with hh
  · exact ⟨by omega, fun hn => absurd hh hn⟩
  · exact ⟨by omega, fun _ => by omega⟩

theorem c0D_le_c4D {L' W₁ W₂ W₃ W₄ : Wd m} : c0D g L' ≤ c4D g L' W₁ W₂ W₃ W₄ := by
  simp only [c0D, c4D, CLPREP.cutAt, Sp12E.mPos]; omega

theorem cntRD_zero_of_ten (floor : 413 ≤ n) {L' W₁ W₂ W₃ W₄ : Wd m} (ten : TenLD w g L') :
    cntRD w g L' W₁ W₂ W₃ W₄ = 0 :=
  inside_empty_after (zf_mono w) (wpos floor w) (by
    have := le_trans ten.2 (min_le_right _ _)
    have := c0D_le_c4D w g (L' := L') (W₁ := W₁) (W₂ := W₂) (W₃ := W₃) (W₄ := W₄)
    simp only [zf] at *; omega)

theorem joint_of_protD (floor : 413 ≤ n) {L' W₁ W₂ W₃ W₄ : Wd m}
    (pl : (ArmLD w g L' → ¬ ClipLD w g L' → cntLD w g L' = 0) ∧
      (ClipLD w g L' → cntLD w g L' ≤ 3 ∧ (cntLD w g L' = 3 → CLPREP.LE w)))
    (pr : (ArmRD w g L' W₁ W₂ W₃ W₄ → ¬ ClipRD w g L' W₁ W₂ W₃ W₄ → cntRD w g L' W₁ W₂ W₃ W₄ = 0) ∧
      (ClipRD w g L' W₁ W₂ W₃ W₄ → cntRD w g L' W₁ W₂ W₃ W₄ ≤ 3 ∧
        (cntRD w g L' W₁ W₂ W₃ W₄ = 3 → RExD w g L' W₁ W₂ W₃ W₄))) :
    natMarksD w g L' W₁ W₂ W₃ W₄ ≤ 2 * natClipsD w g L' W₁ W₂ W₃ W₄ := by
  have wp := wpos floor w
  have noL : ¬ ArmLD w g L' → cntLD w g L' = 0 := fun h => Sp12D.inside_empty wp (not_lt.mp h)
  have noR : ¬ ArmRD w g L' W₁ W₂ W₃ W₄ → cntRD w g L' W₁ W₂ W₃ W₄ = 0 := fun h =>
    Sp12D.inside_empty wp (not_lt.mp h)
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClipsD w g L' W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipLD w g L') ∧ (y = 1 ↔ ClipRD w g L' W₁ W₂ W₃ W₄) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natChargeD w g L' W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipLD w g L' ∧ CLPREP.LE w ∧ 0 < cntLD w g L') ∧
      (y = 1 ↔ ClipRD w g L' W₁ W₂ W₃ W₄ ∧ RExD w g L' W₁ W₂ W₃ W₄ ∧ 0 < cntRD w g L' W₁ W₂ W₃ W₄) := pair
  have eM : natMarksD w g L' W₁ W₂ W₃ W₄ =
      cntLD w g L' + cntRD w g L' W₁ W₂ W₃ W₄ - natChargeD w g L' W₁ W₂ W₃ W₄ := rfl
  have kL : xK ≤ cntLD w g L' := by
    by_cases h : xK = 1
    · have := (iK.mp h).2.2; omega
    · omega
  have kR : yK ≤ cntRD w g L' W₁ W₂ W₃ W₄ := by
    by_cases h : yK = 1
    · have := (jK.mp h).2.2; omega
    · omega
  have pL : cntLD w g L' - xK ≤ 2*xC := by
    by_cases ha : ArmLD w g L'
    · by_cases hc : ClipLD w g L'
      · have c1 := iC.mpr hc
        obtain ⟨b3, e3⟩ := pl.2 hc
        by_cases h3 : cntLD w g L' = 3
        · have := iK.mpr ⟨hc, e3 h3, by omega⟩; omega
        · omega
      · have := pl.1 ha hc
        omega
    · have := noL ha; omega
  have pR : cntRD w g L' W₁ W₂ W₃ W₄ - yK ≤ 2*yC := by
    by_cases ha : ArmRD w g L' W₁ W₂ W₃ W₄
    · by_cases hc : ClipRD w g L' W₁ W₂ W₃ W₄
      · have c1 := jC.mpr hc
        obtain ⟨b3, e3⟩ := pr.2 hc
        by_cases h3 : cntRD w g L' W₁ W₂ W₃ W₄ = 3
        · have := jK.mpr ⟨hc, e3 h3, by omega⟩; omega
        · omega
      · have := pr.1 ha hc
        omega
    · have := noR ha; omega
  omega

end D

end BurnsideOdd.CLPROT
