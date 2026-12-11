import BurnsideOdd.Tau11.LayoutProtected_clip

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP (natArms Slot)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

theorem leftRead11 (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    {p : Wd m} (hP : P = g.left ++ p) (sp : S47.Short (ctxR s.val) 22 p) :
    ∃ A₀ tail : Wd m, A₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can ∧
      A₀ = g.left ++ tail ∧ w.left <+: A₀ ∧ ¬ CLUnprep.Reads34 (ctxR s.val) g.left tail := by
  have tg := slot.1.2.1
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g tg hM al ar
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  have lgx := (seam_long12 (pw w g tg) floor seam vis).1
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = g.left ++ (p ++ x ++ (t' ++ restA)) := by
    rw [← hrestA, eA, hP]; simp only [List.append_assoc]
  rw [hP] at hmax
  exact ⟨A₀, _, cA, hA₀, ⟨restA, hrestA⟩, noread_pre11 ax rfl (rest := t' ++ restA) sp
    ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ hmax ha hfw lgx⟩

theorem rightRead11 (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) :
    ∃ B₀ tail : Wd m, B₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can ∧
      winv (ctxR s.val).inv B₀ = winv (ctxR s.val).inv g.right ++ tail ∧ w.right <:+ B₀ ∧
      ¬ CLUnprep.Reads34 (ctxR s.val) (winv (ctxR s.val).inv g.right) tail := by
  have tg := slot.1.2.1
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g tg hM al ar
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨F, hF, sF⟩ := lossR_of_shapeA11 ax sh
  obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  have lgy := (seam_long12 (pw w g tg) floor seam vis).2
  obtain ⟨-, cB, -, -, -, -, sB, -, -, -, eB, -, -, ha, hfw, hmax, hw, -⟩ := seam
  set inv := (ctxR s.val).inv with hinv
  obtain ⟨preB, hpreB⟩ := sB
  have hB₀ : winv inv B₀ = winv inv g.right ++
      (winv inv F ++ winv inv y ++ (winv inv u ++ winv inv preB)) := by
    rw [← hpreB, eB, hF]; simp only [winv_append, List.append_assoc]
  have hyw : winv inv y <+: winv inv wd := ⟨winv inv Q ++ winv inv x, by
    rw [hw]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 12 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have hmax' := ax.maxOcc_winv hmax
  have eS : winv inv S = winv inv g.right ++ winv inv F := by rw [hF, winv_append]
  rw [eS] at hmax'
  have sF' : S47.Short (ctxR s.val) 22 (winv inv F) :=
    short_mono11 (by norm_num) (LayLarge.short_winv s.val ax sF)
  exact ⟨B₀, _, cB, hB₀, ⟨preB, hpreB⟩, noread_pre11 ax rfl (rest := winv inv u ++ winv inv preB)
    sF' hyw hmax' (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'⟩

end BurnsideOdd.CLPROT
