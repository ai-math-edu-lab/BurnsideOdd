import BurnsideOdd.Tau11.LayoutProtected_arms

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP (cntLD cntRD ClipLD ClipRD natArmsD natClipsD natMarksD natArms Slot)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
variable {P wd S a v W₁ W₂ W₃ W₄ : Wd m}

theorem seam_long_lap (floor : 413 ≤ n) {A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW s.val w.left w.side w.right g.X g.left g.middle g.right A₀ B₀ P x t wd S y u a v Y Q)
    (hw : n * a.length ≤ wd.length) :
    12 * a.length ≤ x.length ∧ 12 * a.length ≤ y.length := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ha, hfw, -, hwd, hQ, -, lx, ly, -⟩ := seam
  have hal := (ax.root_primitive a ha).length_pos
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hwd.symm⟩
  have hQl : Q.length < 4 * 11 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have hwl : wd.length = x.length + Q.length + y.length := by
    rw [hwd, List.length_append, List.length_append]
  have qw : ((n * a.length : ℕ) : ℚ) ≤ (wd.length : ℚ) := by exact_mod_cast hw
  have qQ : (Q.length : ℚ) < 44 * a.length := by exact_mod_cast (by omega : Q.length < 44 * a.length)
  have qwl : (wd.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have h413 : (413 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast floor) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) < a.length := by exact_mod_cast hal
  push_cast at lx ly qw
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have h' : (x.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith
  · by_contra h
    push Not at h
    have h' : (y.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith

theorem leftReadLit (floor : 413 ≤ n) (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (hw : n * a.length ≤ wd.length) : LRd (s := s) P := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  have lgx := (seam_long_lap w g floor seam hw).1
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hwd, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := pA
  have nr := noread11 ax rfl (rest := t' ++ restA) ⟨Q ++ y, by rw [hwd, List.append_assoc]⟩ hmax ha hfw lgx
  refine ⟨A₀, [], x ++ (t' ++ restA), cA, ?_, S47.short_nil ax (by decide), by rw [List.append_nil]; exact nr⟩
  rw [← hrestA, eA]; simp only [List.append_assoc, List.append_nil]

theorem rightReadLit (floor : 413 ≤ n) (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (hw : n * a.length ≤ wd.length) : RRd (s := s) S := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  have lgy := (seam_long_lap w g floor seam hw).2
  obtain ⟨-, cB, -, -, -, -, sB, -, -, -, eB, -, -, ha, hfw, hmax, hwd, -⟩ := seam
  set inv := (ctxR s.val).inv with hinv
  obtain ⟨preB, hpreB⟩ := sB
  have hyw : winv inv y <+: winv inv wd := ⟨winv inv Q ++ winv inv x, by
    rw [hwd]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 12 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have nr := noread11 ax rfl (rest := winv inv u ++ winv inv preB) hyw (ax.maxOcc_winv hmax)
    (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'
  refine ⟨B₀, [], winv inv y ++ (winv inv u ++ winv inv preB), cB, ?_, S47.short_nil ax (by decide),
    by rw [List.append_nil]; exact nr⟩
  rw [← hpreB, eB]; simp only [winv_append, List.append_assoc, List.append_nil]; rfl

def LiteralArmProtect' (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  g.X = P ++ v ++ S → n * a.length ≤ wd.length → natArms w g W₁ W₂ W₃ W₄ = 2 →
    natArmsD w g P [] v [] [] = 2 → natMarksD w g P [] v [] [] ≤ 2 * natClipsD w g P [] v [] []

def AnchZeroLit11 (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  g.X = P ++ v ++ S → n * a.length ≤ wd.length → natArms w g W₁ W₂ W₃ W₄ = 2 →
    natArmsD w g P [] v [] [] = 2 →
    (ArmLD w g P → ¬ ClipLD w g P → cntLD w g P = 0) ∧
    (ArmRD w g P [] v [] [] → ¬ ClipRD w g P [] v [] [] → cntRD w g P [] v [] [] = 0)

theorem literalArmProtect_of (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (az : AnchZeroLit11 w g P wd S a v W₁ W₂ W₃ W₄) :
    LiteralArmProtect' w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro hX hw two0 twoD
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have hll : g.left.length ≤ P.length := by
    obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hLP, -⟩ := seam
    exact hLP.length_le
  exact jointG w g odd floor slot two0 (Lx := P) (A1 := []) (A2 := v) (A3 := []) (A4 := []) (Rx := S)
    (by rw [hX]; simp only [List.append_nil]) hll (leftReadLit w g floor slot hw)
    (rightReadLit w g floor slot hw) twoD (az hX hw two0 twoD)

end BurnsideOdd.CLPROT
