import BurnsideOdd.Tau11.LayoutProtected_kread
import BurnsideOdd.Tau11.LayoutProtected_ten
import BurnsideOdd.Tau11.LayoutProtected_read
import BurnsideOdd.Tau11.LossStage

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cntL cntR c0 c4 cutAt ArmL ArmR ClipL ClipR natArms Slot)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

def LeftRead11 : Prop :=
  ∃ A₀ D tail : Wd m, A₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can ∧
    A₀ = g.left ++ D ++ tail ∧ S47.Short (ctxR s.val) 11 D ∧
    ¬ CLUnprep.Reads34 (ctxR s.val) (g.left ++ D) tail

def RightRead11 : Prop :=
  ∃ B₀ F tail : Wd m, B₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can ∧
    winv (ctxR s.val).inv B₀ = winv (ctxR s.val).inv g.right ++ F ++ tail ∧
    S47.Short (ctxR s.val) 11 F ∧
    ¬ CLUnprep.Reads34 (ctxR s.val) (winv (ctxR s.val).inv g.right ++ F) tail

theorem leftRead_of_shape11 (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) :
    LeftRead11 w g := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  rcases lossL_of_shape11 ax sh with ⟨p, hP, sp⟩ |
      ⟨E₁, E₂, K₁, D₁, D₂, D₃, s', hP, triD, triE, hs, hsS, hsl, hW4, hR, hwl⟩
  · obtain ⟨A₀, tail, cA, hA, -, nr⟩ := leftRead11 w g floor slot two hP sp
    exact ⟨A₀, [], tail, cA, by rw [hA, List.append_nil], S47.short_nil ax (by decide),
      by rw [List.append_nil]; exact nr⟩
  · have hred : ∀ b ∈ (ctxR s.val).Root, L515.PwRed (ctxR s.val).inv b :=
      fun b hb => L515.PwRed.of_cycRed (RankR.ctxR_root_red s.val (by omega) (by omega) hb)
    have tg := slot.1.2.1
    have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
    obtain ⟨al, ar⟩ := arms_of_two w g two
    have vis := arms_vis w g tg hM al ar
    obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
    have lgx := (seam_long12 (pw w g tg) floor seam vis).1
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
    have nr := noread_K11 ax rfl hred (rest := t' ++ restA) (side11 ax triD) hmax' ha hfw
      ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ lgx fK₁ (by omega)
    have hA₀ : A₀ = g.left ++ E₁ ++ (K₁ ++ (D₁ ++ (x ++ (t' ++ restA)))) := by
      rw [← hrestA, eA, hP]; simp only [List.append_assoc]
    exact ⟨A₀, E₁, _, cA, hA₀, side11 ax triE, nr⟩

theorem rightRead_of_shape11 (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      (ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∧
        LossStageNs.RightTrace s.val (k+1+1) a wd S g.right)) :
    RightRead11 w g := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  rcases sh with hA | ⟨hB3, rt⟩
  · obtain ⟨B₀, tail, cB, hB, -, nr⟩ := rightRead11 w g floor slot two hA
    exact ⟨B₀, [], tail, cB, by rw [hB, List.append_nil], S47.short_nil ax (by decide),
      by rw [List.append_nil]; exact nr⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hRS, -⟩ := hB3
    obtain ⟨loss, hloss⟩ := hRS
    obtain ⟨D₁, D₂, D₃, E₁, E₂, E₃, K, s', triD, triE, ks, eq, -⟩ := rt
    have triD' : (ctxR s.val).Tri D₁ D₂ D₃ := by rwa [ctxR_Tri]
    have triE' : (ctxR s.val).Tri E₁ E₂ E₃ := by rwa [ctxR_Tri]
    have sl : S47.Short (ctxR s.val) (11 + 11) loss :=
      LossStageNs.rightLoss_short s.val ax ⟨D₁, D₂, D₃, triD', Or.inr (Or.inr rfl)⟩
        ⟨E₁, E₂, E₃, triE', Or.inr (Or.inl rfl)⟩ ks eq hloss.symm
    have tg := slot.1.2.1
    have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
    obtain ⟨al, ar⟩ := arms_of_two w g two
    have vis := arms_vis w g tg hM al ar
    obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
    have lgy := (seam_long12 (pw w g tg) floor seam vis).2
    obtain ⟨-, cB, -, -, -, -, sB, -, -, -, eB, -, -, ha, hfw, hmax, hw, -⟩ := seam
    set inv := (ctxR s.val).inv with hinv
    obtain ⟨preB, hpreB⟩ := sB
    have hB₀ : winv inv B₀ = winv inv g.right ++ [] ++
        (winv inv loss ++ winv inv y ++ (winv inv u ++ winv inv preB)) := by
      rw [← hpreB, eB, ← hloss]; simp only [winv_append, List.append_assoc, List.append_nil]
    have hyw : winv inv y <+: winv inv wd := ⟨winv inv Q ++ winv inv x, by
      rw [hw]; simp only [winv_append, List.append_assoc]⟩
    have lgy' : 12 * (winv inv a).length ≤ (winv inv y).length := by
      rw [winv_length, winv_length]; exact lgy
    have hmax' := ax.maxOcc_winv hmax
    have eS : winv inv S = winv inv g.right ++ winv inv loss := by rw [← hloss, winv_append]
    rw [eS] at hmax'
    have sl' : S47.Short (ctxR s.val) 22 (winv inv loss) := LayLarge.short_winv s.val ax sl
    exact ⟨B₀, [], _, cB, hB₀, S47.short_nil ax (by decide), by
      rw [List.append_nil]
      exact noread_pre11 ax rfl (rest := winv inv u ++ winv inv preB) sl' hyw hmax'
        (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'⟩

theorem strict_of_armR {W₁ W₂ W₃ W₄ : Wd m} (t : Tight s.val w.V)
    (hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄) (hr : ArmR w g W₁ W₂ W₃ W₄) :
    (pw w g t).l₀.length + (pw w g t).mid.length < (pw w g t).qq := by
  have hlen : g.left.length + W₁.length + W₂.length + W₃.length + W₄.length =
      g.left.length + g.middle.length := by
    rw [hM]; simp only [List.length_append]; omega
  unfold ArmR at hr
  simp only [AssemblyGeometry.ProductCuts.raw, AssemblyGeometry.ProductCuts.rawEnd, c4, cutAt, Sp12E.mPos, hlen] at hr
  change g.left.length + g.middle.length < g.qq
  omega

theorem cntR_of_nr (floor : 413 ≤ n) {W₁ W₂ W₃ W₄ : Wd m} (t : Tight s.val w.V)
    (hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄) (clip : ClipR w g W₁ W₂ W₃ W₄)
    (b : (pw w g t).nr ≤ orr (pw w g t) + 1) :
    cntR w g W₁ W₂ W₃ W₄ ≤ 3 ∧ (cntR w g W₁ W₂ W₃ W₄ = 3 → CLPREP.REx w g W₁ W₂ W₃ W₄) := by
  have hc : (pw w g t).ev < (pw w g t).b := clip.2
  have e : (pw w g t).nr ≤ 3 ∧ ((pw w g t).nr = 3 → CLPREP.RE w) := by
    by_cases hre : (pw w g t).rightEnd
    · have o2 : orr (pw w g t) = 2 := by simp [orr, CLUnprep.outer, hc, hre]
      exact ⟨by omega, fun _ => hre⟩
    · have o1 : orr (pw w g t) = 1 := by simp [orr, CLUnprep.outer, hc, hre]
      exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩
  obtain ⟨b3, e3⟩ := e
  have c1 := cntR_le w g t hM
  have c2 := nr_le_cntR w g t floor hM
  by_cases ten : max w.q (c4 g W₁ W₂ W₃ W₄) ≤ zf w 10 ∧
      zf w 10 + w.mark.length ≤ min (w.q + 11*w.V.length) g.rawEnd
  · simp only [if_pos ten] at c1
    have nre : ¬ CLPREP.RE w := not_re_ten (pw w g t) floor (by
      have := ten.2; simp only [zf] at this
      show w.q + w.kr % w.V.length + 10 * w.V.length + w.mark.length ≤ w.q + 11 * w.V.length
      omega)
    have b2 : (pw w g t).nr ≤ 2 := by
      by_contra h; exact nre (e3 (by omega))
    exact ⟨by omega, fun _ => Or.inr ten⟩
  · simp only [if_neg ten, Nat.add_zero] at c1
    exact ⟨by omega, fun h3 => Or.inl (e3 (by omega))⟩

def TenL : Prop := max w.q g.raw ≤ zf w 10 ∧
  zf w 10 + w.mark.length ≤ min (w.q + 11*w.V.length) (c0 g)

theorem prot_clipL2 (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄)
    (clip : ClipL w g)
    (opp : 1 < (pw w g slot.1.2.1).nr ∨ (¬ ClipR w g W₁ W₂ W₃ W₄ ∧ ¬ TenL w g)) :
    cntL w g ≤ 3 ∧ (cntL w g = 3 → CLPREP.LE w) := by
  have tg := slot.1.2.1
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, D, tail, cA, hA₀, sD, nr⟩ := leftRead_of_shape11 w g floor slot two sh
  have strict := strict_of_armR w g tg hM ar
  have anchR : ¬ ClipR w g W₁ W₂ W₃ W₄ → ¬ (pw w g tg).ev < (pw w g tg).b := fun h hb => by
    apply h; unfold ArmR at ar; unfold ClipR
    refine ⟨?_, hb⟩
    have := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le ar (min_le_left _ _)); exact this
  have b := left_test_far (pw w g tg) odd floor cA hA₀ (K := ol (pw w g tg) + 1) le_rfl
    (Or.inr ⟨by rcases opp with h | ⟨h, -⟩
                · exact Or.inl h
                · exact Or.inr ⟨anchR h, strict⟩, sD, nr⟩)
  have c1 := cntL_le w g tg
  have noten : ¬ TenL w g := by
    rcases opp with h | ⟨-, h⟩
    · rintro ⟨-, ht⟩
      have z := cntR_zero_of_ten w g floor (W₁ := W₁) (W₂ := W₂) (W₃ := W₃) (W₄ := W₄)
        (c0_le_c4 w g) (le_trans ht (min_le_right _ _))
      have := nr_le_cntR w g tg floor hM
      omega
    · exact h
  simp only [TenL] at noten
  simp only [if_neg noten, Nat.add_zero] at c1
  have hc : (pw w g tg).c < (pw w g tg).q := clip.1
  by_cases hle : (pw w g tg).leftEnd
  · have o2 : ol (pw w g tg) = 2 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun _ => hle⟩
  · have o1 : ol (pw w g tg) = 1 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩

theorem prot_clipR2 (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      (ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∧
        LossStageNs.RightTrace s.val (k+1+1) a wd S g.right))
    (clip : ClipR w g W₁ W₂ W₃ W₄)
    (opp : 1 < (pw w g slot.1.2.1).nl ∨ ¬ ClipL w g) :
    cntR w g W₁ W₂ W₃ W₄ ≤ 3 ∧ (cntR w g W₁ W₂ W₃ W₄ = 3 → CLPREP.REx w g W₁ W₂ W₃ W₄) := by
  have tg := slot.1.2.1
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g tg hM al ar
  obtain ⟨B₀, F, tail, cB, hB₀, sF, nr⟩ := rightRead_of_shape11 w g floor slot two sh
  have anchL : ¬ ClipL w g → ¬ (pw w g tg).c < (pw w g tg).q := fun h hc => by
    apply h; unfold ArmL at al; unfold ClipL
    exact ⟨hc, lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le al (min_le_right _ _))⟩
  have live : (pw w g tg).pp < (pw w g tg).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have b := right_test_far (pw w g tg) odd floor cB hB₀ (K := orr (pw w g tg) + 1) le_rfl
    (Or.inr ⟨by rcases opp with h | h
                · exact Or.inl h
                · exact Or.inr ⟨anchL h, live⟩, sF, nr⟩)
  exact cntR_of_nr w g floor tg hM clip b

end BurnsideOdd.CLPROT
