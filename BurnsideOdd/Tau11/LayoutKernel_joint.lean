import BurnsideOdd.Tau11.LayoutKernel_ten
import BurnsideOdd.Tau11.LayoutJoint_main

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry CLPREP CLJOINT

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

def AnchOneReader (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ = 2 →
    (ShapeB4 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeC (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) →
    ∀ A₀ B₀ x t y u Y Q : Wd m,
      SeamEW s.val w.left w.side w.right g.X g.left g.middle g.right A₀ B₀ P x t wd S y u a v Y Q →
      (ArmL w g → ¬ ClipL w g → 1 ≤ cntL w g → Reader (ctxR s.val) A₀ g.left) ∧
      (ArmR w g W₁ W₂ W₃ W₄ → ¬ ClipR w g W₁ W₂ W₃ W₄ → 1 ≤ cntR w g W₁ W₂ W₃ W₄ →
        Reader (ctxR s.val) (winv (ctxR s.val).inv B₀) (winv (ctxR s.val).inv g.right))

theorem cntL_split (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (tight : Tight s.val w.V) :
    cntL w g ≤ (pwin w g tight).nl +
      (if max w.q g.raw ≤ w.q + w.kr % w.V.length + 10*w.V.length ∧
          w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤ min (w.q + 11*w.V.length) (c0 g)
        then 1 else 0) := by
  have hnl : (pwin w g tight).nl = (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 9
      (clamp w.q (w.q+11*w.V.length) g.raw) (clamp w.q (w.q+11*w.V.length) (c0 g))).card := by
    show (inside _ _ (11 - 2) (clamp _ _ (g.s₀ + g.sL.length))
      (clamp _ _ (g.s₀ + (g.sL.length + (WinLow.cut1 g.left g.pp g.qq - g.pp))))).card = _
    rw [Sp12E.mPos_cut1]; rfl
  rw [hnl]
  exact inside_le_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length) (c := g.raw) (l := c0 g)

open Classical in
theorem cntR_split (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (tight : Tight s.val w.V)
    {W₁ W₂ W₃ W₄ : Wd m} (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length) :
    cntR w g W₁ W₂ W₃ W₄ ≤ (pwin w g tight).nr + (if MMidR w g W₁ W₂ W₃ W₄ then 1 else 0) := by
  have hnr : (pwin w g tight).nr = (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 9
      (clamp w.q (w.q+11*w.V.length) (c4 g W₁ W₂ W₃ W₄))
      (clamp w.q (w.q+11*w.V.length) g.rawEnd)).card := by
    show (inside _ _ (11 - 2) (clamp _ _ (g.s₀ + g.sL.length + (WinLow.cut2 g.left g.middle g.pp g.qq - g.pp)))
      (clamp _ _ (g.s₀ + g.sL.length + (g.qq - g.pp)))).card = _
    rw [Sp12E.mPos_cut2 g.left g.middle W₁ W₂ W₃ W₄ hM]; rfl
  rw [hnr]
  have h := inside_le_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length) (c := c4 g W₁ W₂ W₃ W₄)
    (l := g.rawEnd)
  change cntR w g W₁ W₂ W₃ W₄ ≤ _ at h
  by_cases hm : MMidR w g W₁ W₂ W₃ W₄
  · rw [if_pos hm]; split_ifs at h <;> omega
  · rw [if_neg hm]
    split_ifs at h with h'
    · exact (hm h').elim
    · omega

theorem ten_left_empties (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) {W₁ W₂ W₃ W₄ : Wd m}
    (wp : 0 < w.mark.length) (ten : w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤ min (w.q + 11*w.V.length) (c0 g)) :
    cntR w g W₁ W₂ W₃ W₄ = 0 := by
  have pos : c0 g ≤ c4 g W₁ W₂ W₃ W₄ := by simp only [c0, c4, cutAt, Sp12E.mPos]; omega
  unfold cntR
  apply inside_card_zero
  intro j hj h1 h2
  have := Nat.mul_le_mul_right w.V.length hj
  omega

set_option maxHeartbeats 1600000 in
theorem twoArmJoint_of_anchOne (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (one : AnchOneReader w g P wd S a v W₁ W₂ W₃ W₄) :
    TwoArmJoint w g P wd S a v W₁ W₂ W₃ W₄ := by
  classical
  intro two sh
  have tight : Tight s.val w.V := slot.1.2.1
  have wp : 0 < w.mark.length := by
    have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have len := pat.t_le
    have pos := (ax.root_primitive _ pat.root).length_pos
    change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
    omega
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  obtain ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  obtain ⟨oneL, oneR⟩ := one two sh A₀ B₀ x t y u Y Q seam
  have noBoth : ¬ (Reader (ctxR s.val) A₀ g.left ∧
      Reader (ctxR s.val) (winv (ctxR s.val).inv B₀) (winv (ctxR s.val).inv g.right)) := by
    rintro ⟨rl, rr⟩
    rcases sh with hB | hC
    · exact noReader_B4 s.val floor seam hB (long_B4 s.val floor seam hB) rl
    · exact joint_seam s.val floor seam hC rl rr
  obtain ⟨cA, cB, -, -, -, pA, sB, -, -, eA, eB, lP, rS, -⟩ := seam
  have la : g.left <+: A₀ := lP.trans (List.IsPrefix.trans ⟨x ++ t, by rw [eA, List.append_assoc]⟩ pA)
  have rb : g.right <:+ B₀ := rS.trans (List.IsSuffix.trans ⟨u ++ y, by rw [eB]⟩ sB)
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClips w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g) ∧ (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄) := pair
  obtain ⟨xA, yA, eA', hxA, hyA, iA, jA⟩ : ∃ x y, natArms w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ArmL w g) ∧ (y = 1 ↔ ArmR w g W₁ W₂ W₃ W₄) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natCharge w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g ∧ CLPREP.LE w ∧ 0 < cntL w g) ∧
      (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄ ∧ REx w g W₁ W₂ W₃ W₄ ∧ 0 < cntR w g W₁ W₂ W₃ W₄) := pair
  have eM : natMarks w g W₁ W₂ W₃ W₄ =
      cntL w g + cntR w g W₁ W₂ W₃ W₄ - natCharge w g W₁ W₂ W₃ W₄ := rfl
  rw [eM, eC, eK]
  have aL : ArmL w g := iA.mp (by omega)
  have aR : ArmR w g W₁ W₂ W₃ W₄ := jA.mp (by omega)
  have kL : xK ≤ cntL w g := by
    by_cases h : xK = 1
    · have := (iK.mp h).2.2; omega
    · omega
  have kR : yK ≤ cntR w g W₁ W₂ W₃ W₄ := by
    by_cases h : yK = 1
    · have := (jK.mp h).2.2; omega
    · omega
  have kL0 : ¬ ClipL w g → xK = 0 := fun h => by
    by_contra h'; exact h (iK.mp (by omega)).1
  have kR0 : ¬ ClipR w g W₁ W₂ W₃ W₄ → yK = 0 := fun h => by
    by_contra h'; exact h (jK.mp (by omega)).1
  have nL : ∀ b, ClipL w g → cntL w g ≤ b + 1 → (cntL w g = b + 1 → CLPREP.LE w) →
      cntL w g - xK ≤ b := fun b hc hb he => by
    by_cases h : cntL w g = b + 1
    · have := iK.mpr ⟨hc, he h, by omega⟩; omega
    · omega
  have nR : ∀ b, ClipR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ ≤ b + 1 →
      (cntR w g W₁ W₂ W₃ W₄ = b + 1 → REx w g W₁ W₂ W₃ W₄) → cntR w g W₁ W₂ W₃ W₄ - yK ≤ b :=
    fun b hc hb he => by
    by_cases h : cntR w g W₁ W₂ W₃ W₄ = b + 1
    · have := jK.mpr ⟨hc, he h, by omega⟩; omega
    · omega
  have sL := cntL_split w g tight
  have sR := cntR_split w g tight hM
  have ancL : ¬ ClipL w g → ¬ (pwin w g tight).c < (pwin w g tight).q := fun h hc => by
    unfold ArmL at aL; unfold ClipL at h
    change g.s₀ + g.sL.length < w.q at hc
    simp only [AssemblyGeometry.ProductCuts.raw] at aL h; omega
  have ancR : ¬ ClipR w g W₁ W₂ W₃ W₄ → ¬ (pwin w g tight).ev < (pwin w g tight).b := fun h hc => by
    unfold ArmR at aR; unfold ClipR at h
    change w.q + 11*w.V.length < g.s₀ + g.sL.length + (g.qq - g.pp) at hc
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at aR h; omega
  by_cases cL : ClipL w g <;> by_cases cR : ClipR w g W₁ W₂ W₃ W₄
  ·
    have c1 := iC.mpr cL; have c2 := jC.mpr cR
    obtain ⟨l5, l5e⟩ := kernel_clipL odd floor w g tight cL
    obtain ⟨r5, r5e⟩ := kernel_clipR odd floor w g tight hM cR
    have l4 := nL 4 cL l5 l5e
    have r4 := nR 4 cR r5 r5e
    by_cases lo : cntL w g ≤ 2
    · omega
    by_cases ro : cntR w g W₁ W₂ W₃ W₄ ≤ 2
    · omega
    have nr2 : 1 < (pwin w g tight).nr := by split_ifs at sR <;> omega
    have nl2 : 1 < (pwin w g tight).nl := by split_ifs at sL <;> omega
    by_cases rl : Reader (ctxR s.val) A₀ g.left
    · have rr : ¬ Reader (ctxR s.val) (winv (ctxR s.val).inv B₀) (winv (ctxR s.val).inv g.right) :=
        fun rr => noBoth ⟨rl, rr⟩
      obtain ⟨r3, r3e⟩ := kernel_protR odd floor w g tight hM cB rb cR (Or.inl nl2) rr
      have := nR 2 cR r3 r3e
      omega
    · obtain ⟨l3, l3e⟩ := kernel_protL' odd floor w g tight hM cA la cL (Or.inl nr2) rl
      have := nL 2 cL l3 l3e
      omega
  ·
    have c1 := iC.mpr cL
    have c2 : yC = 0 := by by_contra h; exact cR (jC.mp (by omega))
    have y0 := kR0 cR
    have r2 := kernel_anchR odd floor w g tight hM aR cR
    obtain ⟨l5, l5e⟩ := kernel_clipL odd floor w g tight cL
    have l4 := nL 4 cL l5 l5e
    by_cases r1 : 1 ≤ cntR w g W₁ W₂ W₃ W₄
    · have rr := oneR aR cR r1
      have rl : ¬ Reader (ctxR s.val) A₀ g.left := fun rl => noBoth ⟨rl, rr⟩
      have opp : 0 < (pwin w g tight).nr ∨ MMidR w g W₁ W₂ W₃ W₄ := by
        by_cases h : MMidR w g W₁ W₂ W₃ W₄
        · exact Or.inr h
        · simp only [if_neg h] at sR; left; omega
      obtain ⟨l3, l3e⟩ := kernel_protL' odd floor w g tight hM cA la cL (Or.inr ⟨ancR cR, opp⟩) rl
      have := nL 2 cL l3 l3e
      omega
    · omega
  ·
    have c2 := jC.mpr cR
    have c1 : xC = 0 := by by_contra h; exact cL (iC.mp (by omega))
    have x0 := kL0 cL
    have l2 := kernel_anchL odd floor w g tight aL cL
    obtain ⟨r5, r5e⟩ := kernel_clipR odd floor w g tight hM cR
    have r4 := nR 4 cR r5 r5e
    by_cases l1 : 1 ≤ cntL w g
    · have rl := oneL aL cL l1
      have rr : ¬ Reader (ctxR s.val) (winv (ctxR s.val).inv B₀) (winv (ctxR s.val).inv g.right) :=
        fun rr => noBoth ⟨rl, rr⟩
      by_cases nl0 : 0 < (pwin w g tight).nl
      · obtain ⟨r3, r3e⟩ := kernel_protR odd floor w g tight hM cB rb cR (Or.inr ⟨ancL cL, nl0⟩) rr
        have := nR 2 cR r3 r3e
        omega
      · split_ifs at sL with hMid
        · have := ten_left_empties w g (W₁ := W₁) (W₂ := W₂) (W₃ := W₃) (W₄ := W₄) wp hMid.2
          omega
        · omega
    · omega
  ·
    have c1 : xC = 0 := by by_contra h; exact cL (iC.mp (by omega))
    have c2 : yC = 0 := by by_contra h; exact cR (jC.mp (by omega))
    have x0 := kL0 cL
    have y0 := kR0 cR
    have l2 := kernel_anchL odd floor w g tight aL cL
    have r2 := kernel_anchR odd floor w g tight hM aR cR
    by_cases l1 : 1 ≤ cntL w g
    · by_cases r1 : 1 ≤ cntR w g W₁ W₂ W₃ W₄
      · exact (noBoth ⟨oneL aL cL l1, oneR aR cR r1⟩).elim
      · omega
    · omega

end BurnsideOdd.CLK7
