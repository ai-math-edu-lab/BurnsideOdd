import BurnsideOdd.Tau11.LayoutProtected_prot2
import BurnsideOdd.Tau11.LayoutProtected_wtest
import BurnsideOdd.Tau11.LayoutPrepared_unres

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cntL cntR c0 c4 ArmL ArmR ClipL ClipR natArms natClips natMarks natCharge Slot pair)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

set_option maxHeartbeats 800000 in
theorem clip02 (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (sh : ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄)
    (rt : ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ →
      LossStageNs.RightTrace s.val (k+1+1) a wd S g.right)
    (hl : ClipL w g) (hr : ClipR w g W₁ W₂ W₃ W₄)
    (weak : (pw w g slot.1.2.1).nl ≤ 1 ∨ (pw w g slot.1.2.1).nr ≤ 1) :
    natMarks w g W₁ W₂ W₃ W₄ ≤ 2 * natClips w g W₁ W₂ W₃ W₄ := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hML : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hM]; simp only [List.length_append]
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClips w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g) ∧ (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natCharge w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g ∧ CLPREP.LE w ∧ 0 < cntL w g) ∧
      (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄ ∧ CLPREP.REx w g W₁ W₂ W₃ W₄ ∧ 0 < cntR w g W₁ W₂ W₃ W₄) := pair
  have eM : natMarks w g W₁ W₂ W₃ W₄ =
      cntL w g + cntR w g W₁ W₂ W₃ W₄ - natCharge w g W₁ W₂ W₃ W₄ := rfl
  have c2 : natClips w g W₁ W₂ W₃ W₄ = 2 := by have := iC.mpr hl; have := jC.mpr hr; omega
  have kL : xK ≤ cntL w g := by
    by_cases h : xK = 1
    · have := (iK.mp h).2.2; omega
    · omega
  have kR : yK ≤ cntR w g W₁ W₂ W₃ W₄ := by
    by_cases h : yK = 1
    · have := (jK.mp h).2.2; omega
    · omega
  have cL := cntL_le w g slot.1.2.1
  have cR := cntR_le w g slot.1.2.1 hM
  have nlL := nl_le_cntL w g slot.1.2.1 floor
  have nrR := nr_le_cntR w g slot.1.2.1 floor hM
  have tenL : TenL w g → cntR w g W₁ W₂ W₃ W₄ = 0 := fun h =>
    cntR_zero_of_ten w g floor (c0_le_c4 w g) (le_trans h.2 (min_le_right _ _))
  have cLs : cntL w g ≤ (pw w g slot.1.2.1).nl + 1 ∧ (¬ TenL w g → cntL w g ≤ (pw w g slot.1.2.1).nl) := by
    split_ifs at cL with h
    · exact ⟨by omega, fun hn => absurd h hn⟩
    · exact ⟨by omega, fun _ => by omega⟩
  have cRs : cntR w g W₁ W₂ W₃ W₄ ≤ (pw w g slot.1.2.1).nr + 1 ∧
      (¬ CLPREP.MMidR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ ≤ (pw w g slot.1.2.1).nr) := by
    split_ifs at cR with h
    · exact ⟨by omega, fun hn => absurd h hn⟩
    · exact ⟨by omega, fun _ => by omega⟩
  clear cL cR
  have tenR : CLPREP.MMidR w g W₁ W₂ W₃ W₄ → 0 < cntR w g W₁ W₂ W₃ W₄ → yK = 1 :=
    fun h p => jK.mpr ⟨hr, Or.inr h, p⟩
  have noRE : CLPREP.MMidR w g W₁ W₂ W₃ W₄ → ¬ CLPREP.RE w := fun h =>
    not_re_ten (pw w g slot.1.2.1) floor (by
      have := h.2
      show w.q + w.kr % w.V.length + 10 * w.V.length + w.mark.length ≤ w.q + 11 * w.V.length
      omega)
  obtain ⟨l5, le5⟩ := CLPREP.clip_left odd floor w g slot.1.2.1 hl
  obtain ⟨r5, re5⟩ := CLPREP.clip_right odd floor w g slot.1.2.1 hML hr
  have hcL : (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q := hl.1
  have hcR : (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := hr.2
  rcases weak with wl | wr
  · rcases Nat.lt_or_ge (pw w g slot.1.2.1).nl 1 with l0 | l1
    ·
      by_cases t : TenL w g
      · have := tenL t; have := cLs.1; omega
      · have := cLs.2 t
        by_cases h5 : cntR w g W₁ W₂ W₃ W₄ = 5
        · have := jK.mpr ⟨hr, re5 h5, by omega⟩; omega
        · omega
    ·
      have one : 0 < (pw w g slot.1.2.1).nl := by omega
      obtain ⟨B₀, F, tail, cB, hB₀, sF, nr⟩ := rightRead_of_shape11 w g floor slot two
        (by rcases sh with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h, rt h⟩)
      have b := right_testW11 (pw w g slot.1.2.1) odd floor cB hB₀ (K := orr (pw w g slot.1.2.1) + 2) (by omega)
        (by have := vis.1; omega) (blk_right_one11 (pw w g slot.1.2.1) floor one le_rfl) sF nr
      by_cases t0 : TenL w g
      · have := tenL t0; have := cLs.1; omega
      have cL' := cLs.2 t0
      have cR1 := cRs.1
      by_cases p : 0 < cntR w g W₁ W₂ W₃ W₄
      swap
      · omega
      by_cases t : CLPREP.MMidR w g W₁ W₂ W₃ W₄
      · have nre : ¬ (pw w g slot.1.2.1).rightEnd := noRE t
        have o1 : orr (pw w g slot.1.2.1) = 1 := by simp [orr, CLUnprep.outer, hcR, nre]
        have := tenR t p
        omega
      · have cR' := cRs.2 t
        by_cases hre : (pw w g slot.1.2.1).rightEnd
        · have o2 : orr (pw w g slot.1.2.1) = 2 := by simp [orr, CLUnprep.outer, hcR, hre]
          have := jK.mpr ⟨hr, Or.inl hre, p⟩
          omega
        · have o1 : orr (pw w g slot.1.2.1) = 1 := by simp [orr, CLUnprep.outer, hcR, hre]
          omega
  · rcases Nat.lt_or_ge (pw w g slot.1.2.1).nr 1 with r0 | r1
    ·
      have zr1 := cRs.1
      by_cases t : CLPREP.MMidR w g W₁ W₂ W₃ W₄
      · have yk : cntR w g W₁ W₂ W₃ W₄ = 0 ∨ yK = 1 := by
          by_cases p : 0 < cntR w g W₁ W₂ W₃ W₄
          · exact Or.inr (tenR t p)
          · omega
        by_cases h5 : cntL w g = 5
        · have := iK.mpr ⟨hl, le5 h5, by omega⟩; omega
        · omega
      · have zr := cRs.2 t
        by_cases h5 : cntL w g = 5
        · have := iK.mpr ⟨hl, le5 h5, by omega⟩; omega
        · omega
    ·
      have one : 0 < (pw w g slot.1.2.1).nr := by omega
      obtain ⟨A₀, D, tail, cA, hA₀, sD, nr⟩ := leftRead_of_shape11 w g floor slot two sh
      have b := left_testW11 (pw w g slot.1.2.1) odd floor cA hA₀ (K := ol (pw w g slot.1.2.1) + 2) (by omega)
        (by have := vis.2; omega) (blk_left_one11 (pw w g slot.1.2.1) floor one le_rfl) sD nr
      have nt : ¬ TenL w g := fun t => by have := tenL t; omega
      have cL' := cLs.2 nt
      have cr2 : cntR w g W₁ W₂ W₃ W₄ - yK ≤ 1 := by
        by_cases t : CLPREP.MMidR w g W₁ W₂ W₃ W₄
        · have := cRs.1
          by_cases p : 0 < cntR w g W₁ W₂ W₃ W₄
          · have := tenR t p; omega
          · omega
        · have := cRs.2 t
          omega
      by_cases hle : (pw w g slot.1.2.1).leftEnd
      · have o2 : ol (pw w g slot.1.2.1) = 2 := by simp [ol, CLUnprep.outer, hcL, hle]
        by_cases p : 0 < cntL w g
        · have := iK.mpr ⟨hl, hle, p⟩; omega
        · omega
      · have o1 : ol (pw w g slot.1.2.1) = 1 := by simp [ol, CLUnprep.outer, hcL, hle]
        omega

end BurnsideOdd.CLPROT
