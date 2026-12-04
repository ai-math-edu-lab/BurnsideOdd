import BurnsideOdd.N38
import BurnsideOdd.ToggleE
import BurnsideOdd.LetterY6C
import BurnsideOdd.WinLowC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace N38

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp GapMid L718

section Mid

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem gapMid_word38 (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 24 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (h38 : 38 * τ + 18 ≤ n) {b : ℕ}
    (hτb : b + 11 ≤ τ) (HC : CoverSplitL T dec d b)
    {A B A'' E B'' : Wd m} (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') {V : Wd m}
    (hV : NonRoot T V) (h78 : R78 (RankR.ctxR T) V) :
    ¬ (List.replicate τ V).flatten <:+:
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := by
  have hdq : ((11 * τ + 5 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hdBase : (9 * (τ : ℚ) + 5) ≤ (d : ℚ) := by push_cast at hdq; linarith
  have G := WinLow.spaceStructRem7_holds T (RankR.tieCR T) dec (κ := (n : ℚ) - d) (by omega)
    (by omega) (by linarith)
  have SD := seamDataA_holds_n T dec (by omega) d (by omega) hn (by omega) hodd hT
  rintro ⟨L₁, R₁, hw⟩
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, ha₁, hmm, hrot, hmax⟩ := h78
  have hR : R78Data T V a₀ a₁ X₁ kr mm := ⟨ha, ha₁, hmm, hrot, hmax⟩
  have := window_word718 T dec hk hT hodd (by omega) (by omega) (by linarith) d rfl G SD hI hV hR
    (Bnd := b + 10) (N := τ) hw.symm
    (fun X L₀ Mm R₀ hX hanc hWX hcZ hl =>
      remBoundL4S T dec (by omega) (by omega) (by omega) (by omega) HC hI hV hR hw.symm hX
        hanc hWX hcZ hl)
  rcases le_max_iff.1 this with h | h <;> omega

theorem gapMidAct38 (hk : 2 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 24 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (h38 : 38 * τ + 18 ≤ n) {b : ℕ}
    (hτb : b + 11 ≤ τ) (HC : CoverSplitL T dec d b) :
    P719a.GapMidAct T (RankR.rankData T (RankR.tieCR T) dec)
      (CyclFree T (RankR.rankData T (RankR.tieCR T) dec)) := by
  intro A B A'' E B'' hH hAct hne V hVp hVc hVrel hV
  have hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n V).flatten ∉ T.Rel j := by
    intro j h1 h2
    have := hVrel j h1 (by omega)
    rwa [setData_rel_of_le T _ h2] at this
  have htop : (List.replicate n V).flatten ∉ RankR.relDef T := by
    have := hVrel (k + 1) (by omega) le_rfl
    rw [setData_rel_succ] at this
    exact this
  have hNR : NonRoot T V := ⟨hVp, hVc, hlow, htop⟩
  exact gapMid_word38 T dec (by omega) hT hodd hτ d hd hn h38 hτb HC ⟨hH, hAct, hne⟩ hNR
    (r78_ctxR T hk (RankR.hyps T (by omega) (by omega) (by omega)).1 (by omega) (by omega)
      hVc hVp hlow htop) hV

end Mid

section Rank2

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem gapMidAct38_rank2 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτl : 12 ≤ τ)
    (hτw : 24 ≤ τ) {b' : ℕ}
    (hτb : b' + 13 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (h38 : 38 * τ + 18 ≤ n)
    (HZ : ZoneCountL T (T.dec 1) d b') :
    P719a.GapMidAct T (Final.DF T) (CyclFree T (Final.DF T)) :=
  LetterY6.gapMidAct_rank2_of_r78'' T hT hI3 hodd hτl (by omega)
    (fun _ _ _ _ _ _ hI hNR h78 =>
      gapMid_word38 T (T.dec 1) le_rfl hT hodd hτw d hd hn h38 (b := b' + 2) (by omega)
        (coverSplitL_of_zones T (T.dec 1) (by omega) (by omega) (by omega) HZ) hI hNR h78)

end Rank2

section Top

variable {m n τ : ℕ}

theorem infinite_of_zonesL_n38 (hm : 2 ≤ m) (hτ : 24 ≤ τ) {b' : ℕ} (hτb : b' + 13 ≤ τ)
    (hodd : n % 2 = 1) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (h38 : 38 * τ + 18 ≤ n)
    (HZ : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Final5.Inv3 T → ZoneCountL T (T.dec (k + 1)) d b') :
    Infinite (Burnside m n) := by
  refine NLow2.infinite_of_mid7'' hm (by omega) h38 hodd fun k T hT hI => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact gapMidAct38_rank2 T hT hI hodd (by omega) hτ hτb d hd hn h38 (HZ 0 T hT hI)
  · exact gapMidAct38 T (T.dec (k + 1)) (by omega) hT hodd hτ d hd hn h38 (b := b' + 2)
      (by omega) (coverSplitL_of_zones T (T.dec (k + 1)) (by omega) (by omega) (by omega)
        (HZ k T hT hI))

end Top

end N38

end BurnsideOdd
