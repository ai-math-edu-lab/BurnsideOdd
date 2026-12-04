import BurnsideOdd.Letter6B
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.NLow
import BurnsideOdd.P719Count

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Letter6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR GapMid2

section Prefix

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem prefix_branch_letter' (hodd : n % 2 = 1) (hτ : 10 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5))) {A B A'' E B'' : Wd m}
    (hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'')
    (hZ : A'' ++ E ++ B'' ∈ S47.SCan (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    (h2 : B'' = [] ∧ ∃ A₀ A₁ E₁ : Wd m, A₀ ∈ (rankData T (tieCR T) (T.dec 1)).Can ∧ A₁ <+: A₀ ∧
      CanTriAt n τ T.Rel 1 1 E₁ [] E ∧ A₁ = A'' ++ E₁ ∧ T.can 1 A₁ = A'' ++ E)
    {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') : False := by
  obtain ⟨rfl, A₀, A₁, E₁, hA₀, hA₁, -, -, hcan⟩ := h2
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have i2 := Final.comp_ih2 T (T.dec 1) (by omega) (by omega)
  have hAc : A₀ ∈ (ctxR T).Can := by rw [ctxR_Can]; exact i2 hA₀
  have hnf : Low.NF n A₀ := (Rank2.mem_Can_ctxR1 T hcan1 hodd (by omega)).mp hAc
  have hnf1 : Low.NF n A₁ := hnf.infix hA₁.isInfix
  have hZe : A'' ++ E = A₁ := by rw [← hcan, hcan1, Rank2.can1_nf hodd hnf1]
  have hXA : A'' ++ E ++ [] <+: A₀ := by rw [List.append_nil, hZe]; exact hA₁
  have hA''X : A'' <+: A'' ++ E ++ [] := ⟨E, by simp⟩
  have hcZ : cZ T (tieCR T) (T.dec 1) A'' E [] = canRw T (tieCR T) (A'' ++ E ++ []) :=
    P719a.canEqAt_ext T (T.dec 1) (by omega) hn hodd hT _ hZ
  obtain ⟨q₀, t, Bk, hCalt, hAlt⟩ := HA _ hZ
  have hstart : ∀ P u S, Turned T (tieCR T) (A'' ++ E ++ []) P u S → P.length < A''.length := by
    intro P u S hTu
    by_contra hge
    simp only [not_lt] at hge
    have hl := congrArg List.length hTu.1.1
    simp only [List.length_append, List.length_nil] at hl
    have hin : u <:+: E := GapMid.infix_of_pos (A := A'') (C := []) (by simp) hTu.1.1 hge
      (by omega)
    obtain ⟨a, ha, hfa, hθ⟩ := hTu.1.2.2
    have hal := (hC.root_primitive a ha).length_pos
    have hpow : GapMid.pw a τ <:+: u := GapMid.pow_infix_of_frac hal hfa
      (by have : (τ + 1) * a.length ≤ (5 * τ + 3) * a.length := Nat.mul_le_mul_right _ (by omega)
          omega)
    exact E_noPow T le_rfl (by omega) hC hI.1.2.2.2.2.1 ha (hpow.trans hin)
  exact letter_prefix' T hT hcan1 hodd hτ hn kappa0_ok hA₀ hXA hA''X hZ hstart hAlt
    (C := cZ T (tieCR T) (T.dec 1) A'' E []) (hcZ.trans hCalt) hI.2.2 hV hmid

end Prefix

section Final

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem letter_of_data' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 18 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    {A B A'' E B'' : Wd m} (hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'')
    (hdata : MidPoorData' T A'' E B'' ((n : ℚ) - (9 * (τ : ℚ) + 5))) {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') : False := by
  have hcan1 : ∀ X, T.can 1 X = Low.can1 n X := hI3.2 rfl
  obtain ⟨X, L, m₁, m₂, m₃, R, hX, hXd, hp₁, hp₂, hp₃, hLA, hRB, hcZ⟩ := hdata
  obtain ⟨q₀, t, Bk, hCalt, hAlt⟩ := HA X hX
  obtain ⟨A₁, hA₁⟩ := hI.1.2.2.1
  obtain ⟨B₀, hB₀⟩ := hI.1.2.2.2.1
  exact letter_core' T hT hcan1 hodd hτ hn kappa0_ok hI.1.1 hI.1.2.1 ⟨A₁, hA₁⟩ ⟨B₀, hB₀⟩ hX hXd
    hp₁ hp₂ hp₃ hLA hRB hAlt (C := cZ T (tieCR T) (T.dec 1) A'' E B'') (hcZ.trans hCalt) hV hmid

include hT in
theorem midLetter2_full' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 18 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    (HS : SeamPoor2' T ((n : ℚ) - (9 * (τ : ℚ) + 5))) : MidLetter2 T := by
  intro A B A'' E B'' hI V hV hd hno hmid
  have hcan1 : ∀ X, T.can 1 X = Low.can1 n X := hI3.2 rfl
  have hLV : LetterV T V := ⟨hV, hd, hno⟩
  by_cases hZ : A'' ++ E ++ B'' ∈ S47.SCan (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5))
  · rcases hI.2.1 with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | h2
    · exact letter_of_data' T hT hI3 hodd hτ hn HA hI
        (midPoorData_prod' T hT hI3 hodd (by omega) hn ⟨hZ, A0, B0, hA0, hB0, e1, e2, e3⟩) hLV hmid
    · exact prefix_branch_letter' T hT hcan1 hodd (by omega) hn HA hI hZ h2 hLV hmid
  · exact letter_of_data' T hT hI3 hodd hτ hn HA hI (HS A B A'' E B'' hI hZ) hLV hmid

include hT in
theorem midLetter2_closed' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 18 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) : MidLetter2 T :=
  midLetter2_full' T hT hI3 hodd hτ hn
    (altLetter2_holds T hT (hI3.2 rfl) hodd (by omega) hn)
    (seamPoor2_holds' T hT (hI3.2 rfl) (by omega) hn hodd)

include hT in
theorem gapMidAct_rank2_of_r78' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 18 ≤ τ)
    (hn : 38 * τ + 18 ≤ n)
    (H78 : ∀ (A B A'' E B'' V : Wd m), Inst T (tieCR T) (T.dec 1) A B A'' E B'' → NonRoot T V →
      R78 (ctxR T) V →
      ¬ (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') :
    P719a.GapMidAct T (Final.DF T) (CyclFree T (Final.DF T)) := by
  have HLet := midLetter2_closed' T hT hI3 hodd hτ hn
  intro A B A'' E B'' hH hAct hne V hVp hVc hVrel hV
  have hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'' := ⟨hH, hAct, hne⟩
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hlow : ∀ j, 1 ≤ j → j ≤ 1 → (List.replicate n V).flatten ∉ T.Rel j := by
    intro j h1 h2
    have := hVrel j h1 (by omega)
    rwa [setData_rel_of_le T _ h2] at this
  have htop : (List.replicate n V).flatten ∉ relDef T := by
    have := hVrel (1 + 1) (by omega) le_rfl
    rw [setData_rel_succ] at this
    exact this
  have hNR : NonRoot T V := ⟨hVp, hVc, hlow, htop⟩
  by_cases hroot : ∃ c ∈ (ctxR T).Root, CycContains V (List.replicate τ c).flatten
  · obtain ⟨c, hcR, hcc⟩ := hroot
    exact H78 A B A'' E B'' V hI hNR (Rank2.r78_of_cyc T hC hcR (by omega) hcc) hV
  · simp only [not_exists, not_and] at hroot
    rcases Low.r78_or_letter_two T hT hC (by omega) (by omega) hVc hVp hlow htop with h78 | ⟨d', hd'⟩
    · exfalso
      obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := h78
      apply hroot (a₀ ++ a₁) ha ⟨kr, ?_⟩
      rw [hrot]
      exact (S71.pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
    · exact HLet A B A'' E B'' hI V hNR ⟨d', hd'⟩ hroot hV

end Final

end Letter6

end BurnsideOdd
