import BurnsideOdd.N38
import BurnsideOdd.Deep38B
import BurnsideOdd.RunClsIB
import BurnsideOdd.NLow2C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Deep38

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

section Mid

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem gapMid_cls8C38 (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ5 : 5 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (hW : 38 * τ + 18 ≤ n) {K Mc Ms Mo Mb N₀ : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀)
    (hMc : Mc + 2 ≤ N₀) (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (hτN : N₀ + 1 ≤ τ) (HR : RunClsAll8C T dec d K Mc Ms Mo Mb)
    {A B A'' E B'' : Wd m} (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') {V : Wd m}
    (hV : NonRoot T V) (h78 : R78 (RankR.ctxR T) V) :
    ¬ (List.replicate τ V).flatten <:+:
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := by
  have hdq : ((11 * τ + 5 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hdBase : (9 * (τ : ℚ) + 5) ≤ (d : ℚ) := by push_cast at hdq; linarith
  have G := WinLow.spaceStructRem8_holds T (RankR.tieCR T) dec (κ := (n : ℚ) - d) (by omega)
    (by omega) (by linarith)
  have SD := seamDataA_holds_n T dec (by omega) d (by omega) hn hW hodd hT
  rintro ⟨L₁, R₁, hw⟩
  obtain ⟨a₀, a₁, X₁, kr, mm, hR, hch⟩ :=
    r78_choice T (RankR.hyps T (by omega) (by omega) (by omega)).1 h78
  have := window_cls8C T dec hk hT hodd hτ5 hW d (by linarith) G SD hK hKN hMc hMs hMo hMb
    HR hI hV hR hch (N := τ) hw.symm
  omega

theorem gapMidAct_cls8C38 (hk : 2 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ5 : 5 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (hW : 38 * τ + 18 ≤ n) {K Mc Ms Mo Mb N₀ : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀)
    (hMc : Mc + 2 ≤ N₀) (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (hτN : N₀ + 1 ≤ τ) (HR : RunClsAll8C T dec d K Mc Ms Mo Mb) :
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
  exact gapMid_cls8C38 T dec (by omega) hT hodd hτ5 d hd hn hW hK hKN hMc hMs hMo hMb hτN HR
    ⟨hH, hAct, hne⟩ hNR
    (r78_ctxR T hk (RankR.hyps T (by omega) (by omega) (by omega)).1 (by omega) (by omega)
      hVc hVp hlow htop) hV

end Mid

section Rank2

open GapMid2 RankR

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem gapMidAct_cls_rank2_8C38 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτl : 18 ≤ τ)
    (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n) (hW : 38 * τ + 18 ≤ n)
    {K Mc Ms Mo Mb N₀ : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀)
    (hMc : Mc + 2 ≤ N₀) (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (hτN : N₀ + 1 ≤ τ) (HR : RunClsAll8C T (T.dec 1) d K Mc Ms Mo Mb) :
    P719a.GapMidAct T (Final.DF T) (CyclFree T (Final.DF T)) :=
  Letter6.gapMidAct_rank2_of_r78' T hT hI3 hodd hτl hW
    (fun _ _ _ _ _ _ hI hNR h78 =>
      gapMid_cls8C38 T (T.dec 1) le_rfl hT hodd (by omega) d hd hn hW hK hKN hMc hMs hMo hMb hτN
        HR hI hNR h78)

end Rank2

section Top

variable {m n τ : ℕ}

theorem infinite_of_runCls8C38 (hm : 2 ≤ m) (hτl : 18 ≤ τ) {N₀ : ℕ} (hτN : N₀ + 1 ≤ τ)
    (hodd : n % 2 = 1) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (hW : 38 * τ + 18 ≤ n)
    {K Mc Ms Mo Mb : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀)
    (hMc : Mc + 2 ≤ N₀) (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (HR : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Final5.Inv3 T → RunClsAll8C T (T.dec (k + 1)) d K Mc Ms Mo Mb) :
    Infinite (Burnside m n) := by
  refine NLow2.infinite_of_mid7'' hm (by omega) hW hodd fun k T hT hI => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact gapMidAct_cls_rank2_8C38 T hT hI hodd hτl d hd hn hW hK hKN hMc hMs hMo hMb hτN
      (HR 0 T hT hI)
  · exact gapMidAct_cls8C38 T (T.dec (k + 1)) (by omega) hT hodd (by omega) d hd hn hW hK hKN hMc
      hMs hMo hMb hτN (HR k T hT hI)

def CountD38 (m n τ b' : ℕ) : Prop :=
  ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
    Final5.Inv3 T → L718.ZoneCountL T (T.dec (k + 1)) ((n - 14 * τ - 4) / 2) b'

theorem infinite_of_freeCrossB8C_d38 (hm : 2 ≤ m) (hτl : 18 ≤ τ) {N₀ : ℕ} (hτN : N₀ + 1 ≤ τ)
    (hodd : n % 2 = 1) (hW : 38 * τ + 18 ≤ n) {b' : ℕ} (hbN : b' + 12 ≤ N₀) {K : ℕ}
    (hK : 11 ≤ K) (hKN : K + 4 ≤ N₀) (HZ : CountD38 m n τ b')
    (HO : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Final5.Inv3 T → FreeCrossB8C T (T.dec (k + 1)) ((n - 14 * τ - 4) / 2) K) :
    Infinite (Burnside m n) :=
  infinite_of_runCls8C38 hm hτl hτN hodd ((n - 14 * τ - 4) / 2) (by omega) (by omega) hW
    (K := K) (Mc := 5) (Ms := b' + 10) (Mo := b' + 5) (Mb := b') (by omega) hKN (by omega)
    (by omega) (by omega) (by omega)
    (fun k T hT hI =>
      ⟨freeCrossL_holds T (T.dec (k + 1)) (by omega) hT hodd (by omega) hW (by omega) hK,
        freeCrossR_holds T (T.dec (k + 1)) (by omega) hT hodd (by omega) hW (by omega) hK,
        HO k T hT hI,
        chainRunL5 T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega) _,
        chainRunR5 T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega) _,
        straddleRun_of_zonesMid T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega)
          (HZ k T hT hI),
        oneEndRunL_of_zones5 T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega)
          (HZ k T hT hI),
        oneEndRunR_of_zones5 T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega)
          (HZ k T hT hI),
        unreachedRun_of_zones T (T.dec (k + 1)) (HZ k T hT hI)⟩)

end Top

end Deep38

end BurnsideOdd
