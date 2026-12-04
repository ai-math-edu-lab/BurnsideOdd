import BurnsideOdd.Rank2U
import BurnsideOdd.IH13Two

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c L510 Thin Final S72 S72c S72e

variable {m n τ : ℕ}

section Letter

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
theorem cor714For_letter (dec : Wd m → Wd m → Dec10 m) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 16 ≤ n) {κ : ℕ} (hκ : κ + (7 * τ + 4) ≤ n)
    (hbr : ∀ A, A ∈ SCanAt (setData T (rankData T (tieCR T) dec)).toTower κ 1 →
      (setData T (rankData T (tieCR T) dec)).can (1 + 1) A = canRw T (tieCR T) A)
    {X : Wd m} (hLW : LetterWord T X) :
    Cor714For (setData T (rankData T (tieCR T) dec)).toTower 1 κ X := by
  intro hp _ _ L Rw N₀ hscan
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hsc : ∀ N, N₀ ≤ N → L ++ (List.replicate N X).flatten ++ Rw ∈ S47.SCan (ctxR T) (κ : ℚ) :=
    fun N hN => scanAt_sub T (tieCR T) dec (hscan N hN)
  have HA : ∀ N, max N₀ 16 ≤ N →
      (ctxR T).WordHyp (5 * τ + 3) (L ++ (List.replicate N X).flatten ++ Rw) := by
    intro N hN
    refine wordHyp_of_scan rfl (by rw [ctxR_τ]; omega) ?_ (hsc N (by omega))
    rw [ctxR_τ, ctxR_n]
    exact_mod_cast hκ
  have NB := named8_letter T hT hcan1 hodd hτ (by omega) hLW
  obtain ⟨-, hc, -, ⟨d, kd, hd⟩, hno⟩ := hLW
  have hnd := not_rep_of_letter hτ hp hd
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  have hfree : ∀ c ∈ (ctxR T).Root, ∀ w, FracPower c w → ¬ List.replicate (ctxR T).τ d <:+: w :=
    fun c hc w hw => root_no_letter T (by omega) hc hw d
  have hcom : CommonLt2 (ctxR T) (5 * τ + 3) X := commonLt2_letter (C := ctxR T) hd hfree
  obtain ⟨U, V, p, q, hX, hpq⟩ := bdry_pair hc hd (by omega) hnd
  have hUV : X ++ X = U ++ ([p] ++ [q]) ++ (V ++ X) := by
    calc X ++ X = (U ++ [p, q] ++ V) ++ X := by rw [← hX]
      _ = U ++ ([p] ++ [q]) ++ (V ++ X) := by simp
  have hblk : ∀ A B : Wd m, Bdry (A ++ [p]) ([q] ++ B) := by
    intro A B
    refine ⟨by simp, by simp, ?_⟩
    intro a ha b hb
    simp at ha hb
    subst ha
    subst hb
    exact hpq
  have hbi : ∀ A B : Wd m, Bdry (A ++ winv (ctxR T).inv [q]) (winv (ctxR T).inv [p] ++ B) := by
    intro A B
    rw [ctxR_winv, ctxR_winv]
    refine ⟨by simp [FreeGroup.invRev], by simp [FreeGroup.invRev], ?_⟩
    intro a ha b hb
    simp [FreeGroup.invRev] at ha hb
    subst ha
    subst hb
    exact fun h => hpq h.symm
  obtain ⟨γ, N₂, Lt, Rt, Y, hcj, hY⟩ := cor_7_14_8B hC (blocker_letter T hT hcan1 hodd hτ (by omega))
    hcom hXl hUV hblk hbi NB (N₁ := max N₀ 16) HA
    (case3_letter T hτ (by omega) le_rfl hd hno hcom L Rw (max N₀ 16))
  refine ⟨γ, max N₂ (max N₀ 16), Lt, Rt, Y, fun N hN => ?_, conj_of_cjR T (tieCR T) dec hcj⟩
  rw [hbr _ (hscan N (by omega))]
  exact hY N (by omega)

include hT hcan1 in
theorem cor714Letter_holds (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) :
    Cor714Letter T := by
  intro X hp hcr hnr hd hno
  exact cor714For_letter T hT hcan1 (T.dec 1) hodd hτ (by omega) (by omega)
    (fun B hB => lemma622_at T (tieCR T) (T.dec 1) (hyp_tieCR T hτ hn hodd hT)
      (l617_tieCR T (by omega) (by omega) hT)
      (tieCorrEx_tieCR_done T hτ (by omega) hodd hT (rank1Sides_of_eq T (by omega) (by omega)))
      (by omega) (by omega) hB) ⟨hp, hcr, hnr, hd, hno⟩

end Letter

end Rank2

end BurnsideOdd
