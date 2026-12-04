import BurnsideOdd.Rank2B
import BurnsideOdd.IH11Final

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open S71 S71b S71c RankR Ind

variable {m n τ : ℕ}

def LetterWord (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (X : Wd m) : Prop :=
  Primitive X ∧ CycRed X ∧ X ∉ (ctxR T).Root ∧
    (∃ d : Fin m × Bool, CycContains X (List.replicate τ d)) ∧
    ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten

def LetterCase (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) : Prop :=
  ∀ X : Wd m, LetterWord T X →
    Right712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 7 ∧
    ThinR (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X (tieCR T) ∧
    ThinL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X (tieCR T)

theorem letterWord_inv (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hC : (ctxR T).Axioms)
    {X : Wd m} (h : LetterWord T X) : LetterWord T (FreeGroup.invRev X) := by
  obtain ⟨hp, hc, hnr, ⟨d, hd⟩, hno⟩ := h
  refine ⟨S41.primitive_invRev hp, S41.cycRed_invRev hc, fun hr => ?_, ⟨(d.1, !d.2), ?_⟩,
    fun c hcR hcc => ?_⟩
  · have := hC.root_inv _ hr
    rw [ctxR_winv, FreeGroup.invRev_invRev] at this
    exact hnr this
  · have := cycContains_invRev hd
    rwa [invRev_replicate] at this
  · have h2 := cycContains_invRev hcc
    rw [FreeGroup.invRev_invRev, S41.invRev_pow] at h2
    have hc' := hC.root_inv _ hcR
    rw [ctxR_winv] at hc'
    exact hno _ hc' h2

theorem ih11_rank2_letter (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
    (hodd : n % 2 = 1) (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hL : LetterCase T) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ 1 + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  have H := Final.hyp_tieCR T (by omega) hn hodd hT
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have K₀ := ctxR_std T (by omega) (by omega)
  have hrelk : ∀ j, j ≤ 1 → (List.replicate n A).flatten ∉ T.Rel j := fun j hj => by
    have := hrel j (by omega)
    rwa [setData_rel_of_le T _ hj] at this
  have htop : (List.replicate n A).flatten ∉ relDef T := by
    have := hrel (1 + 1) le_rfl
    rwa [setData_rel_succ] at this
  by_cases hroot : ∃ c ∈ (ctxR T).Root, CycContains A (List.replicate τ c).flatten
  · obtain ⟨c, hcR, hcc⟩ := hroot
    have h78 := r78_of_cyc T hC hcR (by omega) hcc
    have hci : CycContains (FreeGroup.invRev A)
        (List.replicate τ (FreeGroup.invRev c)).flatten := by
      have := cycContains_invRev hcc
      rwa [S41.invRev_pow] at this
    have hcR' : FreeGroup.invRev c ∈ (ctxR T).Root := by
      have := hC.root_inv _ hcR
      rwa [ctxR_winv] at this
    have h78i := r78_of_cyc T hC hcR' (by omega) hci
    exact IH11F.ih11_final_at T (T.dec 1) H hT hτ (by omega) hp hc hrelk htop h78 h78i
      L₁ R₁ L₂ R₂ h1 h2 N hN
  · simp only [not_exists, not_and] at hroot
    have hs1 := ((memCan_iff_H T (tieCR T) (T.dec 1) H (by omega) (by omega) hT).1 h1).1
    have hW : L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ T.Can 1 := by
      have := hs1.1
      rwa [ctxR_Can] at this
    have hX := cycl_of T le_rfl (by omega) hp hc hW ⟨L₁, R₁, rfl⟩ (fun j _ hj => hrelk j hj)
    rcases Low.r78_or_letter_two T hT hC (by omega) (by omega) hX hp (fun j _ hj => hrelk j hj)
        htop with h78 | ⟨d, hd⟩
    · obtain ⟨c, hcR, hcc⟩ := cyc_of_r78 T h78
      exact absurd hcc (hroot c hcR)
    have hLW : LetterWord T A := ⟨hp, hc, fun h => htop ((mem_root T).1 h), ⟨d, hd⟩, hroot⟩
    obtain ⟨hR7, hTR, hTL⟩ := hL A hLW
    have hR7i := (hL _ (letterWord_inv T hC hLW)).1
    have hL7 := L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T)
      (by rw [ctxR_winv]; exact hR7i)
    obtain ⟨kd, hkd⟩ := hd
    have hfree : ∀ c ∈ (ctxR T).Root, ∀ w, FracPower c w →
        ¬ List.replicate (ctxR T).τ d <:+: w :=
      fun c hc w hw => root_no_letter T (by omega) hc hw d
    refine ih11_of_parts T (T.dec 1) H hT hτ (by omega) hp.length_pos hTR hTL hR7 hL7
      (commonLt2_letter (C := ctxR T) hkd hfree) ?_ L₁ R₁ L₂ R₂ h1 h2 N hN
    intro L₁ R₁ L₂ R₂ S hS hs1 hs2
    exact lemma_7_17_letter (C := ctxR T) (by rw [ctxR_τ]; omega) hkd hfree
      (ih11Prev_of T hp hc hrelk) hs1 hs2 le_rfl le_rfl hS

end Rank2

end BurnsideOdd
