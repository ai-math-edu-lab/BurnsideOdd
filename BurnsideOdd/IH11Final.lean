import BurnsideOdd.BlockG
import BurnsideOdd.Thin
import BurnsideOdd.LowRankB

namespace BurnsideOdd

namespace IH11F

set_option linter.unusedSectionVars false

open RankCtx RankR Ind L510 S71 S71b S71c

variable {m n τ k : ℕ}

theorem htop_inv (T : TowerFull m n τ 0 (k : ℕ∞)) (hC : (ctxR T).Axioms) {A : Wd m}
    (htop : (List.replicate n A).flatten ∉ relDef T) :
    (List.replicate n (FreeGroup.invRev A)).flatten ∉ relDef T := by
  intro hm
  have hr : FreeGroup.invRev A ∈ (ctxR T).Root := (mem_root T).2 hm
  have hr' := hC.root_inv _ hr
  rw [ctxR_winv, FreeGroup.invRev_invRev] at hr'
  exact htop ((mem_root T).1 hr')

theorem ih11_of_std (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (ctx6 T (tieCR T))) (hT : T.toTower.RelSpecUpTo k)
    (hτ : 15 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hp : Primitive A) (hc : CycRed A)
    (hrel : ∀ j, j ≤ k → (List.replicate n A).flatten ∉ T.Rel j)
    (K : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq A)
    (Ki : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv A)) :
    ∀ (L₁ R₁ L₂ R₂ : Wd m),
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈
        (rankData T (tieCR T) dec).Can := by
  intro L₁ R₁ L₂ R₂ h1 h2 N hN
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  rw [memCan_iff_H T (tieCR T) dec H (by omega) (by omega) hT] at h1 h2 ⊢
  obtain ⟨hs1, hf1⟩ := h1
  obtain ⟨hs2, hf2⟩ := h2
  have K₀ := ctxR_std T (by omega) (by omega)
  have hSτ : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have hR7 : Blk.Right712AtL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A :=
    Blk.right712L_done hC hSτ K
  have hR7i : Blk.Right712AtL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1)
      (winv (ctxR T).inv A) :=
    Blk.right712L_done hC hSτ Ki
  have NB : Blk.NamedBL (ctxR T) (5 * (ctxR T).τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A
      (tieCR T) :=
    ⟨K₀, ctxR_can_winv T, ctxR_tri_winv T, hR7,
      Blk.left712AtL_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) hR7i,
      L510.tieAgree_tieCR T (by omega) (by omega) 0 _,
      Thin.thinR_tower T (by omega) (by omega) K 0 _,
      Thin.thinL_tower T (by omega) (by omega) Ki 0 _⟩
  have hκ : ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) +
      ((7 * (ctxR T).τ + 4 : ℕ) : ℚ) ≤ ((ctxR T).n : ℚ) := by
    rw [ctxR_τ, ctxR_n]
    push_cast
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  have hr := Blk.cor_7_16BL hC rfl K NB
    (L510.noTurnOfFixed hC (rootNotInv_ctxR T (by omega) hC)) hτ hκ
    (ih11Prev_of T hp hc hrel) hN hs1 hs2 hf1 hf2
  exact ⟨hr.1, hr.2⟩

theorem ih11_final_at (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (ctx6 T (tieCR T))) (hT : T.toTower.RelSpecUpTo k)
    (hτ : 15 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hp : Primitive A) (hc : CycRed A)
    (hrel : ∀ j, j ≤ k → (List.replicate n A).flatten ∉ T.Rel j)
    (htop : (List.replicate n A).flatten ∉ relDef T)
    (h78 : R78 (ctxR T) A) (h78i : R78 (ctxR T) (FreeGroup.invRev A)) :
    ∀ (L₁ R₁ L₂ R₂ : Wd m),
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈
        (rankData T (tieCR T) dec).Can := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have K := std_of T (by omega) hn hp htop h78
  have Ki : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv A) := by
    rw [ctxR_winv]
    exact std_of T (by omega) hn (S41.primitive_invRev hp) (htop_inv T hC htop) h78i
  exact ih11_of_std T dec H hT hτ hn hp hc hrel K Ki

theorem ih11_final_H (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (ctx6 T (tieCR T))) (hT : T.toTower.RelSpecUpTo k)
    (hr78 : k < 2 → ∀ X : Wd m, Primitive X → CycRed X →
      (∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) →
      (List.replicate n X).flatten ∉ relDef T → R78 (ctxR T) X)
    (hτ : 15 ≤ τ) (hn : 36 * τ + 16 ≤ n) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉
        (setData T (rankData T (tieCR T) dec)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈
        (rankData T (tieCR T) dec).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hrelk : ∀ j, j ≤ k → (List.replicate n A).flatten ∉ T.Rel j := by
    intro j hj
    have := hrel j (by omega)
    rwa [setData_rel_of_le T _ hj] at this
  have htop : (List.replicate n A).flatten ∉ relDef T := by
    have := hrel (k + 1) le_rfl
    rwa [setData_rel_succ] at this
  have h1' := h1
  rw [memCan_iff_H T (tieCR T) dec H (by omega) (by omega) hT] at h1'
  have hW : L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ T.Can k := by
    have := h1'.1.1; rwa [ctxR_Can] at this
  have hXW : (List.replicate τ A).flatten <:+: L₁ ++ (List.replicate τ A).flatten ++ R₁ :=
    ⟨L₁, R₁, rfl⟩
  have hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n A).flatten ∉ T.Rel j :=
    fun j _ hj => hrelk j hj
  have h78 : R78 (ctxR T) A := r78_of' T hr78 hC (by omega) (by omega) hp hc hW hXW hlow htop
  have K := std_of T (by omega) hn hp htop h78
  have Ki := std_inv T hr78 hC (by omega) hn hp hc hW hXW hlow htop
  exact ih11_of_std T dec H hT hτ hn hp hc hrelk K Ki L₁ R₁ L₂ R₂ h1 h2 N hN

theorem ih11_tower_final (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hr78 : k < 2 → ∀ X : Wd m, Primitive X → CycRed X →
      (∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) →
      (List.replicate n X).flatten ∉ relDef T → R78 (ctxR T) X)
    (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉
        (setData T (rankData T (tieCR T) dec)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈
        (rankData T (tieCR T) dec).Can :=
  ih11_final_H T dec (Final.hyp_tieCR T (by omega) hn hodd hT) hT hr78 hτ (by omega)

theorem ih11_ge3 (T : TowerFull m n τ 0 (k : ℕ∞)) (hk : 2 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can :=
  ih11_tower_final T (T.dec k) hT hodd (fun hk2 => absurd hk2 (by omega)) hτ hn

end IH11F

end BurnsideOdd
