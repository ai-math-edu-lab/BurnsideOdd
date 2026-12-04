import BurnsideOdd.GapLongH
import BurnsideOdd.GapLongE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Inv

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem scan_winv_ctxR (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) {κ : ℚ} {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) κ) :
    winv (RankR.ctxR T).inv X ∈ S47.SCan (RankR.ctxR T) κ := by
  have hC := (RankR.hyps T hn1 hτ hτn).1
  have hinv : ∀ Y ∈ (RankR.ctxR T).Can, winv (RankR.ctxR T).inv Y ∈ (RankR.ctxR T).Can := by
    intro Y hY
    rw [RankR.ctxR_Can] at hY ⊢
    rw [RankR.ctxR_winv]
    exact T.invRev_mem_can le_rfl hY
  exact S47.scan_inv hC hinv hX

theorem canRwWinv_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ0 : κ ≤ (n : ℚ) - (9 * (τ : ℚ) + 5)) :
    CanRwWinv T κ := by
  intro X hX
  have hXi := scan_winv_ctxR T (by omega) (by omega) (by omega) hX
  refine ⟨hXi, ?_⟩
  have E := P719a.canEqAt_ext T (T.dec k) hτ hn hodd hT
  have h1 := E _ (S47.scan_mono hκ0 hXi)
  have h2 := E _ (S47.scan_mono hκ0 hX)
  rw [← h1, ← h2, RankR.ctxR_winv, RankR.ctxR_winv]
  exact Final.comp_ih7 T (T.dec k) hτ hn hodd hT X

theorem turned_winv (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X P u S : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) (h : (RankR.ctxR T).LongOcc (5 * τ + 3) X P u S) :
    P.length ∈ turnedX T X ↔ S.length ∈ turnedX T (winv (RankR.ctxR T).inv X) := by
  let _ := RankR.fbOrd m
  exact Thin.canCfgW_winv (RankR.ctxR_std T (by omega) (by omega)) (RankR.ctxR_can_winv T)
    (RankR.ctxR_tri_winv T) (by rw [RankR.ctxR_n]; omega) H h

theorem turned_mem_labels {X : Wd m} {a : ℕ} (ha : a ∈ turnedX T X) : a ∈ labsX T X :=
  (SideSys.mem_canCfg.mp ha).1

theorem turned_last_first (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X P u S : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) (h : (RankR.ctxR T).LongOcc (5 * τ + 3) X P u S)
    (hP : P.length ∈ turnedX T X) (hmax : ∀ t ∈ turnedX T X, t ≤ P.length) :
    S.length ∈ turnedX T (winv (RankR.ctxR T).inv X) ∧
      ∀ t ∈ turnedX T (winv (RankR.ctxR T).inv X), S.length ≤ t := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hcan := RankR.ctxR_can_winv T
  have Hw := L510.wordHyp_winv hC hcan H
  have hww : winv (RankR.ctxR T).inv (winv (RankR.ctxR T).inv X) = X := winv_winv hC.inv_inv X
  refine ⟨(turned_winv T hτ hn H h).mp hP, fun t ht => ?_⟩
  have htl := turned_mem_labels T ht
  obtain ⟨P₂, u₂, S₂, h₂, hP₂⟩ := RankR.ofWord_label_occ hC Hw htl
  have h₂' := RankR.longOcc_winv hC h₂
  rw [hww] at h₂'
  have hT2 : (winv (RankR.ctxR T).inv S₂).length ∈ turnedX T X := by
    have k := (turned_winv T hτ hn Hw h₂).mp (by rw [hP₂]; exact ht)
    rw [hww] at k
    rwa [winv_length]
  have hle := hmax _ hT2
  rw [winv_length] at hle
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  have lX := congrArg List.length h.1
  have lX₂ := congrArg List.length h₂'.1
  simp only [List.length_append, winv_length] at lX lX₂
  rcases Nat.eq_or_lt_of_le hle with e | hlt
  ·
    have ho1 : OccAt (RankR.ctxR T) (5 * τ + 3) X P.length u := ⟨P, S, h, rfl⟩
    have ho2 : OccAt (RankR.ctxR T) (5 * τ + 3) X P.length (winv (RankR.ctxR T).inv u₂) :=
      ⟨_, _, h₂', by rw [winv_length, e]⟩
    have := ho1.unique ho2
    rw [this, winv_length] at lX
    omega
  · have ho1 : OccAt (RankR.ctxR T) (5 * τ + 3) X P.length u := ⟨P, S, h, rfl⟩
    have ho2 : OccAt (RankR.ctxR T) (5 * τ + 3) X S₂.length (winv (RankR.ctxR T).inv u₂) :=
      ⟨_, _, h₂', winv_length _ _⟩
    have := ho2.lt_end hC hθ ho1 hlt
    rw [winv_length] at this
    omega

theorem can_invRev_mem (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {A : Wd m}
    (hA : A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) :
    winv (RankR.ctxR T).inv A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := by
  obtain ⟨B, rfl⟩ := hA
  rw [RankR.ctxR_winv]
  exact ⟨FreeGroup.invRev B, Final.comp_ih7 T dec hτ hn hodd hT B⟩

theorem suffix_can_winv (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {R₀ B : Wd m}
    (hB : B ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hR : R₀ <:+ B) :
    winv (RankR.ctxR T).inv R₀ <+: winv (RankR.ctxR T).inv B ∧
      winv (RankR.ctxR T).inv B ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := by
  refine ⟨?_, can_invRev_mem T dec hT hodd hτ hn hB⟩
  obtain ⟨t, rfl⟩ := hR
  exact ⟨winv (RankR.ctxR T).inv t, by rw [winv_append]⟩

end Inv

end GapMid

end BurnsideOdd
