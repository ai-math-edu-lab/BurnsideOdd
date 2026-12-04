import BurnsideOdd.GapMid2
import BurnsideOdd.GapOld
import BurnsideOdd.Rank2Q

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid2

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR

section Letter

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem letter_tools (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) :
    Right712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 7 ∧
    Left712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 7 ∧
    ThinR (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X (tieCR T) ∧
    ThinL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X (tieCR T) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have LC := Rank2.letterCase_holds T hT hcan1 hodd hτ hn
  obtain ⟨hR, hTR, hTL⟩ := LC X hX
  have hRi := (LC _ (Rank2.letterWord_inv T hC hX)).1
  have K₀ := ctxR_std T (by omega) (by omega)
  refine ⟨hR, L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) ?_, hTR, hTL⟩
  rw [ctxR_winv]; exact hRi

include hT hcan1 in
theorem decLetterL (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {P u M' R R' Pre : Wd m}
    (H : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ R)))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ R')))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ R)) P u (M' ++ R))
    (hreg : Pre ++ (List.replicate 7 X).flatten = P ++ u ++ M')
    (hpre : P.length + u.length ≤ Pre.length) :
    (P.length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (P ++ u ++ (M' ++ R)))
        (P ++ u ++ (M' ++ R)) ↔
      P.length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (P ++ u ++ (M' ++ R')))
        (P ++ u ++ (M' ++ R'))) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hR7, hL7, hTR, hTL⟩ := letter_tools T hT hcan1 hodd hτ hn hX
  have K₀ := ctxR_std T (by omega) (by omega)
  have hXl : 0 < X.length := hX.1.length_pos
  have e7 : ((List.replicate 7 X).flatten).length = 7 * X.length := length_flatten_replicate _ _
  have hQl : (P ++ u ++ M').length = Pre.length + 7 * X.length := by
    rw [← hreg, List.length_append, e7]
  have eW : ∀ Q : Wd m, P ++ u ++ (M' ++ Q) = (P ++ u ++ M') ++ Q := fun Q => by
    simp only [List.append_assoc]
  have hwin : ∀ Q : Wd m, win (P ++ u ++ (M' ++ Q)) 0 ((P ++ u ++ M').length - 0) = P ++ u ++ M' := by
    intro Q
    rw [eW, Nat.sub_zero]
    simp only [win, List.drop_zero]
    exact List.take_left' rfl
  have ho : OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ (M' ++ R)) P.length u := ⟨P, M' ++ R, hl, rfl⟩
  have hX7 : win (P ++ u ++ (M' ++ R)) Pre.length (7 * X.length) = (List.replicate 7 X).flatten := by
    have e : P ++ u ++ (M' ++ R) = Pre ++ (List.replicate 7 X).flatten ++ R := by
      rw [eW, ← hreg]
    rw [← e7]; exact win_of_eq e
  have hlenW : ∀ Q : Wd m, (P ++ u ++ (M' ++ Q)).length = (P ++ u ++ M').length + Q.length := by
    intro Q; simp only [List.length_append]; omega
  have key := decide_eqB (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (lo := 0)
    (hi := 2 * (ctxR T).n + 1) (X := X) (tieW := tieCR T) hC K₀ (ctxR_can_winv T)
    (ctxR_tri_winv T) hR7 hL7 (L510.tieAgree_tieCR T (by omega) (by omega) 0 _) hTR hTL
    (W := P ++ u ++ (M' ++ R)) (W' := P ++ u ++ (M' ++ R')) (s := 0) (e := (P ++ u ++ M').length)
    (s' := 0) (a := P.length) (u := u) H H' ho (by rw [hwin R, hwin R']) (Nat.zero_le _)
    (by simp only [List.length_append]; omega) (by rw [hlenW]; omega) (by rw [hlenW]; omega)
    (by rcases Nat.eq_zero_or_pos P.length with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h)
    (Or.inl (by omega)) (meas_all hC H ho) (Or.inl ⟨rfl, rfl⟩)
    (Or.inr ⟨Pre.length, by omega, Nat.zero_le _, by omega, hX7⟩)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
  simpa using key

include hT hcan1 in
theorem decLetterR (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {L L' M u R Suf : Wd m}
    (H : (ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hreg : (List.replicate 7 X).flatten ++ Suf = M ++ u) (hM : 0 < M.length) :
    ((L ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (L ++ M ++ u ++ R))
        (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (L' ++ M ++ u ++ R))
        (L' ++ M ++ u ++ R)) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hR7, hL7, hTR, hTL⟩ := letter_tools T hT hcan1 hodd hτ hn hX
  have K₀ := ctxR_std T (by omega) (by omega)
  have hXl : 0 < X.length := hX.1.length_pos
  have e7 : ((List.replicate 7 X).flatten).length = 7 * X.length := length_flatten_replicate _ _
  have hlen : ∀ L₀ : Wd m, (L₀ ++ M ++ u ++ R).length = L₀.length + (M ++ u ++ R).length := by
    intro L₀; simp only [List.length_append]; omega
  have hdrop : ∀ L₀ : Wd m, (L₀ ++ M ++ u ++ R).drop L₀.length = M ++ u ++ R := by
    intro L₀; simp [List.append_assoc]
  have ho : OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M).length u := ⟨L ++ M, R, hl, rfl⟩
  have hw : win (L ++ M ++ u ++ R) L.length ((L ++ M ++ u ++ R).length - L.length) =
      win (L' ++ M ++ u ++ R) L'.length ((L ++ M ++ u ++ R).length - L.length) := by
    rw [win_full, hdrop, show (L ++ M ++ u ++ R).length - L.length =
      (L' ++ M ++ u ++ R).length - L'.length by rw [hlen, hlen]; omega, win_full, hdrop]
  have hLE : LeftEnd7 X (L ++ M ++ u ++ R) L.length (L ++ M).length u.length := by
    refine ⟨Suf, ?_⟩
    have e : L ++ M ++ u ++ R = L ++ (M ++ u) ++ R := by simp only [List.append_assoc]
    have h1 := win_of_eq e
    rw [show (L ++ M).length + u.length - L.length = (M ++ u).length by
      simp only [List.length_append]; omega, h1, ← hreg]
  have key := decide_eqB (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (lo := 0)
    (hi := 2 * (ctxR T).n + 1) (X := X) (tieW := tieCR T) hC K₀ (ctxR_can_winv T)
    (ctxR_tri_winv T) hR7 hL7 (L510.tieAgree_tieCR T (by omega) (by omega) 0 _) hTR hTL
    (W := L ++ M ++ u ++ R) (W' := L' ++ M ++ u ++ R) (s := L.length)
    (e := (L ++ M ++ u ++ R).length) (s' := L'.length) (a := (L ++ M).length) (u := u) H H' ho hw
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) le_rfl
    (by rw [hlen, hlen]; omega)
    (Or.inl (by simp only [List.length_append]; omega))
    (Or.inr ⟨rfl, by rw [hlen, hlen]; omega⟩) (meas_all hC H ho) (Or.inr hLE)
    (Or.inl ⟨rfl, by rw [hlen, hlen]; omega⟩) (Or.inl ⟨rfl, by rw [hlen, hlen]; omega⟩)
    (Or.inr (Or.inr ⟨rfl, by rw [hlen, hlen]; omega⟩))
  have e : L'.length + ((L ++ M).length - L.length) = (L' ++ M).length := by
    simp only [List.length_append]; omega
  rw [e] at key
  exact key

end Letter

section Named

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

def LetterV (V : Wd m) : Prop :=
  NonRoot T V ∧ (∃ d : Fin m × Bool, CycContains V (List.replicate τ d)) ∧
    ∀ c ∈ (ctxR T).Root, ¬ CycContains V (List.replicate τ c).flatten

variable (hT : T.toTower.RelSpecUpTo 1) (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

theorem kappa0_ok : ((n : ℚ) - (9 * (τ : ℚ) + 5)) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
  push_cast
  have : (0 : ℚ) ≤ τ := by positivity
  linarith

end Named

end GapMid2

end BurnsideOdd
