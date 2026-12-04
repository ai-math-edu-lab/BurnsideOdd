import BurnsideOdd.Rank2G

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c

variable {m n τ : ℕ}

def Bdry (G₁ G₂ : Wd m) : Prop :=
  G₁ ≠ [] ∧ G₂ ≠ [] ∧ ∀ a ∈ G₁.getLast?, ∀ b ∈ G₂.head?, a.1 ≠ b.1

theorem last_syl_in {L₀ A G₁ G₂ : Wd m} {c : Fin m × Bool} {e : ℕ}
    (h : L₀ ++ List.replicate e c = A ++ G₁ ++ G₂) (hb : Bdry G₁ G₂) :
    ∃ G₂', L₀ = A ++ G₁ ++ G₂' := by
  obtain ⟨hG₁, hG₂, hj⟩ := hb
  rcases List.append_eq_append_iff.mp h with ⟨cs, hAG, hrep⟩ | ⟨c', hL, -⟩
  · by_cases hcs : cs = []
    · subst hcs
      exact ⟨[], by rw [List.append_nil]; simpa using hAG.symm⟩
    · exfalso
      have hlast : (A ++ G₁).getLast? = cs.getLast? := by
        rw [hAG, List.getLast?_append_of_ne_nil _ hcs]
      obtain ⟨a, ha⟩ : ∃ a, G₁.getLast? = some a := by
        cases hh : G₁.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hh) hG₁
        | some a => exact ⟨a, rfl⟩
      rw [List.getLast?_append_of_ne_nil _ hG₁, ha] at hlast
      obtain ⟨b, G₂t, rfl⟩ : ∃ b G₂t, G₂ = b :: G₂t := by
        cases G₂ with
        | nil => exact absurd rfl hG₂
        | cons b G₂t => exact ⟨b, G₂t, rfl⟩
      have hac : a = c := by
        have : a ∈ List.replicate e c := by
          rw [hrep]; exact List.mem_append_left _ (List.mem_of_getLast? hlast.symm)
        exact eq_of_mem_rep this
      have hbc : b = c := by
        have : b ∈ List.replicate e c := by rw [hrep]; simp
        exact eq_of_mem_rep this
      exact hj a ha b (by simp) (by rw [hac, hbc])
  · exact ⟨c', hL⟩

theorem first_syl_in {S₀ B G₁ G₂ : Wd m} {d : Fin m × Bool} {g : ℕ}
    (h : List.replicate g d ++ S₀ = G₁ ++ G₂ ++ B) (hb : Bdry G₁ G₂) :
    ∃ G₁', S₀ = G₁' ++ G₂ ++ B := by
  obtain ⟨hG₁, hG₂, hj⟩ := hb
  have h' : List.replicate g d ++ S₀ = G₁ ++ (G₂ ++ B) := by rw [h, List.append_assoc]
  rcases List.append_eq_append_iff.mp h' with ⟨as, hG, hS⟩ | ⟨cs, hrep, hS⟩
  ·
    exact ⟨as, by rw [hS, List.append_assoc]⟩
  ·
    by_cases hcs : cs = []
    · subst hcs
      exact ⟨[], by simpa using hS.symm⟩
    · exfalso
      obtain ⟨a, ha⟩ : ∃ a, G₁.getLast? = some a := by
        cases hh : G₁.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hh) hG₁
        | some a => exact ⟨a, rfl⟩
      obtain ⟨b, G₂t, rfl⟩ : ∃ b G₂t, G₂ = b :: G₂t := by
        cases G₂ with
        | nil => exact absurd rfl hG₂
        | cons b G₂t => exact ⟨b, G₂t, rfl⟩
      obtain ⟨c₀, cs', rfl⟩ : ∃ c₀ cs', cs = c₀ :: cs' := by
        cases cs with
        | nil => exact absurd rfl hcs
        | cons c₀ cs' => exact ⟨c₀, cs', rfl⟩
      have hbc : b = c₀ := by
        have := congrArg List.head? hS
        simpa using this
      have had : a = d := by
        have : a ∈ List.replicate g d := by
          rw [hrep]; exact List.mem_append_left _ (List.mem_of_getLast? ha)
        exact eq_of_mem_rep this
      have hc₀d : c₀ = d := by
        have : c₀ ∈ List.replicate g d := by rw [hrep]; simp
        exact eq_of_mem_rep this
      exact hj a ha b (by simp) (by rw [had, hbc, hc₀d])

section State

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

variable {ι : Type*} [DecidableEq ι]

include hT hcan1 in
theorem step_prefix (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) {j : ι} {P x k y S b : Wd m}
    (ho : s.Occ (ctxR T) j P x k y S b) {A G₁ G₂ : Wd m} (hP : P = A ++ G₁ ++ G₂)
    (hb : Bdry G₁ G₂) : ∃ Y, (s.step (ctxR T) j).word = A ++ G₁ ++ Y := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_τ, ctxR_S]; omega
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, -, hun, T2, hv'⟩ :=
    TState.turn_data hC hτS hs ho
  have hword := TState.step_word_of_occ hC (by rw [ctxR_S]; omega) (by rw [ctxR_S, ctxR_τ]; omega)
    hτS s hs ho ha hv
  obtain ⟨hM, -, -, -⟩ := occAux_data _ _ _ ho
  have hA : NF n (P ++ (x ++ k ++ y) ++ S) := by
    rw [← TState.occ_word ho]
    exact (mem_Can_ctxR1 T hcan1 hodd (by omega)).mp hs.1
  have hvl : τ ≤ v.length := by
    have hl := congrArg List.length T2.hv
    simp only [List.length_append] at hl
    have hal := (hC.root_primitive a ha).length_pos
    rw [ctxR_τ] at hv'
    nlinarith
  rw [ctxR_n] at hun
  obtain ⟨L₀, V, S₀, c, c₁, d₁, d, e, f, h, g, hL, -, hS, hP₀, hS₀, -, -, -, -, -, -, -, -, -, -,
    hres⟩ := turn_shape T hT hcan1 hodd (by omega) (by omega) (by omega) ha hA hM hv hun hvl
  obtain ⟨G₂', hL₀⟩ := last_syl_in (hL.symm.trans hP) hb
  have nL : NF n (L₀ ++ List.replicate e c) := by
    rw [← hL]; exact hA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS : NF n (List.replicate g d ++ S₀) := by
    rw [← hS]; exact hA.infix List.infix_append_right
  have := hres L₀ S₀ nL hP₀ nS hS₀
  rw [← hL, ← hS] at this
  refine ⟨G₂' ++ can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
    can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀, ?_⟩
  rw [hword, this, hL₀]
  simp [List.append_assoc]

include hT hcan1 in
theorem step_suffix (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) {j : ι} {P x k y S b : Wd m}
    (ho : s.Occ (ctxR T) j P x k y S b) {B G₁ G₂ : Wd m} (hS : S = G₁ ++ G₂ ++ B)
    (hb : Bdry G₁ G₂) : ∃ Y, (s.step (ctxR T) j).word = Y ++ G₂ ++ B := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_τ, ctxR_S]; omega
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, -, hun, T2, hv'⟩ :=
    TState.turn_data hC hτS hs ho
  have hword := TState.step_word_of_occ hC (by rw [ctxR_S]; omega) (by rw [ctxR_S, ctxR_τ]; omega)
    hτS s hs ho ha hv
  obtain ⟨hM, -, -, -⟩ := occAux_data _ _ _ ho
  have hA : NF n (P ++ (x ++ k ++ y) ++ S) := by
    rw [← TState.occ_word ho]
    exact (mem_Can_ctxR1 T hcan1 hodd (by omega)).mp hs.1
  have hvl : τ ≤ v.length := by
    have hl := congrArg List.length T2.hv
    simp only [List.length_append] at hl
    have hal := (hC.root_primitive a ha).length_pos
    rw [ctxR_τ] at hv'
    nlinarith
  rw [ctxR_n] at hun
  obtain ⟨L₀, V, S₀, c, c₁, d₁, d, e, f, h, g, hL, -, hS', hP₀, hS₀, -, -, -, -, -, -, -, -, -, -,
    hres⟩ := turn_shape T hT hcan1 hodd (by omega) (by omega) (by omega) ha hA hM hv hun hvl
  obtain ⟨G₁', hS₀e⟩ := first_syl_in (hS'.symm.trans hS) hb
  have nL : NF n (L₀ ++ List.replicate e c) := by
    rw [← hL]; exact hA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS : NF n (List.replicate g d ++ S₀) := by
    rw [← hS']; exact hA.infix List.infix_append_right
  have := hres L₀ S₀ nL hP₀ nS hS₀
  rw [← hL, ← hS'] at this
  refine ⟨L₀ ++ can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
    can1 n (List.replicate h d₁ ++ List.replicate g d) ++ G₁', ?_⟩
  rw [hword, this, hS₀e]
  simp [List.append_assoc]

include hT hcan1 in
theorem iso_left_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup) {q j : ι}
    (hqm : succOf q s.labels = some j) {Pq xq kq yq Sq bq Pm xm km ym Sm bm M₁ M₂ : Wd m}
    (hoq : s.Occ (ctxR T) q Pq xq kq yq Sq bq) (hom : s.Occ (ctxR T) j Pm xm km ym Sm bm)
    (hb : Bdry M₁ M₂) (hS : Sq = (M₁ ++ M₂) ++ ((xm ++ km ++ ym) ++ Sm))
    {P' x' k' y' S' b' : Wd m} (h' : (s.step (ctxR T) j).Occ (ctxR T) q P' x' k' y' S' b') :
    y' = yq := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hPm : Pm = (Pq ++ (xq ++ kq ++ yq)) ++ M₁ ++ M₂ := by
    have h1 := (TState.occ_word hom).symm.trans (TState.occ_word hoq)
    rw [hS] at h1
    have h2 : Pm ++ ((xm ++ km ++ ym) ++ Sm) =
        ((Pq ++ (xq ++ kq ++ yq)) ++ M₁ ++ M₂) ++ ((xm ++ km ++ ym) ++ Sm) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  obtain ⟨Y, hword⟩ := step_prefix T hT hcan1 hodd hτ hτn hs hom hPm hb
  obtain ⟨hMq, -, -, -⟩ := occAux_data _ _ _ hoq
  have hSq : Sq = M₁ ++ (M₂ ++ ((xm ++ km ++ ym) ++ Sm)) := by
    rw [hS]; simp [List.append_assoc]
  rw [hSq] at hMq
  have hMq' : (ctxR T).MaxOcc Pq (xq ++ kq ++ yq) (M₁ ++ Y) := hMq.change_right hb.1
  obtain ⟨hk', hPx⟩ := occAux_step_pred s.tail [] s.head hnd hqm hoq h'
  rw [hk'] at h'
  obtain ⟨hM', hb', hfb', hkb'⟩ := occAux_data _ _ _ h'
  have hyS : y' ++ S' = yq ++ (M₁ ++ Y) := by
    have h4 := (TState.occ_word h').symm.trans hword
    have h5 : ((P' ++ x') ++ kq) ++ (y' ++ S') =
        ((Pq ++ xq) ++ kq) ++ (yq ++ (M₁ ++ Y)) := by
      simpa [List.append_assoc] using h4
    rw [hPx] at h5
    exact List.append_cancel_left h5
  exact (hC.maxOcc_unique hM' hMq' hPx hyS hb' (RankCtx.fracPower_core hfb') hkb').2

include hT hcan1 in
theorem iso_right_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {s : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup) {q j : ι}
    (hqm : succOf q s.labels = some j) {Pq xq kq yq Sq bq Pm xm km ym Sm bm M₁ M₂ : Wd m}
    (hoq : s.Occ (ctxR T) q Pq xq kq yq Sq bq) (hom : s.Occ (ctxR T) j Pm xm km ym Sm bm)
    (hb : Bdry M₁ M₂) (hS : Sq = (M₁ ++ M₂) ++ ((xm ++ km ++ ym) ++ Sm))
    {P' x' k' y' S' b' : Wd m} (h' : (s.step (ctxR T) q).Occ (ctxR T) j P' x' k' y' S' b') :
    x' = xm := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hS' : Sq = M₁ ++ M₂ ++ ((xm ++ km ++ ym) ++ Sm) := by rw [hS]
  obtain ⟨Y, hword⟩ := step_suffix T hT hcan1 hodd hτ hτn hs hoq hS' hb
  obtain ⟨hMm, -, -, -⟩ := occAux_data _ _ _ hom
  have hPm : Pm = (Pq ++ (xq ++ kq ++ yq) ++ M₁) ++ M₂ := by
    have h1 := (TState.occ_word hom).symm.trans (TState.occ_word hoq)
    rw [hS] at h1
    have h2 : Pm ++ ((xm ++ km ++ ym) ++ Sm) =
        ((Pq ++ (xq ++ kq ++ yq) ++ M₁) ++ M₂) ++ ((xm ++ km ++ ym) ++ Sm) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  rw [hPm] at hMm
  have hMm' : (ctxR T).MaxOcc (Y ++ M₂) (xm ++ km ++ ym) Sm := hMm.change_left hb.2.1
  obtain ⟨hk', hyS⟩ := occAux_step_succ s.tail [] s.head hnd hqm hom h'
  rw [hk'] at h'
  obtain ⟨hM', hb', hfb', hkb'⟩ := occAux_data _ _ _ h'
  have hP : P' ++ x' = (Y ++ M₂) ++ xm := by
    have h4 := (TState.occ_word h').symm.trans hword
    have h5 : (P' ++ x') ++ (km ++ (y' ++ S')) = ((Y ++ M₂) ++ xm) ++ (km ++ (ym ++ Sm)) := by
      simpa [List.append_assoc] using h4
    rw [hyS] at h5
    exact List.append_cancel_right h5
  exact (hC.maxOcc_unique hM' hMm' hP hyS hb' (RankCtx.fracPower_core hfb') hkb').1

end State

end Rank2

end BurnsideOdd
