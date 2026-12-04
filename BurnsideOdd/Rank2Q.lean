import BurnsideOdd.Rank2P

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c L510 Thin

variable {m n τ : ℕ}

section Letter

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

def LetterBlk (τ : ℕ) (Bk : Wd m) : Prop :=
  ∃ (N₁ : Wd m) (x : Fin m × Bool) (e : ℕ), Bk = N₁ ++ List.replicate e x ∧ τ ≤ e ∧
    N₁ ≠ [] ∧ ∀ z ∈ N₁.getLast?, z.1 ≠ x.1

include hT hcan1 in
theorem thinData_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X.rotate kd) (hnd : ∃ z ∈ X, z ≠ d)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) :
    ThinData (ctxR T) (5 * τ + 3) X (LetterBlk τ) where
  xpos := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  eltwo := by
    intro W Pre R₀ b v hW ho hb
    have hXl : 0 < X.length := by
      obtain ⟨z, hz, -⟩ := hnd
      exact List.length_pos_of_mem hz
    rcases classify T hτ hτn le_rfl hd hno hW ho with h | h
    · exact h.2
    · omega
  inside := by
    intro W Pre R₀ b v hW ho hb hend
    exact no_occ_inside T hτ hτn le_rfl hd hno hW ho (by omega) (by omega)
  after := by
    intro Pre e he
    have hW₀ : Pre ++ (List.replicate 7 X).flatten = Pre ++ (List.replicate 7 X).flatten ++ [] := by
      simp
    have hl7 : (Pre ++ (List.replicate 7 X).flatten).length = Pre.length + 7 * X.length := by
      rw [List.length_append, length_flatten_replicate]
    obtain ⟨M₁, M₂, x, e', hW, he', hM₁, -, hl, -⟩ := gap_lblock (by omega) hXr hd hnd hW₀
      (s := e) (e := Pre.length + 7 * X.length) he (by omega) (by rw [hl7])
    refine ⟨M₁ ++ List.replicate e' x, M₂, ⟨M₁, x, e', rfl, he', hM₁, hl⟩, fun Q => ?_⟩
    have hdrop : (Pre ++ (List.replicate 7 X).flatten).drop e =
        win (Pre ++ (List.replicate 7 X).flatten) e (Pre.length + 7 * X.length - e) := by
      unfold win
      rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]
    rw [List.drop_append_of_le_length (by omega), hdrop, hW]
    simp [List.append_assoc]
  hat := by
    intro s t hs hnd ht hndt hBs D Z h γ hγ hγD mm hm hmγ hbefγ P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀'
      S₀' b₀' ho₀ ho₀' Bk Z₁ Z₂ hBk hS₀ hS₀' P x k y S b x' k' y' S' b' ho ho' hu P₁ w₁ S₁ P₂ w₂
      S₂ H₁ H₂
    obtain ⟨N₁, x0, e, rfl, he, hN₁, hl⟩ := hBk
    exact hat_transfer_letter T hT hcan1 hodd hτ hτn hs hnd ht hndt hBs h hγ hγD hm hmγ hbefγ
      ho₀ ho₀' he hN₁ hl hS₀ hS₀' ho ho' hu H₁ H₂

theorem not_rep_of_letter (hτ : 5 ≤ τ) {X : Wd m} (hp : Primitive X) {d : Fin m × Bool} {kd : ℕ}
    (hd : List.replicate τ d <:+: X.rotate kd) : ∃ z ∈ X, z ≠ d := by
  by_contra hcon
  push_neg at hcon
  have hX : X = (List.replicate X.length [d]).flatten := by
    rw [List.flatten_replicate_singleton, List.eq_replicate_iff]
    exact ⟨rfl, hcon⟩
  have h1 := hp [d] X.length hX
  have := hd.length_le
  simp only [List.length_replicate, List.length_rotate] at this
  omega

include hT hcan1 in
theorem letterCase_holds (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) :
    LetterCase T := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  intro X hLW
  have hLWi := letterWord_inv T hC hLW
  obtain ⟨hp, hc, -, ⟨d, kd, hd⟩, hno⟩ := hLW
  have hXr : CycRed X := hc
  have hnd := not_rep_of_letter hτ hp hd
  obtain ⟨hpi, hci, -, ⟨di, kdi, hdi⟩, hnoi⟩ := hLWi
  have hndi := not_rep_of_letter hτ hpi hdi
  have D := thinData_letter T hT hcan1 hodd hτ hτn hXr hd hnd hno
  have Di := thinData_letter T hT hcan1 hodd hτ hτn hci hdi hndi hnoi
  have Di' : ThinData (ctxR T) (5 * τ + 3) (winv (ctxR T).inv X) (LetterBlk τ) := by
    rw [ctxR_winv]; exact Di
  letI := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  refine ⟨right712_letter T hT hcan1 hodd hτ hτn le_rfl hXr hd hnd hno, ?_, ?_⟩
  · exact thinR_tieC_g (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) D
      (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) _ _
  · exact thinL_tieC_g (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) Di'
      (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) (ctxR_can_winv T) (ctxR_tri_winv T)
      (by rw [ctxR_n]; omega) _ _

include hT hcan1 in
theorem ih11_rank2_final (hodd : n % 2 = 1) (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ 1 + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can :=
  ih11_rank2_letter T hT hodd hτ hn (letterCase_holds T hT hcan1 hodd (by omega) (by omega))

end Letter

end Rank2

end BurnsideOdd
