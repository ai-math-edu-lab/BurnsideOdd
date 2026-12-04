import BurnsideOdd.Rank2T
import BurnsideOdd.Rank2Q

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c L510 Thin Final

variable {m n τ : ℕ}

theorem adj_or_rep : ∀ (X : Wd m), FreeGroup.IsReduced X →
    (∃ (U V : Wd m) (p q : Fin m × Bool), X = U ++ [p, q] ++ V ∧ p.1 ≠ q.1) ∨
      ∀ z ∈ X, ∀ w ∈ X, z = w
  | [], _ => Or.inr (by simp)
  | [a], _ => Or.inr (by simp)
  | a :: b :: L, h => by
    rw [FreeGroup.isReduced_cons_cons] at h
    rcases adj_or_rep (b :: L) h.2 with ⟨U, V, p, q, e, hne⟩ | hall
    · exact Or.inl ⟨a :: U, V, p, q, by rw [e]; rfl, hne⟩
    · by_cases hab : a.1 = b.1
      · have hab' : a = b := Prod.ext hab (h.1 hab)
        right
        have key : ∀ z ∈ a :: b :: L, z = b := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hab'
          · exact hall z hz b (by simp)
        intro z hz w hw
        rw [key z hz, key w hw]
      · exact Or.inl ⟨[], L, a, b, rfl, hab⟩

theorem bdry_pair {X : Wd m} (hXr : CycRed X) {d : Fin m × Bool} {kd : ℕ}
    (hd : List.replicate τ d <:+: X.rotate kd) (hτ : 1 ≤ τ) (hnd : ∃ z ∈ X, z ≠ d) :
    ∃ (U V : Wd m) (p q : Fin m × Bool), X = U ++ [p, q] ++ V ∧ p.1 ≠ q.1 := by
  have hr : FreeGroup.IsReduced X := FreeGroup.IsReduced.infix hXr (List.prefix_append _ _).isInfix
  rcases adj_or_rep X hr with h | hall
  · exact h
  · exfalso
    obtain ⟨z, hz, hzd⟩ := hnd
    have hdX : d ∈ X := by
      have : d ∈ X.rotate kd := hd.subset (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      exact (List.mem_rotate).mp this
    exact hzd (hall z hz d hdX)

section Letter

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
theorem blocker_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) :
    Blocker (ctxR T) (Bdry (m := m)) where
  gap := by
    intro s t hs ht a₀ P x k y x' k' y' M₁ M₂ Z₁ Z₂ c c' hb ho ho' hu
    have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
    have hτS : (ctxR T).τ ≤ 2 * (ctxR T).S + 2 := by rw [ctxR_τ, ctxR_S]; omega
    have hS1 : 1 ≤ (ctxR T).S := by rw [ctxR_S]; omega
    have hSle : (ctxR T).S ≤ (ctxR T).τ + 1 := by rw [ctxR_S, ctxR_τ]; omega
    obtain ⟨Y₁, hY₁⟩ := step_suffix T hT hcan1 hodd hτ hτn hs ho (B := Z₁) rfl hb
    obtain ⟨Y₂, hY₂⟩ := step_suffix T hT hcan1 hodd hτ hτn ht ho' (B := Z₂) rfl hb
    obtain ⟨a, v, -, -, -, -, -, -, -, -, -, ha, hv, -⟩ := TState.turn_data hC hτS hs ho
    obtain ⟨a₂, v₂, -, -, -, -, -, -, -, -, -, ha₂, hv₂, -⟩ := TState.turn_data hC hτS ht ho'
    rw [← hu] at hv₂
    obtain ⟨-, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
    have hlen : ((ctxR T).τ + 1) * c.length ≤ (x ++ k ++ y).length := by
      simp only [List.length_append]
      omega
    have hal : a.length = c.length :=
      hC.root_length_eq hcr ha hfc (RankCtx.IsCompl.fracPower hv) hlen
    have hal₂ : a₂.length = c.length :=
      hC.root_length_eq hcr ha₂ hfc (RankCtx.IsCompl.fracPower hv₂) hlen
    have hcl := (hC.root_primitive c hcr).length_pos
    obtain ⟨rfl, rfl⟩ := isCompl_unique hC ha hv hv₂ (by omega) (by
      have : c.length ≤ ((ctxR T).τ + 1) * c.length := Nat.le_mul_of_pos_left _ (by omega)
      omega)
    have e₁ := TState.step_word_of_occ hC hS1 hSle hτS s hs ho ha hv
    have hv' : (ctxR T).IsCompl a (x' ++ k' ++ y') v := by rw [← hu]; exact hv
    have e₂ := TState.step_word_of_occ hC hS1 hSle hτS t ht ho' ha hv'
    rw [can_ctxR1 T hcan1] at e₁ e₂
    have c₁ : cl T ((Y₁ ++ M₂) ++ Z₁) = cl T ((P ++ v ++ M₁ ++ M₂) ++ Z₁) := by
      rw [← hY₁, e₁, cl_can1 T hT hodd]
      simp only [List.append_assoc]
    have c₂ : cl T ((Y₂ ++ M₂) ++ Z₂) = cl T ((P ++ v ++ M₁ ++ M₂) ++ Z₂) := by
      rw [← hY₂, e₂, cl_can1 T hT hodd]
      simp only [List.append_assoc]
    rw [cl_append T (Y₁ ++ M₂) Z₁, cl_append T (P ++ v ++ M₁ ++ M₂) Z₁] at c₁
    rw [cl_append T (Y₂ ++ M₂) Z₂, cl_append T (P ++ v ++ M₁ ++ M₂) Z₂] at c₂
    have d₁ := mul_right_cancel c₁
    have d₂ := mul_right_cancel c₂
    have n₁ : NF n (Y₁ ++ M₂) := by
      have := nf_can1 (m := m) (by omega) hodd (P ++ v ++ (M₁ ++ M₂ ++ Z₁))
      rw [← e₁, hY₁] at this
      exact this.infix (List.prefix_append _ _).isInfix
    have n₂ : NF n (Y₂ ++ M₂) := by
      have := nf_can1 (m := m) (by omega) hodd (P ++ v ++ (M₁ ++ M₂ ++ Z₂))
      rw [← e₂, hY₂] at this
      exact this.infix (List.prefix_append _ _).isInfix
    have hY : Y₁ ++ M₂ = Y₂ ++ M₂ := nf_unique T hcan1 hodd n₁ n₂ (rel_of_cl T (d₁.trans d₂.symm))
    have hY' : Y₁ = Y₂ := List.append_cancel_right hY
    subst hY'
    exact ⟨Y₁, hY₁, hY₂⟩
  iso := by
    intro s hs hnd q j hqm Pq xq kq yq Sq bq Pm xm km ym Sm bm M₁ M₂ hoq hom hb hS P' x' k' y' S'
      b' h'
    exact iso_left_letter T hT hcan1 hodd hτ hτn hs hnd hqm hoq hom hb hS h'

theorem case3_letter (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ} (hθ : 5 * τ + 3 ≤ θ)
    {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hd : List.replicate τ d <:+: X.rotate kd)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten)
    (hcom : CommonLt2 (ctxR T) θ X) (L R : Wd m) (N₁ : ℕ) : Case3 (ctxR T) θ L X R N₁ := by
  intro N j e u hN hj hjN he ho
  have hWl := pow_len (W := L ++ (List.replicate N X).flatten ++ R) rfl
  by_cases h2 : L.length + j * X.length + e + u.length ≤ L.length + N * X.length
  · exact no_occ_inside T hτ hτn hθ hd hno rfl ho (by omega) h2
  · have hBase : (j + 9) * X.length ≤ N * X.length := Nat.mul_le_mul_right _ hjN
    have eBase : (j + 9) * X.length = j * X.length + 9 * X.length := by ring
    have := hcom _ L R N (L.length + j * X.length + e) (L.length + j * X.length + e)
      (L.length + N * X.length) u rfl ho le_rfl (by omega) (by omega) (by omega) le_rfl
    omega

theorem right8_of7 {α : Type*} {C : RankCtx α} {θ : ℕ} {lam mm : ℕ → ℕ} {lo hi : ℕ} {X : List α}
    (h : Right712At C θ lam mm lo hi X 7) : Right712At C θ lam mm lo hi X 8 := by
  intro P u M R Pre H hlong hmeas hreg hpre
  refine h P u M R (Pre ++ X) H hlong hmeas ?_ ?_
  · rw [← hreg, x8_left, List.append_assoc]
  · simp only [List.length_append]
    omega

include hT hcan1 in
theorem named8_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hLW : LetterWord T X) :
    Named8 (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X (tieCR T) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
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
  have K₀ := ctxR_std T (by omega) (by omega)
  have hR8i : Right712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1)
      (winv (ctxR T).inv X) 8 := by
    rw [ctxR_winv]
    exact right8_of7 (right712_letter T hT hcan1 hodd hτ hτn le_rfl hci hdi hndi hnoi)
  letI := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact ⟨K₀, ctxR_can_winv T, ctxR_tri_winv T,
    right8_of7 (right712_letter T hT hcan1 hodd hτ hτn le_rfl hXr hd hnd hno),
    L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) hR8i,
    L510.tieAgree_tieCR T (by omega) (by omega) 0 _,
    thinR_tieC_g K₀ (by rw [ctxR_S, ctxR_τ]) D (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) _ _,
    thinL_tieC_g K₀ (by rw [ctxR_S, ctxR_τ]) Di' (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1)
      (ctxR_can_winv T) (ctxR_tri_winv T) (by rw [ctxR_n]; omega) _ _⟩

end Letter

end Rank2

end BurnsideOdd
