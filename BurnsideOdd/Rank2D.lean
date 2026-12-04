import BurnsideOdd.Rank2C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low

variable {m : ℕ}

section Pure

theorem can1_nf {n : ℕ} (hodd : n % 2 = 1) : ∀ {A : Wd m}, NF n A → can1 n A = A
  | [], _ => rfl
  | c :: L, h => by
    have hL : NF n L := h.infix (List.suffix_cons c L).isInfix
    rw [can1_cons, can1_nf hodd hL]
    cases L with
    | nil => rfl
    | cons d L' =>
      simp only [push]
      have hd : d ≠ li c := by
        intro e
        have := adj_eq (L₁ := []) (L₂ := L') h.1 (by rw [e])
        rw [e] at this
        exact li_ne c this.symm
      rw [if_neg hd, if_neg]
      intro hp
      have := h.2 c (n / 2 + 1) (by
        refine List.IsPrefix.isInfix ?_
        rw [List.replicate_succ]
        exact (List.prefix_cons_inj c).mpr hp)
      omega

theorem nf_two_runs_ne {n e f : ℕ} {c c₁ : Fin m × Bool} (he : 2 * e < n) (hf : 2 * f < n)
    (hne : c.1 ≠ c₁.1) : NF n (List.replicate e c ++ List.replicate f c₁) := by
  refine NF.append (nf_rep c he) (nf_rep c₁ hf) ?_
  intro a ha b hb
  rw [eq_of_mem_rep (List.mem_of_getLast? ha), eq_of_mem_rep (List.mem_of_head? hb)]
  exact hne

end Pure

section Tower

variable {n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

abbrev N1 : Subgroup (FreeGroup (Fin m)) := relN T.Rel 1

include hT in
theorem n1_letter (c : Fin m × Bool) : FreeGroup.mk (List.replicate n c) ∈ N1 T := by
  apply Subgroup.subset_normalClosure
  refine ⟨_, ⟨1, le_rfl, ?_⟩, rfl⟩
  rw [(hT 1 le_rfl).1 rfl]
  refine ⟨[c], by rw [List.flatten_replicate_singleton], ?_, rfl⟩
  show FreeGroup.IsReduced (List.replicate n c ++ List.replicate n c)
  rw [← List.replicate_add]
  exact isReduced_rep _ _

include hcan1 in
theorem can1_congr {A B : Wd m} (h : (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ N1 T) :
    can1 n A = can1 n B := by
  rw [← hcan1, ← hcan1]
  exact (T.toTower.ih8 1 le_rfl A B).mp h

include hcan1 in
theorem nf_unique (hodd : n % 2 = 1) {A B : Wd m} (hA : NF n A) (hB : NF n B)
    (h : (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ N1 T) : A = B := by
  rw [← can1_nf hodd hA, ← can1_nf hodd hB]
  exact can1_congr T hcan1 h

noncomputable abbrev cl (X : Wd m) : FreeGroup (Fin m) ⧸ N1 T :=
  QuotientGroup.mk' (N1 T) (FreeGroup.mk X)

theorem cl_append (X Y : Wd m) : cl T (X ++ Y) = cl T X * cl T Y := by
  unfold cl
  rw [← FreeGroup.mul_mk, map_mul]

theorem rel_of_cl {A B : Wd m} (h : cl T A = cl T B) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ N1 T := pi_eq_iff.mp h

include hT in
theorem cl_can1 (hodd : n % 2 = 1) (X : Wd m) : cl T (can1 n X) = cl T X :=
  (pi_eq_iff.mpr (can1_mem hodd (n1_letter T hT) X)).symm

include hT hcan1 in
theorem can1_eq_of (hodd : n % 2 = 1) (hn3 : 3 ≤ n) {X B : Wd m} (hB : NF n B) (h : cl T X = cl T B) :
    can1 n X = B :=
  nf_unique T hcan1 hodd (nf_can1 hn3 hodd X) hB
    (rel_of_cl T ((cl_can1 T hT hodd X).trans h))

include hT hcan1 in
theorem can1_two_runs (hodd : n % 2 = 1) (hn3 : 3 ≤ n) {e f : ℕ} {c c₁ : Fin m × Bool} (he : 2 * e < n)
    (hf : 2 * f < n) (hcc : 1 ≤ e → 1 ≤ f → c ≠ li c₁) :
    (1 ≤ e + f → can1 n (List.replicate e c ++ List.replicate f c₁) ≠ []) ∧
    (1 ≤ e → ∀ a ∈ (can1 n (List.replicate e c ++ List.replicate f c₁)).head?, a.1 = c.1) ∧
    (1 ≤ f → ∀ a ∈ (can1 n (List.replicate e c ++ List.replicate f c₁)).getLast?,
      a.1 = c₁.1) := by
  have hnm : (e = 0 ∨ f = 0 ∨ c.1 ≠ c₁.1) →
      can1 n (List.replicate e c ++ List.replicate f c₁) =
        List.replicate e c ++ List.replicate f c₁ := by
    intro h
    apply can1_nf hodd
    rcases h with rfl | rfl | h
    · simpa using nf_rep c₁ hf
    · simpa using nf_rep c he
    · exact nf_two_runs_ne he hf h
  by_cases hm : e = 0 ∨ f = 0 ∨ c.1 ≠ c₁.1
  · rw [hnm hm]
    refine ⟨fun h => by simp; omega, fun he1 a ha => ?_, fun hf1 a ha => ?_⟩
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp [List.replicate_succ] at ha
      rw [← ha]
    · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [List.getLast?_append, List.replicate_succ', List.getLast?_append] at ha
      simp at ha
      rw [← ha]
  · simp only [not_or, not_not] at hm
    obtain ⟨he0, hf0, hg⟩ := hm
    have hcc' : c = c₁ := by
      have h1 := hcc (by omega) (by omega)
      obtain ⟨c1, c2⟩ := c
      obtain ⟨d1, d2⟩ := c₁
      simp only at hg
      subst hg
      cases c2 <;> cases d2 <;> simp_all [li]
    subst hcc'
    rw [← List.replicate_add]
    have key : ∃ j b, can1 n (List.replicate (e + f) c) = List.replicate j b ∧ 1 ≤ j ∧
        b.1 = c.1 := by
      by_cases h2 : 2 * (e + f) < n
      · exact ⟨e + f, c, can1_nf hodd (nf_rep c h2), by omega, rfl⟩
      · refine ⟨n - (e + f), li c, can1_eq_of T hT hcan1 hodd hn3 (nf_rep _ (by omega)) ?_,
          by omega, rfl⟩
        have := flip_mem (N := N1 T) (n1_letter T hT) [] [] c (a := e + f) (b := n - (e + f))
          (by omega)
        simp only [List.nil_append, List.append_nil] at this
        exact pi_eq_iff.mpr this
    obtain ⟨j, b, hj, hj1, hb⟩ := key
    rw [hj]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ⟨fun _ => by simp, fun _ a ha => ?_, fun _ a ha => ?_⟩
    · simp [List.replicate_succ] at ha
      rw [← ha, hb]
    · rw [List.replicate_succ', List.getLast?_append] at ha
      simp at ha
      rw [← ha, hb]

theorem head_gen_append {X Y : Wd m} (hX : X ≠ []) {g : Fin m} (h : ∀ a ∈ X.head?, a.1 = g) :
    ∀ a ∈ (X ++ Y).head?, a.1 = g := by
  intro a ha
  cases X with
  | nil => exact absurd rfl hX
  | cons x X => exact h a (by simpa using ha)

include hT hcan1 in
theorem turn_explicit (hodd : n % 2 = 1) (hn3 : 3 ≤ n) {P₀ V S₀ : Wd m} {c c₁ d₁ d : Fin m × Bool}
    {e f h g : ℕ}
    (hP : NF n (P₀ ++ List.replicate e c))
    (hv : NF n (List.replicate f c₁ ++ V ++ List.replicate h d₁))
    (hS : NF n (List.replicate g d ++ S₀))
    (hf : 1 ≤ f) (hh : 1 ≤ h)
    (hP₀ : P₀ = [] ∨ (1 ≤ e ∧ ∀ a ∈ P₀.getLast?, a.1 ≠ c.1))
    (hS₀ : S₀ = [] ∨ (1 ≤ g ∧ ∀ a ∈ S₀.head?, a.1 ≠ d.1))
    (hV : (V = [] ∧ c₁.1 ≠ d₁.1) ∨
      ((∀ a ∈ V.head?, a.1 ≠ c₁.1) ∧ (∀ a ∈ V.getLast?, a.1 ≠ d₁.1) ∧ V ≠ []))
    (hc : 1 ≤ e → c ≠ li c₁) (hd : 1 ≤ g → d₁ ≠ li d) :
    can1 n (P₀ ++ List.replicate e c ++ (List.replicate f c₁ ++ V ++ List.replicate h d₁) ++
        (List.replicate g d ++ S₀)) =
      P₀ ++ can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
        can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀ := by
  have he : 2 * e < n := hP.2 c e List.infix_append_right
  have hf' : 2 * f < n := hv.2 c₁ f (by
    rw [List.append_assoc]; exact List.infix_append_left)
  have hh' : 2 * h < n := hv.2 d₁ h List.infix_append_right
  have hg : 2 * g < n := hS.2 d g List.infix_append_left
  obtain ⟨W₁ne, W₁h, W₁l⟩ := can1_two_runs T hT hcan1 hodd hn3 he hf' (fun he1 _ => hc he1)
  obtain ⟨W₂ne, W₂h, W₂l⟩ := can1_two_runs T hT hcan1 hodd hn3 hh' hg
    (fun _ hg1 => hd hg1)
  set W₁ := can1 n (List.replicate e c ++ List.replicate f c₁) with hW₁
  set W₂ := can1 n (List.replicate h d₁ ++ List.replicate g d) with hW₂
  have nW₁ : NF n W₁ := nf_can1 hn3 hodd _
  have nW₂ : NF n W₂ := nf_can1 hn3 hodd _
  have hW₁ne : W₁ ≠ [] := W₁ne (by omega)
  have hW₂ne : W₂ ≠ [] := W₂ne (by omega)
  have nP₀ : NF n P₀ := hP.infix List.infix_append_left
  have nS₀ : NF n S₀ := hS.infix List.infix_append_right
  have nV : NF n V := hv.infix ⟨List.replicate f c₁, List.replicate h d₁, rfl⟩
  have n2 : NF n (W₂ ++ S₀) := by
    rcases hS₀ with rfl | ⟨hg1, hS₀h⟩
    · simpa using nW₂
    · refine NF.append nW₂ nS₀ fun a ha b hb => ?_
      rw [W₂l hg1 a ha]
      exact fun e' => hS₀h b hb e'.symm
  have h2h : ∀ a ∈ (W₂ ++ S₀).head?, a.1 = d₁.1 := head_gen_append hW₂ne (W₂h hh)
  have n3 : NF n (V ++ (W₂ ++ S₀)) := by
    rcases hV with ⟨rfl, -⟩ | ⟨-, hVl, -⟩
    · simpa using n2
    · refine NF.append nV n2 fun a ha b hb => ?_
      rw [h2h b hb]
      exact hVl a ha
  have h3h : ∀ a ∈ (V ++ (W₂ ++ S₀)).head?, a.1 ≠ c₁.1 := by
    rcases hV with ⟨rfl, hcd⟩ | ⟨hVh, -, hVne⟩
    · intro a ha
      rw [h2h a (by simpa using ha)]
      exact fun e' => hcd e'.symm
    · intro a ha
      cases V with
      | nil => exact absurd rfl hVne
      | cons x V => exact hVh a (by simpa using ha)
  have n4 : NF n (W₁ ++ (V ++ (W₂ ++ S₀))) := by
    refine NF.append nW₁ n3 fun a ha b hb => ?_
    rw [W₁l hf a ha]
    exact fun e' => h3h b hb e'.symm
  have n5 : NF n (P₀ ++ (W₁ ++ (V ++ (W₂ ++ S₀)))) := by
    rcases hP₀ with rfl | ⟨he1, hP₀l⟩
    · simpa using n4
    · refine NF.append nP₀ n4 fun a ha b hb => ?_
      rw [head_gen_append hW₁ne (W₁h he1) b hb]
      exact hP₀l a ha
  have e5 : P₀ ++ W₁ ++ V ++ W₂ ++ S₀ = P₀ ++ (W₁ ++ (V ++ (W₂ ++ S₀))) := by
    simp [List.append_assoc]
  rw [e5]
  apply can1_eq_of T hT hcan1 hodd hn3 n5
  simp only [cl_append, hW₁, hW₂, cl_can1 T hT hodd]
  simp only [← cl_append]
  congr 1
  simp [List.append_assoc]

end Tower

end Rank2

end BurnsideOdd
