import BurnsideOdd.LowRank
import BurnsideOdd.Section71k

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Low

open Ind RankR S71d

variable {m : ℕ}

section Step

variable {n τ k : ℕ}

theorem rankStepQ' (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)
    (Qm : Wd m → Prop) (hQ : ∀ u v, Qm u → v <:+: u → Qm v)
    (hQF : ∀ u, Qm u → Fr T D u) (hT : T.toTower.RelSpecUpTo k)
    (relSpec : (setData T D).toTower.RelSpecAt (k + 1))
    (can_ext : ∀ A, D.can A = D.can (T.can k A))
    (ih1 : D.Can = D.can '' T.Can k) (ih2 : D.Can ⊆ T.Can k)
    (ih4 : ∀ A, A ∈ T.Can k →
      (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
        2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can)
    (ih6 : ∀ A, A ∈ D.Can → D.can A = A)
    (ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can)
    (ih13 : ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN (setData T D).Rel (k + 1) →
      ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
        (∀ M, M₀ ≤ M → D.can (List.replicate M A).flatten =
          W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
        ∃ g : FreeGroup (Fin m),
          g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T D).Rel (k + 1))
    (tail : Ind12.TailFree T D) (HQ : Dec719 T D Qm) (hE : SidesQ T D Qm)
    (HX : ExtraLetterWith T D Qm) :
    RankStep T (withDecQ T D Qm) ∧
      ∀ A B, A ∈ D.Can → B ∈ D.Can →
        Qm ((withDecQ T D Qm).dec A B).D₁ ∧ Qm ((withDecQ T D Qm).dec A B).D₂ := by
  have hg := fun A B (hA : A ∈ D.Can) (hB : B ∈ D.Can) =>
    selDecQ_good T D Qm hQ hQF can_ext ih1 ih2 ih6 ih7 ih8 HQ hE HX hA hB
  have hMid : ∀ A B, A ∈ (withDecQ T D Qm).Can → B ∈ (withDecQ T D Qm).Can →
      ((withDecQ T D Qm).dec A B).Holds n τ 0 (setData T (withDecQ T D Qm)).Rel
        (withDecQ T D Qm).can (k + 1) A B := fun A B hA hB => (hg A B hA hB).1.1
  have hrs : RankStep T (withDecQ T D Qm) :=
    { relSpec := relSpec
      can_ext := can_ext
      ih1 := ih1
      ih2 := ih2
      ih4 := ih4
      ih6 := ih6
      ih7 := ih7
      ih8 := ih8
      ih9 := ih9
      ih10 := hMid
      ih10_succ := fun A B hA hB => (hg A B hA hB).1.2
      ih11 := ih11
      ih12 := Ind12.ih12_of_others T hT (withDecQ T D Qm) can_ext ih1 ih6 ih8 ih9 hMid tail
      ih13 := ih13 }
  exact ⟨hrs, fun A B hA hB => (hg A B hA hB).2⟩

end Step

section Final

variable {n τ : ℕ}

structure Remaining' {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) : Prop where
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can
  ih13 : ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN (setData T (Final.DF T)).Rel (k + 1) →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → (Final.DF T).can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T (Final.DF T)).Rel (k + 1)
  prop719 : k ≠ 0 → S71d.Prop719 T (Final.DF T)
  tail : k = 0 → Ind12.TailFree T (Final.DF T)
  nil : k = 0 → S71d.Prop719Nil T (Final.DF T) (S71d.Fr1 T (Final.DF T))

end Final

section Pow

theorem mk_pow_flatten (M : ℕ) (A : Wd m) :
    FreeGroup.mk (List.replicate M A).flatten = (FreeGroup.mk A) ^ M := by
  induction M with
  | zero => rfl
  | succ M ih => rw [flatten_rep_succ, ← FreeGroup.mul_mk, ih, pow_succ]

theorem mk_rep (k : ℕ) (p : Fin m × Bool) :
    FreeGroup.mk (List.replicate k p) = (FreeGroup.mk [p]) ^ k := by
  rw [← mk_pow_flatten, List.flatten_replicate_singleton]

theorem mk_conj (U X : Wd m) :
    FreeGroup.mk (U ++ X ++ FreeGroup.invRev U) =
      FreeGroup.mk U * FreeGroup.mk X * (FreeGroup.mk U)⁻¹ := by
  rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]

theorem invRev_cons' (p : Fin m × Bool) (U : Wd m) :
    FreeGroup.invRev (p :: U) = FreeGroup.invRev U ++ [li p] := by
  simp [FreeGroup.invRev]

theorem decomp : ∀ (B : Wd m), FreeGroup.IsReduced B → B ≠ [] →
    ∃ U C, B = U ++ C ++ FreeGroup.invRev U ∧ C ≠ [] ∧ ∀ p D, C ≠ p :: (D ++ [li p]) := by
  intro B
  induction h : B.length using Nat.strong_induction_on generalizing B with
  | _ l ih =>
    intro hB hne
    by_cases hc : ∃ p D, B = p :: (D ++ [li p])
    · obtain ⟨p, D, rfl⟩ := hc
      have hD : D ≠ [] := by
        rintro rfl
        have := adj_eq (L₁ := []) (L₂ := []) hB rfl
        exact li_ne p this.symm
      have hDr : FreeGroup.IsReduced D := FreeGroup.IsReduced.infix hB
        ⟨[p], [li p], by simp⟩
      obtain ⟨U, C, eD, hC, hC'⟩ := ih D.length (by rw [← h]; simp) D rfl hDr hD
      refine ⟨p :: U, C, ?_, hC, hC'⟩
      rw [invRev_cons', eD]
      simp
    · refine ⟨[], B, by simp [FreeGroup.invRev], hne, fun p D e => hc ⟨p, D, e⟩⟩

theorem run_or_break {C : Wd m} (hC : FreeGroup.IsReduced C) (hne : C ≠ []) :
    (∃ e p, C = List.replicate e p) ∨ ∃ x y, [x, y] <:+: C ∧ x.1 ≠ y.1 := by
  by_cases h : ∃ x y, [x, y] <:+: C ∧ x.1 ≠ y.1
  · exact Or.inr h
  · left
    obtain ⟨a, L, rfl⟩ : ∃ a L, C = a :: L := by
      cases C with
      | nil => exact absurd rfl hne
      | cons a L => exact ⟨a, L, rfl⟩
    have hall := all_eq_of_no_break hC (fun x y hxy => by
      by_contra h3
      exact h ⟨x, y, hxy, h3⟩)
    exact ⟨_, a, List.eq_replicate_iff.mpr ⟨rfl, hall⟩⟩

theorem conj_pow_shift {G : Type*} [Group G] (u a d b : G) (j : ℕ) :
    (u * a * d * b * u⁻¹) ^ (j + 1) = u * a * d * (b * a * d) ^ j * b * u⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ _ (j + 1), ih, pow_succ (b * a * d) j]
    generalize (b * a * d) ^ j = y
    group

theorem last_app {X C : Wd m} {q : Fin m × Bool} (hq : C.getLast? = some q) :
    (X ++ C).getLast? = some q := by
  rw [List.getLast?_append, hq]
  rfl

theorem gen_ne_of_adj {L₁ L₂ : Wd m} {a b : Fin m × Bool}
    (h : FreeGroup.IsReduced (L₁ ++ a :: b :: L₂)) (hne : a ≠ b) : a.1 ≠ b.1 :=
  fun e => hne (adj_eq h e)

variable {N : Subgroup (FreeGroup (Fin m))} [hNn : N.Normal]

theorem pi_one_iff {x : FreeGroup (Fin m)} : QuotientGroup.mk' N x = 1 ↔ x ∈ N := by
  rw [QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff x

theorem pi_eq_iff {x y : FreeGroup (Fin m)} :
    QuotientGroup.mk' N x = QuotientGroup.mk' N y ↔ x⁻¹ * y ∈ N := by
  rw [← pi_one_iff, map_mul, map_inv, inv_mul_eq_one]

theorem run_pow_one {n : ℕ} (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N)
    (U : Wd m) (e : ℕ) (p : Fin m × Bool) :
    QuotientGroup.mk' N (FreeGroup.mk (U ++ List.replicate e p ++ FreeGroup.invRev U)) ^ n = 1 := by
  rw [← map_pow, pi_one_iff, mk_conj, conj_pow, mk_rep, ← pow_mul, mul_comm e n, pow_mul,
    ← mk_rep]
  exact hNn.conj_mem _ (pow_mem (hN p) e) _

theorem ih13_core {n : ℕ} (hodd : n % 2 = 1)
    (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N) {B : Wd m} (hB : NF n B)
    (hpow : QuotientGroup.mk' N (FreeGroup.mk B) ^ n ≠ 1) :
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → NF n (W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
        QuotientGroup.mk' N (FreeGroup.mk (W ++ (List.replicate (M - K) At).flatten ++ Z)) =
          QuotientGroup.mk' N (FreeGroup.mk B) ^ M) ∧
      ∃ g : FreeGroup (Fin m),
        QuotientGroup.mk' N (g * FreeGroup.mk B * g⁻¹) = QuotientGroup.mk' N (FreeGroup.mk At) := by
  set π := QuotientGroup.mk' N
  have hB0 : B ≠ [] := by
    rintro rfl
    apply hpow
    show π 1 ^ n = 1
    rw [map_one, one_pow]
  obtain ⟨U, C, eB, hC0, hC'⟩ := decomp B hB.1 hB0
  have nC : NF n C := hB.infix (by rw [eB]; exact ⟨U, FreeGroup.invRev U, rfl⟩)
  have nUC : NF n (U ++ C) := hB.infix (by rw [eB]; exact List.infix_append_left)
  have nCU : NF n (C ++ FreeGroup.invRev U) :=
    hB.infix (by rw [eB, List.append_assoc]; exact List.infix_append_right)
  have hnr : ∀ e p, C ≠ List.replicate e p := by
    rintro e p rfl
    exact hpow (by rw [eB]; exact run_pow_one hN U e p)
  obtain ⟨p, hp⟩ : ∃ p, C.head? = some p := by
    cases C with
    | nil => exact absurd rfl hC0
    | cons p _ => exact ⟨p, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, C.getLast? = some q := by
    cases h : C.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hC0
    | some q => exact ⟨q, rfl⟩
  have hBconj : FreeGroup.mk B = FreeGroup.mk U * FreeGroup.mk C * (FreeGroup.mk U)⁻¹ := by
    rw [eB, mk_conj]
  by_cases hpq : p.1 = q.1
  ·
    have hpq' : p = q := by
      obtain ⟨C₁, rfl⟩ : ∃ C₁, C = p :: C₁ := by
        cases C with
        | nil => exact absurd rfl hC0
        | cons p' C₁ => simp at hp; exact ⟨C₁, by rw [hp]⟩
      cases C₁ with
      | nil => simp at hq; exact hq
      | cons c C₂ =>
        have e1 := (List.dropLast_append_getLast? q hq).symm
        rw [List.dropLast_cons_cons] at e1
        by_contra hne
        have hq' : q = li p := by
          obtain ⟨p1, p2⟩ := p
          obtain ⟨q1, q2⟩ := q
          simp only at hpq hne ⊢
          subst hpq
          cases p2 <;> cases q2 <;> simp_all [li]
        exact hC' p (List.dropLast (c :: C₂)) (by rw [← hq']; exact e1)
    subst hpq'
    obtain ⟨e1, C', eC, hC'p⟩ := exists_run_prefix p C
    obtain ⟨D, e2, eC', hD⟩ := exists_run_suffix p C'
    rw [eC'] at eC
    have he1 : 1 ≤ e1 := by
      by_contra h0
      obtain rfl : e1 = 0 := by omega
      rw [eC'] at hC'p
      simp only [List.replicate_zero, List.nil_append] at eC
      rw [← eC] at hC'p
      exact hC'p hp
    have hD0 : D ≠ [] := by
      rintro rfl
      exact hnr (e1 + e2) p (by rw [eC, List.replicate_add]; simp)
    have he2 : 1 ≤ e2 := by
      by_contra h0
      obtain rfl : e2 = 0 := by omega
      simp only [List.replicate_zero, List.append_nil] at eC
      have : C.getLast? = D.getLast? := by
        rw [eC, List.getLast?_append]
        cases h : D.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) hD0
        | some z => rfl
      rw [hq] at this
      exact hD this.symm
    have hCr : FreeGroup.IsReduced C := nC.1
    obtain ⟨d0, D1, eD⟩ : ∃ d0 D1, D = d0 :: D1 := by
      cases D with
      | nil => exact absurd rfl hD0
      | cons d0 D1 => exact ⟨d0, D1, rfl⟩
    have hd0 : d0.1 ≠ p.1 := by
      have hne : p ≠ d0 := by
        intro e
        apply hC'p
        rw [eC', eD, ← e]
        rfl
      obtain ⟨e1', he1'⟩ : ∃ e1', e1 = e1' + 1 := ⟨e1 - 1, by omega⟩
      have : FreeGroup.IsReduced (List.replicate e1' p ++ p :: d0 :: (D1 ++ List.replicate e2 p)) := by
        rw [eC, eD, he1', List.replicate_succ'] at hCr
        simpa using hCr
      exact fun e => gen_ne_of_adj this hne e.symm
    obtain ⟨dl, hdl⟩ : ∃ dl, D.getLast? = some dl := by
      cases h : D.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) hD0
      | some z => exact ⟨z, rfl⟩
    have hdl1 : dl.1 ≠ p.1 := by
      have hne : dl ≠ p := fun e => hD (by rw [hdl, e])
      obtain ⟨e2', he2'⟩ : ∃ e2', e2 = e2' + 1 := ⟨e2 - 1, by omega⟩
      have eD' := (List.dropLast_append_getLast? dl hdl).symm
      have : FreeGroup.IsReduced ((List.replicate e1 p ++ D.dropLast) ++ dl :: p ::
          List.replicate e2' p) := by
        rw [eC, he2', List.replicate_succ] at hCr
        rw [eD'] at hCr
        simpa using hCr
      exact gen_ne_of_adj this hne
    have hC2 := nC.2 p e1 (by rw [eC]; exact List.infix_append_left)
    have hC3 := nC.2 p e2 (by rw [eC, ← List.append_assoc]; exact List.infix_append_right)
    set e := e1 + e2 with he
    have hen : e < n := by omega
    have hen' : 1 ≤ e := by omega
    obtain ⟨R, nR, hR0, hRg, hRπ⟩ : ∃ R : Wd m, NF n R ∧ R ≠ [] ∧ (∀ y ∈ R, y.1 = p.1) ∧
        π (FreeGroup.mk R) = π (FreeGroup.mk (List.replicate e p)) := by
      by_cases h2e : 2 * e < n
      · exact ⟨List.replicate e p, nf_rep p h2e, by simp only [ne_eq, List.replicate_eq_nil_iff]; omega,
          fun y hy => by rw [eq_of_mem_rep hy], rfl⟩
      · refine ⟨List.replicate (n - e) (li p), nf_rep _ (by omega),
          by simp only [ne_eq, List.replicate_eq_nil_iff]; omega,
          fun y hy => by rw [eq_of_mem_rep hy], ?_⟩
        symm
        rw [pi_eq_iff]
        have := flip_mem hN [] [] p (a := e) (b := n - e) (by omega)
        simpa using this
    obtain ⟨r0, hr0⟩ : ∃ r0, R.head? = some r0 := by
      cases R with
      | nil => exact absurd rfl hR0
      | cons r0 _ => exact ⟨r0, rfl⟩
    have hr0g : r0.1 = p.1 := hRg r0 (List.mem_of_head? hr0)
    set At := R ++ D with hAt
    have hAth : At.head? = some r0 := by
      rw [hAt, List.head?_append, hr0]
      rfl
    have hAtl : At.getLast? = some dl := last_app hdl
    have nD : NF n D := nC.infix (by rw [eC]; exact ⟨List.replicate e1 p, List.replicate e2 p, by simp⟩)
    have nAt : NF n At := by
      refine NF.append nR nD ?_
      intro a ha b hb
      rw [hRg a (List.mem_of_getLast? ha)]
      rw [eD] at hb
      simp at hb
      rw [← hb]
      exact fun e' => hd0 e'.symm
    set W := U ++ List.replicate e1 p ++ D with hW
    set Z := List.replicate e2 p ++ FreeGroup.invRev U with hZ
    have eB' : B = W ++ Z := by
      rw [eB, eC, hW, hZ]
      simp
    have nW : NF n W := hB.infix (by rw [eB']; exact List.infix_append_left)
    have nZ : NF n Z := hB.infix (by rw [eB']; exact List.infix_append_right)
    have hWl : W.getLast? = some dl := last_app hdl
    have key : ∀ j, NF n (W ++ (List.replicate j At).flatten) ∧
        (W ++ (List.replicate j At).flatten).getLast? = some dl := by
      intro j
      induction j with
      | zero => simpa using ⟨nW, hWl⟩
      | succ j ih =>
        rw [flatten_rep_succ, ← List.append_assoc]
        refine ⟨NF.append ih.1 nAt ?_, last_app hAtl⟩
        intro a ha b hb
        rw [ih.2] at ha
        rw [hAth] at hb
        simp at ha hb
        rw [← ha, ← hb, hr0g]
        exact hdl1
    have eR : FreeGroup.mk B = FreeGroup.mk U * FreeGroup.mk (List.replicate e1 p) *
        FreeGroup.mk D * FreeGroup.mk (List.replicate e2 p) * (FreeGroup.mk U)⁻¹ := by
      rw [eB', hW, hZ, FreeGroup.inv_mk]
      simp only [FreeGroup.mul_mk, List.append_assoc]
    have eA : π (FreeGroup.mk At) = π (FreeGroup.mk (List.replicate e2 p)) *
        π (FreeGroup.mk (List.replicate e1 p)) * π (FreeGroup.mk D) := by
      rw [hAt, ← FreeGroup.mul_mk, map_mul, hRπ, he, Nat.add_comm e1 e2, List.replicate_add,
        ← FreeGroup.mul_mk, map_mul]
    refine ⟨1, 1, W, Z, At, le_rfl, fun M hM => ⟨?_, ?_⟩, ?_⟩
    · refine NF.append (key (M - 1)).1 nZ ?_
      intro a ha b hb
      rw [(key (M - 1)).2] at ha
      obtain ⟨e2', he2'⟩ : ∃ e2', e2 = e2' + 1 := ⟨e2 - 1, by omega⟩
      rw [hZ, he2', List.replicate_succ] at hb
      simp at ha hb
      rw [← ha, ← hb]
      exact hdl1
    · obtain ⟨j, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
      have eL : FreeGroup.mk (W ++ (List.replicate (j + 1 - 1) At).flatten ++ Z) =
          FreeGroup.mk U * FreeGroup.mk (List.replicate e1 p) * FreeGroup.mk D *
            (FreeGroup.mk At) ^ j * FreeGroup.mk (List.replicate e2 p) * (FreeGroup.mk U)⁻¹ := by
        rw [show j + 1 - 1 = j by omega, hW, hZ, FreeGroup.inv_mk, ← mk_pow_flatten]
        simp only [FreeGroup.mul_mk, List.append_assoc]
      rw [eL, eR]
      simp only [map_mul, map_pow, map_inv]
      rw [eA, conj_pow_shift]
    · refine ⟨FreeGroup.mk (List.replicate e2 p) * (FreeGroup.mk U)⁻¹, ?_⟩
      rw [eR, eA]
      simp only [map_mul, map_inv]
      group
  ·
    have hbr : ∃ x y, [x, y] <:+: C ∧ x.1 ≠ y.1 := by
      rcases run_or_break nC.1 hC0 with ⟨e, p', h⟩ | h
      · exact absurd h (hnr e p')
      · exact h
    obtain ⟨x, y, hxy, hne⟩ := hbr
    have key : ∀ j, NF n (U ++ (List.replicate (j + 1) C).flatten) := by
      intro j
      induction j with
      | zero => simpa using nUC
      | succ j ih =>
        rw [flatten_rep_succ, ← List.append_assoc]
        refine NF.append ih nC ?_
        intro a ha b hb
        rw [flatten_rep_succ, ← List.append_assoc, last_app hq] at ha
        rw [hp] at hb
        simp at ha hb
        rw [← ha, ← hb]
        exact fun e => hpq e.symm
    refine ⟨0, 1, U, FreeGroup.invRev U, C, by omega, fun M hM => ⟨?_, ?_⟩,
      (FreeGroup.mk U)⁻¹, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
      rw [Nat.sub_zero, flatten_rep_succ, ← List.append_assoc]
      refine NF.glue ?_ nCU hxy hne
      have := key j
      rw [flatten_rep_succ, ← List.append_assoc] at this
      exact this
    · rw [Nat.sub_zero, mk_conj, mk_pow_flatten, hBconj, ← map_pow, conj_pow]
    · rw [hBconj]
      congr 1
      group

end Pow

section Rank1Final

variable {n τ : ℕ} (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
variable (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo 0)
include hτ hn hodd hT

theorem ih13_rank1 : ∀ (A : Wd m),
    FreeGroup.mk A ^ n ∉ relN (setData T (rankData T (tieCR T) dec)).Rel (0 + 1) →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → (rankData T (tieCR T) dec).can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m), g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
        relN (setData T (rankData T (tieCR T) dec)).Rel (0 + 1) := by
  intro A hA
  have hNn := relN_normal T (rankData T (tieCR T) dec)
  have hN := relN_letter T (rankData T (tieCR T) dec) rfl
  have hAB : QuotientGroup.mk' (relN (setData T (rankData T (tieCR T) dec)).Rel (0 + 1))
      (FreeGroup.mk A) = QuotientGroup.mk' _ (FreeGroup.mk (can1 n A)) :=
    pi_eq_iff.mpr (can1_mem hodd hN A)
  have hpow : QuotientGroup.mk' (relN (setData T (rankData T (tieCR T) dec)).Rel (0 + 1))
      (FreeGroup.mk (can1 n A)) ^ n ≠ 1 := by
    rw [← hAB, ← map_pow]
    intro h
    exact hA (pi_one_iff.mp h)
  obtain ⟨K, M₀, W, Z, At, hK, hM, g, hg⟩ := ih13_core hodd hN (nf_can1 (by omega) hodd A) hpow
  refine ⟨K, M₀, W, Z, At, hK, fun M hM' => ?_, g, ?_⟩
  · obtain ⟨hnf, heq⟩ := hM M hM'
    rw [← can_self_of_nf T dec hτ hn hodd hT hnf]
    refine (Final.comp_ih8 T dec hτ hn hodd hT _ _).mp ?_
    rw [← pi_eq_iff, heq, mk_pow_flatten, map_pow, hAB]
  · rw [← pi_one_iff]
    simp only [map_mul, map_inv]
    rw [hAB, mul_inv_eq_one, ← hg]
    simp only [map_mul, map_inv]

theorem remaining_rank1 : Remaining' T where
  ih11 := ih11_rank1 T (T.dec 0) hτ hn hodd hT
  ih13 := ih13_rank1 T (T.dec 0) hτ hn hodd hT
  prop719 := fun h => absurd rfl h
  tail := fun _ => tailFree_rank1 T (T.dec 0) hτ hn hodd hT
  nil := fun _ => prop719Nil_rank1 T (T.dec 0) hτ hn hodd hT

end Rank1Final

section R78

open S71

variable {n τ : ℕ}

theorem root_len_two (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hn : 1 ≤ n) {a : Wd m}
    (ha : a ∈ (ctxR T).Root) : 2 ≤ a.length := by
  rw [mem_root] at ha
  unfold relDef at ha
  simp only [one_ne_zero, ↓reduceIte] at ha
  obtain ⟨x, e, -, -, hx, -⟩ := ha
  rw [TowerGlue.flatten_replicate_inj hn e]
  omega

theorem r78_or_letter_two (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
    (hC : (ctxR T).Axioms) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {X : Wd m} (hX : X ∈ T.toTower.Cycl 1)
    (hp : Primitive X) (hlow : ∀ j, 1 ≤ j → j ≤ 1 → (List.replicate n X).flatten ∉ T.Rel j)
    (htop : (List.replicate n X).flatten ∉ relDef T) :
    S71c.R78 (ctxR T) X ∨ ∃ d : Fin m × Bool, CycContains X (List.replicate τ d) := by
  set T' := setData T (D0 T) with hT'
  have hspec1 : T'.toTower.RelSpecAt 1 :=
    ((setData_extends T (D0 T)).relSpecAt_iff (show 1 < 1 + 1 by omega)).mpr (hT 1 le_rfl)
  have hspec2 : T'.toTower.RelSpecAt 2 := relSpec_of T (D0 T) rfl
  have hX' : X ∈ T'.toTower.Cycl 1 := by
    rw [(setData_extends T (D0 T)).cycl_eq (show 1 < 1 + 1 by omega)]
    exact hX
  rcases T'.lemma_4_7_two hspec1 hspec2 le_rfl hn hτ hX' hp with ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, hcc⟩
  · exfalso
    rcases Nat.lt_or_ge j 2 with hlt | hge
    · rw [setData_rel_of_le T (D0 T) (by omega)] at hj
      exact hlow j hj1 (by omega) hj
    · rw [show j = 1 + 1 by omega, setData_rel_succ] at hj
      exact htop hj
  · rcases ha with ha | ha
    · right
      have e1 : T'.Rel 1 = T.Rel 1 := setData_rel_of_le T (D0 T) (le_refl 1)
      rw [e1, (hT 1 le_rfl).1 rfl] at ha
      obtain ⟨x, e, -, hx⟩ := ha
      rw [← TowerGlue.flatten_replicate_inj hn e] at hx
      obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hx
      refine ⟨d, ?_⟩
      rw [← List.flatten_replicate_singleton]
      exact hcc
    · left
      rw [show (2 : ℕ) = 1 + 1 from rfl, setData_rel_succ] at ha
      have haR : a ∈ (ctxR T).Root := (mem_root T).2 ha
      obtain ⟨kk, hkk⟩ := hcc
      obtain ⟨j, k', mm, a₀, a₁, X₁, hrot, ha₁, hmm, hX₁, hmax⟩ :=
        remark_7_8 (hC.root_primitive a haR) (by omega) hkk
      exact ⟨a₀, a₁, X₁, k', mm, by rw [← hrot]; exact hC.root_rotate a haR j, ha₁, hmm, hX₁,
        hmax⟩

end R78

end Low

end BurnsideOdd
