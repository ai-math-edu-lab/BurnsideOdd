import BurnsideOdd.GapMid2G

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid2

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR

section Shape

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hcan1 in
theorem can1_of_cl {X Y : Wd m} (h : Rank2.cl T X = Rank2.cl T Y) :
    Low.can1 n X = Low.can1 n Y :=
  Rank2.can1_congr T hcan1 (Rank2.rel_of_cl T h)

include hT hcan1 in
theorem can1_app (hodd : n % 2 = 1) (hn3 : 3 ≤ n) :
    ∀ (N : ℕ) (A B : Wd m), A.length ≤ N → Low.NF n A → Low.NF n B →
      ∃ A' J B' : Wd m, Low.can1 n (A ++ B) = A' ++ J ++ B' ∧ A' <+: A ∧ B' <:+ B ∧ P719a.Lr J := by
  intro N
  induction N with
  | zero =>
    intro A B hl _ hB
    have : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], [], B, by simp [Rank2.can1_nf hodd hB], List.nil_prefix, List.suffix_refl _,
      P719a.lr_nil⟩
  | succ N ih =>
    intro A B hl hA hB
    by_cases hA0 : A = []
    · subst hA0
      exact ⟨[], [], B, by simp [Rank2.can1_nf hodd hB], List.nil_prefix, List.suffix_refl _,
        P719a.lr_nil⟩
    by_cases hB0 : B = []
    · subst hB0
      exact ⟨A, [], [], by simp [Rank2.can1_nf hodd hA], List.prefix_refl _, List.nil_suffix,
        P719a.lr_nil⟩
    obtain ⟨A₀, x, e, hAe, he, hA₀⟩ := Rank2.syl_last hA.1 hA0
    obtain ⟨y, f, B₀, hBe, hf, hB₀⟩ := Rank2.syl_first hB.1 hB0
    have nA₀ : Low.NF n A₀ := hA.infix (by rw [hAe]; exact List.infix_append_left)
    have nB₀ : Low.NF n B₀ := hB.infix (by rw [hBe]; exact List.infix_append_right)
    have nx : Low.NF n (List.replicate e x) := hA.infix (by rw [hAe]; exact List.infix_append_right)
    have ny : Low.NF n (List.replicate f y) := hB.infix (by rw [hBe]; exact List.infix_append_left)
    by_cases hg : x.1 = y.1
    · set J₁ := Low.can1 n (List.replicate e x ++ List.replicate f y) with hJ₁
      have hcl : Rank2.cl T (A ++ B) = Rank2.cl T (A₀ ++ J₁ ++ B₀) := by
        rw [hAe, hBe, hJ₁]
        simp only [Rank2.cl_append, Rank2.cl_can1 T hT hodd]
        group
      have hgen : ∀ z ∈ J₁, z.1 = x.1 := by
        apply gen_can1
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.eq_of_mem_replicate hz]
        · rw [List.eq_of_mem_replicate hz, hg]
      by_cases hJ0 : J₁ = []
      · rw [hJ0, List.append_nil] at hcl
        have hlA₀ : A₀.length ≤ N := by
          have := congrArg List.length hAe
          simp only [List.length_append, List.length_replicate] at this
          omega
        obtain ⟨A', J, B', h1, h2, h3, h4⟩ := ih A₀ B₀ hlA₀ nA₀ nB₀
        refine ⟨A', J, B', by rw [can1_of_cl T hcan1 hcl, h1],
          h2.trans (by rw [hAe]; exact List.prefix_append _ _),
          h3.trans (by rw [hBe]; exact List.suffix_append _ _), h4⟩
      · have nJ : Low.NF n J₁ := Low.nf_can1 hn3 hodd _
        have hlast : ∀ a ∈ (A₀ ++ J₁).getLast?, ∀ b ∈ B₀.head?, a.1 ≠ b.1 := by
          intro a ha b hb
          rw [List.getLast?_append_of_ne_nil _ hJ0] at ha
          rw [hgen a (List.mem_of_getLast? ha), hg]
          exact (hB₀ b hb).symm
        have hfirst : ∀ a ∈ A₀.getLast?, ∀ b ∈ J₁.head?, a.1 ≠ b.1 := by
          intro a ha b hb
          rw [hgen b (List.mem_of_head? hb)]
          exact hA₀ a ha
        have nW : Low.NF n (A₀ ++ J₁ ++ B₀) := (nA₀.append nJ hfirst).append nB₀ hlast
        refine ⟨A₀, J₁, B₀, by rw [can1_of_cl T hcan1 hcl, Rank2.can1_nf hodd nW],
          by rw [hAe]; exact List.prefix_append _ _, by rw [hBe]; exact List.suffix_append _ _,
          lr_of_red_gen _ nJ.1 hgen⟩
    · have hj : ∀ a ∈ A.getLast?, ∀ b ∈ B.head?, a.1 ≠ b.1 := by
        intro a ha b hb
        rw [hAe, List.getLast?_append_of_ne_nil _ (by
          intro h; rw [List.replicate_eq_nil_iff] at h; omega)] at ha
        rw [hBe, List.head?_append_of_ne_nil _ (by
          intro h; rw [List.replicate_eq_nil_iff] at h; omega)] at hb
        rw [List.eq_of_mem_replicate (List.mem_of_getLast? ha),
          List.eq_of_mem_replicate (List.mem_of_head? hb)]
        exact hg
      exact ⟨A, [], B, by rw [Rank2.can1_nf hodd (hA.append hB hj)]; simp,
        List.prefix_refl _, List.suffix_refl _, P719a.lr_nil⟩

end Shape

end GapMid2

end BurnsideOdd
