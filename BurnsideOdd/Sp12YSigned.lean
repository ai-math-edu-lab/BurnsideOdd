import BurnsideOdd.Sp12XStream
import BurnsideOdd.Rank2D

namespace BurnsideOdd.Sp12Y

open Low RankR Sp12X

variable {m n : ℕ}

def signedJoin (n : ℕ) (c : Fin m × Bool) (j : ℕ) (d : Fin m × Bool) (g : ℕ) : Wd m :=
  if c=d then
    if 2*(j+g)<n then List.replicate (j+g) c
    else List.replicate (n-(j+g)) (li c)
  else List.replicate j c ++ List.replicate g d

theorem signedJoin_eq (s : Final5.Stage3 m n 12 1) (odd : n%2=1) (hn : 449≤n)
    {c d : Fin m × Bool} {j g : ℕ} (hj : 2*j<n) (hg : 2*g<n)
    (reduced : 0<j → 0<g → c ≠ li d) :
    can1 n (List.replicate j c ++ List.replicate g d) = signedJoin n c j d g := by
  classical
  by_cases eq : c=d
  · subst d
    rw [signedJoin,if_pos rfl,← List.replicate_add]
    split
    next lt => exact Rank2.can1_nf odd (nf_rep _ lt)
    next large =>
      apply Rank2.can1_eq_of s.val s.property.1 (s.property.2.2 rfl) odd (by omega) (nf_rep _ (by omega))
      have h := flip_mem (N:=Rank2.N1 s.val) (Rank2.n1_letter s.val s.property.1) [] [] c
        (a:=j+g) (b:=n-(j+g)) (by omega)
      simp only [List.nil_append,List.append_nil] at h
      exact pi_eq_iff.mpr h
  · rw [signedJoin,if_neg eq]
    apply Rank2.can1_nf odd
    by_cases l : j=0
    · simpa [l] using nf_rep d hg
    by_cases r : g=0
    · simpa [r] using nf_rep c hj
    apply Rank2.nf_two_runs_ne hj hg
    have noninv := reduced (by omega) (by omega)
    rintro gen
    obtain ⟨a,p⟩ := c
    obtain ⟨b,q⟩ := d
    change a=b at gen
    subst b
    cases p <;> cases q <;> simp_all [li]

theorem line_run_lengths (s : Final5.Stage3 m n 12 1) (hn : 449≤n)
    {c F : Wd m} {a : Fin m × Bool} {j : ℕ} (hc : c∈(ctxR s.val).Root)
    (frac : FracPower c F) (sub : List.replicate j a <:+: F) :
    j≤11 ∧ j<c.length := by
  have fr := S47.frac_sub frac sub
  constructor
  · by_contra! large
    have e : j=12+(j-12) := by omega
    have hit : List.replicate 12 a <:+: List.replicate j a := by
      conv_rhs => rw [e,List.replicate_add]
      exact (List.prefix_append _ _).isInfix
    exact Rank2.root_no_letter s.val (by omega) hc frac a (hit.trans sub)
  · have hr : P719a.Lr (List.replicate j a) := by
      intro x hx y hy
      exact (eq_of_mem_rep hx).trans (eq_of_mem_rep hy).symm
    have small := run_one_short s.val hn hr c hc _ (List.infix_refl _) fr
    simpa using small

end BurnsideOdd.Sp12Y
