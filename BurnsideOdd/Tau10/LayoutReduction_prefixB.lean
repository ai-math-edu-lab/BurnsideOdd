import BurnsideOdd.Tau10.LayoutReduction_prefixA

namespace BurnsideOdd.LayoutReduction

open RankR RankCtx Ind GapMid Sp12C L510 S71 S71b S71c S71d RunCls Loc4 Sp12X

section Band

variable {α : Type*}

theorem tight_band12 {C : RankCtx α} (hC : C.Axioms) {V : List α} (hV : Primitive V)
    (hVR : V ∉ C.Root) (tight : ∀ c ∈ C.Root, ∀ j : ℕ, ¬ GapMid.pw c 11 <:+: V.rotate j) :
    ∀ W, FracPower V W → S47.Short C 12 W := by
  intro W fW c hc x hx fc
  by_contra! big
  have hVl := hV.length_pos
  have hcl := (hC.root_primitive c hc).length_pos
  have fx := S47.frac_sub fW hx
  by_cases long : V.length + c.length ≤ x.length
  · obtain ⟨k', hk'⟩ := common_frac_power hV (hC.root_primitive c hc) fx fc (by omega)
    apply hVR
    rw [rotate_back hVl hk']
    exact hC.root_rotate c hc _
  · obtain ⟨j, hj⟩ := S44.rot_pow_prefix hcl fc (k := 11) (by omega)
    have ylen : ((List.replicate 11 (c.rotate j)).flatten).length = 11 * c.length := by
      rw [length_flatten_replicate, List.length_rotate]
    have fy : FracPower V ((List.replicate 11 (c.rotate j)).flatten) := S47.frac_sub fx hj.isInfix
    obtain ⟨ρ, hρ⟩ := Blk.frac_prefix_rotate hVl fy
    have vpre : V.rotate ρ <+: (List.replicate ((List.replicate 11 (c.rotate j)).flatten.length)
        (V.rotate ρ)).flatten := by
      rw [ylen, show 11 * c.length = (11 * c.length - 1) + 1 by omega, List.replicate_succ,
        List.flatten_cons]
      exact List.prefix_append _ _
    have inV := List.prefix_of_prefix_length_le hρ vpre (by rw [ylen, List.length_rotate]; omega)
    exact tight (c.rotate j) (hC.root_rotate c hc j) ρ inV.isInfix

end Band

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem five_marks10 {Y w G a H Z A P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (D : PatD (ctxR T) Y w G a) (short : S47.Short (ctxR T) 53 (Pat Y w 4))
    (prefixZ : H ++ Pat Y w 4 <+: Z) (prefixA : H ++ Pat Y w 4 <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ H.length)
    (entry : ∀ W ∈ [Z,A], ∀ b v, OccAt (ctxR T) 53 W b v → b ≤ H.length →
      H.length + Y.length < b + v.length → False) : False := by
  obtain ⟨W,hW,b,v,occ,lo,hi⟩ := prefix_pair_hit10 T spec odd hn D (j:=1) (K:=4) (by decide)
    prefixZ prefixA scan can turn (by omega)
  have pre : H ++ Pat Y w 4 <+: W := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl|rfl <;> assumption
  obtain ⟨r,eq⟩ := pre
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have wt := D.t_le
  have wy := D.w_le
  simp only [Nat.one_mul] at hi
  by_cases early : b ≤ H.length
  · exact entry W hW b v occ early hi
  by_cases late : H.length+(4*Y.length+w.length) ≤ b+v.length
  · have := Inert.occ_rightK ax D eq.symm occ (by omega) late
    rw [ctxR_τ] at this wt
    omega
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have hit := win_sub W (i:=H.length) (l:=(Pat Y w 4).length) (j:=b) (m:=v.length)
    (by omega) (by rw [length_pat];omega) (by rw [← eq];simp)
  rw [occ.win, win_of_eq eq.symm] at hit
  exact (Nat.not_lt_of_le big) (short c hc v hit fc)

end BurnsideOdd.LayoutReduction
