import BurnsideOdd.Sp12YJunction

namespace BurnsideOdd.Sp12Y
open RankCtx RankR Low
variable {m n : ℕ}

theorem type2_vertex (s : Final5.Stage3 m n 12 1) (odd : n%2=1) (hn : 449≤n)
    {P S v L D₁ D₂ D₃ F E₁ E₂ E₃ R : Wd m}
    (turn : (ctxR s.val).Type2 P S v L D₁ D₂ D₃ F E₁ E₂ E₃ R) {j : ℕ}
    (lo : D₂.length≤j) (hi : j≤D₂.length+F.length) :
    can1 n (P++v.take j)=L++D₃++F.take (j-D₂.length) := by
  let C := ctxR s.val
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have vre : v.take j=D₂++F.take (j-D₂.length) := by
    rw [turn.hv,List.append_assoc,List.take_append,List.take_of_length_le lo,
      List.take_append_of_le_length (by omega)]
  have nd := (Rank2.mem_Can_ctxR1 s.val (s.property.2.2 rfl) odd (by omega)).1 (ax.can_mem (P++v++S))
  have sub : L++D₃++F.take (j-D₂.length) <+: C.can (P++v++S) := by
    refine ⟨F.drop (j-D₂.length)++E₃++R,?_⟩
    rw [turn.hres]
    simp only [List.append_assoc,←List.append_assoc (F.take _) (F.drop _),List.take_append_drop]
  apply Rank2.can1_eq_of s.val s.property.1 (s.property.2.2 rfl) odd (by omega) (nd.infix sub.isInfix)
  apply Rank2.cls_to_cl
  have eq := ax.tri_cls _ _ _ turn.triD
  rw [vre,turn.hL]
  simp only [ax.cls_append,←eq,mul_assoc]

end BurnsideOdd.Sp12Y
