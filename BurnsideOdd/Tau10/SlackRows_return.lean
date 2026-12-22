import BurnsideOdd.Tau10.RowAssembly_row

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind Final GapMid S47h S71c WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

theorem return_at_85 (odd : n%2=1) (floor : 377≤n)
    {A W P u S a v : Wd m} (can : A ∈ (DF s.val).Can)
    (turn : TurnG (ctxR s.val) A W P u S a v) (large : 11*a.length ≤ u.length)
    (scan : W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-85)) :
    canRw s.val (tieCR s.val) W = A := by
  let T := s.val
  have H := N37.hyp_tieCRB T (by decide) (by omega) odd s.property.1
  have input : A ∈ S47.SCan (ctxR T) ((n:ℚ)/2+31) := by
    convert N37.S.P719.Can_sub_lam_H T (tieCR T) (T.dec (k+1)) H can using 2 <;> ring
  have ap := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive a turn.root).length_pos
  have aq : (0:ℚ) < a.length := by exact_mod_cast ap
  have fl : (377:ℚ) ≤ n := by exact_mod_cast floor
  have st : turnR (ctxR T) A W ((u.length:ℚ)/a.length) :=
    ⟨P,u,S,a,v,turn,List.ne_nil_of_length_pos (by omega),rfl⟩
  have direct := H.prop520 A W _ (S47.scan_mono
    (by change (n:ℚ)/2+31 ≤ n-(8*10+5); linarith) input) (S47.scan_mono (by change (n:ℚ)-85 ≤ n-(8*10+5); norm_num) scan) st
    (by change (10:ℚ)+1 ≤ _; rw [le_div_iff₀ aq]; norm_num; exact_mod_cast large)
  have ext := R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T (T.dec (k+1))
    (by decide) (by omega) odd s.property.1 A
    (S47.scan_mono (by change (n:ℚ)/2+31 ≤ n-(9*10+5); linarith) input)
  have fixed := R557.Floor.N37.W.N37.S.Final.comp_ih6 T (T.dec (k+1)) (by decide)
    (by omega) odd s.property.1 A can
  exact direct.symm.trans (ext.symm.trans fixed)

end BurnsideOdd.TenRows.SlackRows
