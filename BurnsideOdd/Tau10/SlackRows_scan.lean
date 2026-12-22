import BurnsideOdd.Tau10.SlackRows_forward

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind Final GapMid S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem factor_scan (odd : n%2=1) (floor : 377≤n)
    {A W P U S a v L d₁ d₂ d₃ M E₁ E₂ E₃ R Z q V c : Wd m}
    (fixed : A ∈ (DF s.val).Can) (turn : TurnG (ctxR s.val) A W P U S a v)
    (two : (ctxR s.val).Type2 P S v L d₁ d₂ d₃ M E₁ E₂ E₃ R)
    (eq : W=Z++q++V) (pre : Z <+: L++d₃) (suf : V <:+ E₃++R)
    (site : (ctxR s.val).MaxOcc Z q V) (hc : c∈(ctxR s.val).Root) (fc : FracPower c q)
    (large : 11*c.length≤q.length) (size : (q.length:ℚ) ≤ ((n:ℚ)/2+103)*c.length) :
    W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-85) := by
  let T := s.val
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have scan : A ∈ S47.SCan (ctxR T) ((n:ℚ)/2+31) := by
    have h := N37.hyp_tieCRB T (by decide) (by omega) odd s.property.1
    convert N37.S.P719.Can_sub_lam_H T (tieCR T) (T.dec (k+1)) h fixed using 2 <;> ring
  have hx : L <:+: A := ⟨[],d₁++U++S,by simp [turn.hA,two.hL,List.append_assoc]⟩
  have hr : R <:+: A := ⟨P++U++E₂,[],by simp [turn.hA,two.hR,List.append_assoc]⟩
  have left := (scan.2.infix hx).append (S47.side_short ax two.side_D₃).bounded
  have right := (S47.side_short ax two.side_E₃).bounded.append (scan.2.infix hr)
  have fl : (377:ℚ)≤n := by exact_mod_cast floor
  refine ⟨turn.hB ▸ ax.can_mem _, eq ▸ LayoutStageNs.bounded_around_site (κ:=(n:ℚ)/2+41) ax site hc fc large
    (size.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) ?_ ?_ ?_ ?_⟩
  · exact (left.infix pre.isInfix).mono (by change (n:ℚ)/2+31+10≤n/2+41; linarith)
  · exact (right.infix suf.isInfix).mono (by change 10+((n:ℚ)/2+31)≤n/2+41; linarith)
  · change (n:ℚ)/2+41+10+1≤n-85; linarith
  · change (10:ℚ)+1≤n-85; linarith

end BurnsideOdd.TenRows.SlackRows
