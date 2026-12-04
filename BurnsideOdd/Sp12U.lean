import BurnsideOdd.Sp12DE
import BurnsideOdd.Sp12XStream

namespace BurnsideOdd.Sp12U

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem pair_hit {Y w G a H Z A P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    (D : PatD (ctxR T) Y w G a) {K j : ℕ} (hj : j+1 ≤ K)
    (prefixZ : H ++ Pat Y w K <+: Z) (prefixA : H ++ Pat Y w K <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ H.length+j*Y.length) :
    ∃ W ∈ [Z,A], ∃ b v, OccAt (ctxR T) 63 W b v ∧
      b < H.length+(j+1)*Y.length+w.length ∧ H.length+j*Y.length < b+v.length := by
  classical
  by_contra! no
  obtain ⟨r,e⟩ := prefixZ
  obtain ⟨r',e'⟩ := prefixA
  obtain ⟨t,split⟩ := Inert.pat_window (Pre:=H) (R:=([] : Wd m)) D.eq hj
    (show H ++ Pat Y w K = H ++ Pat Y w K ++ [] by simp)
  obtain ⟨l,s,hpow⟩ := D.pow
  let U := H ++ GapMid.pw Y j
  let F := Y ++ l
  let B := U ++ F ++ GapMid.pw a 12
  have fac : H ++ Pat Y w K = B ++ (s++t) := by
    rw [split, show Pat Y w 1=Y++w by simp [Pat,GapMid.pw], ← hpow]
    simp only [B,F,U,List.append_assoc]; rfl
  have se : (ctxR T).Sep F := by
    apply sep_mono (Blk.sep_of_pow (C:=ctxR T) (show (ctxR T).S ≤ (ctxR T).τ from le_rfl) D.root (G₀:=l) (G₁:=s))
    change l ++ _ ++ s <:+: Y ++ l
    rw [hpow, D.eq]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have z : Z=B++((s++t)++r) := by rw [← e,fac,List.append_assoc]
  have a' : A=B++((s++t)++r') := by rw [← e',fac,List.append_assoc]
  have ul : U.length=H.length+j*Y.length := by simp [U]
  have wl := congrArg List.length hpow
  simp only [List.length_append,length_flatten_replicate,ctxR_τ] at wl
  have bl : B.length = U.length+Y.length+l.length+12*a.length := by
    simp only [B,F,List.length_append,length_pw]; omega
  have ap := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive a D.root).length_pos
  rw [z] at scan turn
  rw [a'] at can
  apply two_separator_guard T spec odd hn (X:=B) rfl se D.root scan can turn (by omega)
  · intro i v o hi
    have h := no Z (by simp) i v (z ▸ o) (by rw [Nat.succ_mul];omega)
    omega
  · intro i v o hi
    have h := no A (by simp) i v (a' ▸ o) (by rw [Nat.succ_mul];omega)
    omega

theorem six_marks {Y w G a H Z A P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    (D : PatD (ctxR T) Y w G a) (short : S47.Short (ctxR T) 63 (Pat Y w 5))
    (prefixZ : H ++ Pat Y w 5 <+: Z) (prefixA : H ++ Pat Y w 5 <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ H.length) : False := by
  obtain ⟨W,hW,b,v,occ,lo,hi⟩ := pair_hit T spec odd hn D (j:=2) (by decide)
    prefixZ prefixA scan can turn (by omega)
  have pre : H ++ Pat Y w 5 <+: W := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl|rfl <;> assumption
  obtain ⟨r,eq⟩ := pre
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have wt := D.t_le
  have wy := D.w_le
  by_cases early : b ≤ H.length
  · have := Loc4.occ_leftK ax D (by decide : 1≤5) eq.symm occ early
    omega
  by_cases late : H.length+(5*Y.length+w.length) ≤ b+v.length
  · have := Inert.occ_rightK ax D eq.symm occ (by omega) late
    omega
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have hit := win_sub W (i:=H.length) (l:=(Pat Y w 5).length) (j:=b) (m:=v.length)
    (by omega) (by rw [length_pat];omega) (by rw [← eq];simp)
  rw [occ.win, win_of_eq eq.symm] at hit
  exact (Nat.not_lt_of_le big) (short c hc v hit fc)

end BurnsideOdd.Sp12U
