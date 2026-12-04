import BurnsideOdd.Sp12YFour

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem raw_four_bounds {A' E B' V X L M R C D F : Wd m} {i s e pp qq : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (short : Short26 (ctxR T) V) (pass : Passes (ctxR T) (V.rotate i))
    (prod : ProdInst T (T.dec k) A' E B') (anc : Anchor12 T A' E B' X L M R)
    (st : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
    (right : CoreWide.RightS T X L M pp qq) :
    CellCap (V.rotate i) (seg L pp qq) 3 ∧
    CellCap (V.rotate i) (seg R (pp-(L.length+M.length)) (qq-(L.length+M.length))) 3 := by
  let Y := V.rotate i
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have yp : 0<Y.length := by
    obtain ⟨c,hc,sub⟩ := pass.1
    have p := (ax.root_primitive c hc).length_pos
    have le := sub.length_le
    rw [length_pw] at le
    change 0<(V.rotate i).length
    omega
  have positive : 0 < (GapMid.pw Y 4).length := by rw [length_pw];omega
  have first : Y <:+: GapMid.pw Y 4 := by
    simpa [GapMid.pw,List.append_assoc] using (List.prefix_append Y (Y++Y++Y)).isInfix
  have pq := st.1.2.2.1
  have qx := st.1.2.2.2.1
  let h := L.length+M.length
  have old : X=L++M++R := anc.2.2.1
  have lenX : X.length=h+R.length := by rw [old];simp only [h,List.length_append]
  constructor
  · intro hit
    change GapMid.pw Y 4 <:+: seg L pp qq at hit
    have len := hit.length_le
    simp only [seg,List.length_drop,List.length_take] at len
    have cap := physical_left_four T spec odd hn short pass prod anc st (by omega) (by omega)
    apply cap
    have sub : seg L pp qq <:+: L.drop pp := by
      unfold seg
      rw [List.drop_take]
      exact (List.take_prefix ..).isInfix
    exact hit.trans sub
  · intro hit
    change GapMid.pw Y 4 <:+: seg R (pp-h) (qq-h) at hit
    have len := hit.length_le
    simp only [seg,List.length_drop,List.length_take] at len
    have rr : h<qq := by omega
    have ps : pp<qq := by omega
    have inside : seg R (pp-h) (qq-h) <:+: seg X pp qq := by
      rw [old,seg_concat (L++M) R pq,List.length_append]
      exact List.infix_append_right
    obtain ⟨P,u,S,turn,after,_⟩ := right_guard_cut T right rr ps pass (first.trans (hit.trans inside))
    obtain ⟨_,B,_,can,_,_,_,_,rb⟩ := comparison_inputs T hn prod anc
    have rx : R <:+ X := ⟨L++M,old.symm⟩
    have lens := congrArg List.length turn.1.1
    simp only [List.length_append] at lens
    have cap := common_suffix_four T (cut:=X.length-qq) spec odd hn short pass anc.1 can turn rx rb
      (by omega) (by omega)
    apply cap
    have cut : R.length-(X.length-qq)=qq-h := by omega
    rw [cut]
    exact hit.trans (List.drop_suffix ..).isInfix

theorem anchored_three_bound {P u S D U J J' Y : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (pass : Passes (ctxR T) Y) (side : S47.Short (ctxR T) 12 D) (short : S47.Short (ctxR T) 26 U)
    (scan : P++u++D++U++J ∈ S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : P++u++D++U++J' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (P++u++D++U++J) P u S) : CellCap Y U 2 := by
  rintro ⟨E,F,eq⟩
  have e : U=E++Y++Y++Y++F := by simpa only [GapMid.pw,List.replicate_succ,List.replicate_zero,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using eq.symm
  have w (K : Wd m) : P++u++D++U++K=(P++u++D++E++Y++Y++Y)++(F++K) := by
    conv_lhs => rw [e]
    simp only [List.append_assoc]
  have sh : S47.Short (ctxR T) 38 (E++Y++Y++Y) := by
    intro c hc z sub f
    have h := short c hc z (sub.trans (show E++Y++Y++Y <:+: U by rw [e];exact List.infix_append_left)) f
    omega
  rw [w] at scan can turn
  exact three_cells_guard T spec odd hn pass side sh scan can turn

end BurnsideOdd.Sp12Y
