import BurnsideOdd.Tau10.UnpreparedAndEmpty_penetrations

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem grid_gap_block {j : ℕ} (pos : 0<j)
    (endp : start w j+w.V.length≤stop w) :
    seg (output w) (start w j-w.G.length) (start w j+w.V.length)=w.G++w.mark++w.G := by
  have lap := lap_length w
  have step := start_step w (j-1)
  rw [Nat.sub_add_cancel pos] at step
  have full (i : ℕ) (fits : start w i+w.V.length≤stop w) :
      seg (output w) (start w i) (start w i+w.V.length)=w.mark++w.G := by
    rw [window_lap (by unfold start;omega) fits]
    have ph : (start w i-w.q)%w.V.length=w.kr%w.V.length := by
      unfold start;rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_right,Nat.mod_mod]
    rw [ph,List.rotate_mod];exact w.pre.2.2.1.2.2.2.1
  have prev := (GapMid.seg_split _ _ _ (Nat.le_add_right ..) (by have := (window_segment w).2;omega)
    (full (j-1) (by omega))).2
  rw [←step,show start w (j-1)+w.mark.length=start w j-w.G.length by omega] at prev
  rw [←GapMid.seg_append _ (Nat.sub_le ..) (Nat.le_add_right ..) (endp.trans (window_segment w).2),prev,full j endp,←List.append_assoc w.G w.mark w.G]

theorem donor_span {prep} (row : RealizedRow w prep) (floor : 377≤n)
    (r : Bool) (deep : DeepCut row.a r) (alive : arms row.a=2)
    {i j} (mi : i∈(row.a.arm r).marks w) (mj : j∈(row.a.arm r).marks w)
    (adj : if r then i=j+1 else j=i+1) {F Y c : Wd m} (beg : F.length<(readerMark row.a r i).hi)
    (arm : armPrefix row.a r=F++Y) (fc : FracPower c Y) (hc : c∈(ctxR s.val).Root) :
    FracPower c (facing r (w.G++w.mark++w.G)) ∧ w.G.length+w.a₀.length<c.length := by
  obtain ⟨k,cut⟩ := deep
  let I := row.a.arm r
  let h := start w j
  let x := h-w.G.length-(if r then w.a₀.length+1 else 1)
  let y := h+w.V.length+(if r then 1 else w.a₀.length+1)
  have ⟨_,il,ih⟩ := Finset.mem_filter.mp mi
  have ⟨_,jl,jh⟩ := Finset.mem_filter.mp mj
  have lap := lap_length w
  have ci := mark_coords row.a r mi
  let O := row.a.armOrigin r
  let A := row.a.operand r
  let L := armPrefix row.a r
  have edge := arm_edge row.a (live_pair row.a alive) r
  change L.length=O+(I.hi-I.lo) at edge
  have mp := mark_pos w
  have geo : 0<j ∧ I.lo≤x ∧ y≤I.hi ∧ F.length≤O+(if r then I.hi-y else x-I.lo) ∧
      x+(if r then w.a₀.length+1 else 1)+w.G.length=h := by
    rw [ci.2.1,ci.1] at beg
    cases r
    · change j=i+1 at adj
      change start w k+w.a₀.length<(row.a.arm false).hi ∧ (row.a.arm false).hi<start w k+w.mark.length at cut
      have jk : j<k := by
        by_contra! bad
        have := start_mono w bad;omega
      have bound := start_mono w (show j+1≤k by omega)
      rw [start_step] at bound
      have step := start_step w i
      rw [←adj] at step
      simp only [x,y,h,I,O,offset,Bool.false_eq_true,ite_false] at *;omega
    · change i=j+1 at adj
      change start w k<(row.a.arm true).lo ∧ (row.a.arm true).lo+w.a₀.length<start w k+w.mark.length at cut
      have kj : k<j := by
        by_contra! bad
        have := start_mono w bad;omega
      have bound := start_mono w (show k+1≤j by omega)
      rw [start_step] at bound
      have step := start_step w j
      rw [←adj] at step
      simp only [x,y,h,I,O,offset,ite_true] at *;omega
  obtain ⟨pos,left,right,after,base⟩ := geo
  have bd := (partition row.a).bounds I (by cases r <;> simp [I,Layout.arm,Layout.pieces,List.range_succ])
  have xy : x<y := by dsimp only [y];cases r <;> simp only [ite_true,ite_false,Bool.false_eq_true] at base ⊢ <;> omega
  have rd := arm_read row.a r true left xy right
  obtain ⟨tail,eq⟩ := (arm_prefixes row.a r).2
  have form : A=F++Y++tail := eq.symm.trans (by rw [arm])
  have lengthAY := congrArg List.length arm
  change L.length=(F++Y).length at lengthAY
  rw [List.length_append] at lengthAY
  let Z := seg (output w) x y
  have f : FracPower c (facing r Z) := by
    change FracPower c (if r then _ else _)
    rw [rd];apply S47.frac_sub fc;rw [←GapMid.seg_eq form]
    apply seg_sub _ after
    change O+(if r then I.hi-x else y-I.lo)≤F.length+Y.length
    split <;> omega
  have endp := right.trans bd.2.2
  have gl : h+w.V.length≤y := by dsimp only [y];omega
  have bl : x≤h-w.G.length := by dsimp only [x];omega
  have inf : w.G++w.mark++w.G <:+: Z := grid_gap_block pos (gl.trans endp) ▸ seg_sub _ bl gl
  have fblock : FracPower c (facing r (w.G++w.mark++w.G)) := by
    apply S47.frac_sub f
    cases r
    · exact inf
    · obtain ⟨l,r,eq⟩ := inf
      exact ⟨FreeGroup.invRev r,FreeGroup.invRev l,by simp only [facing,ite_true,←eq,FreeGroup.invRev_append,List.append_assoc]⟩
  let t := facing r c
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have rt : t∈(ctxR s.val).Root := by cases r;exact hc;simpa only [t,facing,ite_true,ctxR_winv] using ax.root_inv _ hc
  have ft : FracPower t Z := by cases r;exact f;simpa only [t,facing,ite_true,FreeGroup.invRev_invRev] using fracPower_invRev f
  have fv : FracPower w.V Z := by
    refine ⟨10,?_⟩;change Z <:+: GapMid.pw w.V 10
    rw [←(window_segment w).1];exact seg_sub _ (bd.1.trans left) endp
  have tl : t.length=c.length := by cases r <;> simp [t,facing]
  have zl : Z.length=y-x := S71d.length_seg _ (endp.trans (window_segment w).2)
  have short : Z.length<w.V.length+t.length := by
    by_contra! big
    obtain ⟨rot,eq⟩ := common_frac_power w.pre.2.1.1 (ax.root_primitive _ rt) fv ft (by omega)
    have hv : w.V∈(ctxR s.val).Root := by rw [rotate_back w.pre.2.1.1.length_pos eq];exact ax.root_rotate _ rt _
    exact w.pre.2.1.2.2.2 ((mem_root s.val).1 hv)
  refine ⟨fblock,?_⟩
  dsimp only [y] at zl
  cases r <;> simp only [ite_true,ite_false,Bool.false_eq_true] at zl base <;> omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
