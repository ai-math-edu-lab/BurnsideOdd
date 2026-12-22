import BurnsideOdd.Tau10.UnpreparedAndEmpty_entrant

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RowConstruction WindowBranches L510

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem entrant_periods {T : TowerFull m n 10 0 (k : ℕ∞)} (ax : (ctxR T).Axioms)
    {W G g S P u R A b U d c : Wd m} (og : (ctxR T).LongOcc 53 W G g S)
    (ou : (ctxR T).LongOcc 53 W P u R) (ord : G.length<P.length)
    (lo : P.length<A.length) (before : G.length+g.length≤A.length)
    (short : S47.Short (ctxR T) 32 (seg W (G.length+g.length) A.length))
    (hd : d∈(ctxR T).Root) (fd : FracPower d u) (big : 53*d.length≤u.length)
    (word : W=A++b++U) (mx : (ctxR T).MaxOcc A b U)
    (hc : c∈(ctxR T).Root) (fc : FracPower c b) (many : 31*c.length≤b.length) :
    let j := P.length+u.length-A.length
    10*d.length<j ∧ j<11*d.length ∧ 9*d.length<c.length ∧ c.length<10*d.length ∧
      FracPower d (b.take j) ∧ FracPower c (b.take j) ∧ j<b.length := by
  let E := P.length+u.length
  let j := E-A.length
  let F := G.length+g.length
  have dp := (ax.root_primitive _ hd).length_pos
  have cp := (ax.root_primitive _ hc).length_pos
  obtain ⟨v,hv,fv,_⟩ := og.2.2
  have pay := ax.occ_overlap (og.1.symm.trans ou.1) og.2.1 hv fv ou.2.1 hd fd ord
  change F<P.length+11*min v.length d.length at pay
  have small := Nat.min_le_right v.length d.length
  have left : max P.length F<P.length+11*d.length := by omega
  have stop : E≤W.length := by rw [ou.1];simp only [E,List.length_append];omega
  have eA : A.length≤W.length := by rw [word];simp
  let y := seg W (max P.length F) (min E A.length)
  have price := short d hd y (seg_sub W (Nat.le_max_right ..) (Nat.min_le_right ..))
    (S47.frac_sub fd (GapMid.seg_eq ou.1 ▸ seg_sub W (Nat.le_max_left ..) (Nat.min_le_left ..)))
  change _ < 32*d.length at price
  dsimp only [y] at price
  rw [S71d.length_seg _ ((Nat.min_le_left ..).trans stop)] at price
  have deep : 10*d.length<j := by dsimp only [E,j,F] at *;omega
  have limit := ax.occ_overlap (ou.1.symm.trans word) ou.2.1 hd fd mx hc fc lo
  change E<A.length+11*min d.length c.length at limit
  have limd := Nat.min_le_left d.length c.length
  have limc := Nat.min_le_right d.length c.length
  have yl : j<b.length := by dsimp only [j];omega
  have ld : j<11*d.length := by dsimp only [j];omega
  have eq : W=A++b.take j++(b.drop j++U) := by rw [word];simp only [List.append_assoc,←List.append_assoc (b.take j) (b.drop j),List.take_append_drop]
  have len : (b.take j).length=j := by rw [List.length_take,Nat.min_eq_left yl.le]
  have sub : b.take j <:+: u := by
    rw [←GapMid.seg_eq eq,←GapMid.seg_eq ou.1,len]
    exact seg_sub _ lo.le (by dsimp only [j,E];omega)
  have rd := S47.frac_sub fd sub
  have rc := S47.frac_sub fc (List.take_prefix j b).isInfix
  rcases line_split10 ax rfl hd hc rd rc with ⟨i,rot⟩ | ⟨fine,up⟩
  · have same : c.length=d.length := by rw [rot,List.length_rotate]
    have bad := ax.occ_overlap_sameRoot (ou.1.symm.trans word) ou.2.1 hd fd mx fc same lo
    dsimp only [j,E] at deep;omega
  · rw [len] at fine up
    exact ⟨deep,ld,by omega,up deep.le,rd,rc,yl⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
