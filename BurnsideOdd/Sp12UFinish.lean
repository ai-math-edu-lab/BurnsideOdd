import BurnsideOdd.Sp12UGrid

namespace BurnsideOdd.Sp12U
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

theorem oriented_three {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    {Z A L Y w G a P u S : Wd m} {raw p far : ℕ}
    (D : PatD (ctxR T) Y w G a) (sp : seg Z p (p+(Pat Y w 3).length)=Pat Y w 3)
    (lz : L <+: Z) (la : L <+: A) (three : p+(Pat Y w 2).length≤L.length)
    (rp : raw≤p) (four : p+(Pat Y w 3).length≤far) (bound : far≤Z.length)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤raw)
    (side : S47.Short (ctxR T) 12 (seg Z (P.length+u.length) raw))
    (band : S47.Short (ctxR T) 14 (seg Z raw far)) : False := by
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  have eq := L718.eq_of_seg sp (four.trans bound)
  have pre : Z.take p++Pat Y w 3 <+: Z := ⟨_,eq.symm⟩
  obtain ⟨R,split⟩ := Inert.pat_window (i:=0) (j:=2) D.eq (by decide : 0+2≤3) eq
  simp only [GapMid.pw,List.replicate_zero,List.flatten_nil,List.append_nil] at split
  have pre' : Z.take p++Pat Y w 2 <+: Z := ⟨_,split.symm⟩
  have pa := (List.prefix_of_prefix_length_le pre' lz (by rw [List.length_append,ts];exact three)).trans la
  apply three_guard T spec odd hn D pre pa scan can turn (by rw [ts];omega)
  rw [List.length_append,ts,←seg_append Z bf (by omega) (by omega)]
  exact side.append (band.infix (seg_sub Z le_rfl four))

namespace Window
variable {m n r : ℕ} (d : Window m n r)

theorem left_three_false (odd : n%2=1) (hn : 449≤n) (fl : d.q<d.s₀)
    (hl : 2<d.nl) (hr : 0<d.nr) : False := by
  obtain ⟨p,pl,room⟩ := d.four_left hn hl hr
  obtain ⟨v,lo,hi,_⟩ := d.left_span hn hl
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by decide : 1≤2) lo hi
  have near : d.near=d.pp := by dsimp [Window.near,c];omega
  have low := pl.near_le
  have high := pl.le_far
  have len := length_pat d.Y d.w 3
  have vp := (d.patData hn).ypos
  have sh := d.raw_short hn (by omega)
  rw [near] at sh low
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have lz : d.l₀ <+: d.X := ⟨_,by rw [anc.1,List.append_assoc]⟩
  exact oriented_three d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz
    (anc.2.1.trans inst.2.2.1) room low high (d.bounds.2.1.trans d.bounds.2.2)
    d.fw.2.2.2.2.1 inst.1 tr bf sd sh

theorem right_three_false (odd : n%2=1) (hn : 449≤n) (fr : d.s₃<d.ev)
    (hl : 0<d.nl) (hr : 2<d.nr) : False := by
  obtain ⟨p,pl,room⟩ := d.four_right hn hl hr
  obtain ⟨v,lo,hi,spell⟩ := d.right_span hn hr
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.right_guard hn (by decide : 1≤2) lo hi spell
  have bs := d.b_le_s₃
  have pq := d.stretch.1.2.2.1
  have far : d.far=d.qq := by dsimp only [Window.far];rw [min_eq_right (show d.b≤d.ev by omega)];dsimp [b];omega
  have low := pl.near_le
  have high := pl.le_far
  have qe := d.bounds.2.2
  have D := d.patData hn
  have len := length_pat d.Y d.w 3
  have vp := D.ypos
  have sh := d.raw_short hn (by omega)
  rw [far] at high sh
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) sc
  have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [←D.eq] at h
    rw [←h];exact winv_winv ax.inv_inv _
  have sl (k : ℕ) : (Pat Y' w' k).length=(Pat d.Y d.w k).length := by rw [←flip,winv_length]
  let N := d.X.length
  let p' := N-(p+(Pat d.Y d.w 3).length)
  have ee : p'+(Pat Y' w' 3).length=N-p := by rw [sl];dsimp [N,p'];omega
  have s' : seg (d.inv d.X) p' (p'+(Pat Y' w' 3).length)=Pat Y' w' 3 := by
    rw [ee,d.flipped_seg (by omega) (by omega),pl.spell,flip]
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g,hg⟩ := anc.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g,by rw [←hg];exact (winv_append ..).symm⟩
  have lens := congrArg List.length tr.1.1
  simp only [List.length_append] at lens
  have endS : (d.inv S).length+(d.inv u).length=N-P.length := by simp only [inv,winv_length];dsimp [N];omega
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  apply oriented_three d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' lz la
    (by rw [sl,winv_length,length_pat];dsimp [p',N];omega) (raw:=N-d.qq) (far:=N-d.near)
    (by dsimp [p',N];omega) (by rw [ee];omega) (by rw [winv_length];dsimp [N];omega)
    sc' (inverse_can d.stage.property.1 odd hn inst.2.1) tr' (by rw [endS];omega)
  · rw [endS,d.flipped_seg bf (by omega)];exact LayLarge.short_winv d.T ax sd
  · rw [d.flipped_seg (by omega) qe];exact LayLarge.short_winv d.T ax sh

end Window

theorem oneSidedThree {m n : ℕ} (odd : n%2=1) (hn : 449≤n) : OneSidedThree m n := by
  intro r d fl fr counts
  rcases counts with ⟨l,h⟩|⟨l,h⟩
  · exact d.right_three_false odd hn fr (by omega) (by omega)
  · exact d.left_three_false odd hn fl (by omega) (by omega)

theorem unprepTwoFlank {m n : ℕ} (odd : n%2=1) (hn : 449≤n) : UnprepTwoFlank m n 12 :=
  unprepTwoFlank_of_oneSided odd hn (oneSidedThree odd hn)

end BurnsideOdd.Sp12U
