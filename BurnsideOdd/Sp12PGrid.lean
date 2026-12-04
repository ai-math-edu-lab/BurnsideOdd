import BurnsideOdd.Sp12PWindow

namespace BurnsideOdd.Sp12P
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U
namespace Window
variable {m n r : ℕ} (d : Window m n r)
noncomputable abbrev start (j : ℕ) := d.q+d.kr%d.V.length+j*d.V.length

theorem start_add (j k : ℕ) : d.start (j+k)=d.start j+k*d.V.length := by
  simp only [start,Nat.add_mul,Nat.add_assoc]

theorem grid_place (hn : 449≤n) {j K : ℕ} (hj : j+K≤10) (lo : d.c≤d.start j)
    (hi : d.start j+(Pat d.Y d.w K).length≤d.b) : Placement d K (d.pp+(d.start j-d.c)) := by
  apply d.place hn hj rfl lo hi
  obtain ⟨U,W,frame,offset⟩ := CoreWide.block_of_midWide d.T d.dec (N:=11) d.kr d.fw.2.1.1.length_pos d.fw.2.2.2.1
  obtain ⟨S,word,len⟩ := CoreWide.core_word frame (d.patData hn).eq (by omega : j+K+1≤11)
  have sp := GapMid.seg_eq word
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  change U.length=d.q+d.kr%d.V.length at offset
  rwa [len,yl,offset] at sp

theorem raw_four (hn : 449≤n) :
    ∃ g, g+3≤10 ∧ d.c≤d.start g ∧ d.start g+(Pat d.Y d.w 3).length≤d.b := by
  obtain ⟨i,j,ij,jbound,many,hit⟩ := d.valid.2.2.2.1.2.2.2.2.2.2.2
  obtain ⟨U,W,frame,off⟩ := CoreWide.block_of_midWide d.T d.dec (N:=11) d.kr d.fw.2.1.1.length_pos d.fw.2.2.2.1
  obtain ⟨R,word,len⟩ := CoreWide.core_word frame (d.patData hn).eq (j:=i) (K:=6) (by omega : i+6+1≤11)
  have lo := (hit i le_rfl (by omega)).1
  have hi := (hit (i+6) (by omega) (by omega)).2
  change U.length=d.q+d.kr%d.V.length at off
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  rw [show (d.V.rotate d.kr).length=d.V.length from yl,off] at len
  have ob := CoreWide.old_bounds d.T d.dec (by decide) (by omega) d.fw d.stretch.1 word
    (by rw [len];exact lo) (by rw [len,length_pat,List.length_rotate];simpa only [Nat.add_mul,Nat.add_assoc] using hi)
  have wl := (d.patData hn).w_le
  rw [yl] at wl
  rw [len] at ob
  change d.c<d.q+d.kr%d.V.length+i*d.V.length+d.w.length ∧ d.q+d.kr%d.V.length+i*d.V.length+6*d.V.length<d.b at ob
  refine ⟨i+1,by omega,?_,?_⟩
  all_goals simp only [start,length_pat,yl,Nat.add_mul,Nat.one_mul] <;> omega

theorem left_four (hn : 449≤n) (hl : 2<d.nl) :
    ∃ p, Placement d 3 p ∧ p+(Pat d.Y d.w 2).length≤d.l₀.length := by
  obtain ⟨j,x,hj,rfl,lo,hi,_⟩ := d.span hn hl
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  let i := min j g
  have leJ := Nat.mul_le_mul_right d.V.length (min_le_left j g)
  have leG := Nat.mul_le_mul_right d.V.length (min_le_right j g)
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have ci : d.c≤d.start i := by rcases min_cases j g with h|h <;> rw [show i=_ from h.1] <;> assumption
  have room : d.start i+(Pat d.Y d.w 3).length≤d.b := by
    simp only [i,start,length_pat,yl] at gr ⊢; omega
  refine ⟨_,d.grid_place hn (j:=i) (by dsimp [i];omega) ci room,?_⟩
  have pl := (d.patData hn).t_le
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [ctxR_τ] at pl
  change _ ≤ d.s₀+(d.S₀.length+(max d.pp (min d.l₀.length d.qq)-d.pp)) at hi
  change d.c≤d.start j at lo
  have plen := length_pat d.Y d.w 2
  dsimp only [i,start,c] at *;omega

theorem right_four (hn : 449≤n) (hr : 2<d.nr) :
    ∃ p, Placement d 3 p ∧ d.l₀.length+d.mid.length≤p+d.Y.length := by
  obtain ⟨j,x,hj,rfl,lo,hi,_⟩ := d.span hn hr
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  let i := max (j-1) g
  have g_le : g ≤ i := le_max_right ..
  have j_le : j ≤ i+1 := by dsimp [i];omega
  have mg := Nat.mul_le_mul_right d.V.length g_le
  have mj := Nat.mul_le_mul_right d.V.length j_le
  rw [Nat.add_mul,Nat.one_mul] at mj
  have ci : d.c≤d.start i := by dsimp only [start] at gl ⊢; omega
  change d.start j+(Pat d.Y d.w 2).length≤d.b at hi
  have room : d.start i+(Pat d.Y d.w 3).length≤d.b := by
    by_cases h : j-1≤g
    · simpa [i,max_eq_right h] using gr
    · have jpos : j-1+1=j := by omega
      have eql := congrArg (· *d.V.length) jpos
      rw [Nat.add_mul,Nat.one_mul] at eql
      simp only [i,max_eq_left (by omega : g≤j-1),start,length_pat,yl] at hi ⊢;omega
  refine ⟨_,d.grid_place hn (j:=i) (by dsimp [i];omega) ci room,?_⟩
  have pq := d.stretch.1.2.2.1
  change d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp)≤d.start j at lo
  dsimp only [start,b] at hi lo ci ⊢
  rw [yl];simp only [length_pat,yl] at hi
  have vp := d.fw.2.1.1.length_pos
  omega
theorem left_three_false (odd : n%2=1) (hn : 449≤n) (fl : d.q≤d.c)
    (hl : 2<d.nl) : False := by
  obtain ⟨p,pl,room⟩ := d.left_four hn hl
  obtain ⟨v,lo,hi,_⟩ := d.left_span hn hl
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by decide : 1≤2) lo hi
  have near : d.near=d.pp := by dsimp only [Window.near];rw [max_eq_right fl];omega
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

theorem right_three_false (odd : n%2=1) (hn : 449≤n) (fr : d.b≤d.ev)
    (hr : 2<d.nr) : False := by
  obtain ⟨p,pl,room⟩ := d.right_four hn hr
  obtain ⟨v,lo,hi,spell⟩ := d.right_span hn hr
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.right_guard hn (by decide : 1≤2) lo hi spell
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
end BurnsideOdd.Sp12P
