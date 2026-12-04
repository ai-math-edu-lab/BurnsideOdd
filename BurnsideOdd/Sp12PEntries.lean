import BurnsideOdd.Sp12PInward

namespace BurnsideOdd.Sp12P
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U

def MarkedEntry {α : Type*} (C : RankCtx α) (A L w : List α) : Prop :=
  ∃ b v, OccAt C 63 A b v ∧ b<L.length ∧ L.length<b+v.length ∧ w <:+: v ∧
    S47.Short C 14 (seg A b L.length)

theorem entry_of_pattern {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    {Z A L Y w G a P u S : Wd m} {p raw near far K : ℕ}
    (D : PatD (ctxR T) Y w G a) (span : seg Z p (p+(Pat Y w K).length)=Pat Y w K)
    (endp : p+(Pat Y w K).length≤far) (fz : far≤Z.length)
    (lz : L <+: Z) (la : L <+: A) (vis : L.length≤far) (np : near≤p) (rn : raw≤near)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤raw)
    (side : S47.Short (ctxR T) 12 (seg Z (P.length+u.length) raw))
    (band : S47.Short (ctxR T) 14 (seg Z near far))
    (block : ∀ c∈(ctxR T).Root, ¬FracPower c (seg Z L.length far))
    (row : (near=raw ∧ K=3 ∧ p+(Pat Y w 1).length≤L.length) ∨
      (p+(Pat Y w K).length≤L.length ∧ ∃ j, j+2=K ∧
      (2≤j ∨ (1≤j ∧ ∀ c∈(ctxR T).Root, ¬FracPower c (seg Z near (p+w.length)))))) :
    MarkedEntry (ctxR T) A L w := by
  have h : ∃ b v, OccAt (ctxR T) 63 A b v ∧ near≤b ∧ b<L.length ∧ L.length<b+v.length ∧ w <:+: v := by
    rcases row with ⟨rfl,rfl,room⟩|⟨room,j,eq,o⟩
    · exact anchored_high T spec odd hn D span endp fz lz la room vis np scan can turn bf side band
    · exact clipped_high T spec odd hn D span lz la room np vis fz band scan can turn (by omega) eq o block
  obtain ⟨b,v,oc,lo,hi,en,mk⟩ := h
  exact ⟨b,v,oc,hi,en,mk,common_seg lz la le_rfl ▸ band.infix (seg_sub Z lo vis)⟩

namespace Window
variable {m n r : ℕ} (d : Window m n r)

def AtCapacity (anch marked : Prop) (count : ℕ) : Prop :=
  (anch ∧ 2≤count) ∨ (¬anch ∧ (5≤count ∨ (4≤count ∧ ¬marked)))

private theorem clip_outer {clip marked : Prop} {count : ℕ}
    (h : AtCapacity (¬clip) marked count) (c : clip) :
    Sp12U.Window.outer clip marked+2<count := by
  classical
  rcases h with ⟨a,_⟩|⟨_,h|⟨h,no⟩⟩
  · exact (a c).elim
  · simp only [Sp12U.Window.outer,ite_eq_left c];split <;> omega
  · simp [Sp12U.Window.outer,c,no];omega
theorem left_pair_four (hn : 449≤n) (hl : 1<d.nl) :
    ∃ p, Placement d 3 p ∧ p+(Pat d.Y d.w 1).length≤d.l₀.length := by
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
  have plen := length_pat d.Y d.w 1
  dsimp only [i,start,c] at *;omega

theorem right_pair_four (hn : 449≤n) (hr : 1<d.nr) :
    ∃ p, Placement d 3 p ∧ d.l₀.length+d.mid.length≤p+2*d.Y.length := by
  obtain ⟨j,x,hj,rfl,lo,hi,_⟩ := d.span hn hr
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  let i := max (j-2) g
  have g_le : g ≤ i := le_max_right ..
  have j_le : j ≤ i+2 := by dsimp [i];omega
  have mg := Nat.mul_le_mul_right d.V.length g_le
  have mj := Nat.mul_le_mul_right d.V.length j_le
  rw [Nat.add_mul] at mj
  have ci : d.c≤d.start i := by dsimp only [start] at gl ⊢; omega
  change d.start j+(Pat d.Y d.w 1).length≤d.b at hi
  have room : d.start i+(Pat d.Y d.w 3).length≤d.b := by
    by_cases h : j-2≤g
    · simpa [i,max_eq_right h] using gr
    · have jpos : j-2+2=j := by omega
      have eql := congrArg (· *d.V.length) jpos
      rw [Nat.add_mul] at eql
      simp only [i,max_eq_left (by omega : g≤j-2),start,length_pat,yl,Nat.one_mul] at hi ⊢;omega
  refine ⟨_,d.grid_place hn (j:=i) (by dsimp [i];omega) ci room,?_⟩
  have pq := d.stretch.1.2.2.1
  change d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp)≤d.start j at lo
  dsimp only [start,b] at hi lo ci ⊢
  rw [yl];simp only [length_pat,yl,Nat.one_mul] at hi
  have vp := d.fw.2.1.1.length_pos
  omega

theorem left_entry (odd : n%2=1) (hn : 449≤n) (cap : AtCapacity (d.q≤d.c) d.leftEnd d.nl)
    (other : 1<d.nr) {A : Wd m} (ca : A∈(rankData d.T (tieCR d.T) d.dec).Can) (la : d.l₀ <+: A) :
    MarkedEntry (ctxR d.T) A d.l₀ d.w := by
  classical
  have ml : 1<d.nl := by rcases cap with ⟨_,h⟩|⟨_,h|⟨h,_⟩⟩ <;> omega
  obtain ⟨v,lo,hi,_⟩ := d.left_span hn ml
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn le_rfl lo hi
  obtain ⟨t,op,rl⟩ := d.right_place hn other
  obtain ⟨K,p,pl,row⟩ : ∃ K p, Placement d K p ∧
      ((d.q≤d.c ∧ K=3 ∧ p+(Pat d.Y d.w 1).length≤d.l₀.length) ∨
       (d.c<d.q ∧ K=d.ol+2 ∧ p+(Pat d.Y d.w K).length≤d.l₀.length)) := by
    by_cases a : d.q≤d.c
    · obtain ⟨p,pl,rm⟩ := d.left_pair_four hn ml
      exact ⟨3,p,pl,Or.inl ⟨a,rfl,rm⟩⟩
    · have cc : d.c<d.q := by omega
      have cap' : AtCapacity (¬d.c<d.q) d.leftEnd d.nl := by simpa only [not_lt] using cap
      obtain ⟨p,pl,rm⟩ := d.left_place hn (clip_outer cap' cc)
      exact ⟨_,p,pl,Or.inr ⟨cc,rfl,rm⟩⟩
  have D := d.patData hn
  have oe := op.le_far
  have sz := length_pat d.Y d.w 1
  have ypos := D.ypos
  have zlen := length_pat d.Y d.w K
  have lz : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  have live := pl.near_le
  have kpos : 0<K := by rcases row with ⟨_,eq,_⟩|⟨_,eq,_⟩ <;> omega
  have plpos := Nat.mul_pos kpos ypos
  have last := pl.le_far
  apply entry_of_pattern d.T d.stage.property.1 odd hn D pl.spell last (d.bounds.2.1.trans d.bounds.2.2)
    lz la (by omega) live d.bounds.1 d.fw.2.2.2.2.1 ca tr bf sd (d.raw_short hn (by omega))
  · intro c hc fc
    apply not_fraction (hyps d.T (by omega) (by decide) (by omega)).1 D le_rfl hc
    rw [←op.spell];exact S47.frac_sub fc (seg_sub _ (by omega) oe)
  · rcases row with ⟨a,eq,room⟩|⟨clip,eq,room⟩
    · exact Or.inl ⟨by simp [near,max_eq_right a],eq,room⟩
    · refine Or.inr ⟨room,d.ol,eq.symm,?_⟩
      by_cases h : d.leftEnd
      · left;simp [ol,outer,Sp12U.Window.outer,clip,h]
      · right;exact ⟨by simp [ol,outer,Sp12U.Window.outer,clip,h],fun c hc fc => h (pl.left clip c hc fc)⟩

theorem right_entry (odd : n%2=1) (hn : 449≤n) (cap : AtCapacity (d.b≤d.ev) d.rightEnd d.nr)
    (other : 1<d.nl) {B : Wd m} (cb : B∈(rankData d.T (tieCR d.T) d.dec).Can) (br : d.r₀ <:+ B) :
    MarkedEntry (ctxR d.T) (d.inv B) (d.inv d.r₀) (d.inv d.w) := by
  classical
  have mr : 1<d.nr := by rcases cap with ⟨_,h⟩|⟨_,h|⟨h,_⟩⟩ <;> omega
  obtain ⟨v,vlo,vhi,vsp⟩ := d.right_span hn mr
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.right_guard hn le_rfl vlo vhi vsp
  obtain ⟨t,op,lr⟩ := d.left_place hn other
  obtain ⟨K,p,pl,row⟩ : ∃ K p, Placement d K p ∧
      ((d.b≤d.ev ∧ K=3 ∧ d.l₀.length+d.mid.length≤p+2*d.Y.length) ∨
       (d.ev<d.b ∧ K=d.orr+2 ∧ d.l₀.length+d.mid.length≤p)) := by
    by_cases a : d.b≤d.ev
    · obtain ⟨p,pl,rm⟩ := d.right_pair_four hn mr
      exact ⟨3,p,pl,Or.inl ⟨a,rfl,rm⟩⟩
    · have cc : d.ev<d.b := by omega
      have cap' : AtCapacity (¬d.ev<d.b) d.rightEnd d.nr := by simpa only [not_lt] using cap
      obtain ⟨p,pl,rm⟩ := d.right_place hn (clip_outer cap' cc)
      exact ⟨_,p,pl,Or.inr ⟨cc,rfl,rm⟩⟩
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  have len := length_pat d.Y d.w K
  have D := d.patData hn
  have kpos : 0<K := by rcases row with ⟨_,eq,_⟩|⟨_,eq,_⟩ <;> omega
  have pos := Nat.mul_pos kpos D.ypos
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) sc

  have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have wy : w'.length=d.w.length := winv_length ..
  have yl : Y'.length=d.Y.length := by rw [D.eq];simp only [Y',inv,winv_length,List.length_append];omega
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [← D.eq] at h
    rw [← h];exact winv_winv ax.inv_inv _
  have sl := congrArg List.length (flip K)
  rw [winv_length] at sl
  let p' := d.X.length-(p+(Pat d.Y d.w K).length)
  have ee : p'+(Pat Y' w' K).length=d.X.length-p := by dsimp [p'];omega
  have s' : seg (d.inv d.X) p' (p'+(Pat Y' w' K).length)=Pat Y' w' K := by
    rw [ee,d.flipped_seg (by omega) (by omega),pl.spell,flip]
  have hZ := d.fw.2.2.2.2.2.1.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  have lens := congrArg List.length tr.1.1
  simp only [List.length_append] at lens
  have ivS : (d.inv S).length=S.length := winv_length ..
  have ivu : (d.inv u).length=u.length := winv_length ..
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  let N := d.X.length
  have endS : (d.inv S).length+(d.inv u).length=N-P.length := by dsimp [N];omega
  have fseg := d.flipped_seg (by omega : d.near≤d.far) (fe.trans qe)
  have sh := LayLarge.short_winv d.T ax (d.raw_short hn (by omega))
  change S47.Short (ctxR d.T) 14 (d.inv _) at sh
  rw [←fseg] at sh
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc

  have la : d.inv d.r₀ <+: d.inv B := by obtain ⟨z,rfl⟩ := br;rw [inv,winv_append];exact List.prefix_append _ _
  have olow := op.near_le
  have olen := length_pat d.Y d.w 1
  apply entry_of_pattern d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s'
    (far:=N-d.near) (by rw [ee];dsimp [N];omega) (by rw [winv_length];dsimp [N];omega)
    lz la (by rw [rl];dsimp [N];omega) (near:=N-d.far) (by dsimp [N,p'];omega)
    (raw:=N-d.qq) (by dsimp [N];omega) sc' (inverse_can d.stage.property.1 odd hn cb) tr'
    (by rw [endS];omega) (by rw [endS,d.flipped_seg bf (by omega)];exact LayLarge.short_winv d.T ax sd) sh
  · intro c hc fc
    have cut : (d.inv d.r₀).length=N-(d.l₀.length+d.mid.length) := by rw [rl];dsimp [N];omega
    rw [cut,d.flipped_seg (by omega) (by omega)] at fc
    have back := fracPower_winv (ctxR d.T).inv fc
    simp only [inv,winv_winv ax.inv_inv] at back
    apply not_fraction ax D le_rfl (ax.root_inv _ hc)
    rw [←op.spell];exact S47.frac_sub back (seg_sub _ olow (by omega))
  · rcases row with ⟨anch,rfl,room⟩|⟨clip,eq,room⟩
    · have far : d.far=d.qq := by unfold far;rw [min_eq_right anch];dsimp [b];have := d.stretch.1.2.2.1;omega
      left;refine ⟨by rw [far],rfl,?_⟩
      rw [show (Pat Y' w' 1).length=(Pat d.Y d.w 1).length from by rw [←flip,winv_length],rl,length_pat,Nat.one_mul]
      dsimp only [p',N];omega
    · right;refine ⟨by rw [ee,rl];omega,d.orr,eq.symm,?_⟩
      by_cases mark : d.rightEnd
      · left;simp [orr,outer,Sp12U.Window.outer,clip,mark]
      · right;refine ⟨by simp [orr,outer,Sp12U.Window.outer,clip,mark],?_⟩
        intro c hc fc
        have rel : p'+w'.length=N-(p+K*d.Y.length) := by dsimp [p',N];omega
        rw [rel,d.flipped_seg (by omega) (by omega)] at fc
        have back := fracPower_winv (ctxR d.T).inv fc
        simp only [inv,winv_winv ax.inv_inv] at back
        exact mark (pl.right clip _ (ax.root_inv _ hc) back)

end Window
end BurnsideOdd.Sp12P
