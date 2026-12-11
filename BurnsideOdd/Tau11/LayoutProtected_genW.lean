import BurnsideOdd.Tau11.LayoutProtected_gen
import BurnsideOdd.Tau11.LayoutProtected_wtest
import BurnsideOdd.Tau11.LayoutProtected_tenMid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E S47h
open CLUnprep (arm_test pair_hit shared_span common_seg inverse_can Reads34 guard_entry_bound11 occ_segment entry_read)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin

section L
variable {m n r : ℕ}

structure PlacementL (d : PWin m n r) (K p : ℕ) : Prop where
  near_le : d.near≤p
  le_far : p+(Pat d.Y d.w K).length≤d.far
  spell : seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K
  left : d.c<d.q → ∀ c ∈ (ctxR d.T).Root, FracPower c (seg d.X d.near (p+d.w.length)) → d.leftEnd

theorem placeMidL (d : PWin m n r) (hn : 413 ≤ n) {K j x : ℕ} (hj : j + K ≤ 10)
    (eq : x = d.q + d.kr % d.V.length + j * d.V.length) (lo : d.c ≤ x)
    (hi : x + (Pat d.Y d.w K).length ≤ d.b)
    (fits : x + (Pat d.Y d.w K).length ≤ d.q + 11 * d.V.length) :
    PlacementL d K (d.pp + (x - d.c)) := by
  let p := d.pp + (x - d.c)
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have off := Nat.mod_lt d.kr d.fw.2.1.1.length_pos
  have pl := length_pat d.Y d.w K
  rw [yl] at pl
  have xq : d.q ≤ x := by omega
  have xe : x + (Pat d.Y d.w K).length ≤ d.ev := by dsimp [ev]; omega
  have sp : seg d.C x (x + (Pat d.Y d.w K).length) = Pat d.Y d.w K := by
    subst eq
    exact spellMid d hn hj (by rw [Nat.add_mul]; omega)
  refine ⟨by dsimp [near]; omega, by dsimp [far]; omega, (d.align lo hi).symm.trans sp, ?_⟩
  intro clip c hc fc
  have wv := (d.patData hn).w_le
  rw [yl] at wv
  have equ := d.mapped (i := d.q) (e := x + d.w.length) clip.le (by omega) (by omega)
  change FracPower c (seg d.X d.near (p + d.w.length)) at fc
  rw [show d.near = d.pp + (d.q - d.c) by dsimp [near]; omega,
    show p + d.w.length = d.pp + (x + d.w.length - d.c) by dsimp [p]; omega, ← equ] at fc
  exact ⟨x + d.w.length, by change d.q + d.kr % d.V.length + d.w.length ≤ _; omega,
    by change _ ≤ d.ev; omega, c, hc, fc⟩

theorem right_escape_genL (d : PWin m n r) (hn : 413≤n) (anch : ¬ d.ev<d.b) {K p : ℕ} (one : 1 ≤ K)
    {Lc : ℕ} (pl : PlacementL d K p) (room : p+(Pat d.Y d.w K).length ≤ Lc) (hLq : Lc < d.qq)
    (strict : d.l₀.length+d.mid.length < d.qq)
    {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 d.X b v) (hb : d.near≤b) (hbl : b≤Lc)
    (hfar : d.far<b+v.length) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData hn
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have pq := d.stretch.1.2.2.1
  have farq : d.far = d.qq := by dsimp only [PWin.far,PWin.b,PWin.c,PWin.ev] at *; omega
  have len := length_pat d.Y d.w K
  have len0 := length_pat d.Y d.w 0
  have wp : 0 < d.w.length := by
    have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
  have ypos := D.ypos
  have pk := Nat.le_mul_of_pos_left d.Y.length (show 0<K by omega)
  have lo := pl.near_le
  have en := pl.le_far
  have ee := oc.end_le
  obtain ⟨c,hc,fc,big⟩ := oc.root
  rcases d.valid.2.2.2.1.2.2.1 with ⟨P,u,S,tr,side,hpos⟩|empty|early
  · by_cases bf : d.pp < P.length
    · obtain ⟨after',sd⟩ := side bf
      have sd' := FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sd
      have g : OccAt (ctxR d.T) 58 d.X P.length u := ⟨P,S,tr.1,rfl⟩
      have gl := g.end_le
      have bP : b < P.length := by omega
      obtain ⟨gr,hgr,fgr,_⟩ := g.root
      have ov := oc.overlap ax g bP hc fc hgr fgr
      rw [ctxR_τ] at ov
      have minle := Nat.min_le_left c.length gr.length
      have band : S47.Short (ctxR d.T) (13+11) (seg d.X d.near P.length) := by
        rw [←GapMid.seg_append d.X (by omega : d.near ≤ d.qq) after' (by omega)]
        exact (farq ▸ d.raw_short hn (by omega)).append sd'
      let e := min (b+v.length) P.length
      have piece : FracPower c (seg d.X b e) :=
        occ_segment oc fc le_rfl (by dsimp [e]; omega) (by dsimp [e]; omega)
      have sub : seg d.X b e <:+: seg d.X d.near P.length := seg_sub _ hb (by dsimp [e]; omega)
      have bound := band c hc _ sub piece
      rw [GapMid.length_seg d.X (by dsimp [e]; omega) (by dsimp [e]; omega)] at bound
      dsimp [e] at bound
      omega
    · rcases hpos with h|⟨_,_,c',hc',fc'⟩
      · omega
      · apply CLPREP.Sp11.not_fraction ax D one hc'
        rw [← pl.spell]
        exact S47.frac_sub fc' (seg_sub _ (by omega) (by omega))
  all_goals omega

theorem left_test_atL (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {L A D tail : Wd m} {Ec : ℕ}
    (lz' : L <+: d.X) (hl0 : d.pp < d.l₀.length)
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=L++D++tail)
    {K p : ℕ} (pl : PlacementL d K p) (room : p+(Pat d.Y d.w K).length≤L.length)
    (pair : (ol d)+1≤K)
    (inner : (ol d)+3≤K ∨ (((1<nrG d Ec ∧ L.length ≤ Ec ∧ Ec ≤ d.qq) ∨
        (¬ d.ev<d.b ∧ d.l₀.length+d.mid.length < d.qq ∧ L.length < d.qq)) ∧ S47.Short (ctxR d.T) 11 D ∧
      ¬ Reads34 (ctxR d.T) (L++D) tail)) :
    False := by
  classical
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := left_guard_gen d hn hl0 (by omega)
  have lz := lz'
  apply arm_test d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz eq room en lo ppf (fe.trans qe)
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd pair
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [ol,CLUnprep.outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,CLUnprep.outer,clip,mark],fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp [near];omega
  · rcases inner with h|⟨two,ds,noread⟩
    · exact Or.inl h
    rcases two with ⟨two,le1,le2⟩|⟨anch,strict,hLq⟩
    · obtain ⟨t,other,after⟩ := right_place_gen d hn le2 two
      have stop := other.le_far
      right;refine ⟨by omega,Or.inl ?_,ds,noread⟩
      intro c hc fc
      apply CLPREP.Sp11.not_fraction (hyps d.T (by omega) (by decide) (by omega)).1 (d.patData hn) le_rfl hc
      rw [←other.spell]
      exact S47.frac_sub fc (seg_sub _ (by omega) stop)
    · have farq : d.far = d.qq := by dsimp only [PWin.far,PWin.b,PWin.c,PWin.ev] at *; omega
      right;refine ⟨by omega,Or.inr ?_,ds,noread⟩
      intro b v oc hb hbl hfar
      exact right_escape_genL d hn anch (by omega) pl room hLq strict oc hb hbl hfar

end L

section WinW
variable {m n r : ℕ} (d : PWin m n r)

theorem left_testW_gen (odd : n%2=1) (hn : 413≤n) {L A D tail : Wd m}
    (lz' : L <+: d.X) (hl0 : d.pp < d.l₀.length)
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=L++D++tail)
    {K : ℕ} (pair : (ol d)+1≤K) (lcut : L.length ≤ d.far)
    (blk : ∀ j₀ x, j₀+K≤9 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c≤x →
      x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(max d.pp (min L.length d.qq)-d.pp)) →
      XBlock11 d.T d.X d.near d.far (d.pp+(x-d.c)+((ol d)*d.Y.length+d.Y.length)+d.w.length))
    (sD : S47.Short (ctxR d.T) 11 D) (noread : ¬ Reads34 (ctxR d.T) (L++D) tail) :
    nlG d L.length ≤ K := by
  classical
  by_contra! many
  obtain ⟨j₀,x,hj,hx,lo,hi,sp⟩ := d.span hn many
  have xb := blk j₀ x hj hx lo hi
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len := length_pat d.Y d.w K
  change x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(max d.pp (min L.length d.qq)-d.pp)) at hi
  change d.s₀+d.S₀.length≤x at lo
  have pl := d.place hn hj hx lo (by dsimp only [PWin.b,PWin.c];omega) sp
  have room : d.pp+(x-d.c)+(Pat d.Y d.w K).length≤L.length := by
    dsimp only [PWin.c];omega
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo' := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := left_guard_gen d hn hl0 (by omega)
  have lz := lz'
  apply arm_testW11 d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz eq room en lo' ppf (fe.trans qe)
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd pair
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [ol,CLUnprep.outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,CLUnprep.outer,clip,mark],
          fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp only [PWin.near];omega
  · exact Or.inr ⟨lcut,xb,sD,noread⟩

theorem right_testW_gen (odd : n%2=1) (hn : 413≤n) {R U B F tail : Wd m} {Ec : ℕ}
    (hR : d.X = U ++ R) (hEc : Ec + R.length = d.X.length) (hE : Ec ≤ d.qq)
    (strictO : d.l₀.length+d.mid.length < d.qq)
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv R++F++tail)
    {K : ℕ} (pair : (orr d)+1≤K) (rcut : d.near ≤ Ec)
    (blk : ∀ j₀ x, j₀+K≤9 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.s₀+d.S₀.length+(max d.pp (min Ec d.qq)-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL11 d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-((orr d)*d.Y.length+d.Y.length)-d.w.length))
    (sF : S47.Short (ctxR d.T) 11 F) (noread : ¬ Reads34 (ctxR d.T) (d.inv R++F) tail) :
    nrG d Ec ≤ K := by
  classical
  by_contra! many
  obtain ⟨j₀,x,hj,hx,lo,hi,sp⟩ := d.span hn many
  have xb := blk j₀ x hj hx lo hi
  have pq := d.stretch.1.2.2.1
  have wl0 := (d.patData hn).t_le
  rw [ctxR_τ] at wl0
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len0 := length_pat d.Y d.w K
  change d.s₀+d.S₀.length+(max d.pp (min Ec d.qq)-d.pp) ≤ x at lo
  have pl := d.place hn hj hx (by dsimp only [PWin.c]; omega) hi sp
  change x+(Pat d.Y d.w K).length ≤ d.c+(d.qq-d.pp) at hi
  have room : Ec ≤ d.pp+(x-d.c) := by dsimp only [PWin.c]; omega
  set p := d.pp+(x-d.c) with hp
  have mo := Nat.mul_le_mul_right d.Y.length pair
  rw [Nat.succ_mul] at mo
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo' := pl.near_le
  have en := pl.le_far
  have len := length_pat d.Y d.w K
  have D := d.patData hn
  have pos := Nat.mul_pos (by omega : 0<K) D.ypos
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc
  obtain ⟨P,u,S,tr,bf,sd⟩ := right_guard_gen d hn (by omega : 1≤K) strictO (by omega) (en.trans fe) pl.spell
  have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have wy : w'.length=d.w.length := winv_length ..
  have yl : Y'.length=d.Y.length := by rw [D.eq];simp only [Y',PWin.inv,winv_length,List.length_append];omega
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [← D.eq] at h
    rw [← h];exact winv_winv ax.inv_inv _
  have sl := congrArg List.length (flip K)
  rw [winv_length] at sl
  let p' := d.X.length-(p+(Pat d.Y d.w K).length)
  have ee : p'+(Pat Y' w' K).length=d.X.length-p := by dsimp [p'];omega
  have s' : seg (d.inv d.X) p' (p'+(Pat Y' w' K).length)=Pat Y' w' K := by
    rw [ee,flippedSeg d (by omega) (by omega),pl.spell,flip]
  have Xlen := congrArg List.length hR
  simp only [List.length_append] at Xlen
  have lz : d.inv R <+: d.inv d.X := ⟨_,by rw [hR];exact (winv_append ..).symm⟩
  have lens := congrArg List.length tr.1.1
  simp only [List.length_append] at lens
  have ivS : (d.inv S).length=S.length := winv_length ..
  have ivu : (d.inv u).length=u.length := winv_length ..
  have rl : (d.inv R).length=R.length := winv_length ..
  let N := d.X.length
  have endS : (d.inv S).length+(d.inv u).length=N-P.length := by dsimp [N];omega
  have fseg := flippedSeg d (by omega : d.near≤d.far) (fe.trans qe)
  have sh := LayLarge.short_winv d.T ax (d.raw_short hn (by omega))
  change S47.Short (ctxR d.T) 13 (d.inv _) at sh
  rw [←fseg] at sh
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  have mirror : XBlock11 d.T (d.inv d.X) (N-d.far) (N-d.near) (p'+((orr d)*Y'.length+Y'.length)+w'.length) := by
    intro b' v' oc' h1 h2 h3
    have e' := oc'.end_le
    rw [winv_length] at e'
    have fl := GapMid.occAt_winv d.T ax oc'
    simp only [PWin.inv,winv_winv ax.inv_inv,winv_length] at fl
    have vl : (winv (ctxR d.T).inv v').length = v'.length := winv_length ..
    rw [yl,wy] at h2
    apply xb _ _ fl
    · dsimp [N] at h3; omega
    · rw [vl]; dsimp [p'] at h2; omega
    · rw [vl]; dsimp [N] at h1; omega
  apply arm_testW11 d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' lz eq
    (by rw [ee,rl];omega) (far:=N-d.near) (by rw [ee];dsimp [N];omega)
    (near:=N-d.far) (by dsimp [N,p'];omega) (raw:=N-d.qq) (by dsimp [N];omega)
    (by rw [winv_length];dsimp [N];omega) sh sc' (inverse_can d.stage.property.1 odd hn can) tr'
    (by rw [endS];omega) (by rw [endS,flippedSeg d bf (by omega)];exact LayLarge.short_winv d.T ax sd) pair
  · by_cases clip : d.ev<d.b
    · by_cases mark : d.rightEnd
      · left;simp [orr,CLUnprep.outer,clip,mark]
      · right;right;refine ⟨by simp [orr,CLUnprep.outer,clip,mark],?_⟩
        intro c hc fc
        have rel : p'+w'.length=N-(p+K*d.Y.length) := by dsimp [p',N];omega
        rw [rel,flippedSeg d (by omega) (by omega)] at fc
        have back := fracPower_winv (ctxR d.T).inv fc
        simp only [PWin.inv,winv_winv ax.inv_inv] at back
        exact mark (pl.right clip _ (ax.root_inv _ hc) back)
    · right;left;dsimp only [PWin.far,PWin.b,PWin.ev,N] at *;omega
  · exact Or.inr ⟨by rw [rl];dsimp [N];omega,mirror,sF,noread⟩

theorem blk_left_one_gen (hn : 413 ≤ n) {Lc Ec : ℕ} (hLE : Lc ≤ Ec) (one : 0 < nrG d Ec) {K : ℕ} (K2 : (ol d)+2 ≤ K) :
    ∀ j₀ x, j₀+K≤9 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c≤x →
      x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(max d.pp (min Lc d.qq)-d.pp)) →
      XBlock11 d.T d.X d.near d.far (d.pp+(x-d.c)+((ol d)*d.Y.length+d.Y.length)+d.w.length) := by
  intro j₀ x hj hx lo hi
  obtain ⟨j₁,x₁,hj₁,hx₁,lo₁,hi₁,-⟩ := d.span hn (K:=0) one
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have len := length_pat d.Y d.w K
  have len0 := length_pat d.Y d.w 0
  have wy := (d.patData hn).w_le
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [yl] at len wy
  have kk : max d.pp (min Lc d.qq) ≤ max d.pp (min Ec d.qq) := by omega
  have mK := Nat.mul_le_mul_right d.V.length K2
  rw [Nat.add_mul] at mK
  have sj : d.start j₀ = x := hx.symm
  have sj₁ : d.start j₁ = x₁ := hx₁.symm
  change d.s₀+d.S₀.length+(max d.pp (min Ec d.qq)-d.pp) ≤ x₁ at lo₁
  change d.s₀+d.S₀.length ≤ x at lo
  have ord : (j₀+K)*d.V.length < j₁*d.V.length := by
    rw [Nat.add_mul]; omega
  have lt := Nat.lt_of_mul_lt_mul_right ord
  have st : d.start (j₀+((ol d)+2)) = x + (ol d)*d.V.length + 2*d.V.length := by
    rw [d.start_add, sj, Nat.add_mul]; omega
  obtain ⟨n1, e1, nf⟩ := pat_between11 d hn (i₀ := j₀+((ol d)+2)) (i₁ := j₁) (by omega) (by omega)
    (by rw [st]; dsimp only [PWin.c]; omega) (by rw [sj₁]; dsimp only [PWin.b, PWin.c] at hi₁ ⊢; omega)
  have e2 : d.pp+(d.start (j₀+((ol d)+2))-d.c) ≤ d.pp+(d.start j₁-d.c)+d.w.length := by
    rw [st, sj₁]; dsimp only [PWin.c]; omega
  apply xblock_frac11 d.T (i := d.pp+(d.start (j₀+((ol d)+2))-d.c))
  · rw [yl, st]; dsimp only [PWin.c]; omega
  · omega
  · intro c hc fc
    exact nf c hc (S47.frac_sub fc (seg_sub _ le_rfl e1))

theorem blk_right_one_gen (hn : 413 ≤ n) {Lc Ec : ℕ} (hLE : Lc ≤ Ec) (one : 0 < nlG d Lc) {K : ℕ} (K2 : (orr d)+2 ≤ K) :
    ∀ j₀ x, j₀+K≤9 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.s₀+d.S₀.length+(max d.pp (min Ec d.qq)-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL11 d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-((orr d)*d.Y.length+d.Y.length)-d.w.length) := by
  intro j₀ x hj hx lo hi
  obtain ⟨j₁,x₁,hj₁,hx₁,lo₁,hi₁,-⟩ := d.span hn (K:=0) one
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have len := length_pat d.Y d.w K
  have len0 := length_pat d.Y d.w 0
  have wy := (d.patData hn).w_le
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [yl] at len wy
  have kk : max d.pp (min Lc d.qq) ≤ max d.pp (min Ec d.qq) := by omega
  have mK := Nat.mul_le_mul_right d.V.length K2
  rw [Nat.add_mul] at mK
  have sj : d.start j₀ = x := hx.symm
  have sj₁ : d.start j₁ = x₁ := hx₁.symm
  change d.s₀+d.S₀.length+(max d.pp (min Ec d.qq)-d.pp) ≤ x at lo
  change d.s₀+d.S₀.length ≤ x₁ at lo₁
  change x+(Pat d.Y d.w K).length ≤ d.s₀+d.S₀.length+(d.qq-d.pp) at hi
  have ord : j₁*d.V.length < j₀*d.V.length := by
    omega
  have lt := Nat.lt_of_mul_lt_mul_right ord
  obtain ⟨n1, e1, nf⟩ := pat_between11 d hn (i₀ := j₁) (i₁ := j₀) lt (by omega)
    (by rw [sj₁]; dsimp only [PWin.c]; omega)
    (by rw [sj]; dsimp only [PWin.b, PWin.c]; omega)
  refine xblockL_frac11 d.T n1 ?_ ?_ nf
  · rw [sj₁, sj]; omega
  · rw [sj, yl, len]
    have := wy; have := mK
    generalize d.w.length = W at *
    generalize orr d * d.V.length = O at *
    generalize K * d.V.length = KV at *
    omega

end WinW

end BurnsideOdd.CLPROT
