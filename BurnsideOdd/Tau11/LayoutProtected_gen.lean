import BurnsideOdd.Tau11.LayoutProtected_far

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X
open CLUnprep (arm_test inverse_can Reads34 guard_entry_bound11 occ_segment)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin

section Gen
variable {m n r : ℕ}

noncomputable abbrev nlG (d : PWin m n r) (Lc : ℕ) : ℕ :=
  d.count d.c (d.s₀ + (d.S₀.length + (max d.pp (min Lc d.qq) - d.pp)))
noncomputable abbrev nrG (d : PWin m n r) (Ec : ℕ) : ℕ :=
  d.count (d.s₀ + d.S₀.length + (max d.pp (min Ec d.qq) - d.pp)) d.b

theorem left_place_gen (d : PWin m n r) (hn : 413≤n) {Lc K : ℕ} (many : K < nlG d Lc) :
    ∃ p, PWin.Placement d K p ∧ p+(Pat d.Y d.w K).length ≤ Lc := by
  obtain ⟨j,x,hj,eq,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len := length_pat d.Y d.w K
  change x+(Pat d.Y d.w K).length ≤ d.s₀+(d.S₀.length+(max d.pp (min Lc d.qq)-d.pp)) at hi
  change d.s₀+d.S₀.length ≤ x at lo
  exact ⟨_, d.place hn hj eq lo (by dsimp only [PWin.b, PWin.c]; omega) sp, by dsimp only [PWin.c]; omega⟩

theorem right_place_gen (d : PWin m n r) (hn : 413≤n) {Ec K : ℕ} (hE : Ec ≤ d.qq) (many : K < nrG d Ec) :
    ∃ p, PWin.Placement d K p ∧ Ec ≤ p := by
  obtain ⟨j,x,hj,eq,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  change d.s₀+d.S₀.length+(max d.pp (min Ec d.qq)-d.pp) ≤ x at lo
  change x+(Pat d.Y d.w K).length ≤ d.s₀+d.S₀.length+(d.qq-d.pp) at hi
  exact ⟨_, d.place hn hj eq (by dsimp only [PWin.c]; omega) hi sp, by dsimp only [PWin.c]; omega⟩

theorem left_guard_gen (d : PWin m n r) (hn : 413 ≤ n) (live : d.pp < d.l₀.length) (pos : d.pp < d.qq) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ P.length+u.length ≤ d.pp ∧
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 live pos
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have qe := d.stretch.1.2.2.2.1
  have pq := d.stretch.1.2.2.1
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  exact ⟨P,u,S,tr,by omega,old ▸ FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)⟩

theorem right_guard_gen (d : PWin m n r) {K p : ℕ} (hn : 413 ≤ n) (one : 1 ≤ K)
    (strictO : d.l₀.length+d.mid.length < d.qq) (lo : d.pp ≤ p)
    (hi : p+(Pat d.Y d.w K).length ≤ d.qq) (sp : seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ d.qq ≤ P.length ∧
      S47.Short (ctxR d.T) 11 (seg d.X d.qq P.length) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  have len := length_pat d.Y d.w K
  rcases d.valid.2.2.2.1.2.2.1 with ⟨P,u,S,tr,side,hpos⟩|empty|early
  · have bf : d.pp < P.length := by
      rcases hpos with h|⟨_,_,c,hc,fc⟩
      · omega
      · by_contra! bad
        apply CLPREP.Sp11.not_fraction ax (d.patData hn) one hc
        rw [← sp]
        exact S47.frac_sub fc (seg_sub _ (by omega) hi)
    obtain ⟨after,sd⟩ := side bf
    exact ⟨P,u,S,tr,after,FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sd⟩
  all_goals omega

theorem right_escape_gen (d : PWin m n r) (hn : 413≤n) (anch : ¬ d.ev<d.b) {K p : ℕ} (one : 1 ≤ K)
    {Lc : ℕ} (pl : PWin.Placement d K p) (room : p+(Pat d.Y d.w K).length ≤ Lc) (hLq : Lc < d.qq)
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

theorem left_test_gen (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {L A D tail : Wd m} {Ec : ℕ}
    (lz' : L <+: d.X) (hl0 : d.pp < d.l₀.length)
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=L++D++tail)
    {K : ℕ} (pair : (ol d)+1≤K)
    (inner : (ol d)+3≤K ∨ (((1<nrG d Ec ∧ L.length ≤ Ec ∧ Ec ≤ d.qq) ∨
        (¬ d.ev<d.b ∧ d.l₀.length+d.mid.length < d.qq ∧ L.length < d.qq)) ∧ S47.Short (ctxR d.T) 11 D ∧
      ¬ Reads34 (ctxR d.T) (L++D) tail)) :
    nlG d L.length ≤ K := by
  classical
  by_contra! many
  obtain ⟨p,pl,room⟩ := left_place_gen d hn many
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
      exact right_escape_gen d hn anch (by omega) pl room hLq strict oc hb hbl hfar

theorem right_test_gen (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {R U B F tail : Wd m} {Lc Ec : ℕ}
    (hR : d.X = U ++ R) (hEc : Ec + R.length = d.X.length) (hE : Ec ≤ d.qq) (strictO : d.l₀.length+d.mid.length < d.qq)
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv R++F++tail)
    {K : ℕ} (pair : (orr d)+1≤K)
    (inner : (orr d)+3≤K ∨ (((1<nlG d Lc ∧ Lc ≤ Ec) ∨ (¬ d.c<d.q ∧ d.pp < d.l₀.length ∧ d.pp < Ec)) ∧
      S47.Short (ctxR d.T) 11 F ∧ ¬ Reads34 (ctxR d.T) (d.inv R++F) tail)) :
    nrG d Ec ≤ K := by
  classical
  by_contra! many
  obtain ⟨p,pl,room⟩ := right_place_gen d hn hE many
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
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
  apply arm_test d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' lz eq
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
    · right;left;dsimp [far,b,N] at *;omega
  · rcases inner with h|⟨two,fs,noread⟩
    · exact Or.inl h
    have live : d.near < Ec := by
      rcases two with ⟨h,hle⟩|⟨anch,lv,lv2⟩
      · obtain ⟨t,other,otherL⟩ := left_place_gen d hn h
        have := other.near_le; have := length_pat d.Y d.w 1; have := D.ypos; omega
      · dsimp only [PWin.near] at *; omega
    have cut : Ec=N-R.length := by dsimp [N];omega
    have wl0 := length_pat d.Y d.w 0
    have wp : 0 < d.w.length := by have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
    right;refine ⟨by rw [rl];dsimp [N];omega,?_,fs,noread⟩
    rcases two with ⟨two,hle⟩|⟨anch,lv,lv2⟩
    swap
    · right
      intro b' v' oc' hb' hbl' hfar'
      obtain ⟨P',S',lo',hP'⟩ := oc'
      have lo2 := longOcc_winv ax lo'
      rw [winv_winv ax.inv_inv] at lo2
      have sz := congrArg List.length lo'.1
      simp only [List.length_append,winv_length] at sz
      have oX : OccAt (ctxR d.T) 58 d.X (winv (ctxR d.T).inv S').length (winv (ctxR d.T).inv v') :=
        ⟨_,_,lo2,rfl⟩
      have nearpp : d.near = d.pp := by dsimp [near]; omega
      rw [winv_length] at oX
      refine left_escape d hn anch (by omega) (by omega) oX (by omega) (by rw [winv_length]; omega)
        (by rw [winv_length]; omega)
    left
    obtain ⟨t,other,otherL⟩ := left_place_gen d hn two
    have oldlo := other.near_le
    intro c hc fc
    have e : (d.inv R).length=N-Ec := by dsimp [N];omega
    rw [e,flippedSeg d (by omega) (by omega)] at fc
    have back := fracPower_winv (ctxR d.T).inv fc
    simp only [PWin.inv,winv_winv ax.inv_inv] at back
    apply CLPREP.Sp11.not_fraction ax D le_rfl (ax.root_inv _ hc)
    rw [←other.spell]
    exact S47.frac_sub back (seg_sub _ oldlo (by omega))

end Gen

end BurnsideOdd.CLPROT
