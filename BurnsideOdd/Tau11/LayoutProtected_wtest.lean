import BurnsideOdd.Tau11.LayoutProtected_far

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X
open CLUnprep (pair_hit shared_span common_seg inverse_can Reads34 guard_entry_bound11 occ_segment entry_read)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin

section Gen
variable {m n k : ℕ}

def XBlock11 (T : TowerFull m n 11 0 (k : ℕ∞)) (Z : Wd m) (near far start : ℕ) : Prop :=
  ∀ b v, OccAt (ctxR T) 58 Z b v → near ≤ b → b < start → far < b+v.length → False

theorem xblock_frac11 (T : TowerFull m n 11 0 (k : ℕ∞)) {Z : Wd m} {near far start i : ℕ}
    (si : start ≤ i) (ifar : i ≤ far)
    (nf : ∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z i far)) : XBlock11 T Z near far start := by
  intro b v oc nb bs fb
  obtain ⟨c,hc,fc,-⟩ := oc.root
  exact nf c hc (occ_segment oc fc (by omega) (by omega) ifar)

def XBlockL11 (T : TowerFull m n 11 0 (k : ℕ∞)) (Z : Wd m) (near far fin : ℕ) : Prop :=
  ∀ s v, OccAt (ctxR T) 58 Z s v → s < near → fin < s+v.length → s+v.length ≤ far → False

theorem xblockL_frac11 (T : TowerFull m n 11 0 (k : ℕ∞)) {Z : Wd m} {near far fin i e : ℕ}
    (ni : near ≤ i) (ie : i ≤ e) (ef : e ≤ fin)
    (nf : ∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z i e)) : XBlockL11 T Z near far fin := by
  intro s v oc hs hf he
  obtain ⟨c,hc,fc,-⟩ := oc.root
  exact nf c hc (occ_segment oc fc (by omega) (by omega) ie)

theorem arm_testW11 {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n)
    {Z A L D tail Y w G a P u S : Wd m} {p raw near far K j : ℕ}
    (pat : PatD (ctxR T) Y w G a) (span : seg Z p (p+(Pat Y w K).length)=Pat Y w K)
    (lz : L <+: Z) (wa : A=L++D++tail)
    (room : p+(Pat Y w K).length≤L.length) (endRaw : p+(Pat Y w K).length≤far)
    (np : near≤p) (rn : raw≤near) (fz : far≤Z.length)
    (sh : S47.Short (ctxR T) 13 (seg Z near far))
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-126)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S)
    (guard : P.length+u.length ≤ raw)
    (side : S47.Short (ctxR T) 11 (seg Z (P.length+u.length) raw))
    (pair : j+1≤K) (outer : 2≤j ∨ near=raw ∨
      (1≤j ∧ ∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z near (p+w.length))))
    (inner : j+3≤K ∨ (L.length≤far ∧ XBlock11 T Z near far (p+(j*Y.length+Y.length)+w.length) ∧
      S47.Short (ctxR T) 11 D ∧ ¬ Reads34 (ctxR T) (L++D) tail)) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have la : L <+: A := ⟨D++tail,by rw [wa,List.append_assoc]⟩
  obtain ⟨pz,pa⟩ := shared_span lz la room span
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  obtain ⟨W,hW,b,v,oc,bl,eh⟩ := pair_hit T spec odd hn pat pair pz pa scan can turn (by rw [ts];omega)
  rw [ts,Nat.succ_mul] at bl
  rw [ts] at eh
  obtain ⟨lw,pre⟩ : L <+: W ∧ Z.take p ++ Pat Y w K <+: W := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl|rfl
    · exact ⟨lz,pz⟩
    · exact ⟨la,pa⟩
  obtain ⟨rest,word⟩ := pre
  have lim := length_pat Y w K
  have innerStart := Nat.mul_le_mul_right Y.length pair
  rw [Nat.succ_mul] at innerStart
  have wy := pat.w_le
  have wl := pat.t_le
  have yp := pat.ypos
  have common {i e : ℕ} (le : e≤L.length) := common_seg lz lw (b:=i) le
  have shortSeg {i e : ℕ} (l : near≤ i) (h : e≤far) (ll : e≤L.length) :
      S47.Short (ctxR T) 13 (seg W i e) := common ll ▸ sh.infix (seg_sub _ l h)
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have contained (hs : near≤b) (hf : b+v.length≤far) (hl : b+v.length≤L.length) : False := by
    have ss := shortSeg hs hf hl
    rw [L718.seg_eq_win,Nat.add_sub_cancel_left,oc.win] at ss
    have := ss c hc v (List.infix_refl _) fc
    omega
  have earlyEnd (bef : b≤p) : b+v.length < p+Y.length+(ctxR T).τ*a.length := by
    have h := Loc4.occ_leftK ax pat (by omega : 1≤K) word.symm oc (by rwa [ts])
    rwa [ts] at h
  by_cases early : b<near
  · have stop := earlyEnd (by omega)
    have few := Nat.le_mul_of_pos_left Y.length (show 0<K by omega)
    rcases outer with two|anch|⟨one,unmarked⟩
    · have := Nat.mul_le_mul_right Y.length two
      omega
    · have endp : b+v.length ≤ p+(Pat Y w K).length := by omega
      have emin : P.length+u.length < L.length := by omega
      have ⟨S',ocW⟩ : ∃ S', (ctxR T).LongOcc 58 W P u S' := by
        obtain ⟨r,rr⟩ := lz
        obtain ⟨t,tt⟩ := lw
        have o := turn.1
        rw [←rr] at o
        rw [←tt];exact L519.longOcc_common_prefix o emin
      have g : OccAt (ctxR T) 58 W P.length u := ⟨P,S',ocW,rfl⟩
      by_cases bf : b < P.length
      · have := oc.lt_end ax (by change 12≤58;decide) g bf; omega
      by_cases same : b=P.length
      · subst b;have eq := oc.unique g;rw [eq] at eh;omega
      let e := p+(Pat Y w K).length
      have wshort : S47.Short (ctxR T) (11+13) (seg W (P.length+u.length) e) := by
        rw [←common room,←GapMid.seg_append Z guard (by omega) (by omega)]
        exact side.append (sh.infix (seg_sub _ anch.le endRaw))
      rw [L718.seg_eq_win] at wshort
      have := guard_entry_bound11 T ax g oc (by omega) hc fc wshort endp (room.trans lw.length_le)
      omega
    · have := Nat.le_mul_of_pos_left Y.length one
      apply unmarked c hc
      rw [common (by omega)]
      exact occ_segment oc fc (by omega) (by omega) (by omega)
  rcases inner with two|⟨lcut,block,loss,noRead⟩
  · by_cases endp : b+v.length≤p+(Pat Y w K).length
    · exact contained (by omega) (by omega) (by omega)
    by_cases bp : b≤p
    · have := earlyEnd bp
      have := Nat.le_mul_of_pos_left Y.length (show 0<K by omega)
      omega
    have h := Inert.occ_rightK ax pat word.symm oc (by rw [ts];omega) (by rw [ts];omega)
    rw [ts] at h
    have mult := Nat.mul_le_mul_right Y.length two
    rw [Nat.add_mul] at mult
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with heq|heq <;> rw [heq] at oc
    · by_cases stop : b+v.length≤far
      · have drop := sh.infix (seg_sub Z (by omega : near≤b) stop)
        rw [L718.seg_eq_win,Nat.add_sub_cancel_left,oc.win] at drop
        have := drop c hc v (List.infix_refl _) fc;omega
      exact block b v oc (by omega) (by omega) (by omega)
    · apply noRead
      apply entry_read wa oc (by rw [List.length_append];omega)
      have shL := shortSeg (i:=b) (by omega) lcut le_rfl
      rw [heq] at shL
      have ds : seg A L.length (L++D).length=D := by
        simpa only [List.length_append] using (GapMid.seg_eq wa)
      rw [←GapMid.seg_append A (by omega : b≤L.length) (by simp : L.length≤(L++D).length)
        (by rw [wa];simp),ds]
      exact shL.append loss

end Gen

section WinW
variable {m n r : ℕ} (d : PWin m n r)

theorem pat_between11 (hn : 413 ≤ n) {i₀ i₁ : ℕ} (lt : i₀ < i₁) (hMid : i₁ ≤ 9)
    (lo : d.c ≤ d.start i₀) (hi : d.start i₁ + d.w.length ≤ d.b) :
    d.near ≤ d.pp+(d.start i₀-d.c) ∧ d.pp+(d.start i₁-d.c)+d.w.length ≤ d.far ∧
      ∀ c ∈ (ctxR d.T).Root, ¬ FracPower c (seg d.X (d.pp+(d.start i₀-d.c)) (d.pp+(d.start i₁-d.c)+d.w.length)) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have st := d.start_add i₀ (i₁-i₀)
  rw [Nat.add_sub_cancel' lt.le] at st
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have len := length_pat d.Y d.w (i₁-i₀)
  rw [yl] at len
  have pl := d.grid_place hn (j:=i₀) (K:=i₁-i₀) (by omega) lo (by omega)
  have e : d.pp+(d.start i₀-d.c)+(Pat d.Y d.w (i₁-i₀)).length = d.pp+(d.start i₁-d.c)+d.w.length := by
    omega
  refine ⟨pl.near_le, e ▸ pl.le_far, fun c hc fc => ?_⟩
  rw [←e, pl.spell] at fc
  exact CLPREP.Sp11.not_fraction ax (d.patData hn) (by omega) hc fc

theorem left_testW11 (odd : n%2=1) (hn : 413≤n) {A D tail : Wd m}
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=d.l₀++D++tail)
    {K : ℕ} (pair : (ol d)+1≤K) (lcut : d.l₀.length ≤ d.far)
    (blk : ∀ j₀ x, j₀+K≤9 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c≤x →
      x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(d.k₁-d.pp)) →
      XBlock11 d.T d.X d.near d.far (d.pp+(x-d.c)+((ol d)*d.Y.length+d.Y.length)+d.w.length))
    (sD : S47.Short (ctxR d.T) 11 D) (noread : ¬ Reads34 (ctxR d.T) (d.l₀++D) tail) :
    d.nl ≤ K := by
  classical
  by_contra! many
  obtain ⟨j₀,x,hj,hx,lo,hi,sp⟩ := d.span hn many
  have xb := blk j₀ x hj hx lo hi
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len := length_pat d.Y d.w K
  change x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(max d.pp (min d.l₀.length d.qq)-d.pp)) at hi
  change d.s₀+d.S₀.length≤x at lo
  have pl := d.place hn hj hx lo (by dsimp only [PWin.b,PWin.c];omega) sp
  have room : d.pp+(x-d.c)+(Pat d.Y d.w K).length≤d.l₀.length := by
    dsimp only [PWin.c];omega
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo' := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by omega : 1≤K) (ppf.trans lo') (le_min (by omega) room)
  have lz : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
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

theorem right_testW11 (odd : n%2=1) (hn : 413≤n) {B F tail : Wd m}
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv d.r₀++F++tail)
    {K : ℕ} (pair : (orr d)+1≤K) (rcut : d.near ≤ d.l₀.length+d.mid.length)
    (blk : ∀ j₀ x, j₀+K≤9 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c+(d.k₂-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL11 d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-((orr d)*d.Y.length+d.Y.length)-d.w.length))
    (sF : S47.Short (ctxR d.T) 11 F) (noread : ¬ Reads34 (ctxR d.T) (d.inv d.r₀++F) tail) :
    d.nr ≤ K := by
  classical
  by_contra! many
  obtain ⟨j₀,x,hj,hx,lo,hi,sp⟩ := d.span hn many
  have xb := blk j₀ x hj hx lo hi
  have pq := d.stretch.1.2.2.1
  have wl0 := (d.patData hn).t_le
  rw [ctxR_τ] at wl0
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len0 := length_pat d.Y d.w K
  change d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp) ≤ x at lo
  have pl := d.place hn hj hx (by omega) hi sp
  change x+(Pat d.Y d.w K).length ≤ d.c+(d.qq-d.pp) at hi
  have room : d.l₀.length+d.mid.length ≤ d.pp+(x-d.c) := by omega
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
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.right_guard hn (by omega : 1≤K) (max_le (by omega) room) (en.trans fe) pl.spell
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

theorem k12P : d.k₁ ≤ d.k₂ := by
  simp only [PWin.k₁, PWin.k₂, WinLow.cut2]; exact le_max_left _ _

theorem blk_left_one11 (hn : 413 ≤ n) (one : 0 < d.nr) {K : ℕ} (K2 : (ol d)+2 ≤ K) :
    ∀ j₀ x, j₀+K≤9 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c≤x →
      x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(d.k₁-d.pp)) →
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
  have kk := k12P d
  have mK := Nat.mul_le_mul_right d.V.length K2
  rw [Nat.add_mul] at mK
  have sj : d.start j₀ = x := hx.symm
  have sj₁ : d.start j₁ = x₁ := hx₁.symm
  change d.s₀+d.S₀.length+(d.k₂-d.pp) ≤ x₁ at lo₁
  change d.s₀+d.S₀.length ≤ x at lo
  have ord : (j₀+K)*d.V.length < j₁*d.V.length := by
    rw [Nat.add_mul]; omega
  have lt := Nat.lt_of_mul_lt_mul_right ord
  have st : d.start (j₀+((ol d)+2)) = x + (ol d)*d.V.length + 2*d.V.length := by
    rw [d.start_add, sj, Nat.add_mul]; omega
  obtain ⟨n1, e1, nf⟩ := pat_between11 d hn (i₀ := j₀+((ol d)+2)) (i₁ := j₁) (by omega) (by omega)
    (by rw [st]; dsimp only [PWin.c]; omega) (by rw [sj₁]; dsimp only [PWin.b, PWin.c]; omega)
  have e2 : d.pp+(d.start (j₀+((ol d)+2))-d.c) ≤ d.pp+(d.start j₁-d.c)+d.w.length := by
    rw [st, sj₁]; dsimp only [PWin.c]; omega
  apply xblock_frac11 d.T (i := d.pp+(d.start (j₀+((ol d)+2))-d.c))
  · rw [yl, st]; dsimp only [PWin.c]; omega
  · omega
  · intro c hc fc
    exact nf c hc (S47.frac_sub fc (seg_sub _ le_rfl e1))

theorem blk_right_one11 (hn : 413 ≤ n) (one : 0 < d.nl) {K : ℕ} (K2 : (orr d)+2 ≤ K) :
    ∀ j₀ x, j₀+K≤9 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c+(d.k₂-d.pp)≤x →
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
  have kk := k12P d
  have mK := Nat.mul_le_mul_right d.V.length K2
  rw [Nat.add_mul] at mK
  have sj : d.start j₀ = x := hx.symm
  have sj₁ : d.start j₁ = x₁ := hx₁.symm
  change d.s₀+d.S₀.length+(d.k₂-d.pp) ≤ x at lo
  change d.s₀+d.S₀.length ≤ x₁ at lo₁
  change x+(Pat d.Y d.w K).length ≤ d.s₀+d.S₀.length+(d.qq-d.pp) at hi
  have ord : j₁*d.V.length < j₀*d.V.length := by
    have : d.k₁ = WinLow.cut1 d.l₀ d.pp d.qq := rfl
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
