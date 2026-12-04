import BurnsideOdd.Sp12WTest

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12W

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P

variable {m n k r : ℕ}

def XBlockL (T : TowerFull m n 12 0 (k : ℕ∞)) (Z : Wd m) (near far fin : ℕ) : Prop :=
  ∀ s v, OccAt (ctxR T) 63 Z s v → s < near → fin < s+v.length → s+v.length ≤ far → False

theorem xblockL_frac (T : TowerFull m n 12 0 (k : ℕ∞)) {Z : Wd m} {near far fin i e : ℕ}
    (ni : near ≤ i) (ie : i ≤ e) (ef : e ≤ fin)
    (nf : ∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z i e)) : XBlockL T Z near far fin := by
  intro s v oc hs hf he
  obtain ⟨c,hc,fc,-⟩ := oc.root
  exact nf c hc (occ_segment oc fc (by omega) (by omega) ie)

theorem xblockL_guard (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n) {Z u' : Wd m}
    {near far fin g : ℕ} (guard : OccAt (ctxR T) 63 Z g u') (ge : g+u'.length ≤ near)
    (nfin : near ≤ fin) (side : S47.Short (ctxR T) 12 (seg Z (g+u'.length) near))
    (sh : S47.Short (ctxR T) 14 (seg Z near far)) : XBlockL T Z near far fin := by
  intro s v oc hs hf he
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have ez := oc.end_le
  by_cases sg : s < g
  · have := oc.lt_end ax (by change 13≤63;decide) guard sg
    omega
  by_cases same : s = g
  · subst same
    have := oc.unique guard
    subst this
    omega
  have gs : g < s := by omega
  have wshort : S47.Short (ctxR T) (12+14) (seg Z (g+u'.length) (s+v.length)) := by
    rw [←GapMid.seg_append Z ge (by omega) ez]
    exact side.append (sh.infix (seg_sub _ le_rfl he))
  rw [L718.seg_eq_win] at wshort
  have := guard_entry_bound T ax guard oc gs hc fc wshort le_rfl ez
  omega

namespace Win

variable (d : Sp12P.Window m n r)

theorem pat_between (hn : 449 ≤ n) {i₀ i₁ : ℕ} (lt : i₀ < i₁) (hMid : i₁ ≤ 10)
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
  exact not_fraction ax (d.patData hn) (by omega) hc fc

theorem b_le_s₃ : d.b ≤ d.s₃ := by
  obtain ⟨hs,he,pq,qe,sp,_⟩ := d.stretch.1
  have len := GapMid.length_seg d.C hs he
  rw [sp,List.length_append,List.length_append,GapMid.length_seg _ pq qe] at len
  dsimp only [Sp12P.Window.b,Sp12P.Window.c];omega

theorem left_guardV (hn : 449 ≤ n)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ P.length+u.length ≤ d.pp ∧
      S47.Short (ctxR d.T) 12 (seg d.X (P.length+u.length) d.pp) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨h1,h2⟩ := Sp12Q.mid_in_raw d vis
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 (by omega) (by omega)
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  exact ⟨P,u,S,tr,by omega,old ▸ FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)⟩

theorem left_testW (odd : n%2=1) (hn : 449≤n) {A D tail : Wd m}
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=d.l₀++D++tail)
    {K : ℕ} (pair : d.ol+1≤K) (lcut : d.l₀.length ≤ d.far)
    (blk : ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c≤x →
      x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(d.k₁-d.pp)) →
      XBlock d.T d.X d.near d.far (d.pp+(x-d.c)+(d.ol*d.Y.length+d.Y.length)+d.w.length))
    (sD : S47.Short (ctxR d.T) 12 D) (noread : ¬ ReadsInto (ctxR d.T) (d.l₀++D) tail) :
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
  have pl := d.place hn hj hx lo (by dsimp only [Sp12P.Window.b,Sp12P.Window.c];omega) sp
  have room : d.pp+(x-d.c)+(Pat d.Y d.w K).length≤d.l₀.length := by
    dsimp only [Sp12P.Window.c];omega
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo' := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by omega : 1≤K) (ppf.trans lo') (le_min (by omega) room)
  have lz : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  apply arm_testW d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz eq room en lo' ppf (fe.trans qe)
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd pair
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [Sp12P.Window.ol,Sp12P.Window.outer,Sp12U.Window.outer,clip,mark]
      · right;right
        exact ⟨by simp [Sp12P.Window.ol,Sp12P.Window.outer,Sp12U.Window.outer,clip,mark],
          fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp only [Sp12P.Window.near];omega
  · exact Or.inr ⟨lcut,xb,sD,noread⟩

theorem right_testW (odd : n%2=1) (hn : 449≤n) {B F tail : Wd m}
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv d.r₀++F++tail)
    {K : ℕ} (pair : d.orr+1≤K) (rcut : d.near ≤ d.l₀.length+d.mid.length)
    (blk : ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c+(d.k₂-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-(d.orr*d.Y.length+d.Y.length)-d.w.length))
    (sF : S47.Short (ctxR d.T) 12 F) (noread : ¬ ReadsInto (ctxR d.T) (d.inv d.r₀++F) tail) :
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
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) sc
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.right_guard hn (by omega : 1≤K) (max_le (by omega) room) (en.trans fe) pl.spell
  have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have wy : w'.length=d.w.length := winv_length ..
  have yl : Y'.length=d.Y.length := by rw [D.eq];simp only [Y',Sp12P.Window.inv,winv_length,List.length_append];omega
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
  have mirror : XBlock d.T (d.inv d.X) (N-d.far) (N-d.near) (p'+(d.orr*Y'.length+Y'.length)+w'.length) := by
    intro b' v' oc' h1 h2 h3
    have e' := oc'.end_le
    rw [winv_length] at e'
    have fl := GapMid.occAt_winv d.T ax oc'
    simp only [Sp12P.Window.inv,winv_winv ax.inv_inv,winv_length] at fl
    have vl : (winv (ctxR d.T).inv v').length = v'.length := winv_length ..
    rw [yl,wy] at h2
    apply xb _ _ fl
    · dsimp [N] at h3; omega
    · rw [vl]; dsimp [p'] at h2; omega
    · rw [vl]; dsimp [N] at h1; omega
  apply arm_testW d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' lz eq
    (by rw [ee,rl];omega) (far:=N-d.near) (by rw [ee];dsimp [N];omega)
    (near:=N-d.far) (by dsimp [N,p'];omega) (raw:=N-d.qq) (by dsimp [N];omega)
    (by rw [winv_length];dsimp [N];omega) sh sc' (inverse_can d.stage.property.1 odd hn can) tr'
    (by rw [endS];omega) (by rw [endS,d.flipped_seg bf (by omega)];exact LayLarge.short_winv d.T ax sd) pair
  · by_cases clip : d.ev<d.b
    · by_cases mark : d.rightEnd
      · left;simp [Sp12P.Window.orr,Sp12P.Window.outer,Sp12U.Window.outer,clip,mark]
      · right;right;refine ⟨by simp [Sp12P.Window.orr,Sp12P.Window.outer,Sp12U.Window.outer,clip,mark],?_⟩
        intro c hc fc
        have rel : p'+w'.length=N-(p+K*d.Y.length) := by dsimp [p',N];omega
        rw [rel,d.flipped_seg (by omega) (by omega)] at fc
        have back := fracPower_winv (ctxR d.T).inv fc
        simp only [Sp12P.Window.inv,winv_winv ax.inv_inv] at back
        exact mark (pl.right clip _ (ax.root_inv _ hc) back)
    · right;left;dsimp only [Sp12P.Window.far,Sp12P.Window.b,Sp12P.Window.ev,N] at *;omega
  · exact Or.inr ⟨by rw [rl];dsimp [N];omega,mirror,sF,noread⟩

end Win

end BurnsideOdd.Sp12W
