import BurnsideOdd.Tau11.LayoutJoint_seam
import BurnsideOdd.Tau11.LayoutProtected_tests

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X
open CLUnprep (inverse_can guard_entry_bound11 occ_segment pair_hit shared_span common_seg)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLPROT (ol orr flippedSeg left_escape right_escape)

section Test
variable {α : Type*}

theorem arm_test_reader {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n)
    {Z A L tail Y w G a P u S : Wd m} {p raw near far K j : ℕ}
    (pat : PatD (ctxR T) Y w G a) (span : seg Z p (p+(Pat Y w K).length)=Pat Y w K)
    (lz : L <+: Z) (wa : A=L++[]++tail)
    (room : p+(Pat Y w K).length≤L.length) (endRaw : p+(Pat Y w K).length≤far)
    (np : near≤p) (rn : raw≤near) (fz : far≤Z.length)
    (sh : S47.Short (ctxR T) 13 (seg Z near far))
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-126)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S)
    (guard : P.length+u.length ≤ raw)
    (side : S47.Short (ctxR T) 11 (seg Z (P.length+u.length) raw))
    (pair : j+1≤K) (outer : 2≤j ∨ near=raw ∨
      (1≤j ∧ ∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z near (p+w.length))))
    (inner : j+3≤K ∨ (L.length≤far ∧ ((∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z L.length far)) ∨
        (∀ b v, OccAt (ctxR T) 58 Z b v → near≤b → b≤L.length → far<b+v.length → False)) ∧
      ¬ CLJOINT.Reader (ctxR T) A L)) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have la : L <+: A := ⟨[]++tail,by rw [wa,List.append_assoc]⟩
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
  rcases inner with two|⟨lcut,block,noRead⟩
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
      rcases block with block|escape
      · exact block c hc (occ_segment oc fc (by omega) (by omega) lcut)
      · exact escape b v oc (by omega) (by omega) (by omega)
    · apply noRead
      have shL := shortSeg (i:=b) (by omega) lcut le_rfl
      rw [heq] at shL
      exact ⟨c,hc,b,b+v.length,by omega,oc.end_le,
        occ_segment oc fc le_rfl le_rfl (by omega),by omega,shL⟩

end Test

section Tests
variable {m n r : ℕ}

theorem flippedSeg (d : PWin m n r) {i e : ℕ} (ord : i≤e) (stop : e≤d.X.length) :
    seg (d.inv d.X) (d.X.length-e) (d.X.length-i)=d.inv (seg d.X i e) := by
  rw [LayLarge.seg_winv _ _ (by omega) (by omega),
    show d.X.length-(d.X.length-i)=i by omega,show d.X.length-(d.X.length-e)=e by omega]

theorem right_test_reader (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {B tail : Wd m}
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv d.r₀++[]++tail)
    {K : ℕ} (pair : (orr d)+1≤K)
    (inner : (orr d)+3≤K ∨ ((1<d.nl ∨ (¬ d.c<d.q ∧ 0<d.nl)) ∧ ¬ CLJOINT.Reader (ctxR d.T) (d.inv B) (d.inv d.r₀))) :
    d.nr ≤ K := by
  classical
  by_contra! many
  obtain ⟨p,pl,room⟩ := d.right_place hn many
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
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
  apply arm_test_reader d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' lz eq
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
  · rcases inner with h|⟨two,noread⟩
    · exact Or.inl h
    have one : 0 < d.nl := by rcases two with h|h <;> omega
    obtain ⟨t,other,otherL⟩ := d.left_place hn (K:=0) one
    have oldlo := other.near_le
    have cut : d.l₀.length+d.mid.length=N-d.r₀.length := by dsimp [N];omega
    have wl0 := length_pat d.Y d.w 0
    have wp : 0 < d.w.length := by have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
    right;refine ⟨by rw [rl];dsimp [N];omega,?_,noread⟩
    rcases two with two|⟨anch,_⟩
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
    obtain ⟨t,other,otherL⟩ := d.left_place hn two
    have oldlo := other.near_le
    intro c hc fc
    have e : (d.inv d.r₀).length=N-(d.l₀.length+d.mid.length) := by dsimp [N];omega
    rw [e,flippedSeg d (by omega) (by omega)] at fc
    have back := fracPower_winv (ctxR d.T).inv fc
    simp only [PWin.inv,winv_winv ax.inv_inv] at back
    apply CLPREP.Sp11.not_fraction ax D le_rfl (ax.root_inv _ hc)
    rw [←other.spell]
    exact S47.frac_sub back (seg_sub _ oldlo (by omega))

end Tests

end BurnsideOdd.CLK7
