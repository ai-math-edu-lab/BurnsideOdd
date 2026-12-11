import BurnsideOdd.Tau11.LayoutOneCore_clipL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLONE

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E S47h
open CLUnprep (arm_test inverse_can Reads34 guard_entry_bound11 occ_segment)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLPROT (ol orr XBlock11 XBlockL11 arm_testW11 arm_testW11 xblock_frac11 xblockL_frac11 pat_between11 zf flippedSeg)

section Win
variable {m n r : ℕ}

theorem right_testW_at (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {B F tail : Wd m}
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv d.r₀++F++tail)
    {K p : ℕ} (pl : PWin.Placement d K p) (room : d.l₀.length+d.mid.length ≤ p)
    (pair : (orr d)+1≤K) (rcut : d.near ≤ d.l₀.length+d.mid.length)
    (xb : XBlockL11 d.T d.X d.near d.far
        (p+(Pat d.Y d.w K).length-((orr d)*d.Y.length+d.Y.length)-d.w.length))
    (sF : S47.Short (ctxR d.T) 11 F) (noread : ¬ Reads34 (ctxR d.T) (d.inv d.r₀++F) tail) :
    False := by
  classical
  have pq := d.stretch.1.2.2.1
  have wl0 := (d.patData hn).t_le
  rw [ctxR_τ] at wl0
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len0 := length_pat d.Y d.w K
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

theorem xblockL_guard (d : PWin m n r) (hn : 413≤n) (anch : ¬ d.c<d.q) {P u S E₂ : Wd m}
    (tr : Turned d.T (tieCR d.T) d.X P u S) (side : (ctxR d.T).Side E₂)
    (eqS : S = E₂ ++ d.X.drop d.pp) (live : d.near < d.far) {fin : ℕ} (hfin : d.pp ≤ fin) :
    XBlockL11 d.T d.X d.near d.far fin := by
  intro b v oc hb' hfin' hf
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have nearpp : d.near = d.pp := by dsimp [near]; omega
  have hb : b < d.pp := by omega
  have he : d.pp < b+v.length := by omega
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have h := congrArg List.length tr.1.1
  rw [eqS] at h
  simp only [List.length_append,List.length_drop] at h
  have stop : P.length+u.length+E₂.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=E₂ := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eqS] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  have sd : S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) :=
    old ▸ FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨E₂,side,List.infix_refl _⟩)
  have g : OccAt (ctxR d.T) 58 d.X P.length u := ⟨P,S,tr.1,rfl⟩
  have ee := oc.end_le
  obtain ⟨c,hc,fc,big⟩ := oc.root
  by_cases bf : b < P.length
  · have := oc.lt_end ax (by change 12≤58;decide) g bf; omega
  by_cases same : b=P.length
  · subst b; have e := oc.unique g; rw [e] at he; omega
  have band := d.raw_short hn live
  rw [nearpp] at band
  have ws : S47.Short (ctxR d.T) (11+13) (seg d.X (P.length+u.length) (b+v.length)) := by
    rw [←GapMid.seg_append d.X (by omega : P.length+u.length ≤ d.pp) he.le ee]
    exact sd.append (band.infix (seg_sub _ le_rfl hf))
  rw [L718.seg_eq_win] at ws
  have := guard_entry_bound11 d.T ax g oc (by omega) hc fc ws le_rfl ee
  omega

theorem xblockL_marks (d : PWin m n r) (hn : 413 ≤ n) {i₀ i₁ : ℕ} (lt : i₀ < i₁) (hBase : i₁ ≤ 9)
    (lo : d.c ≤ d.start i₀) (hi : d.start i₁ + d.w.length ≤ d.b)
    {fin : ℕ} (hfin : d.pp + (d.start i₁ - d.c) + d.w.length ≤ fin) :
    XBlockL11 d.T d.X d.near d.far fin := by
  obtain ⟨n1, e1, nf⟩ := pat_between11 d hn lt hBase lo hi
  have mono : d.start i₀ ≤ d.start i₁ := by
    simp only [PWin.start]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt.le) _
  exact xblockL_frac11 d.T n1 (by omega) hfin nf

end Win

section Cuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

open CLPREP (cntR c4 ArmR ClipR Slot)

theorem clipR_of (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (oc : OneCond w g W₁ W₂ W₃ W₄)
    (clip : ClipR w g W₁ W₂ W₃ W₄) (rd : CLPROT.RightRead11 w g)
    (case : w.q < g.s₀ ∨ g.raw < w.q) :
    cntR w g W₁ W₂ W₃ W₄ ≤ 3 ∧ (cntR w g W₁ W₂ W₃ W₄ = 3 → CLPREP.REx w g W₁ W₂ W₃ W₄) := by
  have tg : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hlen : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  obtain ⟨B₀, F, tail, cB, hB₀, sF, nrd⟩ := rd
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have wp := CLPROT.wpos floor w
  have or2 : orr (CLPROT.pw w g tg) ≤ 2 := by
    unfold orr CLUnprep.outer; split_ifs <;> omega
  have hp := per_pos w g oc
  have rcut : (CLPROT.pw w g tg).near ≤ (CLPROT.pw w g tg).l₀.length + (CLPROT.pw w g tg).mid.length :=
    mf_of_per w g tg hlen hp
  have ec : (CLPROT.pw w g tg).c = g.s₀ + g.sL.length := rfl
  have epp : (CLPROT.pw w g tg).pp = g.pp := rfl
  have eqq : (CLPROT.pw w g tg).qq = g.qq := rfl
  have eq0 : (CLPROT.pw w g tg).q = w.q := rfl
  have ewl : (CLPROT.pw w g tg).w.length = w.mark.length := rfl
  have eYl : (CLPROT.pw w g tg).Y.length = w.V.length := List.length_rotate ..
  have eb : (CLPROT.pw w g tg).b = g.rawEnd := rfl
  have eL : (CLPROT.pw w g tg).l₀.length = g.left.length := rfl
  have eM : (CLPROT.pw w g tg).mid.length = g.middle.length := rfl
  have erE : g.rawEnd = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  have est : ∀ j, (CLPROT.pw w g tg).start j = w.q + w.kr % w.V.length + j * w.V.length := fun j => rfl
  have ec4 : c4 g W₁ W₂ W₃ W₄ = g.s₀ + g.sL.length +
      (max g.pp (min (g.left.length + W₁.length + W₂.length + W₃.length + W₄.length) g.qq) - g.pp) := rfl
  have pq : g.pp ≤ g.qq := (CLPROT.pw w g tg).stretch.1.2.2.1
  have off := Nat.mod_lt w.kr vp
  have wv := ((CLPROT.pw w g tg).patData floor).w_le
  rw [eYl, ewl] at wv
  have cl1 : c4 g W₁ W₂ W₃ W₄ < w.q + 11*w.V.length := clip.1
  have cl2 : w.q + 11*w.V.length < g.rawEnd := clip.2
  rw [ec4] at cl1
  rw [erE] at cl2
  have E_lt : g.left.length + W₁.length + W₂.length + W₃.length + W₄.length < g.qq := by omega
  have b : (CLPROT.pw w g tg).nr ≤ orr (CLPROT.pw w g tg) + 1 := by
    by_contra! many
    rw [CLPROT.nr_eq w g tg hMe] at many
    have hz : ∀ j, zf w (j+1) = zf w j + w.V.length := fun j => by
      simp only [zf, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    obtain ⟨j, hj, lo, hi⟩ : ∃ j, j + (orr (CLPROT.pw w g tg) + 1) ≤ 9 ∧
        clamp w.q (w.q + 11*w.V.length) (c4 g W₁ W₂ W₃ W₄) ≤ zf w j ∧
        zf w (j + (orr (CLPROT.pw w g tg) + 1)) + w.mark.length ≤
          clamp w.q (w.q + 11*w.V.length) g.rawEnd := by
      by_contra! hcon
      have := Sp12D.inside_card_le (K := orr (CLPROT.pw w g tg) + 1) hz
        (fun j hj ha hb => absurd hb (not_le.mpr (hcon j hj ha)))
      exact absurd this (not_le.mpr many)
    generalize hK : orr (CLPROT.pw w g tg) + 1 = K at hj lo hi
    have Kle : K ≤ 3 := by omega
    have zj : zf w j = w.q + w.kr % w.V.length + j * w.V.length := rfl
    rw [zj, ec4] at lo
    unfold clamp at lo
    clear hi
    obtain ⟨J, hJ⟩ : ∃ J, J + K = 9 := ⟨9 - K, by omega⟩
    have m1 : J * w.V.length + K * w.V.length = 9 * w.V.length := by rw [← Nat.add_mul, hJ]
    have m2 : (J - 2) * w.V.length + 2 * w.V.length = J * w.V.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have m3 : (J - 1) * w.V.length + w.V.length = J * w.V.length := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have m4 : (J - 2) * w.V.length + w.V.length = (J - 1) * w.V.length := by
      rw [← Nat.succ_mul]; congr 1; omega
    have mj : j * w.V.length ≤ J * w.V.length := Nat.mul_le_mul_right _ (by omega)
    have lo' : g.s₀ + g.sL.length + (max g.pp (min (g.left.length + W₁.length + W₂.length + W₃.length + W₄.length) g.qq) - g.pp)
        ≤ w.q + w.kr % w.V.length + J * w.V.length := by omega
    clear lo
    have lp := length_pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K
    rw [eYl, ewl] at lp
    have pl := (CLPROT.pw w g tg).grid_place floor (j := J) (K := K) (by omega)
      (by rw [ec, est]; omega) (by rw [est, lp, eb, erE]; omega)
    have room : (CLPROT.pw w g tg).l₀.length + (CLPROT.pw w g tg).mid.length ≤
        (CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start J - (CLPROT.pw w g tg).c) := by
      rw [eL, eM, epp, est, ec, hlen]; omega
    have hfin : (CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start J - (CLPROT.pw w g tg).c) +
        (Pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K).length -
        ((orr (CLPROT.pw w g tg))*(CLPROT.pw w g tg).Y.length + (CLPROT.pw w g tg).Y.length) -
        (CLPROT.pw w g tg).w.length = g.pp + (w.q + w.kr % w.V.length + J * w.V.length - (g.s₀ + g.sL.length)) := by
      rw [epp, est, ec, eYl, ewl, lp, ← Nat.succ_mul, Nat.succ_eq_add_one, hK]; omega
    have xb : XBlockL11 (CLPROT.pw w g tg).T (CLPROT.pw w g tg).X (CLPROT.pw w g tg).near
        (CLPROT.pw w g tg).far
        ((CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start J - (CLPROT.pw w g tg).c) +
          (Pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K).length -
          ((orr (CLPROT.pw w g tg))*(CLPROT.pw w g tg).Y.length + (CLPROT.pw w g tg).Y.length) -
          (CLPROT.pw w g tg).w.length) := by
      rw [hfin]
      rcases case with hs | hq
      ·
        rcases g.guards.1.1.2 with ⟨P', u', S', E₂, tr, side, eqS⟩ | hle
        swap
        · change g.s₀ ≤ w.q at hle; omega
        have anch : ¬ (CLPROT.pw w g tg).c < (CLPROT.pw w g tg).q := by rw [ec, eq0]; omega
        have live : (CLPROT.pw w g tg).near < (CLPROT.pw w g tg).far := by
          have := pl.near_le; have := pl.le_far; rw [lp] at this; omega
        apply xblockL_guard (CLPROT.pw w g tg) floor anch tr side eqS live
        rw [epp]; omega
      ·
        apply xblockL_marks (CLPROT.pw w g tg) floor (i₀ := J-2) (i₁ := J-1) (by omega) (by omega)
          (by rw [ec, est]; change g.s₀ + g.sL.length < w.q at hq; omega)
          (by rw [est, ewl, eb, erE]; omega)
        rw [epp, est, ec, ewl]; change g.s₀ + g.sL.length < w.q at hq; omega
    exact right_testW_at (CLPROT.pw w g tg) odd floor cB hB₀ pl room (by omega) rcut xb sF nrd
  exact CLPROT.cntR_of_nr w g floor tg hMe clip b

end Cuts

end BurnsideOdd.CLONE
