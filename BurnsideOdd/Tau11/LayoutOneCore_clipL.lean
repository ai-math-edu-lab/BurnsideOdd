import BurnsideOdd.Tau11.LayoutOneCore_main

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLONE

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E S47h
open CLUnprep (arm_test inverse_can Reads34 guard_entry_bound11 occ_segment)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLPROT (ol orr XBlock11 XBlockL11 arm_testW11 xblock_frac11 xblockL_frac11 pat_between11 zf)

section Win
variable {m n r : ℕ}

theorem left_testW_at (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {A D tail : Wd m}
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=d.l₀++D++tail)
    {K p : ℕ} (pl : PWin.Placement d K p) (room : p+(Pat d.Y d.w K).length≤d.l₀.length)
    (pair : (ol d)+1≤K) (lcut : d.l₀.length ≤ d.far)
    (xb : XBlock11 d.T d.X d.near d.far (p+((ol d)*d.Y.length+d.Y.length)+d.w.length))
    (sD : S47.Short (ctxR d.T) 11 D) (noread : ¬ Reads34 (ctxR d.T) (d.l₀++D) tail) : False := by
  classical
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by omega : 1≤K) (ppf.trans lo) (le_min (by omega) room)
  have lz : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  apply arm_testW11 d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz eq room en lo ppf (fe.trans qe)
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd pair
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [ol,CLUnprep.outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,CLUnprep.outer,clip,mark],fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp [near];omega
  · exact Or.inr ⟨lcut,xb,sD,noread⟩

theorem xblock_guardR (d : PWin m n r) (hn : 413≤n) (farq : d.far = d.qq) {P u S : Wd m}
    (tr : Turned d.T (tieCR d.T) d.X P u S) (after' : d.qq ≤ P.length)
    (sd' : S47.Short (ctxR d.T) 11 (seg d.X d.qq P.length)) (live : d.near < d.far)
    {st : ℕ} (hst : st ≤ d.qq) : XBlock11 d.T d.X d.near d.far st := by
  intro b v oc hb hbs hfar
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have ee := oc.end_le
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have g : OccAt (ctxR d.T) 58 d.X P.length u := ⟨P,S,tr.1,rfl⟩
  have gl := g.end_le
  have bP : b < P.length := by omega
  obtain ⟨gr,hgr,fgr,_⟩ := g.root
  have ov := oc.overlap ax g bP hc fc hgr fgr
  rw [ctxR_τ] at ov
  have minle := Nat.min_le_left c.length gr.length
  have band : S47.Short (ctxR d.T) (13+11) (seg d.X d.near P.length) := by
    rw [←GapMid.seg_append d.X (by omega : d.near ≤ d.qq) after' (by omega)]
    exact (farq ▸ d.raw_short hn live).append sd'
  let e := min (b+v.length) P.length
  have piece : FracPower c (seg d.X b e) :=
    occ_segment oc fc le_rfl (by dsimp [e]; omega) (by dsimp [e]; omega)
  have sub : seg d.X b e <:+: seg d.X d.near P.length := seg_sub _ hb (by dsimp [e]; omega)
  have bound := band c hc _ sub piece
  rw [GapMid.length_seg d.X (by dsimp [e]; omega) (by dsimp [e]; omega)] at bound
  dsimp [e] at bound
  omega

theorem xblock_marks (d : PWin m n r) (hn : 413 ≤ n) {i₀ i₁ : ℕ} (lt : i₀ < i₁) (hBase : i₁ ≤ 9)
    (lo : d.c ≤ d.start i₀) (hi : d.start i₁ + d.w.length ≤ d.b)
    {st : ℕ} (hst : st ≤ d.pp + (d.start i₀ - d.c)) : XBlock11 d.T d.X d.near d.far st := by
  obtain ⟨n1, e1, nf⟩ := pat_between11 d hn lt hBase lo hi
  have mono : d.start i₀ ≤ d.start i₁ := by
    simp only [PWin.start]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt.le) _
  apply xblock_frac11 d.T (i := d.pp + (d.start i₀ - d.c)) hst (by omega)
  intro c hc fc
  exact nf c hc (S47.frac_sub fc (seg_sub _ le_rfl e1))

end Win

section Cuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

open CLPREP (cntL c0 ArmL ClipL Slot)

theorem clipL_of (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (oc : OneCond w g W₁ W₂ W₃ W₄)
    (clip : ClipL w g) (rd : CLPROT.LeftRead11 w g)
    (case : g.s₃ < w.q + 11*w.V.length ∨ w.q + 11*w.V.length < g.rawEnd) :
    cntL w g ≤ 3 ∧ (cntL w g = 3 → CLPREP.LE w) := by
  have tg : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := rd
  have hc : (CLPROT.pw w g tg).c < (CLPROT.pw w g tg).q := clip.1
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have wp := CLPROT.wpos floor w
  have ol2 : ol (CLPROT.pw w g tg) ≤ 2 := by
    unfold ol CLUnprep.outer; split_ifs <;> omega
  have hp := per_pos w g oc
  have lf : (CLPROT.pw w g tg).l₀.length ≤ (CLPROT.pw w g tg).far := lf_of_per w g tg hp
  have ec : (CLPROT.pw w g tg).c = g.s₀ + g.sL.length := rfl
  have epp : (CLPROT.pw w g tg).pp = g.pp := rfl
  have eqq : (CLPROT.pw w g tg).qq = g.qq := rfl
  have eq0 : (CLPROT.pw w g tg).q = w.q := rfl
  have ewl : (CLPROT.pw w g tg).w.length = w.mark.length := rfl
  have eYl : (CLPROT.pw w g tg).Y.length = w.V.length := List.length_rotate ..
  have eb : (CLPROT.pw w g tg).b = g.rawEnd := rfl
  have eev : (CLPROT.pw w g tg).ev = w.q + 11*w.V.length := rfl
  have es3 : (CLPROT.pw w g tg).s₃ = g.s₃ := rfl
  have eL : (CLPROT.pw w g tg).l₀.length = g.left.length := rfl
  have eraw : g.raw = g.s₀ + g.sL.length := rfl
  have erE : g.rawEnd = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  have est : ∀ j, (CLPROT.pw w g tg).start j = w.q + w.kr % w.V.length + j * w.V.length := fun j => rfl
  have ek1 : (CLPROT.pw w g tg).k₁ = max g.pp (min g.left.length g.qq) := rfl
  have ec0 : c0 g = g.s₀ + g.sL.length + (max g.pp (min g.left.length g.qq) - g.pp) := rfl
  have pq : g.pp ≤ g.qq := (CLPROT.pw w g tg).stretch.1.2.2.1
  have off := Nat.mod_lt w.kr vp
  have wv := ((CLPROT.pw w g tg).patData floor).w_le
  rw [eYl, ewl] at wv
  rw [ec, eq0] at hc
  have b : cntL w g ≤ ol (CLPROT.pw w g tg) + 1 := by
    by_contra! many
    have hz : ∀ j, zf w (j+1) = zf w j + w.V.length := fun j => by
      simp only [zf, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    obtain ⟨j, hj, lo, hi⟩ : ∃ j, j + (ol (CLPROT.pw w g tg) + 1) ≤ 10 ∧
        max w.q g.raw ≤ zf w j ∧
        zf w (j + (ol (CLPROT.pw w g tg) + 1)) + w.mark.length ≤
          min (w.q + 11*w.V.length) (c0 g) := by
      by_contra! hcon
      have := Sp12D.inside_card_le (K := ol (CLPROT.pw w g tg) + 1) hz
        (fun j hj ha hb => absurd hb (not_le.mpr (hcon j hj ha)))
      exact absurd this (not_le.mpr many)
    generalize hK : ol (CLPROT.pw w g tg) + 1 = K at hj hi
    have Kle : K ≤ 3 := by omega
    have mono : K * w.V.length ≤ (j + K) * w.V.length := Nat.mul_le_mul_right _ (by omega)
    have zjK : zf w (j + K) = w.q + w.kr % w.V.length + (j + K) * w.V.length := rfl
    rw [zjK, ec0] at hi
    have hi1 : w.q + w.kr % w.V.length + K * w.V.length + w.mark.length ≤ w.q + 11*w.V.length := by
      have := le_trans hi (min_le_left _ _); omega
    have hi2 : w.q + w.kr % w.V.length + K * w.V.length + w.mark.length ≤
        g.s₀ + g.sL.length + (max g.pp (min g.left.length g.qq) - g.pp) := by
      have := le_trans hi (min_le_right _ _); omega
    clear hi lo
    have k1 : max g.pp (min g.left.length g.qq) - g.pp ≤ g.left.length - g.pp ∧
        max g.pp (min g.left.length g.qq) - g.pp ≤ g.qq - g.pp := by omega
    have lp := length_pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K
    rw [eYl, ewl] at lp
    have pl := (CLPROT.pw w g tg).grid_place floor (j := 0) (K := K) (by omega)
      (by rw [ec, est]; omega) (by rw [est, lp, eb, erE]; omega)
    have room : (CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start 0 - (CLPROT.pw w g tg).c) +
        (Pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K).length ≤ (CLPROT.pw w g tg).l₀.length := by
      rw [epp, est, ec, lp, eL]; omega
    have hst : (CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start 0 - (CLPROT.pw w g tg).c) +
        ((ol (CLPROT.pw w g tg))*(CLPROT.pw w g tg).Y.length + (CLPROT.pw w g tg).Y.length) +
        (CLPROT.pw w g tg).w.length = g.pp + (w.q + w.kr % w.V.length - (g.s₀ + g.sL.length)) +
        K * w.V.length + w.mark.length := by
      rw [epp, est, ec, eYl, ewl, ← hK, Nat.succ_mul]; omega
    have xb : XBlock11 (CLPROT.pw w g tg).T (CLPROT.pw w g tg).X (CLPROT.pw w g tg).near
        (CLPROT.pw w g tg).far
        ((CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start 0 - (CLPROT.pw w g tg).c) +
          ((ol (CLPROT.pw w g tg))*(CLPROT.pw w g tg).Y.length + (CLPROT.pw w g tg).Y.length) +
          (CLPROT.pw w g tg).w.length) := by
      rw [hst]
      rcases case with hs | he
      ·
        have bs := b_le_s3 (CLPROT.pw w g tg)
        rw [eb, es3] at bs
        have farq : (CLPROT.pw w g tg).far = (CLPROT.pw w g tg).qq := by
          simp only [CLPREP.Sp11.PWin.far]; rw [eev, eb, epp, eqq, ec, erE]; omega
        obtain ⟨g4, hg4, gl4, gr4⟩ := (CLPROT.pw w g tg).raw_four floor
        have pl4 := (CLPROT.pw w g tg).grid_place floor (j := g4) (K := 3) (by omega) gl4 gr4
        obtain ⟨ppf, fe, -⟩ := (CLPROT.pw w g tg).bounds
        have len3 := length_pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w 3
        have ypos := ((CLPROT.pw w g tg).patData floor).ypos
        have plo := pl4.near_le
        have phi := pl4.le_far
        rw [farq] at phi
        rcases g.guards.1.1.1 with ⟨P', u', S', tr, side, hpos⟩ | hge
        swap
        · change w.q + 11*w.V.length ≤ g.s₃ at hge; omega
        have bf : (CLPROT.pw w g tg).pp < P'.length := by
          by_contra! bad
          rcases hpos with h | ⟨_, _, c, hc', fc⟩
          · change g.qq ≤ P'.length at h; rw [eqq] at phi; rw [epp] at ppf bad; omega
          · apply CLPREP.Sp11.not_fraction ax ((CLPROT.pw w g tg).patData floor) (by decide : 1 ≤ 3) hc'
            rw [← pl4.spell]
            exact S47.frac_sub fc (S71d.seg_sub _ (by omega) phi)
        obtain ⟨after, sd⟩ := side bf
        have gap : S47.Short (ctxR s.val) 11 (seg g.X g.qq P'.length) :=
          FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl sd
        have live : (CLPROT.pw w g tg).near < (CLPROT.pw w g tg).far := by
          have := pl.near_le; have := pl.le_far; rw [lp] at this; omega
        apply xblock_guardR (CLPROT.pw w g tg) floor farq tr after gap live
        rw [farq] at lf; rw [eL, eqq] at lf; rw [eqq]; omega
      ·
        have mBase : (K+2) * w.V.length + 2 * w.V.length ≤ 11 * w.V.length := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have e1 : (K+1) * w.V.length = K * w.V.length + w.V.length := Nat.succ_mul _ _
        apply xblock_marks (CLPROT.pw w g tg) floor (i₀ := K+1) (i₁ := K+2) (by omega) (by omega)
          (by rw [ec, est]; omega) (by rw [est, ewl, eb]; omega)
        rw [epp, est, ec]; omega
    exact left_testW_at (CLPROT.pw w g tg) odd floor cA hA₀ pl room (by omega) lf xb sD nrd
  have hc' : (CLPROT.pw w g tg).c < (CLPROT.pw w g tg).q := clip.1
  by_cases hle : (CLPROT.pw w g tg).leftEnd
  · have o2 : ol (CLPROT.pw w g tg) = 2 := by simp [ol, CLUnprep.outer, hc', hle]
    exact ⟨by omega, fun _ => hle⟩
  · have o1 : ol (CLPROT.pw w g tg) = 1 := by simp [ol, CLUnprep.outer, hc', hle]
    exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩

end Cuts

end BurnsideOdd.CLONE
