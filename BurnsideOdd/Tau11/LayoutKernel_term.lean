import BurnsideOdd.Tau11.LayoutKernel_onearm

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open CLONE

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E S47h
open CLUnprep (occ_segment)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLPROT (XBlock11 XBlockL11)

section Cuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

open CLPREP (cntL cntR c0 c4 ClipL ClipR Slot)

def LandR : Prop :=
  (∃ P u S, Turned s.val (tieCR s.val) g.X P u S ∧
    (g.pp < P.length → g.qq ≤ P.length ∧ SideBit s.val (seg g.X g.qq P.length)) ∧
    (g.qq ≤ P.length ∨ (P.length ≤ g.qq ∧ g.qq ≤ P.length + u.length ∧
      ∃ c ∈ (ctxR s.val).Root, FracPower c (seg g.X P.length g.qq)))) ∨
  (g.sR = [] ∧ g.left.length + g.middle.length ≤ g.qq)

def LandL : Prop :=
  (∃ P u S E₂, Turned s.val (tieCR s.val) g.X P u S ∧ (ctxR s.val).Side E₂ ∧
    S = E₂ ++ g.X.drop g.pp) ∨
  (g.sL = [] ∧ g.pp ≤ g.left.length)

end Cuts

section Win
variable {m n r : ℕ}

theorem window_frac_lt (d : PWin m n r) (hn : 413 ≤ n) {x y : ℕ}
    (hx : d.q ≤ x) (hxy : x ≤ y) (hy : y ≤ d.ev) {c : Wd m} (hc : c ∈ (ctxR d.T).Root)
    (fc : FracPower c (seg d.C x y)) : y - x < 2 * d.V.length := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have window := LossStageNs.pre_window d.T d.valid.1
  have f : FracPower d.V (seg d.C x y) := by
    apply S47.frac_sub (show FracPower d.V (GapMid.pw d.V 11) from ⟨_, List.infix_refl _⟩)
    rw [← window.1]; exact seg_sub _ hx hy
  have nr := d.fw.2.1
  have pd := d.patData hn
  have wY : d.w <:+: d.Y := by
    rw [pd.eq]; exact (List.prefix_append _ _).isInfix
  have hak := pd.pow.trans wY
  have lt := S71b.frac_window_lt_two ax nr.1 (fun h => nr.2.2.2 ((mem_root d.T).1 h)) pd.root
    hak hc f fc
  have cl : y ≤ d.C.length := le_trans hy window.2
  rw [GapMid.length_seg _ hxy cl] at lt
  exact lt

end Win

section Cuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

open CLPREP (cntL cntR c0 c4 ClipL ClipR Slot)

theorem termBlockL_of (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (land : LandR w g) :
    TermBlockL w g W₁ W₂ W₃ W₄ := by
  intro oc clip h1 h2 tg
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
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
  have es0 : (CLPROT.pw w g tg).s₀ = g.s₀ := rfl
  have eL : (CLPROT.pw w g tg).l₀.length = g.left.length := rfl
  have eraw : g.raw = g.s₀ + g.sL.length := rfl
  have erE : g.rawEnd = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  have ec0 : c0 g = g.s₀ + g.sL.length + (max g.pp (min g.left.length g.qq) - g.pp) := rfl
  have pq : g.pp ≤ g.qq := (CLPROT.pw w g tg).stretch.1.2.2.1
  have off := Nat.mod_lt w.kr vp
  have wv := ((CLPROT.pw w g tg).patData floor).w_le
  rw [eYl, ewl] at wv
  have cl1 : g.raw < w.q := clip.1
  have cl2 : w.q < c0 g := clip.2
  rw [eraw] at cl1
  rw [ec0] at cl2
  have hb : ¬ w.q + 11*w.V.length < g.rawEnd := h2
  rw [erE] at hb
  have farq : (CLPROT.pw w g tg).far = (CLPROT.pw w g tg).qq := by
    simp only [CLPREP.Sp11.PWin.far]; rw [eev, eb, epp, eqq, ec, erE]; omega
  have enear : (CLPROT.pw w g tg).near = g.pp + (w.q - (g.s₀ + g.sL.length)) := by
    simp only [CLPREP.Sp11.PWin.near]; rw [eq0, ec, epp]; omega
  have live : (CLPROT.pw w g tg).near < (CLPROT.pw w g tg).far := by
    rw [farq, enear, eqq]; omega
  have lq : g.left.length ≤ g.qq := by rw [farq, eL, eqq] at lf; exact lf
  rcases land with ⟨P', u', S', tr, side, hpos⟩ | ⟨e1, e2⟩
  ·
    obtain ⟨g4, hg4, gl4, gr4⟩ := (CLPROT.pw w g tg).raw_four floor
    have pl4 := (CLPROT.pw w g tg).grid_place floor (j := g4) (K := 3) (by omega) gl4 gr4
    obtain ⟨ppf, fe, -⟩ := (CLPROT.pw w g tg).bounds
    have len3 := length_pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w 3
    have ypos := ((CLPROT.pw w g tg).patData floor).ypos
    have plo := pl4.near_le
    have phi := pl4.le_far
    rw [farq] at phi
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
    exact xblock_guardR (CLPROT.pw w g tg) floor farq tr after gap live (by rw [eqq]; exact lq)
  ·
    obtain ⟨hs, he, -, qe, sp, -⟩ := (CLPROT.pw w g tg).stretch.1
    change (CLPROT.pw w g tg).s₃ ≤ (CLPROT.pw w g tg).C.length at he
    have e1' : (CLPROT.pw w g tg).S₁ = [] := e1
    have hl := congrArg List.length sp
    rw [GapMid.length_seg _ hs he, e1'] at hl
    simp only [List.length_append, List.length_nil, Nat.add_zero,
      GapMid.length_seg _ (CLPROT.pw w g tg).stretch.1.2.2.1 qe] at hl
    have h3 : ¬ g.s₃ < w.q + 11*w.V.length := h1
    have es3' : g.s₃ = g.s₀ + g.sL.length + (g.qq - g.pp) := by
      have hs' : g.s₀ ≤ g.s₃ := hs
      change g.s₃ - g.s₀ = g.sL.length + (g.qq - g.pp) at hl
      omega
    intro bb vv occ hnb hbL hfar
    obtain ⟨c, hc, fc, big⟩ := occ.root
    have ee := occ.end_le
    rw [enear] at hnb
    rw [farq, eqq] at hfar
    change bb < g.left.length at hbL
    have piece : FracPower c (seg g.X bb g.qq) :=
      occ_segment occ fc le_rfl (by omega) (by omega)
    have mp := (CLPROT.pw w g tg).mapped (i := g.s₀ + g.sL.length + (bb - g.pp))
      (e := (CLPROT.pw w g tg).b) (by rw [ec]; omega) (by rw [eb, erE]; omega) le_rfl
    rw [ec, eb, epp, erE, show g.pp + (g.s₀ + g.sL.length + (bb - g.pp) - (g.s₀ + g.sL.length)) = bb by omega,
      show g.pp + (g.s₀ + g.sL.length + (g.qq - g.pp) - (g.s₀ + g.sL.length)) = g.qq by omega] at mp
    have fcC : FracPower c (seg (CLPROT.pw w g tg).C (g.s₀ + g.sL.length + (bb - g.pp))
        (g.s₀ + g.sL.length + (g.qq - g.pp))) := by
      rw [mp]; exact piece
    have short := window_frac_lt (CLPROT.pw w g tg) floor (by rw [eq0]; omega) (by omega)
      (by rw [eev]; omega) hc fcC
    change _ < 2 * w.V.length at short
    have sub : Finset.range 8 ⊆ inside (fun j => w.q + w.kr % w.V.length + j*w.V.length)
        w.mark.length 10 (max w.q g.raw) (min (w.q + 11*w.V.length) (c0 g)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have m7 := Nat.mul_le_mul_right w.V.length (show j ≤ 7 by omega)
      simp only [inside, Finset.mem_filter, Finset.mem_range]
      rw [eraw, ec0]
      refine ⟨by omega, by omega, by omega⟩
    have many := Finset.card_le_card sub
    rw [Finset.card_range] at many
    have cap := (CLPREP.clip_left odd floor w g tg clip).1
    unfold cntL at cap
    omega

theorem termBlockR_of (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (land : LandL w g) :
    TermBlockR w g W₁ W₂ W₃ W₄ := by
  intro oc clip h1 h2 tg
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hlen : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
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
  have eev : (CLPROT.pw w g tg).ev = w.q + 11*w.V.length := rfl
  have eL : (CLPROT.pw w g tg).l₀.length = g.left.length := rfl
  have eM : (CLPROT.pw w g tg).mid.length = g.middle.length := rfl
  have eraw : g.raw = g.s₀ + g.sL.length := rfl
  have erE : g.rawEnd = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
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
  have hr : ¬ g.raw < w.q := h2
  rw [eraw] at hr
  have anch : ¬ (CLPROT.pw w g tg).c < (CLPROT.pw w g tg).q := by rw [ec, eq0]; omega
  have enear : (CLPROT.pw w g tg).near = g.pp := by
    simp only [CLPREP.Sp11.PWin.near]; rw [eq0, ec, epp]; omega
  have efar : (CLPROT.pw w g tg).far = g.pp + (w.q + 11*w.V.length - (g.s₀ + g.sL.length)) := by
    simp only [CLPREP.Sp11.PWin.far]; rw [eev, eb, epp, ec, erE]; omega
  have live : (CLPROT.pw w g tg).near < (CLPROT.pw w g tg).far := by
    rw [enear, efar]; omega
  rw [enear, eL, eM] at rcut
  rcases land with ⟨P', u', S', E₂, tr, side, eqS⟩ | ⟨e1, e2⟩
  ·
    exact xblockL_guard (CLPROT.pw w g tg) floor anch tr side eqS live (by rw [epp]; exact rcut)
  ·
    have e1' : g.sL.length = 0 := by rw [e1]; rfl
    have h0 : ¬ w.q < g.s₀ := h1
    rw [e1'] at hr cl1 cl2 efar ec4
    intro bb vv occ hbn hfin hf
    obtain ⟨c, hc, fc, big⟩ := occ.root
    have ee := occ.end_le
    rw [enear] at hbn
    rw [efar] at hf
    change g.left.length + g.middle.length < bb + vv.length at hfin
    have piece : FracPower c (seg g.X g.pp (bb + vv.length)) :=
      occ_segment occ fc (by omega) le_rfl (by omega)
    have mp := (CLPROT.pw w g tg).mapped (i := g.s₀ + g.sL.length)
      (e := g.s₀ + g.sL.length + (bb + vv.length - g.pp)) (by rw [ec]) (by omega)
      (by rw [eb, erE]; omega)
    rw [ec, epp, e1', show g.pp + (g.s₀ + 0 - (g.s₀ + 0)) = g.pp by omega,
      show g.pp + (g.s₀ + 0 + (bb + vv.length - g.pp) - (g.s₀ + 0)) = bb + vv.length by omega] at mp
    have fcC : FracPower c (seg (CLPROT.pw w g tg).C (g.s₀ + 0) (g.s₀ + 0 + (bb + vv.length - g.pp))) := by
      rw [mp]; exact piece
    have short := window_frac_lt (CLPROT.pw w g tg) floor (by rw [eq0]; omega) (by omega)
      (by rw [eev]; omega) hc fcC
    change _ < 2 * w.V.length at short
    have sub : Finset.Ico 2 10 ⊆ inside (fun j => w.q + w.kr % w.V.length + j*w.V.length)
        w.mark.length 10 (max w.q (c4 g W₁ W₂ W₃ W₄)) (min (w.q + 11*w.V.length) g.rawEnd) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have m2 := Nat.mul_le_mul_right w.V.length (show 2 ≤ j by omega)
      have mBase := Nat.mul_le_mul_right w.V.length (show j ≤ 9 by omega)
      simp only [inside, Finset.mem_filter, Finset.mem_range]
      rw [erE, ec4, e1']
      refine ⟨by omega, by omega, by omega⟩
    have many := Finset.card_le_card sub
    rw [Nat.card_Ico] at many
    have cap := (CLPREP.clip_right odd floor w g tg hlen clip).1
    unfold cntR at cap
    omega

theorem clipLRes_land (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (land : LandR w g) :
    ClipLRes w g W₁ W₂ W₃ W₄ :=
  clipLRes_of w g odd floor slot (termBlockL_of w g odd floor slot land)

theorem clipRRes_land (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (land : LandL w g) :
    ClipRRes w g W₁ W₂ W₃ W₄ :=
  clipRRes_of w g odd floor slot (termBlockR_of w g odd floor slot land)

theorem oneArmRes11_land (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (s1L : SeamS1L w g P wd S a v W₁ W₂ W₃ W₄) (s1R : SeamS1R w g P wd S a v W₁ W₂ W₃ W₄)
    (s2L : SeamS2L w g P wd S a v W₁ W₂ W₃ W₄) (lL : LandL w g) (lR : LandR w g) :
    CLPROT.OneArmRes11 w g W₁ W₂ W₃ W₄ :=
  oneArmRes11_final w g odd floor slot s1L s1R s2L (clipLRes_land w g odd floor slot lR)
    (clipRRes_land w g odd floor slot lL)

end Cuts

end BurnsideOdd.CLK7
