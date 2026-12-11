import BurnsideOdd.Tau11.LayoutKernel_cross
import BurnsideOdd.Tau11.LayoutKernel_unprep
import BurnsideOdd.Tau11.LayoutProtected_prot2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D Sp12U
open CLUnprep (GuardSpell11 OffC11 keep_after_core11 too_short11 onC_of_spell11 guardSpell_word11
  shared_span common_seg occ_segment)

section Win
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
variable {m n r : ℕ}

def CoreL (d : PWin m n r) : Prop :=
  ∃ p, d.pp ≤ p ∧ p+d.w.length ≤ min d.qq d.l₀.length ∧ seg d.X p (p+d.w.length)=d.w

theorem coreL_of_nl (d : PWin m n r) (hn : 413 ≤ n) (hl : 0 < d.nl) : CoreL d := by
  obtain ⟨p,lo,hi,sp⟩ := d.left_span hn (K:=0) hl
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi sp
  exact ⟨p,lo,hi,sp⟩

theorem left_one11C (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (hl : CoreL d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (la : d.l₀ <+: A)
    {P u S : Wd m} (tr : Turned d.T (tieCR d.T) d.X P u S) (bf : P.length+u.length ≤ d.pp)
    (sd : S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp)) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR d.T) 58 d.X).sys (ctxR d.T))
      ((TState.ofWord (ctxR d.T) 58 A).sys (ctxR d.T)) W J J' P.length := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨p,lo,hi,sp⟩ := hl
  have wp := w_pos d hn
  have pq := d.stretch.1.2.2.1
  have anc := d.fw.2.2.2.2.2.1
  have lz : d.l₀ <+: d.X := ⟨_,by rw [anc.1,List.append_assoc]⟩
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨H',-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn can
  obtain ⟨lbl, b, hlab, hb, hp⟩ := guards.1.2 (by omega) (by omega)
  obtain ⟨P', u', S', tr', bf', hpX, side', hS', edit⟩ := leftSp_edit11 d.T hn H hlab hb hp
  have sd' : S47.Short (ctxR d.T) 11 (seg d.X (P'.length+u'.length) d.pp) :=
    FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨_, side', List.infix_refl _⟩)
  obtain ⟨eP, eu⟩ := guard_unique11 d.T hn tr.1 tr'.1 bf bf' sd sd'
  subst eP eu
  have eS : S = S' := by
    have h1 := tr.1.1
    have h2 := tr'.1.1
    rw [h1] at h2
    exact List.append_cancel_left h2
  subst eS
  have spell : Sp12AO.SpellRef (ctxR d.T) u S (p-(P.length+u.length)) :=
    Sp12AO.spell_of_edit ax rfl edit hpX (by omega)
  exact shared_spell11 d.T hn (d.patData hn) sp lz la (by omega) H H' tr.1 (by omega) spell

theorem anchOne_leftC (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fl : d.q≤d.c) (hl : CoreL d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (la : d.l₀ <+: A)
    (cross : ∀ P u S : Wd m, Turned d.T (tieCR d.T) d.X P u S → P.length+u.length ≤ d.pp →
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) → CrossL11 d A P u) :
    CLJOINT.Reader (ctxR d.T) A d.l₀ := by
  by_contra noR
  obtain ⟨p₀,lo₀,hi₀,sp₀⟩ := id hl
  have wp := w_pos d hn
  obtain ⟨P,u,S,tr,bf,sd⟩ := left_guard0 d hn lo₀ hi₀ wp
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
  have near : d.near=d.pp := by dsimp only [PWin.near];rw [max_eq_right fl];omega
  have low := pl.near_le
  have high := pl.le_far
  have len := length_pat d.Y d.w 3
  have vp := (d.patData hn).ypos
  have sh := d.raw_short hn (by omega)
  rw [near] at sh low
  have anc := d.fw.2.2.2.2.2.1
  obtain ⟨R,hR⟩ : d.l₀ <+: d.X := ⟨_,by rw [anc.1,List.append_assoc]⟩
  obtain ⟨R',hR'⟩ := la
  have hg' : (ctxR d.T).LongOcc 58 (d.l₀++R) P u S := by rw [hR]; exact tr.1
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg' (by omega)
  rw [hR'] at og
  obtain ⟨W,J,J',se⟩ := left_one11C d odd hn hl guards can ⟨R',hR'⟩ tr bf sd
  exact oriented_zero11 d.T d.stage.property.1 odd hn (d.patData hn) pl.spell low high
    (d.bounds.2.1.trans d.bounds.2.2) d.fw.2.2.2.2.1 can tr bf sd sh og
    ⟨W,J,J',se,cross P u S tr bf sd noR⟩

theorem crossL_prepC (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fl : d.q≤d.c) (hl : CoreL d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (la : d.l₀ <+: A)
    (lf : d.l₀.length ≤ d.far) :
    ∀ P u S : Wd m, Turned d.T (tieCR d.T) d.X P u S → P.length+u.length ≤ d.pp →
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) → CrossL11 d A P u := by
  intro P u S tr bf sd noR
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨p₀,lo₀,hi₀,sp₀⟩ := id hl
  have wp := w_pos d hn
  have anc := d.fw.2.2.2.2.2.1
  have lz : d.l₀ <+: d.X := ⟨_,by rw [anc.1,List.append_assoc]⟩
  obtain ⟨R,hR⟩ := lz
  obtain ⟨R',hR'⟩ := id la
  have hg' : (ctxR d.T).LongOcc 58 (d.l₀++R) P u S := by rw [hR]; exact tr.1
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg' (by omega)
  rw [hR'] at og
  have lz : d.l₀ <+: d.X := ⟨R,hR⟩
  have sp := guardSpell_word11 d.T odd hn d.stage.property.1 d.fw.2.2.2.2.1 can guards.1.2 (d.patData hn)
    lz la lo₀ hi₀ sp₀ tr bf sd og
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn can
  obtain ⟨-,frame⟩ := CLUnprep.shared_span lz la (by omega) sp₀
  have ts : (d.X.take p₀).length = p₀ := by
    have := (show p₀+d.w.length ≤ d.l₀.length by omega).trans lz.length_le
    rw [List.length_take]; omega
  have near : d.near=d.pp := by dsimp only [PWin.near];rw [max_eq_right fl];omega
  have sh := d.raw_short hn (by omega)
  rw [near] at sh
  have shUpper : S47.Short (ctxR d.T) 13 (seg A d.pp d.l₀.length) := by
    rw [← CLUnprep.common_seg lz la le_rfl]; exact sh.infix (seg_sub _ le_rfl lf)
  have sideA : S47.Short (ctxR d.T) 11 (seg A (P.length+u.length) d.pp) := by
    rw [← CLUnprep.common_seg lz la (by omega)]; exact sd
  exact succAlt_of_reader d.T hn (d.patData hn) HA og sp la.length_le frame (by rw [ts]; omega)
    (by rw [ts]; omega) bf (by omega) sideA shUpper noR

theorem anchReader_left (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fl : d.q≤d.c) (hl : CoreL d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (la : d.l₀ <+: A)
    (lf : d.l₀.length ≤ d.far) : CLJOINT.Reader (ctxR d.T) A d.l₀ :=
  anchOne_leftC d odd hn fl hl guards can la (crossL_prepC d odd hn fl hl guards can la lf)

theorem anchReader_right (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fr : d.b≤d.ev) (hr : CoreR d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {B : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (rb : d.r₀ <:+ B)
    (mf : d.near ≤ d.l₀.length + d.mid.length) :
    CLJOINT.Reader (ctxR d.T) (d.inv B) (d.inv d.r₀) :=
  anchOne_right d odd hn fr hr guards can rb (crossR_prep d odd hn fr hr guards can rb mf)

theorem anchZero_left (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fl : d.q≤d.c) (hl : CoreL d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A D tail : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (hA : A = d.l₀ ++ D ++ tail)
    (sD : S47.Short (ctxR d.T) 11 D) (nr : ¬ CLUnprep.Reads34 (ctxR d.T) (d.l₀ ++ D) tail)
    (lf : d.l₀.length ≤ d.far) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have la : d.l₀ <+: A := ⟨D ++ tail, by rw [hA, List.append_assoc]⟩
  exact nr (reader_reads34 ax hA sD (anchReader_left d odd hn fl hl guards can la lf))

theorem anchZero_right (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fr : d.b≤d.ev) (hr : CoreR d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {B F tail : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can)
    (hB : d.inv B = d.inv d.r₀ ++ F ++ tail) (sF : S47.Short (ctxR d.T) 11 F)
    (nr : ¬ CLUnprep.Reads34 (ctxR d.T) (d.inv d.r₀ ++ F) tail)
    (mf : d.near ≤ d.l₀.length + d.mid.length) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have rb : d.r₀ <:+ B := by
    have h := congrArg (winv (ctxR d.T).inv) hB
    simp only [CLPREP.Sp11.PWin.inv, winv_winv ax.inv_inv, winv_append] at h
    exact ⟨winv (ctxR d.T).inv tail ++ winv (ctxR d.T).inv F, by rw [h]; simp only [List.append_assoc]⟩
  exact nr (reader_reads34 ax hB sF (anchReader_right d odd hn fr hr guards can rb mf))

end Win

end BurnsideOdd.CLK7
