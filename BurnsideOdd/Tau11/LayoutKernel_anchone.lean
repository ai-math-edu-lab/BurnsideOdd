import BurnsideOdd.Tau11.LayoutKernel_onecoreR

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12U
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin

variable {m n r : ℕ}

def CrossL11 (d : PWin m n r) (A P u : Wd m) : Prop :=
  ¬ CLJOINT.Reader (ctxR d.T) A d.l₀ → SuccAlt11 (ctxR d.T) A P.length

def CrossR11 (d : PWin m n r) (B P u : Wd m) : Prop :=
  ¬ CLJOINT.Reader (ctxR d.T) (d.inv B) (d.inv d.r₀) → SuccAlt11 (ctxR d.T) (d.inv B) P.length

theorem anchOne_right (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fr : d.b≤d.ev) (hr : CoreR d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {B : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (rb : d.r₀ <:+ B)
    (cross : ∀ P u S : Wd m, Turned d.T (tieCR d.T) (d.inv d.X) P u S →
      P.length+u.length ≤ d.X.length-d.qq →
      S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (P.length+u.length) (d.X.length-d.qq)) →
      CrossR11 d B P u) :
    CLJOINT.Reader (ctxR d.T) (d.inv B) (d.inv d.r₀) := by
  by_contra noR
  obtain ⟨Pg, ug, Sg, tr', bf', sd', shared⟩ := right_one11 d odd hn hr guards
  obtain ⟨W,J,J',se⟩ := shared B can rb
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
  have pq := d.stretch.1.2.2.1
  have far : d.far=d.qq := by dsimp only [PWin.far];rw [min_eq_right (show d.b≤d.ev by omega)];dsimp [PWin.b];omega
  have low := pl.near_le
  have high := pl.le_far
  have qe := d.bounds.2.2
  have D := d.patData hn
  have len := length_pat d.Y d.w 3
  have vp := D.ypos
  have sh := d.raw_short hn (by omega)
  rw [far] at high sh
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sc := d.fw.2.2.2.2.1
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [←D.eq] at h
    rw [←h];exact winv_winv ax.inv_inv _
  have sl (k : ℕ) : (Pat Y' w' k).length=(Pat d.Y d.w k).length := by rw [←flip,winv_length]
  let N := d.X.length
  let p := d.pp+(d.start g-d.c)
  let p' := N-(p+(Pat d.Y d.w 3).length)
  have ee : p'+(Pat Y' w' 3).length=N-p := by rw [sl];dsimp [N,p'];omega
  have s' : seg (d.inv d.X) p' (p'+(Pat Y' w' 3).length)=Pat Y' w' 3 := by
    rw [ee,d.flipped_seg (by omega) (by omega),pl.spell,flip]
  have anc := d.fw.2.2.2.2.2.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  obtain ⟨R,hR⟩ : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := rb
  obtain ⟨R',hR'⟩ : d.inv d.r₀ <+: d.inv B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  have hg2 : (ctxR d.T).LongOcc 58 (d.inv d.r₀++R) Pg ug Sg := by
    rw [hR]; exact tr'.1
  obtain ⟨p₁,lo₁,hi₁,sp₁⟩ := id hr
  have wp := w_pos d hn
  have len0 := length_pat d.Y d.w 0
  have hlt : Pg.length+ug.length < (d.inv d.r₀).length := by
    rw [rl]; omega
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg2 hlt
  rw [hR'] at og
  have band : S47.Short (ctxR d.T) 13 (seg (d.inv d.X) (N-d.qq) (N-d.near)) := by
    rw [d.flipped_seg (by omega) qe];exact LayLarge.short_winv d.T ax sh
  exact oriented_zero11 d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' (raw:=N-d.qq) (far:=N-d.near)
    (by dsimp [p',N];omega) (by rw [ee];omega) (by rw [winv_length];dsimp [N];omega)
    sc' (CLUnprep.inverse_can d.stage.property.1 odd hn can) tr' bf' sd' band og
    ⟨W,J,J',se,cross Pg ug Sg tr' bf' sd' noR⟩

end BurnsideOdd.CLK7
