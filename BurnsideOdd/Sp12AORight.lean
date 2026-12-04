import BurnsideOdd.Sp12AOData2
import BurnsideOdd.Sp12AOData
import BurnsideOdd.Sp12AGData
import BurnsideOdd.Sp12EH
import BurnsideOdd.Sp12AOMirror
import BurnsideOdd.Sp12AOLeft

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U CanAlt

namespace Window

open Sp12C Sp12D Sp12E Sp12P Sp12P.Window Sp12AZ

variable {m n r : ℕ} (d : Sp12P.Window m n r)

theorem right_guardS (hn : 449 ≤ n) (hr : 0 < d.nr) {P u : Wd m}
    (hpos : d.qq ≤ P.length ∨ (P.length ≤ d.qq ∧ d.qq ≤ P.length + u.length ∧
      ∃ c ∈ (RankR.ctxR d.T).Root, FracPower c (seg d.X P.length d.qq))) : d.pp < P.length := by
  obtain ⟨p₀,lo₀,hi₀,sp₀⟩ := d.right_span hn (K:=0) hr
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have pos := Sp12AZ.Window.w_pos d hn
  have len := length_pat d.Y d.w 0
  have lo' := pl.near_le
  have hi' := pl.le_far
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  rcases hpos with h|⟨_,_,c,hc,fc⟩
  · have pq := d.stretch.1.2.2.1
    omega
  · by_contra! bad
    apply not_fraction ax (d.patData hn) (by decide : 1 ≤ 3) hc
    rw [← pl.spell]
    exact S47.frac_sub fc (seg_sub _ (by omega) (by omega))

theorem right_zeroS (odd : n%2=1) (hn : 449≤n) (fr : d.b≤d.ev) (hr : 0<d.nr) {P u S : Wd m}
    (tr : Turned d.T (tieCR d.T) d.X P u S) (bfP : d.pp < P.length)
    (side : d.pp < P.length → d.qq ≤ P.length ∧ SideBit d.T (seg d.X d.qq P.length))
    (named : ∀ S' : Wd m, (ctxR d.T).LongOcc 63 (d.inv d.B) (d.inv S) (d.inv u) S' →
      GuardData (ctxR d.T) (d.inv d.X) (d.inv d.B) (d.inv S).length) : False := by
  obtain ⟨p₀,lo₀,hi₀,sp₀⟩ := d.right_span hn (K:=0) hr
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
  have ax0 := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨bf, sdb⟩ := side bfP
  have sd := FinWide.sideBit_short ax0 (by change 1≤12;decide) le_rfl sdb
  have pq := d.stretch.1.2.2.1
  have far : d.far=d.qq := by dsimp only [Sp12P.Window.far];rw [min_eq_right (show d.b≤d.ev by omega)];dsimp [b];omega
  have low := pl.near_le
  have high := pl.le_far
  have qe := d.bounds.2.2
  have D := d.patData hn
  have len := length_pat d.Y d.w 3
  have vp := D.ypos
  have wp := Sp12AZ.Window.w_pos d hn
  have len0 := length_pat d.Y d.w 0
  have sh := d.raw_short hn (by omega)
  rw [far] at high sh
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) sc
  have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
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
  have inst := d.fw.1.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  obtain ⟨R,hR⟩ : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := anc.2.2.1.trans inst.2.2.2.1
  obtain ⟨R',hR'⟩ : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have lens := congrArg List.length tr.1.1
  simp only [List.length_append] at lens
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  have endS : (d.inv S).length+(d.inv u).length=N-P.length := by simp only [Sp12P.Window.inv,winv_length];dsimp [N];omega
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  have hg2 : (ctxR d.T).LongOcc 63 (d.inv d.r₀++R) (d.inv S) (d.inv u) (d.inv P) := by
    rw [hR]; exact tr'.1
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg2 (by rw [endS,rl];dsimp [N];omega)
  rw [hR'] at og
  have bf' : (d.inv S).length+(d.inv u).length ≤ d.X.length-d.qq := by rw [endS];omega
  have sd' : S47.Short (ctxR d.T) 12 (seg (d.inv d.X) ((d.inv S).length+(d.inv u).length) (d.X.length-d.qq)) := by
    rw [endS,d.flipped_seg bf (by omega)];exact LayLarge.short_winv d.T ax sd
  have band : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (N-d.qq) (N-d.near)) := by
    rw [d.flipped_seg (by omega) qe];exact LayLarge.short_winv d.T ax sh
  exact Sp12AZ.oriented_zero d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' (raw:=N-d.qq) (far:=N-d.near)
    (by dsimp [p',N];omega) (by rw [ee];omega) (by rw [winv_length];dsimp [N];omega)
    sc' (inverse_can d.stage.property.1 odd hn inst.2.1) tr' bf' sd' band og
    (named _ og)

theorem right_dataS (odd : n%2=1) (hn : 449≤n) (hr : 0<d.nr) {P u S' : Wd m}
    (og : (ctxR d.T).LongOcc 63 (d.inv d.B) P u S')
    (se : ∃ W U V', SharedEnd ((TState.ofWord (ctxR d.T) 63 (d.inv d.X)).sys (ctxR d.T))
        ((TState.ofWord (ctxR d.T) 63 (d.inv d.B)).sys (ctxR d.T)) W U V' P.length)
    (cross : ∀ p₀ : ℕ, d.X.length-d.qq ≤ p₀ → p₀+d.w.length ≤ d.r₀.length →
        seg (d.inv d.X) p₀ (p₀+d.w.length) = d.inv d.w →
      ∀ q, succOf P.length (TState.ofWord (ctxR d.T) 63 (d.inv d.B)).labels = some q →
        q < p₀+d.w.length →
        Sp12AZ.Keep (ctxR d.T) (d.inv d.B) P.length q ∨
          Sp12AZ.Corners ((TState.ofWord (ctxR d.T) 63 (d.inv d.B)).sys (ctxR d.T)) P.length q 88 25)
    (bf : P.length+u.length ≤ d.X.length-d.qq) :
    GuardData (ctxR d.T) (d.inv d.X) (d.inv d.B) P.length := by
  obtain ⟨W,U,V',h⟩ := se
  refine ⟨W,U,V',h,fun q succ => ?_⟩
  obtain ⟨p,lo,hi,spl⟩ := d.right_span hn (K:=0) hr
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi spl
  have D := d.patData hn
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have qe := d.bounds.2.2
  let N := d.X.length
  have wl : (d.inv d.w).length = d.w.length := winv_length ..
  let p₀ := N-(p+d.w.length)
  have ee : p₀+(d.inv d.w).length=N-p := by rw [wl];dsimp [N,p₀];omega
  have s' : seg (d.inv d.X) p₀ (p₀+d.w.length)=d.inv d.w := by
    rw [← wl,ee,d.flipped_seg (by omega) (by omega),spl]
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := anc.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  by_cases after : p₀+d.w.length ≤ q
  · have sp2 : seg (d.inv d.X) p₀ (p₀+(d.inv d.w).length)=d.inv d.w := by rw [wl]; exact s'
    obtain ⟨-,frame⟩ := shared_span lz la (by rw [ee,rl];dsimp [N];omega) sp2
    obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
      (inverse_can d.stage.property.1 odd hn inst.2.1)
    have bf2 : P.length+u.length ≤ ((d.inv d.X).take p₀).length := by
      simp only [List.length_take, winv_length, Sp12P.Window.inv]; dsimp [p₀,N]; omega
    have af2 : ((d.inv d.X).take p₀).length+(d.inv d.w).length ≤ q := by
      simp only [List.length_take, winv_length, Sp12P.Window.inv]; dsimp [p₀,N] at after ⊢; omega
    exact Or.inl (Sp12AZ.keep_after_core d.T hn (patD_inv d.T ax D) HA frame og bf2 succ af2)
  · exact cross p₀ (by dsimp [p₀,N];omega) (by dsimp [p₀,N];omega) s' q succ (by omega)

end Window

end BurnsideOdd.Sp12AO
