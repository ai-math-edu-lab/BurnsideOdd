import BurnsideOdd.Tau11.LayoutPrepared_sp11_window
import BurnsideOdd.Tau11.LayoutUnprepared_arms
import BurnsideOdd.Tau11.LayoutProtected_core

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X
open CLUnprep (arm_test inverse_can Reads34 guard_entry_bound11 occ_segment)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin

section Tests
variable {m n r : ℕ}

noncomputable abbrev ol (d : PWin m n r) : ℕ := CLUnprep.outer (d.c<d.q) d.leftEnd
noncomputable abbrev orr (d : PWin m n r) : ℕ := CLUnprep.outer (d.ev<d.b) d.rightEnd

theorem left_escape (d : PWin m n r) (hn : 413≤n) (anch : ¬ d.c<d.q) (live : d.pp<d.l₀.length) (pos : d.pp<d.qq)
    {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 d.X b v) (hb : b<d.pp) (he : d.pp<b+v.length)
    (hf : b+v.length ≤ d.far) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have nearpp : d.near = d.pp := by dsimp [near]; omega
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 live pos
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  have sd : S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) :=
    old ▸ FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)
  have g : OccAt (ctxR d.T) 58 d.X P.length u := ⟨P,S,tr.1,rfl⟩
  have ee := oc.end_le
  obtain ⟨c,hc,fc,big⟩ := oc.root
  by_cases bf : b < P.length
  · have := oc.lt_end ax (by change 12≤58;decide) g bf; omega
  by_cases same : b=P.length
  · subst b; have e := oc.unique g; rw [e] at he; omega
  have band := d.raw_short hn (by omega)
  rw [nearpp] at band
  have ws : S47.Short (ctxR d.T) (11+13) (seg d.X (P.length+u.length) (b+v.length)) := by
    rw [←GapMid.seg_append d.X (by omega : P.length+u.length ≤ d.pp) he.le ee]
    exact sd.append (band.infix (seg_sub _ le_rfl hf))
  rw [L718.seg_eq_win] at ws
  have := guard_entry_bound11 d.T ax g oc (by omega) hc fc ws le_rfl ee
  omega

theorem right_escape (d : PWin m n r) (hn : 413≤n) (anch : ¬ d.ev<d.b) {K p : ℕ} (one : 1 ≤ K)
    (pl : PWin.Placement d K p) (room : p+(Pat d.Y d.w K).length ≤ d.l₀.length)
    {t : ℕ} (other : PWin.Placement d 0 t) (after : d.l₀.length+d.mid.length ≤ t)
    {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 d.X b v) (hb : d.near≤b) (hbl : b≤d.l₀.length)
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
  have ot := other.le_far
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

theorem flippedSeg (d : PWin m n r) {i e : ℕ} (ord : i≤e) (stop : e≤d.X.length) :
    seg (d.inv d.X) (d.X.length-e) (d.X.length-i)=d.inv (seg d.X i e) := by
  rw [LayLarge.seg_winv _ _ (by omega) (by omega),
    show d.X.length-(d.X.length-i)=i by omega,show d.X.length-(d.X.length-e)=e by omega]

end Tests

end BurnsideOdd.CLPROT
