import BurnsideOdd.Tau11.LayoutUnprepared_anch_core

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

namespace UWin
variable {m n r : ℕ} (d : UWin m n r)

def BlockR : Prop :=
  (¬ d.ev<d.b ∧ d.l₀.length+d.mid.length < d.qq) ∨ (d.ev<d.b ∧ 2 ≤ d.nr)

theorem right_escape' (hn : 413≤n) (anch : ¬ d.ev<d.b) {K p : ℕ} (one : 1 ≤ K)
    (pl : d.Placement K p) (room : p+(Pat d.Y d.w K).length ≤ d.l₀.length)
    (beyond : d.l₀.length+d.mid.length < d.qq)
    {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 d.X b v) (hb : d.near≤b) (hbl : b≤d.l₀.length)
    (hfar : d.far<b+v.length) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData hn
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have pq := d.stretch.1.2.2.1
  have farq : d.far = d.qq := by dsimp only [UWin.far,UWin.b,UWin.c,UWin.ev] at *; omega
  have len := length_pat d.Y d.w K
  have ypos := D.ypos
  have pk := Nat.le_mul_of_pos_left d.Y.length (show 0<K by omega)
  have lo := pl.near_le
  have en := pl.le_far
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
      · apply not_fraction ax D one hc'
        rw [← pl.spell]
        exact S47.frac_sub fc' (seg_sub _ (by omega) (by omega))
  all_goals omega

theorem right_block (hn : 413≤n) (blk : d.BlockR) {K p : ℕ} (one : 1 ≤ K)
    (pl : d.Placement K p) (room : p+(Pat d.Y d.w K).length ≤ d.l₀.length)
    {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 d.X b v) (hb : d.near≤b) (hbl : b≤d.l₀.length)
    (hfar : d.far<b+v.length) : False := by
  rcases blk with ⟨anch,beyond⟩|⟨clip,two⟩
  · exact d.right_escape' hn anch one pl room beyond oc hb hbl hfar
  · have ax := (hyps d.T (by omega) (by decide) (by omega)).1
    obtain ⟨t,other,after⟩ := d.right_place hn two
    have ot := other.le_far
    exact two_marks_excl d.T ax (d.patData hn) other.spell oc (by omega) (by omega)

theorem left_facing_at (hn : 413≤n) (anch : ¬ d.c<d.q) {K p : ℕ} (pl : d.Placement K p)
    (room : p+(Pat d.Y d.w K).length ≤ d.l₀.length) {e : ℕ} (pe : d.pp ≤ e) (ee : e ≤ d.qq) :
    LayoutAnchors.Facing d.T d.X (d.X.take d.pp) (seg d.X d.pp e) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData hn
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have len := length_pat d.Y d.w K
  have wp : 0 < d.w.length := by
    have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
  have lo := pl.near_le
  have en := pl.le_far
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc
  have fac := LayoutAnchors.left_facing d.T hn H d.guards.1.2 (List.take_prefix d.pp d.X)
    (by rw [List.length_take]; omega) (by omega) (by omega) qe
  exact facing_mono' d.T fac (by rw [GapMid.length_seg _ (by omega) qe, GapMid.length_seg _ pe (by omega)]; omega)

theorem anch_three_left (odd : n%2=1) (hn : 413≤n) {A₁ B₁ : Wd m} (sel : d.Selected A₁ B₁)
    (anch : ¬ d.c<d.q) (three : 3 ≤ d.nl) (blk : d.BlockR) : False := by
  obtain ⟨ca,cb,hL,hE,hR⟩ := sel
  obtain ⟨ea,eb,ds,fs⟩ := selected_spell d.T hn ca cb hL hR
  obtain ⟨l0,_,r0⟩ := d.anchor
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData hn
  obtain ⟨p,pl,room⟩ := d.left_place hn (K:=2) (by omega)
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have nearpp : d.near = d.pp := by dsimp [near]; omega
  have len := length_pat d.Y d.w 2
  have yp := D.ypos
  have lo := pl.near_le
  have en := pl.le_far
  have lx : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  have la : d.l₀ <+: A₁ := by
    rw [ea, ← l0]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have band := d.raw_short hn (by omega)
  rw [nearpp] at band
  have fac := d.left_facing_at hn anch pl room (e:=min d.far d.l₀.length) (by omega) (by omega)
  apply anch_three_core d.T d.stage.property.1 odd hn d.fw.2.2.2.2.1 ca fac D lx la pl.spell
    (by omega) (by omega) (min_le_right _ _) (min_le_left _ _) (by omega) band
  intro b v oc h1 h2 h3
  exact d.right_block hn blk (by norm_num) pl room oc (by omega) (by omega) h3

end UWin
end BurnsideOdd.CLUnprep
