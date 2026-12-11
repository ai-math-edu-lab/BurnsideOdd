import BurnsideOdd.Tau11.LayoutKernel_final

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D Sp12U
open CLUnprep (GuardSpell11 OffC11 keep_after_core11 too_short11 onC_of_spell11 guardSpell_word11
  occ_segment)

section WinL
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
variable {m n r : ℕ}

def CoreLG (d : PWin m n r) (Lc : ℕ) : Prop :=
  ∃ p, d.pp ≤ p ∧ p+d.w.length ≤ min d.qq Lc ∧ seg d.X p (p+d.w.length)=d.w

def CrossLG (d : PWin m n r) (L A P : Wd m) (u : Wd m) : Prop :=
  ¬ CLJOINT.Reader (ctxR d.T) A L → SuccAlt11 (ctxR d.T) A P.length

theorem left_guardL (d : PWin m n r) (hn : 413 ≤ n) (live : d.pp < d.l₀.length) (pos : d.pp < d.qq) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ P.length+u.length ≤ d.pp ∧
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 live pos
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have qe := d.stretch.1.2.2.2.1
  have pq := d.stretch.1.2.2.1
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  exact ⟨P,u,S,tr,by omega,old ▸ FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)⟩

theorem left_one11G (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (hl0 : d.pp < d.l₀.length) {L : Wd m} (lz : L <+: d.X) (hl : CoreLG d L.length)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (la : L <+: A)
    {P u S : Wd m} (tr : Turned d.T (tieCR d.T) d.X P u S) (bf : P.length+u.length ≤ d.pp)
    (sd : S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp)) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR d.T) 58 d.X).sys (ctxR d.T))
      ((TState.ofWord (ctxR d.T) 58 A).sys (ctxR d.T)) W J J' P.length := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨p,lo,hi,sp⟩ := hl
  have wp := w_pos d hn
  have pq := d.stretch.1.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨H',-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn can
  obtain ⟨lbl, b, hlab, hb, hp⟩ := guards.1.2 hl0 (by omega)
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

theorem crossL_prepG (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fl : d.q≤d.c) (hl0 : d.pp < d.l₀.length) {L : Wd m} (lz : L <+: d.X) (hl : CoreLG d L.length)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (la : L <+: A)
    (lf : L.length ≤ d.far) :
    ∀ P u S : Wd m, Turned d.T (tieCR d.T) d.X P u S → P.length+u.length ≤ d.pp →
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) → CrossLG d L A P u := by
  intro P u S tr bf sd noR
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨p₀,lo₀,hi₀,sp₀⟩ := id hl
  have wp := w_pos d hn
  obtain ⟨R,hR⟩ := id lz
  obtain ⟨R',hR'⟩ := id la
  have hg' : (ctxR d.T).LongOcc 58 (L++R) P u S := by rw [hR]; exact tr.1
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg' (by omega)
  rw [hR'] at og
  have sp := guardSpell_word11 d.T odd hn d.stage.property.1 d.fw.2.2.2.2.1 can (fun _ h2 => guards.1.2 hl0 h2) (d.patData hn)
    lz la lo₀ hi₀ sp₀ tr bf sd og
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn can
  obtain ⟨-,frame⟩ := CLUnprep.shared_span lz la (by omega) sp₀
  have ts : (d.X.take p₀).length = p₀ := by
    have := (show p₀+d.w.length ≤ L.length by omega).trans lz.length_le
    rw [List.length_take]; omega
  have near : d.near=d.pp := by dsimp only [PWin.near];rw [max_eq_right fl];omega
  have sh := d.raw_short hn (by omega)
  rw [near] at sh
  have shUpper : S47.Short (ctxR d.T) 13 (seg A d.pp L.length) := by
    rw [← CLUnprep.common_seg lz la le_rfl]; exact sh.infix (seg_sub _ le_rfl lf)
  have sideA : S47.Short (ctxR d.T) 11 (seg A (P.length+u.length) d.pp) := by
    rw [← CLUnprep.common_seg lz la (by omega)]; exact sd
  exact succAlt_of_reader d.T hn (d.patData hn) HA og sp la.length_le frame (by rw [ts]; omega)
    (by rw [ts]; omega) bf (by omega) sideA shUpper noR

theorem anchOne_leftG (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fl : d.q≤d.c) (hl0 : d.pp < d.l₀.length) {L : Wd m} (lz : L <+: d.X) (hl : CoreLG d L.length)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (la : L <+: A)
    (cross : ∀ P u S : Wd m, Turned d.T (tieCR d.T) d.X P u S → P.length+u.length ≤ d.pp →
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) → CrossLG d L A P u) :
    CLJOINT.Reader (ctxR d.T) A L := by
  by_contra noR
  obtain ⟨p₀,lo₀,hi₀,sp₀⟩ := id hl
  have wp := w_pos d hn
  obtain ⟨P,u,S,tr,bf,sd⟩ := left_guardL d hn hl0 (by omega)
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
  have near : d.near=d.pp := by dsimp only [PWin.near];rw [max_eq_right fl];omega
  have low := pl.near_le
  have high := pl.le_far
  have len := length_pat d.Y d.w 3
  have vp := (d.patData hn).ypos
  have sh := d.raw_short hn (by omega)
  rw [near] at sh low
  obtain ⟨R,hR⟩ := id lz
  obtain ⟨R',hR'⟩ := la
  have hg' : (ctxR d.T).LongOcc 58 (L++R) P u S := by rw [hR]; exact tr.1
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg' (by omega)
  rw [hR'] at og
  obtain ⟨W,J,J',se⟩ := left_one11G d odd hn hl0 lz hl guards can ⟨R',hR'⟩ tr bf sd
  exact oriented_zero11 d.T d.stage.property.1 odd hn (d.patData hn) pl.spell low high
    (d.bounds.2.1.trans d.bounds.2.2) d.fw.2.2.2.2.1 can tr bf sd sh og
    ⟨W,J,J',se,cross P u S tr bf sd noR⟩

theorem anchZero_leftG (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fl : d.q≤d.c) (hl0 : d.pp < d.l₀.length) {L : Wd m} (lz : L <+: d.X) (hl : CoreLG d L.length)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {A D tail : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (hA : A = L ++ D ++ tail)
    (sD : S47.Short (ctxR d.T) 11 D) (nr : ¬ CLUnprep.Reads34 (ctxR d.T) (L ++ D) tail)
    (lf : L.length ≤ d.far) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have la : L <+: A := ⟨D ++ tail, by rw [hA, List.append_assoc]⟩
  exact nr (reader_reads34 ax hA sD (anchOne_leftG d odd hn fl hl0 lz hl guards can la
    (crossL_prepG d odd hn fl hl0 lz hl guards can la lf)))

end WinL

section WinR
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLUnprep (inverse_can)
open Sp12AO (SpellRef2 spell2_of_right)
variable {m n r : ℕ}

def CoreRG (d : PWin m n r) (Ec : ℕ) : Prop :=
  ∃ p, max d.pp Ec ≤ p ∧ p+d.w.length ≤ d.qq ∧ seg d.X p (p+d.w.length)=d.w

def CrossRG (d : PWin m n r) (R B P : Wd m) (u : Wd m) : Prop :=
  ¬ CLJOINT.Reader (ctxR d.T) (d.inv B) (d.inv R) → SuccAlt11 (ctxR d.T) (d.inv B) P.length

theorem guardSpell_right11G (d : CLPREP.Sp11.PWin m n r) (odd : n % 2 = 1) (hn : 413 ≤ n)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq) {B₁ F tail Uu Rr : Wd m} (hRX : d.X = Uu ++ Rr)
    (cb : B₁ ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eb : d.inv B₁ = d.inv Rr ++ F ++ tail)
    (notFrac : ∀ c ∈ (ctxR d.T).Root, ¬ FracPower c (seg d.X d.pp d.qq))
    (strictO : d.l₀.length + d.mid.length < d.qq) (hr : CoreRG d (d.X.length - Rr.length)) {Pg ug Sg Sg' : Wd m} (tr : Turned d.T (tieCR d.T) (d.inv d.X) Pg ug Sg)
    (bf : Pg.length + ug.length ≤ d.X.length - d.qq)
    (sd : S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (Pg.length + ug.length) (d.X.length - d.qq)))
    (og : (ctxR d.T).LongOcc 58 (d.inv B₁) Pg ug Sg') :
    CLUnprep.GuardSpell11 d.T (d.inv B₁) Pg.length (d.X.length - d.qq) := by
  have RXl : d.X.length = Uu.length + Rr.length := by rw [hRX, List.length_append]
  have K := ctxR_std d.T (by decide) (by omega)
  have hC := K.ax
  have ax := hC
  obtain ⟨p, lo, hi, spl⟩ := hr
  have wp : 0 < d.w.length := by
    have Dq := d.patData hn
    have := Dq.t_le; have := (hC.root_primitive _ Dq.root).length_pos; rw [ctxR_τ] at *; omega
  have qe := d.bounds.2.2
  have pq := d.stretch.1.2.2.1
  let N := d.X.length
  have hN : N = d.X.length := rfl
  have wl0 : (d.inv d.w).length = d.w.length := winv_length ..
  let p₀ := N - (p + d.w.length)
  have ee : p₀ + (d.inv d.w).length = N - p := by rw [wl0]; dsimp [N, p₀]; omega
  have s' : seg (d.inv d.X) p₀ (p₀ + (d.inv d.w).length) = d.inv d.w := by
    rw [ee, d.flipped_seg (by omega) (by omega), spl]
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv Rr <+: d.inv d.X := ⟨d.inv Uu, by rw [hRX]; exact (winv_append ..).symm⟩
  have la : d.inv Rr <+: d.inv B₁ := by
    rw [eb]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have rl : (d.inv Rr).length = Rr.length := winv_length ..
  have ixl : (d.inv d.X).length = N := winv_length ..
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨HA, -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (inverse_can d.stage.property.1 odd hn cb)
  have eqq : d.qq = d.qq := rfl
  rcases guards.2 with ⟨P, u, S, tr0, side, hpos, spellR⟩ | empty | early
  rotate_left
  · exfalso; change d.pp = d.qq at empty; omega
  · exfalso; change d.qq ≤ d.l₀.length + d.mid.length at early; omega
  have bfP : d.pp < P.length := by
    by_contra! le
    rcases hpos with h|⟨_,_,c,hc,fc⟩
    · omega
    · exact notFrac c hc (S47.frac_sub fc (seg_sub _ le le_rfl))
  obtain ⟨after, sdb⟩ := side bfP
  obtain ⟨e, A', a', vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', he, ha', hv, T2, hD⟩ := spellR bfP
  have hD' : D₁ = seg d.X d.qq P.length := by
    rcases hD with h | h
    · exact h
    · exfalso; change d.qq ≤ d.pp at h; omega
  have hX0 := tr0.1.1
  have X0len := congrArg List.length hX0
  simp only [List.length_append] at X0len
  have tr0' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr0.1, by rw [winv_length]; exact (GapMid.turned_winv d.T (by decide) (by omega) H tr0.1).mp tr0.2⟩
  have endS : (d.inv S).length + (d.inv u).length = N - P.length := by
    simp only [CLPREP.Sp11.PWin.inv, winv_length]; dsimp [N]; omega
  have bf0 : (d.inv S).length + (d.inv u).length ≤ d.X.length - d.qq := by rw [endS]; omega
  have sd0 : S47.Short (ctxR d.T) 11 (seg (d.inv d.X) ((d.inv S).length + (d.inv u).length) (d.X.length - d.qq)) := by
    rw [endS, d.flipped_seg after (by omega)]
    exact LayLarge.short_winv d.T ax (FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sdb)
  obtain ⟨eP, eu⟩ := guard_unique11 d.T hn tr.1 tr0'.1 bf bf0 sd sd0
  subst eP eu
  have eSg : Sg = d.inv P := by
    have h1 := tr.1.1
    have h2 := tr0'.1.1
    exact List.append_cancel_left (h1.symm.trans h2)
  have D := patD_inv d.T ax (d.patData hn)
  obtain ⟨l, s'', hw⟩ := D.pow
  set ee' := winv (ctxR d.T).inv (d.a₀ ++ d.a₁) with he_def
  have hee : ee' ∈ (ctxR d.T).Root := D.root
  have el : (List.replicate 11 ee').flatten.length = 11 * ee'.length := by
    rw [length_flatten_replicate]
  have wl : (d.inv d.w).length = l.length + 11 * ee'.length + s''.length := by
    show (winv (ctxR d.T).inv d.w).length = _
    rw [← hw]; simp only [List.length_append, length_flatten_replicate, ctxR_τ]
  have Xl : p₀ + (d.inv d.w).length ≤ (d.inv d.X).length := by rw [ee, ixl]; omega
  have hX := L718.eq_of_seg s' Xl
  let Pre := (d.inv d.X).take p₀ ++ l
  let Post := s'' ++ (d.inv d.X).drop (p₀ + (d.inv d.w).length)
  have hX' : d.inv d.X = Pre ++ (List.replicate 11 ee').flatten ++ Post := by
    have key : ∀ W Z : Wd m, W = l ++ (List.replicate 11 ee').flatten ++ s'' →
        (d.inv d.X).take p₀ ++ W ++ Z = ((d.inv d.X).take p₀ ++ l) ++ (List.replicate 11 ee').flatten ++ (s'' ++ Z) := by
      intro W Z hW; subst hW; simp only [List.append_assoc]
    exact hX.trans (key _ _ hw.symm)
  have Prel : Pre.length = p₀ + l.length := by
    simp only [Pre, List.length_append, List.length_take, ixl]; dsimp [p₀, N]; omega
  have hX₁ := tr.1.1
  have gl : (d.inv S).length + (d.inv u).length ≤ Pre.length := by
    rw [endS, Prel]; dsimp [p₀, N]; omega
  obtain ⟨Q, hPre, hSQ⟩ := Sp12AO.split_left
    (show (d.inv S ++ d.inv u) ++ Sg = Pre ++ ((List.replicate 11 ee').flatten ++ Post) by
      rw [← hX₁, hX']; simp only [List.append_assoc]) (by simp only [List.length_append]; omega)
  have pX : Pre ++ (List.replicate 11 ee').flatten <+: d.inv d.X := ⟨Post, by rw [hX', List.append_assoc]⟩
  have pL : Pre ++ (List.replicate 11 ee').flatten <+: d.inv Rr :=
    List.prefix_of_prefix_length_le pX lz (by simp only [List.length_append, Prel, el, rl]; dsimp [p₀, N]; omega)
  obtain ⟨PostA, hA'⟩ := pL.trans la
  have hA₁ := og.1
  obtain ⟨Q', hPre', hSQ'⟩ := Sp12AO.split_left
    (show (d.inv S ++ d.inv u) ++ Sg' = Pre ++ ((List.replicate 11 ee').flatten ++ PostA) by
      rw [← hA₁, ← hA']; simp only [List.append_assoc]) (by simp only [List.length_append]; omega)
  have hQQ : Q' = Q := by
    rw [hPre] at hPre'; exact (List.append_cancel_left hPre').symm
  subst hQQ
  have Ql : Q'.length = Pre.length - ((d.inv S).length + (d.inv u).length) := by
    have := congrArg List.length hPre; simp only [List.length_append] at this; omega
  have hal := (hC.root_primitive a' ha').length_pos
  obtain ⟨w₀, -, hwv⟩ := RankCtx.IsCompl.rotate_pow hv hal
  have T₀ := RankCtx.Type2.winv' (RankR.ctxR_can_winv d.T) (RankR.ctxR_tri_winv d.T) T2
  have hPX : P.length ≤ d.X.length := by omega
  have hsegP : seg d.X e P.length = P.drop e := by
    unfold S71d.seg
    rw [hX0, List.append_assoc, List.take_left' rfl]
  have hPs : P = P.take e ++ seg d.X e P.length := by rw [hsegP, List.take_append_drop]
  have hsl : (d.inv (seg d.X e P.length)).length = P.length - e := by
    rw [CLPREP.Sp11.PWin.inv, winv_length, S71d.length_seg d.X hPX]
  have hpre1 : Q' ++ (List.replicate 11 ee').flatten <+: d.inv P := by
    rw [← eSg, hSQ]; exact ⟨Post, by simp only [List.append_assoc]⟩
  have hiP : d.inv P = d.inv (seg d.X e P.length) ++ d.inv (P.take e) := by
    conv_lhs => rw [hPs]
    exact winv_append _ _ _
  have hQe : (Q' ++ (List.replicate 11 ee').flatten).length ≤ (d.inv (seg d.X e P.length)).length := by
    rw [hsl, List.length_append, el, Ql, endS, Prel]; dsimp [p₀, N]
    have := wl; rw [wl0] at this; omega
  have hpre2 : Q' ++ (List.replicate 11 ee').flatten <+: d.inv (seg d.X e P.length) :=
    List.prefix_of_prefix_length_le hpre1 (by rw [hiP]; exact List.prefix_append _ _) hQe
  obtain ⟨W₀, hW₀⟩ := hpre2.trans (List.prefix_append _ (d.inv A'))
  have hSr : winv (ctxR d.T).inv (A' ++ seg d.X e P.length) = Q' ++ (List.replicate 11 ee').flatten ++ W₀ := by
    rw [hW₀, winv_append]
  rw [hSr] at T₀
  have E₂l : (winv (ctxR d.T).inv D₁).length = P.length - d.qq := by
    rw [winv_length, hD', S71d.length_seg d.X hPX]
  obtain ⟨-, x, k₀, y, bg, eu, og'⟩ := TState.ofWord_occ_of_long K.ax HA og
  obtain ⟨-, hbg, fbg, hkbg⟩ := occAux_data _ _ _ og'
  have hbd := TState.ofWord_bounded K.ax HA _ (occAux_mem _ _ _ og') _ _ _ _ _ _ og'
  have hs := TState.ofWord_invG K.ax HA
  obtain ⟨-, yp, cl, hi'⟩ := hs
  obtain ⟨c, hcore⟩ := occAux_coreG hC _ [] _ yp cl hi' og'
  have hAc : (d.inv S ++ x) ++ k₀ ++ (y ++ Sg') ∈ (ctxR d.T).Can := by
    rw [show (d.inv S ++ x) ++ k₀ ++ (y ++ Sg') = d.inv S ++ (x ++ k₀ ++ y) ++ Sg' by simp only [List.append_assoc],
      ← eu, ← hA₁]; exact HA.can
  obtain ⟨P₁, S₁, a, v, L'', D₁', D₂', D₃', v'', E₁', E₂', E₃', R'', hP₁, hS₁, -, -, ha, hv2, h1', h2', T3,
    -, -, -, -, hv'⟩ := hC.turnG K.τS hAc hcore
  have eP₁ : P₁ = d.inv S := (List.append_cancel_right hP₁).symm
  have eS₁ : S₁ = Sg' := (List.append_cancel_left hS₁).symm
  rw [eP₁, eS₁] at T3
  rw [← eu] at hv2 h1' h2'
  have ul : (d.inv u).length = (x ++ k₀ ++ y).length := by rw [eu]
  rw [ctxR_S, ctxR_τ] at hbd
  have T3' : (ctxR d.T).Type2 (d.inv S) (Q' ++ (List.replicate 11 ee').flatten ++ PostA) v L'' D₁' D₂' D₃' v''
      E₁' E₂' E₃' R'' := by rw [hSQ'] at T3; simpa only [List.append_assoc] using T3
  have hAm : d.inv S ++ d.inv u ++ (Q' ++ (List.replicate 11 ee').flatten ++ PostA) ∈ (ctxR d.T).Can := by
    rw [show d.inv S ++ d.inv u ++ (Q' ++ (List.replicate 11 ee').flatten ++ PostA) = d.inv B₁ by
      rw [hA₁, hSQ']; simp only [List.append_assoc, ctxR_τ]]
    exact HA.can
  have hvv : (ctxR d.T).IsCompl (winv (ctxR d.T).inv (a'.rotate u.length)) ([] ++ d.inv u)
      (winv (ctxR d.T).inv vv) := ⟨vv, by simpa using hwv, rfl⟩
  obtain ⟨K', vm, hQ, Tm, hvm⟩ := Sp12AZ.mixed_spell hC rfl hee hAm hbg (by rw [eu]; exact fbg)
    (by rw [ul]; simp only [List.length_append]; rw [ctxR_τ] at hkbg ⊢; omega)
    (by rw [ul, ctxR_S, ctxR_τ]; omega)
    (List.nil_append (d.inv u)).symm (by rw [ul, ctxR_τ]; simp only [List.length_append]; rw [ctxR_τ] at hkbg; omega)
    (hC.root_inv _ (hC.root_rotate a' ha' _)) hvv
    (by simp only [List.nil_append, ctxR_S, ctxR_τ]; rw [ul]; omega) T₀
    (by rw [E₂l, Ql, endS, Prel]; dsimp [p₀, N]; omega) ha hv2 T3'
  have Tm' : (ctxR d.T).Type2 (d.inv S) Sg' v L'' D₁' D₂' D₃' vm (winv (ctxR d.T).inv D₂)
      (winv (ctxR d.T).inv D₁) (winv (ctxR d.T).inv D₃) (K' ++ GapMid.pw ee' (ctxR d.T).τ ++ PostA) := by
    rw [hSQ']; simp only [List.append_assoc] at Tm ⊢; exact Tm
  have hv₂ : (ctxR d.T).IsCompl a (x ++ k₀ ++ y) v := by rw [← eu]; exact hv2
  have word := TState.step_word_of_occ hC K.S1 K.Sle K.τS _ (TState.ofWord_invG K.ax HA) og' ha hv₂
  refine ⟨a, d.inv u, v, d.inv S, Sg', L'', D₁', D₂', D₃', vm, winv (ctxR d.T).inv D₂,
    winv (ctxR d.T).inv D₁, winv (ctxR d.T).inv D₃, K' ++ GapMid.pw ee' (ctxR d.T).τ ++ PostA,
    og, rfl, ha, hv2, h1', h2', Tm', hvm, ?_, ?_⟩
  · change ((TState.ofWord (ctxR d.T) 58 (d.inv B₁)).step (ctxR d.T) (d.inv S).length).word = _
    rw [word, Tm'.hres]
  · rw [E₂l, endS]; omega

theorem right_guardS11G (d : PWin m n r) (hn : 413 ≤ n) {Ec : ℕ} (hr : CoreRG d Ec) {P u : Wd m}
    (hpos : d.qq ≤ P.length ∨ (P.length ≤ d.qq ∧ d.qq ≤ P.length + u.length ∧
      ∃ c ∈ (RankR.ctxR d.T).Root, FracPower c (seg d.X P.length d.qq))) : d.pp < P.length := by
  obtain ⟨p₀,lo₀,hi₀,sp₀⟩ := hr
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have pos := w_pos d hn
  have len := length_pat d.Y d.w 0
  have lo' := pl.near_le
  have hi' := pl.le_far
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  rcases hpos with h|⟨_,_,c,hc,fc⟩
  · have pq := d.stretch.1.2.2.1
    omega
  · by_contra! bad
    apply CLPREP.Sp11.not_fraction ax (d.patData hn) (by decide : 1 ≤ 3) hc
    rw [← pl.spell]
    exact S47.frac_sub fc (seg_sub _ (by omega) (by omega))

theorem right_one2_11G (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {Uu Rr : Wd m} (hRX : d.X = Uu ++ Rr) (strictO : d.l₀.length + d.mid.length < d.qq) (hr : CoreRG d (d.X.length - Rr.length))
    {B : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (rb : Rr <:+ B) {P u S : Wd m}
    (tr : Turned d.T (tieCR d.T) (d.inv d.X) P u S) (bf : P.length+u.length ≤ d.X.length-d.qq)
    (spell : ∀ p₀ : ℕ, d.X.length-d.qq ≤ p₀ → p₀+d.w.length ≤ d.X.length-d.pp →
      seg (d.inv d.X) p₀ (p₀+d.w.length) = d.inv d.w →
      SpellRef2 (ctxR d.T) u S (p₀-(P.length+u.length)) (p₀+d.w.length-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR d.T) 58 (d.inv d.X)).sys (ctxR d.T))
      ((TState.ofWord (ctxR d.T) 58 (d.inv B)).sys (ctxR d.T)) W J J' P.length := by
  have RXl : d.X.length = Uu.length + Rr.length := by rw [hRX, List.length_append]
  obtain ⟨p,lo,hi,spl⟩ := hr
  have D := d.patData hn
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have qe := d.bounds.2.2
  let N := d.X.length
  have wl : (d.inv d.w).length = d.w.length := winv_length ..
  let p₀ := N-(p+d.w.length)
  have ee : p₀+(d.inv d.w).length=N-p := by rw [wl];dsimp [N,p₀];omega
  have s' : seg (d.inv d.X) p₀ (p₀+d.w.length)=d.inv d.w := by
    rw [← wl,ee,d.flipped_seg (by omega) (by omega),spl]
  have s2 : seg (d.inv d.X) p₀ (p₀+(d.inv d.w).length)=d.inv d.w := by rw [wl]; exact s'
  have anc := d.fw.2.2.2.2.2.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv Rr <+: d.inv d.X := ⟨d.inv Uu, by rw [hRX]; exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := rb
  have la : d.inv Rr <+: d.inv B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv Rr).length=Rr.length := winv_length ..
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc'
  obtain ⟨H',-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (CLUnprep.inverse_can d.stage.property.1 odd hn can)
  have lo' : d.X.length-d.qq ≤ p₀ := by dsimp [p₀,N];omega
  have hi' : p₀+d.w.length ≤ d.X.length-d.pp := by dsimp [p₀,N];omega
  exact shared_spell2_11 d.T hn (patD_inv d.T ax D) s2 lz la (by rw [ee,rl];dsimp [N];omega) H H' tr.1
    (by omega) (by rw [wl]; exact spell p₀ lo' hi' s')

theorem right_one11G (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {Uu Rr : Wd m} (hRX : d.X = Uu ++ Rr) (strictO : d.l₀.length + d.mid.length < d.qq) (hr : CoreRG d (d.X.length - Rr.length))
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq) :
    ∃ Pg ug Sg : Wd m, Turned d.T (tieCR d.T) (d.inv d.X) Pg ug Sg ∧
      Pg.length+ug.length ≤ d.X.length-d.qq ∧
      S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (Pg.length+ug.length) (d.X.length-d.qq)) ∧
      ∀ B : Wd m, B ∈ (rankData d.T (tieCR d.T) d.dec).Can → Rr <:+ B →
        ∃ W J J', SharedEnd ((TState.ofWord (ctxR d.T) 58 (d.inv d.X)).sys (ctxR d.T))
          ((TState.ofWord (ctxR d.T) 58 (d.inv B)).sys (ctxR d.T)) W J J' Pg.length := by
  have RXl : d.X.length = Uu.length + Rr.length := by rw [hRX, List.length_append]
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨p₁,lo₁,hi₁,sp₁⟩ := id hr
  have wp := w_pos d hn
  have len0 := length_pat d.Y d.w 0
  have pq := d.stretch.1.2.2.1
  have qe := d.stretch.1.2.2.2.1
  rcases guards.2 with ⟨Pg, ug, Sg, tr, side, hpos, spellR⟩ | empty | early
  · have bfP : d.pp < Pg.length := right_guardS11G d hn hr hpos
    obtain ⟨after, sdb⟩ := side bfP
    obtain ⟨e, A', a', vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', he, ha', hv, T2, hD⟩ := spellR bfP
    have hD' : D₁ = seg d.X d.qq Pg.length := by
      rcases hD with h | h
      · exact h
      · exfalso; omega
    have hX := tr.1.1
    have Xlen := congrArg List.length hX
    simp only [List.length_append] at Xlen
    obtain ⟨-, hM, b₁, hb₁, hfb₁, hθ⟩ := tr.1
    have e1 : a'.length = b₁.length := ax.root_length_eq hb₁ ha' hfb₁ (IsCompl.fracPower hv)
      (by rw [ctxR_τ]; omega)
    have hsemi := H.semi' Pg ug Sg b₁ hX hM hb₁ hfb₁ hθ
    rw [ctxR_S, ctxR_τ] at hsemi
    have hk : ((ctxR d.T).τ + 1) * a'.length ≤ ug.length := by rw [ctxR_τ, e1]; omega
    have hbd : ug.length + (2 * (ctxR d.T).S + (ctxR d.T).τ + 1) * a'.length ≤ (ctxR d.T).n * a'.length := by
      rw [ctxR_S, ctxR_τ, e1]
      omega
    have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv Sg) (d.inv ug) (d.inv Pg) :=
      ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
    let N := d.X.length
    have endS : (d.inv Sg).length+(d.inv ug).length=N-Pg.length := by
      simp only [PWin.inv,winv_length];dsimp [N];omega
    have bf' : (d.inv Sg).length+(d.inv ug).length ≤ d.X.length-d.qq := by rw [endS];omega
    have sd' : S47.Short (ctxR d.T) 11 (seg (d.inv d.X) ((d.inv Sg).length+(d.inv ug).length) (d.X.length-d.qq)) := by
      rw [endS,d.flipped_seg after (by omega)]
      exact LayLarge.short_winv d.T ax (FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sdb)
    refine ⟨d.inv Sg, d.inv ug, d.inv Pg, tr', bf', sd', fun B can rb => ?_⟩
    exact right_one2_11G d odd hn hRX strictO hr can rb tr' bf' (fun p₀ lo' hi' _ => by
      rw [endS]
      exact spell2_of_right ax (RankR.ctxR_can_winv d.T) (RankR.ctxR_tri_winv d.T) hX ha' hv T2
        hD' (by omega) after hk hbd (by omega) (by omega))
  · exfalso; omega
  · exfalso; omega

theorem crossR_prepG (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fr : d.b≤d.ev) {Uu Rr : Wd m} (hRX : d.X = Uu ++ Rr) (strictO : d.l₀.length + d.mid.length < d.qq) (hr : CoreRG d (d.X.length - Rr.length))
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {B : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (rb : Rr <:+ B)
    (mf : d.near ≤ d.X.length - Rr.length) :
    ∀ P u S : Wd m, Turned d.T (tieCR d.T) (d.inv d.X) P u S →
      P.length+u.length ≤ d.X.length-d.qq →
      S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (P.length+u.length) (d.X.length-d.qq)) →
      CrossRG d Rr B P u := by
  have RXl : d.X.length = Uu.length + Rr.length := by rw [hRX, List.length_append]
  intro P u S tr bf sd noR
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨p,lo,hi,spl⟩ := id hr
  have wp := w_pos d hn
  have D := d.patData hn
  have qe := d.bounds.2.2
  have pq := d.stretch.1.2.2.1
  let N := d.X.length
  have wl : (d.inv d.w).length = d.w.length := winv_length ..
  let p₀ := N-(p+d.w.length)
  have ee : p₀+(d.inv d.w).length=N-p := by rw [wl];dsimp [N,p₀];omega
  have s' : seg (d.inv d.X) p₀ (p₀+(d.inv d.w).length)=d.inv d.w := by
    rw [ee,d.flipped_seg (by omega) (by omega),spl]
  have anc := d.fw.2.2.2.2.2.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv Rr <+: d.inv d.X := ⟨d.inv Uu, by rw [hRX]; exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := id rb
  have la : d.inv Rr <+: d.inv B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv Rr).length=Rr.length := winv_length ..
  obtain ⟨R,hR⟩ := id lz
  obtain ⟨R',hR'⟩ := id la
  have hg2 : (ctxR d.T).LongOcc 58 (d.inv Rr++R) P u S := by rw [hR]; exact tr.1
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg2 (by rw [rl]; omega)
  rw [hR'] at og
  have notFrac : ∀ c ∈ (ctxR d.T).Root, ¬ FracPower c (seg d.X d.pp d.qq) := by
    intro c hc fc
    obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
    have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
    have low := pl.near_le
    have high := pl.le_far
    obtain ⟨ppf,fe,qe'⟩ := d.bounds
    apply CLPREP.Sp11.not_fraction ax D (by decide : 1 ≤ 3) hc
    rw [← pl.spell]
    exact S47.frac_sub fc (seg_sub _ (by omega) (by omega))
  have eb : d.inv B = d.inv Rr ++ [] ++ d.inv g' := by
    rw [← hg']; simp [CLPREP.Sp11.PWin.inv, winv_append]
  have sp := guardSpell_right11G d odd hn guards hRX can eb notFrac strictO hr tr bf sd og
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (CLUnprep.inverse_can d.stage.property.1 odd hn can)
  have room : p₀+(d.inv d.w).length ≤ (d.inv Rr).length := by rw [ee, rl]; dsimp [N]; omega
  obtain ⟨-,frame⟩ := CLUnprep.shared_span lz la room s'
  have ts : ((d.inv d.X).take p₀).length = p₀ := by
    rw [List.length_take, winv_length]; dsimp [p₀, N]; omega
  have far : d.far=d.qq := by dsimp only [PWin.far];rw [min_eq_right (show d.b≤d.ev by omega)];dsimp [PWin.b];omega
  have sh := d.raw_short hn (by omega)
  rw [far] at sh
  have band : S47.Short (ctxR d.T) 13 (seg (d.inv d.X) (N-d.qq) (N-d.near)) := by
    rw [d.flipped_seg (by omega) qe];exact LayLarge.short_winv d.T ax sh
  have shUpper : S47.Short (ctxR d.T) 13 (seg (d.inv B) (d.X.length-d.qq) (d.inv Rr).length) := by
    rw [← CLUnprep.common_seg lz la le_rfl]; exact band.infix (seg_sub _ le_rfl (by rw [rl]; dsimp [N]; omega))
  have sideA : S47.Short (ctxR d.T) 11 (seg (d.inv B) (P.length+u.length) (d.X.length-d.qq)) := by
    rw [← CLUnprep.common_seg lz la (by rw [rl]; omega)]; exact sd
  exact succAlt_of_reader d.T hn (patD_inv d.T ax D) HA og sp la.length_le frame
    (by rw [ts]; dsimp [p₀, N]; omega) (by rw [ts, wl]; rw [rl]; dsimp [p₀, N]; omega) bf
    (by rw [rl]; omega) sideA shUpper noR

theorem anchOne_rightG (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fr : d.b≤d.ev) {Uu Rr : Wd m} (hRX : d.X = Uu ++ Rr) (strictO : d.l₀.length + d.mid.length < d.qq) (hr : CoreRG d (d.X.length - Rr.length))
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {B : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (rb : Rr <:+ B)
    (cross : ∀ P u S : Wd m, Turned d.T (tieCR d.T) (d.inv d.X) P u S →
      P.length+u.length ≤ d.X.length-d.qq →
      S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (P.length+u.length) (d.X.length-d.qq)) →
      CrossRG d Rr B P u) :
    CLJOINT.Reader (ctxR d.T) (d.inv B) (d.inv Rr) := by
  have RXl : d.X.length = Uu.length + Rr.length := by rw [hRX, List.length_append]
  by_contra noR
  obtain ⟨Pg, ug, Sg, tr', bf', sd', shared⟩ := right_one11G d odd hn hRX strictO hr guards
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
  obtain ⟨R,hR⟩ : d.inv Rr <+: d.inv d.X := ⟨d.inv Uu, by rw [hRX]; exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := rb
  obtain ⟨R',hR'⟩ : d.inv Rr <+: d.inv B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv Rr).length=Rr.length := winv_length ..
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  have hg2 : (ctxR d.T).LongOcc 58 (d.inv Rr++R) Pg ug Sg := by
    rw [hR]; exact tr'.1
  obtain ⟨p₁,lo₁,hi₁,sp₁⟩ := id hr
  have wp := w_pos d hn
  have len0 := length_pat d.Y d.w 0
  have hlt : Pg.length+ug.length < (d.inv Rr).length := by
    rw [rl]; omega
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg2 hlt
  rw [hR'] at og
  have band : S47.Short (ctxR d.T) 13 (seg (d.inv d.X) (N-d.qq) (N-d.near)) := by
    rw [d.flipped_seg (by omega) qe];exact LayLarge.short_winv d.T ax sh
  exact oriented_zero11 d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' (raw:=N-d.qq) (far:=N-d.near)
    (by dsimp [p',N];omega) (by rw [ee];omega) (by rw [winv_length];dsimp [N];omega)
    sc' (CLUnprep.inverse_can d.stage.property.1 odd hn can) tr' bf' sd' band og
    ⟨W,J,J',se,cross Pg ug Sg tr' bf' sd' noR⟩

theorem anchZero_rightG (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fr : d.b≤d.ev) {Uu Rr : Wd m} (hRX : d.X = Uu ++ Rr) (strictO : d.l₀.length + d.mid.length < d.qq) (hr : CoreRG d (d.X.length - Rr.length))
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {B F tail : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can)
    (hB : d.inv B = d.inv Rr ++ F ++ tail) (sF : S47.Short (ctxR d.T) 11 F)
    (nr : ¬ CLUnprep.Reads34 (ctxR d.T) (d.inv Rr ++ F) tail)
    (mf : d.near ≤ d.X.length - Rr.length) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have rb : Rr <:+ B := by
    have h := congrArg (winv (ctxR d.T).inv) hB
    simp only [CLPREP.Sp11.PWin.inv, winv_winv ax.inv_inv, winv_append] at h
    exact ⟨winv (ctxR d.T).inv tail ++ winv (ctxR d.T).inv F, by rw [h]; simp only [List.append_assoc]⟩
  exact nr (reader_reads34 ax hB sF (anchOne_rightG d odd hn fr hRX strictO hr guards can rb
    (crossR_prepG d odd hn fr hRX strictO hr guards can rb mf)))

end WinR

end BurnsideOdd.CLK7
