import BurnsideOdd.Tau11.LayoutUnprepared_kernel_succ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D

namespace UWin
variable {m n r : ℕ} (d : UWin m n r)

theorem guardSpell_right11 (odd : n % 2 = 1) (hn : 413 ≤ n) {B₁ F tail : Wd m}
    (cb : B₁ ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eb : d.inv B₁ = d.inv d.r₀ ++ F ++ tail)
    (notFrac : ∀ c ∈ (ctxR d.T).Root, ¬ FracPower c (seg d.X d.pp d.qq))
    (hr : 0 < d.nr) {Pg ug Sg Sg' : Wd m} (tr : Turned d.T (tieCR d.T) (d.inv d.X) Pg ug Sg)
    (bf : Pg.length + ug.length ≤ d.X.length - d.qq)
    (sd : S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (Pg.length + ug.length) (d.X.length - d.qq)))
    (og : (ctxR d.T).LongOcc 58 (d.inv B₁) Pg ug Sg') :
    GuardSpell11 d.T (d.inv B₁) Pg.length (d.X.length - d.qq) := by
  have K := ctxR_std d.T (by decide) (by omega)
  have hC := K.ax
  have ax := hC
  obtain ⟨p, lo, hi, spl⟩ := d.right_span hn (K := 0) hr
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi spl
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
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_, by rw [hZ]; exact (winv_append ..).symm⟩
  have la : d.inv d.r₀ <+: d.inv B₁ := by
    rw [eb]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have rl : (d.inv d.r₀).length = d.r₀.length := winv_length ..
  have ixl : (d.inv d.X).length = N := winv_length ..
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨HA, -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (inverse_can d.stage.property.1 odd hn cb)
  have eqq : d.qq = d.qq := rfl
  rcases d.guards.2 with ⟨P, u, S, tr0, side, hpos, spellR⟩ | empty | early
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
    simp only [UWin.inv, winv_length]; dsimp [N]; omega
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
  have pL : Pre ++ (List.replicate 11 ee').flatten <+: d.inv d.r₀ :=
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
    rw [UWin.inv, winv_length, S71d.length_seg d.X hPX]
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

theorem anch_one_right (odd : n%2=1) (hn : 413≤n) {A₁ B₁ : Wd m} (sel : d.Selected A₁ B₁)
    (anch : ¬ d.ev<d.b) (one : 1 ≤ d.nr) (vis : 1 ≤ d.nl) : d.readR A₁ B₁ := by
  by_contra noRead
  obtain ⟨ca,cb,hL,hE,hR⟩ := sel
  obtain ⟨ea,eb,ds,fs⟩ := selected_spell d.T hn ca cb hL hR
  obtain ⟨l0,m0,r0⟩ := d.anchor
  rw [← r0] at eb
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have Dp := d.patData hn
  have wp : 0 < d.w.length := by
    have := Dp.t_le; have := (ax.root_primitive _ Dp.root).length_pos; rw [ctxR_τ] at *; omega
  obtain ⟨p,pl,after⟩ := d.right_place hn (K:=0) one
  obtain ⟨t,other,room⟩ := d.left_place hn (K:=0) vis
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have pq := d.stretch.1.2.2.1
  have farq : d.far = d.qq := by dsimp only [UWin.far,UWin.b,UWin.c,UWin.ev] at *; omega
  have len0 := length_pat d.Y d.w 0
  have len3 := length_pat d.Y d.w 3
  have p0 : Pat d.Y d.w 0 = d.w := by simp [GapMid.Pat, GapMid.pw]
  have lo := pl.near_le
  have en := pl.le_far
  have ot := other.near_le
  have spw : seg d.X p (p+d.w.length) = d.w := by
    have := pl.spell; rw [p0] at this; exact this
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc
  have hZ := d.fw.2.2.2.2.2.1.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  obtain ⟨g4,hg,g1,g2⟩ := d.pwin.raw_four hn
  obtain ⟨p4, pl4⟩ : ∃ p4, CLPREP.Sp11.PWin.Placement d.pwin 3 p4 :=
    ⟨_, d.pwin.grid_place hn (j:=g4) (K:=3) (by omega) g1 g2⟩
  have low4 := pl4.near_le
  have high4 := pl4.le_far
  have sp4 := pl4.spell
  change d.near ≤ p4 at low4
  change p4 + (Pat d.Y d.w 3).length ≤ d.far at high4
  change seg d.X p4 (p4 + (Pat d.Y d.w 3).length) = Pat d.Y d.w 3 at sp4
  have notFrac : ∀ c ∈ (ctxR d.T).Root, ¬ FracPower c (seg d.X d.pp d.qq) := fun c hc f =>
    not_fraction ax Dp (by norm_num : 1 ≤ 3) hc
      (by rw [← sp4]; exact S47.frac_sub f (seg_sub _ (by omega) (by omega)))
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have D' := patD_inv d.T ax Dp
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [← Dp.eq] at h
    rw [← h];exact winv_winv ax.inv_inv _
  have sl (k : ℕ) : (Pat Y' w' k).length = (Pat d.Y d.w k).length := by rw [← flip, winv_length]
  have wl : w'.length=d.w.length := winv_length ..
  have xl : (d.inv d.X).length = d.X.length := winv_length ..
  have xl' : (winv (ctxR d.T).inv d.X).length = d.X.length := winv_length ..
  have rl : (d.inv d.r₀).length = d.r₀.length := winv_length ..
  have rl' : (winv (ctxR d.T).inv d.r₀).length = d.r₀.length := winv_length ..
  have wl' : (winv (ctxR d.T).inv d.w).length = d.w.length := wl
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  have la : d.inv d.r₀ <+: d.inv B₁ := by
    change winv (ctxR d.T).inv d.r₀ <+: winv (ctxR d.T).inv B₁
    rw [eb]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  have H' := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc'
  have cb' := inverse_can d.stage.property.1 odd hn cb
  obtain ⟨HA, -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn cb'
  have fac0 := right_facing' d.T hn H d.guards.2 (List.take_prefix (d.X.length-d.qq) (d.inv d.X))
    (by rw [List.length_take, winv_length]; omega) (by omega) (by omega) notFrac
  rw [show winv (ctxR d.T).inv (seg d.X d.pp d.qq) = seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-d.pp)
    from (d.flipped_seg (by omega) qe).symm] at fac0
  have fac := facing_mono' d.T fac0 (raw' := seg (d.inv d.X) (d.X.length-d.qq) (d.inv d.r₀).length)
    (by rw [GapMid.length_seg _ (by omega) (by omega), GapMid.length_seg _ (by omega) (by omega)]; omega)
  obtain ⟨P,u,S,Dg,tr,gg,dsg,ref⟩ := fac
  have gl' := congrArg List.length gg
  simp only [List.length_append, List.length_take] at gl'
  have bf : P.length+u.length ≤ d.X.length-d.qq := by omega
  have dseg : seg (d.inv d.X) (P.length+u.length) (d.X.length-d.qq) = Dg := by
    show ((d.inv d.X).take (d.X.length-d.qq)).drop (P.length+u.length) = Dg
    rw [gg]; exact List.drop_left' (by simp)
  have sd : S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (P.length+u.length) (d.X.length-d.qq)) := by
    rw [dseg]; exact dsg
  have sh := LayLarge.short_winv d.T ax (d.raw_short hn (by omega))
  change S47.Short (ctxR d.T) 13 (d.inv _) at sh
  rw [← d.flipped_seg (by omega : d.near ≤ d.far) (fe.trans qe), farq] at sh
  have reach : (d.inv d.r₀).length ≤ d.X.length - d.near := by rw [rl]; omega
  have s' : seg (d.inv d.X) (d.X.length-(p+d.w.length)) (d.X.length-(p+d.w.length)+w'.length) = w' := by
    rw [show d.X.length-(p+d.w.length)+w'.length = d.X.length-p by rw [wl]; omega,
      d.flipped_seg (by omega) (by omega), spw]
  have lo' : d.X.length - d.qq ≤ d.X.length-(p+d.w.length) := by omega
  have hz : (d.inv d.X).take (d.X.length-d.qq) ++ seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-(p+d.w.length)) ++ w'
      = (d.inv d.X).take (d.X.length-(p+d.w.length)+w'.length) := by
    rw [take_seg (d.inv d.X) lo' (by omega)]
    conv_lhs => rw [← s']
    exact take_seg (d.inv d.X) (by omega) (by omega)
  have zx : (d.inv d.X).take (d.X.length-d.qq) ++ seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-(p+d.w.length)) ++ w'
      <+: d.inv d.X := by rw [hz]; exact List.take_prefix _ _
  have aa : (d.inv d.X).take (d.X.length-d.qq) ++ seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-(p+d.w.length)) ++ w'
      <+: d.inv B₁ := by
    rw [hz, take_common lz la (by rw [rl]; omega)]; exact List.take_prefix _ _
  obtain ⟨-,-,inY⟩ := sep_mark d.T ax D'
  obtain ⟨S',og,W,U,V,shared⟩ := sharedEnd_one11 d.T hn H' HA tr gg ref inY zx aa
    (by rw [GapMid.length_seg _ lo' (by omega), GapMid.length_seg _ (by omega) (by omega), wl]; omega)
  have spl := d.guardSpell_right11 odd hn cb eb notFrac (by omega) tr bf sd og
  have tw : (d.inv d.X).take (d.X.length-(p+d.w.length)) ++ w' =
      (d.inv d.X).take (d.X.length-(p+d.w.length)+w'.length) := by
    conv_lhs => rw [← s']
    exact take_seg (d.inv d.X) (by omega) (by omega)
  have frame : (d.inv d.X).take (d.X.length-(p+d.w.length)) ++ w' <+: d.inv B₁ := by
    rw [tw, take_common lz la (by rw [rl]; omega)]; exact List.take_prefix _ _
  have tpl : ((d.inv d.X).take (d.X.length-(p+d.w.length))).length = d.X.length-(p+d.w.length) := by
    rw [List.length_take]; omega
  have bandA : S47.Short (ctxR d.T) 13 (seg (d.inv B₁) (d.X.length-d.qq) (d.inv d.r₀).length) := by
    rw [← common_seg lz la le_rfl]; exact sh.infix (seg_sub _ le_rfl reach)
  have sh24 : S47.Short (ctxR d.T) 24 (seg (d.inv B₁) (P.length+u.length) (d.inv d.r₀).length) := by
    rw [← common_seg lz la le_rfl, ← GapMid.seg_append (d.inv d.X) bf (by rw [rl]; omega) (by rw [rl, xl]; omega)]
    exact sd.append (sh.infix (seg_sub _ le_rfl reach))
  have alt := succAlt_of_spell11 d.T hn D' HA og spl eb frame (by omega) (by rw [wl, rl]; omega)
    (by rw [rl]; omega) sh24 bandA fs (by rw [r0]; exact noRead)
  have s4 : seg (d.inv d.X) (d.X.length-(p4+(Pat d.Y d.w 3).length))
      (d.X.length-(p4+(Pat d.Y d.w 3).length)+(Pat Y' w' 3).length) = Pat Y' w' 3 := by
    rw [show d.X.length-(p4+(Pat d.Y d.w 3).length)+(Pat Y' w' 3).length = d.X.length-p4 by
      rw [sl]; omega, d.flipped_seg (by omega) (by omega), sp4, flip]
  exact CLK7.oriented_zero11 d.T d.stage.property.1 odd hn D' s4 (by omega) (by rw [sl]; omega)
    (by rw [xl]; omega) sc' cb' tr bf sd sh og ⟨W,U,V,shared,alt⟩

end UWin
end BurnsideOdd.CLUnprep
