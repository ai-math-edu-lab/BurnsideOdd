import BurnsideOdd.Tau11.LayoutKernel_assemble
import BurnsideOdd.Tau11.LayoutUnprepared_kernel_right

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D
open CLUnprep (inverse_can GuardSpell11 OffC11 keep_after_core11 too_short11 onC_of_spell11 guardSpell_word11
  shared_span common_seg occ_segment)

section Tow
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem retained_reader (hn : 413 ≤ n) {A L hq b : Wd m} {q pp : ℕ}
    (ov : OccAt (ctxR T) 58 A q hq) (hb : b ∈ (ctxR T).Root) (fb : FracPower b hq)
    (qL : q < L.length) (ppL : pp < L.length)
    (sh : S47.Short (ctxR T) 13 (seg A pp L.length))
    (noR : ¬ CLJOINT.Reader (ctxR T) A L) : q + hq.length - max q pp < 58*b.length := by
  by_contra! big
  apply noR
  have bp := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive b hb).length_pos
  have h0 : max q pp < L.length := max_lt qL ppL
  have h1 : max q pp ≤ q + hq.length := by
    by_contra h; push Not at h
    have : q + hq.length - max q pp = 0 := by omega
    rw [this] at big; have := Nat.mul_pos (by norm_num : 0 < 58) bp; omega
  exact ⟨b, hb, max q pp, q + hq.length, h0, ov.end_le,
    occ_segment ov fb (le_max_left _ _) le_rfl h1, big,
    sh.infix (seg_sub A (le_max_right _ _) le_rfl)⟩

theorem off_len_reader (hn : 413 ≤ n) {A L u hq b : Wd m} {g q pp : ℕ}
    (og : OccAt (ctxR T) 58 A g u) (ov : OccAt (ctxR T) 58 A q hq) (lt : g < q)
    (hb : b ∈ (ctxR T).Root) (fb : FracPower b hq)
    (qL : q < L.length) (gpp : g+u.length ≤ pp) (ppL : pp < L.length) (LA : L.length ≤ A.length)
    (side : S47.Short (ctxR T) 11 (seg A (g+u.length) pp))
    (sh : S47.Short (ctxR T) 13 (seg A pp L.length))
    (noR : ¬ CLJOINT.Reader (ctxR T) A L) : hq.length < 81*b.length := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨gr,hgr,fgr,-⟩ := og.root
  have ov1 := og.overlap ax ov lt hgr fgr hb fb
  rw [ctxR_τ] at ov1
  have mn := Nat.mul_le_mul_left 12 (Nat.min_le_right gr.length b.length)
  have ew := ov.end_le
  have ret := retained_reader T hn ov hb fb qL ppL sh noR
  have fe : FracPower b (seg A q (q+hq.length)) := occ_segment ov fb le_rfl le_rfl (by omega)
  have s1 : S47.Short (ctxR T) 11 (seg A (max q (g+u.length)) pp) :=
    side.infix (seg_sub A (le_max_right _ _) le_rfl)
  have p1 := CLJOINT.piece ax hb fe (lo := max q (g+u.length)) (hi := pp) rfl s1
    (le_max_left _ _) (by omega)
  omega

theorem offC_reader (hn : 413 ≤ n) {A L u : Wd m} {g q pp : ℕ} (H : (ctxR T).WordHyp 58 A)
    (og : OccAt (ctxR T) 58 A g u) (lt : g < q)
    (qL : q < L.length) (gpp : g+u.length ≤ pp) (ppL : pp < L.length) (LA : L.length ≤ A.length)
    (side : S47.Short (ctxR T) 11 (seg A (g+u.length) pp))
    (sh : S47.Short (ctxR T) 13 (seg A pp L.length))
    (noR : ¬ CLJOINT.Reader (ctxR T) A L) : OffC11 T A q := by
  intro z B sd
  obtain ⟨P,x,k',y,S,b,o,hz,hB⟩ := (TState.side_of_not_mem (List.not_mem_nil)).mp sd
  have o' : (TState.ofWord (ctxR T) 58 A).Occ (ctxR T) q P x k' y S b := o
  obtain ⟨-,hb,fb,-⟩ := occAux_data _ _ _ o'
  obtain ⟨pl,lo⟩ := TState.ofWord_occ ((hyps T (by omega) (by decide) (by omega)).1) H o'
  rw [hz, hB]
  exact off_len_reader T hn og ⟨P,S,lo,pl⟩ lt hb fb qL gpp ppL LA side sh noR

theorem succAlt_of_reader (hn : 413 ≤ n) {A L Pre Y w G a P u S' : Wd m} {pp : ℕ}
    (D' : PatD (ctxR T) Y w G a) (H : (ctxR T).WordHyp 58 A)
    (og : (ctxR T).LongOcc 58 A P u S') (sp : GuardSpell11 T A P.length pp)
    (LA : L.length ≤ A.length) (frame : Pre ++ w <+: A) (bf : P.length + u.length ≤ Pre.length)
    (wL : Pre.length + w.length ≤ L.length) (gpp : P.length + u.length ≤ pp) (ppL : pp < L.length)
    (side : S47.Short (ctxR T) 11 (seg A (P.length+u.length) pp))
    (shUpper : S47.Short (ctxR T) 13 (seg A pp L.length))
    (noR : ¬ CLJOINT.Reader (ctxR T) A L) :
    SuccAlt11 (ctxR T) A P.length := by
  intro q succ
  have K := ctxR_std T (by decide) (by omega)
  by_cases after : Pre.length + w.length ≤ q
  · exact Or.inl (keep_after_core11 T hn D' H frame og bf succ after)
  right
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
  have lt : P.length < q := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
  have og' : OccAt (ctxR T) 58 A P.length u := ⟨P,S',og,rfl⟩
  have sh24 : S47.Short (ctxR T) 24 (seg A (P.length+u.length) L.length) := by
    rw [← GapMid.seg_append A gpp ppL.le LA]; exact side.append shUpper
  by_cases inside : q + v.length ≤ L.length
  · exact (too_short11 T hn og ov lt sh24 inside LA).elim
  have off := offC_reader T hn H og' lt (by omega) gpp ppL LA side shUpper noR
  refine ⟨off, onC_of_spell11 T hn H succ sp off ?_, ?_⟩
  · intro hq ohq b hb fb
    exact retained_reader T hn ohq hb fb (by omega) ppL shUpper noR
  · intro f hf u₁ u₂ B B' s₀ s₁
    have := Sp12AZ.far_corner K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax H)
      (TState.ofWord_nodup K.ax H) succ hf s₀ s₁
    rw [ctxR_S, ctxR_τ] at this
    exact this

end Tow

section Right
open CLPREP.Sp11.PWin
variable {m n r : ℕ}

theorem guardSpell_right11P (d : CLPREP.Sp11.PWin m n r) (odd : n % 2 = 1) (hn : 413 ≤ n)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq) {B₁ F tail : Wd m}
    (cb : B₁ ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eb : d.inv B₁ = d.inv d.r₀ ++ F ++ tail)
    (notFrac : ∀ c ∈ (ctxR d.T).Root, ¬ FracPower c (seg d.X d.pp d.qq))
    (hr : CoreR d) {Pg ug Sg Sg' : Wd m} (tr : Turned d.T (tieCR d.T) (d.inv d.X) Pg ug Sg)
    (bf : Pg.length + ug.length ≤ d.X.length - d.qq)
    (sd : S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (Pg.length + ug.length) (d.X.length - d.qq)))
    (og : (ctxR d.T).LongOcc 58 (d.inv B₁) Pg ug Sg') :
    CLUnprep.GuardSpell11 d.T (d.inv B₁) Pg.length (d.X.length - d.qq) := by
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
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_, by rw [hZ]; exact (winv_append ..).symm⟩
  have la : d.inv d.r₀ <+: d.inv B₁ := by
    rw [eb]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have rl : (d.inv d.r₀).length = d.r₀.length := winv_length ..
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

end Right

section Win
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
variable {m n r : ℕ}

theorem crossR_prep (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (fr : d.b≤d.ev) (hr : CoreR d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq)
    {B : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (rb : d.r₀ <:+ B)
    (mf : d.near ≤ d.l₀.length + d.mid.length) :
    ∀ P u S : Wd m, Turned d.T (tieCR d.T) (d.inv d.X) P u S →
      P.length+u.length ≤ d.X.length-d.qq →
      S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (P.length+u.length) (d.X.length-d.qq)) →
      CrossR11 d B P u := by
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
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := id rb
  have la : d.inv d.r₀ <+: d.inv B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  obtain ⟨R,hR⟩ := id lz
  obtain ⟨R',hR'⟩ := id la
  have hg2 : (ctxR d.T).LongOcc 58 (d.inv d.r₀++R) P u S := by rw [hR]; exact tr.1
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
  have eb : d.inv B = d.inv d.r₀ ++ [] ++ d.inv g' := by
    rw [← hg']; simp [CLPREP.Sp11.PWin.inv, winv_append]
  have sp := guardSpell_right11P d odd hn guards can eb notFrac hr tr bf sd og
  obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (CLUnprep.inverse_can d.stage.property.1 odd hn can)
  have room : p₀+(d.inv d.w).length ≤ (d.inv d.r₀).length := by rw [ee, rl]; dsimp [N]; omega
  obtain ⟨-,frame⟩ := shared_span lz la room s'
  have ts : ((d.inv d.X).take p₀).length = p₀ := by
    rw [List.length_take, winv_length]; dsimp [p₀, N]; omega
  have far : d.far=d.qq := by dsimp only [PWin.far];rw [min_eq_right (show d.b≤d.ev by omega)];dsimp [PWin.b];omega
  have sh := d.raw_short hn (by omega)
  rw [far] at sh
  have band : S47.Short (ctxR d.T) 13 (seg (d.inv d.X) (N-d.qq) (N-d.near)) := by
    rw [d.flipped_seg (by omega) qe];exact LayLarge.short_winv d.T ax sh
  have shUpper : S47.Short (ctxR d.T) 13 (seg (d.inv B) (d.X.length-d.qq) (d.inv d.r₀).length) := by
    rw [← common_seg lz la le_rfl]; exact band.infix (seg_sub _ le_rfl (by rw [rl]; dsimp [N]; omega))
  have sideA : S47.Short (ctxR d.T) 11 (seg (d.inv B) (P.length+u.length) (d.X.length-d.qq)) := by
    rw [← common_seg lz la (by rw [rl]; omega)]; exact sd
  exact succAlt_of_reader d.T hn (patD_inv d.T ax D) HA og sp la.length_le frame
    (by rw [ts]; dsimp [p₀, N]; omega) (by rw [ts, wl]; rw [rl]; dsimp [p₀, N]; omega) bf
    (by rw [rl]; omega) sideA shUpper noR

end Win

end BurnsideOdd.CLK7
