import BurnsideOdd.Sp12AORight
import BurnsideOdd.Sp12AZBridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U Sp12C Sp12D
  Sp12E Sp12P Sp12W

namespace Window

open Sp12P.Window

variable {m n r : ℕ} (d : Sp12P.Window m n r)

theorem guardSpell_right (odd : n % 2 = 1) (hn : 449 ≤ n)
    (gs : GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid d.s₀ d.s₃ d.pp d.qq)
    (hr : 0 < d.nr) {Pg ug Sg Sg' : Wd m} (tr : Turned d.T (tieCR d.T) (d.inv d.X) Pg ug Sg)
    (bf : Pg.length + ug.length ≤ d.X.length - d.qq)
    (sd : S47.Short (ctxR d.T) 12 (seg (d.inv d.X) (Pg.length + ug.length) (d.X.length - d.qq)))
    (og : (ctxR d.T).LongOcc 63 (d.inv d.B) Pg ug Sg') :
    Sp12AZ.GuardSpell d.T (d.inv d.B) Pg.length (d.X.length - d.qq) := by
  have K := ctxR_std d.T (by decide) (by omega)
  have hC := K.ax
  have ax := hC
  obtain ⟨p, lo, hi, spl⟩ := d.right_span hn (K := 0) hr
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi spl
  have wp := Sp12AZ.Window.w_pos d hn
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
  obtain ⟨g', hg'⟩ := anc.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g', by rw [← hg']; exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length = d.r₀.length := winv_length ..
  have ixl : (d.inv d.X).length = N := winv_length ..
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨HA, -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (inverse_can d.stage.property.1 odd hn inst.2.1)
  have eqq : d.qq = d.qq := rfl
  rcases gs.2 with ⟨P, u, S, tr0, side, hpos, spellR⟩ | empty | early
  rotate_left
  · exfalso; change d.pp = d.qq at empty; omega
  · exfalso; change d.qq ≤ d.l₀.length + d.mid.length at early; omega
  have bfP : d.pp < P.length := Sp12AO.Window.right_guardS d hn hr hpos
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
    simp only [Sp12P.Window.inv, winv_length]; dsimp [N]; omega
  have bf0 : (d.inv S).length + (d.inv u).length ≤ d.X.length - d.qq := by rw [endS]; omega
  have sd0 : S47.Short (ctxR d.T) 12 (seg (d.inv d.X) ((d.inv S).length + (d.inv u).length) (d.X.length - d.qq)) := by
    rw [endS, d.flipped_seg after (by omega)]
    exact LayLarge.short_winv d.T ax (FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl sdb)
  obtain ⟨eP, eu⟩ := Sp12AZ.guard_unique d.T hn tr.1 tr0'.1 bf bf0 sd sd0
  subst eP eu
  have eSg : Sg = d.inv P := by
    have h1 := tr.1.1
    have h2 := tr0'.1.1
    exact List.append_cancel_left (h1.symm.trans h2)
  have D := patD_inv d.T ax (d.patData hn)
  obtain ⟨l, s'', hw⟩ := D.pow
  set ee' := winv (ctxR d.T).inv (d.a₀ ++ d.a₁) with he_def
  have hee : ee' ∈ (ctxR d.T).Root := D.root
  have el : (List.replicate 12 ee').flatten.length = 12 * ee'.length := by
    rw [length_flatten_replicate]
  have wl : (d.inv d.w).length = l.length + 12 * ee'.length + s''.length := by
    show (winv (ctxR d.T).inv d.w).length = _
    rw [← hw]; simp only [List.length_append, length_flatten_replicate, ctxR_τ]
  have Xl : p₀ + (d.inv d.w).length ≤ (d.inv d.X).length := by rw [ee, ixl]; omega
  have hX := L718.eq_of_seg s' Xl
  let Pre := (d.inv d.X).take p₀ ++ l
  let Post := s'' ++ (d.inv d.X).drop (p₀ + (d.inv d.w).length)
  have hX' : d.inv d.X = Pre ++ (List.replicate 12 ee').flatten ++ Post := by
    have key : ∀ W Z : Wd m, W = l ++ (List.replicate 12 ee').flatten ++ s'' →
        (d.inv d.X).take p₀ ++ W ++ Z = ((d.inv d.X).take p₀ ++ l) ++ (List.replicate 12 ee').flatten ++ (s'' ++ Z) := by
      intro W Z hW; subst hW; simp only [List.append_assoc]
    exact hX.trans (key _ _ hw.symm)
  have Prel : Pre.length = p₀ + l.length := by
    simp only [Pre, List.length_append, List.length_take, ixl]; dsimp [p₀, N]; omega
  have hX₁ := tr.1.1
  have gl : (d.inv S).length + (d.inv u).length ≤ Pre.length := by
    rw [endS, Prel]; dsimp [p₀, N]; omega
  obtain ⟨Q, hPre, hSQ⟩ := Sp12AO.split_left
    (show (d.inv S ++ d.inv u) ++ Sg = Pre ++ ((List.replicate 12 ee').flatten ++ Post) by
      rw [← hX₁, hX']; simp only [List.append_assoc]) (by simp only [List.length_append]; omega)
  have pX : Pre ++ (List.replicate 12 ee').flatten <+: d.inv d.X := ⟨Post, by rw [hX', List.append_assoc]⟩
  have pL : Pre ++ (List.replicate 12 ee').flatten <+: d.inv d.r₀ :=
    List.prefix_of_prefix_length_le pX lz (by simp only [List.length_append, Prel, el, rl]; dsimp [p₀, N]; omega)
  obtain ⟨PostA, hA'⟩ := pL.trans la
  have hA₁ := og.1
  obtain ⟨Q', hPre', hSQ'⟩ := Sp12AO.split_left
    (show (d.inv S ++ d.inv u) ++ Sg' = Pre ++ ((List.replicate 12 ee').flatten ++ PostA) by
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
    rw [Sp12P.Window.inv, winv_length, S71d.length_seg d.X hPX]
  have hpre1 : Q' ++ (List.replicate 12 ee').flatten <+: d.inv P := by
    rw [← eSg, hSQ]; exact ⟨Post, by simp only [List.append_assoc]⟩
  have hiP : d.inv P = d.inv (seg d.X e P.length) ++ d.inv (P.take e) := by
    conv_lhs => rw [hPs]
    exact winv_append _ _ _
  have hQe : (Q' ++ (List.replicate 12 ee').flatten).length ≤ (d.inv (seg d.X e P.length)).length := by
    rw [hsl, List.length_append, el, Ql, endS, Prel]; dsimp [p₀, N]
    have := wl; rw [wl0] at this; omega
  have hpre2 : Q' ++ (List.replicate 12 ee').flatten <+: d.inv (seg d.X e P.length) :=
    List.prefix_of_prefix_length_le hpre1 (by rw [hiP]; exact List.prefix_append _ _) hQe
  obtain ⟨W₀, hW₀⟩ := hpre2.trans (List.prefix_append _ (d.inv A'))
  have hSr : winv (ctxR d.T).inv (A' ++ seg d.X e P.length) = Q' ++ (List.replicate 12 ee').flatten ++ W₀ := by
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
  have T3' : (ctxR d.T).Type2 (d.inv S) (Q' ++ (List.replicate 12 ee').flatten ++ PostA) v L'' D₁' D₂' D₃' v''
      E₁' E₂' E₃' R'' := by rw [hSQ'] at T3; simpa only [List.append_assoc] using T3
  have hAm : d.inv S ++ d.inv u ++ (Q' ++ (List.replicate 12 ee').flatten ++ PostA) ∈ (ctxR d.T).Can := by
    rw [show d.inv S ++ d.inv u ++ (Q' ++ (List.replicate 12 ee').flatten ++ PostA) = d.inv d.B by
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
  · change ((TState.ofWord (ctxR d.T) 63 (d.inv d.B)).step (ctxR d.T) (d.inv S).length).word = _
    rw [word, Tm'.hres]
  · rw [E₂l, endS]; omega

end Window

end BurnsideOdd.Sp12AO
