import BurnsideOdd.Sp12AZMix
import BurnsideOdd.Sp12AZOnX
import BurnsideOdd.Sp12AOLeft

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U Sp12C Sp12D
  Sp12E Sp12P Sp12W

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem guard_unique (hn : 449 ≤ n) {W P u S P' u' S' : Wd m}
    (o₁ : (ctxR T).LongOcc 63 W P u S) (o₂ : (ctxR T).LongOcc 63 W P' u' S') {pp : ℕ}
    (e₁ : P.length + u.length ≤ pp) (e₂ : P'.length + u'.length ≤ pp)
    (s₁ : S47.Short (ctxR T) 12 (seg W (P.length + u.length) pp))
    (s₂ : S47.Short (ctxR T) 12 (seg W (P'.length + u'.length) pp)) : P = P' ∧ u = u' := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have oc₁ : OccAt (ctxR T) 63 W P.length u := ⟨P, S, o₁, rfl⟩
  have oc₂ : OccAt (ctxR T) 63 W P'.length u' := ⟨P', S', o₂, rfl⟩
  obtain ⟨c₁, hc₁, fc₁, big₁⟩ := oc₁.root
  obtain ⟨c₂, hc₂, fc₂, big₂⟩ := oc₂.root
  have p₁ := (ax.root_primitive c₁ hc₁).length_pos
  have p₂ := (ax.root_primitive c₂ hc₂).length_pos
  have w₁ := oc₁.win
  have w₂ := oc₂.win
  have l₁ := oc₁.end_le
  have l₂ := oc₂.end_le
  have key : ∀ {i i' : ℕ} {v v' c' : Wd m}, OccAt (ctxR T) 63 W i v → OccAt (ctxR T) 63 W i' v' →
      i < i' → c' ∈ (ctxR T).Root → FracPower c' v' → 63 * c'.length ≤ v'.length →
      i' + v'.length ≤ pp → S47.Short (ctxR T) 12 (seg W (i + v.length) pp) → False := by
    intro i i' v v' c' oi oi' lt hc' fc' bg' en sh
    obtain ⟨c, hc, fc, -⟩ := oi.root
    have ov := oi.overlap ax oi' lt hc fc hc' fc'
    rw [ctxR_τ] at ov
    have mn := Nat.mul_le_mul_left 13 (Nat.min_le_right c.length c'.length)
    have le' := oi'.end_le
    let j := max i' (i + v.length)
    have sub : seg W j (i' + v'.length) <:+: v' := by
      have := seg_sub W (show i' ≤ j from le_max_left _ _) (le_refl (i' + v'.length))
      rwa [L718.seg_eq_win W i' (i' + v'.length), show i' + v'.length - i' = v'.length by omega,
        oi'.win] at this
    have b := sh c' hc' _ (seg_sub W (le_max_right _ _) en) (S47.frac_sub fc' sub)
    rw [GapMid.length_seg W (by omega) (by omega)] at b
    omega
  rcases Nat.lt_trichotomy P.length P'.length with h | h | h
  · exact (key oc₁ oc₂ h hc₂ fc₂ big₂ e₂ s₁).elim
  · have eu := oc₁.unique (h ▸ oc₂)
    have hP : P = P' := by
      have a1 : W.take P.length = P := by rw [o₁.1, List.append_assoc, List.take_left]
      have a2 : W.take P'.length = P' := by rw [o₂.1, List.append_assoc, List.take_left]
      rw [← a1, ← a2, h]
    exact ⟨hP, eu⟩
  · exact (key oc₂ oc₁ h hc₁ fc₁ big₁ e₁ s₂).elim

namespace Window

open Sp12P.Window

variable {r : ℕ} (d : Sp12P.Window m n r)

theorem guardSpell_left (odd : n % 2 = 1) (hn : 449 ≤ n)
    (gs : Sp12AO.GuardsS d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.s₀ d.s₃ d.pp d.qq)
    (hl : 0 < d.nl) {Pg ug Sg Sg' : Wd m} (tr : Turned d.T (tieCR d.T) d.X Pg ug Sg)
    (bf : Pg.length + ug.length ≤ d.pp)
    (sd : S47.Short (ctxR d.T) 12 (seg d.X (Pg.length + ug.length) d.pp))
    (og : (ctxR d.T).LongOcc 63 d.A Pg ug Sg') : GuardSpell d.T d.A Pg.length d.pp := by
  have K := ctxR_std d.T (by decide) (by omega)
  have hC := K.ax
  obtain ⟨p₀, lo, hi, sp⟩ := d.left_span hn (K := 0) hl
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi sp
  have wp := w_pos d hn
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) d.fw.2.2.2.2.1
  have inst := d.fw.1.1
  obtain ⟨HA, -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn inst.1
  obtain ⟨lbl, b, hlab, hb, hp⟩ := gs.2 (by change d.pp < d.l₀.length; omega) (by change d.pp < d.qq; omega)
  obtain ⟨P, u, S, tr', bf', hpX, side, hS, edit⟩ := Sp12AO.leftSp_edit d.T hn H hlab hb hp
  have sd' : S47.Short (ctxR d.T) 12 (seg d.X (P.length + u.length) d.pp) :=
    FinWide.sideBit_short hC (by change 1 ≤ 12; decide) le_rfl (Or.inr ⟨_, side, List.infix_refl _⟩)
  obtain ⟨eP, eu⟩ := guard_unique d.T hn tr.1 tr'.1 bf bf' sd sd'
  subst eP eu
  have D := d.patData hn
  obtain ⟨l, s', hw⟩ := D.pow
  set e := d.a₀ ++ d.a₁ with he_def
  have he : e ∈ (ctxR d.T).Root := D.root
  have el : (List.replicate 12 e).flatten.length = 12 * e.length := by
    rw [length_flatten_replicate]
  have wl : d.w.length = l.length + 12 * e.length + s'.length := by
    rw [← hw]; simp only [List.length_append, length_flatten_replicate, ctxR_τ]
  have lz : d.l₀ <+: d.X := ⟨_, by rw [d.fw.2.2.2.2.2.1.1, List.append_assoc]⟩
  have Xl := (show p₀ + d.w.length ≤ d.l₀.length by omega).trans lz.length_le
  have hX := L718.eq_of_seg sp Xl
  let Pre := d.X.take p₀ ++ l
  let Post := s' ++ d.X.drop (p₀ + d.w.length)
  have hX' : d.X = Pre ++ (List.replicate 12 e).flatten ++ Post := by
    have key : ∀ W Z : Wd m, W = l ++ (List.replicate 12 e).flatten ++ s' →
        d.X.take p₀ ++ W ++ Z = (d.X.take p₀ ++ l) ++ (List.replicate 12 e).flatten ++ (s' ++ Z) := by
      intro W Z hW; subst hW; simp only [List.append_assoc]
    exact hX.trans (key _ _ hw.symm)
  have Prel : Pre.length = p₀ + l.length := by
    simp only [Pre, List.length_append, List.length_take]; omega
  have hX₁ := tr'.1.1
  obtain ⟨Q, hPre, hSQ⟩ := Sp12AO.split_left
    (show (Pg ++ ug) ++ S = Pre ++ ((List.replicate 12 e).flatten ++ Post) by
      rw [← hX₁, hX']; simp only [List.append_assoc]) (by rw [Prel]; simp only [List.length_append]; omega)
  have la : d.l₀ <+: d.A := d.fw.2.2.2.2.2.1.2.1.trans inst.2.2.1
  have pX : Pre ++ (List.replicate 12 e).flatten <+: d.X := ⟨Post, by rw [hX', List.append_assoc]⟩
  have pL : Pre ++ (List.replicate 12 e).flatten <+: d.l₀ :=
    List.prefix_of_prefix_length_le pX lz (by simp only [List.length_append, Prel, el]; omega)
  obtain ⟨PostA, hA'⟩ := pL.trans la
  have hA₁ := og.1
  obtain ⟨Q', hPre', hSQ'⟩ := Sp12AO.split_left
    (show (Pg ++ ug) ++ Sg' = Pre ++ ((List.replicate 12 e).flatten ++ PostA) by
      rw [← hA₁, ← hA']; simp only [List.append_assoc]) (by rw [Prel]; simp only [List.length_append]; omega)
  have hQQ : Q' = Q := by
    rw [hPre] at hPre'; exact (List.append_cancel_left hPre').symm
  subst hQQ
  obtain ⟨j, x₀, a₀, vv, L₀', L'₀, D₁₀, D₂₀, D₃₀, v'₀, E₁₀, E₂₀, E₃₀, ha₀, hK₀, hvv, hx₀, hu87, T₀, hE₂⟩ := edit
  rw [hSQ] at T₀
  have T₀' : (ctxR d.T).Type2 L₀' (Q' ++ (List.replicate 12 e).flatten ++ Post) vv L'₀ D₁₀ D₂₀ D₃₀
      v'₀ E₁₀ E₂₀ E₃₀ (d.X.drop d.pp) := by simpa only [List.append_assoc] using T₀
  have E₂l : E₂₀.length = d.pp - (Pg.length + ug.length) := by
    rw [hE₂, GapMid.length_seg _ bf' hpX]
  have Ql : Q'.length = Pre.length - (Pg.length + ug.length) := by
    have := congrArg List.length hPre; simp only [List.length_append] at this; omega
  obtain ⟨-, x, k₀, y, bg, eu, og'⟩ := TState.ofWord_occ_of_long K.ax HA og
  obtain ⟨-, hbg, fbg, hkbg⟩ := occAux_data _ _ _ og'
  have hbd := TState.ofWord_bounded K.ax HA _ (occAux_mem _ _ _ og') _ _ _ _ _ _ og'
  have hs := TState.ofWord_invG K.ax HA
  obtain ⟨-, yp, cl, hi'⟩ := hs
  obtain ⟨c, hcore⟩ := occAux_coreG hC _ [] _ yp cl hi' og'
  have hAc : (Pg ++ x) ++ k₀ ++ (y ++ Sg') ∈ (ctxR d.T).Can := by
    rw [show (Pg ++ x) ++ k₀ ++ (y ++ Sg') = Pg ++ (x ++ k₀ ++ y) ++ Sg' by simp only [List.append_assoc],
      ← eu, ← hA₁]; exact HA.can
  obtain ⟨P₁, S₁, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hP₁, hS₁, -, -, ha, hv, h1', h2', T2,
    -, -, -, -, hv'⟩ := hC.turnG K.τS hAc hcore
  have eP₁ : P₁ = Pg := (List.append_cancel_right hP₁).symm
  have eS₁ : S₁ = Sg' := (List.append_cancel_left hS₁).symm
  rw [eP₁, eS₁] at T2
  rw [← eu] at hv h1' h2'
  have fK : FracPower bg (ug.drop j) := S47.frac_sub (by rw [eu]; exact fbg) (List.drop_suffix _ _).isInfix
  have fK₀ : FracPower a₀ (ug.drop j) :=
    S47.frac_sub (IsCompl.fracPower hvv) (List.suffix_append _ _).isInfix
  have bl : bg.length = a₀.length := hC.root_length_eq ha₀ hbg fK₀ fK hK₀
  have jl : j ≤ ug.length := by
    by_contra! hj
    have := (show (ug.drop j).length = 0 by simp; omega)
    have := (hC.root_primitive a₀ ha₀).length_pos
    rw [ctxR_τ] at hK₀; omega
  have dl : (ug.drop j).length = ug.length - j := List.length_drop ..
  have ul : ug.length = (x ++ k₀ ++ y).length := by rw [eu]
  rw [ctxR_S, ctxR_τ] at hx₀ hu87
  rw [ctxR_S, ctxR_τ] at hbd
  have T2' : (ctxR d.T).Type2 Pg (Q' ++ (List.replicate 12 e).flatten ++ PostA) v L' D₁ D₂ D₃ v'
      E₁ E₂ E₃ R' := by rw [hSQ'] at T2; simpa only [List.append_assoc] using T2
  have hAm : Pg ++ ug ++ (Q' ++ (List.replicate 12 e).flatten ++ PostA) ∈ (ctxR d.T).Can := by
    rw [show Pg ++ ug ++ (Q' ++ (List.replicate 12 e).flatten ++ PostA) = d.A by
      rw [hA₁, hSQ']; simp only [List.append_assoc, ctxR_τ]]
    exact HA.can
  obtain ⟨K', vm, hQ, Tm, hvm⟩ := mixed_spell hC rfl he hAm hbg (by rw [eu]; exact fbg)
    (by rw [ul]; simp only [List.length_append]; rw [ctxR_τ] at hkbg ⊢; omega)
    (by rw [ul, ctxR_S, ctxR_τ]; omega)
    (List.take_append_drop j ug).symm (by rw [ctxR_τ, bl]; rw [ctxR_τ] at hK₀; exact hK₀) ha₀ hvv
    (by simp only [List.length_append, ctxR_S, ctxR_τ]; rw [dl, bl]; omega) T₀'
    (by rw [E₂l, Ql, Prel]; omega) ha hv T2'
  have Tm' : (ctxR d.T).Type2 Pg Sg' v L' D₁ D₂ D₃ vm E₁₀ E₂₀ E₃₀ (K' ++ GapMid.pw e (ctxR d.T).τ ++ PostA) := by
    rw [hSQ']; simp only [List.append_assoc] at Tm ⊢; exact Tm
  have hv₂ : (ctxR d.T).IsCompl a (x ++ k₀ ++ y) v := by rw [← eu]; exact hv
  have word := TState.step_word_of_occ hC K.S1 K.Sle K.τS _ (TState.ofWord_invG K.ax HA) og' ha hv₂
  refine ⟨a, ug, v, Pg, Sg', L', D₁, D₂, D₃, vm, E₁₀, E₂₀, E₃₀, K' ++ GapMid.pw e (ctxR d.T).τ ++ PostA,
    og, rfl, ha, hv, h1', h2', Tm', hvm, ?_, ?_⟩
  · change ((TState.ofWord (ctxR d.T) 63 d.A).step (ctxR d.T) Pg.length).word = _
    rw [word, Tm'.hres]
  · rw [E₂l]; omega

end Window

end BurnsideOdd.Sp12AZ
