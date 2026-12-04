import BurnsideOdd.CertU

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CorrT

open TC CertM CertP GapMid S71 S71b S71c TurnProp

section Gen

variable {α : Type*} {C : RankCtx α}

theorem end_cover (hC : C.Axioms) {θ : ℕ} {W Q D v E R Z D₃ R'' E₂ E₂' S : List α}
    (h1 : W = Q ++ D ++ v ++ E ++ R) (h2 : W = Z ++ D₃ ++ R'')
    (hS1 : S = E₂ ++ R) (hS2 : S = E₂' ++ R'')
    (sE : C.Side E) (sE₂' : C.Side E₂')
    {A sg sh : ℕ} {wg wh cg ch : List α}
    (hg : OccAt C θ W sg wg) (hcg : cg ∈ C.Root) (hfg : FracPower cg wg) (hcgl : cg.length = A)
    (hh : OccAt C θ W sh wh) (hch : ch ∈ C.Root) (hfh : FracPower ch wh) (hchl : ch.length = A)
    (hsg : sg ≤ Q.length + D.length) (hge : Q.length + D.length + v.length ≤ sg + wg.length)
    (hhe1 : Z.length ≤ sh + wh.length) (hhe2 : sh + wh.length < Z.length + 2 * (C.S * A))
    (hhl : 4 * (C.S * A) + (C.τ + 1) * A + A ≤ wh.length)
    (hv : 2 * (C.S * A) + (C.τ + 1) * A ≤ v.length) :
    Z.length ≤ sg + wg.length := by
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  simp only [List.length_append] at l1 l2
  by_contra hcon
  push Not at hcon
  have hwin : ∀ x L0, sh ≤ x → x + L0 ≤ sh + wh.length → FracPower ch (win W x L0) :=
    fun x L0 hx hxL => S71.fracPower_infix hfh (by rw [← hh.win]; exact win_sub W hx hxL hh.end_le)
  have hS' : E₂ ++ R = E₂' ++ R'' := hS1.symm.trans hS2
  have hx0 : sh ≤ max (Q.length + D.length + v.length) sh := le_max_right _ _
  have key : Z.length - max (Q.length + D.length + v.length) sh < 2 * (C.S * A) := by
    by_cases hle : max (Q.length + D.length + v.length) sh ≤ Z.length
    · rcases List.append_eq_append_iff.mp hS' with ⟨M, hE₂', hR⟩ | ⟨M, hE₂, hR''⟩
      · have lR := congrArg List.length hR
        simp only [List.length_append] at lR
        have iM : M <:+: E₂' := by rw [hE₂']; exact (List.suffix_append _ _).isInfix
        have := frac_two_sides hC (A := Q ++ D ++ v) (U₁ := E) (U₂ := M) (B := R'')
          (by rw [h1, hR]; simp) sE sE₂' (List.infix_refl _) iM hch
          (hwin _ (Z.length - max (Q.length + D.length + v.length) sh) hx0 (by omega))
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        rw [hchl] at this; exact this
      · have lR := congrArg List.length hR''
        simp only [List.length_append] at lR
        have := frac_two_sides hC (A := Q ++ D ++ v) (U₁ := E) (U₂ := []) (B := R)
          (by rw [h1]; simp) sE sE (List.infix_refl _) List.nil_infix hch
          (hwin _ (Z.length - max (Q.length + D.length + v.length) sh) hx0 (by omega))
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        rw [hchl] at this; exact this
    · omega
  rcases lt_trichotomy sg sh with h | h | h
  · have ho := hg.overlap hC hh h hcg hfg hch hfh
    rw [hcgl, hchl, Nat.min_self] at ho
    omega
  · subst h
    have := OccAt.unique hg hh
    subst this
    omega
  · have ho := hh.overlap hC hg h hch hfh hcg hfg
    rw [hcgl, hchl, Nat.min_self] at ho
    omega

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem mirror_start (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {E Em : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    (hrel : ∀ x, CertM.LiveAT T X x → Em (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x) =
      RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x))
    {q₀' : ℕ} {Bk' : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hA' : CertP.AltDecFull T (winv (RankR.ctxR T).inv X) q₀' Bk')
    (hS' : CertP.AltStage' T (winv (RankR.ctxR T).inv X) q₀' Bk')
    (hP' : CertP.AltProlong' T (winv (RankR.ctxR T).inv X) q₀' Bk')
    (ht' : 0 < (turnedX T (winv (RankR.ctxR T).inv X)).length) :
    Em ((turnedX T (winv (RankR.ctxR T).inv X)).getD 0 0) ≤
      CertP.remPos (winv (RankR.ctxR T).inv X) q₀' Bk' 0 := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HXi := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) HX
  have hXi := scan_winv_ctxR T (by omega) (by omega) (by omega) hX
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hCi : RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X) =
      winv (RankR.ctxR T).inv (RankR.canRw T (RankR.tieCR T) X) :=
    (canRwWinv_holds T hT hodd hτ hn (by push_cast; linarith) X hX).2
  have hCC : winv (RankR.ctxR T).inv (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X)) =
      RankR.canRw T (RankR.tieCR T) X := by
    rw [hCi, winv_winv hC.inv_inv]
  have ht : 0 < (turnedX T X).length := by
    obtain ⟨_, _, _, -, -, ht'', -⟩ := first_turned_winv T hτ (by omega) HXi ht'
    rwa [winv_winv hC.inv_inv] at ht''
  obtain ⟨Pl, ul, Sl, hl, hPl, -, hfirst⟩ := first_turned_winv T hτ (by omega) HX ht
  have hlast : (turnedX T X).length - 1 < (turnedX T X).length := by omega
  have hliveA : CertM.LiveAT T X ((turnedX T X).getD ((turnedX T X).length - 1) 0) :=
    liveAT_turned T (by omega) (by omega) hX (getD_mem hlast)
  rw [hfirst, ← RankR.mirLab_eq hl, hPl, hrel _ hliveA]
  obtain ⟨q₀, Bk, hA, hS, -⟩ := CertP.altRunExists'_holds T hτ hn X hX
  obtain ⟨P, x, k', y, S, b, h0⟩ := occ_turned T hC HX hlast
  obtain ⟨wg, cg, hg, hg1, hg2, hcg, hfg, hcgl⟩ :=
    img_turn T (by omega) (by omega) hX hA hS HT hlast h0
  obtain ⟨a, B, hvb, -, -, -, hfacts⟩ := blk_data T hC HX hX hA hlast
  obtain ⟨hba, -⟩ := hfacts P x k' y S b h0
  obtain ⟨ab, hB⟩ := hA.2.1 _ hlast
  obtain ⟨_, -, -, -, -, sEb, -, -⟩ := CanAlt.blkA_facts hB
  obtain ⟨P0, x0, k0, y0, S0, b0, Eb₂, h0', sEb₂, hSE⟩ := CanAlt.blkA_right hB
  obtain ⟨hP0, hl0⟩ := TState.ofWord_occ hC HX h0'
  obtain ⟨-, -, hSS⟩ := RankCtx.maxOcc_eq_of_start hl.1 hl0.1 hl.2.1 hl0.2.1 (by rw [hPl, hP0])
  have hCw : RankR.canRw T (RankR.tieCR T) X = CanAlt.altWord X q₀ Bk ((turnedX T X).length - 1) ++
      (Bk ((turnedX T X).length - 1)).D ++ (Bk ((turnedX T X).length - 1)).v ++
      (Bk ((turnedX T X).length - 1)).E ++ X.drop (Bk ((turnedX T X).length - 1)).p := by
    have h := hS _ hlast
    rw [show (turnedX T X).length - 1 + 1 = (turnedX T X).length by omega, List.take_length] at h
    rw [show RankR.canRw T (RankR.tieCR T) X = ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run
      (RankR.ctxR T) (turnedX T X)).word from rfl, h]
    simp only [List.append_assoc]
  simp only [remPos] at hg1 hg2
  have lCw := congrArg List.length hCw
  simp only [List.length_append] at lCw
  have hvw : win (RankR.canRw T (RankR.tieCR T) X)
      ((CanAlt.altWord X q₀ Bk ((turnedX T X).length - 1)).length +
        (Bk ((turnedX T X).length - 1)).D.length) (Bk ((turnedX T X).length - 1)).v.length =
      (Bk ((turnedX T X).length - 1)).v := by
    have := win_of_eq (hCw.trans (show CanAlt.altWord X q₀ Bk ((turnedX T X).length - 1) ++
      (Bk ((turnedX T X).length - 1)).D ++ (Bk ((turnedX T X).length - 1)).v ++
      (Bk ((turnedX T X).length - 1)).E ++ X.drop (Bk ((turnedX T X).length - 1)).p =
      (CanAlt.altWord X q₀ Bk ((turnedX T X).length - 1) ++ (Bk ((turnedX T X).length - 1)).D) ++
      (Bk ((turnedX T X).length - 1)).v ++ ((Bk ((turnedX T X).length - 1)).E ++
      X.drop (Bk ((turnedX T X).length - 1)).p) by simp only [List.append_assoc]))
    simpa using this
  have hapos := (hC.root_primitive a B.root).length_pos
  have e2 : (3 * τ + 2) * a.length = 2 * (τ * a.length) + (τ + 1) * a.length + a.length := by
    ring
  have hial : (winv (RankR.ctxR T).inv a).length = a.length := winv_length _ _
  obtain ⟨-, hge, -⟩ := occ_cover hC hg (hC.root_inv a B.root) (by rw [hvw]; exact B.fv)
    (by omega) (by rw [hial, hττ]; rw [hba] at hg2; omega)
  obtain ⟨E', HT'⟩ := certD_T_tower T (by omega) (by omega) hXi
  obtain ⟨P', x', k'', y', S', b', h0''⟩ := occ_turned T hC HXi ht'
  obtain ⟨wh, ch, hh, hh1, hh2, hch, hfh, hchl⟩ :=
    img_turn T (by omega) (by omega) hXi hA' hS' HT' ht' h0''
  obtain ⟨a', B', -, hDl', -, -, -⟩ := blk_data T hC HXi hXi hA' ht'
  have hpro := hP' 0 ht' P' x' k'' y' S' b' h0'' _ wh hh hh1 hh2
  have hq0' := q0_le T hC HXi hA' ht'
  have hQ0' := altLen_zero (winv (RankR.ctxR T).inv X) q₀' Bk' hq0'
  obtain ⟨hqx, D₁, sD₁, hD₁⟩ := (hA'.2.2.2.2 ht').2 P' x' k'' y' S' b' h0''
  simp only [remPos] at hh1 hh2 ⊢
  rw [hfirst] at h0''
  obtain ⟨hP'l, hlo'⟩ := TState.ofWord_occ hC HXi h0''
  have hlw := RankR.longOcc_winv hC hl
  obtain ⟨hPP, hww, -⟩ := RankCtx.maxOcc_eq_of_start hlo'.1 hlw.1 hlo'.2.1 hlw.2.1
    (by rw [hP'l, winv_length])
  obtain ⟨-, hb', hfb', hkb'⟩ := occAux_data _ _ _ h0''
  obtain ⟨hPx, hlx⟩ := TState.ofWord_occ hC HX h0
  obtain ⟨-, hux, -⟩ := RankCtx.maxOcc_eq_of_start hlx.1 hl.1 hlx.2.1 hl.2.1 (by rw [hPx, hPl])
  obtain ⟨-, hb, hfb, -⟩ := occAux_data _ _ _ h0
  have hbb : (winv (RankR.ctxR T).inv b).length = b'.length := by
    refine hC.root_length_eq hb' (hC.root_inv b hb) hfb' ?_ ?_
    · rw [hww, ← hux]; exact fracPower_winv _ hfb
    · simp only [List.length_append]; omega
  rw [winv_length] at hbb
  have hC'w : RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X) =
      CanAlt.altWord (winv (RankR.ctxR T).inv X) q₀' Bk' 0 ++ (Bk' 0).D ++
        (((Bk' 0).v ++ (Bk' 0).E).take ((Bk' 0).ℓ - (Bk' 0).D.length) ++
          (CanAlt.wseg (winv (RankR.ctxR T).inv X) (Bk' 0).p (Bk' 0).q ++
          ((List.range ((turnedX T (winv (RankR.ctxR T).inv X)).length - (0 + 1))).map
            (fun r => (Bk' (0 + 1 + r)).word (winv (RankR.ctxR T).inv X))).flatten)) := by
    rw [B'.word, show (Bk' 0).D ++ (Bk' 0).v ++ (Bk' 0).E = (Bk' 0).D ++ ((Bk' 0).v ++ (Bk' 0).E)
      by simp only [List.append_assoc], List.take_append, List.take_of_length_le (by omega)]
    simp only [List.append_assoc]
  set Y' := ((Bk' 0).v ++ (Bk' 0).E).take ((Bk' 0).ℓ - (Bk' 0).D.length) ++
    (CanAlt.wseg (winv (RankR.ctxR T).inv X) (Bk' 0).p (Bk' 0).q ++
      ((List.range ((turnedX T (winv (RankR.ctxR T).inv X)).length - (0 + 1))).map
        (fun r => (Bk' (0 + 1 + r)).word (winv (RankR.ctxR T).inv X))).flatten) with hY'
  set Q' := CanAlt.altWord (winv (RankR.ctxR T).inv X) q₀' Bk' 0 with hQ'
  have hQ'e : Q' = (winv (RankR.ctxR T).inv X).take q₀' := by
    rw [hQ']; simp [CanAlt.altWord]
  have h2 : RankR.canRw T (RankR.tieCR T) X = winv (RankR.ctxR T).inv Y' ++
      winv (RankR.ctxR T).inv (Bk' 0).D ++ winv (RankR.ctxR T).inv Q' := by
    rw [← hCC, hC'w]
    simp only [winv_append, List.append_assoc]
  have hSl : Sl = winv (RankR.ctxR T).inv D₁ ++ winv (RankR.ctxR T).inv Q' := by
    rw [← winv_append, hQ'e, hD₁, hPP, winv_winv hC.inv_inv]
  obtain ⟨Ph, Sh, hlh, hPh⟩ := hh
  have hmir := RankR.longOcc_winv hC hlh
  rw [hCC] at hmir
  have hhC : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (winv (RankR.ctxR T).inv Sh).length (winv (RankR.ctxR T).inv wh) := ⟨_, _, hmir, rfl⟩
  have lh := congrArg List.length hlh.1
  rw [hCi] at lh
  simp only [List.length_append, winv_length] at lh
  have lC2 := congrArg List.length h2
  simp only [List.length_append, winv_length] at lC2
  have lC' := congrArg List.length hlh.1
  simp only [List.length_append] at lC'
  have hr0 : q₀' + (Bk' 0).D.length < Ph.length + 2 * (τ * b'.length) := by
    rw [hQ0'] at hpro
    by_cases hlt : max Ph.length q₀' ≤ q₀' + (Bk' 0).D.length
    · have hw1 : win (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X)) (max Ph.length q₀')
          (q₀' + (Bk' 0).D.length - max Ph.length q₀') <:+: (Bk' 0).D :=
        TurnProp.win_in hC'w (by rw [hQ0']; omega) (by rw [hQ0']; omega)
      have hf1 : FracPower ch (win (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X))
          (max Ph.length q₀') (q₀' + (Bk' 0).D.length - max Ph.length q₀')) := by
        refine S71.fracPower_infix hfh ?_
        have hwe : win (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X)) Ph.length
            wh.length = wh := win_of_eq hlh.1
        rw [← hwe]
        exact win_sub _ (le_max_left _ _) (by omega) (by omega)
      have := CanAlt.frac_in_side hC B'.sD hch hf1 hw1
      rw [win_length (by omega), hchl, hSτ] at this
      omega
    · omega
  obtain ⟨c₀, hc₀, hfc₀, hθc₀⟩ := (show OccAt (RankR.ctxR T) (5 * τ + 3)
    (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X)) Ph.length wh from
      ⟨Ph, Sh, hlh, rfl⟩).root
  have hc0l : c₀.length = ch.length := by
    refine hC.root_length_eq hch hc₀ hfh hfc₀ ?_
    rw [hchl, hττ]; omega
  have hc0b : c₀.length = b.length := by rw [hc0l, hchl, hbb]
  rw [hc0b] at hθc₀
  have e5 : (5 * τ + 3) * b.length = 4 * (τ * b.length) + (τ + 1) * b.length +
      b.length + b.length := by ring
  rw [← hbb] at hr0
  have hcov := end_cover hC (W := RankR.canRw T (RankR.tieCR T) X) hCw h2 hSE
    (by rw [← hSS]; exact hSl) sEb (side_winv T sD₁) hg hcg hfg hcgl
    hhC (hC.root_inv c₀ hc₀) (fracPower_winv _ hfc₀) (by rw [winv_length, hc0b])
    hg1 hge (by simp only [winv_length]; omega) (by simp only [winv_length]; rw [hSτ]; omega)
    (by simp only [winv_length]; rw [hSτ, hττ]; omega) (by rw [hSτ, hττ, hba]; omega)
  obtain ⟨Pg, Sg, hlg, hPg⟩ := hg
  rw [← hPg, RankR.mirLab_eq hlg]
  have lg := congrArg List.length hlg.1
  simp only [List.length_append] at lg
  simp only [List.length_append, winv_length] at hcov
  omega

theorem mirrorExtraT_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) : MirrorExtraHypT T := by
  intro X E Em hX HT _ hrel
  have hXi := scan_winv_ctxR T (by omega) (by omega) (by omega) hX
  obtain ⟨q₀', Bk', hA', hS', hP'⟩ := CertP.altRunExists'_holds T hτ hn _ hXi
  have H := HT.1
  rw [List.take_length] at H
  exact ⟨q₀', Bk', hA', prefix_fixed T hτ hn hX H hrel hA',
    fun ht' => mirror_start T hT hodd hτ hn hX HT hrel hA' hS' hP' ht'⟩

end Tower

end CorrT

end BurnsideOdd
