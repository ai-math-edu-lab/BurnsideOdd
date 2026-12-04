import BurnsideOdd.CorrTB
import BurnsideOdd.CertQ
import BurnsideOdd.NewLongB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CorrT

open TC CertM CertP GapMid S71 S71b S71c TurnProp

section Overlap

variable {α : Type*} {C : RankCtx α}

theorem frac_two_sides (hC : C.Axioms) {W A U₁ U₂ B D₁ D₂ c : List α}
    (hW : W = A ++ (U₁ ++ U₂) ++ B) (s1 : C.Side D₁) (s2 : C.Side D₂) (i1 : U₁ <:+: D₁)
    (i2 : U₂ <:+: D₂) (hc : c ∈ C.Root) {x L : ℕ} (hf : FracPower c (win W x L))
    (hx : A.length ≤ x) (hxL : x + L ≤ A.length + U₁.length + U₂.length) :
    L < 2 * (C.S * c.length) := by
  have hWl : W.length = A.length + U₁.length + U₂.length + B.length := by
    rw [hW]; simp only [List.length_append]; omega
  have hW1 : W = A ++ U₁ ++ (U₂ ++ B) := by rw [hW]; simp only [List.append_assoc]
  have hW2 : W = (A ++ U₁) ++ U₂ ++ B := by rw [hW]; simp only [List.append_assoc]
  have h0 : 0 < C.S * c.length := by
    have := CanAlt.frac_in_side hC s1 hc (w := []) ⟨0, List.nil_infix⟩ (List.nil_infix)
    simpa using this
  by_cases hx1 : x ≤ A.length + U₁.length
  · set L1 := min L (A.length + U₁.length - x) with hL1
    have hsplit : win W x L = win W x L1 ++ win W (x + L1) (L - L1) := by
      rw [← S71c.win_add]; congr 1; omega
    have f1 : FracPower c (win W x L1) :=
      S71.fracPower_infix hf (by rw [hsplit]; exact (List.prefix_append _ _).isInfix)
    have f2 : FracPower c (win W (x + L1) (L - L1)) :=
      S71.fracPower_infix hf (by rw [hsplit]; exact (List.suffix_append _ _).isInfix)
    have b1 : (win W x L1).length < C.S * c.length :=
      CanAlt.frac_in_side hC s1 hc f1 ((TurnProp.win_in hW1 hx (by omega)).trans i1)
    rw [win_length (by omega)] at b1
    by_cases hL2 : L - L1 = 0
    · omega
    · have b2 : (win W (x + L1) (L - L1)).length < C.S * c.length :=
        CanAlt.frac_in_side hC s2 hc f2
          ((TurnProp.win_in hW2 (by simp only [List.length_append]; omega)
            (by simp only [List.length_append]; omega)).trans i2)
      rw [win_length (by omega)] at b2
      omega
  · have b2 : (win W x L).length < C.S * c.length :=
      CanAlt.frac_in_side hC s2 hc hf
        ((TurnProp.win_in hW2 (by simp only [List.length_append]; omega)
          (by simp only [List.length_append]; omega)).trans i2)
    rw [win_length (by omega)] at b2
    omega

theorem rem_overlap (hC : C.Axioms) {W Q D v E R L D₃ v' E₃ R'' E₂ E₂' S c c' : List α}
    (h1 : W = Q ++ D ++ v ++ E ++ R) (h2 : W = L ++ D₃ ++ v' ++ E₃ ++ R'')
    (hS1 : S = E₂ ++ R) (hS2 : S = E₂' ++ R'')
    (sE : C.Side E) (sE₃ : C.Side E₃) (sE₂ : C.Side E₂) (sE₂' : C.Side E₂')
    (hc : c ∈ C.Root) (hf : FracPower c v) (hc' : c' ∈ C.Root) (hf' : FracPower c' v')
    (hcc : c'.length = c.length)
    (hv : 2 * (C.S * c.length) + (C.τ + 1) * c.length ≤ v.length)
    (hv' : 2 * (C.S * c.length) + (C.τ + 1) * c.length ≤ v'.length) :
    (C.τ + 1) * c.length ≤
      min (Q.length + D.length + v.length) (L.length + D₃.length + v'.length) -
        max (Q.length + D.length) (L.length + D₃.length) := by
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  simp only [List.length_append] at l1 l2
  have hvw : win W (Q.length + D.length) v.length = v := by
    have := win_of_eq (show W = (Q ++ D) ++ v ++ (E ++ R) by rw [h1]; simp only [List.append_assoc])
    simpa using this
  have hvw' : win W (L.length + D₃.length) v'.length = v' := by
    have := win_of_eq
      (show W = (L ++ D₃) ++ v' ++ (E₃ ++ R'') by rw [h2]; simp only [List.append_assoc])
    simpa using this
  have fv : ∀ x L0, Q.length + D.length ≤ x → x + L0 ≤ Q.length + D.length + v.length →
      FracPower c (win W x L0) := fun x L0 h h' =>
    S71.fracPower_infix hf (by rw [← hvw]; exact win_sub W h (by omega) (by omega))
  have fv' : ∀ x L0, L.length + D₃.length ≤ x → x + L0 ≤ L.length + D₃.length + v'.length →
      FracPower c' (win W x L0) := fun x L0 h h' =>
    S71.fracPower_infix hf' (by rw [← hvw']; exact win_sub W h (by omega) (by omega))
  have hS' : E₂ ++ R = E₂' ++ R'' := hS1.symm.trans hS2
  rcases List.append_eq_append_iff.mp hS' with ⟨M, hE₂', hR⟩ | ⟨M, hE₂, hR''⟩
  ·
    have lR := congrArg List.length hR
    simp only [List.length_append] at lR
    have iM : M <:+: E₂' := by rw [hE₂']; exact (List.suffix_append _ _).isInfix
    by_cases hle : L.length + D₃.length + v'.length ≤ Q.length + D.length + v.length
    · have key := frac_two_sides hC (A := L ++ D₃ ++ v') (U₁ := E₃) (U₂ := []) (B := R'')
        (by rw [h2]; simp) sE₃ sE₃ (List.infix_refl _) (List.nil_infix) hc
        (fv (max (L.length + D₃.length + v'.length) (Q.length + D.length))
          (Q.length + D.length + v.length - max (L.length + D₃.length + v'.length)
            (Q.length + D.length)) (by omega) (by omega))
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      omega
    · have key := frac_two_sides hC (A := Q ++ D ++ v) (U₁ := E) (U₂ := M) (B := R'')
        (by rw [h1, hR]; simp) sE sE₂' (List.infix_refl _) iM hc'
        (fv' (max (Q.length + D.length + v.length) (L.length + D₃.length))
          (L.length + D₃.length + v'.length - max (Q.length + D.length + v.length)
            (L.length + D₃.length)) (by omega) (by omega))
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      rw [hcc] at key
      omega
  ·
    have lR := congrArg List.length hR''
    simp only [List.length_append] at lR
    have iM : M <:+: E₂ := by rw [hE₂]; exact (List.suffix_append _ _).isInfix
    by_cases hle : L.length + D₃.length + v'.length ≤ Q.length + D.length + v.length
    · have key := frac_two_sides hC (A := L ++ D₃ ++ v') (U₁ := E₃) (U₂ := M) (B := R)
        (by rw [h2, hR'']; simp) sE₃ sE₂ (List.infix_refl _) iM hc
        (fv (max (L.length + D₃.length + v'.length) (Q.length + D.length))
          (Q.length + D.length + v.length - max (L.length + D₃.length + v'.length)
            (Q.length + D.length)) (by omega) (by omega))
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      omega
    · have key := frac_two_sides hC (A := Q ++ D ++ v) (U₁ := E) (U₂ := []) (B := R)
        (by rw [h1]; simp) sE sE (List.infix_refl _) (List.nil_infix) hc'
        (fv' (max (Q.length + D.length + v.length) (L.length + D₃.length))
          (L.length + D₃.length + v'.length - max (Q.length + D.length + v.length)
            (L.length + D₃.length)) (by omega) (by omega))
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      rw [hcc] at key
      omega

end Overlap

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem posT_one (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    (hS : AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length) (hl : LiveT T X ((turnedX T X).getD j 0)) :
    ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) w ∧
      E ((turnedX T X).getD j 0) ≤ remPos X q₀ Bk j ∧
      ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T)
        ((turnedX T X).getD j 0) P x k y S b →
        remPos X q₀ Bk j + (τ + 1) * b.length ≤ E ((turnedX T X).getD j 0) + w.length := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have K : TC.Std (RankR.ctxR T) := ⟨hC, HX.S_pos, HX.S_le, HX.τ_le⟩
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  obtain ⟨u, hu⟩ : ∃ u, (turnedX T X).getD j 0 = u := ⟨_, rfl⟩
  rw [hu] at hl ⊢
  have hσj : (turnedX T X)[j]? = some u := by
    rw [← hu, CanAlt.getD_lt _ hj]; exact List.getElem?_eq_getElem hj
  obtain ⟨P, x, k, y, S, b, a, vv, Pg, g, Sg, ho, ha, hv, hlongw, hsemiw, hhat, hLg, hEu⟩ :=
    HT.2 j u hσj hj hl
  obtain ⟨a', vv', L', D₁', D₂', D₃', v', E₁', E₂', E₃', R'', x₁, w₁, ha', hv', T', hL', hR',
    hw', -⟩ := hhat
  obtain ⟨ab, hB⟩ := hA.2.1 j hj
  have hvbig := TurnProp.blk_vbig T hC HX hX (le_of_eq (sub_add_cancel _ _)) hB
  obtain ⟨P0, x0, k0, y0, S0, b0, Pb, xb, vvb, Lb, Db₁, Db₂, Eb₁, Eb₂, Rb, h0, hab, habl, -, -, -,
    Tb, -, -, -, -, hfvb, hDv, hℓ, -, hp, -, -⟩ := hB
  have hX0 := TState.occ_word h0
  rw [TState.ofWord_word] at hX0
  have hRb : X.drop (Bk j).p = Rb := by
    rw [← hp]
    exact CanAlt.drop_of_suffix ((show Rb <:+ S0 from ⟨Eb₂, Tb.hR.symm⟩).trans
      ⟨P0 ++ (x0 ++ k0 ++ y0), hX0.symm⟩)
  rw [hu] at h0
  have hs := TState.ofWord_invG hC HX
  have hnd := TState.ofWord_nodup hC HX
  have hsort := TState.ofWord_sorted hC HX
  have hbef : ∀ c ∈ (turnedX T X).take j, c < u := by
    intro c hc
    have h2 := List.pairwise_append.mp (show ((turnedX T X).take j ++ (turnedX T X).drop j).Pairwise
      (· < ·) by rw [List.take_append_drop]; exact hσs)
    refine h2.2.2 c hc u ?_
    rw [List.mem_iff_getElem?]
    exact ⟨0, by rw [List.getElem?_drop, Nat.add_zero]; exact hσj⟩
  obtain ⟨P1, x1, b1, ho1, -⟩ := run_keep_right_occ K ((turnedX T X).take j) _ hs hnd hsort hbef h0
  obtain ⟨-, -, hk, -, hSS, -⟩ := TState.occ_unique hC ho ho1
  obtain ⟨-, hb0, hfb0, hkb0⟩ := occAux_data _ _ _ h0
  have hal : a.length = b0.length :=
    hC.root_length_eq hb0 ha (S71.fracPower_infix hfb0 ⟨x0, y0, rfl⟩)
      (S71.fracPower_infix (RankCtx.IsCompl.fracPower hv) (by rw [hk]; exact ⟨x, y, rfl⟩)) hkb0
  have hapos := (hC.root_primitive a ha).length_pos
  have e5 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  have hθ1 : ((RankR.ctxR T).τ + 1) * a.length ≤ (5 * τ + 3) * a.length :=
    Nat.mul_le_mul_right _ (by rw [hττ]; omega)
  have ha'l : a'.length = a.length := hC.root_length_eq ha ha' (RankCtx.IsCompl.fracPower hv)
    (RankCtx.IsCompl.fracPower hv') (by omega)
  have hcost := hC.cost_remainder ha' hv' T'
  have hclen := RankCtx.IsCompl.length hv'
  rw [ha'l] at hcost hclen
  rw [hSτ] at hcost hsemiw
  have e1 : (5 * τ + 3 + 2 * τ) * a.length = (5 * τ + 3) * a.length + 2 * (τ * a.length) := by
    ring
  have hv'l : (5 * τ + 3) * a.length < v'.length := by omega
  have hfv' : FracPower (winv (RankR.ctxR T).inv a') v' :=
    ⟨(RankR.ctxR T).n, (show v' <:+: vv' from ⟨D₂', E₁', T'.hv.symm⟩).trans
      (List.IsPrefix.isInfix ⟨_, hv'.append_winv⟩)⟩
  have hW1 : ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
      ((turnedX T X).take (j + 1))).word =
      CanAlt.altWord X q₀ Bk j ++ (Bk j).D ++ (Bk j).v ++ (Bk j).E ++ Rb := by
    rw [hS j hj, hRb]; simp only [List.append_assoc]
  have hW2 : ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
      ((turnedX T X).take (j + 1))).word = L' ++ D₃' ++ v' ++ E₃' ++ R'' := by
    rw [hLg.1, hw']
    calc Pg ++ (x₁ ++ v' ++ w₁) ++ Sg = (Pg ++ x₁) ++ v' ++ (w₁ ++ Sg) := by
          simp only [List.append_assoc]
      _ = (L' ++ D₃') ++ v' ++ (E₃' ++ R'') := by rw [hL', hR']
      _ = L' ++ D₃' ++ v' ++ E₃' ++ R'' := by simp only [List.append_assoc]
  have sE : (RankR.ctxR T).Side (Bk j).E := ⟨Eb₁, Eb₂, (Bk j).E, Tb.triE, Or.inr (Or.inr rfl)⟩
  have sEb₂ : (RankR.ctxR T).Side Eb₂ := ⟨Eb₁, Eb₂, (Bk j).E, Tb.triE, Or.inr (Or.inl rfl)⟩
  have sE₃' : (RankR.ctxR T).Side E₃' := ⟨E₁', E₂', E₃', T'.triE, Or.inr (Or.inr rfl)⟩
  have sE₂' : (RankR.ctxR T).Side E₂' := ⟨E₁', E₂', E₃', T'.triE, Or.inr (Or.inl rfl)⟩
  have hcl : (winv (RankR.ctxR T).inv ab).length = a.length := by
    rw [winv_length, habl, hal]
  have hcl' : (winv (RankR.ctxR T).inv a').length = (winv (RankR.ctxR T).inv ab).length := by
    rw [hcl, winv_length, ha'l]
  rw [habl, ← hal] at hvbig
  have e2 : (3 * τ + 2) * a.length = 2 * (τ * a.length) + (τ + 1) * a.length + a.length := by
    ring
  have e3 : (5 * τ + 3) * a.length = 2 * (τ * a.length) + (τ + 1) * a.length +
      (2 * τ + 2) * a.length := by ring
  have hov := rem_overlap hC hW1 hW2 Tb.hR (by rw [← hSS]; exact T'.hR) sE sE₃' sEb₂ sE₂'
    (hC.root_inv ab hab) hfvb (hC.root_inv a' ha') hfv' hcl'
    (by rw [hcl, hSτ, hττ]; omega) (by rw [hcl, hSτ, hττ]; omega)
  rw [hcl, hττ] at hov
  have lL := congrArg List.length hL'
  have lw := congrArg List.length hw'
  simp only [List.length_append] at lL lw
  have hvw : win ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
      ((turnedX T X).take (j + 1))).word
      ((CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length) (Bk j).v.length = (Bk j).v := by
    have := win_of_eq (hW1.trans (show CanAlt.altWord X q₀ Bk j ++ (Bk j).D ++ (Bk j).v ++
      (Bk j).E ++ Rb = (CanAlt.altWord X q₀ Bk j ++ (Bk j).D) ++ (Bk j).v ++
      ((Bk j).E ++ Rb) by simp only [List.append_assoc]))
    simpa using this
  have lW1 := congrArg List.length hW1
  simp only [List.length_append] at lW1
  obtain ⟨hPg, hcovA, -⟩ := occ_cover hC (⟨Pg, Sg, hLg, rfl⟩ : OccAt (RankR.ctxR T) (5 * τ + 3) _
    Pg.length g) (hC.root_inv ab hab) (by rw [hvw]; exact hfvb) (by omega)
    (by rw [hcl, hττ]; omega)
  have hℓD : (Bk j).D.length + (τ + 1) * a.length ≤ (Bk j).ℓ := by
    have hDv' : (Bk j).D.length + (Bk j).v.length ≤ (Bk j).ℓ + (τ + τ + 1) * a.length := by
      have := hDv; rw [hSτ, hττ, habl, ← hal] at this; exact this
    have hvbig' : (3 * τ + 2) * a.length ≤ (Bk j).v.length := hvbig
    have e4 : (τ + τ + 1) * a.length = τ * a.length + (τ + 1) * a.length := by ring
    omega
  have hℓl : (((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ).length = (Bk j).ℓ := by
    rw [List.length_take]; omega
  have hCw : RankR.canRw T (RankR.tieCR T) X = (CanAlt.altWord X q₀ Bk j ++
      ((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ) ++
      (CanAlt.wseg X (Bk j).p (Bk j).q ++ ((List.range ((turnedX T X).length - (j + 1))).map
        (fun r => (Bk (j + 1 + r)).word X)).flatten) := by
    rw [hA.1, CanAlt.altWord_split X q₀ Bk hj]
    simp only [CanAlt.Blk.word, List.append_assoc]
  have hWt : ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
      ((turnedX T X).take (j + 1))).word = (CanAlt.altWord X q₀ Bk j ++
      ((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ) ++
      (((Bk j).D ++ (Bk j).v ++ (Bk j).E).drop (Bk j).ℓ ++ Rb) := by
    rw [hW1]
    conv_lhs => rw [show CanAlt.altWord X q₀ Bk j ++ (Bk j).D ++ (Bk j).v ++ (Bk j).E ++ Rb =
      CanAlt.altWord X q₀ Bk j ++ ((Bk j).D ++ (Bk j).v ++ (Bk j).E) ++ Rb by
        simp only [List.append_assoc], ← List.take_append_drop (Bk j).ℓ ((Bk j).D ++ (Bk j).v ++ (Bk j).E)]
    simp only [List.append_assoc]
  have hlen0 : (CanAlt.altWord X q₀ Bk j ++
      ((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ).length =
      (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ := by
    rw [List.length_append, hℓl]
  have hCt : (RankR.canRw T (RankR.tieCR T) X).take ((CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ) =
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
        ((turnedX T X).take (j + 1))).word.take ((CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ) := by
    rw [hCw, hWt, List.take_left' hlen0, List.take_left' hlen0]
  have lCw := congrArg List.length hCw
  simp only [List.length_append] at lCw
  rw [hℓl] at lCw
  obtain ⟨cg, hcg, hfcg, hθcg⟩ := hLg.2.2
  have hcgl : cg.length = a.length := by
    have := hC.root_length_eq (hC.root_inv a' ha') hcg hfv'
      (S71.fracPower_infix hfcg (show v' <:+: g from ⟨x₁, w₁, hw'.symm⟩))
      (by rw [winv_length, ha'l, hττ]; omega)
    rw [this, winv_length, ha'l]
  set r := (CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length with hr
  set L0 := r + (τ + 1) * a.length - Pg.length with hL0
  have hgw : win ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
      ((turnedX T X).take (j + 1))).word Pg.length g.length = g := win_of_eq hLg.1
  have lPg := congrArg List.length hLg.1
  simp only [List.length_append] at lPg
  have hfwin : FracPower cg (win (RankR.canRw T (RankR.tieCR T) X) Pg.length L0) := by
    rw [win_take_eq hCt (by omega)]
    exact S71.fracPower_infix hfcg (by rw [← hgw]; exact win_sub _ le_rfl (by omega) (by omega))
  obtain ⟨w, hwC⟩ := OccAt.of_label hC HCw (HT.1.mem u hl).2
  rw [hEu] at hwC ⊢
  have hwlong : (τ + 1) * cg.length ≤ w.length := by
    by_contra hcon
    push Not at hcon
    obtain ⟨cw, hcw, hfcw, hθcw⟩ := hwC.root
    obtain ⟨Pw, Sw, hlw, hPw⟩ := hwC
    have hww : win (RankR.canRw T (RankR.tieCR T) X) Pg.length w.length = w := by
      rw [← hPw]; exact win_of_eq hlw.1
    have lC := congrArg List.length hlw.1
    simp only [List.length_append] at lC
    have hf1 : FracPower cg w := S71.fracPower_infix hfwin
      (by rw [← hww]; exact win_sub _ le_rfl (by rw [hcgl] at hcon; omega) (by omega))
    have h1 := frac_meet hC hcg hcw hf1 hfcw (by rw [hττ]; exact hcon)
    have h2 : ((RankR.ctxR T).τ + 1) * cw.length ≤ (5 * τ + 3) * cw.length :=
      Nat.mul_le_mul_right _ (by rw [hττ]; omega)
    omega
  obtain ⟨-, hcovC, -⟩ := occ_cover hC hwC hcg hfwin (by omega) (by rw [hττ]; rw [hcgl] at hwlong ⊢; omega)
  refine ⟨w, hwC, by simp only [remPos]; omega, fun P2 x2 k2 y2 S2 b2 ho2 => ?_⟩
  obtain ⟨-, -, -, -, -, hbb⟩ := TState.occ_unique hC h0 ho2
  simp only [remPos]
  rw [hbb, ← hal]
  omega

end Tower

end CorrT

end BurnsideOdd
