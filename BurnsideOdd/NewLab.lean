import BurnsideOdd.CorrTC
import BurnsideOdd.NewShift
import BurnsideOdd.RunImg

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CorrT

open TC CertM CertP GapMid S71 S71b S71c TurnProp

section Frozen

variable {α : Type*} {C : RankCtx α}

theorem live_frozen (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X) {σ : List ℕ}
    {x : ℕ} {P0 x0 k0 y0 S0 b0 : List α} (h0 : (TState.ofWord C θ X).Occ C x P0 x0 k0 y0 S0 b0)
    {j0 M : ℕ} (hj0 : j0 ≤ σ.length)
    (H1 : ∀ i, 1 ≤ i → i ≤ j0 → ∃ L₁ Y L' : List α, X = L₁ ++ Y ∧ L₁.length < P0.length ∧
      ((TState.ofWord C θ X).run C (σ.take i)).word = L' ++ Y)
    (H2 : ∀ i, j0 ≤ i → i ≤ σ.length → ((TState.ofWord C θ X).run C (σ.take i)).word.take M =
      ((TState.ofWord C θ X).run C (σ.take j0)).word.take M)
    (H3 : ((TState.ofWord C θ X).run C (σ.take j0)).word.length - S0.length < M)
    (H3' : S0 ≠ [])
    (H4 : ∀ c ∈ σ.take j0, c < x) (H5 : ∀ c ∈ σ.drop j0, x < c) :
    Live C θ X σ σ.length x ∧ ∀ (W : List α) (E : ℕ ≃ ℕ),
      Corr C θ X σ W E (Live C θ X σ σ.length) →
      E x = ((TState.ofWord C θ X).run C (σ.take j0)).word.length - S0.length -
        (x0 ++ k0 ++ y0).length := by
  classical
  have K : TC.Std C := ⟨hC, HX.S_pos, HX.S_le, HX.τ_le⟩
  have hs := TState.ofWord_invG hC HX
  have hnd := TState.ofWord_nodup hC HX
  have hsort := TState.ofWord_sorted hC HX
  obtain ⟨hM0, hb0, hfb0, hkb0⟩ := occAux_data _ _ _ h0
  have hX0 := TState.occ_word h0
  rw [TState.ofWord_word] at hX0
  have lX0 := congrArg List.length hX0
  simp only [List.length_append] at lX0
  have hS0 : 0 < S0.length := List.length_pos_iff.mpr H3'
  have stageL : ∀ i, i ≤ j0 → ∃ (P' b' : List α),
      ((TState.ofWord C θ X).run C (σ.take i)).Occ C x P' x0 k0 y0 S0 b' ∧
      b'.length = b0.length ∧ P'.length + (x0 ++ k0 ++ y0).length + S0.length =
        ((TState.ofWord C θ X).run C (σ.take i)).word.length := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · refine ⟨P0, b0, h0, rfl, ?_⟩
      show _ = (TState.ofWord C θ X).word.length
      rw [TState.ofWord_word]
      simp only [List.length_append] at lX0 ⊢
      omega
    · have hbef : ∀ c ∈ σ.take i, c < x := by
        intro c hc
        apply H4 c
        have : σ.take i = (σ.take j0).take i := by rw [List.take_take, Nat.min_eq_left hi]
        rw [this] at hc
        exact List.mem_of_mem_take hc
      obtain ⟨P', x', b', ho', hb'⟩ := run_keep_right_occ K (σ.take i) _ hs hnd hsort hbef h0
      obtain ⟨L₁, Y, L', hXY, hL₁, hW⟩ := H1 i hi1 hi
      obtain ⟨P'', h1, hM'', -⟩ := L510.maxOcc_common_suffix (L' := L') hC
        (show L₁ ++ Y = P0 ++ (x0 ++ k0 ++ y0) ++ S0 by rw [← hXY]; exact hX0) hM0 hL₁
      have hW' := TState.occ_word ho'
      obtain ⟨hM', hb'r, hfb', -⟩ := occAux_data _ _ _ ho'
      have eqW : P' ++ (x' ++ k0 ++ y0) ++ S0 = P'' ++ (x0 ++ k0 ++ y0) ++ S0 :=
        hW'.symm.trans (hW.trans h1)
      have lW := congrArg List.length eqW
      simp only [List.length_append] at lW
      have hP : P'.length = P''.length := by
        rcases lt_trichotomy P'.length P''.length with h | h | h
        · have := hC.occ_overlap eqW hM' hb'r hfb' hM'' hb0 hfb0 h
          rw [hb', Nat.min_self] at this
          simp only [List.length_append] at this
          omega
        · exact h
        · have := hC.occ_overlap eqW.symm hM'' hb0 hfb0 hM' hb'r hfb' h
          rw [hb', Nat.min_self] at this
          simp only [List.length_append] at this
          omega
      obtain ⟨-, hu, -⟩ := RankCtx.maxOcc_eq_of_start rfl eqW hM' hM'' hP
      have hx' : x' = x0 := by
        have h2 : (x' ++ k0) ++ y0 = (x0 ++ k0) ++ y0 := hu
        exact List.append_cancel_right (List.append_cancel_right h2)
      subst hx'
      refine ⟨P', b', ho', hb', ?_⟩
      rw [hW']
      simp only [List.length_append]
  obtain ⟨Pj, bj, hoj, hbj, hlj⟩ := stageL j0 le_rfl
  have stageR : ∀ i, j0 ≤ i → i ≤ σ.length → ∃ (S' b' : List α),
      ((TState.ofWord C θ X).run C (σ.take i)).Occ C x Pj x0 k0 y0 S' b' ∧
      b'.length = b0.length := by
    intro i hi1 hi2
    have hsplit : σ.take i = σ.take j0 ++ (σ.take i).drop j0 := by
      conv_lhs => rw [← List.take_append_drop j0 (σ.take i)]
      rw [List.take_take, Nat.min_eq_left hi1]
    have hafter : ∀ c ∈ (σ.take i).drop j0, x < c := by
      intro c hc
      apply H5 c
      have e : σ.drop j0 = (σ.take i).drop j0 ++ σ.drop i := by
        conv_lhs => rw [← List.take_append_drop i σ]
        rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
      rw [e]
      exact List.mem_append_left _ hc
    have hs0 := TState.invG_run hC K.S1 K.Sle K.τS (σ.take j0) _ hs
    have hnd0 := TState.labels_run_nodup C (σ.take j0) _ hnd
    have hsort0 := sorted_run (C := C) (σ.take j0) _ hsort
    obtain ⟨y', S', b', ho', hb'⟩ :=
      run_keep_left_occ K ((σ.take i).drop j0) _ hs0 hnd0 hsort0 hafter hoj
    rw [← TC.run_append, ← hsplit] at ho'
    have hWj := TState.occ_word hoj
    have hWi := TState.occ_word ho'
    obtain ⟨hMi, -, -, -⟩ := occAux_data _ _ _ ho'
    obtain ⟨hMj, -, -, -⟩ := occAux_data _ _ _ hoj
    set Wj := ((TState.ofWord C θ X).run C (σ.take j0)).word with hWjdef
    set Wi := ((TState.ofWord C θ X).run C (σ.take i)).word with hWidef
    have lWj := congrArg List.length hWj
    simp only [List.length_append] at lWj
    have hA : Wj.take M ++ Wj.drop M = Pj ++ (x0 ++ k0 ++ y0) ++ S0 := by
      rw [List.take_append_drop]; exact hWj
    obtain ⟨S'', h2, hM2⟩ := L519.maxOcc_common_prefix (R' := Wi.drop M) hA hMj
      (by rw [List.length_take]; omega)
    have hWi' : Wi = Pj ++ (x0 ++ k0 ++ y0) ++ S'' := by
      rw [← h2, ← H2 i hi1 hi2, List.take_append_drop]
    obtain ⟨-, hu, -⟩ := RankCtx.maxOcc_eq_of_start hWi hWi' hMi hM2 rfl
    have hy : y' = y0 := by
      have h3 : (x0 ++ k0) ++ y' = (x0 ++ k0) ++ y0 := hu
      exact List.append_cancel_left h3
    subst hy
    exact ⟨S', b', ho', by rw [hb', hbj]⟩
  have hxσ : x ∉ σ := by
    intro h
    rw [← List.take_append_drop j0 σ] at h
    rcases List.mem_append.mp h with h | h
    · exact lt_irrefl _ (H4 x h)
    · exact lt_irrefl _ (H5 x h)
  have hθw : θ * b0.length ≤ (x0 ++ k0 ++ y0).length := by
    apply CertM.side_nil_long hC HX (d := x)
    rw [TState.side_of_not_mem (by simp)]
    exact ⟨P0, x0, k0, y0, S0, b0, h0, rfl, rfl⟩
  have hlive : Live C θ X σ σ.length x := by
    refine ⟨occAux_mem _ _ _ h0, fun i hi1 hi2 z B hz => ?_⟩
    have hxi : x ∉ σ.take i := fun h => hxσ (List.mem_of_mem_take h)
    rw [TState.side_of_not_mem hxi] at hz
    obtain ⟨P, x', k, y, S, b, ho, rfl, rfl⟩ := hz
    rcases le_total i j0 with h | h
    · obtain ⟨P', b', ho', hb', -⟩ := stageL i h
      obtain ⟨-, rfl, rfl, rfl, -, e4⟩ := TState.occ_unique hC ho' ho
      rw [e4, hb']; exact hθw
    · obtain ⟨S', b', ho', hb'⟩ := stageR i h hi2
      obtain ⟨-, rfl, rfl, rfl, -, e4⟩ := TState.occ_unique hC ho' ho
      rw [e4, hb']; exact hθw
  refine ⟨hlive, fun W E H => ?_⟩
  obtain ⟨S', b', ho', -⟩ := stageR σ.length hj0 le_rfl
  rw [List.take_length] at ho'
  rw [H.pos x hlive hxσ _ _ _ _ _ _ ho']
  omega

end Frozen

section Lists

theorem mem_take_le {σ : List ℕ} (hs : σ.Pairwise (· < ·)) {j c : ℕ} (hj : j < σ.length)
    (hc : c ∈ σ.take (j + 1)) : c ≤ σ.getD j 0 := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hc
  rw [List.length_take] at hi
  rw [List.getElem_take] at e
  rw [CanAlt.getD_lt σ hj, ← e]
  rcases Nat.lt_or_ge i j with h | h
  · exact le_of_lt (List.pairwise_iff_getElem.mp hs i j (by omega) hj h)
  · have : i = j := by omega
    subst this; exact le_rfl

theorem mem_drop_ge {σ : List ℕ} (hs : σ.Pairwise (· < ·)) {j c : ℕ} (hj : j < σ.length)
    (hc : c ∈ σ.drop j) : σ.getD j 0 ≤ c := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hc
  rw [List.length_drop] at hi
  rw [List.getElem_drop] at e
  rw [CanAlt.getD_lt σ hj, ← e]
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; exact le_rfl
  · exact le_of_lt (List.pairwise_iff_getElem.mp hs j (j + i) hj (by omega) (by omega))

theorem altWord_prefix {β : Type*} (W : List β) (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk β) {a b : ℕ}
    (h : a ≤ b) : CanAlt.altWord W q₀ Bk a <+: CanAlt.altWord W q₀ Bk b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih =>
    rw [CanAlt.altWord_succ]
    exact ih.trans (List.prefix_append _ _)

end Lists

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem occ_turned (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {j : ℕ} (hj : j < (turnedX T X).length) :
    ∃ P x k y S b : Wd m, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T)
      ((turnedX T X).getD j 0) P x k y S b :=
  TState.occ_exists (TState.ofWord_invG hC HX) (mem_labels_of_canCfg (getD_mem hj))

theorem blk_data (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X)
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    {j : ℕ} (hj : j < (turnedX T X).length) :
    ∃ a : Wd m, BlkF (RankR.ctxR T) (RankR.canRw T (RankR.tieCR T) X) (CanAlt.altWord X q₀ Bk j)
      (Bk j).D (Bk j).v (Bk j).E
      (CanAlt.wseg X (Bk j).p (Bk j).q ++ ((List.range ((turnedX T X).length - (j + 1))).map
        (fun r => (Bk (j + 1 + r)).word X)).flatten) a (Bk j).ℓ ∧
      (3 * τ + 2) * a.length ≤ (Bk j).v.length ∧
      (Bk j).D.length + (τ + 1) * a.length ≤ (Bk j).ℓ ∧
      ((Bk j).ℓ < ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length → (Bk j).q = (Bk j).p) ∧
      BlkPos X (Bk j) ∧
      ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T)
        ((turnedX T X).getD j 0) P x k y S b →
        b.length = a.length ∧ P.length + (x ++ k ++ y).length ≤ (Bk j).p := by
  obtain ⟨a, hB⟩ := hA.2.1 j hj
  have hvb := TurnProp.blk_vbig T hC HX hX (le_of_eq (sub_add_cancel _ _)) hB
  obtain ⟨u, -, -, -, hsD, hsE, hfv, ha⟩ := CanAlt.blkA_facts hB
  obtain ⟨P0, x0, k0, y0, S0, b0, Pb, xb, vvb, Lb, Db₁, Db₂, Eb₁, Eb₂, Rb, h0, -, habl, -, -, -,
    Tb, -, -, -, -, -, hDv, hℓ, hcut, hp, hpq, hqX⟩ := hB
  rw [RankR.ctxR_S, RankR.ctxR_τ] at hDv
  have e1 : (τ + τ + 1) * a.length = τ * a.length + (τ + 1) * a.length := by ring
  have e2 : (3 * τ + 2) * a.length = τ * a.length + 2 * ((τ + 1) * a.length) := by ring
  have hX0 := TState.occ_word h0
  rw [TState.ofWord_word] at hX0
  have lX0 := congrArg List.length hX0
  have lS := congrArg List.length Tb.hR
  simp only [List.length_append] at lX0 lS
  refine ⟨a, ⟨?_, hℓ, ha, hsD, hsE, hfv, ?_, ?_⟩, hvb, by omega, hcut, ⟨hℓ, hpq, hqX⟩, ?_⟩
  · rw [hA.1, CanAlt.altWord_split X q₀ Bk hj]
    simp only [CanAlt.Blk.word, List.append_assoc]
  · rw [RankR.ctxR_τ]; omega
  · rw [RankR.ctxR_τ]; omega
  · intro P x k y S b ho
    obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := TState.occ_unique hC h0 ho
    refine ⟨by rw [e, habl], ?_⟩
    simp only [List.length_append]
    omega

theorem img_turn (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    (hS : AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length) {P x k y S b : Wd m}
    (h0 : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T)
      ((turnedX T X).getD j 0) P x k y S b) :
    ∃ (w c : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (E ((turnedX T X).getD j 0)) w ∧
      E ((turnedX T X).getD j 0) ≤ remPos X q₀ Bk j ∧
      remPos X q₀ Bk j + (τ + 1) * b.length ≤ E ((turnedX T X).getD j 0) + w.length ∧
      c ∈ (RankR.ctxR T).Root ∧ FracPower c w ∧ c.length = b.length := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hl : LiveT T X ((turnedX T X).getD j 0) :=
    live_turned_tower T hτ hn (RankR.tieCR T) hX (getD_mem hj) _
  obtain ⟨w, hw, h1, h2⟩ := posT_one T hτ hn hX hA hS HT hj hl
  have h2' := h2 P x k y S b h0
  obtain ⟨a, B, hvb, hDl, -, -, hfacts⟩ := blk_data T hC HX hX hA hj
  obtain ⟨hba, -⟩ := hfacts P x k y S b h0
  obtain ⟨c, hc, hfc, -⟩ := hw.root
  simp only [remPos] at h1 h2' ⊢
  have hbl := B.len
  have hapos := (hC.root_primitive a B.root).length_pos
  have e2 : (3 * τ + 2) * a.length = 2 * (τ * a.length) + (τ + 1) * a.length + a.length := by
    ring
  have hmin : (τ + 1) * b.length ≤ min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length := by
    rw [hba]; omega
  have hend := hw.end_le
  have hwin1 : FracPower (winv (RankR.ctxR T).inv a)
      (win (RankR.canRw T (RankR.tieCR T) X)
        ((CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length) ((τ + 1) * b.length)) :=
    S71.fracPower_infix B.vk (win_sub _ le_rfl (by omega) (by omega))
  have hwin2 : FracPower c (win (RankR.canRw T (RankR.tieCR T) X)
      ((CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length) ((τ + 1) * b.length)) :=
    S71.fracPower_infix hfc (by rw [← hw.win]; exact win_sub _ h1 (by omega) hend)
  have hcl := hC.root_length_eq (hC.root_inv a B.root) hc hwin1 hwin2
    (by rw [win_length (by omega), winv_length, hττ, hba])
  refine ⟨w, c, hw, h1, h2', hc, hfc, by rw [hcl, winv_length, hba]⟩

theorem eq_img_turn (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    (hS : AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length) {P x k y S b : Wd m}
    (h0 : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T)
      ((turnedX T X).getD j 0) P x k y S b)
    {s : ℕ} {w' : Wd m}
    (hs : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) s w')
    (hsr : s ≤ remPos X q₀ Bk j)
    (hor : E ((turnedX T X).getD j 0) ≤ s ∨ remPos X q₀ Bk j + (τ + 1) * b.length ≤ s + w'.length) :
    s = E ((turnedX T X).getD j 0) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  obtain ⟨w, c, hw, h1, h2, hc, hfc, hcl⟩ := img_turn T hτ hn hX hA hS HT hj h0
  obtain ⟨c', hc', hfc', -⟩ := hs.root
  rcases lt_trichotomy s (E ((turnedX T X).getD j 0)) with h | h | h
  · have ho := hs.overlap hC hw h hc' hfc' hc hfc
    have hm : ((RankR.ctxR T).τ + 1) * min c'.length c.length ≤ (τ + 1) * b.length := by
      rw [hττ, ← hcl]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    rcases hor with h' | h'
    · omega
    · omega
  · exact h
  · have ho := hw.overlap hC hs h hc hfc hc' hfc'
    have hm : ((RankR.ctxR T).τ + 1) * min c.length c'.length ≤ (τ + 1) * b.length := by
      rw [hττ, ← hcl]; exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    omega

theorem p_mono (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X)
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    {i i' : ℕ} (hii : i ≤ i') (hi' : i' < (turnedX T X).length) : (Bk i).p ≤ (Bk i').p := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have hs := TState.ofWord_invG hC HX
    obtain ⟨P, x, k, y, S, c, ho⟩ := occ_turned T hC HX hi'
    have hq := hA.2.2.1 b hi' P x k y S c ho
    obtain ⟨_, -, -, -, -, ⟨-, hpq, -⟩, -⟩ := blk_data T hC HX hX hA (show b < _ by omega)
    obtain ⟨_, -, -, -, -, -, hf⟩ := blk_data T hC HX hX hA hi'
    have h1 := (hf P x k y S c ho).2
    have h2 := ih (by omega)
    simp only [List.length_append] at hq h1
    omega

theorem lt_label_of_end (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {s c : ℕ} {w P x k y S b : Wd m}
    (hw : OccAt (RankR.ctxR T) (5 * τ + 3) X s w)
    (ho : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) c P x k y S b)
    (hlt : s + w.length < (P ++ x).length) : s < c := by
  obtain ⟨hPc, hl⟩ := TState.ofWord_occ hC HX ho
  have hoc : OccAt (RankR.ctxR T) (5 * τ + 3) X c (x ++ k ++ y) := ⟨P, S, hl, hPc⟩
  simp only [List.length_append] at hlt
  rcases lt_trichotomy s c with h | h | h
  · exact h
  · subst h
    have := OccAt.unique hw hoc
    subst this
    simp only [List.length_append] at hlt
    omega
  · have := OccAt.lt_end hC (by rw [RankR.ctxR_τ]; omega) hoc hw h
    simp only [List.length_append] at this
    omega

theorem img_kind4 (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    (hS : AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length) {s : ℕ} {w : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) s w)
    (hs : (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ < s)
    (he : s + w.length < (CanAlt.altWord X q₀ Bk (j + 1)).length) :
    ∃ x, LiveT T X x ∧ E x = s ∧ (∀ c ∈ (turnedX T X).take (j + 1), c < x) ∧
      (∀ c ∈ (turnedX T X).drop (j + 1), x < c) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  obtain ⟨a, B, -, -, hcut, hpos, hfacts⟩ := blk_data T hC HX hX hA hj
  have hlen1 := altLen_succ X q₀ Bk j hpos
  obtain ⟨hℓ, hpq, hqX⟩ := hpos
  have huncut : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length := by
    by_contra hne
    have := hcut (by omega)
    omega
  set Q := CanAlt.altWord X q₀ Bk j with hQ
  set K := ((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ with hK
  set G := CanAlt.wseg X (Bk j).p (Bk j).q with hG
  have hKl : K.length = (Bk j).ℓ := by rw [hK, List.length_take]; omega
  have hGl : G.length = (Bk j).q - (Bk j).p := by
    rw [hG]; unfold CanAlt.wseg; rw [List.length_take, List.length_drop]; omega
  have hKe : K = (Bk j).D ++ (Bk j).v ++ (Bk j).E := by
    rw [hK]; exact List.take_of_length_le (by omega)
  have eword : (Bk j).word X = ((Bk j).D ++ (Bk j).v ++ (Bk j).E) ++
      CanAlt.wseg X (Bk j).p (Bk j).q := by
    rw [CanAlt.Blk.word, List.take_of_length_le (by omega)]
  have huncut' : (Bk j).ℓ = (Bk j).D.length + (Bk j).v.length + (Bk j).E.length := by
    rw [huncut]; simp only [List.length_append]
  obtain ⟨P, S, hl, hP⟩ := ho
  rw [B.word, show Q ++ K ++ (G ++ ((List.range ((turnedX T X).length - (j + 1))).map
    (fun r => (Bk (j + 1 + r)).word X)).flatten) = Q ++ K ++ G ++ ((List.range
    ((turnedX T X).length - (j + 1))).map (fun r => (Bk (j + 1 + r)).word X)).flatten by
      simp only [List.append_assoc]] at hl
  obtain ⟨S'', h2⟩ := L519.longOcc_common_prefix (R' := X.drop (Bk j).q) hl
    (by simp only [List.length_append]; omega)
  rw [show Q ++ K ++ G ++ X.drop (Bk j).q = (Q ++ K) ++ (G ++ X.drop (Bk j).q) by
    simp only [List.append_assoc]] at h2
  obtain ⟨P', h4, hlen⟩ := L510.longOcc_common_suffix (L' := X.take (Bk j).p) hC h2
    (by simp only [List.length_append]; omega)
  have eX : X.take (Bk j).p ++ (G ++ X.drop (Bk j).q) = X := by
    rw [hG]
    unfold CanAlt.wseg
    have : X.drop (Bk j).q = (X.drop (Bk j).p).drop ((Bk j).q - (Bk j).p) := by
      rw [List.drop_drop, Nat.add_sub_cancel' hpq]
    rw [this, List.take_append_drop, List.take_append_drop]
  rw [eX] at h4
  have hpl : (X.take (Bk j).p).length = (Bk j).p := by rw [List.length_take]; omega
  simp only [List.length_append, hpl] at hlen
  have lX := congrArg List.length h4.1
  simp only [List.length_append] at lX
  obtain ⟨-, x0, k0, y0, b0, hw0, h0⟩ := TState.ofWord_occ_of_long hC HX h4
  have hujp := (blk_basic T hC HX hA hj).1
  have hH4 : ∀ c ∈ (turnedX T X).take (j + 1), c < P'.length := by
    intro c hc
    have := mem_take_le hσs hj hc
    omega
  have hH5 : ∀ c ∈ (turnedX T X).drop (j + 1), P'.length < c := by
    intro c hc
    have hj1 : j + 1 < (turnedX T X).length := by
      by_contra hcon
      rw [List.drop_of_length_le (by omega)] at hc
      simp at hc
    have hge := mem_drop_ge hσs hj1 hc
    obtain ⟨P1, x1, k1, y1, S1, b1, ho1⟩ := occ_turned T hC HX hj1
    have hq := hA.2.2.1 j hj1 P1 x1 k1 y1 S1 b1 ho1
    have := lt_label_of_end T hC HX (⟨P', S'', h4, rfl⟩ : OccAt _ _ X P'.length w) ho1
      (by omega)
    omega
  have hH1 : ∀ i, 1 ≤ i → i ≤ j + 1 → ∃ L₁ Y L' : Wd m, X = L₁ ++ Y ∧ L₁.length < P'.length ∧
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
        ((turnedX T X).take i)).word = L' ++ Y := by
    intro i hi1 hi2
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hpm := p_mono T hC HX hX hA (show i' ≤ j by omega) hj
    obtain ⟨_, -, -, -, -, ⟨-, -, hqX'⟩, -⟩ := blk_data T hC HX hX hA (show i' < _ by omega)
    refine ⟨X.take (Bk i').p, X.drop (Bk i').p,
      CanAlt.altWord X q₀ Bk i' ++ ((Bk i').D ++ (Bk i').v ++ (Bk i').E),
      (List.take_append_drop _ _).symm, by rw [List.length_take]; omega, ?_⟩
    rw [hS i' (by omega)]
  have hpre : ∀ i, j + 1 ≤ i → i ≤ (turnedX T X).length →
      CanAlt.altWord X q₀ Bk (j + 1) <+:
        ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
          ((turnedX T X).take i)).word := by
    intro i hi1 hi2
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [hS i' (by omega)]
    rcases Nat.lt_or_ge j i' with h | h
    · exact (altWord_prefix X q₀ Bk (show j + 1 ≤ i' by omega)).trans
        ((List.prefix_append _ _).trans (List.prefix_append _ _))
    · rw [show i' = j by omega, CanAlt.altWord_succ, eword]
      refine ⟨(X.drop (Bk j).p).drop ((Bk j).q - (Bk j).p), ?_⟩
      unfold CanAlt.wseg
      simp only [List.append_assoc, List.take_append_drop]
  have hH2 : ∀ i, j + 1 ≤ i → i ≤ (turnedX T X).length →
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
        ((turnedX T X).take i)).word.take (CanAlt.altWord X q₀ Bk (j + 1)).length =
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
        ((turnedX T X).take (j + 1))).word.take (CanAlt.altWord X q₀ Bk (j + 1)).length := by
    intro i hi1 hi2
    rw [← List.prefix_iff_eq_take.mp (hpre i hi1 hi2),
      ← List.prefix_iff_eq_take.mp (hpre (j + 1) le_rfl hj)]
  have hWj := hS j hj
  have lWj := congrArg List.length hWj
  simp only [List.length_append, List.length_drop] at lWj
  have hS'' : S'' ≠ [] := by
    intro h; rw [h] at lX; simp only [List.length_nil] at lX; omega
  obtain ⟨hlive, hE⟩ := live_frozen hC HX h0 (j0 := j + 1)
    (M := (CanAlt.altWord X q₀ Bk (j + 1)).length) hj hH1 hH2
    (by rw [hWj, ← hQ]; simp only [List.length_append, List.length_drop]; omega) hS''
    hH4 hH5
  have HC := HT.1
  rw [List.take_length] at HC
  refine ⟨P'.length, hlive, ?_, hH4, hH5⟩
  rw [hE _ E HC, hWj, ← hw0, ← hQ]
  simp only [List.length_append, List.length_drop]
  omega

theorem img_pre (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    (hS : AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X))
    {s : ℕ} {w : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) s w)
    (he : s + w.length < q₀) :
    ∃ x, LiveT T X x ∧ E x = s ∧ ∀ c ∈ turnedX T X, x < c := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hq0 : q₀ ≤ X.length ∧ ∀ c ∈ turnedX T X, s < c := by
    rcases Nat.eq_zero_or_pos (turnedX T X).length with h0 | h0
    · refine ⟨by rw [hA.2.2.2.1 h0], fun c hc => ?_⟩
      rw [List.length_eq_zero_iff] at h0
      rw [h0] at hc; simp at hc
    · obtain ⟨P1, x1, k1, y1, S1, b1, ho1⟩ := occ_turned T hC HX h0
      obtain ⟨hq, -⟩ := (hA.2.2.2.2 h0).2 P1 x1 k1 y1 S1 b1 ho1
      have hX1 := TState.occ_word ho1
      rw [TState.ofWord_word] at hX1
      have lX1 := congrArg List.length hX1
      simp only [List.length_append] at lX1 hq
      have hlong : OccAt (RankR.ctxR T) (5 * τ + 3) X s w := by
        obtain ⟨P, S, hl, hP⟩ := ho
        rw [hA.1] at hl
        unfold CanAlt.altWord at hl
        obtain ⟨S', h2⟩ := L519.longOcc_common_prefix (R' := X.drop q₀) hl
          (by rw [List.length_take]; omega)
        rw [List.take_append_drop] at h2
        exact ⟨P, S', h2, hP⟩
      have hlt := lt_label_of_end T hC HX hlong ho1 (by simp only [List.length_append]; omega)
      refine ⟨by omega, fun c hc => ?_⟩
      have := mem_drop_ge hσs h0 (show c ∈ (turnedX T X).drop 0 by simpa using hc)
      omega
  obtain ⟨hq0X, hall⟩ := hq0
  obtain ⟨P, S, hl, hP⟩ := ho
  rw [hA.1] at hl
  unfold CanAlt.altWord at hl
  obtain ⟨S', h2⟩ := L519.longOcc_common_prefix (R' := X.drop q₀) hl
    (by rw [List.length_take]; omega)
  rw [List.take_append_drop] at h2
  have lX := congrArg List.length h2.1
  simp only [List.length_append] at lX
  obtain ⟨-, x0, k0, y0, b0, hw0, h0⟩ := TState.ofWord_occ_of_long hC HX h2
  have hS' : S' ≠ [] := by
    intro h; rw [h] at lX; simp only [List.length_nil] at lX; omega
  have hW0 : ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
      ((turnedX T X).take 0)).word = X := by
    rw [List.take_zero]; exact TState.ofWord_word _ _ X
  have hH2 : ∀ i, 0 ≤ i → i ≤ (turnedX T X).length →
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
        ((turnedX T X).take i)).word.take q₀ =
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
        ((turnedX T X).take 0)).word.take q₀ := by
    intro i _ hi2
    rw [hW0]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [hW0]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hS i' (by omega)]
      unfold CanAlt.altWord
      rw [List.append_assoc, List.append_assoc,
        List.take_left' (by rw [List.length_take]; omega)]
  obtain ⟨hlive, hE⟩ := live_frozen hC HX h0 (j0 := 0) (M := q₀) (Nat.zero_le _)
    (fun i h1 h2 => absurd h2 (by omega)) hH2 (by rw [hW0]; omega) hS'
    (fun c hc => by simp at hc) (fun c hc => by rw [List.drop_zero] at hc; have := hall c hc; omega)
  have HC := HT.1
  rw [List.take_length] at HC
  refine ⟨P.length, hlive, ?_, fun c hc => by have := hall c hc; omega⟩
  rw [hE _ E HC, hW0, ← hw0]
  omega

end Tower

end CorrT

end BurnsideOdd
