import BurnsideOdd.Splice12C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
namespace BurnsideOdd.Reduction
open Low RankR Ind RankCtx S71 S71b S71c S71d L510 Thin Rank2 Blk LetterY6 GapMid GapMid2 Letter6 RunCls
private theorem phaseInside {α : Type*} {X : List α} {d : α} {τ : ℕ}
    (htau : 0 < τ) (hd : List.replicate τ d <:+: X) :
    ∃ t, t < X.length ∧ t + τ ≤ X.length ∧ ∀ i, i < τ → pw X (t+i) = some d := by
  obtain ⟨P,Q,h⟩ := hd
  subst X
  refine ⟨P.length, by simp; omega, by simp, ?_⟩
  intro i hi
  rw [pw_of_lt (by simp; omega)]
  simp [List.append_assoc, List.getElem?_append_right, List.getElem?_append_left, hi]

section Block

variable {m : ℕ}

theorem gap3 {τ : ℕ} (hτ1 : 1 ≤ τ) {X : Wd m} {d : Fin m × Bool} (hXr : CycRed X)
    (hnd : ∃ z ∈ X, z ≠ d) {t : ℕ} (ht : t < X.length) (hfit : t + τ ≤ X.length)
    (htd : ∀ i, i < τ → pw X (t + i) = some d) (hXτ : τ ≤ X.length)
    {W Pre R₀ : Wd m} (hW : W = Pre ++ (List.replicate 3 X).flatten ++ R₀) {q q' : ℕ}
    (hq : q ≤ Pre.length + t + τ) (hq' : Pre.length + t + 2 * X.length ≤ q')
    (hqW : q' ≤ W.length) : LBlock τ (win W q (q' - q)) := by
  have hWl := pow_len hW
  obtain ⟨q₀, h01, h02, h03⟩ : ∃ q₀, q ≤ q₀ ∧ Pre.length ≤ q₀ ∧ q₀ ≤ Pre.length + t + τ :=
    ⟨q + (Pre.length - q), by omega, by omega, by omega⟩
  obtain ⟨e, he1, he2, he3⟩ : ∃ e, e ≤ q' ∧ e ≤ Pre.length + 3 * X.length ∧
      Pre.length + t + 2 * X.length ≤ e :=
    ⟨q' - (q' - (Pre.length + 3 * X.length)), by omega, by omega, by omega⟩
  have hsplit : win W q (q' - q) = win W q (q₀ - q) ++ win W q₀ (e - q₀) ++ win W e (q' - e) := by
    have a1 := win_add W q (q₀ - q) (e - q₀)
    have a2 := win_add W q ((q₀ - q) + (e - q₀)) (q' - e)
    rw [show q + (q₀ - q) = q₀ by omega] at a1
    rw [show q + ((q₀ - q) + (e - q₀)) = e by omega,
      show (q₀ - q) + (e - q₀) + (q' - e) = q' - q by omega, a1] at a2
    exact a2
  rw [hsplit]
  have hX4 : 3 * X.length = (List.replicate 3 X).flatten.length := (length_flatten_replicate _ _).symm
  have hfr : FracPower X (win W q₀ (e - q₀)) := by
    refine ⟨3, ?_⟩
    have h4 := pow_win hW (p := 0) (w := 3) (by norm_num)
    simp only [Nat.zero_mul, Nat.add_zero] at h4
    rw [← h4]
    exact win_sub W (by omega) (by omega) (by omega)
  have hGl : (win W q₀ (e - q₀)).length = e - q₀ := win_length (by omega)
  refine lblock_at hτ1 hXr hnd hfr (j := Pre.length + t + X.length - q₀) ?_ (by omega)
    (by rw [hGl]; omega) _ _
  intro i hi
  have hk : t + i + 1 * X.length < 3 * X.length := by omega
  rw [LetterY6.win_get (by omega), show q₀ + (Pre.length + t + X.length - q₀ + i) =
    Pre.length + (t + i + 1 * X.length) by omega, win_letter hW hk, pw_add_mul, htd i hi]

end Block

section Occ

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

theorem classify3 (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ} (hθ : 5 * τ + 3 ≤ θ)
    {X : Wd m} {d : Fin m × Bool} (hd : List.replicate τ d <:+: X)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten)
    {t : ℕ} (_ht : t < X.length) (hfit : t + τ ≤ X.length) (htd : ∀ i, i < τ → pw X (t + i) = some d)
    {W Pre R₀ : Wd m} (hW : W = Pre ++ (List.replicate 3 X).flatten ++ R₀)
    {a : ℕ} {v : Wd m} (ho : OccAt (ctxR T) θ W a v) :
    (a < Pre.length ∧ a + v.length < Pre.length + t + τ) ∨
      Pre.length + t + 2 * X.length < a := by
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate] at this
    exact this
  have hdW : ∀ k i, k ≤ 2 → i < τ → W[Pre.length + t + k * X.length + i]? = some d := by
    intro k i hk hi
    have hk' : k * X.length ≤ 2 * X.length := Nat.mul_le_mul_right _ hk
    rw [show Pre.length + t + k * X.length + i = Pre.length + ((t + i) + k * X.length) by omega,
      win_letter hW (by omega), pw_add_mul, htd i hi]
  by_cases h1 : a < Pre.length
  · left
    refine ⟨h1, ?_⟩
    by_contra hc
    exact occ_noD T (by omega) ho (p := Pre.length + t) (by omega) (by omega)
      (fun i hi => by simpa using hdW 0 i (by omega) hi)
  · right
    by_contra h2
    by_cases h3 : a + v.length ≤ Pre.length + 3 * X.length
    · exact no_occ_inside T hτ hτn hθ (kd := 0) (by simpa using hd) hno hW ho (by omega) h3
    · exact occ_noD T (by omega) ho (p := Pre.length + t + 2 * X.length) (by omega) (by omega)
        (fun i hi => hdW 2 i le_rfl hi)

end Occ

section C712

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem right712_letter3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ}
    (hθ : 5 * τ + 3 ≤ θ) {lam mm : ℕ → ℕ} {lo hi : ℕ}
    {X : Wd m} {d : Fin m × Bool} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X) (hnd : ∃ z ∈ X, z ≠ d)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) :
    Right712At (ctxR T) θ lam mm lo hi X 3 := by
  intro P u M R Pre H hlong hmeas hreg hpre
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate] at this
    exact this
  obtain ⟨t, ht, hfit, htd⟩ := phaseInside (by omega) hd
  set W := P ++ u ++ (M ++ R) with hWdef
  have hWl4 : (List.replicate 3 X).flatten.length = 3 * X.length := length_flatten_replicate _ _
  have hPuM : (P ++ u ++ M).length = Pre.length + 3 * X.length := by
    rw [← hreg, List.length_append, hWl4]
  have eA : ∀ R₀ : Wd m, P ++ u ++ (M ++ R₀) = Pre ++ (List.replicate 3 X).flatten ++ R₀ := by
    intro R₀; rw [← List.append_assoc, hreg]
  have eB : ∀ R₀ : Wd m, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
    simp [List.append_assoc]
  have hW : W = Pre ++ (List.replicate 3 X).flatten ++ R := eA R
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hnli := noLetterIso_of_cand T hT hcan1 hodd hτ hτn H hc
  have hmem : ∀ j, j < seq.length → ∃ v, OccAt (ctxR T) θ W (pt seq j) v ∧
      pt seq j < Pre.length ∧ pt seq j + v.length < Pre.length + t + τ := by
    intro j
    induction j with
    | zero =>
      intro _
      have ho : OccAt (ctxR T) θ W (pt seq 0) u := ⟨P, M ++ R, hlong, hpt0.symm⟩
      refine ⟨u, ho, ?_⟩
      rcases classify3 T hτ hτn hθ hd hno ht hfit htd hW ho with h | h
      · exact h
      · rw [hpt0] at h; omega
    | succ j ih =>
      intro hj
      obtain ⟨v, hov, hv1, hv2⟩ := ih (by omega)
      obtain ⟨v', hov'⟩ := OccAt.of_label hC H
        (hc.common.consecutive.subset (pt_mem (show j + 1 < seq.length by omega)))
      refine ⟨v', hov', ?_⟩
      rcases classify3 T hτ hτn hθ hd hno ht hfit htd hW hov' with h | h
      · exact h
      · exfalso
        have hle : pt seq j + v.length ≤ pt seq (j + 1) := by omega
        exact hnli j hj v hov (gap3 (by omega) hXr hnd ht hfit htd hXτ hW (by omega) (by omega)
          (by have := hov'.end_le; omega))
  refine ⟨fun i hi => ?_, fun R' H' => ?_⟩
  · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov, -, hend⟩ := hmem j hj
    rw [hpj] at hov hend
    obtain ⟨P', S', hl', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl'.prefix_eq]
    exact hl'
  ·
    have H₀ : (ctxR T).WordHyp θ ((P ++ u ++ M) ++ R) := by rw [← eB]; exact H
    have H₀' : (ctxR T).WordHyp θ ((P ++ u ++ M) ++ R') := by rw [← eB]; exact H'
    have hc₀ : (TState.ofWord (ctxR T) θ ((P ++ u ++ M) ++ R)).Cand (ctxR T) lam mm kind seq σ := by
      rw [← eB]; exact hc
    set ul := pt seq (seq.length - 1) with hul
    have hlast : seq.getLast? = some ul := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    have hW₀ : (P ++ u ++ M) ++ R = Pre ++ (List.replicate 3 X).flatten ++ R := by
      rw [← eB]; exact eA R
    have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ (List.replicate 3 X).flatten ++ R' := by
      rw [← eB]; exact eA R'
    have hends : ∀ i ∈ seq, ∃ v, OccAt (ctxR T) θ ((P ++ u ++ M) ++ R) i v ∧
        i + v.length ≤ Pre.length + t + τ := by
      intro i hi
      obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
      have hpj : pt seq j = i := by rw [pt_eq hj, hji]
      obtain ⟨v, hov, -, hend⟩ := hmem j hj
      rw [hpj] at hov hend
      exact ⟨v, by rw [← eB]; exact hov, by omega⟩
    have hiso : LBlock τ (win ((P ++ u ++ M) ++ R) (Pre.length + t + τ)
        ((P ++ u ++ M).length - (Pre.length + t + τ))) := by
      rw [hPuM]
      exact gap3 (by omega) hXr hnd ht hfit htd hXτ hW₀ le_rfl (by omega)
        (by have := pow_len hW₀; omega)
    have hut : ul < Pre.length := by
      obtain ⟨-, -, h, -⟩ := hmem (seq.length - 1) (by omega)
      exact h
    have hsucc : ∀ q', succOf ul (TState.ofWord (ctxR T) θ ((P ++ u ++ M) ++ R')).labels = some q' →
        ¬ InX (ctxR T) θ ((P ++ u ++ M) ++ R') (P ++ u ++ M) q' →
        ∀ v, OccAt (ctxR T) θ ((P ++ u ++ M) ++ R') ul v →
        LBlock τ (win ((P ++ u ++ M) ++ R') (ul + v.length) (q' - (ul + v.length))) := by
      intro q' hq' hqX v hv
      have hv1 : ul + v.length < Pre.length + t + τ := by
        rcases classify3 T hτ hτn hθ hd hno ht hfit htd hW₀' hv with h | h
        · exact h.2
        · omega
      obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
      have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
        by_contra hcon
        exact hqX (inX_of_occAt hC H₀' how' (by omega))
      have hq5 : Pre.length + t + 2 * X.length < q' := by
        rcases classify3 T hτ hτn hθ hd hno ht hfit htd hW₀' how' with h | h
        · omega
        · exact h
      exact gap3 (by omega) hXr hnd ht hfit htd hXτ hW₀' (by omega) (by omega)
        (by have := how'.end_le; omega)
    rw [eB]
    exact cand_transfer_letter T hT hcan1 hodd hτ hτn H₀ H₀' hc₀ hlast hends (by omega) hiso hsucc

include hT hcan1 in
theorem thinData3_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {X : Wd m} {d : Fin m × Bool} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X) (hnd : ∃ z ∈ X, z ≠ d)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) :
    ∃ B, ThinDataN (ctxR T) (5 * τ + 3) X (LetterBlk τ) 3 B := by
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate] at this
    exact this
  obtain ⟨t, ht, hfit, htd⟩ := phaseInside (by omega) hd
  refine ⟨t + τ, ⟨hXl, by omega, ?_, ?_, ?_, ?_⟩⟩
  · intro W Pre R₀ b v hW ho hb
    rcases classify3 T hτ hτn le_rfl hd hno ht hfit htd hW ho with h | h
    · omega
    · omega
  · intro W Pre R₀ b v hW ho hb hend
    exact no_occ_inside T hτ hτn le_rfl (kd := 0) (by simpa using hd) hno hW ho (by omega) (by omega)
  · intro Pre e he
    have hW₀ : Pre ++ (List.replicate 3 X).flatten = Pre ++ (List.replicate 3 X).flatten ++ [] := by
      simp
    have hl4 : (Pre ++ (List.replicate 3 X).flatten).length = Pre.length + 3 * X.length := by
      rw [List.length_append, length_flatten_replicate]
    obtain ⟨M₁, M₂, x, e', hW, he', hM₁, -, hl, -⟩ := gap3 (by omega) hXr hnd ht hfit htd hXτ hW₀
      (q := e) (q' := Pre.length + 3 * X.length) (by omega) (by omega) (by rw [hl4])
    refine ⟨M₁ ++ List.replicate e' x, M₂, ⟨M₁, x, e', rfl, he', hM₁, hl⟩, fun Q => ?_⟩
    have hdrop : (Pre ++ (List.replicate 3 X).flatten).drop e =
        win (Pre ++ (List.replicate 3 X).flatten) e (Pre.length + 3 * X.length - e) := by
      unfold win
      rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]
    rw [List.drop_append_of_le_length (by omega), hdrop, hW]
    simp [List.append_assoc]
  · intro s t' hs hnd' ht' hndt hBs D Z h γ hγ hγD mm hm hmγ hbefγ P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀'
      S₀' b₀' ho₀ ho₀' Bk Z₁ Z₂ hBk hS₀ hS₀' P x k y S b x' k' y' S' b' ho ho' hu P₁ w₁ S₁ P₂ w₂
      S₂ H₁ H₂
    obtain ⟨N₁, x0, e, rfl, he, hN₁, hl⟩ := hBk
    exact hat_transfer_letter T hT hcan1 hodd hτ hτn hs hnd' ht' hndt hBs h hγ hγD hm hmγ hbefγ
      ho₀ ho₀' he hN₁ hl hS₀ hS₀' ho ho' hu H₁ H₂

include hT hcan1 in
theorem letter_tools3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {d : Fin m × Bool} (hd : List.replicate τ d <:+: X) :
    Right712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 3 ∧
    Left712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 3 ∧
    ThinRN (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 3 (tieCR T) ∧
    ThinLN (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 3 (tieCR T) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hLWi := letterWord_inv T hC hX
  obtain ⟨hp, hc, -, _, hno⟩ := hX
  have hXr : CycRed X := hc
  have hnd := not_rep_of_letter hτ hp (kd := 0) (by simpa using hd)
  obtain ⟨hpi, hci, -, _, hnoi⟩ := hLWi
  have hdi := RankR.invRev_infix hd
  rw [invRev_replicate] at hdi
  have hndi := not_rep_of_letter hτ hpi (kd := 0) (by simpa using hdi)
  obtain ⟨B, D⟩ := thinData3_letter T hT hcan1 hodd hτ hn hXr hd hnd hno
  obtain ⟨Bi, Di⟩ := thinData3_letter T hT hcan1 hodd hτ hn hci hdi hndi hnoi
  have Di' : ThinDataN (ctxR T) (5 * τ + 3) (winv (ctxR T).inv X) (LetterBlk τ) 3 Bi := by
    rw [ctxR_winv]; exact Di
  let := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have K₀ := ctxR_std T (by omega) (by omega)
  have hRi := right712_letter3 T hT hcan1 hodd hτ hn le_rfl (lam := thr n τ) (mm := mSeq)
    (lo := 0) (hi := 2 * (ctxR T).n + 1) hci hdi hndi hnoi
  refine ⟨right712_letter3 T hT hcan1 hodd hτ hn le_rfl hXr hd hnd hno,
    L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) ?_, ?_, ?_⟩
  · rw [ctxR_winv]; exact hRi
  · exact thinR_tieC_gN (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) D
      (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) _ _
  · exact thinL_tieC_gN (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) Di'
      (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) (ctxR_can_winv T) (ctxR_tri_winv T)
      (by rw [ctxR_n]; omega) _ _

end C712
section Letter

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem decLetterL3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {d : Fin m × Bool} (hd : List.replicate τ d <:+: X) {P u M' R R' Pre : Wd m}
    (H : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ R)))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ R')))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ R)) P u (M' ++ R))
    (hreg : Pre ++ (List.replicate 3 X).flatten = P ++ u ++ M')
    (hpre : P.length + u.length ≤ Pre.length) :
    (P.length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (P ++ u ++ (M' ++ R)))
        (P ++ u ++ (M' ++ R)) ↔
      P.length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (P ++ u ++ (M' ++ R')))
        (P ++ u ++ (M' ++ R'))) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hR7, hL7, hTR, hTL⟩ := letter_tools3 T hT hcan1 hodd hτ hn hX hd
  have K₀ := ctxR_std T (by omega) (by omega)
  have hXl : 0 < X.length := hX.1.length_pos
  have e7 : ((List.replicate 3 X).flatten).length = 3 * X.length := length_flatten_replicate _ _
  have hQl : (P ++ u ++ M').length = Pre.length + 3 * X.length := by
    rw [← hreg, List.length_append, e7]
  have eW : ∀ Q : Wd m, P ++ u ++ (M' ++ Q) = (P ++ u ++ M') ++ Q := fun Q => by
    simp only [List.append_assoc]
  have hwin : ∀ Q : Wd m, win (P ++ u ++ (M' ++ Q)) 0 ((P ++ u ++ M').length - 0) = P ++ u ++ M' := by
    intro Q
    rw [eW, Nat.sub_zero]
    simp only [win, List.drop_zero]
    exact List.take_left' rfl
  have ho : OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ (M' ++ R)) P.length u := ⟨P, M' ++ R, hl, rfl⟩
  have hX7 : win (P ++ u ++ (M' ++ R)) Pre.length (3 * X.length) = (List.replicate 3 X).flatten := by
    have e : P ++ u ++ (M' ++ R) = Pre ++ (List.replicate 3 X).flatten ++ R := by
      rw [eW, ← hreg]
    rw [← e7]; exact win_of_eq e
  have hlenW : ∀ Q : Wd m, (P ++ u ++ (M' ++ Q)).length = (P ++ u ++ M').length + Q.length := by
    intro Q; simp only [List.length_append]; omega
  have key := decide_eqBN (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (lo := 0)
    (hi := 2 * (ctxR T).n + 1) (X := X) (tieW := tieCR T) hC K₀ (ctxR_can_winv T)
    (ctxR_tri_winv T) hR7 hL7 (L510.tieAgree_tieCR T (by omega) (by omega) 0 _) hTR hTL
    (W := P ++ u ++ (M' ++ R)) (W' := P ++ u ++ (M' ++ R')) (s := 0) (e := (P ++ u ++ M').length)
    (s' := 0) (a := P.length) (u := u) H H' ho (by rw [hwin R, hwin R']) (Nat.zero_le _)
    (by simp only [List.length_append]; omega) (by rw [hlenW]; omega) (by rw [hlenW]; omega)
    (by rcases Nat.eq_zero_or_pos P.length with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h)
    (Or.inl (by omega)) (meas_all hC H ho) (Or.inl ⟨rfl, rfl⟩)
    (Or.inr ⟨Pre.length, by omega, Nat.zero_le _, by omega, hX7⟩)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
  simpa using key

include hT hcan1 in
theorem decLetterR3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {d : Fin m × Bool} (hd : List.replicate τ d <:+: X) {L L' M u R Suf : Wd m}
    (H : (ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hreg : (List.replicate 3 X).flatten ++ Suf = M ++ u) (hM : 0 < M.length) :
    ((L ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (L ++ M ++ u ++ R))
        (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (L' ++ M ++ u ++ R))
        (L' ++ M ++ u ++ R)) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hR7, hL7, hTR, hTL⟩ := letter_tools3 T hT hcan1 hodd hτ hn hX hd
  have K₀ := ctxR_std T (by omega) (by omega)
  have hXl : 0 < X.length := hX.1.length_pos
  have e7 : ((List.replicate 3 X).flatten).length = 3 * X.length := length_flatten_replicate _ _
  have hlen : ∀ L₀ : Wd m, (L₀ ++ M ++ u ++ R).length = L₀.length + (M ++ u ++ R).length := by
    intro L₀; simp only [List.length_append]; omega
  have hdrop : ∀ L₀ : Wd m, (L₀ ++ M ++ u ++ R).drop L₀.length = M ++ u ++ R := by
    intro L₀; simp [List.append_assoc]
  have ho : OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M).length u := ⟨L ++ M, R, hl, rfl⟩
  have hw : win (L ++ M ++ u ++ R) L.length ((L ++ M ++ u ++ R).length - L.length) =
      win (L' ++ M ++ u ++ R) L'.length ((L ++ M ++ u ++ R).length - L.length) := by
    rw [win_full, hdrop, show (L ++ M ++ u ++ R).length - L.length =
      (L' ++ M ++ u ++ R).length - L'.length by rw [hlen, hlen]; omega, win_full, hdrop]
  have hLE : LeftEndN 3 X (L ++ M ++ u ++ R) L.length (L ++ M).length u.length := by
    refine ⟨Suf, ?_⟩
    have e : L ++ M ++ u ++ R = L ++ (M ++ u) ++ R := by simp only [List.append_assoc]
    have h1 := win_of_eq e
    rw [show (L ++ M).length + u.length - L.length = (M ++ u).length by
      simp only [List.length_append]; omega, h1, ← hreg]
  have key := decide_eqBN (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (lo := 0)
    (hi := 2 * (ctxR T).n + 1) (X := X) (tieW := tieCR T) hC K₀ (ctxR_can_winv T)
    (ctxR_tri_winv T) hR7 hL7 (L510.tieAgree_tieCR T (by omega) (by omega) 0 _) hTR hTL
    (W := L ++ M ++ u ++ R) (W' := L' ++ M ++ u ++ R) (s := L.length)
    (e := (L ++ M ++ u ++ R).length) (s' := L'.length) (a := (L ++ M).length) (u := u) H H' ho hw
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) le_rfl
    (by rw [hlen, hlen]; omega)
    (Or.inl (by simp only [List.length_append]; omega))
    (Or.inr ⟨rfl, by rw [hlen, hlen]; omega⟩) (meas_all hC H ho) (Or.inr hLE)
    (Or.inl ⟨rfl, by rw [hlen, hlen]; omega⟩) (Or.inl ⟨rfl, by rw [hlen, hlen]; omega⟩)
    (Or.inr (Or.inr ⟨rfl, by rw [hlen, hlen]; omega⟩))
  have e : L'.length + ((L ++ M).length - L.length) = (L' ++ M).length := by
    simp only [List.length_append]; omega
  rw [e] at key
  exact key

end Letter

section OldGen

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem oldLetterGenL3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {A W L : Wd m}
    (hA : A ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hLW : L <+: W) (hLA : L <+: A)
    (hW : W ∈ S47.SCan (ctxR T) κ) {Y : Wd m} (hY : Rank2.LetterWord T Y) {d : Fin m × Bool} (hd : List.replicate τ d <:+: Y)
    {P u S Pre Suf : Wd m} (hTu : Turned T (tieCR T) W P u S)
    (hw : W = Pre ++ (List.replicate 3 Y).flatten ++ Suf)
    (h1 : P.length + u.length ≤ Pre.length) (h2 : Pre.length + 3 * Y.length ≤ L.length) :
    False := by
  obtain ⟨hl, hmem⟩ := hTu
  have HW := wordHyp_Z T hτ hκ hW
  obtain ⟨HA, hfix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec 1) hT hodd hτ hn hA
  set Q := Pre ++ (List.replicate 3 Y).flatten with hQ
  have e7 : ((List.replicate 3 Y).flatten).length = 3 * Y.length := length_flatten_replicate _ _
  have hQl : Q.length = Pre.length + 3 * Y.length := by rw [hQ, List.length_append, e7]
  have hQW : Q <+: W := ⟨Suf, hw.symm⟩
  have hQA : Q <+: A := (List.prefix_of_prefix_length_le hQW hLW (by omega)).trans hLA
  obtain ⟨Arest, hArest⟩ := hQA
  have hPuQ : P ++ u <+: Q := by
    have hPuW : P ++ u <+: W := ⟨S, hl.1.symm⟩
    exact List.prefix_of_prefix_length_le hPuW hQW
      (by simp only [List.length_append] at *; omega)
  obtain ⟨M', hM'⟩ := hPuQ
  have eW : W = P ++ u ++ (M' ++ Suf) := by rw [hw, ← hM']; simp only [List.append_assoc]
  have eA : A = P ++ u ++ (M' ++ Arest) := by rw [← hArest, ← hM']; simp only [List.append_assoc]
  have hSeq : S = M' ++ Suf := by
    have h := hl.1.symm.trans eW
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h
  rw [hSeq] at hl
  have key := decLetterL3 T hT hcan1 hodd hτ (by omega) hY hd (R := Suf) (R' := Arest)
    (by rw [← eW]; exact HW) (by rw [← eA]; exact HA) (by rw [← eW]; exact hl) hM'.symm h1
  rw [← eW, ← eA, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

include hT hcan1 in
theorem oldLetterGenR3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {B W R : Wd m}
    (hB : B ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hRW : R <:+ W) (hRB : R <:+ B)
    (hW : W ∈ S47.SCan (ctxR T) κ) {Y : Wd m} (hY : Rank2.LetterWord T Y) {d : Fin m × Bool} (hd : List.replicate τ d <:+: Y)
    {P u S Pre Suf : Wd m} (hTu : Turned T (tieCR T) W P u S)
    (hw : W = Pre ++ (List.replicate 3 Y).flatten ++ Suf)
    (h1 : W.length ≤ Pre.length + R.length) (h2 : Pre.length < P.length)
    (h3 : Pre.length + 3 * Y.length ≤ P.length + u.length) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have HW := wordHyp_Z T hτ hκ hW
  obtain ⟨HB, hfix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec 1) hT hodd hτ hn hB
  have e7 : ((List.replicate 3 Y).flatten).length = 3 * Y.length := length_flatten_replicate _ _
  have hPW : P <+: W := ⟨u ++ S, by rw [hl.1]; simp only [List.append_assoc]⟩
  have hPreP : Pre <+: P :=
    List.prefix_of_prefix_length_le ⟨(List.replicate 3 Y).flatten ++ Suf,
      by rw [hw]; simp only [List.append_assoc]⟩ hPW h2.le
  obtain ⟨M, hPM'⟩ := hPreP
  have hPM : P = Pre ++ M := hPM'.symm
  have eW : W = Pre ++ M ++ u ++ S := by rw [← hPM]; exact hl.1
  have hQPu : Pre ++ (List.replicate 3 Y).flatten <+: Pre ++ M ++ u := by
    have hPuW : Pre ++ M ++ u <+: W := ⟨S, eW.symm⟩
    exact List.prefix_of_prefix_length_le ⟨Suf, hw.symm⟩ hPuW
      (by rw [← hPM]; simp only [List.length_append, e7]; omega)
  obtain ⟨Suf₀, hSuf₀⟩ := hQPu
  have hreg : (List.replicate 3 Y).flatten ++ Suf₀ = M ++ u := by
    have h : Pre ++ ((List.replicate 3 Y).flatten ++ Suf₀) = Pre ++ (M ++ u) := by
      rw [← List.append_assoc, hSuf₀]; simp only [List.append_assoc]
    exact List.append_cancel_left h
  obtain ⟨W₀, hW₀⟩ := hRW
  obtain ⟨B₀, hB₀⟩ := hRB
  have hW0P : W₀ <+: Pre := by
    have hW0W : W₀ <+: W := ⟨R, hW₀⟩
    have hPreW : Pre <+: W := ⟨M ++ u ++ S, by rw [eW]; simp only [List.append_assoc]⟩
    have := congrArg List.length hW₀
    simp only [List.length_append] at this
    exact List.prefix_of_prefix_length_le hW0W hPreW (by omega)
  obtain ⟨Pre', hPre'⟩ := hW0P
  have hR : R = Pre' ++ M ++ u ++ S := by
    have h : W₀ ++ R = W₀ ++ (Pre' ++ M ++ u ++ S) := by
      rw [hW₀, eW, ← hPre']; simp only [List.append_assoc]
    exact List.append_cancel_left h
  have eB : B = (B₀ ++ Pre') ++ M ++ u ++ S := by
    rw [← hB₀, hR]; simp only [List.append_assoc]
  have hlZ : (ctxR T).LongOcc (5 * τ + 3) (Pre ++ M ++ u ++ S) (Pre ++ M) u S := by
    rw [← eW, ← hPM]; exact hl
  have key := decLetterR3 T hT hcan1 hodd hτ (by omega) hY hd (L := Pre) (L' := B₀ ++ Pre')
    (by rw [← eW]; exact HW) (by rw [← eB]; exact HB) hlZ hreg
    (by have := congrArg List.length hPM; simp only [List.length_append] at this; omega)
  rw [← eW, ← hPM, ← eB, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end OldGen

section Count

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem letter_core_at11 (hodd : n % 2 = 1) (hτ : 11 ≤ τ) (hn : 36 * τ + 17 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {A B A'' B'' X L m₁ m₂ m₃ R C : Wd m}
    (hA : A ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hB : B ∈ (rankData T (tieCR T) (T.dec 1)).Can)
    (hA'' : A'' <+: A) (hB'' : B'' <:+ B) (hX : X ∈ S47.SCan (ctxR T) κ)
    (hXd : X = L ++ m₁ ++ m₂ ++ m₃ ++ R) (hp₁ : P719a.Lr m₁) (hp₂ : Poor T m₂) (hp₃ : P719a.Lr m₃)
    (hLA : L <+: A'') (hRB : R <:+ B'') {q₀ t : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hAlt : AltL2 T X q₀ t Bk) (hCalt : C = CanAlt.altWord X q₀ Bk t)
    {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.dM C A'' B'') : False := by
  have hdM : P719.dM C A'' B'' ≠ [] := by
    intro h
    rw [h] at hmid
    have := hmid.length_le
    simp only [List.length_nil, length_flatten_replicate] at this
    have : 1 ≤ τ * V.length := Nat.mul_pos (by omega) hV.1.1.length_pos
    omega
  obtain ⟨Y, d, Cpre, J₁, Xa, Xs, Xb, J₂, Csuf, B₁, B₂, hYw, hdk, ⟨e, E, hed, hYe⟩, hCg, hXg, hXs,
    hgl, hgr, hlcB, hdqB⟩ := R557.Floor.N37.W.Letter6.stretch T (by omega) hn hAlt hCalt hV hmid 7 (by omega)
  have hYp : Primitive Y := hYw.1
  have hYτ : τ ≤ Y.length := by have := hdk.length_le; rwa [List.length_replicate] at this
  have hnlr : ¬ P719a.Lr Y := not_lr_of_block (by omega) hYp hdk
  have hpoor : ∀ w, Poor T w → ¬ Y <:+: w := by
    rintro w (hl | ⟨c, hc, hf⟩) hYw'
    · exact hnlr (P719a.lr_infix hl hYw')
    · exact Rank2.root_no_letter T (by omega) hc (S71.fracPower_infix hf hYw') d hdk
  have hpl : ∀ k, (GapMid.pw Y k).length = k * Y.length := fun k => length_flatten_replicate _ _
  set y := Y.length with hy
  have hy0 : 0 < y := by omega
  set lc := P719.lcp C A'' with hlc
  set dq := P719.dQ C A'' B'' with hdq
  have hXsl : Xs.length = B₁.length + 7 * y + B₂.length := by
    rw [hXs]; simp only [List.length_append, hpl]
  have pBase : GapMid.pw Y 7 = GapMid.pw Y 2 ++ (Y ++ (Y ++ (Y ++ GapMid.pw Y 2))) := by
    simp only [GapMid.pw, show 7 = 2 + (1 + (1 + (1 + 2))) from rfl, rep_add2,
      List.replicate_one, List.flatten_singleton]
  have p4l : GapMid.pw Y 3 = GapMid.pw Y 2 ++ Y := by
    simp only [GapMid.pw, show 3 = 2 + 1 from rfl, rep_add2, List.replicate_one, List.flatten_singleton]
  have p4r : GapMid.pw Y 3 = Y ++ GapMid.pw Y 2 := by
    simp only [GapMid.pw, show 3 = 1 + 2 from rfl, rep_add2, List.replicate_one, List.flatten_singleton]
  set z := Xa.length + B₁.length with hz
  set lam := L.length with hlam
  set mu := L.length + m₁.length + m₂.length + m₃.length with hmu
  have hXl : X.length = mu + R.length := by rw [hXd]; simp only [List.length_append]; omega
  have hXl' : X.length = Xa.length + Xs.length + Xb.length := by
    rw [hXg]; simp only [List.length_append]
  have hLX : L <+: X := ⟨m₁ ++ m₂ ++ m₃ ++ R, by rw [hXd]; simp only [List.append_assoc]⟩
  have hRX : R <:+ X := ⟨L ++ m₁ ++ m₂ ++ m₃, hXd.symm⟩
  have hLA' : L <+: A := hLA.trans hA''
  have hRB' : R <:+ B := hRB.trans hB''
  rcases Nat.lt_or_ge lam (z + 3 * y) with hcl | hcl
  · rcases Nat.lt_or_ge (z + 4 * y) mu with hcr | hcr
    ·
      have hp := fun (U W : Wd m) (hP : X = U ++ Y ++ W) (h1 : lam < U.length + y)
          (h2 : U.length < mu) =>
        period_hits hXd hP h1 h2 (hpoor _ (Or.inl hp₁)) (hpoor _ hp₂) (hpoor _ (Or.inl hp₃))
      have base : X = (Xa ++ B₁ ++ GapMid.pw Y 2) ++ (Y ++ (Y ++ (Y ++ GapMid.pw Y 2))) ++
          (B₂ ++ Xb) := by
        rw [hXg, hXs, pBase]; simp only [List.append_assoc]
      have h6 := hp (Xa ++ B₁ ++ GapMid.pw Y 2) (Y ++ Y ++ GapMid.pw Y 2 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have h7 := hp (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y) (Y ++ GapMid.pw Y 2 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have h8 := hp (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ Y) (GapMid.pw Y 2 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      simp only [List.length_append, hpl] at h6 h7 h8
      have hDs : List.replicate τ d = List.replicate (τ - 1) d ++ [d] := by
        rw [← List.replicate_succ']; congr 1; omega
      have hYj : Y ++ Y = (e :: (E ++ List.replicate (τ - 1) d)) ++ [d, e] ++
          (E ++ List.replicate τ d) := by
        conv_lhs => rw [hYe]
        conv_lhs => arg 1; rw [hDs]
        simp
      have hYi : (e :: (E ++ List.replicate (τ - 1) d)).length + 1 = y := by
        rw [hy, hYe]; simp only [List.length_cons, List.length_append, List.length_replicate]; omega
      have j1 : X = (Xa ++ B₁ ++ GapMid.pw Y 2 ++ (e :: (E ++ List.replicate (τ - 1) d))) ++ [d, e] ++
          ((E ++ List.replicate τ d) ++ Y ++ GapMid.pw Y 2 ++ B₂ ++ Xb) := by
        rw [base]
        have : Y ++ (Y ++ (Y ++ GapMid.pw Y 2)) = (Y ++ Y) ++ (Y ++ GapMid.pw Y 2) := by
          simp only [List.append_assoc]
        rw [this, hYj]; simp only [List.append_assoc]
      have j2 : X = (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ (e :: (E ++ List.replicate (τ - 1) d))) ++ [d, e] ++
          ((E ++ List.replicate τ d) ++ GapMid.pw Y 2 ++ B₂ ++ Xb) := by
        rw [base]
        have : Y ++ (Y ++ (Y ++ GapMid.pw Y 2)) = Y ++ (Y ++ Y) ++ GapMid.pw Y 2 := by
          simp only [List.append_assoc]
        rw [this, hYj]; simp only [List.append_assoc]
      have hX1 : X = L ++ m₁ ++ (m₂ ++ m₃ ++ R) := by rw [hXd]; simp only [List.append_assoc]
      have hX3 : X = (L ++ m₁ ++ m₂) ++ m₃ ++ R := by rw [hXd]
      have k1 := junction hed hp₁ hX1 j1
      have k2 := junction hed hp₁ hX1 j2
      have k3 := junction hed hp₃ hX3 j1
      have k4 := junction hed hp₃ hX3 j2
      simp only [List.length_append, hpl] at k1 k2 k3 k4
      omega
    ·
      have hw7 : X = (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ Y) ++ GapMid.pw Y 3 ++ (B₂ ++ Xb) := by
        rw [hXg, hXs, pBase, p4r]; simp only [List.append_assoc]
      have hPrel : (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ Y).length = z + 4 * y := by
        simp only [List.length_append, hpl]; omega
      rcases hgr with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hPu⟩
      ·
        have p8 : GapMid.pw Y 7 = GapMid.pw Y 6 ++ Y := by
          simp only [GapMid.pw, show 7 = 6 + 1 from rfl, rep_add2, List.replicate_one,
            List.flatten_singleton]
        have hQX : Y ++ B₂ <:+ X := ⟨Xa ++ B₁ ++ GapMid.pw Y 6, by
          rw [hXg, hXs, p8]; simp only [List.append_assoc, List.append_nil]⟩
        have hQC : Y ++ B₂ <:+ C := ⟨Cpre ++ J₁ ++ B₁ ++ GapMid.pw Y 6, by
          rw [hCg, hXs, p8]; simp only [List.append_assoc, List.append_nil]⟩
        have hQR : Y ++ B₂ <:+ R := List.suffix_of_suffix_length_le hQX hRX
          (by simp only [List.length_append] at hXl' ⊢; omega)
        have := GapMid.suf_dQ hQC (hQR.trans hRB) hdM
        rw [← hdq] at this
        have hCl2 : C.length = Cpre.length + J₁.length + Xs.length := by
          rw [hCg]; simp only [List.length_append, List.length_nil]; omega
        simp only [List.length_append] at this
        omega
      · have h3 : (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ Y).length + 3 * y ≤ P.length + u.length := by
          rw [hPrel]; simp only [List.length_append] at hPu; omega
        refine oldLetterGenR3 T hT hcan1 hodd (by omega) hn hκ hB hRX hRB' hX hYw hdk hTu hw7
          (by rw [hPrel]; omega) ?_ h3
        by_contra hPP
        push Not at hPP
        have hin : GapMid.pw Y 3 <:+: u := GapMid.infix_of_pos hTu.1.1 hw7 hPP (by rw [hpl]; exact h3)
        obtain ⟨c, hc, hfc, -⟩ := hTu.1.2.2
        exact Rank2.root_no_letter T (by omega) hc (S71.fracPower_infix hfc hin) d
          (hdk.trans (by rw [p4r]; exact List.infix_append_left))
  ·
    have hw7 : X = (Xa ++ B₁) ++ GapMid.pw Y 3 ++ (Y ++ Y ++ GapMid.pw Y 2 ++ B₂ ++ Xb) := by
      rw [hXg, hXs, pBase, p4l]; simp only [List.append_assoc]
    rcases hgl with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hPu⟩
    ·
      simp only [List.length_nil, zero_add, List.nil_append] at hlcB hz hw7 hXg hCg
      have he : (X.take (z + y)).length = z + y := by rw [List.length_take]; omega
      have hPC : X.take (z + y) <+: C := by
        have h1 : X.take (z + y) = Xs.take (z + y) := by
          rw [hXg, List.take_append_of_le_length (by omega)]
        rw [h1, hCg]
        exact (List.take_prefix _ _).trans ⟨J₂ ++ Csuf, by simp only [List.append_assoc]⟩
      have hPA : X.take (z + y) <+: A'' :=
        (List.prefix_of_prefix_length_le (List.take_prefix _ _) hLX (by omega)).trans hLA
      have := GapMid.pre_off hPC hPA
      rw [he, ← hlc] at this
      omega
    · exact oldLetterGenL3 T hT hcan1 hodd (by omega) hn hκ hA hLX hLA' hX hYw hdk hTu hw7
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)

end Count

section Final

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem letter_of_data_at11 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 11 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    {A B A'' E B'' : Wd m} (hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'')
    (hdata : MidPoorData' T A'' E B'' ((n : ℚ) - (9 * (τ : ℚ) + 5))) {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') : False := by
  have hcan1 : ∀ X, T.can 1 X = Low.can1 n X := hI3.2 rfl
  obtain ⟨X, L, m₁, m₂, m₃, R, hX, hXd, hp₁, hp₂, hp₃, hLA, hRB, hcZ⟩ := hdata
  obtain ⟨q₀, t, Bk, hCalt, hAlt⟩ := HA X hX
  obtain ⟨A₁, hA₁⟩ := hI.1.2.2.1
  obtain ⟨B₀, hB₀⟩ := hI.1.2.2.2.1
  exact letter_core_at11 T hT hcan1 hodd hτ hn kappa0_ok hI.1.1 hI.1.2.1 ⟨A₁, hA₁⟩ ⟨B₀, hB₀⟩ hX hXd
    hp₁ hp₂ hp₃ hLA hRB hAlt (C := cZ T (tieCR T) (T.dec 1) A'' E B'') (hcZ.trans hCalt) hV hmid

include hT in
theorem midLetter2_full_at11 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 11 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    (HS : SeamPoor2' T ((n : ℚ) - (9 * (τ : ℚ) + 5))) : MidLetter2 T := by
  intro A B A'' E B'' hI V hV hd hno hmid
  have hcan1 : ∀ X, T.can 1 X = Low.can1 n X := hI3.2 rfl
  have hLV : LetterV T V := ⟨hV, hd, hno⟩
  by_cases hZ : A'' ++ E ++ B'' ∈ S47.SCan (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5))
  · rcases hI.2.1 with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | h2
    · exact letter_of_data_at11 T hT hI3 hodd hτ hn HA hI
        (R557.Floor.N37.W.N37.S.Letter6.midPoorData_prod' T hT hI3 hodd (by omega) hn ⟨hZ, A0, B0, hA0, hB0, e1, e2, e3⟩) hLV hmid
    · exact R557.Floor.N37.W.N37.S.Letter6.prefix_branch_letter' T hT hcan1 hodd (by omega) hn HA hI hZ h2 hLV hmid
  · exact letter_of_data_at11 T hT hI3 hodd hτ hn HA hI (HS A B A'' E B'' hI hZ) hLV hmid

include hT in
theorem midLetter2_closed_at11 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 11 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) : MidLetter2 T :=
  midLetter2_full_at11 T hT hI3 hodd hτ hn
    (R557.Floor.N37.W.GapMid2.altLetter2_holds T hT (hI3.2 rfl) hodd (by omega) hn)
    (R557.Floor.N37.W.N37.S.Letter6.seamPoor2_holds' T hT (hI3.2 rfl) (by omega) hn hodd)

include hT in
theorem gapMidAct_rank2_of_r78_at11 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 11 ≤ τ)
    (hn : 36 * τ + 17 ≤ n)
    (H78 : ∀ (A B A'' E B'' V : Wd m), Inst T (tieCR T) (T.dec 1) A B A'' E B'' → NonRoot T V →
      R78 (ctxR T) V →
      ¬ (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') :
    P719a.GapMidAct T (Final.DF T) (CyclFree T (Final.DF T)) := by
  have HLet := midLetter2_closed_at11 T hT hI3 hodd hτ hn
  intro A B A'' E B'' hH hAct hne V hVp hVc hVrel hV
  have hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'' := ⟨hH, hAct, hne⟩
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hlow : ∀ j, 1 ≤ j → j ≤ 1 → (List.replicate n V).flatten ∉ T.Rel j := by
    intro j h1 h2
    have := hVrel j h1 (by omega)
    rwa [setData_rel_of_le T _ h2] at this
  have htop : (List.replicate n V).flatten ∉ relDef T := by
    have := hVrel (1 + 1) (by omega) le_rfl
    rw [setData_rel_succ] at this
    exact this
  have hNR : NonRoot T V := ⟨hVp, hVc, hlow, htop⟩
  by_cases hroot : ∃ c ∈ (ctxR T).Root, CycContains V (List.replicate τ c).flatten
  · obtain ⟨c, hcR, hcc⟩ := hroot
    exact H78 A B A'' E B'' V hI hNR (Rank2.r78_of_cyc T hC hcR (by omega) hcc) hV
  · simp only [not_exists, not_and] at hroot
    rcases Low.r78_or_letter_two T hT hC (by omega) (by omega) hVc hVp hlow htop with h78 | ⟨d', hd'⟩
    · exfalso
      obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := h78
      apply hroot (a₀ ++ a₁) ha ⟨kr, ?_⟩
      rw [hrot]
      exact (S71.pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
    · exact HLet A B A'' E B'' hI V hNR ⟨d', hd'⟩ hroot hV

end Final
private theorem auditExclude {m n τ k : ℕ} (s : Final5.Stage3 m n τ (k+1))
    (hτ : 7 ≤ τ) (hn : τ ≤ n) (space : R557.Space718 m n τ) (shifts : R557.Shifts719 m n τ)
    {A B A'' E B'' V : Wd m} (hi : Inst s.val (tieCR s.val) (s.val.dec (k+1)) A B A'' E B'')
    (hNR : NonRoot s.val V) (h78 : R78 (ctxR s.val) V) :
    ¬ GapMid.pw V τ <:+: P719.mid (Final.DF s.val) A'' E B'' := by
  let T := s.val
  let dec := T.dec (k+1)
  rintro ⟨L₁,R₁,hw⟩
  have hw' := hw.symm
  obtain ⟨a₀,a₁,X₁,kr,mm,hR,hch⟩ :=
    r78_choice T (hyps T (by omega) (by omega) hn).1 h78
  by_cases hl : LongIn T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
      (q0 T dec A'' E B'' L₁ + τ * V.length)
  · obtain ⟨p,u,hf⟩ := family_of_long T (tieCR T) dec (by omega) (by omega) hn hNR hR
      (by omega : 3 ≤ τ) hw' hl
    have := shifts k s A B A'' E B'' V L₁ R₁ hi hNR h78 hw' p (τ-2) u hf
    omega
  · obtain ⟨s₀,s₁,s₂,s₃,J₀,J₁,wL,f,wR,hB,hJ,hJ1,hJ3,hin,h0,hF,h1⟩ :=
      space k s A B A'' E B'' V a₀ a₁ X₁ L₁ R₁ kr mm ⟨hi,hNR,hR,hw',hl⟩ hch
    have hrot := hR.2.2.2.1
    have hVl := hNR.1.length_pos
    have hw'' : P719.mid (RankR.rankData T (tieCR T) dec) A'' E B'' =
        L₁ ++ GapMid.pw V (τ - 1 + 1) ++ R₁ := by rw [Nat.sub_add_cancel (by omega)]; exact hw'
    obtain ⟨U, W, hC, hU⟩ := block_of_mid T (tieCR T) dec kr hVl hw''
    change ∀ j, J₀ ≤ j → j < J₁ → s₀ ≤ off T (tieCR T) dec A'' E B'' + L₁.length +
      kr % V.length + j * V.length ∧ off T (tieCR T) dec A'' E B'' + L₁.length +
      kr % V.length + j * V.length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length ≤ s₃ at hin
    change ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) _ <:+: _ at h0 hF h1
    generalize hp : off T (tieCR T) dec A'' E B'' + L₁.length + kr % V.length = p at hU hin
    generalize hw₀ : GapMid.pw (a₀ ++ a₁) mm ++ a₀ = w₀ at hrot hin h0 hF h1
    generalize hYg : V.rotate kr = Y at hrot hC h0 hF h1
    have hYl : Y.length = V.length := by rw [← hYg]; exact List.length_rotate _ _
    have hYw : Y.length = w₀.length + X₁.length := by rw [hrot, List.length_append]
    have hℓ : w₀.length ≤ V.length := by omega
    have key : ∀ j w s s', j + w < J₁ → s ≤ p + j * V.length →
        p + (j + w) * V.length + w₀.length ≤ s' →
          Pat Y w₀ w <:+: seg (cZ T (tieCR T) dec A'' E B'') s s' := by
      intro j w s s' hjw hs hs'
      have e1 : (j + w) * V.length = j * V.length + w * V.length := Nat.add_mul _ _ _
      refine pat_in_seg (K := τ - 1) (j := j) (w := w) hC hrot (by omega) ?_ ?_
      · rw [hU, hYl]; exact hs
      · rw [hU, hYl]; omega
    have hcount := count_core (st := fun j => p + j * V.length) (c := V.length)
      (ℓ := w₀.length) (fun j => by simp only [Nat.add_mul, Nat.one_mul]; omega) hℓ
      (J₀ := J₀) (J₁ := J₁) (wL := wL) (f := f) (wR := wR) hin
      (fun j hj hs hs' => h0 (key j wL s₀ s₁ hj hs hs'))
      (fun j hj hs hs' => hF (key j f s₁ s₂ hj hs hs'))
      (fun j hj hs hs' => h1 (key j wR s₂ s₃ hj hs hs'))
    omega

theorem infinite_of_three {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 413 ≤ n)
    (space : R557.Space718 m n 11) (shifts : R557.Shifts719 m n 11)
    (splice : ∀ k (s : Final5.Stage3 m n 11 (k+1)), BurnsideOdd.Final.IH11C s.val) :
    Infinite (Burnside m n) := by
  apply R557.Floor.N37.W.N37.S.Final5.infinite_of_remaining_act3 hm (by decide : 5 ≤ 11) (by omega) odd
  intro k T hT hI
  have h11 := splice k ⟨T,hT,hI⟩
  have hm' : P719a.GapMidAct T (BurnsideOdd.Final.DF T) (CyclFree T (BurnsideOdd.Final.DF T)) := by
    have ex := @auditExclude m n 11 k ⟨T,hT,hI⟩ (by decide) (by omega) space shifts
    cases k with
    | zero =>
      exact gapMidAct_rank2_of_r78_at11 T hT hI odd (by omega) (by omega)
        (fun _ _ _ _ _ _ hi nr r => ex hi nr r)
    | succ k =>
      intro A B A'' E B'' hH hAct hne V hp hv hrel
      have low : ∀ j, 1 ≤ j → j ≤ k + 1 + 1 → (List.replicate n V).flatten ∉ T.Rel j := by
        intro j hj hk
        have h := hrel j hj (by omega)
        rwa [setData_rel_of_le T _ hk] at h
      have top := hrel _ (by omega) le_rfl
      rw [setData_rel_succ] at top
      exact ex ⟨hH,hAct,hne⟩ ⟨hp,hv,low,top⟩
        (r78_ctxR T (by omega) (hyps T (by omega) (by omega) (by omega)).1
          (by omega) (by omega) hv hp low top)

  have h719 := R557.Floor.N37.W.N37.S.P719a.prop719Act_of_gaps4 T (by decide) (by omega) odd hT
    (R557.Floor.N37.W.N37.S.P719a.gapSeamAtAct_of_prod T (by decide) (by omega) odd hT
      (R557.Floor.N37.W.N37.S.P719a.seamProd_holds38 T (by decide) (by omega) odd hT)) hm'
  refine ⟨h11, ?_, h719⟩
  cases k with
  | zero =>
    exact R557.Floor.N37.W.N37.S.Final.ih13Two_of_letter3 T (by decide) (by omega) odd hT hI.1 h11 h719
      (R557.Floor.N37.W.N37.S.Final7.cor714LetterAll_holds (by decide) (by omega) odd T hT (hI.2 rfl))
  | succ k =>
    exact R557.Floor.N37.W.N37.S.P719a.ih13_rankR_act3 T (by decide) (by omega) odd hT (by omega) h11 h719

end BurnsideOdd.Reduction
