import BurnsideOdd.ThinB

namespace BurnsideOdd

namespace Thin

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open RankCtx RankR S71 S71b S71c L510

variable {α : Type*}

section Words

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α}

theorem pow_succ_cut (X : List α) (k : ℕ) : ∀ n : ℕ,
    (List.replicate (n + 1) X).flatten =
      X.take k ++ (List.replicate n (X.drop k ++ X.take k)).flatten ++ X.drop k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : (List.replicate (n + 1 + 1) X).flatten = X ++ (List.replicate (n + 1) X).flatten := by
      simp only [List.replicate_succ, List.flatten_cons]
    have e2 : (List.replicate (n + 1) (X.drop k ++ X.take k)).flatten =
        (X.drop k ++ X.take k) ++ (List.replicate n (X.drop k ++ X.take k)).flatten := by
      simp only [List.replicate_succ, List.flatten_cons]
    rw [e1, ih, e2]
    calc X ++ (X.take k ++ (List.replicate n (X.drop k ++ X.take k)).flatten ++ X.drop k)
        = (X.take k ++ X.drop k) ++
          (X.take k ++ (List.replicate n (X.drop k ++ X.take k)).flatten ++ X.drop k) := by
          rw [List.take_append_drop]
      _ = _ := by simp only [List.append_assoc]

theorem x5_block (K : Std C θ lam m X) (hSτ : C.S ≤ C.τ) :
    ∃ N₁ M₀ d Z₀ : List α, d ∈ C.Root ∧ C.Sep N₁ ∧
      (List.replicate 5 X).flatten = N₁ ++ M₀ ++ (List.replicate C.τ d).flatten ++ Z₀ := by
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := K.r78
  have hrot' : X.drop (kr % X.length) ++ X.take (kr % X.length) =
      (List.replicate mm (a₀ ++ a₁)).flatten ++ a₀ ++ X₁ := by
    rw [← List.rotate_eq_drop_append_take_mod]; exact hrot
  have hm : (List.replicate mm (a₀ ++ a₁)).flatten = (List.replicate C.τ (a₀ ++ a₁)).flatten ++
      (List.replicate (mm - C.τ) (a₀ ++ a₁)).flatten := by
    rw [← flatten_replicate_add]; congr 2; omega
  have h5 := pow_succ_cut X (kr % X.length) 4
  rw [hrot'] at h5
  refine ⟨X.take (kr % X.length) ++ (List.replicate C.τ (a₀ ++ a₁)).flatten,
    (List.replicate (mm - C.τ) (a₀ ++ a₁)).flatten ++ a₀ ++ X₁, a₀ ++ a₁,
    (List.replicate (mm - C.τ) (a₀ ++ a₁)).flatten ++ a₀ ++ X₁ ++
      ((List.replicate mm (a₀ ++ a₁)).flatten ++ a₀ ++ X₁) ++
      ((List.replicate mm (a₀ ++ a₁)).flatten ++ a₀ ++ X₁) ++ X.drop (kr % X.length), ha, ?_, ?_⟩
  · refine ⟨(List.replicate C.τ (a₀ ++ a₁)).flatten, a₀ ++ a₁, ha, ⟨C.τ, List.infix_refl _⟩,
      (List.suffix_append _ _).isInfix, ?_⟩
    rw [length_flatten_replicate]
    exact Nat.mul_le_mul_right _ hSτ
  · show (List.replicate (4 + 1) X).flatten = _
    rw [h5]
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [hm]
    simp only [List.append_assoc]

theorem block_after (K : Std C θ lam m X) (hSτ : C.S ≤ C.τ) {Pre : List α} {e : ℕ}
    (he : e ≤ Pre.length + 2 * X.length) :
    ∃ N M₀ d Z₀ : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ Q : List α,
      (Pre ++ (List.replicate 7 X).flatten ++ Q).drop e =
        (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ Q) := by
  obtain ⟨N₁, M₀, d, Z₀, hd, hsep, h5⟩ := x5_block K hSτ
  have h7 : (List.replicate 7 X).flatten = (List.replicate 2 X).flatten ++
      (List.replicate 5 X).flatten := by
    rw [← flatten_replicate_add]
  have h2 : ((List.replicate 2 X).flatten).length = 2 * X.length := length_flatten_replicate _ _
  refine ⟨(Pre ++ (List.replicate 2 X).flatten).drop e ++ N₁, M₀, d, Z₀, hd,
    sep_mono hsep (List.suffix_append _ _).isInfix, fun Q => ?_⟩
  rw [h7, h5]
  have hle : e ≤ (Pre ++ (List.replicate 2 X).flatten).length := by
    rw [List.length_append, h2]; exact he
  rw [show Pre ++ ((List.replicate 2 X).flatten ++ (N₁ ++ M₀ ++ (List.replicate C.τ d).flatten ++
      Z₀)) ++ Q = (Pre ++ (List.replicate 2 X).flatten) ++
        (N₁ ++ M₀ ++ (List.replicate C.τ d).flatten ++ Z₀ ++ Q) by simp only [List.append_assoc],
    List.drop_append_of_le_length hle]
  simp only [List.append_assoc]

theorem end_lt_two (hC : C.Axioms) (K : Std C θ lam m X) {W Pre R₀ : List α}
    (hW : W = Pre ++ (List.replicate 7 X).flatten ++ R₀) {b : ℕ} {v : List α}
    (ho : OccAt C θ W b v) (hb : b ≤ Pre.length) : b + v.length < Pre.length + 2 * X.length := by
  by_contra hc
  have := common_lt_two hC K hW ho (p := Pre.length) (q := Pre.length + 2 * X.length) hb le_rfl
    (by omega) (by omega) (by omega)
  omega

theorem thin_bound (hC : C.Axioms) (K : Std C θ lam m X) {L M u M' R Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hreg : Pre ++ (List.replicate 7 X).flatten = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length) (hnT : ¬ L510.TwoAfter C θ L M u M' R) :
    ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → b + v.length < (L ++ M ++ u ++ M').length →
      b ≤ Pre.length := by
  intro b v hov hend
  by_contra hbP
  have hA : L ++ M ++ u ++ (M' ++ R) = Pre ++ (List.replicate 7 X).flatten ++ R := by
    rw [hreg]; simp [List.append_assoc]
  have hlen7 : ((List.replicate 7 X).flatten).length = 7 * X.length := length_flatten_replicate _ _
  have hX : win (L ++ M ++ u ++ (M' ++ R)) Pre.length (7 * X.length) =
      (List.replicate 7 X).flatten := by
    rw [hA, ← hlen7]; exact win_of_eq rfl
  have hK : Pre.length + 7 * X.length ≤ (L ++ M ++ u ++ (M' ++ R)).length := by
    rw [hA]; simp only [List.length_append, hlen7]; omega
  have hlen : (L ++ M ++ u ++ M').length = Pre.length + 7 * X.length := by
    rw [← hreg, List.length_append, hlen7]
  have hXl : 0 < X.length := K.prim.length_pos
  have hvl : v.length < 2 * X.length := by
    have := common_lt_two hC K hA hov (p := b) (q := b + v.length) le_rfl (by omega) (by omega)
      le_rfl (by omega)
    omega
  have hla : (L ++ M).length ∈ (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).labels :=
    (TState.ofWord_occ_of_long hC H hl).1
  apply hnT
  rcases Nat.lt_or_ge (b + v.length) (Pre.length + 6 * X.length) with h6 | h6
  · have hsh := occ_shift_win (C := C) (θ := θ) (p := 0) (w := 6) (p' := 1) hX hK hov (by omega)
      (by omega) (by omega) (by omega)
    rw [show Pre.length + 1 * X.length + (b - (Pre.length + 0 * X.length)) = b + X.length by
      omega] at hsh
    obtain ⟨q, j, hq, hj, w, S', hw, hlt⟩ := twoAfter_of hC H hla hov hsh (by omega) (by omega)
      (e := (L ++ M ++ u ++ M').length) (by omega)
    exact ⟨q, j, hq, hj, w, S', hw, hlt⟩
  · have hsh := occ_shift_win (C := C) (θ := θ) (p := 4) (w := 3) (p' := 3) hX hK hov (by omega)
      (by omega) (by omega) (by omega)
    rw [show Pre.length + 3 * X.length + (b - (Pre.length + 4 * X.length)) = b - X.length by
      omega] at hsh
    obtain ⟨q, j, hq, hj, w, S', hw, hlt⟩ := twoAfter_of hC H hla hsh hov (by omega) (by omega)
      (e := (L ++ M ++ u ++ M').length) (by omega)
    exact ⟨q, j, hq, hj, w, S', hw, hlt⟩

theorem endIn_le (hC : C.Axioms) (K : Std C θ lam m X) {P Q Pre : List α}
    (hreg : Pre ++ (List.replicate 7 X).flatten = P) (HQ : C.WordHyp θ (P ++ Q)) {c : ℕ}
    (hc : c ∈ (TState.ofWord C θ (P ++ Q)).labels) (hcle : c ≤ Pre.length) :
    EndIn C θ (P ++ Q) P c := by
  obtain ⟨Pc, uc, Sc, h, hPc⟩ := ofWord_label_occ hC HQ hc
  have hW : P ++ Q = Pre ++ (List.replicate 7 X).flatten ++ Q := by rw [← hreg]
  have ho : OccAt C θ (P ++ Q) c uc := ⟨Pc, Sc, h, hPc⟩
  have h2 := end_lt_two hC K hW ho hcle
  have hPl : P.length = Pre.length + 7 * X.length := by
    rw [← hreg, List.length_append, length_flatten_replicate]
  have hXl : 0 < X.length := K.prim.length_pos
  refine ⟨uc, Sc, ?_, by omega⟩
  rw [← hPc, h.prefix_eq]; exact h

theorem labels_split (hC : C.Axioms) (K : Std C θ lam m X) {P R R' Pre : List α}
    (H : C.WordHyp θ (P ++ R)) (H' : C.WordHyp θ (P ++ R'))
    (hreg : Pre ++ (List.replicate 7 X).flatten = P) :
    ∃ W T₁ T₂ : List ℕ, (TState.ofWord C θ (P ++ R)).labels = W ++ T₁ ∧
      (TState.ofWord C θ (P ++ R')).labels = W ++ T₂ ∧
      (∀ i, i ∈ W ↔ i ∈ (TState.ofWord C θ (P ++ R)).labels ∧ i ≤ Pre.length) ∧
      (∀ i ∈ T₁, Pre.length < i) ∧ (∀ i ∈ T₂, Pre.length < i) := by
  classical
  have hPl : P.length = Pre.length + 7 * X.length := by
    rw [← hreg, List.length_append, length_flatten_replicate]
  set p : List α → ℕ → Bool := fun A i => decide (∃ u S, C.LongOcc θ A (A.take i) u S) with hp
  have hsplit : ∀ A : List α, Pre.length ≤ A.length → C.longStarts θ A =
      (List.range (Pre.length + 1)).filter (p A) ++
        ((List.range (A.length - Pre.length)).map (Pre.length + 1 + ·)).filter (p A) := by
    intro A hle
    unfold RankCtx.longStarts
    rw [show A.length + 1 = (Pre.length + 1) + (A.length - Pre.length) by omega, List.range_add,
      List.filter_append]
  have hin : ∀ (Q : List α), C.WordHyp θ (P ++ Q) → ∀ i, i ≤ Pre.length →
      (∃ u S, C.LongOcc θ (P ++ Q) ((P ++ Q).take i) u S) → EndIn C θ (P ++ Q) P i := by
    intro Q HQ i hi hex
    obtain ⟨u, S, h⟩ := hex
    have hiA : i ≤ (P ++ Q).length := by simp only [List.length_append]; omega
    have hm : i ∈ (TState.ofWord C θ (P ++ Q)).labels := by
      rw [TState.ofWord_labels hC HQ, RankCtx.mem_longStarts]
      exact ⟨hiA, u, S, h⟩
    exact endIn_le hC K hreg HQ hm hi
  have hagree : (List.range (Pre.length + 1)).filter (p (P ++ R)) =
      (List.range (Pre.length + 1)).filter (p (P ++ R')) := by
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [hp]
    simp only
    rw [decide_eq_decide]
    constructor
    · intro h
      obtain ⟨u, S, h', -⟩ := (hin R H i (by omega) h).transfer (R' := R')
      exact ⟨u, S, h'⟩
    · intro h
      obtain ⟨u, S, h', -⟩ := (hin R' H' i (by omega) h).transfer (R' := R)
      exact ⟨u, S, h'⟩
  have hle₁ : Pre.length ≤ (P ++ R).length := by simp only [List.length_append]; omega
  have hle₂ : Pre.length ≤ (P ++ R').length := by simp only [List.length_append]; omega
  refine ⟨(List.range (Pre.length + 1)).filter (p (P ++ R)),
    ((List.range ((P ++ R).length - Pre.length)).map (Pre.length + 1 + ·)).filter (p (P ++ R)),
    ((List.range ((P ++ R').length - Pre.length)).map (Pre.length + 1 + ·)).filter (p (P ++ R')),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [TState.ofWord_labels hC H, hsplit _ hle₁]
  · rw [TState.ofWord_labels hC H', hsplit _ hle₂, ← hagree]
  · intro i
    rw [TState.ofWord_labels hC H, RankCtx.mem_longStarts, List.mem_filter, List.mem_range, hp]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, h2⟩, by omega⟩
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨by omega, h2⟩
  · intro i hi
    rw [List.mem_filter, List.mem_map] at hi
    obtain ⟨⟨j, -, rfl⟩, -⟩ := hi
    omega
  · intro i hi
    rw [List.mem_filter, List.mem_map] at hi
    obtain ⟨⟨j, -, rfl⟩, -⟩ := hi
    omega

end Words

section Sides

variable {C : RankCtx α}

theorem side_dir (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ℕ α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup) (hBs : s.Bounded C)
    (hBt : t.Bounded C) {D : ℕ → Prop} {Z : List α} (h : PSim C s t D Z) {W : List ℕ}
    (hWD : ∀ c ∈ W, D c) {ℓ : ℕ} (hℓ : ℓ ∈ W) (hbef : ∀ c ∈ W, c ≠ ℓ → Before c ℓ s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : List α} (ho₀ : s.Occ C ℓ P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ C ℓ P₀ x₀' k₀' y₀' S₀' b₀')
    {N M₀ d Z₁ Z₂ : List α} (hd : d ∈ C.Root) (hsep : C.Sep N)
    (hS₀ : S₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁)
    (hS₀' : S₀' = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₂)
    {ρ : List ℕ} (nρ : ρ.Nodup) (hρ : ∀ c ∈ ρ, c ∈ W) {i : ℕ} (hi : i ∈ W) {z : List α}
    {B : ℕ} (hz : s.Side C ρ i z B) : t.Side C ρ i z B := by
  have hρD : ∀ c ∈ ρ, D c := fun c hc => hWD c (hρ c hc)
  by_cases hℓρ : ℓ ∈ ρ
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      rw [TState.side_of_mem hℓρ] at hz
      obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := hz
      have hγ := nρ.erase i
      have hiγ : i ∉ ρ.erase i := not_mem_erase_self nρ i
      have hγD : ∀ c ∈ ρ.erase i, D c := fun c hc => hρD c (List.mem_of_mem_erase hc)
      have hbefγ : ∀ c ∈ ρ.erase i, Before c i s.labels := fun c hc =>
        hbef c (hρ c (List.mem_of_mem_erase hc)) (fun e => hiγ (e ▸ hc))
      obtain ⟨Z', h'⟩ := psim_run K (ρ.erase i) hs hnd ht hndt h hγ hγD
        (fun c hc => ⟨i, hWD i hℓ, hiγ, hbefγ c hc⟩)
      obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hWD i hℓ, hiγ⟩ P x k y S b ho
      obtain ⟨z', B', hz'⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt
        (h.mem i (hWD i hℓ)).2 nρ
      rw [TState.side_of_mem hℓρ] at hz'
      obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, Q', T', ho₂, hH₂, -⟩ := hz'
      obtain ⟨eQ, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax ho' ho₂
      subst eQ ex ek ey eS
      have hzz := hat_transfer_iso K hSτ hs hnd ht hndt hBs h hγ hγD (hWD i hℓ) hiγ hbefγ
        ho₀ ho₀' hd hsep hS₀ hS₀' ho ho' hu hH hH₂
      subst hzz
      obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
      obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
      have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb
        (by rw [hu]; exact hfb') (by simp only [List.length_append]; omega)
      rw [TState.side_of_mem hℓρ]
      exact ⟨P, x', k', y', S₂, b', Q', T', ho', hH₂, by rw [hB, hbb]⟩
    · exact side_transfer_last K hSτ hs hnd ht hndt hBs hBt h nρ hρD hℓρ
        (fun b hb hbne => hbef b (hρ b hb) hbne) (hWD i hi) (hbef i hi hiℓ) hz
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      exact side_transfer_unturned K hs hnd ht hndt h nρ hρD
        (fun c hc => ⟨i, hWD i hℓ, hℓρ, hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))⟩)
        (hWD i hℓ) hℓρ hz
    · exact L510.side_transfer K hs hnd ht hndt hBs hBt h nρ hρD (hWD ℓ hℓ) hℓρ
        (fun c hc => hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))) (hWD i hi) (hbef i hi hiℓ) hz

end Sides

section Core

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α}

theorem thinR_core [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ) (K : Std C θ lam m X)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) {lo hi : ℕ}
    {L M u M' R R' Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (r1 : C.RightContext θ lam m lo hi (L ++ M) u M' R)
    (r2 : C.RightContext θ lam m lo hi (L ++ M) u M' R')
    (hreg : Pre ++ (List.replicate 7 X).flatten = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length) (hnT : ¬ L510.TwoAfter C θ L M u M' R) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  classical
  have hC := K₀.ax
  have hXl : 0 < X.length := K.prim.length_pos
  have hTB := thin_bound hC K H hl hreg hpre hnT
  have hR : ∀ kind seq σ, (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R'))).Cand C lam m kind seq σ :=
    fun kind seq σ c h0 => (r1.2.2 kind seq σ c h0).2 R' H'
  have hin1 : ∀ kind seq σ,
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length → ∀ i ∈ seq, ∃ v S',
        C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) ((L ++ M ++ u ++ (M' ++ R)).take i) v S' ∧
        i + v.length < (L ++ M ++ u ++ M').length :=
    fun kind seq σ c h0 => (r1.2.2 kind seq σ c h0).1
  have hin2 : ∀ kind seq σ,
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R'))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length → ∀ i ∈ seq, ∃ v S',
        C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) ((L ++ M ++ u ++ (M' ++ R')).take i) v S' ∧
        i + v.length < (L ++ M ++ u ++ M').length :=
    fun kind seq σ c h0 => (r2.2.2 kind seq σ c h0).1
  obtain ⟨P, hP⟩ : ∃ P, P = L ++ M ++ u ++ M' := ⟨_, rfl⟩
  have eA : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = P ++ Q := by
    intro Q; rw [hP]; simp [List.append_assoc]
  rw [eA R] at H hl hR hin1 hTB ⊢
  rw [eA R'] at H' hl' hR hin2 ⊢
  rw [← hP] at hreg hTB hin1 hin2
  set a := (L ++ M).length with ha_def
  have hPl : P.length = Pre.length + 7 * X.length := by
    rw [← hreg, List.length_append, length_flatten_replicate]
  obtain ⟨W, T₁, T₂, l₁, l₂, hWmem, hT₁, hT₂⟩ := labels_split hC K H H' hreg
  have ha₁ : a ∈ (TState.ofWord C θ (P ++ R)).labels := (TState.ofWord_occ_of_long hC H hl).1
  have ha₂ : a ∈ (TState.ofWord C θ (P ++ R')).labels := (TState.ofWord_occ_of_long hC H' hl').1
  have haW : a ∈ W := (hWmem a).mpr ⟨ha₁, hpre⟩
  have hs₁ := TState.ofWord_sorted hC H
  have hs₂ := TState.ofWord_sorted hC H'
  have hsW : W.Pairwise (· < ·) := by
    rw [l₁] at hs₁; exact (List.pairwise_append.mp hs₁).1
  have hW₂ : ∀ c ∈ W, c ∈ (TState.ofWord C θ (P ++ R')).labels := fun c hc => by
    rw [l₂]; exact List.mem_append_left _ hc
  set ℓ := Nat.findGreatest (fun i => i ∈ W) Pre.length with hℓdef
  have hℓW : ℓ ∈ W := Nat.findGreatest_spec (P := fun i => i ∈ W) hpre haW
  have hℓmax : ∀ c ∈ W, c ≤ ℓ := fun c hc => Nat.le_findGreatest ((hWmem c).mp hc).2 hc
  have haℓ : a ≤ ℓ := hℓmax a haW
  have hWA : P ++ R = Pre ++ (List.replicate 7 X).flatten ++ R := by rw [← hreg]
  have hWA' : P ++ R' = Pre ++ (List.replicate 7 X).flatten ++ R' := by rw [← hreg]
  have hD₁ : ∀ c ∈ W, InX C θ (P ++ R) P c := fun c hc =>
    inX_of_endIn hC H (endIn_le hC K hreg H ((hWmem c).mp hc).1 ((hWmem c).mp hc).2)
  have hD₂ : ∀ c ∈ W, InX C θ (P ++ R') P c := fun c hc =>
    inX_of_endIn hC H' (endIn_le hC K hreg H' (hW₂ c hc) ((hWmem c).mp hc).2)
  have hbef₁ : ∀ c ∈ W, c ≠ ℓ → Before c ℓ (TState.ofWord C θ (P ++ R)).labels := by
    intro c hc hne
    have hcl := ((hWmem c).mp hc).1
    have hℓl := ((hWmem ℓ).mp hℓW).1
    exact (before_iff_lt _ hs₁ hcl hℓl).mpr (lt_of_le_of_ne (hℓmax c hc) hne)
  have hbef₂ : ∀ c ∈ W, c ≠ ℓ → Before c ℓ (TState.ofWord C θ (P ++ R')).labels := by
    intro c hc hne
    exact (before_iff_lt _ hs₂ (hW₂ c hc) (hW₂ ℓ hℓW)).mpr (lt_of_le_of_ne (hℓmax c hc) hne)
  have Hsim := psim_ofWord hC H H'
  have Hsim' := psim_ofWord hC H' H
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ :=
    TState.occ_exists (TState.ofWord_invG hC H) ((hWmem ℓ).mp hℓW).1
  obtain ⟨-, x₀', k₀', y₀', S₀', b₀', ho₀', hu₀⟩ := Hsim.occ ℓ (hD₁ ℓ hℓW) P₀ x₀ k₀ y₀ S₀ b₀ ho₀
  obtain ⟨hP₀, hlong₀⟩ := TState.ofWord_occ hC H ho₀
  obtain ⟨-, hlong₀'⟩ := TState.ofWord_occ hC H' ho₀'
  have hend₀ := end_lt_two hC K hWA (b := ℓ) (v := x₀ ++ k₀ ++ y₀) ⟨P₀, S₀, hlong₀, hP₀⟩
    ((hWmem ℓ).mp hℓW).2
  obtain ⟨N, M₀, d, Z₀, hd, hsep, hblk⟩ := block_after (e := ℓ + (x₀ ++ k₀ ++ y₀).length) K hSτ
    (Pre := Pre) (by omega)
  have hdrop : ∀ {A Q w S : List α}, A = Q ++ w ++ S → S = A.drop (Q ++ w).length := by
    intro A Q w S h; rw [h, List.drop_left]
  have hS₀ : S₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ R) := by
    rw [hdrop hlong₀.1, ← hblk R, ← hWA, List.length_append, hP₀]
  have hS₀' : S₀' = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ R') := by
    rw [hdrop hlong₀'.1, ← hblk R', ← hWA', List.length_append, hP₀, ← hu₀]
  have hside : SideEqOn ((TState.ofWord C θ (P ++ R)).sys C) ((TState.ofWord C θ (P ++ R')).sys C)
      (· ∈ W) := by
    intro ρ nρ hρ i hi z B
    constructor
    · exact side_dir K₀ hSτ (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
        (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H') (TState.ofWord_bounded hC H)
        (TState.ofWord_bounded hC H') Hsim hD₁ hℓW hbef₁ ho₀ ho₀' hd hsep hS₀ hS₀' nρ hρ hi
    · exact side_dir K₀ hSτ (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H')
        (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H')
        (TState.ofWord_bounded hC H) Hsim' hD₂ hℓW hbef₂ ho₀' ho₀ hd hsep hS₀' hS₀ nρ hρ hi
  have key : ∀ t : Prop, (((TState.ofWord C θ (P ++ R)).sys C).WinsV lam m t a ↔
      ((TState.ofWord C θ (P ++ R')).sys C).WinsV lam m t a) ∧
      C.tieC θ lam m (P ++ R') a = C.tieC θ lam m (P ++ R) a := by
    intro t
    rcases Nat.lt_or_ge a ℓ with hlt | hge
    ·
      obtain ⟨q, hq, -⟩ := sorted_succ_le hsW haW hℓW hlt
      have hLoc : LocAt ((TState.ofWord C θ (P ++ R)).sys C) ((TState.ofWord C θ (P ++ R')).sys C)
          W T₁ T₂ a q := ⟨H.sysAx hC, H'.sysAx hC, l₁, l₂, hside, haW, hq⟩
      have hcert := hLoc.certR_iff (fun kind seq σ c h0 =>
        TState.cand_sys_iff.mp (hR kind seq σ (TState.cand_sys_iff.mpr c) h0))
      refine ⟨hLoc.winsV hcert t, ?_⟩
      unfold RankCtx.tieC
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨r, p, NU, NV, hd', hw⟩
        exact ⟨r, p, NU, NV,
          tieData_loc K₀.ax H' H hLoc.symm (fun f => (hcert f).symm) hlam hl' hl rfl hd', hw⟩
      · rintro ⟨r, p, NU, NV, hd', hw⟩
        exact ⟨r, p, NU, NV, tieData_loc K₀.ax H H' hLoc hcert hlam hl hl' rfl hd', hw⟩
    ·
      have haℓ' : a = ℓ := le_antisymm haℓ hge
      have hlast : succOf a W = none := by
        cases hs : succOf a W with
        | none => rfl
        | some c =>
          exfalso
          have h1 := ofWord_succOf_lt W hsW hs
          have h2 := hℓmax c (succOf_mem _ hs)
          omega
      have iso₁ : ∀ c, succOf a ((TState.ofWord C θ (P ++ R)).sys C).labels = some c →
          ¬ ((TState.ofWord C θ (P ++ R)).sys C).EssNonIso a c := by
        intro c hc hE
        obtain ⟨seq, σ, kind, hcand, h0, h1, -⟩ := SideSys.exists_cand (H.sysAx hC) lam m hc hE true
        obtain ⟨v, S', hv, hlt⟩ := hin1 kind seq σ (TState.cand_sys_iff.mpr hcand) h0 c
          (List.mem_of_getElem? h1)
        have hcA : c ≤ (P ++ R).length := by simp only [List.length_append]; omega
        have hcle := hTB c v ⟨_, _, hv, by rw [List.length_take]; omega⟩ hlt
        have hcW : c ∈ W := (hWmem c).mpr ⟨succOf_mem _ hc, hcle⟩
        have h2 := hℓmax c hcW
        have h3 := ofWord_succOf_lt _ hs₁ hc
        omega
      have iso₂ : ∀ c, succOf a ((TState.ofWord C θ (P ++ R')).sys C).labels = some c →
          ¬ ((TState.ofWord C θ (P ++ R')).sys C).EssNonIso a c := by
        intro c hc hE
        obtain ⟨seq, σ, kind, hcand, h0, h1, -⟩ :=
          SideSys.exists_cand (H'.sysAx hC) lam m hc hE true
        obtain ⟨v, S', hv, hlt⟩ := hin2 kind seq σ (TState.cand_sys_iff.mpr hcand) h0 c
          (List.mem_of_getElem? h1)
        have hE' : EndIn C θ (P ++ R) P c := (show EndIn C θ (P ++ R') P c from ⟨v, S', hv, hlt⟩).transfer
        have hcl : c ∈ (TState.ofWord C θ (P ++ R)).labels := by
          rw [TState.ofWord_labels hC H]; exact hE'.mem
        obtain ⟨v', S'', hv', hlt'⟩ := hE'
        have hcA : c ≤ (P ++ R).length := by simp only [List.length_append]; omega
        have hcle := hTB c v' ⟨_, _, hv', by rw [List.length_take]; omega⟩ hlt'
        have hcW : c ∈ W := (hWmem c).mpr ⟨hcl, hcle⟩
        have h2 := hℓmax c hcW
        have h3 := ofWord_succOf_lt _ hs₂ hc
        omega
      have hEnd : LocEnd ((TState.ofWord C θ (P ++ R)).sys C) ((TState.ofWord C θ (P ++ R')).sys C)
          W T₁ T₂ a := ⟨H.sysAx hC, H'.sysAx hC, l₁, l₂, hside, haW, hlast, iso₁, iso₂⟩
      refine ⟨hEnd.winsV t, ?_⟩
      unfold RankCtx.tieC
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨r, p, NU, NV, hd', hw⟩
        exact ⟨r, p, NU, NV, tieData_locEnd K₀.ax H' H hEnd.symm hlam hl' hl rfl hd', hw⟩
      · rintro ⟨r, p, NU, NV, hd', hw⟩
        exact ⟨r, p, NU, NV, tieData_locEnd K₀.ax H H' hEnd hlam hl hl' rfl hd', hw⟩
  rw [mem_canCfgW_iff hC H _ ha₁, mem_canCfgW_iff hC H' _ ha₂, (key True).2]
  exact (key _).1

theorem thinR_tieC [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ) (K : Std C θ lam m X)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) (lo hi : ℕ) :
    ThinR C θ lam m lo hi X (C.tieC θ lam m) := by
  intro L M u M' R L' R' Pre hL hL' H H' hl hl' r1 r2 hreg hpre _ hnT _
  subst hL hL'
  exact thinR_core K₀ hSτ K hlam H H' hl hl' r1 r2 hreg hpre hnT

end Core

section Mirror

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α}

theorem canCfgW_winv [LinearOrder α] (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) {Y P u S : List α} (H : C.WordHyp θ Y) (h : C.LongOcc θ Y P u S) :
    P.length ∈ C.canCfgW θ lam m (C.tieC θ lam m Y) Y ↔
      S.length ∈ C.canCfgW θ lam m (C.tieC θ lam m (winv C.inv Y)) (winv C.inv Y) := by
  have hC := K.ax
  have Hw := wordHyp_winv hC hcan H
  have I := mirror_iso K hcan htri H Hw
  have haY : P.length ∈ (TState.ofWord C θ Y).labels := (TState.ofWord_occ_of_long hC H h).1
  have hlw := longOcc_winv hC h
  have haW : S.length ∈ (TState.ofWord C θ (winv C.inv Y)).labels := by
    have := (TState.ofWord_occ_of_long hC Hw hlw).1
    rwa [winv_length] at this
  rw [mem_canCfgW_iff hC H _ haY, mem_canCfgW_iff hC Hw _ haW, tieC_winv K hcan htri h2n H h]
  have k1 := I.winsV lam m (C.tieC θ lam m Y P.length = false) (mem_rev_labels.mpr haY)
  rw [mirLab_eq h] at k1
  rw [← SideSys.winsV_rev (Y := (TState.ofWord C θ Y).sys C), ← k1]

theorem rightContext_winv (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {lo hi : ℕ} {L M u R : List α} (H : C.WordHyp θ (L ++ M ++ u ++ R))
    (hLC : LeftContext C θ lam m lo hi L M u R) :
    C.RightContext θ lam m lo hi (winv C.inv R) (winv C.inv u) (winv C.inv M) (winv C.inv L) := by
  have hC := K.ax
  have hww := winv_winv hC.inv_inv
  have eA : ∀ L₀ : List α, winv C.inv (L₀ ++ M ++ u ++ R) =
      winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀
    simp [winv_append, List.append_assoc]
  obtain ⟨hlong, hmeas, hseq⟩ := hLC
  have Hw := wordHyp_winv hC hcan H
  have I := mirror_iso K hcan htri H Hw
  set φ := mirLab C θ (L ++ M ++ u ++ R) with hφ
  set φi := mirLab C θ (winv C.inv (L ++ M ++ u ++ R)) with hφi
  have hlw := longOcc_winv hC hlong
  refine ⟨?_, ?_, fun kind seq σ hc h0 => ?_⟩
  · have := hlw
    rw [eA, winv_append] at this
    exact this
  · obtain ⟨a, ha, hf, h1, h2⟩ := hmeas
    exact ⟨winv C.inv a, hC.root_inv a ha, fracPower_winv C.inv hf,
      by rw [winv_length, winv_length]; exact h1, by rw [winv_length, winv_length]; exact h2⟩
  · have hc' : (TState.ofWord C θ (winv C.inv (L ++ M ++ u ++ R))).Cand C lam m kind seq σ := by
      rw [eA]; exact hc
    have c₁ := I.symm.cand (TState.cand_sys_iff.mp hc')
    have h0' : (seq.map φi)[0]? = some (L ++ M).length := by
      rw [List.getElem?_map, h0, Option.map_some]
      have := mirLab_eq hlw
      rw [winv_length, winv_length] at this
      rw [hφi, ← this, winv_length]
    obtain ⟨hgt, htr⟩ := hseq kind _ _ c₁ h0'
    have hsl : ∀ j ∈ seq, j ∈ (TState.ofWord C θ (winv C.inv (L ++ M ++ u ++ R))).labels :=
      fun j hj => hc'.common.consecutive.subset hj
    have hocc : ∀ j ∈ seq, ∃ Pi ui Si, C.LongOcc θ (L ++ M ++ u ++ R) Pi ui Si ∧
        Pi.length = φi j ∧ Si.length = j ∧ L.length < Pi.length := by
      intro j hj
      obtain ⟨hφij, hjj⟩ := I.right (hsl j hj)
      obtain ⟨Pi, ui, Si, h, hP⟩ := ofWord_label_occ hC H (mem_rev_labels.mp hφij)
      refine ⟨Pi, ui, Si, h, hP, ?_, ?_⟩
      · rw [← hjj, ← hP, hφ, mirLab_eq h]
      · rw [hP]; exact hgt _ (List.mem_map_of_mem hj)
    refine ⟨fun j hj => ?_, fun L'' HL => ?_⟩
    · obtain ⟨Pi, ui, Si, h, hP, hS, hgtL⟩ := hocc j hj
      have h' := longOcc_winv hC h
      rw [eA] at h'
      refine ⟨winv C.inv ui, winv C.inv Pi, ?_, ?_⟩
      · rw [← hS, ← winv_length C.inv Si, h'.prefix_eq]; exact h'
      · have := congrArg List.length h.1
        simp only [List.length_append, winv_length] at this ⊢
        omega
    · have e₀ : winv C.inv (winv C.inv L'' ++ M ++ u ++ R) =
          winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ L'') := by rw [eA, hww]
      have H₀ : C.WordHyp θ (winv C.inv L'' ++ M ++ u ++ R) := by
        have := wordHyp_winv hC hcan HL
        rw [← e₀, hww] at this
        exact this
      have c₂ := htr (winv C.inv L'') H₀
      have Hw₀ := wordHyp_winv hC hcan H₀
      have I₀ := mirror_iso K hcan htri H₀ Hw₀
      have c₃ := I₀.cand c₂
      have hid : ∀ j ∈ seq, mirLab C θ (winv C.inv L'' ++ M ++ u ++ R)
          (φi j + (winv C.inv L'').length - L.length) = j := by
        intro j hj
        obtain ⟨Pi, ui, Si, h, hP, hS, hgtL⟩ := hocc j hj
        have h₁ : C.LongOcc θ (L ++ (M ++ u ++ R)) Pi ui Si := by
          simpa only [List.append_assoc] using h
        obtain ⟨P', h', hl'⟩ := longOcc_common_suffix (L' := winv C.inv L'') hC h₁ hgtL
        have h'' : C.LongOcc θ (winv C.inv L'' ++ M ++ u ++ R) P' ui Si := by
          simpa only [List.append_assoc] using h'
        rw [← hP, show Pi.length + (winv C.inv L'').length - L.length = P'.length by omega,
          mirLab_eq h'', hS]
      have hσseq : ∀ i ∈ σ, i ∈ seq := hc'.common.sub
      have e1 : ((seq.map φi).map (fun i => i + (winv C.inv L'').length - L.length)).map
          (mirLab C θ (winv C.inv L'' ++ M ++ u ++ R)) = seq := by
        rw [List.map_map, List.map_map]
        conv_rhs => rw [← List.map_id seq]
        exact List.map_congr_left (fun x hx => hid x hx)
      have e2 : ((σ.map φi).map (fun i => i + (winv C.inv L'').length - L.length)).map
          (mirLab C θ (winv C.inv L'' ++ M ++ u ++ R)) = σ := by
        rw [List.map_map, List.map_map]
        conv_rhs => rw [← List.map_id σ]
        exact List.map_congr_left (fun x hx => hid x (hσseq x hx))
      rw [e1, e2, e₀] at c₃
      exact TState.cand_sys_iff.mpr c₃

theorem twoBefore_of_winv (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {L M u R : List α} (H : C.WordHyp θ (L ++ M ++ u ++ R))
    (hl : C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R)
    (h : L510.TwoAfter C θ [] (winv C.inv R) (winv C.inv u) (winv C.inv M) (winv C.inv L)) :
    L510.TwoBefore C θ L M u R := by
  have hC := K.ax
  have hnd := TState.ofWord_nodup hC H
  have Hw := wordHyp_winv hC hcan H
  have I := mirror_iso K hcan htri H Hw
  have eA : [] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L) =
      winv C.inv (L ++ M ++ u ++ R) := by simp [winv_append, List.append_assoc]
  obtain ⟨q, j, hq, hj, v, S', hv, hlt⟩ := h
  rw [eA] at hq hj hv
  have hlab : (TState.ofWord C θ (winv C.inv (L ++ M ++ u ++ R))).labels =
      (TState.ofWord C θ (L ++ M ++ u ++ R)).labels.reverse.map
        (mirLab C θ (L ++ M ++ u ++ R)) := I.labels
  have hrevl : ∀ c ∈ (TState.ofWord C θ (L ++ M ++ u ++ R)).labels.reverse,
      c ∈ ((TState.ofWord C θ (L ++ M ++ u ++ R)).sys C).rev.labels := fun c hc => hc
  have ha : (L ++ M).length ∈ (TState.ofWord C θ (L ++ M ++ u ++ R)).labels :=
    (TState.ofWord_occ_of_long hC H hl).1
  have hφa : mirLab C θ (L ++ M ++ u ++ R) (L ++ M).length = ([] ++ winv C.inv R).length := by
    rw [mirLab_eq hl, List.nil_append, winv_length]
  rw [← hφa, hlab, I.succOf_map hrevl (mem_rev_labels.mpr ha)] at hq
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
  have hp' : succOf p (TState.ofWord C θ (L ++ M ++ u ++ R)).labels = some (L ++ M).length :=
    (succOf_reverse hnd).mp hp
  have hpl : p ∈ (TState.ofWord C θ (L ++ M ++ u ++ R)).labels := succOf_mem_self _ hp'
  rw [hlab, I.succOf_map hrevl (mem_rev_labels.mpr hpl)] at hj
  obtain ⟨p₂, hp₂, rfl⟩ := Option.map_eq_some_iff.mp hj
  have hp₂' : succOf p₂ (TState.ofWord C θ (L ++ M ++ u ++ R)).labels = some p :=
    (succOf_reverse hnd).mp hp₂
  refine ⟨p, p₂, hp', hp₂', ?_⟩
  obtain ⟨P₂, u₂, S₂, h₂, hP₂⟩ := ofWord_label_occ hC H (succOf_mem_self _ hp₂')
  have hφ₂ : mirLab C θ (L ++ M ++ u ++ R) p₂ = S₂.length := by rw [← hP₂]; exact mirLab_eq h₂
  have h₂' := longOcc_winv hC h₂
  have hlen : ((winv C.inv (L ++ M ++ u ++ R)).take (mirLab C θ (L ++ M ++ u ++ R) p₂)).length =
      (winv C.inv S₂).length := by
    rw [List.length_take, winv_length, hφ₂]
    have := congrArg List.length h₂.1
    simp only [List.length_append, winv_length] at this ⊢
    omega
  obtain ⟨-, hvu, -⟩ := RankCtx.maxOcc_eq_of_start hv.1 h₂'.1 hv.2.1 h₂'.2.1 hlen
  rw [hvu, hφ₂] at hlt
  have := congrArg List.length h₂.1
  simp only [List.length_append, winv_length, List.nil_append] at this hlt
  omega

theorem thinL_tieC [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (Ki : Std C θ lam m (winv C.inv X))
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) (lo hi : ℕ) :
    ThinL C θ lam m lo hi X (C.tieC θ lam m) := by
  intro L M u M' R L' R' Suf hR hR' H H' hl hl' lc1 lc2 hreg _ hnT _
  subst hR hR'
  have hC := K₀.ax
  have hww := winv_winv hC.inv_inv
  have eA : ∀ L₀ : List α, winv C.inv (L₀ ++ M ++ u ++ (M' ++ [])) =
      [] ++ winv C.inv M' ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀; simp [winv_append, List.append_assoc]
  have H₄ : ∀ L₀ : List α, C.WordHyp θ (L₀ ++ M ++ u ++ (M' ++ [])) →
      C.WordHyp θ ([] ++ winv C.inv M' ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀)) := by
    intro L₀ HL; rw [← eA]; exact wordHyp_winv hC hcan HL
  have hl₄ : ∀ L₀ : List α, C.LongOcc θ (L₀ ++ M ++ u ++ (M' ++ [])) (L₀ ++ M) u (M' ++ []) →
      C.LongOcc θ ([] ++ winv C.inv M' ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀))
        ([] ++ winv C.inv M') (winv C.inv u) (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀ hL
    have := longOcc_winv hC hL
    rw [eA, winv_append, winv_append] at this
    simpa [show winv C.inv ([] : List α) = [] from rfl] using this
  have rc : ∀ L₀ : List α, C.WordHyp θ (L₀ ++ M ++ u ++ (M' ++ [])) →
      LeftContext C θ lam m lo hi L₀ M u (M' ++ []) →
      C.RightContext θ lam m lo hi ([] ++ winv C.inv M') (winv C.inv u) (winv C.inv M)
        (winv C.inv L₀) := by
    intro L₀ HL lc
    have := rightContext_winv K₀ hcan htri HL lc
    rw [winv_append] at this
    simpa [show winv C.inv ([] : List α) = [] from rfl] using this
  have hregi : (winv C.inv M' ++ winv C.inv Suf) ++ (List.replicate 7 (winv C.inv X)).flatten =
      [] ++ winv C.inv M' ++ winv C.inv u ++ winv C.inv M := by
    have := congrArg (winv C.inv) hreg
    rw [winv_append, winv_append, winv_pow] at this
    rw [List.append_assoc, this]
    simp [List.append_assoc]
  have hprei : ([] ++ winv C.inv M').length ≤ (winv C.inv M' ++ winv C.inv Suf).length := by
    simp
  have hnTi : ¬ L510.TwoAfter C θ [] (winv C.inv M') (winv C.inv u) (winv C.inv M)
      (winv C.inv L') := by
    intro h
    apply hnT
    have h' : L510.TwoAfter C θ [] (winv C.inv (M' ++ [])) (winv C.inv u) (winv C.inv M)
        (winv C.inv L') := by simpa using h
    exact twoBefore_of_winv K₀ hcan htri H' hl' h'
  have core := thinR_core K₀ hSτ Ki hlam (H₄ L' H') (H₄ L H) (hl₄ L' hl') (hl₄ L hl)
    (rc L' H' lc2) (rc L H lc1) hregi hprei hnTi
  have m₁ := canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H hl
  have m₂ := canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H' hl'
  rw [eA] at m₁ m₂
  have e : (M' ++ []).length = ([] ++ winv C.inv M').length := by simp [winv_length]
  rw [e] at m₁ m₂
  rw [m₁, m₂]
  exact core.symm

end Mirror

section Tower

open Ind

variable {m n τ k : ℕ}

theorem thinR_tower (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n)
    {X : Wd m} (K : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq X) (lo hi : ℕ) :
    ThinR (ctxR T) (5 * τ + 3) (thr n τ) mSeq lo hi X (tieCR T) := by
  letI := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact thinR_tieC (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) K
    (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) lo hi

theorem thinL_tower (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n)
    {X : Wd m} (Ki : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv X)) (lo hi : ℕ) :
    ThinL (ctxR T) (5 * τ + 3) (thr n τ) mSeq lo hi X (tieCR T) := by
  letI := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact thinL_tieC (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) Ki
    (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) (ctxR_can_winv T) (ctxR_tri_winv T)
    (by rw [ctxR_n]; omega) lo hi

end Tower

end Thin

end BurnsideOdd
