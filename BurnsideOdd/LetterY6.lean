import BurnsideOdd.Rank2P

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace LetterY6

open RankCtx RankR S71 S71b S71c L510 Thin Rank2

variable {α : Type*}

section Defs

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool}

def ThinRN (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) (N : ℕ)
    (tieW : List α → ℕ → Bool) : Prop :=
  ∀ (L M u M' R L' R' Pre : List α), L = [] → L' = [] →
    C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) → C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) →
    C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) →
    C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') →
    C.RightContext θ lam m lo hi (L ++ M) u M' R →
    C.RightContext θ lam m lo hi (L' ++ M) u M' R' →
    Pre ++ (List.replicate N X).flatten = L ++ M ++ u ++ M' → (L ++ M).length ≤ Pre.length →
    ¬ (R = [] ∧ R' = []) → ¬ L510.TwoAfter C θ L M u M' R →
    ((L ++ M).length ∈ C.canCfgW θ lam m (tieW (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L' ++ M).length ∈ C.canCfgW θ lam m (tieW (L' ++ M ++ u ++ (M' ++ R')))
        (L' ++ M ++ u ++ (M' ++ R')))

def ThinLN (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) (N : ℕ)
    (tieW : List α → ℕ → Bool) : Prop :=
  ∀ (L M u M' R L' R' Suf : List α), R = [] → R' = [] →
    C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) → C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) →
    C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) →
    C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') →
    LeftContext C θ lam m lo hi L M u (M' ++ R) → LeftContext C θ lam m lo hi L' M u (M' ++ R') →
    (List.replicate N X).flatten ++ Suf = M ++ u →
    ¬ (L = [] ∧ L' = []) → ¬ L510.TwoBefore C θ L' M u (M' ++ R') →
    ((L ++ M).length ∈ C.canCfgW θ lam m (tieW (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L' ++ M).length ∈ C.canCfgW θ lam m (tieW (L' ++ M ++ u ++ (M' ++ R')))
        (L' ++ M ++ u ++ (M' ++ R')))

def LeftEndN (N : ℕ) (X W : List α) (s a l : ℕ) : Prop :=
  ∃ Suf, (List.replicate N X).flatten ++ Suf = win W s (a + l - s)

def RightEndN (N : ℕ) (X W : List α) (s a e : ℕ) : Prop :=
  ∃ x0, a ≤ x0 ∧ s ≤ x0 ∧ x0 + N * X.length = e ∧
    win W x0 (N * X.length) = (List.replicate N X).flatten

end Defs

structure ThinDataN (C : RankCtx α) (θ : ℕ) (X : List α) (blkP : List α → Prop) (N B : ℕ) : Prop where
  xpos : 0 < X.length
  ble : B ≤ N * X.length
  eltwo : ∀ {W Pre R₀ : List α} {b : ℕ} {v : List α},
    W = Pre ++ (List.replicate N X).flatten ++ R₀ → OccAt C θ W b v → b ≤ Pre.length →
      b + v.length < Pre.length + B
  inside : ∀ {W Pre R₀ : List α} {b : ℕ} {v : List α},
    W = Pre ++ (List.replicate N X).flatten ++ R₀ → OccAt C θ W b v → Pre.length < b →
      b + v.length < Pre.length + N * X.length → False
  after : ∀ {Pre : List α} {e : ℕ}, e ≤ Pre.length + B →
    ∃ Bk Z₀ : List α, blkP Bk ∧ ∀ Q : List α,
      (Pre ++ (List.replicate N X).flatten ++ Q).drop e = Bk ++ (Z₀ ++ Q)
  hat : ∀ {s t : TState ℕ α}, s.InvG C → s.labels.Nodup → t.InvG C → t.labels.Nodup →
    s.Bounded C → ∀ {D : ℕ → Prop} {Z : List α}, PSim C s t D Z → ∀ {γ : List ℕ}, γ.Nodup →
    (∀ a ∈ γ, D a) → ∀ {mm : ℕ}, D mm → mm ∉ γ → (∀ ℓ ∈ γ, Before ℓ mm s.labels) →
    ∀ {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : List α}, s.Occ C mm P₀ x₀ k₀ y₀ S₀ b₀ →
    t.Occ C mm P₀ x₀' k₀' y₀' S₀' b₀' → ∀ {Bk Z₁ Z₂ : List α}, blkP Bk → S₀ = Bk ++ Z₁ →
    S₀' = Bk ++ Z₂ → ∀ {P x k y S b x' k' y' S' b' : List α},
    (s.run C γ).Occ C mm P x k y S b → (t.run C γ).Occ C mm P x' k' y' S' b' →
    x ++ k ++ y = x' ++ k' ++ y' → ∀ {P₁ w₁ S₁ P₂ w₂ S₂ : List α},
    C.HatOcc P (x ++ k ++ y) S P₁ w₁ S₁ → C.HatOcc P (x' ++ k' ++ y') S' P₂ w₂ S₂ → w₂ = w₁

section Words

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α} {N B : ℕ}

theorem thin_bound_gN (hC : C.Axioms) {blkP : List α → Prop} (D : ThinDataN C θ X blkP N B)
    {L M u M' R Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hreg : Pre ++ (List.replicate N X).flatten = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length) :
    ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → b + v.length < (L ++ M ++ u ++ M').length →
      b ≤ Pre.length := by
  intro b v hov hend
  by_contra hbP
  have hA : L ++ M ++ u ++ (M' ++ R) = Pre ++ (List.replicate N X).flatten ++ R := by
    rw [hreg]; simp [List.append_assoc]
  have hlen : (L ++ M ++ u ++ M').length = Pre.length + N * X.length := by
    rw [← hreg, List.length_append, length_flatten_replicate]
  exact D.inside hA hov (by omega) (by omega)

theorem endIn_le_gN (hC : C.Axioms) {blkP : List α → Prop} (D : ThinDataN C θ X blkP N B) {P Q Pre : List α}
    (hreg : Pre ++ (List.replicate N X).flatten = P) (HQ : C.WordHyp θ (P ++ Q)) {c : ℕ}
    (hc : c ∈ (TState.ofWord C θ (P ++ Q)).labels) (hcle : c ≤ Pre.length) :
    EndIn C θ (P ++ Q) P c := by
  obtain ⟨Pc, uc, Sc, h, hPc⟩ := ofWord_label_occ hC HQ hc
  have hW : P ++ Q = Pre ++ (List.replicate N X).flatten ++ Q := by rw [← hreg]
  have ho : OccAt C θ (P ++ Q) c uc := ⟨Pc, Sc, h, hPc⟩
  have h2 := D.eltwo hW ho hcle
  have hPl : P.length = Pre.length + N * X.length := by
    rw [← hreg, List.length_append, length_flatten_replicate]
  have hXl : 0 < X.length := D.xpos
  have hble := D.ble
  refine ⟨uc, Sc, ?_, by omega⟩
  rw [← hPc, h.prefix_eq]; exact h

theorem labels_split_gN (hC : C.Axioms) {blkP : List α → Prop} (D : ThinDataN C θ X blkP N B) {P R R' Pre : List α}
    (H : C.WordHyp θ (P ++ R)) (H' : C.WordHyp θ (P ++ R'))
    (hreg : Pre ++ (List.replicate N X).flatten = P) :
    ∃ W T₁ T₂ : List ℕ, (TState.ofWord C θ (P ++ R)).labels = W ++ T₁ ∧
      (TState.ofWord C θ (P ++ R')).labels = W ++ T₂ ∧
      (∀ i, i ∈ W ↔ i ∈ (TState.ofWord C θ (P ++ R)).labels ∧ i ≤ Pre.length) ∧
      (∀ i ∈ T₁, Pre.length < i) ∧ (∀ i ∈ T₂, Pre.length < i) := by
  classical
  have hPl : P.length = Pre.length + N * X.length := by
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
    exact endIn_le_gN hC D hreg HQ hm hi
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

variable {C : RankCtx α} {N B : ℕ}

theorem side_dir_gN (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ℕ α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup) (hBs : s.Bounded C)
    (hBt : t.Bounded C) {D : ℕ → Prop} {Z : List α} (h : PSim C s t D Z) {W : List ℕ}
    (hWD : ∀ c ∈ W, D c) {ℓ : ℕ} (hℓ : ℓ ∈ W) (hbef : ∀ c ∈ W, c ≠ ℓ → Before c ℓ s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : List α} (ho₀ : s.Occ C ℓ P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ C ℓ P₀ x₀' k₀' y₀' S₀' b₀')
    {θ : ℕ} {X : List α} {blkP : List α → Prop} (Dt : ThinDataN C θ X blkP N B)
    {Bk Z₁ Z₂ : List α} (hBk : blkP Bk)
    (hS₀ : S₀ = Bk ++ Z₁) (hS₀' : S₀' = Bk ++ Z₂)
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
      have hzz := Dt.hat hs hnd ht hndt hBs h hγ hγD (hWD i hℓ) hiγ hbefγ
        ho₀ ho₀' hBk hS₀ hS₀' ho ho' hu hH hH₂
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

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α} {N B : ℕ}

theorem thinR_core_gN [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ) {blkP : List α → Prop} (D : ThinDataN C θ X blkP N B)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) {lo hi : ℕ}
    {L M u M' R R' Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (r1 : C.RightContext θ lam m lo hi (L ++ M) u M' R)
    (r2 : C.RightContext θ lam m lo hi (L ++ M) u M' R')
    (hreg : Pre ++ (List.replicate N X).flatten = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length) (hnT : ¬ L510.TwoAfter C θ L M u M' R) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  classical
  have hC := K₀.ax
  have hXl : 0 < X.length := D.xpos
  have hTB := thin_bound_gN hC D H hl hreg hpre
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
  have hPl : P.length = Pre.length + N * X.length := by
    rw [← hreg, List.length_append, length_flatten_replicate]
  obtain ⟨W, T₁, T₂, l₁, l₂, hWmem, hT₁, hT₂⟩ := labels_split_gN hC D H H' hreg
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
  have hWA : P ++ R = Pre ++ (List.replicate N X).flatten ++ R := by rw [← hreg]
  have hWA' : P ++ R' = Pre ++ (List.replicate N X).flatten ++ R' := by rw [← hreg]
  have hD₁ : ∀ c ∈ W, InX C θ (P ++ R) P c := fun c hc =>
    inX_of_endIn hC H (endIn_le_gN hC D hreg H ((hWmem c).mp hc).1 ((hWmem c).mp hc).2)
  have hD₂ : ∀ c ∈ W, InX C θ (P ++ R') P c := fun c hc =>
    inX_of_endIn hC H' (endIn_le_gN hC D hreg H' (hW₂ c hc) ((hWmem c).mp hc).2)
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
  have hend₀ := D.eltwo hWA (b := ℓ) (v := x₀ ++ k₀ ++ y₀) ⟨P₀, S₀, hlong₀, hP₀⟩
    ((hWmem ℓ).mp hℓW).2
  obtain ⟨Bk, Z₀, hBk, hblk⟩ := D.after (Pre := Pre) (e := ℓ + (x₀ ++ k₀ ++ y₀).length)
    (by omega)
  have hdrop : ∀ {A Q w S : List α}, A = Q ++ w ++ S → S = A.drop (Q ++ w).length := by
    intro A Q w S h; rw [h, List.drop_left]
  have hS₀ : S₀ = Bk ++ (Z₀ ++ R) := by
    rw [hdrop hlong₀.1, ← hblk R, ← hWA, List.length_append, hP₀]
  have hS₀' : S₀' = Bk ++ (Z₀ ++ R') := by
    rw [hdrop hlong₀'.1, ← hblk R', ← hWA', List.length_append, hP₀, ← hu₀]
  have hside : SideEqOn ((TState.ofWord C θ (P ++ R)).sys C) ((TState.ofWord C θ (P ++ R')).sys C)
      (· ∈ W) := by
    intro ρ nρ hρ i hi z B
    constructor
    · exact side_dir_gN K₀ hSτ (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
        (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H') (TState.ofWord_bounded hC H)
        (TState.ofWord_bounded hC H') Hsim hD₁ hℓW hbef₁ ho₀ ho₀' D hBk hS₀ hS₀' nρ hρ hi
    · exact side_dir_gN K₀ hSτ (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H')
        (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H')
        (TState.ofWord_bounded hC H) Hsim' hD₂ hℓW hbef₂ ho₀' ho₀ D hBk hS₀' hS₀ nρ hρ hi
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

theorem thinR_tieC_gN [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ) {blkP : List α → Prop} (D : ThinDataN C θ X blkP N B)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) (lo hi : ℕ) :
    ThinRN C θ lam m lo hi X N (C.tieC θ lam m) := by
  intro L M u M' R L' R' Pre hL hL' H H' hl hl' r1 r2 hreg hpre _ hnT
  subst hL hL'
  exact thinR_core_gN K₀ hSτ D hlam H H' hl hl' r1 r2 hreg hpre hnT

end Core

section Mirror

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α} {N B : ℕ}

theorem thinL_tieC_gN [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    {blkP : List α → Prop} (Di : ThinDataN C θ (winv C.inv X) blkP N B)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) (lo hi : ℕ) :
    ThinLN C θ lam m lo hi X N (C.tieC θ lam m) := by
  intro L M u M' R L' R' Suf hR hR' H H' hl hl' lc1 lc2 hreg _ hnT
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
  have hregi : (winv C.inv M' ++ winv C.inv Suf) ++ (List.replicate N (winv C.inv X)).flatten =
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
  have core := thinR_core_gN K₀ hSτ Di hlam (H₄ L' H') (H₄ L H) (hl₄ L' hl') (hl₄ L hl)
    (rc L' H' lc2) (rc L H lc1) hregi hprei hnTi
  have m₁ := canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H hl
  have m₂ := canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H' hl'
  rw [eA] at m₁ m₂
  have e : (M' ++ []).length = ([] ++ winv C.inv M').length := by simp [winv_length]
  rw [e] at m₁ m₂
  rw [m₁, m₂]
  exact core.symm

end Mirror

section Decide

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool} {N : ℕ}

theorem decide_eqBN (hC : C.Axioms) (K₀ : TC.Std C)
    (hcan : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (hR7 : Right712At C θ lam m lo hi X N) (hL7 : Left712At C θ lam m lo hi X N)
    (htie : L510.TieAgree C θ lam m lo hi tieW) (TR : ThinRN C θ lam m lo hi X N tieW)
    (TL : ThinLN C θ lam m lo hi X N tieW)
    {W W' : List α} {s e s' a : ℕ} {u : List α}
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hw : win W s (e - s) = win W' s' (e - s)) (hs : s ≤ a) (hae : a + u.length ≤ e)
    (he : e ≤ W.length) (he' : s' + (e - s) ≤ W'.length)
    (hL : s < a ∨ (a = 0 ∧ s' = 0))
    (hR : a + u.length < e ∨ (e = W.length ∧ s' + (e - s) = W'.length))
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hLc : (s = 0 ∧ s' = 0) ∨ LeftEndN N X W s a u.length)
    (hRc : (e = W.length ∧ s' + (e - s) = W'.length) ∨ RightEndN N X W s a e)
    (hbR : (e = W.length ∧ s' + (e - s) = W'.length) ∨ TwoAfterW C θ W a e ∨ (s = 0 ∧ s' = 0))
    (hbL : (s = 0 ∧ s' = 0) ∨ TwoBeforeW C θ W' s' (s' + (a - s)) ∨
      (e = W.length ∧ s' + (e - s) = W'.length)) :
    (a ∈ C.canCfgW θ lam m (tieW W) W ↔ s' + (a - s) ∈ C.canCfgW θ lam m (tieW W') W') := by
  revert hbR hbL
  obtain ⟨b0, hb0, hfb0, hlo0, hhi0⟩ := hmeas
  have ho' := ho.transfer hw hs hae he he' hL hR
  have hu : win W a u.length = u := ho.win
  have hu' : win W' (s' + (a - s)) u.length = u := ho'.win
  have hcM := win_congr (j := 0) (m := a - s) hw (by omega) he' (by omega)
  have hcM' := win_congr (j := a + u.length - s) (m := e - (a + u.length)) hw (by omega) he'
    (by omega)
  simp only [Nat.add_zero] at hcM
  rw [show s + (a + u.length - s) = a + u.length by omega,
    show s' + (a + u.length - s) = s' + (a - s) + u.length by omega] at hcM'
  have dec : ∀ (V : List α) (t b : ℕ), win V b u.length = u → t ≤ b → b + u.length ≤ t + (e - s) →
      t + (e - s) ≤ V.length →
      V = V.take t ++ win V t (b - t) ++ u ++ (win V (b + u.length) (t + (e - s) - (b + u.length)) ++
        V.drop (t + (e - s))) := by
    intro V t b hub h1 h2 h3
    have e1 := take_win V t (b - t)
    rw [Nat.add_sub_cancel' h1] at e1
    have e2 := win_drop (W := V) (i := b + u.length) (l := t + (e - s) - (b + u.length)) (by omega)
    rw [Nat.add_sub_cancel' h2] at e2
    rw [e1, e2]
    have e3 := take_win_drop (W := V) (s := b) (e := b + u.length) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, hub] at e3
    exact e3
  have hWd := dec W s a hu hs (by omega) (by omega)
  have hW'd := dec W' s' (s' + (a - s)) hu' (by omega) (by omega) he'
  rw [show s' + (a - s) - s' = a - s by omega, ← hcM,
    show s' + (e - s) - (s' + (a - s) + u.length) = e - (a + u.length) by omega, ← hcM'] at hW'd
  rw [show s + (e - s) = e by omega] at hWd
  set L := W.take s with hLdef
  set M := win W s (a - s) with hMdef
  set M' := win W (a + u.length) (e - (a + u.length)) with hM'def
  set R := W.drop e with hRdef
  set L' := W'.take s' with hL'def
  set R' := W'.drop (s' + (e - s)) with hR'def
  have hLl : L.length = s := by rw [hLdef, List.length_take]; omega
  have hL'l : L'.length = s' := by rw [hL'def, List.length_take]; omega
  have hMl : M.length = a - s := win_length (by omega)
  have hM'l : M'.length = e - (a + u.length) := win_length (by omega)
  have hLM : (L ++ M).length = a := by rw [List.length_append, hLl, hMl]; omega
  have hL'M : (L' ++ M).length = s' + (a - s) := by rw [List.length_append, hL'l, hMl]
  have hX : (L ++ M ++ u ++ M').length = e := by
    simp only [List.length_append]; rw [hLl, hMl, hM'l]; omega
  have hlong : ∀ (V P Q : List α), V = P ++ u ++ Q → OccAt C θ V P.length u →
      C.LongOcc θ V P u Q := by
    intro V P Q hV hoV
    obtain ⟨P₁, Q₁, hl₁, hP₁⟩ := hoV
    have h1 : P₁ = P := by
      rw [← hl₁.prefix_eq, hP₁, hV, List.append_assoc, List.take_left' rfl]
    have h2 : Q₁ = Q := by
      have := hl₁.1.symm.trans hV
      rw [h1] at this
      simpa [List.append_assoc] using this
    rw [← h1, ← h2]
    exact hl₁
  have hlW := hlong W (L ++ M) (M' ++ R) (by rw [hWd]) (by rw [hLM]; exact ho)
  have hlW' := hlong W' (L' ++ M) (M' ++ R') (by rw [hW'd]) (by rw [hL'M]; exact ho')
  have HW : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) := by rw [← hWd]; exact H
  have HW' : C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) := by rw [← hW'd]; exact H'
  have hlW2 : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) := by
    rw [← hWd]; exact hlW
  have hlW2' : C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') := by
    rw [← hW'd]; exact hlW'
  have hMu : win W s (a + u.length - s) = M ++ u := by
    rw [show a + u.length - s = (a - s) + u.length by omega, win_add,
      show s + (a - s) = a by omega, hu]
  clear_value L M M' R L' R'
  have hLs : (s = 0 ∧ s' = 0) → L = [] ∧ L' = [] := fun ⟨h1, h2⟩ =>
    ⟨by rw [hLdef, h1, List.take_zero], by rw [hL'def, h2, List.take_zero]⟩
  have hRe : (e = W.length ∧ s' + (e - s) = W'.length) → R = [] ∧ R' = [] := fun ⟨h1, h2⟩ =>
    ⟨by rw [hRdef, h1, List.drop_length], by rw [hR'def, h2, List.drop_length]⟩
  have regL : LeftEndN N X W s a u.length → ∃ Suf, (List.replicate N X).flatten ++ Suf = M ++ u := by
    rintro ⟨Suf, hSuf⟩
    rw [hMu] at hSuf
    exact ⟨Suf, hSuf⟩
  have regR : RightEndN N X W s a e →
      (∃ Pre, Pre ++ (List.replicate N X).flatten = L ++ M ++ u ++ M' ∧
        (L ++ M).length ≤ Pre.length) ∧
      (∃ Pre, Pre ++ (List.replicate N X).flatten = L' ++ M ++ u ++ M' ∧
        (L' ++ M).length ≤ Pre.length) := by
    rintro ⟨x0, hax, hsx, hxe, hX8⟩
    have hPuM : (L ++ M) ++ u ++ M' = W.take e := by
      rw [hWd]
      rw [show L ++ M ++ u ++ (M' ++ R) = ((L ++ M) ++ u ++ M') ++ R by
        simp only [List.append_assoc]]
      rw [List.take_left' (by rw [hX])]
    have hPuM' : (L' ++ M) ++ u ++ M' = W'.take (s' + (e - s)) := by
      rw [hW'd]
      rw [show L' ++ M ++ u ++ (M' ++ R') = ((L' ++ M) ++ u ++ M') ++ R' by
        simp only [List.append_assoc]]
      rw [List.take_left' (by simp only [List.length_append]; rw [hL'l, hMl, hM'l]; omega)]
    have hX8' : win W' (s' + (x0 - s)) (N * X.length) = (List.replicate N X).flatten := by
      rw [← hX8]
      have := win_congr (j := x0 - s) (m := N * X.length) hw (by omega) he' (by omega)
      rw [show s + (x0 - s) = x0 by omega] at this
      exact this.symm
    have hreg : W.take x0 ++ (List.replicate N X).flatten = (L ++ M) ++ u ++ M' := by
      rw [hPuM, ← hX8, take_win, hxe]
    have hreg' : W'.take (s' + (x0 - s)) ++ (List.replicate N X).flatten =
        (L' ++ M) ++ u ++ M' := by
      have hxe' : s' + (x0 - s) + N * X.length = s' + (e - s) := by omega
      have t := take_win W' (s' + (x0 - s)) (N * X.length)
      rw [hX8', hxe'] at t
      rw [hPuM']; exact t
    have l1 : (W.take x0).length = x0 := by rw [List.length_take]; omega
    have l2 : (W'.take (s' + (x0 - s))).length = s' + (x0 - s) := by
      rw [List.length_take]; omega
    have l3 : (L ++ M).length ≤ (W.take x0).length := by rw [l1, hLM]; exact hax
    have l4 : (L' ++ M).length ≤ (W'.take (s' + (x0 - s))).length := by rw [l2, hL'M]; omega
    exact ⟨⟨W.take x0, hreg, l3⟩, ⟨W'.take (s' + (x0 - s)), hreg', l4⟩⟩
  have hLctx : (L = [] ∧ L' = []) ∨ (LeftContext C θ lam m lo hi L M u (M' ++ R) ∧
      LeftContext C θ lam m lo hi L' M u (M' ++ R')) := by
    rcases hLc with h | h
    · exact Or.inl (hLs h)
    · obtain ⟨Suf, hSuf⟩ := regL h
      exact Or.inr ⟨hL7 L M u (M' ++ R) Suf HW (by simpa only [List.append_assoc] using hlW2)
        ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hSuf,
        hL7 L' M u (M' ++ R') Suf HW' (by simpa only [List.append_assoc] using hlW2')
        ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hSuf⟩
  have hRctx : (R = [] ∧ R' = []) ∨ (C.RightContext θ lam m lo hi (L ++ M) u M' R ∧
      C.RightContext θ lam m lo hi (L' ++ M) u M' R') := by
    rcases hRc with h | h
    · exact Or.inl (hRe h)
    · obtain ⟨⟨Pre, hreg, hpre⟩, ⟨Pre', hreg', hpre'⟩⟩ := regR h
      exact Or.inr ⟨hR7 _ u M' R _ HW hlW2 ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hreg hpre,
        hR7 _ u M' R' _ HW' hlW2' ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hreg' hpre'⟩
  have hTA : TwoAfterW C θ W a e → L510.TwoAfter C θ L M u M' R := by
    rintro ⟨q, j, hq, hj, v, S', hv, hlt⟩
    refine ⟨q, j, ?_, ?_, v, S', ?_, ?_⟩
    · rw [← hWd, hLM]; exact hq
    · rw [← hWd]; exact hj
    · rw [← hWd]; exact hv
    · rw [hX]; exact hlt
  have hTB : TwoBeforeW C θ W' s' (s' + (a - s)) → L510.TwoBefore C θ L' M u (M' ++ R') := by
    rintro ⟨p, p₂, hp, hp₂, hlt⟩
    have e : L' ++ M ++ u ++ (M' ++ R') = W' := hW'd.symm
    refine ⟨p, p₂, ?_, ?_, ?_⟩
    · rw [e, hL'M]; exact hp
    · rw [e]; exact hp₂
    · rw [hL'l]; exact hlt
  intro hbR hbL
  have key : (L ++ M).length ∈ C.canCfgW θ lam m (tieW (L ++ M ++ u ++ (M' ++ R)))
      (L ++ M ++ u ++ (M' ++ R)) ↔ (L' ++ M).length ∈ C.canCfgW θ lam m
        (tieW (L' ++ M ++ u ++ (M' ++ R'))) (L' ++ M ++ u ++ (M' ++ R')) := by
    by_cases hok : ((R = [] ∧ R' = []) ∨ L510.TwoAfter C θ L M u M' R) ∧
        ((L = [] ∧ L' = []) ∨ L510.TwoBefore C θ L' M u (M' ++ R'))
    · have ht := htie L M u M' R L' R' HW HW' hlW2 hlW2' hLctx hRctx hok
      refine L510.decide_local (lo := lo) (hi := hi) K₀ hcan htri HW HW' hlW2 hlW2' ?_ ?_ ht
      · rcases hok.1 with h | h
        · exact Or.inl h
        · rcases hRctx with h' | ⟨h1, -⟩
          · exact Or.inl h'
          · exact Or.inr ⟨h1, h⟩
      · rcases hok.2 with h | h
        · exact Or.inl h
        · rcases hLctx with h' | ⟨-, h2⟩
          · exact Or.inl h'
          · exact Or.inr ⟨h2, h⟩
    · rcases not_and_or.mp hok with hno | hno
      · obtain ⟨hne, hnT⟩ := not_or.mp hno
        have hL0 : L = [] ∧ L' = [] := by
          rcases hbR with h | h | h
          · exact absurd (hRe h) hne
          · exact absurd (hTA h) hnT
          · exact hLs h
        obtain ⟨r1, r2⟩ : C.RightContext θ lam m lo hi (L ++ M) u M' R ∧
            C.RightContext θ lam m lo hi (L' ++ M) u M' R' := by
          rcases hRctx with h | h
          · exact absurd h hne
          · exact h
        have hRE : RightEndN N X W s a e := by
          rcases hRc with h | h
          · exact absurd (hRe h) hne
          · exact h
        obtain ⟨⟨Pre, hreg, hpre⟩, -⟩ := regR hRE
        exact TR L M u M' R L' R' Pre hL0.1 hL0.2 HW HW' hlW2 hlW2' r1 r2 hreg hpre hne hnT
      · obtain ⟨hne, hnT⟩ := not_or.mp hno
        have hR0 : R = [] ∧ R' = [] := by
          rcases hbL with h | h | h
          · exact absurd (hLs h) hne
          · exact absurd (hTB h) hnT
          · exact hRe h
        obtain ⟨l1, l2⟩ : LeftContext C θ lam m lo hi L M u (M' ++ R) ∧
            LeftContext C θ lam m lo hi L' M u (M' ++ R') := by
          rcases hLctx with h | h
          · exact absurd h hne
          · exact h
        have hLE : LeftEndN N X W s a u.length := by
          rcases hLc with h | h
          · exact absurd (hLs h) hne
          · exact h
        obtain ⟨Suf, hSuf⟩ := regL hLE
        exact TL L M u M' R L' R' Suf hR0.1 hR0.2 HW HW' hlW2 hlW2' l1 l2 hSuf hne hnT
  rw [← hWd, ← hW'd, hLM, hL'M] at key
  exact key

end Decide

end LetterY6

end BurnsideOdd
