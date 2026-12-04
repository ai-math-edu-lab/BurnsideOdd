import BurnsideOdd.FracShapeB
import BurnsideOdd.Rank2

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open L510 RankR S71c

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {tieW : List α → ℕ → Bool}
  {X : List α} {Bd : List α → List α → Prop}

structure Blocker (C : RankCtx α) (Bd : List α → List α → Prop) : Prop where
  gap : ∀ {s t : TState ℕ α}, s.InvG C → t.InvG C →
    ∀ {a₀ : ℕ} {P x k y x' k' y' M₁ M₂ Z₁ Z₂ c c' : List α}, Bd M₁ M₂ →
    s.Occ C a₀ P x k y (M₁ ++ M₂ ++ Z₁) c → t.Occ C a₀ P x' k' y' (M₁ ++ M₂ ++ Z₂) c' →
    x ++ k ++ y = x' ++ k' ++ y' →
    ∃ W, (s.step C a₀).word = W ++ M₂ ++ Z₁ ∧ (t.step C a₀).word = W ++ M₂ ++ Z₂
  iso : ∀ {s : TState ℕ α}, s.InvG C → s.labels.Nodup → ∀ {q j : ℕ}, succOf q s.labels = some j →
    ∀ {Pq xq kq yq Sq bq Pm xm km ym Sm bm M₁ M₂ : List α},
    s.Occ C q Pq xq kq yq Sq bq → s.Occ C j Pm xm km ym Sm bm → Bd M₁ M₂ →
    Sq = (M₁ ++ M₂) ++ ((xm ++ km ++ ym) ++ Sm) →
    ∀ {P' x' k' y' S' b' : List α}, (s.step C j).Occ C q P' x' k' y' S' b' → y' = yq
theorem left_phaseB (K : TC.Std C) {s t : TState ℕ α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hsort : s.labels.Pairwise (· < ·)) (ht : t.InvG C) (hndt : t.labels.Nodup)
    (hsortt : t.labels.Pairwise (· < ·)) {D : ℕ → Prop} {Z : List α} (h : PSim C s t D Z)
    {γ : List ℕ} {a₀ : ℕ} (hγ : γ.Nodup) (hγD : ∀ a ∈ γ, D a) (ha₀D : D a₀)
    (hγa : ∀ a ∈ γ, a < a₀)
    {P x k y P' x' k' y' M₁ M₂ Z₁ Z₂ c c' : List α} (BI : Blocker C Bd) (hb : Bd M₁ M₂)
    (ho : s.Occ C a₀ P x k y (M₁ ++ M₂ ++ Z₁) c)
    (ho' : t.Occ C a₀ P' x' k' y' (M₁ ++ M₂ ++ Z₂) c') :
    ∃ W, (s.run C (γ ++ [a₀])).word = W ++ M₂ ++ Z₁ ∧
      (t.run C (γ ++ [a₀])).word = W ++ M₂ ++ Z₂ := by
  have ha₀γ : a₀ ∉ γ := fun hm => absurd (hγa a₀ hm) (lt_irrefl a₀)
  have ha₀s : a₀ ∈ s.labels := occAux_mem _ _ _ ho
  obtain ⟨Z', h'⟩ := psim_run K γ hs hnd ht hndt h hγ hγD
    (fun a ha => ⟨a₀, ha₀D, ha₀γ, TC.before_of_lt _ hsort ((h.mem a (hγD a ha)).1) ha₀s
      (hγa a ha)⟩)
  obtain ⟨P₁, x₁, c₁, ho₁, -⟩ := run_keep_right_occ K γ s hs hnd hsort hγa ho
  obtain ⟨-, x₂, k₂, y₂, S₂, c₂, ho₂, hu₂⟩ := h'.occ a₀ ⟨ha₀D, ha₀γ⟩ P₁ x₁ k y _ c₁ ho₁
  obtain ⟨P₃, x₃, c₃, ho₃, -⟩ := run_keep_right_occ K γ t ht hndt hsortt hγa ho'
  obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax ho₂ ho₃
  subst eP ex ek ey eS
  obtain ⟨W, e₁, e₂⟩ := BI.gap (TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs)
    (TState.invG_run K.ax K.S1 K.Sle K.τS γ t ht) hb ho₁ ho₂ hu₂
  refine ⟨W, ?_, ?_⟩
  · rw [TC.run_append]
    exact e₁
  · rw [TC.run_append]
    exact e₂

theorem left_phase_ofWordB (hC : C.Axioms) {θ : ℕ} {A A' Z R₁ R₂ : List α} (hA : A = Z ++ R₁)
    (hA' : A' = Z ++ R₂) (H₁ : C.WordHyp θ A) (H₂ : C.WordHyp θ A') {γ : List ℕ} {a₀ : ℕ}
    (hγ : γ.Nodup) (hγl : ∀ a ∈ γ, a ∈ (TState.ofWord C θ A).labels ∧ a < a₀)
    (ha₀ : a₀ ∈ (TState.ofWord C θ A).labels)
    (hend : ∀ P x k y S b, (TState.ofWord C θ A).Occ C a₀ P x k y S b →
      (P ++ (x ++ k ++ y)).length < Z.length)
    {P x k y P' x' k' y' M₁ M₂ Z₁ Z₂ c c' : List α} (BI : Blocker C Bd) (hb : Bd M₁ M₂)
    (ho : (TState.ofWord C θ A).Occ C a₀ P x k y (M₁ ++ M₂ ++ Z₁) c)
    (ho' : (TState.ofWord C θ A').Occ C a₀ P' x' k' y' (M₁ ++ M₂ ++ Z₂) c') :
    ∃ W, ((TState.ofWord C θ A).run C (γ ++ [a₀])).word = W ++ M₂ ++ Z₁ ∧
      ((TState.ofWord C θ A').run C (γ ++ [a₀])).word = W ++ M₂ ++ Z₂ := by
  subst hA hA'
  have K : TC.Std C := ⟨hC, H₁.S_pos, H₁.S_le, H₁.τ_le⟩
  have hs := TState.ofWord_invG hC H₁
  have hnd := TState.ofWord_nodup hC H₁
  have hsort := TState.ofWord_sorted hC H₁
  have h0 := psim_ofWord hC H₁ H₂
  have hD : ∀ a ∈ γ, InX C θ (Z ++ R₁) Z a := by
    intro a ha
    obtain ⟨hal, hac⟩ := hγl a ha
    refine ⟨hal, fun P₁ x₁ k₁ y₁ S₁ b₁ h₁ => ?_⟩
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs ha₀
    have e1 := TC.occ_end_before K hs hnd (TC.before_of_lt _ hsort hal ha₀ hac) h₁ h₂
    have e2 := hend P₂ x₂ k₂ y₂ S₂ b₂ h₂
    simp only [List.length_append] at e1 e2 ⊢
    omega
  exact left_phaseB K hs hnd hsort (TState.ofWord_invG hC H₂) (TState.ofWord_nodup hC H₂)
    (TState.ofWord_sorted hC H₂) h0 hγ hD ⟨ha₀, hend⟩ (fun a ha => (hγl a ha).2) BI hb ho ho'

theorem c3_left_endB (hcom : CommonLt2 C θ X) (hXl : 0 < X.length) {L R : List α} {N : ℕ}
    (hN : 10 ≤ N)
    (H : C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R)) {a : ℕ}
    (ha8 : a < L.length + 8 * X.length) {P x k y S b : List α}
    (ho : (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).Occ C a P x k y S b)
    (hC : C.Axioms) :
    (P ++ (x ++ k ++ y)).length < L.length + 10 * X.length := by
  obtain ⟨hP, hl⟩ := TState.ofWord_occ hC H ho
  have hoc : OccAt C θ (L ++ (List.replicate N X).flatten ++ R) a (x ++ k ++ y) := ⟨P, S, hl, hP⟩
  by_contra hc
  have := hcom (L ++ (List.replicate N X).flatten ++ R) L R N a (max a L.length)
    (L.length + 10 * X.length) (x ++ k ++ y) rfl hoc (le_max_left _ _) (le_max_right _ _)
    (by omega) (by simp only [List.length_append] at hc ⊢; omega)
    (by have : 10 * X.length ≤ N * X.length := Nat.mul_le_mul_right _ hN; omega)
  omega

theorem c3_left_occB (BI : Blocker C Bd) (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {γ : List ℕ}
    (hγs : γ.Pairwise (· < ·)) (hγl : ∀ ρ ∈ γ, ρ ∈ (TState.ofWord C θ A).labels) {a : ℕ}
    (haγ : ∀ ρ ∈ γ, a < ρ) {P x k y S b : List α}
    (h : (TState.ofWord C θ A).Occ C a P x k y S b)
    (hsep : ∀ ρ ∈ γ, (P ++ (x ++ k ++ y)).length ≤ ρ ∧ ∃ M₁ M₂, Bd M₁ M₂ ∧
      (A.take ρ).drop (P ++ (x ++ k ++ y)).length = M₁ ++ M₂) :
    ∃ S' b', ((TState.ofWord C θ A).run C γ.reverse).Occ C a P x k y S' b' := by
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hsort := TState.ofWord_sorted hC H
  have hγnd : γ.Nodup := hγs.imp (fun h => Nat.ne_of_lt h)
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ h
  have hbl := (hC.root_primitive b hbr).length_pos
  have hbk : b.length ≤ k.length := by
    have : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hyeq : ∀ {y' b' : List α}, FracPower b' (x ++ k ++ y') → b'.length = b.length →
      y'.length = y.length → y' = y := by
    intro y' b' hf' hb' hl
    exact frac_tail_eq hf' hfb (by omega) hb'.symm (by rw [hb']; omega) hl
  obtain ⟨y', S', b', h', hb'⟩ := run_keep_left_occ K γ.reverse _ hs hnd hsort
    (fun ρ hρ => haγ ρ (List.mem_reverse.mp hρ)) h
  obtain ⟨-, -, hfb', -⟩ := occAux_data _ _ _ h'
  suffices hy : y' = y by
    subst hy
    exact ⟨S', b', h'⟩
  by_cases hsucc : ∃ ρ ∈ γ, succOf a (TState.ofWord C θ A).labels = some ρ
  · obtain ⟨ρ, hρ, hsρ⟩ := hsucc
    have hmin : ∀ c ∈ γ, ρ ≤ c := fun c hc =>
      succOf_sorted_le _ hsort hsρ c (hγl c hc) (haγ c hc)
    obtain ⟨γ₂, rfl⟩ : ∃ γ₂, γ = ρ :: γ₂ := by
      cases γ with
      | nil => simp at hρ
      | cons ρ' γ₂ =>
        refine ⟨γ₂, ?_⟩
        have h1 := hmin ρ' (by simp)
        rcases List.mem_cons.mp hρ with e | e
        · rw [e]
        · have := (List.pairwise_cons.mp hγs).1 ρ e
          omega
    have hργ₂ : ρ ∉ γ₂ := (List.nodup_cons.mp hγnd).1
    have hγ₂nd : γ₂.reverse.Nodup := List.nodup_reverse.mpr (List.nodup_cons.mp hγnd).2
    have hγ₂ρ : ∀ c ∈ γ₂, ρ < c := (List.pairwise_cons.mp hγs).1
    rw [List.reverse_cons, TC.run_append] at h'
    have ht₀ := TState.invG_run K.ax K.S1 K.Sle K.τS γ₂.reverse _ hs
    have hnd₀ := TState.labels_run_nodup C γ₂.reverse _ hnd
    have hsort₀ := sorted_run (C := C) γ₂.reverse _ hsort
    have haγ₂ : a ∉ γ₂.reverse := fun hm =>
      absurd (haγ a (List.mem_cons_of_mem _ (List.mem_reverse.mp hm))) (lt_irrefl a)
    obtain ⟨P₁, x₁, y₁, S₁, b₁, h₁, hb₁, -, -, -, hey⟩ :=
      TState.occ_run K.ax K.S1 K.Sle K.τS hγ₂nd haγ₂ _ hs h
    have hy₁ : y₁.length = y.length := hey (fun ℓ hℓ e => by
      rw [hsρ] at e
      cases e
      exact hργ₂ (List.mem_reverse.mp hℓ))
    obtain ⟨y₂, S₂, b₂, h₂, hb₂⟩ := run_keep_left_occ K γ₂.reverse _ hs hnd hsort
      (fun c hc => haγ c (List.mem_cons_of_mem _ (List.mem_reverse.mp hc))) h
    obtain ⟨-, -, -, ey, -, -⟩ := TState.occ_unique K.ax h₁ h₂
    obtain ⟨-, -, hfb₂, -⟩ := occAux_data _ _ _ h₂
    have hy₂ : y₂ = y := hyeq hfb₂ hb₂ (by rw [← ey, hy₁])
    subst hy₂
    have hρs : ρ ∈ (TState.ofWord C θ A).labels := hγl ρ (by simp)
    obtain ⟨Pρ, xρ, kρ, yρ, Sρ, bρ, hoρ⟩ := TState.occ_exists hs hρs
    obtain ⟨yρ', Sρ', bρ', hoρ', -⟩ := run_keep_left_occ K γ₂.reverse _ hs hnd hsort
      (fun c hc => hγ₂ρ c (List.mem_reverse.mp hc)) hoρ
    have hPρ : Pρ = A.take ρ := by
      obtain ⟨hl, hlong⟩ := TState.ofWord_occ hC H hoρ
      rw [← hl, hlong.prefix_eq]
    have haρ : a < ρ := haγ ρ (by simp)
    have hsucc₀ : succOf a ((TState.ofWord C θ A).run C γ₂.reverse).labels = some ρ := by
      apply succOf_sorted _ hsort₀ (occAux_mem _ _ _ h₂) (occAux_mem _ _ _ hoρ') haρ
      intro c hc hac
      have hc' := ((TC.mem_labels_run C γ₂.reverse _ hnd).mp hc).1
      exact succOf_sorted_le _ hsort hsρ c hc' hac
    obtain ⟨hend, M₁, M₂, hbd, hsepM⟩ := hsep ρ (by simp)
    have hw₁ := TState.occ_word h₂
    have hw₂ := TState.occ_word hoρ'
    have hpre : P ++ (x ++ k ++ y₂) <+: Pρ := by
      have p1 : P ++ (x ++ k ++ y₂) <+: ((TState.ofWord C θ A).run C γ₂.reverse).word := by
        rw [hw₁]
        exact List.prefix_append _ _
      have p2 : Pρ <+: ((TState.ofWord C θ A).run C γ₂.reverse).word := by
        rw [hw₂, List.append_assoc]
        exact List.prefix_append _ _
      apply List.prefix_of_prefix_length_le p1 p2
      rw [hPρ, List.length_take]
      have : ρ ≤ A.length := by
        obtain ⟨hl, hlong⟩ := TState.ofWord_occ hC H hoρ
        have := congrArg List.length hlong.1
        simp only [List.length_append] at this
        omega
      omega
    obtain ⟨Mρ, hMρ⟩ := hpre
    have hS : S₂ = Mρ ++ ((xρ ++ kρ ++ yρ') ++ Sρ') := by
      have e : (P ++ (x ++ k ++ y₂)) ++ S₂ = (P ++ (x ++ k ++ y₂)) ++
          (Mρ ++ ((xρ ++ kρ ++ yρ') ++ Sρ')) := by
        rw [← hw₁, hw₂, ← hMρ]
        simp only [List.append_assoc]
      exact List.append_cancel_left e
    have hMρ' : Mρ = (A.take ρ).drop (P ++ (x ++ k ++ y₂)).length := by
      rw [← hPρ, ← hMρ, List.drop_left]
    rw [hMρ', hsepM] at hS
    exact BI.iso ht₀ hnd₀ hsucc₀ h₂ hoρ' hbd hS h'
  · push Not at hsucc
    obtain ⟨P₁, x₁, y₁, S₁, b₁, h₁, hb₁, -, -, -, hey⟩ := TState.occ_run K.ax K.S1 K.Sle K.τS
      (List.nodup_reverse.mpr hγnd)
      (fun hm => absurd (haγ a (List.mem_reverse.mp hm)) (lt_irrefl a)) _ hs h
    have hy₁ : y₁.length = y.length := hey (fun ℓ hℓ e => hsucc ℓ (List.mem_reverse.mp hℓ) e)
    obtain ⟨-, -, -, ey, -, -⟩ := TState.occ_unique K.ax h₁ h'
    exact hyeq hfb' hb' (by rw [← ey, hy₁])

theorem c3_phaseRB (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (BI : Blocker C Bd) (hXl : 0 < X.length) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    (D : DecLoc C θ lam m tieW L X R N₁) (h3 : Case3 C θ L X R N₁)
    {U B₁ B₂ V : List α} (hUV : X ++ X = U ++ (B₁ ++ B₂) ++ V)
    (hbi : ∀ A B, Bd (A ++ winv C.inv B₂) (winv C.inv B₁ ++ B)) :
    ∃ T : List α, ∀ N, N₁ + 30 ≤ N →
      ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
        (gR C θ lam m tieW L X R N).reverse).word =
        L ++ (List.replicate (N - 14) X).flatten ++ U ++ B₁ ++ T := by
  have hww := winv_winv hC.inv_inv
  set Nr := N₁ + 30 with hNr
  have hX4 : ∀ M, (List.replicate (4 + M) X).flatten =
      (U ++ (B₁ ++ B₂) ++ V) ++ (U ++ (B₁ ++ B₂) ++ V) ++
        (List.replicate M X).flatten := by
    intro M
    rw [flatten_replicate_add, show (List.replicate 4 X).flatten = (X ++ X) ++ (X ++ X) by
      simp [List.append_assoc], hUV]
  have hRlab : ∀ N, N₁ ≤ N → ∀ b ∈ gR C θ lam m tieW L X R N,
      b ∈ (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).labels ∧
        L.length + (N - 9) * X.length ≤ b := by
    intro N hN b hb
    unfold gR at hb
    rw [List.mem_filter] at hb
    exact ⟨mem_labels_of_canCfg hb.1, by simpa using hb.2⟩
  have hRsort : ∀ N, N₁ ≤ N → (gR C θ lam m tieW L X R N).Pairwise (· < ·) := fun N hN =>
    (canCfgW_sorted hC (HA N hN) _ _ _).filter _
  have hshift : ∀ N, Nr ≤ N → (gR C θ lam m tieW L X R N).map
      (fun b => b - (N - Nr) * X.length) = gR C θ lam m tieW L X R Nr := by
    intro N hN
    have eBase : 9 + (N - 9) = N := by omega
    have eBaser : 9 + (Nr - 9) = Nr := by omega
    have hnc : L.length + (N - 9) * X.length + 0 ∉
        cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R) := by
      intro hm
      obtain ⟨u, hu⟩ := OccAt.of_label hC (HA N (by omega)) (mem_labels_of_canCfg hm)
      exact h3 N (N - 9) 0 u (by omega) (by omega) (by omega) hXl hu
    have hmul : (N - Nr) * X.length ≤ (N - 9) * X.length := Nat.mul_le_mul_right _ (by omega)
    have := gammaR_eq hC D HA (i := 9) (j := N - 9) (J := Nr - 9) (e := 0) (by omega) (by omega)
      (by omega) (by rw [eBase]; exact hnc) (g := fun b => b - (N - Nr) * X.length)
      (fun b hb => by
        rw [show N - 9 - (Nr - 9) = N - Nr by omega]
        omega)
    rw [eBase, eBaser] at this
    exact this
  have hmir : ∀ N, Nr ≤ N → ∀ b ∈ gR C θ lam m tieW L X R N,
      mirLab C θ (L ++ (List.replicate Nr X).flatten ++ R) (b - (N - Nr) * X.length) =
        mirLab C θ (L ++ (List.replicate N X).flatten ++ R) b := by
    intro N hN b hb
    obtain ⟨hbl, hbge⟩ := hRlab N (by omega) b hb
    obtain ⟨Pb, ub, Sb, hl, hPb⟩ := ofWord_label_occ hC (HA N (by omega)) hbl
    rw [split_pow L X R (N := N) (a := N - 14) (b := 14) (by omega)] at hl
    have hR₁ : (L ++ (List.replicate (N - 14) X).flatten).length =
        L.length + (N - 14) * X.length := by
      simp only [List.length_append, length_flatten_replicate]
    have hm1 : (N - 14) * X.length + 5 * X.length ≤ (N - 9) * X.length := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨P', hl', hP'⟩ := longOcc_common_suffix (L' := L ++ (List.replicate (Nr - 14) X).flatten)
      hC hl (by rw [hR₁]; omega)
    rw [← split_pow L X R (N := Nr) (a := Nr - 14) (b := 14) (by omega)] at hl'
    rw [← split_pow L X R (N := N) (a := N - 14) (b := 14) (by omega)] at hl
    have hR₂ : (L ++ (List.replicate (Nr - 14) X).flatten).length =
        L.length + (Nr - 14) * X.length := by
      simp only [List.length_append, length_flatten_replicate]
    have e1 : (N - 14) * X.length = (Nr - 14) * X.length + (N - Nr) * X.length := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hpos : b - (N - Nr) * X.length = P'.length := by
      rw [hR₁, hR₂] at hP'
      omega
    rw [hpos, mirLab_eq hl', ← hPb, mirLab_eq hl]
  by_cases hE : gR C θ lam m tieW L X R Nr = []
  ·
    refine ⟨B₂ ++ V ++ (U ++ (B₁ ++ B₂) ++ V) ++ (List.replicate 10 X).flatten ++ R,
      fun N hN => ?_⟩
    have hEN : gR C θ lam m tieW L X R N = [] := by
      have := hshift N hN
      rw [hE] at this
      exact List.map_eq_nil_iff.mp this
    rw [hEN, List.reverse_nil]
    show (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).word = _
    rw [TState.ofWord_word, split_pow L X R (N := N) (a := N - 14) (b := 14) (by omega),
      show (14 : ℕ) = 4 + 10 from rfl, hX4]
    simp only [List.append_assoc]
  · obtain ⟨ρr, tr, hρtr⟩ : ∃ ρr tr, gR C θ lam m tieW L X R Nr = ρr :: tr := by
      cases h : gR C θ lam m tieW L X R Nr with
      | nil => exact absurd h hE
      | cons ρr tr => exact ⟨ρr, tr, rfl⟩
    have key : ∀ N, Nr ≤ N → ∃ W',
        ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
          (gR C θ lam m tieW L X R N).reverse).word =
          winv C.inv (W' ++ (winv C.inv B₁ ++ winv C.inv U) ++
            winv C.inv (L ++ (List.replicate (N - 14) X).flatten)) ∧
        ((TState.ofWord C θ (winv C.inv (L ++ (List.replicate Nr X).flatten ++ R))).run C
          ((gR C θ lam m tieW L X R Nr).reverse.map
            (mirLab C θ (L ++ (List.replicate Nr X).flatten ++ R)))).word =
          W' ++ (winv C.inv B₁ ++ winv C.inv U) ++
            winv C.inv (L ++ (List.replicate (Nr - 14) X).flatten) := by
      intro N hN
      have HN := HA N (by omega)
      have HNr := HA Nr (by omega)
      have HiN := wordHyp_winv hC hcan HN
      have HiNr := wordHyp_winv hC hcan HNr
      obtain ⟨ρ, t, hρt, hgρ, hgt⟩ := List.map_eq_cons_iff.mp ((hshift N hN).trans hρtr)
      have hsortN := hRsort N (by omega)
      rw [hρt] at hsortN
      have hρlbl := hRlab N (by omega) ρ (by rw [hρt]; simp)
      have hρrlab := hRlab Nr (by omega) ρr (by rw [hρtr]; simp)
      have hlistN : (gR C θ lam m tieW L X R N).reverse.map
          (mirLab C θ (L ++ (List.replicate N X).flatten ++ R)) =
          t.reverse.map (mirLab C θ (L ++ (List.replicate N X).flatten ++ R)) ++
            [mirLab C θ (L ++ (List.replicate N X).flatten ++ R) ρ] := by
        rw [hρt, List.reverse_cons, List.map_append]
        rfl
      have hlistNr : (gR C θ lam m tieW L X R Nr).reverse.map
          (mirLab C θ (L ++ (List.replicate Nr X).flatten ++ R)) =
          t.reverse.map (mirLab C θ (L ++ (List.replicate N X).flatten ++ R)) ++
            [mirLab C θ (L ++ (List.replicate N X).flatten ++ R) ρ] := by
        rw [hρtr, List.reverse_cons, List.map_append, ← hgt, ← hgρ, List.map_reverse,
          List.map_reverse, List.map_map]
        congr 1
        · congr 1
          apply List.map_congr_left
          intro b hb
          exact hmir N hN b (by rw [hρt]; exact List.mem_cons_of_mem _ hb)
        · simp only [List.map_cons, List.map_nil]
          rw [hmir N hN ρ (by rw [hρt]; simp)]
      obtain ⟨Pρ, xρ, kρ, yρ, Sρ, bρ, hoρ⟩ := TState.occ_exists (TState.ofWord_invG hC HN) hρlbl.1
      obtain ⟨hPρl, hlongρ⟩ := TState.ofWord_occ hC HN hoρ
      have hPρ : Pρ = (L ++ (List.replicate N X).flatten ++ R).take ρ := by
        rw [← hPρl, hlongρ.prefix_eq]
      obtain ⟨Pρr, xρr, kρr, yρr, Sρr, bρr, hoρr⟩ :=
        TState.occ_exists (TState.ofWord_invG hC HNr) hρrlab.1
      obtain ⟨hPρrl, hlongρr⟩ := TState.ofWord_occ hC HNr hoρr
      have hPρr : Pρr = (L ++ (List.replicate Nr X).flatten ++ R).take ρr := by
        rw [← hPρrl, hlongρr.prefix_eq]
      have eTop : ∀ M, 14 ≤ M → L ++ (List.replicate M X).flatten ++ R =
          (L ++ (List.replicate (M - 14) X).flatten) ++
            ((U ++ (B₁ ++ B₂) ++ V) ++
              (U ++ (B₁ ++ B₂) ++ V) ++
              ((List.replicate 10 X).flatten ++ R)) := by
        intro M hM
        rw [split_pow L X R (N := M) (a := M - 14) (b := 14) (by omega), show (14 : ℕ) = 4 + 10 from rfl, hX4]
        simp only [List.append_assoc]
      have hlenU : (U ++ (B₁ ++ B₂) ++ V).length = 2 * X.length := by
        have := congrArg List.length hUV
        simp only [List.length_append] at this ⊢
        omega
      have hblk : ∀ M (c : ℕ), 14 ≤ M →
          L.length + (M - 10) * X.length ≤ c →
          (L ++ (List.replicate M X).flatten ++ R).take c =
            (L ++ (List.replicate (M - 14) X).flatten) ++
              ((U ++ (B₁ ++ B₂) ++ V) ++
                (U ++ (B₁ ++ B₂) ++ V) ++
                ((List.replicate 10 X).flatten ++ R).take (c - (L.length + (M - 10) * X.length))) := by
        intro M c hM hc
        have hl1 : (L ++ (List.replicate (M - 14) X).flatten).length =
            L.length + (M - 14) * X.length := by
          simp only [List.length_append, length_flatten_replicate]
        have eMid : (M - 10) * X.length = (M - 14) * X.length + 4 * X.length := by
          rw [← Nat.add_mul]
          congr 1
          omega
        have hBB : ((U ++ (B₁ ++ B₂) ++ V) ++
            (U ++ (B₁ ++ B₂) ++ V)).length = 4 * X.length := by
          rw [List.length_append, hlenU]
          ring
        rw [eTop M hM, take_append_ge _ _ (by rw [hl1]; omega), hl1,
          take_append_ge _ _ (by rw [hBB]; omega), hBB]
        congr 3
        omega
      have hmBase : ∀ M, 14 ≤ M → (M - 10) * X.length + X.length ≤ (M - 9) * X.length := by
        intro M hM
        rw [show (M - 9) * X.length = (M - 10) * X.length + X.length by
          rw [show M - 9 = (M - 10) + 1 by omega, Nat.add_mul, Nat.one_mul]]
      have hoff : ρr - (L.length + (Nr - 10) * X.length) = ρ - (L.length + (N - 10) * X.length) := by
        have e1 : (N - 10) * X.length = (Nr - 10) * X.length + (N - Nr) * X.length := by
          rw [← Nat.add_mul]
          congr 1
          omega
        have := hmBase N (by omega)
        rw [← hgρ]
        have := hρlbl.2
        have : (N - Nr) * X.length ≤ (N - 9) * X.length := Nat.mul_le_mul_right _ (by omega)
        omega
      have hPρb := hblk N ρ (by omega) (by have := hmBase N (by omega); have := hρlbl.2; omega)
      have hPρrb := hblk Nr ρr (by omega) (by have := hmBase Nr (by omega); have := hρrlab.2; omega)
      rw [hoff] at hPρrb
      set Q := ((List.replicate 10 X).flatten ++ R).take (ρ - (L.length + (N - 10) * X.length))
        with hQ
      obtain ⟨-, x₁, k₁, y₁, c₁, ho₁, hw₁⟩ := ofWord_mirOcc hC HN HiN hoρ
      obtain ⟨-, x₂, k₂, y₂, c₂, ho₂, -⟩ := ofWord_mirOcc hC HNr HiNr hoρr
      have hρf : mirLab C θ (L ++ (List.replicate Nr X).flatten ++ R) ρr =
          mirLab C θ (L ++ (List.replicate N X).flatten ++ R) ρ := by
        rw [← hgρ]
        exact hmir N hN ρ (by rw [hρt]; simp)
      rw [hρf] at ho₂
      have hbw : ∀ (P₀ : List α), winv C.inv (P₀ ++ ((U ++ (B₁ ++ B₂) ++ V) ++
          (U ++ (B₁ ++ B₂) ++ V) ++ Q)) =
          (winv C.inv Q ++ winv C.inv V ++ (winv C.inv B₂ ++ winv C.inv B₁) ++ winv C.inv U ++
            winv C.inv V ++ winv C.inv B₂) ++ (winv C.inv B₁ ++ winv C.inv U) ++
              winv C.inv P₀ := by
        intro P₀
        simp only [winv_append, List.append_assoc]
      rw [hPρ, hPρb, hbw] at ho₁
      rw [hPρr, hPρrb, hbw] at ho₂
      have ewN : winv C.inv (L ++ (List.replicate N X).flatten ++ R) =
          winv C.inv ((List.replicate 14 X).flatten ++ R) ++
            winv C.inv (L ++ (List.replicate (N - 14) X).flatten) := by
        rw [split_pow L X R (N := N) (a := N - 14) (b := 14) (by omega), winv_append]
      have ewNr : winv C.inv (L ++ (List.replicate Nr X).flatten ++ R) =
          winv C.inv ((List.replicate 14 X).flatten ++ R) ++
            winv C.inv (L ++ (List.replicate (Nr - 14) X).flatten) := by
        rw [split_pow L X R (N := Nr) (a := Nr - 14) (b := 14) (by omega), winv_append]
      have hlabi : ∀ b, b ∈ (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).labels →
          mirLab C θ (L ++ (List.replicate N X).flatten ++ R) b ∈
            (TState.ofWord C θ (winv C.inv (L ++ (List.replicate N X).flatten ++ R))).labels := by
        intro b hb
        rw [(ofWord_msim hC HN HiN).labels]
        exact List.mem_map_of_mem (List.mem_reverse.mpr hb)
      have htsub : ∀ b ∈ t, ρ < b := (List.pairwise_cons.mp hsortN).1
      have htlab : ∀ b ∈ t, b ∈ (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).labels :=
        fun b hb => (hRlab N (by omega) b (by rw [hρt]; exact List.mem_cons_of_mem _ hb)).1
      obtain ⟨W', e₁, e₂⟩ := left_phase_ofWordB hC ewN ewNr HiN HiNr
        (γ := t.reverse.map (mirLab C θ (L ++ (List.replicate N X).flatten ++ R)))
        (a₀ := mirLab C θ (L ++ (List.replicate N X).flatten ++ R) ρ)
        ((List.nodup_reverse.mpr ((List.pairwise_cons.mp hsortN).2.imp
            (fun h => Nat.ne_of_lt h))).map_on (fun b hb b' hb' e =>
              mirLab_inj hC HN b (htlab b (List.mem_reverse.mp hb)) b'
                (htlab b' (List.mem_reverse.mp hb')) e))
        (fun b hb => by
          obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
          have hb₀' := List.mem_reverse.mp hb₀
          exact ⟨hlabi b₀ (htlab b₀ hb₀'),
            mirLab_lt hC HN hρlbl.1 (htlab b₀ hb₀') (htsub b₀ hb₀')⟩)
        (hlabi ρ hρlbl.1)
        (fun P₃ x₃ k₃ y₃ S₃ b₃ h₃ => by
          obtain ⟨eP, ex, ek, ey, -, -⟩ := TState.occ_unique hC h₃ ho₁
          subst eP ex ek ey
          have l1 := congrArg List.length hlongρ.1
          have l3 := congrArg List.length hw₁
          have hρ' := hρlbl.2
          have : (N - 9) * X.length + 9 * X.length = N * X.length := by
            rw [← Nat.add_mul]
            congr 1
            omega
          simp only [List.length_append, winv_length, length_flatten_replicate] at l1 l3 ⊢
          omega)
        BI (hbi _ _) ho₁ ho₂
      refine ⟨W', ?_, ?_⟩
      · rw [mirror_run_word hC hcan HN (fun b hb =>
          (hRlab N (by omega) b (List.mem_reverse.mp hb)).1), hlistN, e₁]
      · rw [hlistNr]
        exact e₂
    obtain ⟨Wr, -, eWr⟩ := key Nr le_rfl
    refine ⟨winv C.inv Wr, fun N hN => ?_⟩
    obtain ⟨W', e₁, e₂⟩ := key N hN
    have hW : W' = Wr := by
      have := e₂.symm.trans eWr
      simp only [List.append_assoc] at this
      exact List.append_cancel_right this
    rw [e₁, hW]
    simp only [winv_append, winv_pow, hww, List.append_assoc]

theorem shape_case3B (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (BI : Blocker C Bd) (hcom : CommonLt2 C θ X) (hXl : 0 < X.length)
    {U B₁ B₂ V : List α} (hUV : X ++ X = U ++ (B₁ ++ B₂) ++ V)
    (hblk : ∀ A B, Bd (A ++ B₁) (B₂ ++ B))
    (hbi : ∀ A B, Bd (A ++ winv C.inv B₂) (winv C.inv B₁ ++ B)) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    (D : DecLoc C θ lam m tieW L X R N₁) (h3 : Case3 C θ L X R N₁) :
    ∃ (γ N₂ : ℕ) (Lt Rt Y : List α), ∀ N, N₂ ≤ N →
      C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R) = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt := by
  obtain ⟨T, hT⟩ := c3_phaseRB hC hcan BI hXl HA D h3 hUV hbi
  set Nr := N₁ + 30 with hNr
  have hlenU : (U ++ (B₁ ++ B₂) ++ V).length = 2 * X.length := by
    have := congrArg List.length hUV
    simp only [List.length_append] at this ⊢
    omega
  have hX4 : ∀ M, (List.replicate (4 + M) X).flatten =
      (U ++ (B₁ ++ B₂) ++ V) ++ (U ++ (B₁ ++ B₂) ++ V) ++
        (List.replicate M X).flatten := by
    intro M
    rw [flatten_replicate_add, show (List.replicate 4 X).flatten = (X ++ X) ++ (X ++ X) by
      simp [List.append_assoc], hUV]
  have hLMid : (L ++ (List.replicate 10 X).flatten).length = L.length + 10 * X.length := by
    simp only [List.length_append, length_flatten_replicate]
  have hcanEq : ∀ N, Nr ≤ N → C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
      (L ++ (List.replicate N X).flatten ++ R) =
      (((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
        (gR C θ lam m tieW L X R N).reverse).run C (gL C θ lam m tieW L X R N)).word := by
    intro N hN
    have HN := HA N (by omega)
    rw [RankCtx.canR_eq, ← TC.run_append]
    have hcongr : (cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R)).filter
        (fun b => !decide (b < L.length + 8 * X.length + 0)) = gR C θ lam m tieW L X R N := by
      unfold gR
      apply List.filter_congr
      intro b hb
      have hmBase : (N - 9) * X.length + X.length ≤ (N - 8) * X.length := by
        rw [show N - 8 = (N - 9) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have h8 : 8 * X.length ≤ (N - 9) * X.length := Nat.mul_le_mul_right _ (by omega)
      rcases c3_split hC hXl h3 (by omega) HN (mem_labels_of_canCfg hb) with e | e
      · simp only [decide_eq_true (show b < L.length + 8 * X.length + 0 by omega),
          decide_eq_true (show b < L.length + (N - 9) * X.length + 0 by omega)]
      · simp only [decide_eq_false (show ¬ b < L.length + 8 * X.length + 0 by omega),
          decide_eq_false (show ¬ b < L.length + (N - 9) * X.length + 0 by omega)]
    have hperm : (cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R)).Perm
        ((gR C θ lam m tieW L X R N).reverse ++ gL C θ lam m tieW L X R N) := by
      have h1 := (List.filter_append_perm (fun b => decide (b < L.length + 8 * X.length + 0))
        (cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R))).symm
      rw [hcongr] at h1
      exact h1.trans (List.perm_append_comm.trans ((List.reverse_perm _).symm.append_right _))
    exact congrArg TState.word (TState.ofWord_run_perm hC HN hperm (canCfgW_nodup hC HN _ _ _))
  have hgL : ∀ N, Nr ≤ N → gL C θ lam m tieW L X R N = gL C θ lam m tieW L X R Nr := by
    intro N hN
    unfold gL
    exact gammaL_eq hC D HA (j := 8) (e := 0) hXl (by omega) (by omega) (by omega) (by omega)
  have hsplitN : ∀ M, 28 ≤ M → (List.replicate (M - 14) X).flatten =
      (List.replicate 14 X).flatten ++ (List.replicate (M - 28) X).flatten := by
    intro M hM
    rw [← flatten_replicate_add]
    congr 2
    omega
  by_cases hEL : gL C θ lam m tieW L X R Nr = []
  ·
    refine ⟨28, Nr + 28, L ++ (List.replicate 14 X).flatten,
      U ++ B₁ ++ T, X, fun N hN => ?_⟩
    rw [hcanEq N (by omega), hgL N (by omega), hEL]
    show ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
      (gR C θ lam m tieW L X R N).reverse).word = _
    rw [hT N (by omega), hsplitN N (by omega)]
    simp only [List.append_assoc]
  ·
    have hsortL : (gL C θ lam m tieW L X R Nr).Pairwise (· < ·) :=
      (canCfgW_sorted hC (HA Nr (by omega)) _ _ _).filter _
    set a₀ := (gL C θ lam m tieW L X R Nr).getLast hEL with ha₀
    set γ' := (gL C θ lam m tieW L X R Nr).dropLast with hγ'
    have hdec : γ' ++ [a₀] = gL C θ lam m tieW L X R Nr := List.dropLast_append_getLast hEL
    have hsort' : (γ' ++ [a₀]).Pairwise (· < ·) := by rw [hdec]; exact hsortL
    have hγ'a : ∀ b ∈ γ', b < a₀ := fun b hb =>
      (List.pairwise_append.mp hsort').2.2 b hb a₀ (by simp)
    have hγ'nd : γ'.Nodup := (List.pairwise_append.mp hsort').1.imp (fun h => Nat.ne_of_lt h)
    have hmemL : ∀ N, N₁ ≤ N → ∀ b ∈ gL C θ lam m tieW L X R N,
        b ∈ (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).labels ∧
          b < L.length + 8 * X.length := by
      intro N hN b hb
      unfold gL at hb
      rw [List.mem_filter] at hb
      exact ⟨mem_labels_of_canCfg hb.1, by simpa using hb.2⟩
    have hmemR : ∀ N, N₁ ≤ N → ∀ b ∈ gR C θ lam m tieW L X R N,
        b ∈ (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).labels ∧
          L.length + (N - 9) * X.length ≤ b := by
      intro N hN b hb
      unfold gR at hb
      rw [List.mem_filter] at hb
      exact ⟨mem_labels_of_canCfg hb.1, by simpa using hb.2⟩
    have key : ∀ N, Nr ≤ N → ∃ W,
        C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
          (L ++ (List.replicate N X).flatten ++ R) =
          W ++ (B₂ ++ V) ++ (U ++ (B₁ ++ B₂) ++ V ++ (List.replicate (N - 28) X).flatten ++
            (U ++ B₁ ++ T)) ∧
        ((TState.ofWord C θ (L ++ (List.replicate Nr X).flatten ++ R)).run C
          (γ' ++ [a₀])).word =
          W ++ (B₂ ++ V) ++ (U ++ (B₁ ++ B₂) ++ V ++ (List.replicate (Nr - 14) X).flatten ++ R) := by
      intro N hN
      have HN := HA N (by omega)
      have HNr := HA Nr (by omega)
      have K' : TC.Std C := ⟨hC, HN.S_pos, HN.S_le, HN.τ_le⟩
      have hs := TState.ofWord_invG hC HN
      have hnd := TState.ofWord_nodup hC HN
      have hsort := TState.ofWord_sorted hC HN
      have hm8 : 8 * X.length ≤ (N - 9) * X.length := Nat.mul_le_mul_right _ (by omega)
      have hm12 : 12 * X.length ≤ (N - 9) * X.length := Nat.mul_le_mul_right _ (by omega)
      have hRs : (gR C θ lam m tieW L X R N).Pairwise (· < ·) :=
        (canCfgW_sorted hC HN _ _ _).filter _
      have hsep : ∀ e, e ≤ L.length + 10 * X.length → ∀ ρ ∈ gR C θ lam m tieW L X R N,
          e ≤ ρ ∧ ∃ M₁ M₂, Bd M₁ M₂ ∧
            ((L ++ (List.replicate N X).flatten ++ R).take ρ).drop e = M₁ ++ M₂ := by
        intro e he ρ hρ
        have hρ' := (hmemR N (by omega) ρ hρ).2
        refine ⟨by omega, ?_⟩
        rw [split_pow L X R (N := N) (a := 10) (b := N - 10) (by omega),
          show N - 10 = 2 + (N - 12) by omega, flatten_replicate_add,
          show (List.replicate 2 X).flatten = X ++ X by simp, hUV,
          take_append_ge _ _ (by rw [hLMid]; omega)]
        rw [List.drop_append_of_le_length (by rw [hLMid]; omega)]
        have hB : (U ++ (B₁ ++ B₂) ++ V ++
            (List.replicate (N - 12) X).flatten ++ R).take
              (ρ - (L ++ (List.replicate 10 X).flatten).length) =
            (U ++ (B₁ ++ B₂)) ++ (V ++ ((List.replicate (N - 12) X).flatten ++
              R)).take (ρ - (L ++ (List.replicate 10 X).flatten).length -
                (U ++ (B₁ ++ B₂)).length) := by
          rw [show U ++ (B₁ ++ B₂) ++ V ++ (List.replicate (N - 12) X).flatten ++
              R = (U ++ (B₁ ++ B₂)) ++ (V ++ ((List.replicate (N - 12) X).flatten ++
                R)) by simp only [List.append_assoc]]
          apply take_append_ge
          rw [hLMid]
          simp only [List.length_append] at hlenU ⊢
          omega
        rw [hB]
        exact ⟨(L ++ (List.replicate 10 X).flatten).drop e ++ U ++ B₁, B₂ ++
          (V ++ ((List.replicate (N - 12) X).flatten ++ R)).take
            (ρ - (L ++ (List.replicate 10 X).flatten).length -
              (U ++ (B₁ ++ B₂)).length), hblk _ _, by simp only [List.append_assoc]⟩
      have ha₀N : a₀ ∈ gL C θ lam m tieW L X R N := by rw [hgL N hN, ← hdec]; simp
      obtain ⟨ha₀l, ha₀8⟩ := hmemL N (by omega) a₀ ha₀N
      obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs ha₀l
      have hend := c3_left_endB hcom hXl (by omega) HN ha₀8 ho hC
      obtain ⟨S', b', ho'⟩ := c3_left_occB BI hC HN hRs (fun ρ hρ => (hmemR N (by omega) ρ hρ).1)
        (fun ρ hρ => by have := (hmemR N (by omega) ρ hρ).2; omega) ho
        (fun ρ hρ => hsep _ (by omega) ρ hρ)
      obtain ⟨-, x₂, k₂, y₂, S₂, b₂, ho₂, hu₂⟩ := tracked_common_prefix' hC
        (split_pow L X R (N := N) (a := 14) (b := N - 14) (by omega))
        (split_pow L X R (N := Nr) (a := 14) (b := Nr - 14) (by omega)) HN HNr ho
        (by simp only [List.length_append, length_flatten_replicate] at hend ⊢; omega)
      have hWR := hT N (by omega)
      have eMid : L ++ (List.replicate (N - 14) X).flatten = (L ++ (List.replicate 10 X).flatten) ++
          ((U ++ (B₁ ++ B₂) ++ V) ++ (U ++ (B₁ ++ B₂) ++ V) ++
            (List.replicate (N - 28) X).flatten) := by
        rw [show N - 14 = 10 + (4 + (N - 28)) by omega, flatten_replicate_add, hX4]
        simp only [List.append_assoc]
      have eMidr : L ++ (List.replicate Nr X).flatten ++ R = (L ++ (List.replicate 10 X).flatten) ++
          ((U ++ (B₁ ++ B₂) ++ V) ++ (U ++ (B₁ ++ B₂) ++ V) ++
            (List.replicate (Nr - 14) X).flatten ++ R) := by
        have : (List.replicate Nr X).flatten = (List.replicate 10 X).flatten ++
            (List.replicate (4 + (Nr - 14)) X).flatten := by
          rw [← flatten_replicate_add]
          congr 2
          omega
        rw [this, hX4]
        simp only [List.append_assoc]
      have hS' : S' = ((L ++ (List.replicate 10 X).flatten).drop (P ++ (x ++ k ++ y)).length ++ U ++
          B₁) ++ (B₂ ++ V) ++ (U ++ (B₁ ++ B₂) ++ V ++ (List.replicate (N - 28) X).flatten ++
            (U ++ B₁ ++ T)) := by
        have hw := TState.occ_word ho'
        rw [hWR, eMid] at hw
        have h1 : ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
            (gR C θ lam m tieW L X R N).reverse).word.drop (P ++ (x ++ k ++ y)).length = S' := by
          rw [TState.occ_word ho']
          exact List.drop_left
        have hw' : ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
            (gR C θ lam m tieW L X R N).reverse).word = (L ++ (List.replicate 10 X).flatten) ++
            ((U ++ (B₁ ++ B₂) ++ V) ++ (U ++ (B₁ ++ B₂) ++ V) ++
              (List.replicate (N - 28) X).flatten ++ U ++ B₁ ++ T) := by
          rw [hWR, eMid]
          simp only [List.append_assoc]
        rw [← h1, hw', List.drop_append_of_le_length (by rw [hLMid]; exact hend.le)]
        simp only [List.append_assoc]
      have hS₂ : S₂ = ((L ++ (List.replicate 10 X).flatten).drop (P ++ (x ++ k ++ y)).length ++ U ++
          B₁) ++ (B₂ ++ V) ++ (U ++ (B₁ ++ B₂) ++ V ++ (List.replicate (Nr - 14) X).flatten ++ R) := by
        have h1 : (L ++ (List.replicate Nr X).flatten ++ R).drop (P ++ (x ++ k ++ y)).length = S₂ := by
          rw [TState.occ_word ho₂ |>.symm.trans (TState.ofWord_word C θ _) |>.symm, ← hu₂]
          exact List.drop_left
        rw [← h1, eMidr, List.drop_append_of_le_length (by rw [hLMid]; exact hend.le)]
        simp only [List.append_assoc]
      rw [hS'] at ho'
      rw [hS₂] at ho₂
      have hsimP : PSim C ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
          (gR C θ lam m tieW L X R N).reverse) (TState.ofWord C θ (L ++ (List.replicate Nr X).flatten ++ R))
          (fun c => c ∈ (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).labels ∧
            c < L.length + 8 * X.length) (L ++ (List.replicate 14 X).flatten) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hWR, show N - 14 = 14 + (N - 28) by omega, flatten_replicate_add]
          exact ⟨(List.replicate (N - 28) X).flatten ++ U ++ B₁ ++ T,
            by simp only [List.append_assoc]⟩
        · rw [TState.ofWord_word, split_pow L X R (N := Nr) (a := 14) (b := Nr - 14) (by omega)]
          exact ⟨(List.replicate (Nr - 14) X).flatten ++ R, by simp only [List.append_assoc]⟩
        · intro c ⟨hcl, hc8⟩
          refine ⟨(TC.mem_labels_run C _ _ hnd).mpr ⟨hcl, fun hm => ?_⟩, ?_⟩
          · have := (hmemR N (by omega) c (List.mem_reverse.mp hm)).2
            omega
          · obtain ⟨Pc, xc, kc, yc, Sc, bc, hoc⟩ := TState.occ_exists hs hcl
            have := c3_left_endB hcom hXl (by omega) HN hc8 hoc hC
            exact (tracked_common_prefix' hC
              (split_pow L X R (N := N) (a := 14) (b := N - 14) (by omega))
              (split_pow L X R (N := Nr) (a := 14) (b := Nr - 14) (by omega)) HN HNr hoc
              (by simp only [List.length_append, length_flatten_replicate] at this ⊢; omega)).1
        · intro c ⟨hcl, hc8⟩ Pc xc kc yc Sc bc hoc
          obtain ⟨Pc₀, xc₀, kc₀, yc₀, Sc₀, bc₀, hoc₀⟩ := TState.occ_exists hs hcl
          have hendc := c3_left_endB hcom hXl (by omega) HN hc8 hoc₀ hC
          obtain ⟨Sc', bc', hoc'⟩ := c3_left_occB BI hC HN hRs
            (fun ρ hρ => (hmemR N (by omega) ρ hρ).1)
            (fun ρ hρ => by have := (hmemR N (by omega) ρ hρ).2; omega) hoc₀
            (fun ρ hρ => hsep _ (by omega) ρ hρ)
          obtain ⟨eP, ex, ek, ey, -, -⟩ := TState.occ_unique hC hoc hoc'
          subst eP ex ek ey
          obtain ⟨-, x₃, k₃, y₃, S₃, b₃, ho₃, hu₃⟩ := tracked_common_prefix' hC
            (split_pow L X R (N := N) (a := 14) (b := N - 14) (by omega))
            (split_pow L X R (N := Nr) (a := 14) (b := Nr - 14) (by omega)) HN HNr hoc₀
            (by simp only [List.length_append, length_flatten_replicate] at hendc ⊢; omega)
          exact ⟨by simp only [List.length_append, length_flatten_replicate] at hendc ⊢; omega,
            x₃, k₃, y₃, S₃, b₃, ho₃, hu₃.symm⟩
      have hγD : ∀ c ∈ γ', c ∈ (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).labels ∧
          c < L.length + 8 * X.length := fun c hc =>
        hmemL N (by omega) c (by rw [hgL N hN, ← hdec]; exact List.mem_append_left _ hc)
      obtain ⟨W, e₁, e₂⟩ := left_phaseB K'
        (TState.invG_run K'.ax K'.S1 K'.Sle K'.τS _ _ hs) (TState.labels_run_nodup C _ _ hnd)
        (sorted_run _ _ hsort) (TState.ofWord_invG hC HNr) (TState.ofWord_nodup hC HNr)
        (TState.ofWord_sorted hC HNr) hsimP hγ'nd hγD ⟨ha₀l, ha₀8⟩ hγ'a BI
        (hblk _ _) ho' ho₂
      refine ⟨W, ?_, e₂⟩
      rw [hcanEq N hN, hgL N hN, ← hdec]
      exact e₁
    obtain ⟨Wr, -, eWr⟩ := key Nr le_rfl
    refine ⟨28, Nr + 28, Wr ++ (B₂ ++ V) ++ (U ++ (B₁ ++ B₂) ++ V),
      U ++ B₁ ++ T, X, fun N hN => ?_⟩
    obtain ⟨W, e₁, e₂⟩ := key N (by omega)
    have hW : W = Wr := by
      have := e₂.symm.trans eWr
      simp only [List.append_assoc] at this
      exact List.append_cancel_right this
    rw [e₁, hW]
    simp only [List.append_assoc]

end Generic

end Rank2

end BurnsideOdd
