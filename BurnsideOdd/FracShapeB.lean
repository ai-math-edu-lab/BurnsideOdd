import BurnsideOdd.FracShape

namespace BurnsideOdd

namespace S71c

open L510 RankR

section Family

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {tieW : List α → ℕ → Bool}
  {X : List α}

structure DecLoc (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tieW : List α → ℕ → Bool)
    (L X R : List α) (N₁ : ℕ) : Prop where
  left : ∀ (N N' a j : ℕ) (u : List α), N₁ ≤ N → N₁ ≤ N' →
    OccAt C θ (L ++ (List.replicate N X).flatten ++ R) a u → a ≤ L.length + j * X.length →
    j + 8 ≤ N → j + 8 ≤ N' →
    OccAt C θ (L ++ (List.replicate N' X).flatten ++ R) a u ∧
      (a ∈ cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R) ↔
        a ∈ cfg C θ lam m tieW (L ++ (List.replicate N' X).flatten ++ R))
  right : ∀ (N N' a j : ℕ) (u : List α), N₁ ≤ N → N₁ ≤ N' →
    OccAt C θ (L ++ (List.replicate N X).flatten ++ R) a u → L.length + j * X.length ≤ a →
    8 ≤ j → j ≤ N → N - j + 8 ≤ N' →
    OccAt C θ (L ++ (List.replicate N' X).flatten ++ R) (a + N' * X.length - N * X.length) u ∧
      (a ∈ cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R) ↔
        a + N' * X.length - N * X.length ∈
          cfg C θ lam m tieW (L ++ (List.replicate N' X).flatten ++ R))

def Case1 (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tieW : List α → ℕ → Bool)
    (L X R : List α) (N₁ : ℕ) : Prop :=
  ∃ (N₀ j₀ e : ℕ) (u₀ : List α), N₁ ≤ N₀ ∧ 8 ≤ j₀ ∧ j₀ + 9 ≤ N₀ ∧ e < X.length ∧
    OccAt C θ (L ++ (List.replicate N₀ X).flatten ++ R) (L.length + j₀ * X.length + e) u₀ ∧
    L.length + j₀ * X.length + e ∉ cfg C θ lam m tieW (L ++ (List.replicate N₀ X).flatten ++ R)

theorem case1_label {L R : List α} {N₁ : ℕ} (D : DecLoc C θ lam m tieW L X R N₁)
    {N₀ j₀ e : ℕ} {u₀ : List α} (hN₀ : N₁ ≤ N₀) (hj₀ : 8 ≤ j₀) (hj₀N : j₀ + 9 ≤ N₀)
    (he : e < X.length)
    (ho : OccAt C θ (L ++ (List.replicate N₀ X).flatten ++ R) (L.length + j₀ * X.length + e) u₀)
    (hn : L.length + j₀ * X.length + e ∉
      cfg C θ lam m tieW (L ++ (List.replicate N₀ X).flatten ++ R))
    {j N : ℕ} (hj : j₀ ≤ j) (hN : N₁ ≤ N) (hjN : j + 9 ≤ N) :
    OccAt C θ (L ++ (List.replicate N X).flatten ++ R) (L.length + j * X.length + e) u₀ ∧
      L.length + j * X.length + e ∉ cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R) := by
  obtain ⟨o1, d1⟩ := D.right N₀ (N₀ + (j - j₀)) _ j₀ u₀ hN₀ (by omega) ho (by omega) hj₀
    (by omega) (by omega)
  have ej : j * X.length = j₀ * X.length + (j - j₀) * X.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have eN : (N₀ + (j - j₀)) * X.length = N₀ * X.length + (j - j₀) * X.length := Nat.add_mul _ _ _
  have hpos : L.length + j₀ * X.length + e + (N₀ + (j - j₀)) * X.length - N₀ * X.length =
      L.length + j * X.length + e := by omega
  rw [hpos] at o1 d1
  obtain ⟨o2, d2⟩ := D.left (N₀ + (j - j₀)) N _ (j + 1) u₀ (by omega) hN o1
    (by rw [Nat.add_mul]; omega) (by omega) (by omega)
  exact ⟨o2, fun h => hn (d1.mpr (d2.mpr h))⟩

theorem gammaL_eq (hC : C.Axioms) {L R : List α} {N₁ : ℕ} (D : DecLoc C θ lam m tieW L X R N₁)
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    {j e N N' : ℕ} (he : e < X.length) (hN : N₁ ≤ N) (hN' : N₁ ≤ N') (hjN : j + 9 ≤ N)
    (hjN' : j + 9 ≤ N') :
    (cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R)).filter
        (fun a => decide (a < L.length + j * X.length + e)) =
      (cfg C θ lam m tieW (L ++ (List.replicate N' X).flatten ++ R)).filter
        (fun a => decide (a < L.length + j * X.length + e)) := by
  apply TC.sorted_ext _ _ ((canCfgW_sorted hC (HA N hN) _ _ _).filter _)
    ((canCfgW_sorted hC (HA N' hN') _ _ _).filter _)
  intro a
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, hac⟩
    obtain ⟨u, hu⟩ := OccAt.of_label hC (HA N hN) (mem_labels_of_canCfg ha)
    exact ⟨(D.left N N' a (j + 1) u hN hN' hu (by rw [Nat.add_mul]; omega) (by omega)
      (by omega)).2.mp ha, hac⟩
  · rintro ⟨ha, hac⟩
    obtain ⟨u, hu⟩ := OccAt.of_label hC (HA N' hN') (mem_labels_of_canCfg ha)
    exact ⟨(D.left N' N a (j + 1) u hN' hN hu (by rw [Nat.add_mul]; omega) (by omega)
      (by omega)).2.mp ha, hac⟩

theorem gammaR_eq (hC : C.Axioms) {L R : List α} {N₁ : ℕ} (D : DecLoc C θ lam m tieW L X R N₁)
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    {i j J e : ℕ} (hJ8 : 8 ≤ J) (hJj : J ≤ j) (hN : N₁ ≤ i + J)
    (hnc : L.length + j * X.length + e ∉
      cfg C θ lam m tieW (L ++ (List.replicate (i + j) X).flatten ++ R))
    {g : ℕ → ℕ} (hg : ∀ a, L.length + j * X.length ≤ a → g a + (j - J) * X.length = a) :
    ((cfg C θ lam m tieW (L ++ (List.replicate (i + j) X).flatten ++ R)).filter
        (fun a => !decide (a < L.length + j * X.length + e))).map g =
      (cfg C θ lam m tieW (L ++ (List.replicate (i + J) X).flatten ++ R)).filter
        (fun a => !decide (a < L.length + J * X.length + e)) := by
  have ej : j * X.length = J * X.length + (j - J) * X.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have eN : (i + j) * X.length = (i + J) * X.length + (j - J) * X.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  apply TC.sorted_ext
  · rw [List.pairwise_map]
    refine ((canCfgW_sorted hC (HA (i + j) (by omega)) _ _ _).filter _).imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at ha hb
    have h1 := hg a (by omega)
    have h2 := hg b (by omega)
    omega
  · exact (canCfgW_sorted hC (HA (i + J) hN) _ _ _).filter _
  · intro b
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    constructor
    · rintro ⟨a, ⟨ha, hac⟩, rfl⟩
      have hne : a ≠ L.length + j * X.length + e := fun h => hnc (h ▸ ha)
      obtain ⟨u, hu⟩ := OccAt.of_label hC (HA (i + j) (by omega)) (mem_labels_of_canCfg ha)
      have hga := hg a (by omega)
      obtain ⟨-, d⟩ := D.right (i + j) (i + J) a j u (by omega) hN hu (by omega) (by omega)
        (by omega) (by omega)
      have hpos : a + (i + J) * X.length - (i + j) * X.length = g a := by omega
      rw [hpos] at d
      exact ⟨d.mp ha, by omega⟩
    · rintro ⟨hb, hbc⟩
      obtain ⟨u, hu⟩ := OccAt.of_label hC (HA (i + J) hN) (mem_labels_of_canCfg hb)
      obtain ⟨-, d⟩ := D.right (i + J) (i + j) b J u hN (by omega) hu (by omega) hJ8
        (by omega) (by omega)
      have hpos : b + (i + j) * X.length - (i + J) * X.length = b + (j - J) * X.length := by
        omega
      rw [hpos] at d
      have hga := hg (b + (j - J) * X.length) (by omega)
      exact ⟨b + (j - J) * X.length, ⟨d.mp hb, by omega⟩, by omega⟩

theorem gammaR2_eq (hC : C.Axioms) {L R : List α} {N₁ : ℕ} (D : DecLoc C θ lam m tieW L X R N₁)
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    {i j J e : ℕ} (hJ8 : 8 ≤ J) (hJj : J ≤ j) (hN : N₁ ≤ i + J)
    {g : ℕ → ℕ} (hg : ∀ a, L.length + j * X.length ≤ a → g a + (j - J) * X.length = a) :
    ((cfg C θ lam m tieW (L ++ (List.replicate (i + j) X).flatten ++ R)).filter
        (fun a => decide (L.length + j * X.length + e < a))).map g =
      (cfg C θ lam m tieW (L ++ (List.replicate (i + J) X).flatten ++ R)).filter
        (fun a => decide (L.length + J * X.length + e < a)) := by
  have ej : j * X.length = J * X.length + (j - J) * X.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have eN : (i + j) * X.length = (i + J) * X.length + (j - J) * X.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  apply TC.sorted_ext
  · rw [List.pairwise_map]
    refine ((canCfgW_sorted hC (HA (i + j) (by omega)) _ _ _).filter _).imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    have h1 := hg a (by omega)
    have h2 := hg b (by omega)
    omega
  · exact (canCfgW_sorted hC (HA (i + J) hN) _ _ _).filter _
  · intro b
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ⟨ha, hac⟩, rfl⟩
      obtain ⟨u, hu⟩ := OccAt.of_label hC (HA (i + j) (by omega)) (mem_labels_of_canCfg ha)
      have hga := hg a (by omega)
      obtain ⟨-, d⟩ := D.right (i + j) (i + J) a j u (by omega) hN hu (by omega) (by omega)
        (by omega) (by omega)
      have hpos : a + (i + J) * X.length - (i + j) * X.length = g a := by omega
      rw [hpos] at d
      exact ⟨d.mp ha, by omega⟩
    · rintro ⟨hb, hbc⟩
      obtain ⟨u, hu⟩ := OccAt.of_label hC (HA (i + J) hN) (mem_labels_of_canCfg hb)
      obtain ⟨-, d⟩ := D.right (i + J) (i + j) b J u hN (by omega) hu (by omega) hJ8
        (by omega) (by omega)
      have hpos : b + (i + j) * X.length - (i + J) * X.length = b + (j - J) * X.length := by
        omega
      rw [hpos] at d
      have hga := hg (b + (j - J) * X.length) (by omega)
      exact ⟨b + (j - J) * X.length, ⟨d.mp hb, by omega⟩, by omega⟩

theorem split_pow (L X R : List α) {N a b : ℕ} (h : a + b = N) :
    L ++ (List.replicate N X).flatten ++ R =
      (L ++ (List.replicate a X).flatten) ++ ((List.replicate b X).flatten ++ R) := by
  subst h
  rw [flatten_replicate_add]
  simp only [List.append_assoc]

theorem label_of_occAt (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {c : ℕ} {u : List α}
    (h : OccAt C θ A c u) : c ∈ (TState.ofWord C θ A).labels := by
  obtain ⟨P, S, hl, hP⟩ := h
  rw [TState.ofWord_labels hC H, ← hP]
  exact hl.mem_longStarts

theorem occ_word_of_occAt (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {c : ℕ} {u : List α}
    (h : OccAt C θ A c u) {P x k y S b : List α} (ho : (TState.ofWord C θ A).Occ C c P x k y S b) :
    x ++ k ++ y = u ∧ P.length = c := by
  obtain ⟨hP, hl⟩ := TState.ofWord_occ hC H ho
  obtain ⟨P₀, S₀, hl₀, hP₀⟩ := h
  obtain ⟨-, e, -⟩ := C.maxOcc_eq_of_start hl.1 hl₀.1 hl.2.1 hl₀.2.1 (by rw [hP, hP₀])
  exact ⟨e, hP⟩

theorem shape_case1 (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (K : Std C θ lam m X) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    (D : DecLoc C θ lam m tieW L X R N₁) (h1 : Case1 C θ lam m tieW L X R N₁) :
    ∃ (γ N₂ : ℕ) (Lt Rt Y : List α), ∀ N, N₂ ≤ N →
      C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R) = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt := by
  obtain ⟨N₀, j₀, e, u₀, hN₀, hj₀, hj₀N, he, ho₀, hn₀⟩ := h1
  have hXl := K.prim.length_pos
  obtain ⟨b₀, hb₀, hfb₀, hθb₀⟩ := ho₀.root
  set ρ := b₀.length with hρ
  set Kb := C.S * ρ + (C.τ + 1) * ρ with hKb
  set I := N₁ + 10 with hI
  have hlab : ∀ j N, j₀ ≤ j → N₁ ≤ N → j + 9 ≤ N →
      OccAt C θ (L ++ (List.replicate N X).flatten ++ R) (L.length + j * X.length + e) u₀ ∧
      L.length + j * X.length + e ∉ cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R) :=
    fun j N hj hN hjN => case1_label D hN₀ hj₀ hj₀N he ho₀ hn₀ hj hN hjN
  have hρb : ∀ j N, j₀ ≤ j → N₁ ≤ N → j + 9 ≤ N → ∀ P x k y S b,
      (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).Occ C
        (L.length + j * X.length + e) P x k y S b → x ++ k ++ y = u₀ ∧ b.length = ρ := by
    intro j N hj hN hjN P x k y S b ho
    obtain ⟨hu, -⟩ := occ_word_of_occAt hC (HA N hN) (hlab j N hj hN hjN).1 ho
    obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
    refine ⟨hu, ?_⟩
    rw [hu] at hfb
    have hk : k.length ≤ u₀.length := by rw [← hu]; simp only [List.length_append]; omega
    exact (hC.root_length_eq hbr hb₀ hfb hfb₀ (by omega)).symm
  have hend : ∀ j N, j₀ ≤ j → N₁ ≤ N → j + 9 ≤ N →
      L.length + j * X.length + e + u₀.length < L.length + (j + 3) * X.length := by
    intro j N hj hN hjN
    by_contra hc
    have := common_lt_two hC K (W := L ++ (List.replicate N X).flatten ++ R) rfl
      (hlab j N hj hN hjN).1 (p := L.length + j * X.length + e)
      (q := L.length + (j + 3) * X.length) le_rfl (by omega)
      (by rw [Nat.add_mul]; omega) (by omega)
      (by have : (j + 3) * X.length ≤ N * X.length := Nat.mul_le_mul_right _ (by omega); omega)
    rw [Nat.add_mul] at this
    omega
  have hF : ∀ j, ∃ Pu : List α × List α, j₀ ≤ j → ∀ i, I ≤ i → ∀ P x k y S b,
      ((TState.ofWord C θ (L ++ (List.replicate (i + j) X).flatten ++ R)).run C
        ((cfg C θ lam m tieW (L ++ (List.replicate (i + j) X).flatten ++ R)).filter
          (fun a => decide (a < L.length + j * X.length + e)))).Occ C
        (L.length + j * X.length + e) P x k y S b → P = Pu.1 ∧ x ++ k ++ y = Pu.2 := by
    intro j
    by_cases hj : j₀ ≤ j
    swap
    · exact ⟨([], []), fun h => absurd h hj⟩
    have HN' := HA (I + j) (by omega)
    obtain ⟨o', n'⟩ := hlab j (I + j) hj (by omega) (by omega)
    have hmem : L.length + j * X.length + e ∈ ((TState.ofWord C θ
        (L ++ (List.replicate (I + j) X).flatten ++ R)).run C
        ((cfg C θ lam m tieW (L ++ (List.replicate (I + j) X).flatten ++ R)).filter
          (fun a => decide (a < L.length + j * X.length + e)))).labels := by
      rw [TC.mem_labels_run C _ _ (TState.ofWord_nodup hC HN')]
      refine ⟨label_of_occAt hC HN' o', fun h => ?_⟩
      rw [List.mem_filter] at h
      simp at h
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀', ho'⟩ := TState.occ_exists
      (TState.invG_run hC HN'.S_pos HN'.S_le HN'.τ_le _ _ (TState.ofWord_invG hC HN')) hmem
    refine ⟨(P₀, x₀ ++ k₀ ++ y₀), fun _ i hi P x k y S b ho => ?_⟩
    have HN := HA (i + j) (by omega)
    obtain ⟨o, n⟩ := hlab j (i + j) hj (by omega) (by omega)
    have hγ := gammaL_eq hC D HA (j := j) he (N := i + j) (N' := I + j) (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨x', k', y', S', b', ho'', heq⟩ := left_det' hC
      (split_pow L X R (a := j + 9) (b := i + j - (j + 9)) (by omega))
      (split_pow L X R (a := j + 9) (b := I + j - (j + 9)) (by omega)) HN HN'
      (((canCfgW_nodup hC HN _ _ _).sublist (List.filter_sublist)))
      (fun a ha => by
        rw [List.mem_filter] at ha
        exact ⟨mem_labels_of_canCfg ha.1, by simpa using ha.2⟩)
      (label_of_occAt hC HN o)
      (fun h => by rw [List.mem_filter] at h; simp at h)
      (fun P₁ x₁ k₁ y₁ S₁ b₁ h₁ => by
        obtain ⟨hu, hP⟩ := occ_word_of_occAt hC HN o h₁
        have := hend j (i + j) hj (by omega) (by omega)
        rw [List.length_append, hu, hP]
        simp only [List.length_append, length_flatten_replicate]
        rw [Nat.add_mul] at this ⊢
        omega) ho
    rw [hγ] at ho''
    obtain ⟨e1, e2, e3, e4, -, -⟩ := TState.occ_unique hC ho'' ho'
    exact ⟨e1, by rw [heq, e2, e3, e4]⟩
  have hG : ∀ i, ∃ uS : List α × List α, I ≤ i → ∀ j, j₀ ≤ j → ∀ P x k y S b,
      ((TState.ofWord C θ (L ++ (List.replicate (i + j) X).flatten ++ R)).run C
        ((cfg C θ lam m tieW (L ++ (List.replicate (i + j) X).flatten ++ R)).filter
          (fun a => !decide (a < L.length + j * X.length + e)))).Occ C
        (L.length + j * X.length + e) P x k y S b → x ++ k ++ y = uS.1 ∧ S = uS.2 := by
    intro i
    by_cases hi : I ≤ i
    swap
    · exact ⟨([], []), fun h => absurd h hi⟩
    have HN'' := HA (i + j₀) (by omega)
    obtain ⟨o'', n''⟩ := hlab j₀ (i + j₀) le_rfl (by omega) (by omega)
    have hmem : L.length + j₀ * X.length + e ∈ ((TState.ofWord C θ
        (L ++ (List.replicate (i + j₀) X).flatten ++ R)).run C
        ((cfg C θ lam m tieW (L ++ (List.replicate (i + j₀) X).flatten ++ R)).filter
          (fun a => !decide (a < L.length + j₀ * X.length + e)))).labels := by
      rw [TC.mem_labels_run C _ _ (TState.ofWord_nodup hC HN'')]
      refine ⟨label_of_occAt hC HN'' o'', fun h => ?_⟩
      rw [List.mem_filter] at h
      exact n'' h.1
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀', ho'⟩ := TState.occ_exists
      (TState.invG_run hC HN''.S_pos HN''.S_le HN''.τ_le _ _ (TState.ofWord_invG hC HN'')) hmem
    refine ⟨(x₀ ++ k₀ ++ y₀, S₀), fun _ j hj P x k y S b ho => ?_⟩
    have HN := HA (i + j) (by omega)
    obtain ⟨o, n⟩ := hlab j (i + j) hj (by omega) (by omega)
    have hR₁ : (L ++ (List.replicate (j - 1) X).flatten).length = L.length + (j - 1) * X.length := by
      simp only [List.length_append, length_flatten_replicate]
    have hR₂ : (L ++ (List.replicate (j₀ - 1) X).flatten).length =
        L.length + (j₀ - 1) * X.length := by
      simp only [List.length_append, length_flatten_replicate]
    have ej1 : (j - 1) * X.length = (j₀ - 1) * X.length + (j - j₀) * X.length := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have ej2 : j * X.length = (j - 1) * X.length + X.length := by
      rw [show j = (j - 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    have ej3 : j * X.length = j₀ * X.length + (j - j₀) * X.length := by
      rw [← Nat.add_mul]
      congr 1
      omega
    obtain ⟨P', x', k', y', b', ho'', heq⟩ := right_det' hC hcan
      (split_pow L X R (a := j - 1) (b := i + 1) (by omega))
      (split_pow L X R (a := j₀ - 1) (b := i + 1) (by omega)) HN HN''
      (((canCfgW_nodup hC HN _ _ _).sublist (List.filter_sublist)))
      (fun a ha => by
        rw [List.mem_filter] at ha
        have h1 : ¬ a < L.length + j * X.length + e := by simpa using ha.2
        have h2 : a ≠ L.length + j * X.length + e := fun h => n (h ▸ ha.1)
        exact ⟨mem_labels_of_canCfg ha.1, by omega⟩)
      (label_of_occAt hC HN o) (by rw [hR₁]; omega) ho
    have hγ := gammaR_eq hC D HA (i := i) (j := j) (J := j₀) (e := e) hj₀ hj (by omega) n
      (g := fun a => a + (L ++ (List.replicate (j₀ - 1) X).flatten).length -
        (L ++ (List.replicate (j - 1) X).flatten).length)
      (fun a ha => by simp only [hR₁, hR₂]; omega)
    rw [hγ] at ho''
    have hc : L.length + j * X.length + e + (L ++ (List.replicate (j₀ - 1) X).flatten).length -
        (L ++ (List.replicate (j - 1) X).flatten).length = L.length + j₀ * X.length + e := by
      rw [hR₁, hR₂]
      omega
    rw [hc] at ho''
    obtain ⟨-, e2, e3, e4, e5, -⟩ := TState.occ_unique hC ho'' ho'
    exact ⟨by rw [heq, e2, e3, e4], e5⟩
  choose Pu hPu using hF
  choose uS huS using hG
  have hsplit : ∀ i j, max I j₀ ≤ i → max I j₀ ≤ j → 0 ≤ i + j →
      (fun N => C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R)) (i + j) =
      ((Pu j).1 ++ (Pu j).2.take ((Pu j).2.length - Kb)) ++
        ((uS i).1.drop (u₀.length - Kb) ++ (uS i).2) := by
    intro i j hi hj _
    have hi' : I ≤ i := le_of_max_le_left hi
    have hj' : j₀ ≤ j := le_of_max_le_right hj
    have HN := HA (i + j) (by omega)
    obtain ⟨o, n⟩ := hlab j (i + j) hj' (by omega) (by omega)
    obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists (TState.ofWord_invG hC HN)
      (label_of_occAt hC HN o)
    obtain ⟨hu, hb⟩ := hρb j (i + j) hj' (by omega) (by omega) P x k y S b ho
    obtain ⟨PL, xL, bL, yR, SR, bR, hoL, hoR, hW⟩ := single_split hC HN n ho
    obtain ⟨eP, eu⟩ := hPu j hj' i hi' PL xL k y S bL hoL
    obtain ⟨eu', eS⟩ := huS i hi' j hj' P x k yR SR bR hoR
    show C.canR θ lam m (tieW (L ++ (List.replicate (i + j) X).flatten ++ R))
      (L ++ (List.replicate (i + j) X).flatten ++ R) = _
    rw [hW, hb, hu, ← eP, ← eu, ← eu', ← eS]
  obtain ⟨γ, N₃, Lt, Rt, Y, hY⟩ := shape_of_split
    (W := fun N => C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
      (L ++ (List.replicate N X).flatten ++ R))
    (F := fun j => (Pu j).1 ++ (Pu j).2.take ((Pu j).2.length - Kb))
    (G := fun i => (uS i).1.drop (u₀.length - Kb) ++ (uS i).2) hsplit
  exact ⟨γ, N₃, Lt, Rt, Y, fun N hN => hY N hN⟩

def Case2 (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tieW : List α → ℕ → Bool)
    (L X R : List α) (N₁ : ℕ) : Prop :=
  ∃ (N₀ j₀ e : ℕ) (u₀ : List α), N₁ ≤ N₀ ∧ 8 ≤ j₀ ∧ j₀ + 9 ≤ N₀ ∧ e < X.length ∧
    OccAt C θ (L ++ (List.replicate N₀ X).flatten ++ R) (L.length + j₀ * X.length + e) u₀ ∧
    L.length + j₀ * X.length + e ∈ cfg C θ lam m tieW (L ++ (List.replicate N₀ X).flatten ++ R)

theorem case2_label {L R : List α} {N₁ : ℕ} (D : DecLoc C θ lam m tieW L X R N₁)
    {N₀ j₀ e : ℕ} {u₀ : List α} (hN₀ : N₁ ≤ N₀) (hj₀ : 8 ≤ j₀) (hj₀N : j₀ + 9 ≤ N₀)
    (he : e < X.length)
    (ho : OccAt C θ (L ++ (List.replicate N₀ X).flatten ++ R) (L.length + j₀ * X.length + e) u₀)
    (hn : L.length + j₀ * X.length + e ∈
      cfg C θ lam m tieW (L ++ (List.replicate N₀ X).flatten ++ R))
    {j N : ℕ} (hj : j₀ ≤ j) (hN : N₁ ≤ N) (hjN : j + 9 ≤ N) :
    OccAt C θ (L ++ (List.replicate N X).flatten ++ R) (L.length + j * X.length + e) u₀ ∧
      L.length + j * X.length + e ∈ cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R) := by
  obtain ⟨o1, d1⟩ := D.right N₀ (N₀ + (j - j₀)) _ j₀ u₀ hN₀ (by omega) ho (by omega) hj₀
    (by omega) (by omega)
  have ej : j * X.length = j₀ * X.length + (j - j₀) * X.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have eN : (N₀ + (j - j₀)) * X.length = N₀ * X.length + (j - j₀) * X.length := Nat.add_mul _ _ _
  have hpos : L.length + j₀ * X.length + e + (N₀ + (j - j₀)) * X.length - N₀ * X.length =
      L.length + j * X.length + e := by omega
  rw [hpos] at o1 d1
  obtain ⟨o2, d2⟩ := D.left (N₀ + (j - j₀)) N _ (j + 1) u₀ (by omega) hN o1
    (by rw [Nat.add_mul]; omega) (by omega) (by omega)
  exact ⟨o2, d2.mp (d1.mp hn)⟩

theorem pow_inj {m : ℕ} {d₁ d₂ : List α} (hm : 0 < m)
    (h : (List.replicate m d₁).flatten = (List.replicate m d₂).flatten) : d₁ = d₂ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hl := congrArg List.length h
  rw [length_flatten_replicate, length_flatten_replicate] at hl
  have hl' : d₁.length = d₂.length := Nat.eq_of_mul_eq_mul_left (by omega) hl
  rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons] at h
  exact (List.append_inj h hl').1

theorem shape_case2 (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (K : Std C θ lam m X) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    (D : DecLoc C θ lam m tieW L X R N₁) (h1 : Case2 C θ lam m tieW L X R N₁) :
    ∃ (γ N₂ : ℕ) (Lt Rt Y : List α), ∀ N, N₂ ≤ N →
      C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R) = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt := by
  obtain ⟨N₀, j₀, e, u₀, hN₀, hj₀, hj₀N, he, ho₀, hn₀⟩ := h1
  have hXl := K.prim.length_pos
  obtain ⟨b₀, hb₀, hfb₀, hθb₀⟩ := ho₀.root
  set ρ := b₀.length with hρ
  set Kb := C.S * ρ + (C.τ + 1) * ρ with hKb
  set I := N₁ + 10 with hI
  have hlab : ∀ j N, j₀ ≤ j → N₁ ≤ N → j + 9 ≤ N →
      OccAt C θ (L ++ (List.replicate N X).flatten ++ R) (L.length + j * X.length + e) u₀ ∧
      L.length + j * X.length + e ∈ cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R) :=
    fun j N hj hN hjN => case2_label D hN₀ hj₀ hj₀N he ho₀ hn₀ hj hN hjN
  have hρb : ∀ j N, j₀ ≤ j → N₁ ≤ N → j + 9 ≤ N → ∀ P x k y S b,
      (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).Occ C
        (L.length + j * X.length + e) P x k y S b → x ++ k ++ y = u₀ ∧ b.length = ρ := by
    intro j N hj hN hjN P x k y S b ho
    obtain ⟨hu, -⟩ := occ_word_of_occAt hC (HA N hN) (hlab j N hj hN hjN).1 ho
    obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
    refine ⟨hu, ?_⟩
    rw [hu] at hfb
    have hk : k.length ≤ u₀.length := by rw [← hu]; simp only [List.length_append]; omega
    exact (hC.root_length_eq hbr hb₀ hfb hfb₀ (by omega)).symm
  have hend : ∀ j N, j₀ ≤ j → N₁ ≤ N → j + 9 ≤ N →
      L.length + j * X.length + e + u₀.length < L.length + (j + 3) * X.length := by
    intro j N hj hN hjN
    by_contra hc
    have := common_lt_two hC K (W := L ++ (List.replicate N X).flatten ++ R) rfl
      (hlab j N hj hN hjN).1 (p := L.length + j * X.length + e)
      (q := L.length + (j + 3) * X.length) le_rfl (by omega)
      (by rw [Nat.add_mul]; omega) (by omega)
      (by have : (j + 3) * X.length ≤ N * X.length := Nat.mul_le_mul_right _ (by omega); omega)
    rw [Nat.add_mul] at this
    omega
  have hF : ∀ j, ∃ Pu : List α × List α, j₀ ≤ j → ∀ i, I ≤ i → ∀ P x k y S b,
      ((TState.ofWord C θ (L ++ (List.replicate (i + j) X).flatten ++ R)).run C
        ((cfg C θ lam m tieW (L ++ (List.replicate (i + j) X).flatten ++ R)).filter
          (fun a => decide (a < L.length + j * X.length + e)))).Occ C
        (L.length + j * X.length + e) P x k y S b → P = Pu.1 ∧ x ++ k ++ y = Pu.2 := by
    intro j
    by_cases hj : j₀ ≤ j
    swap
    · exact ⟨([], []), fun h => absurd h hj⟩
    have HN' := HA (I + j) (by omega)
    obtain ⟨o', n'⟩ := hlab j (I + j) hj (by omega) (by omega)
    have hmem : L.length + j * X.length + e ∈ ((TState.ofWord C θ
        (L ++ (List.replicate (I + j) X).flatten ++ R)).run C
        ((cfg C θ lam m tieW (L ++ (List.replicate (I + j) X).flatten ++ R)).filter
          (fun a => decide (a < L.length + j * X.length + e)))).labels := by
      rw [TC.mem_labels_run C _ _ (TState.ofWord_nodup hC HN')]
      refine ⟨label_of_occAt hC HN' o', fun h => ?_⟩
      rw [List.mem_filter] at h
      simp at h
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀', ho'⟩ := TState.occ_exists
      (TState.invG_run hC HN'.S_pos HN'.S_le HN'.τ_le _ _ (TState.ofWord_invG hC HN')) hmem
    refine ⟨(P₀, x₀ ++ k₀ ++ y₀), fun _ i hi P x k y S b ho => ?_⟩
    have HN := HA (i + j) (by omega)
    obtain ⟨o, n⟩ := hlab j (i + j) hj (by omega) (by omega)
    have hγ := gammaL_eq hC D HA (j := j) he (N := i + j) (N' := I + j) (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨x', k', y', S', b', ho'', heq⟩ := left_det' hC
      (split_pow L X R (a := j + 9) (b := i + j - (j + 9)) (by omega))
      (split_pow L X R (a := j + 9) (b := I + j - (j + 9)) (by omega)) HN HN'
      (((canCfgW_nodup hC HN _ _ _).sublist (List.filter_sublist)))
      (fun a ha => by
        rw [List.mem_filter] at ha
        exact ⟨mem_labels_of_canCfg ha.1, by simpa using ha.2⟩)
      (label_of_occAt hC HN o)
      (fun h => by rw [List.mem_filter] at h; simp at h)
      (fun P₁ x₁ k₁ y₁ S₁ b₁ h₁ => by
        obtain ⟨hu, hP⟩ := occ_word_of_occAt hC HN o h₁
        have := hend j (i + j) hj (by omega) (by omega)
        rw [List.length_append, hu, hP]
        simp only [List.length_append, length_flatten_replicate]
        rw [Nat.add_mul] at this ⊢
        omega) ho
    rw [hγ] at ho''
    obtain ⟨e1, e2, e3, e4, -, -⟩ := TState.occ_unique hC ho'' ho'
    exact ⟨e1, by rw [heq, e2, e3, e4]⟩
  have hG : ∀ i, ∃ uS : List α × List α, I ≤ i → ∀ j, j₀ ≤ j → ∀ P x k y S b,
      ((TState.ofWord C θ (L ++ (List.replicate (i + j) X).flatten ++ R)).run C
        ((cfg C θ lam m tieW (L ++ (List.replicate (i + j) X).flatten ++ R)).filter
          (fun a => decide (L.length + j * X.length + e < a)))).Occ C
        (L.length + j * X.length + e) P x k y S b → x ++ k ++ y = uS.1 ∧ S = uS.2 := by
    intro i
    by_cases hi : I ≤ i
    swap
    · exact ⟨([], []), fun h => absurd h hi⟩
    have HN'' := HA (i + j₀) (by omega)
    obtain ⟨o'', n''⟩ := hlab j₀ (i + j₀) le_rfl (by omega) (by omega)
    have hmem : L.length + j₀ * X.length + e ∈ ((TState.ofWord C θ
        (L ++ (List.replicate (i + j₀) X).flatten ++ R)).run C
        ((cfg C θ lam m tieW (L ++ (List.replicate (i + j₀) X).flatten ++ R)).filter
          (fun a => decide (L.length + j₀ * X.length + e < a)))).labels := by
      rw [TC.mem_labels_run C _ _ (TState.ofWord_nodup hC HN'')]
      refine ⟨label_of_occAt hC HN'' o'', fun h => ?_⟩
      rw [List.mem_filter] at h
      simp at h
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀', ho'⟩ := TState.occ_exists
      (TState.invG_run hC HN''.S_pos HN''.S_le HN''.τ_le _ _ (TState.ofWord_invG hC HN'')) hmem
    refine ⟨(x₀ ++ k₀ ++ y₀, S₀), fun _ j hj P x k y S b ho => ?_⟩
    have HN := HA (i + j) (by omega)
    obtain ⟨o, n⟩ := hlab j (i + j) hj (by omega) (by omega)
    have hR₁ : (L ++ (List.replicate (j - 1) X).flatten).length = L.length + (j - 1) * X.length := by
      simp only [List.length_append, length_flatten_replicate]
    have hR₂ : (L ++ (List.replicate (j₀ - 1) X).flatten).length =
        L.length + (j₀ - 1) * X.length := by
      simp only [List.length_append, length_flatten_replicate]
    have ej1 : (j - 1) * X.length = (j₀ - 1) * X.length + (j - j₀) * X.length := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have ej2 : j * X.length = (j - 1) * X.length + X.length := by
      rw [show j = (j - 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    have ej3 : j * X.length = j₀ * X.length + (j - j₀) * X.length := by
      rw [← Nat.add_mul]
      congr 1
      omega
    obtain ⟨P', x', k', y', b', ho'', heq⟩ := right_det' hC hcan
      (split_pow L X R (a := j - 1) (b := i + 1) (by omega))
      (split_pow L X R (a := j₀ - 1) (b := i + 1) (by omega)) HN HN''
      (((canCfgW_nodup hC HN _ _ _).sublist (List.filter_sublist)))
      (fun a ha => by
        rw [List.mem_filter] at ha
        exact ⟨mem_labels_of_canCfg ha.1, by simpa using ha.2⟩)
      (label_of_occAt hC HN o) (by rw [hR₁]; omega) ho
    have hγ := gammaR2_eq hC D HA (i := i) (j := j) (J := j₀) (e := e) hj₀ hj (by omega)
      (g := fun a => a + (L ++ (List.replicate (j₀ - 1) X).flatten).length -
        (L ++ (List.replicate (j - 1) X).flatten).length)
      (fun a ha => by simp only [hR₁, hR₂]; omega)
    rw [hγ] at ho''
    have hc : L.length + j * X.length + e + (L ++ (List.replicate (j₀ - 1) X).flatten).length -
        (L ++ (List.replicate (j - 1) X).flatten).length = L.length + j₀ * X.length + e := by
      rw [hR₁, hR₂]
      omega
    rw [hc] at ho''
    obtain ⟨-, e2, e3, e4, e5, -⟩ := TState.occ_unique hC ho'' ho'
    exact ⟨by rw [heq, e2, e3, e4], e5⟩
  choose Pu hPu using hF
  choose uS huS using hG
  have hτ1 : 1 ≤ C.τ := by have := K.hτ4; omega
  have hcut : ∀ i j, I ≤ i → j₀ ≤ j → ∃ W Z d,
      C.canR θ lam m (tieW (L ++ (List.replicate (i + j) X).flatten ++ R))
        (L ++ (List.replicate (i + j) X).flatten ++ R) = W ++ (List.replicate C.τ d).flatten ++ Z ∧
      d ∈ C.Root ∧
      C.cls W = C.cls ((Pu j).1 ++ (lwin C (Pu j).2 ρ).take (tcut C (Pu j).2 ρ)) ∧
      C.cls Z = C.cls ((rwin C u₀.length (uS i).1 ρ).drop (C.τ * ρ) ++ (uS i).2) ∧
      (lwin C (Pu j).2 ρ).drop (tcut C (Pu j).2 ρ) = (List.replicate (C.τ + 1) d).flatten ∧
      (rwin C u₀.length (uS i).1 ρ).take (C.τ * ρ) = (List.replicate C.τ d).flatten := by
    intro i j hi hj
    have HN := HA (i + j) (by omega)
    obtain ⟨o, n⟩ := hlab j (i + j) hj (by omega) (by omega)
    obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists (TState.ofWord_invG hC HN)
      (label_of_occAt hC HN o)
    obtain ⟨hu, hb⟩ := hρb j (i + j) hj (by omega) (by omega) P x k y S b ho
    obtain ⟨PL, xL, bL, yR, SR, bR, W, Z, d, hoL, hoR, hW, hd, h1, h2, h3, h4⟩ :=
      single_split2 hC HN n ho
    obtain ⟨eP, eu⟩ := hPu j hj i hi PL xL k y S bL hoL
    obtain ⟨eu', eS⟩ := huS i hi j hj P x k yR SR bR hoR
    rw [eP, eu, hb] at h1
    rw [hu, eu', eS, hb] at h2
    rw [eu, hb] at h3
    rw [hu, eu', hb] at h4
    exact ⟨W, Z, d, hW, hd, h1, h2, h3, h4⟩
  have hWd : ∀ j, ∃ Wd : List α × List α, j₀ ≤ j → ∀ i, I ≤ i → ∀ W Z d,
      C.canR θ lam m (tieW (L ++ (List.replicate (i + j) X).flatten ++ R))
        (L ++ (List.replicate (i + j) X).flatten ++ R) = W ++ (List.replicate C.τ d).flatten ++ Z →
      C.cls W = C.cls ((Pu j).1 ++ (lwin C (Pu j).2 ρ).take (tcut C (Pu j).2 ρ)) →
      (lwin C (Pu j).2 ρ).drop (tcut C (Pu j).2 ρ) = (List.replicate (C.τ + 1) d).flatten →
      W = Wd.1 ∧ d = Wd.2 := by
    intro j
    by_cases hj : j₀ ≤ j
    swap
    · exact ⟨([], []), fun h => absurd h hj⟩
    obtain ⟨W₀, Z₀, d₀, hW₀, hd₀, h1₀, -, h3₀, -⟩ := hcut I j le_rfl hj
    refine ⟨(W₀, d₀), fun _ i hi W Z d hW h1 h3 => ?_⟩
    have hdd : d = d₀ := pow_inj (by omega) (h3.symm.trans h3₀)
    subst hdd
    refine ⟨?_, rfl⟩
    have m1 := RankCtx.canR_mem hC (HA (i + j) (by omega)) lam m
      (tieW (L ++ (List.replicate (i + j) X).flatten ++ R))
    have m2 := RankCtx.canR_mem hC (HA (I + j) (by omega)) lam m
      (tieW (L ++ (List.replicate (I + j) X).flatten ++ R))
    rw [hW] at m1
    rw [hW₀] at m2
    exact hC.left_determined hd₀ m1 m2 (h1.trans h1₀.symm)
  have hZd : ∀ i, ∃ Zd : List α × List α, I ≤ i → ∀ j, j₀ ≤ j → ∀ W Z d,
      C.canR θ lam m (tieW (L ++ (List.replicate (i + j) X).flatten ++ R))
        (L ++ (List.replicate (i + j) X).flatten ++ R) = W ++ (List.replicate C.τ d).flatten ++ Z →
      C.cls Z = C.cls ((rwin C u₀.length (uS i).1 ρ).drop (C.τ * ρ) ++ (uS i).2) →
      (rwin C u₀.length (uS i).1 ρ).take (C.τ * ρ) = (List.replicate C.τ d).flatten →
      Z = Zd.1 ∧ d = Zd.2 := by
    intro i
    by_cases hi : I ≤ i
    swap
    · exact ⟨([], []), fun h => absurd h hi⟩
    obtain ⟨W₀, Z₀, d₀, hW₀, hd₀, -, h2₀, -, h4₀⟩ := hcut i j₀ hi le_rfl
    refine ⟨(Z₀, d₀), fun _ j hj W Z d hW h2 h4 => ?_⟩
    have hdd : d = d₀ := pow_inj (by omega) (h4.symm.trans h4₀)
    subst hdd
    refine ⟨?_, rfl⟩
    have m1 := RankCtx.canR_mem hC (HA (i + j) (by omega)) lam m
      (tieW (L ++ (List.replicate (i + j) X).flatten ++ R))
    have m2 := RankCtx.canR_mem hC (HA (i + j₀) (by omega)) lam m
      (tieW (L ++ (List.replicate (i + j₀) X).flatten ++ R))
    rw [hW] at m1
    rw [hW₀] at m2
    exact hC.right_determined hd₀ m1 m2 (h2.trans h2₀.symm)
  choose Wd hWd' using hWd
  choose Zd hZd' using hZd
  have hsplit : ∀ i j, max I j₀ ≤ i → max I j₀ ≤ j → 0 ≤ i + j →
      (fun N => C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R)) (i + j) =
      ((Wd j).1 ++ (List.replicate C.τ (Wd j).2).flatten) ++ (Zd i).1 := by
    intro i j hi hj _
    have hi' : I ≤ i := le_of_max_le_left hi
    have hj' : j₀ ≤ j := le_of_max_le_right hj
    obtain ⟨W, Z, d, hW, hd, h1, h2, h3, h4⟩ := hcut i j hi' hj'
    obtain ⟨e1, e2⟩ := hWd' j hj' i hi' W Z d hW h1 h3
    obtain ⟨e3, -⟩ := hZd' i hi' j hj' W Z d hW h2 h4
    show C.canR θ lam m (tieW (L ++ (List.replicate (i + j) X).flatten ++ R))
      (L ++ (List.replicate (i + j) X).flatten ++ R) = _
    rw [hW, e1, e2, e3]
  obtain ⟨γ, N₃, Lt, Rt, Y, hY⟩ := shape_of_split
    (W := fun N => C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
      (L ++ (List.replicate N X).flatten ++ R))
    (F := fun j => (Wd j).1 ++ (List.replicate C.τ (Wd j).2).flatten)
    (G := fun i => (Zd i).1) hsplit
  exact ⟨γ, N₃, Lt, Rt, Y, fun N hN => hY N hN⟩

def Case3 (C : RankCtx α) (θ : ℕ) (L X R : List α) (N₁ : ℕ) : Prop :=
  ∀ (N j e : ℕ) (u : List α), N₁ ≤ N → 8 ≤ j → j + 9 ≤ N → e < X.length →
    ¬ OccAt C θ (L ++ (List.replicate N X).flatten ++ R) (L.length + j * X.length + e) u

theorem take_append_ge (P Q : List α) {n : ℕ} (h : P.length ≤ n) :
    (P ++ Q).take n = P ++ Q.take (n - P.length) := by
  rw [List.take_append, List.take_of_length_le h]

theorem sep_of_block (hSτ : C.S ≤ C.τ) {a M : List α} (ha : a ∈ C.Root)
    (h : (List.replicate C.τ a).flatten <:+: M) : C.Sep M :=
  ⟨(List.replicate C.τ a).flatten, a, ha, ⟨C.τ, List.infix_refl _⟩, h, by
    rw [length_flatten_replicate]
    exact Nat.mul_le_mul_right _ hSτ⟩

theorem c3_split (hC : C.Axioms) {L R : List α} {N₁ : ℕ} (hX : 0 < X.length)
    (h3 : Case3 C θ L X R N₁) {N : ℕ} (hN : N₁ ≤ N)
    (H : C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R)) {a : ℕ}
    (ha : a ∈ (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).labels) :
    a < L.length + 8 * X.length ∨ L.length + (N - 8) * X.length ≤ a := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨u, hu⟩ := OccAt.of_label hC H ha
  have hqr : X.length * ((a - L.length) / X.length) + (a - L.length) % X.length =
      a - L.length := Nat.div_add_mod _ _
  have hr : (a - L.length) % X.length < X.length := Nat.mod_lt _ hX
  have hq8 : 8 ≤ (a - L.length) / X.length := (Nat.le_div_iff_mul_le hX).mpr (by omega)
  have hqBase : (a - L.length) / X.length < N - 8 := (Nat.div_lt_iff_lt_mul hX).mpr (by omega)
  apply h3 N ((a - L.length) / X.length) ((a - L.length) % X.length) u hN hq8 (by omega) hr
  have e : a = L.length + (a - L.length) / X.length * X.length + (a - L.length) % X.length := by
    rw [Nat.mul_comm ((a - L.length) / X.length)]
    omega
  rw [← e]
  exact hu

theorem c3_left_end (hC : C.Axioms) (K : Std C θ lam m X) {L R : List α} {N : ℕ} (hN : 10 ≤ N)
    (H : C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R)) {a : ℕ}
    (ha8 : a < L.length + 8 * X.length) {P x k y S b : List α}
    (ho : (TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).Occ C a P x k y S b) :
    (P ++ (x ++ k ++ y)).length < L.length + 10 * X.length := by
  have hXl := K.prim.length_pos
  obtain ⟨hP, hl⟩ := TState.ofWord_occ hC H ho
  have hoc : OccAt C θ (L ++ (List.replicate N X).flatten ++ R) a (x ++ k ++ y) := ⟨P, S, hl, hP⟩
  by_contra hc
  have := common_lt_two hC K (W := L ++ (List.replicate N X).flatten ++ R) rfl hoc
    (p := max a L.length) (q := L.length + 10 * X.length) (le_max_left _ _) (le_max_right _ _)
    (by omega) (by simp only [List.length_append] at hc ⊢; omega)
    (by have : 10 * X.length ≤ N * X.length := Nat.mul_le_mul_right _ hN; omega)
  omega

theorem c3_left_occ (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {γ : List ℕ}
    (hγs : γ.Pairwise (· < ·)) (hγl : ∀ ρ ∈ γ, ρ ∈ (TState.ofWord C θ A).labels) {a : ℕ}
    (haγ : ∀ ρ ∈ γ, a < ρ) {P x k y S b : List α}
    (h : (TState.ofWord C θ A).Occ C a P x k y S b)
    (hsep : ∀ ρ ∈ γ, (P ++ (x ++ k ++ y)).length ≤ ρ ∧
      C.Sep ((A.take ρ).drop (P ++ (x ++ k ++ y)).length)) :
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
    obtain ⟨hend, hsepM⟩ := hsep ρ (by simp)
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
    rw [hMρ'] at hS
    exact TState.iso_left_of_sep K.ax K.S1 K.Sle K.τS ht₀ hnd₀ hsucc₀ h₂ hoρ' hsepM hS h'
  · push Not at hsucc
    obtain ⟨P₁, x₁, y₁, S₁, b₁, h₁, hb₁, -, -, -, hey⟩ := TState.occ_run K.ax K.S1 K.Sle K.τS
      (List.nodup_reverse.mpr hγnd)
      (fun hm => absurd (haγ a (List.mem_reverse.mp hm)) (lt_irrefl a)) _ hs h
    have hy₁ : y₁.length = y.length := hey (fun ℓ hℓ e => hsucc ℓ (List.mem_reverse.mp hℓ) e)
    obtain ⟨-, -, -, ey, -, -⟩ := TState.occ_unique K.ax h₁ h'
    exact hyeq hfb' hb' (by rw [← ey, hy₁])

noncomputable def gR (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tieW : List α → ℕ → Bool)
    (L X R : List α) (N : ℕ) : List ℕ :=
  (cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R)).filter
    (fun b => !decide (b < L.length + (N - 9) * X.length + 0))

noncomputable def gL (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tieW : List α → ℕ → Bool)
    (L X R : List α) (N : ℕ) : List ℕ :=
  (cfg C θ lam m tieW (L ++ (List.replicate N X).flatten ++ R)).filter
    (fun b => decide (b < L.length + 8 * X.length + 0))

theorem c3_phaseR (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (hSτ : C.S ≤ C.τ) (K : Std C θ lam m X) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    (D : DecLoc C θ lam m tieW L X R N₁) (h3 : Case3 C θ L X R N₁)
    {a U V : List α} (ha : a ∈ C.Root)
    (hUV : X ++ X = U ++ (List.replicate C.τ a).flatten ++ V) :
    ∃ T : List α, ∀ N, N₁ + 30 ≤ N →
      ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
        (gR C θ lam m tieW L X R N).reverse).word =
        L ++ (List.replicate (N - 14) X).flatten ++ U ++ (List.replicate C.τ a).flatten ++ T := by
  have hXl := K.prim.length_pos
  have hww := winv_winv hC.inv_inv
  set Nr := N₁ + 30 with hNr
  have hX4 : ∀ M, (List.replicate (4 + M) X).flatten =
      (U ++ (List.replicate C.τ a).flatten ++ V) ++ (U ++ (List.replicate C.τ a).flatten ++ V) ++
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
    refine ⟨V ++ (U ++ (List.replicate C.τ a).flatten ++ V) ++ (List.replicate 10 X).flatten ++ R,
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
          winv C.inv (W' ++ (List.replicate C.τ (winv C.inv a)).flatten ++
            (winv C.inv U ++ winv C.inv (L ++ (List.replicate (N - 14) X).flatten))) ∧
        ((TState.ofWord C θ (winv C.inv (L ++ (List.replicate Nr X).flatten ++ R))).run C
          ((gR C θ lam m tieW L X R Nr).reverse.map
            (mirLab C θ (L ++ (List.replicate Nr X).flatten ++ R)))).word =
          W' ++ (List.replicate C.τ (winv C.inv a)).flatten ++
            (winv C.inv U ++ winv C.inv (L ++ (List.replicate (Nr - 14) X).flatten)) := by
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
            ((U ++ (List.replicate C.τ a).flatten ++ V) ++
              (U ++ (List.replicate C.τ a).flatten ++ V) ++
              ((List.replicate 10 X).flatten ++ R)) := by
        intro M hM
        rw [split_pow L X R (N := M) (a := M - 14) (b := 14) (by omega), show (14 : ℕ) = 4 + 10 from rfl, hX4]
        simp only [List.append_assoc]
      have hlenU : (U ++ (List.replicate C.τ a).flatten ++ V).length = 2 * X.length := by
        have := congrArg List.length hUV
        simp only [List.length_append] at this ⊢
        omega
      have hblk : ∀ M (c : ℕ), 14 ≤ M →
          L.length + (M - 10) * X.length ≤ c →
          (L ++ (List.replicate M X).flatten ++ R).take c =
            (L ++ (List.replicate (M - 14) X).flatten) ++
              ((U ++ (List.replicate C.τ a).flatten ++ V) ++
                (U ++ (List.replicate C.τ a).flatten ++ V) ++
                ((List.replicate 10 X).flatten ++ R).take (c - (L.length + (M - 10) * X.length))) := by
        intro M c hM hc
        have hl1 : (L ++ (List.replicate (M - 14) X).flatten).length =
            L.length + (M - 14) * X.length := by
          simp only [List.length_append, length_flatten_replicate]
        have eMid : (M - 10) * X.length = (M - 14) * X.length + 4 * X.length := by
          rw [← Nat.add_mul]
          congr 1
          omega
        have hBB : ((U ++ (List.replicate C.τ a).flatten ++ V) ++
            (U ++ (List.replicate C.τ a).flatten ++ V)).length = 4 * X.length := by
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
      have hbw : ∀ (P₀ : List α), winv C.inv (P₀ ++ ((U ++ (List.replicate C.τ a).flatten ++ V) ++
          (U ++ (List.replicate C.τ a).flatten ++ V) ++ Q)) =
          (winv C.inv Q ++ winv C.inv V ++ (List.replicate C.τ (winv C.inv a)).flatten) ++
            ((winv C.inv U ++ winv C.inv V) ++ (List.replicate C.τ (winv C.inv a)).flatten ++
              (winv C.inv U ++ winv C.inv P₀)) := by
        intro P₀
        simp only [winv_append, winv_pow, List.append_assoc]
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
      obtain ⟨W', e₁, e₂⟩ := left_phase_ofWord hC ewN ewNr HiN HiNr
        (γ := t.reverse.map (mirLab C θ (L ++ (List.replicate N X).flatten ++ R)))
        (a₀ := mirLab C θ (L ++ (List.replicate N X).flatten ++ R) ρ)
        (N := winv C.inv Q ++ winv C.inv V ++ (List.replicate C.τ (winv C.inv a)).flatten)
        (M₀ := winv C.inv U ++ winv C.inv V)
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
        (hC.root_inv a ha) (sep_of_block hSτ (hC.root_inv a ha) (List.suffix_append _ _).isInfix)
        ho₁ ho₂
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

theorem tracked_common_prefix' (hC : C.Axioms) {A A' Z R₁ R₂ : List α} (hA : A = Z ++ R₁)
    (hA' : A' = Z ++ R₂) (H : C.WordHyp θ A) (H' : C.WordHyp θ A') {p : ℕ}
    {P x k y S b : List α} (ho : (TState.ofWord C θ A).Occ C p P x k y S b)
    (hlt : P.length + (x ++ k ++ y).length < Z.length) :
    p ∈ (TState.ofWord C θ A').labels ∧
      ∃ x' k' y' S' b', (TState.ofWord C θ A').Occ C p P x' k' y' S' b' ∧
        x' ++ k' ++ y' = x ++ k ++ y := by
  subst hA hA'
  exact L519.tracked_common_prefix hC H H' ho hlt

theorem shape_case3 (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (hSτ : C.S ≤ C.τ) (K : Std C θ lam m X) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    (D : DecLoc C θ lam m tieW L X R N₁) (h3 : Case3 C θ L X R N₁) :
    ∃ (γ N₂ : ℕ) (Lt Rt Y : List α), ∀ N, N₂ ≤ N →
      C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R) = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt := by
  have hXl := K.prim.length_pos
  obtain ⟨a, U, V, ha, hUV⟩ := r78_block K
  obtain ⟨T, hT⟩ := c3_phaseR hC hcan hSτ K HA D h3 ha hUV
  set Nr := N₁ + 30 with hNr
  have hlenU : (U ++ (List.replicate C.τ a).flatten ++ V).length = 2 * X.length := by
    have := congrArg List.length hUV
    simp only [List.length_append] at this ⊢
    omega
  have hX4 : ∀ M, (List.replicate (4 + M) X).flatten =
      (U ++ (List.replicate C.τ a).flatten ++ V) ++ (U ++ (List.replicate C.τ a).flatten ++ V) ++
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
      U ++ (List.replicate C.τ a).flatten ++ T, X, fun N hN => ?_⟩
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
          W ++ (List.replicate C.τ a).flatten ++ (V ++ (List.replicate (N - 28) X).flatten ++
            (U ++ (List.replicate C.τ a).flatten ++ T)) ∧
        ((TState.ofWord C θ (L ++ (List.replicate Nr X).flatten ++ R)).run C
          (γ' ++ [a₀])).word =
          W ++ (List.replicate C.τ a).flatten ++ (V ++ (List.replicate (Nr - 14) X).flatten ++ R) := by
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
          e ≤ ρ ∧ C.Sep (((L ++ (List.replicate N X).flatten ++ R).take ρ).drop e) := by
        intro e he ρ hρ
        have hρ' := (hmemR N (by omega) ρ hρ).2
        refine ⟨by omega, ?_⟩
        apply sep_of_block hSτ ha
        rw [split_pow L X R (N := N) (a := 10) (b := N - 10) (by omega),
          show N - 10 = 2 + (N - 12) by omega, flatten_replicate_add,
          show (List.replicate 2 X).flatten = X ++ X by simp, hUV,
          take_append_ge _ _ (by rw [hLMid]; omega)]
        rw [List.drop_append_of_le_length (by rw [hLMid]; omega)]
        have hB : (U ++ (List.replicate C.τ a).flatten ++ V ++
            (List.replicate (N - 12) X).flatten ++ R).take
              (ρ - (L ++ (List.replicate 10 X).flatten).length) =
            (U ++ (List.replicate C.τ a).flatten) ++ (V ++ ((List.replicate (N - 12) X).flatten ++
              R)).take (ρ - (L ++ (List.replicate 10 X).flatten).length -
                (U ++ (List.replicate C.τ a).flatten).length) := by
          rw [show U ++ (List.replicate C.τ a).flatten ++ V ++ (List.replicate (N - 12) X).flatten ++
              R = (U ++ (List.replicate C.τ a).flatten) ++ (V ++ ((List.replicate (N - 12) X).flatten ++
                R)) by simp only [List.append_assoc]]
          apply take_append_ge
          rw [hLMid]
          simp only [List.length_append] at hlenU ⊢
          omega
        rw [hB]
        exact ⟨(L ++ (List.replicate 10 X).flatten).drop e ++ U,
          (V ++ ((List.replicate (N - 12) X).flatten ++ R)).take
            (ρ - (L ++ (List.replicate 10 X).flatten).length -
              (U ++ (List.replicate C.τ a).flatten).length), by simp only [List.append_assoc]⟩
      have ha₀N : a₀ ∈ gL C θ lam m tieW L X R N := by rw [hgL N hN, ← hdec]; simp
      obtain ⟨ha₀l, ha₀8⟩ := hmemL N (by omega) a₀ ha₀N
      obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs ha₀l
      have hend := c3_left_end hC K (by omega) HN ha₀8 ho
      obtain ⟨S', b', ho'⟩ := c3_left_occ hC HN hRs (fun ρ hρ => (hmemR N (by omega) ρ hρ).1)
        (fun ρ hρ => by have := (hmemR N (by omega) ρ hρ).2; omega) ho
        (fun ρ hρ => hsep _ (by omega) ρ hρ)
      obtain ⟨-, x₂, k₂, y₂, S₂, b₂, ho₂, hu₂⟩ := tracked_common_prefix' hC
        (split_pow L X R (N := N) (a := 14) (b := N - 14) (by omega))
        (split_pow L X R (N := Nr) (a := 14) (b := Nr - 14) (by omega)) HN HNr ho
        (by simp only [List.length_append, length_flatten_replicate] at hend ⊢; omega)
      have hWR := hT N (by omega)
      have eMid : L ++ (List.replicate (N - 14) X).flatten = (L ++ (List.replicate 10 X).flatten) ++
          ((U ++ (List.replicate C.τ a).flatten ++ V) ++ (U ++ (List.replicate C.τ a).flatten ++ V) ++
            (List.replicate (N - 28) X).flatten) := by
        rw [show N - 14 = 10 + (4 + (N - 28)) by omega, flatten_replicate_add, hX4]
        simp only [List.append_assoc]
      have eMidr : L ++ (List.replicate Nr X).flatten ++ R = (L ++ (List.replicate 10 X).flatten) ++
          ((U ++ (List.replicate C.τ a).flatten ++ V) ++ (U ++ (List.replicate C.τ a).flatten ++ V) ++
            (List.replicate (Nr - 14) X).flatten ++ R) := by
        have : (List.replicate Nr X).flatten = (List.replicate 10 X).flatten ++
            (List.replicate (4 + (Nr - 14)) X).flatten := by
          rw [← flatten_replicate_add]
          congr 2
          omega
        rw [this, hX4]
        simp only [List.append_assoc]
      have hS' : S' = ((L ++ (List.replicate 10 X).flatten).drop (P ++ (x ++ k ++ y)).length ++ U ++
          (List.replicate C.τ a).flatten) ++ ((V ++ U) ++ (List.replicate C.τ a).flatten ++
            (V ++ (List.replicate (N - 28) X).flatten ++
              (U ++ (List.replicate C.τ a).flatten ++ T))) := by
        have hw := TState.occ_word ho'
        rw [hWR, eMid] at hw
        have h1 : ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
            (gR C θ lam m tieW L X R N).reverse).word.drop (P ++ (x ++ k ++ y)).length = S' := by
          rw [TState.occ_word ho']
          exact List.drop_left
        have hw' : ((TState.ofWord C θ (L ++ (List.replicate N X).flatten ++ R)).run C
            (gR C θ lam m tieW L X R N).reverse).word = (L ++ (List.replicate 10 X).flatten) ++
            ((U ++ (List.replicate C.τ a).flatten ++ V) ++ (U ++ (List.replicate C.τ a).flatten ++ V) ++
              (List.replicate (N - 28) X).flatten ++ U ++ (List.replicate C.τ a).flatten ++ T) := by
          rw [hWR, eMid]
          simp only [List.append_assoc]
        rw [← h1, hw', List.drop_append_of_le_length (by rw [hLMid]; exact hend.le)]
        simp only [List.append_assoc]
      have hS₂ : S₂ = ((L ++ (List.replicate 10 X).flatten).drop (P ++ (x ++ k ++ y)).length ++ U ++
          (List.replicate C.τ a).flatten) ++ ((V ++ U) ++ (List.replicate C.τ a).flatten ++
            (V ++ (List.replicate (Nr - 14) X).flatten ++ R)) := by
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
          exact ⟨(List.replicate (N - 28) X).flatten ++ U ++ (List.replicate C.τ a).flatten ++ T,
            by simp only [List.append_assoc]⟩
        · rw [TState.ofWord_word, split_pow L X R (N := Nr) (a := 14) (b := Nr - 14) (by omega)]
          exact ⟨(List.replicate (Nr - 14) X).flatten ++ R, by simp only [List.append_assoc]⟩
        · intro c ⟨hcl, hc8⟩
          refine ⟨(TC.mem_labels_run C _ _ hnd).mpr ⟨hcl, fun hm => ?_⟩, ?_⟩
          · have := (hmemR N (by omega) c (List.mem_reverse.mp hm)).2
            omega
          · obtain ⟨Pc, xc, kc, yc, Sc, bc, hoc⟩ := TState.occ_exists hs hcl
            have := c3_left_end hC K (by omega) HN hc8 hoc
            exact (tracked_common_prefix' hC
              (split_pow L X R (N := N) (a := 14) (b := N - 14) (by omega))
              (split_pow L X R (N := Nr) (a := 14) (b := Nr - 14) (by omega)) HN HNr hoc
              (by simp only [List.length_append, length_flatten_replicate] at this ⊢; omega)).1
        · intro c ⟨hcl, hc8⟩ Pc xc kc yc Sc bc hoc
          obtain ⟨Pc₀, xc₀, kc₀, yc₀, Sc₀, bc₀, hoc₀⟩ := TState.occ_exists hs hcl
          have hendc := c3_left_end hC K (by omega) HN hc8 hoc₀
          obtain ⟨Sc', bc', hoc'⟩ := c3_left_occ hC HN hRs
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
      obtain ⟨W, e₁, e₂⟩ := left_phase K'
        (TState.invG_run K'.ax K'.S1 K'.Sle K'.τS _ _ hs) (TState.labels_run_nodup C _ _ hnd)
        (sorted_run _ _ hsort) (TState.ofWord_invG hC HNr) (TState.ofWord_nodup hC HNr)
        (TState.ofWord_sorted hC HNr) hsimP hγ'nd hγD ⟨ha₀l, ha₀8⟩ hγ'a ha
        (sep_of_block hSτ ha (List.suffix_append _ _).isInfix) ho' ho₂
      refine ⟨W, ?_, e₂⟩
      rw [hcanEq N hN, hgL N hN, ← hdec]
      exact e₁
    obtain ⟨Wr, -, eWr⟩ := key Nr le_rfl
    refine ⟨28, Nr + 28, Wr ++ (List.replicate C.τ a).flatten ++ V,
      U ++ (List.replicate C.τ a).flatten ++ T, X, fun N hN => ?_⟩
    obtain ⟨W, e₁, e₂⟩ := key N (by omega)
    have hW : W = Wr := by
      have := e₂.symm.trans eWr
      simp only [List.append_assoc] at this
      exact List.append_cancel_right this
    rw [e₁, hW]
    simp only [List.append_assoc]

end Family

section Final

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {tieW : List α → ℕ → Bool}
  {X : List α}

def FracShapeLoc (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tieW : List α → ℕ → Bool)
    (X : List α) : Prop :=
  ∀ (L R : List α) (N₁ : ℕ),
    (∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R)) →
    DecLoc C θ lam m tieW L X R N₁ →
    ∃ (γ N₂ : ℕ) (Lt Rt Y : List α), ∀ N, N₂ ≤ N →
      C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R) = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt

theorem shapeXqLoc_holds (hC : C.Axioms)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X)) (hSτ : C.S ≤ C.τ)
    (K : Std C θ lam m X) : FracShapeLoc C θ lam m tieW X := by
  intro L R N₁ HA D
  by_cases h1 : Case1 C θ lam m tieW L X R N₁
  · exact shape_case1 hC hcan K HA D h1
  · by_cases h3 : Case3 C θ L X R N₁
    · exact shape_case3 hC hcan hSτ K HA D h3
    · apply shape_case2 hC hcan K HA D
      unfold Case3 at h3
      push Not at h3
      obtain ⟨N, j, e, u, hN, hj, hjN, he, ho⟩ := h3
      refine ⟨N, j, e, u, hN, hj, hjN, he, ho, ?_⟩
      by_contra hn
      exact h1 ⟨N, j, e, u, hN, hj, hjN, he, ho, hn⟩

theorem cjR_of_shape (hC : C.Axioms) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    {γ N₂ : ℕ} {Lt Rt Y : List α}
    (hY : ∀ N, N₂ ≤ N → C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
      (L ++ (List.replicate N X).flatten ++ R) = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt) :
    CjR C X Y := by
  have h1 := hY (N₂ + γ + N₁) (by omega)
  have h2 := hY (N₂ + γ + N₁ + 1) (by omega)
  have c1 := h71_canR_cls hC (HA (N₂ + γ + N₁) (by omega)) lam m
    (tieW (L ++ (List.replicate (N₂ + γ + N₁) X).flatten ++ R))
  have c2 := h71_canR_cls hC (HA (N₂ + γ + N₁ + 1) (by omega)) lam m
    (tieW (L ++ (List.replicate (N₂ + γ + N₁ + 1) X).flatten ++ R))
  rw [h1] at c1
  rw [h2, show N₂ + γ + N₁ + 1 - γ = (N₂ + γ + N₁ - γ) + 1 by omega, flatten_replicate_succ',
    flatten_replicate_succ'] at c2
  simp only [hC.cls_append, QuotientGroup.mk_mul] at c1 c2
  refine ⟨(C.cls Lt * C.cls (List.replicate (N₂ + γ + N₁ - γ) Y).flatten)⁻¹ *
    (C.cls L * C.cls (List.replicate (N₂ + γ + N₁) X).flatten), ?_⟩
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  exact h71_conj_alg c1 c2

end Final

end S71c

end BurnsideOdd
