import BurnsideOdd.Section71j
import BurnsideOdd.CtxDecideB

namespace BurnsideOdd

namespace S71c

open L510 RankR

section Words

variable {α : Type*}

theorem frac_take_agree {a a' A A' M B B' : List α} (h : FracPower a (A ++ M ++ B))
    (h' : FracPower a' (A' ++ M ++ B')) (ha : 0 < a.length) (hl : a'.length = a.length)
    (hM : a.length ≤ M.length) {t : ℕ} (ht : t ≤ B.length) (ht' : t ≤ B'.length) :
    B.take t = B'.take t := by
  have h1 : FracPower a (A ++ M ++ B.take t) := by
    apply S71.fracPower_infix h
    have : A ++ M ++ B.take t <+: A ++ M ++ B :=
      (List.prefix_append_right_inj _).mpr (List.take_prefix t B)
    exact this.isInfix
  have h2 : FracPower a' (A' ++ M ++ B'.take t) := by
    apply S71.fracPower_infix h'
    have : A' ++ M ++ B'.take t <+: A' ++ M ++ B' :=
      (List.prefix_append_right_inj _).mpr (List.take_prefix t B')
    exact this.isInfix
  exact frac_tail_eq h1 h2 ha hl hM (by simp only [List.length_take]; omega)

theorem frac_drop_agree {a a' A A' M B B' : List α} (h : FracPower a (A ++ M ++ B))
    (h' : FracPower a' (A' ++ M ++ B')) (ha : 0 < a.length) (hl : a'.length = a.length)
    (hM : a.length ≤ M.length) {t : ℕ} (ht : t ≤ A.length) (ht' : t ≤ A'.length) :
    A.drop (A.length - t) = A'.drop (A'.length - t) := by
  have h1 : FracPower a (A.drop (A.length - t) ++ M ++ B) := by
    apply S71.fracPower_infix h
    have : A.drop (A.length - t) ++ M ++ B <:+ A ++ M ++ B :=
      ⟨A.take (A.length - t), by
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc, List.take_append_drop]⟩
    exact this.isInfix
  have h2 : FracPower a' (A'.drop (A'.length - t) ++ M ++ B') := by
    apply S71.fracPower_infix h'
    have : A'.drop (A'.length - t) ++ M ++ B' <:+ A' ++ M ++ B' :=
      ⟨A'.take (A'.length - t), by
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc, List.take_append_drop]⟩
    exact this.isInfix
  exact frac_head_eq h1 h2 ha hl hM (by simp only [List.length_drop]; omega)

theorem take3_le (A M B : List α) {i : ℕ} (hi : i ≤ A.length + M.length) :
    (A ++ M ++ B).take i = (A ++ M).take i := by
  rw [List.take_append, show i - (A ++ M).length = 0 by simp only [List.length_append]; omega]
  simp

theorem take3_ge (A M B : List α) {i : ℕ} (hi : A.length + M.length ≤ i) :
    (A ++ M ++ B).take i = A ++ M ++ B.take (i - (A.length + M.length)) := by
  rw [List.take_append, List.take_of_length_le (by simp only [List.length_append]; omega)]
  simp only [List.length_append]

theorem drop3_le (A M B : List α) {i : ℕ} (hi : i ≤ A.length) :
    (A ++ M ++ B).drop i = A.drop i ++ M ++ B := by
  rw [List.append_assoc, List.drop_append, show i - A.length = 0 by omega, List.drop_zero,
    List.append_assoc]

theorem drop3_ge (A M B : List α) {i : ℕ} (hi : A.length ≤ i) :
    (A ++ M ++ B).drop i = (M ++ B).drop (i - A.length) := by
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hi, List.nil_append]

theorem cut_identity {PL xL k y yR x SR bL bF bR : List α} {ρ Kb : ℕ}
    (hL : FracPower bL (xL ++ k ++ y)) (hF : FracPower bF (xL ++ k ++ yR))
    (hR : FracPower bR (x ++ k ++ yR)) (hρ : 0 < ρ) (hbL : bL.length = ρ) (hbF : bF.length = ρ)
    (hbR : bR.length = ρ) (hk : ρ ≤ k.length) (hy : y.length < yR.length + Kb)
    (hu : Kb ≤ (x ++ k ++ y).length) (huL : Kb ≤ (xL ++ k ++ y).length) :
    PL ++ (xL ++ k ++ yR) ++ SR =
      (PL ++ (xL ++ k ++ y).take ((xL ++ k ++ y).length - Kb)) ++
        ((x ++ k ++ yR).drop ((x ++ k ++ y).length - Kb) ++ SR) := by
  simp only [List.length_append] at hu huL ⊢
  have e1 : (xL ++ k ++ yR).take (xL.length + k.length + y.length - Kb) =
      (xL ++ k ++ y).take (xL.length + k.length + y.length - Kb) := by
    by_cases hc : xL.length + k.length + y.length - Kb ≤ xL.length + k.length
    · rw [take3_le _ _ _ hc, take3_le _ _ _ hc]
    · push Not at hc
      rw [take3_ge _ _ _ hc.le, take3_ge _ _ _ hc.le]
      congr 1
      exact frac_take_agree hF hL (by omega) (by rw [hbL, hbF]) (by rw [hbF]; exact hk)
        (by omega) (by omega)
  have e2 : (xL ++ k ++ yR).drop (xL.length + k.length + y.length - Kb) =
      (x ++ k ++ yR).drop (x.length + k.length + y.length - Kb) := by
    by_cases hc : Kb ≤ k.length + y.length
    · rw [drop3_ge _ _ _ (by omega), drop3_ge _ _ _ (by omega)]
      congr 1
      omega
    · have hA := frac_drop_agree hF hR (by omega) (by rw [hbR, hbF]) (by rw [hbF]; exact hk)
        (t := Kb - (k.length + y.length)) (by omega) (by omega)
      rw [drop3_le _ _ _ (by omega), drop3_le _ _ _ (by omega),
        show xL.length + k.length + y.length - Kb = xL.length - (Kb - (k.length + y.length))
          by omega,
        show x.length + k.length + y.length - Kb = x.length - (Kb - (k.length + y.length))
          by omega, hA]
  calc PL ++ (xL ++ k ++ yR) ++ SR =
      PL ++ ((xL ++ k ++ yR).take (xL.length + k.length + y.length - Kb) ++
        (xL ++ k ++ yR).drop (xL.length + k.length + y.length - Kb)) ++ SR := by
        rw [List.take_append_drop]
    _ = _ := by rw [e1, e2]; simp only [List.append_assoc]

end Words

section Runs

variable {α : Type*} {C : RankCtx α}

theorem sorted_step (s : TState ℕ α) (a : ℕ) (hs : s.labels.Pairwise (· < ·)) :
    (s.step C a).labels.Pairwise (· < ·) := by
  rw [TState.labels_step]
  exact hs.sublist (List.erase_sublist)

theorem sorted_run : ∀ (γ : List ℕ) (s : TState ℕ α), s.labels.Pairwise (· < ·) →
    (s.run C γ).labels.Pairwise (· < ·) := by
  intro γ
  induction γ with
  | nil => intro s hs; exact hs
  | cons a γ ih => intro s hs; exact ih (s.step C a) (sorted_step s a hs)

theorem run_keep_right_occ (K : TC.Std C) {c : ℕ} :
    ∀ (γ : List ℕ) (s : TState ℕ α), s.InvG C → s.labels.Nodup → s.labels.Pairwise (· < ·) →
      (∀ a ∈ γ, a < c) → ∀ {P x k y S b : List α}, s.Occ C c P x k y S b →
      ∃ P' x' b', (s.run C γ).Occ C c P' x' k y S b' ∧ b'.length = b.length := by
  intro γ
  induction γ with
  | nil => intro s _ _ _ _ P x k y S b h; exact ⟨P, x, b, h, rfl⟩
  | cons a γ ih =>
    intro s hs hnd hsort hγ P x k y S b h
    have hc : c ∈ s.labels := occAux_mem _ _ _ h
    have ha : a < c := hγ a (by simp)
    obtain ⟨P₁, x₁, b₁, h₁, hb₁⟩ :
        ∃ P₁ x₁ b₁, (s.step C a).Occ C c P₁ x₁ k y S b₁ ∧ b₁.length = b.length := by
      by_cases ham : a ∈ s.labels
      · exact TC.occ_step_keep_right K hs hnd (TC.before_of_lt _ hsort ham hc ha) h
      · rw [TState.step_of_not_mem C a s ham]
        exact ⟨P, x, b, h, rfl⟩
    obtain ⟨P₂, x₂, b₂, h₂, hb₂⟩ := ih (s.step C a) (TState.invG_step K.ax K.S1 K.Sle K.τS a s hs)
      (TC.labels_nodup_step C hnd a) (sorted_step s a hsort)
      (fun a' h' => hγ a' (List.mem_cons_of_mem _ h')) h₁
    exact ⟨P₂, x₂, b₂, h₂, by rw [hb₂, hb₁]⟩

theorem run_keep_left_occ (K : TC.Std C) {c : ℕ} :
    ∀ (γ : List ℕ) (s : TState ℕ α), s.InvG C → s.labels.Nodup → s.labels.Pairwise (· < ·) →
      (∀ a ∈ γ, c < a) → ∀ {P x k y S b : List α}, s.Occ C c P x k y S b →
      ∃ y' S' b', (s.run C γ).Occ C c P x k y' S' b' ∧ b'.length = b.length := by
  intro γ
  induction γ with
  | nil => intro s _ _ _ _ P x k y S b h; exact ⟨y, S, b, h, rfl⟩
  | cons a γ ih =>
    intro s hs hnd hsort hγ P x k y S b h
    have hc : c ∈ s.labels := occAux_mem _ _ _ h
    have ha : c < a := hγ a (by simp)
    obtain ⟨y₁, S₁, b₁, h₁, hb₁⟩ :
        ∃ y₁ S₁ b₁, (s.step C a).Occ C c P x k y₁ S₁ b₁ ∧ b₁.length = b.length := by
      by_cases ham : a ∈ s.labels
      · exact TC.occ_step_keep_left K hs hnd (TC.before_of_lt _ hsort hc ham ha) h
      · rw [TState.step_of_not_mem C a s ham]
        exact ⟨y, S, b, h, rfl⟩
    obtain ⟨y₂, S₂, b₂, h₂, hb₂⟩ := ih (s.step C a) (TState.invG_step K.ax K.S1 K.Sle K.τS a s hs)
      (TC.labels_nodup_step C hnd a) (sorted_step s a hsort)
      (fun a' h' => hγ a' (List.mem_cons_of_mem _ h')) h₁
    exact ⟨y₂, S₂, b₂, h₂, by rw [hb₂, hb₁]⟩

theorem final_occ (K : TC.Std C) {s : TState ℕ α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hsort : s.labels.Pairwise (· < ·)) {c : ℕ} {γL γR : List ℕ} (hL : ∀ a ∈ γL, a < c)
    (hR : ∀ a ∈ γR, c < a) (hperm : s.run C (γL ++ γR) = s.run C (γR ++ γL))
    {P x k y S b : List α} (h : s.Occ C c P x k y S b) :
    ∃ PL xL bL yR SR bR bF, (s.run C γL).Occ C c PL xL k y S bL ∧
      (s.run C γR).Occ C c P x k yR SR bR ∧ (s.run C (γL ++ γR)).Occ C c PL xL k yR SR bF ∧
      bL.length = b.length ∧ bR.length = b.length ∧ bF.length = b.length := by
  obtain ⟨PL, xL, bL, hL1, hbL⟩ := run_keep_right_occ K γL s hs hnd hsort hL h
  obtain ⟨yR, SR, bR, hR1, hbR⟩ := run_keep_left_occ K γR s hs hnd hsort hR h
  obtain ⟨y', S', b', h2, hb'⟩ := run_keep_left_occ K γR (s.run C γL)
    (TState.invG_run K.ax K.S1 K.Sle K.τS γL s hs) (TState.labels_run_nodup C γL s hnd)
    (sorted_run γL s hsort) hR hL1
  obtain ⟨P'', x'', b'', h3, -⟩ := run_keep_right_occ K γL (s.run C γR)
    (TState.invG_run K.ax K.S1 K.Sle K.τS γR s hs) (TState.labels_run_nodup C γR s hnd)
    (sorted_run γR s hsort) hL hR1
  rw [← TC.run_append] at h2 h3
  rw [← hperm] at h3
  obtain ⟨-, -, -, ey, eS, -⟩ := TState.occ_unique K.ax h2 h3
  subst ey eS
  exact ⟨PL, xL, bL, y', S', bR, b', hL1, hR1, h2, hbL, hbR, hb'.trans hbL⟩

theorem near_ends (K : TC.Std C) {s : TState ℕ α} (hs : s.InvG C) {c : ℕ} {γ : List ℕ}
    (hγ : γ.Nodup) (hcγ : c ∉ γ) {P x k y S b P' x' y' S' b' : List α}
    (h : s.Occ C c P x k y S b) (h' : (s.run C γ).Occ C c P' x' k y' S' b') :
    x.length < x'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      y.length < y'.length + (C.S * b.length + (C.τ + 1) * b.length) := by
  obtain ⟨P₁, x₁, y₁, S₁, b₁, h₁, -, hnx, hny, -, -⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hcγ s hs h
  obtain ⟨-, ex, -, ey, -, -⟩ := TState.occ_unique K.ax h₁ h'
  subst ex ey
  exact ⟨hnx.1, hny.1⟩

theorem near_ends_rev (K : TC.Std C) {s : TState ℕ α} (hs : s.InvG C) {c : ℕ} {γ : List ℕ}
    (hγ : γ.Nodup) (hcγ : c ∉ γ) {P x k y S b P' x' y' S' b' : List α}
    (h : s.Occ C c P x k y S b) (h' : (s.run C γ).Occ C c P' x' k y' S' b') :
    x'.length < x.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      y'.length < y.length + (C.S * b.length + (C.τ + 1) * b.length) := by
  obtain ⟨P₁, x₁, y₁, S₁, b₁, h₁, -, hnx, hny, -, -⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hcγ s hs h
  obtain ⟨-, ex, -, ey, -, -⟩ := TState.occ_unique K.ax h₁ h'
  subst ex ey
  exact ⟨hnx.2, hny.2⟩

end Runs

section Det

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem left_det (hC : C.Axioms) {Z R₁ R₂ : List α} (H₁ : C.WordHyp θ (Z ++ R₁))
    (H₂ : C.WordHyp θ (Z ++ R₂)) {γ : List ℕ} {c : ℕ} (hγ : γ.Nodup)
    (hγl : ∀ a ∈ γ, a ∈ (TState.ofWord C θ (Z ++ R₁)).labels ∧ a < c)
    (hc : c ∈ (TState.ofWord C θ (Z ++ R₁)).labels) (hcγ : c ∉ γ)
    (hend : ∀ P x k y S b, (TState.ofWord C θ (Z ++ R₁)).Occ C c P x k y S b →
      (P ++ (x ++ k ++ y)).length < Z.length)
    {P x k y S b : List α} (ho : ((TState.ofWord C θ (Z ++ R₁)).run C γ).Occ C c P x k y S b) :
    ∃ x' k' y' S' b', ((TState.ofWord C θ (Z ++ R₂)).run C γ).Occ C c P x' k' y' S' b' ∧
      x ++ k ++ y = x' ++ k' ++ y' := by
  have K : TC.Std C := ⟨hC, H₁.S_pos, H₁.S_le, H₁.τ_le⟩
  have hs := TState.ofWord_invG hC H₁
  have ht := TState.ofWord_invG hC H₂
  have hnd := TState.ofWord_nodup hC H₁
  have hndt := TState.ofWord_nodup hC H₂
  have hsort := TState.ofWord_sorted hC H₁
  have h0 := psim_ofWord hC H₁ H₂
  have hDc : InX C θ (Z ++ R₁) Z c := ⟨hc, hend⟩
  have hD : ∀ a ∈ γ, InX C θ (Z ++ R₁) Z a := by
    intro a ha
    obtain ⟨hal, hac⟩ := hγl a ha
    refine ⟨hal, fun P₁ x₁ k₁ y₁ S₁ b₁ h₁ => ?_⟩
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs hc
    have e1 := TC.occ_end_before K hs hnd (TC.before_of_lt _ hsort hal hc hac) h₁ h₂
    have e2 := hend P₂ x₂ k₂ y₂ S₂ b₂ h₂
    simp only [List.length_append] at e1 e2 ⊢
    omega
  obtain ⟨Z', h'⟩ := psim_run K γ hs hnd ht hndt h0 hγ hD
    (fun a ha => ⟨c, hDc, hcγ, TC.before_of_lt _ hsort (hγl a ha).1 hc (hγl a ha).2⟩)
  obtain ⟨-, x', k', y', S', b', ho', heq⟩ := h'.occ c ⟨hDc, hcγ⟩ P x k y S b ho
  exact ⟨x', k', y', S', b', ho', heq⟩

theorem mirLab_inj (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) :
    ∀ a ∈ (TState.ofWord C θ A).labels, ∀ b ∈ (TState.ofWord C θ A).labels,
      mirLab C θ A a = mirLab C θ A b → a = b := by
  intro a ha b hb e
  obtain ⟨P₀, u₀, S₀, hl, hP₀⟩ := ofWord_label_occ hC H ha
  obtain ⟨P₁, u₁, S₁, hl₁, hP₁⟩ := ofWord_label_occ hC H hb
  have e1 := mirLab_mirLab hC hl
  have e2 := mirLab_mirLab hC hl₁
  rw [hP₀] at e1
  rw [hP₁] at e2
  rw [← e1, ← e2, e]

theorem mirLab_lt (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {a b : ℕ}
    (ha : a ∈ (TState.ofWord C θ A).labels) (hb : b ∈ (TState.ofWord C θ A).labels) (hab : a < b) :
    mirLab C θ A b < mirLab C θ A a := by
  obtain ⟨P, u, S, h, hP⟩ := ofWord_label_occ hC H ha
  obtain ⟨P₂, u₂, S₂, h₂, hP₂⟩ := ofWord_label_occ hC H hb
  rw [← hP, ← hP₂, mirLab_eq h, mirLab_eq h₂]
  have l0 := TC.maxOcc_end_lt_of_start_lt (C := C) (h.1.symm.trans h₂.1) h.2.1 h₂.2.1
    (by omega)
  have l1 := congrArg List.length h.1
  have l2 := congrArg List.length h₂.1
  simp only [List.length_append] at l1 l2
  omega

theorem right_det (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    {Z R₁ R₂ : List α} (H₁ : C.WordHyp θ (R₁ ++ Z)) (H₂ : C.WordHyp θ (R₂ ++ Z))
    {γ : List ℕ} {c : ℕ} (hγ : γ.Nodup)
    (hγl : ∀ a ∈ γ, a ∈ (TState.ofWord C θ (R₁ ++ Z)).labels ∧ c < a)
    (hc : c ∈ (TState.ofWord C θ (R₁ ++ Z)).labels) (hcR : R₁.length < c)
    {P x k y S b : List α} (ho : ((TState.ofWord C θ (R₁ ++ Z)).run C γ).Occ C c P x k y S b) :
    ∃ P' x' k' y' b', ((TState.ofWord C θ (R₂ ++ Z)).run C
        (γ.map (fun a => a + R₂.length - R₁.length))).Occ C (c + R₂.length - R₁.length)
        P' x' k' y' S b' ∧ x ++ k ++ y = x' ++ k' ++ y' := by
  have K : TC.Std C := ⟨hC, H₁.S_pos, H₁.S_le, H₁.τ_le⟩
  have hww := winv_winv hC.inv_inv
  have Hi₁ := wordHyp_winv hC hcan H₁
  have Hi₂ := wordHyp_winv hC hcan H₂
  have ew₁ : winv C.inv (R₁ ++ Z) = winv C.inv Z ++ winv C.inv R₁ := winv_append _ _ _
  have ew₂ : winv C.inv (R₂ ++ Z) = winv C.inv Z ++ winv C.inv R₂ := winv_append _ _ _
  have hs := TState.ofWord_invG hC H₁
  have ht := TState.ofWord_invG hC H₂
  have hnd := TState.ofWord_nodup hC H₁
  have hndt := TState.ofWord_nodup hC H₂
  have hsi := TState.ofWord_invG hC Hi₁
  have hti := TState.ofWord_invG hC Hi₂
  have hndi := TState.ofWord_nodup hC Hi₁
  have hndti := TState.ofWord_nodup hC Hi₂
  have hlab : ∀ a, a ∈ (TState.ofWord C θ (R₁ ++ Z)).labels → R₁.length < a →
      a + R₂.length - R₁.length ∈ (TState.ofWord C θ (R₂ ++ Z)).labels ∧
        mirLab C θ (R₂ ++ Z) (a + R₂.length - R₁.length) = mirLab C θ (R₁ ++ Z) a := by
    intro a ha haR
    obtain ⟨P₀, u₀, S₀, hl, hP₀⟩ := ofWord_label_occ hC H₁ ha
    obtain ⟨P', hl', hP'⟩ := longOcc_common_suffix (L' := R₂) hC hl (by omega)
    have e : a + R₂.length - R₁.length = P'.length := by omega
    refine ⟨?_, ?_⟩
    · rw [e, TState.ofWord_labels hC H₂]
      exact hl'.mem_longStarts
    · rw [e, mirLab_eq hl', ← hP₀, mirLab_eq hl]
  have hcγ : c ∉ γ := fun h => absurd (hγl c h).2 (lt_irrefl c)
  have M₁ := msim_run K hcan (mirLab_inj hC H₁) γ _ _ hs hnd hsi hndi (fun a h => h)
    (fun a h => (hγl a h).1) (ofWord_msim hC H₁ Hi₁)
  have hγ₂ : ∀ a ∈ γ.map (fun a => a + R₂.length - R₁.length),
      a ∈ (TState.ofWord C θ (R₂ ++ Z)).labels := by
    intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    exact (hlab a₀ (hγl a₀ ha₀).1 (by have := (hγl a₀ ha₀).2; omega)).1
  have M₂ := msim_run K hcan (mirLab_inj hC H₂) (γ.map (fun a => a + R₂.length - R₁.length)) _ _
    ht hndt hti hndti (fun a h => h) hγ₂ (ofWord_msim hC H₂ Hi₂)
  have hmap : (γ.map (fun a => a + R₂.length - R₁.length)).map (mirLab C θ (R₂ ++ Z)) =
      γ.map (mirLab C θ (R₁ ++ Z)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    exact (hlab a (hγl a ha).1 (by have := (hγl a ha).2; omega)).2
  rw [hmap] at M₂
  have hfc := (hlab c hc hcR).2
  have hcrun : c ∈ ((TState.ofWord C θ (R₁ ++ Z)).run C γ).labels := occAux_mem _ _ _ ho
  obtain ⟨x₁, k₁, y₁, b₁, ho₁, hw₁⟩ := M₁.occ c hcrun P x k y S b ho
  have Hi₁' : C.WordHyp θ (winv C.inv Z ++ winv C.inv R₁) := by rw [← ew₁]; exact Hi₁
  have Hi₂' : C.WordHyp θ (winv C.inv Z ++ winv C.inv R₂) := by rw [← ew₂]; exact Hi₂
  have hlabi : ∀ a, a ∈ (TState.ofWord C θ (R₁ ++ Z)).labels →
      mirLab C θ (R₁ ++ Z) a ∈ (TState.ofWord C θ (winv C.inv Z ++ winv C.inv R₁)).labels := by
    intro a ha
    rw [← ew₁, (ofWord_msim hC H₁ Hi₁).labels]
    exact List.mem_map_of_mem (List.mem_reverse.mpr ha)
  rw [ew₁] at ho₁
  have hend : ∀ P₃ x₃ k₃ y₃ S₃ b₃,
      (TState.ofWord C θ (winv C.inv Z ++ winv C.inv R₁)).Occ C (mirLab C θ (R₁ ++ Z) c)
        P₃ x₃ k₃ y₃ S₃ b₃ → (P₃ ++ (x₃ ++ k₃ ++ y₃)).length < (winv C.inv Z).length := by
    intro P₃ x₃ k₃ y₃ S₃ b₃ h₃
    obtain ⟨hl₃, hlong₃⟩ := TState.ofWord_occ hC Hi₁' h₃
    obtain ⟨Pc, uc, Sc, hlc, hPc⟩ := ofWord_label_occ hC H₁ hc
    have hlci := longOcc_winv hC hlc
    rw [ew₁] at hlci
    have e3 : P₃.length = (winv C.inv Sc).length := by
      rw [hl₃, winv_length, ← hPc, mirLab_eq hlc]
    obtain ⟨-, e4, -⟩ := C.maxOcc_eq_of_start hlong₃.1 hlci.1 hlong₃.2.1 hlci.2.1 e3
    have l1 := congrArg List.length hlc.1
    have l4 := congrArg List.length e4
    simp only [List.length_append, winv_length] at l1 e3 l4 ⊢
    omega
  obtain ⟨x₂, k₂, y₂, S₂, b₂, ho₂, hw₂⟩ := left_det hC Hi₁' Hi₂'
    (List.Nodup.map_on (fun a ha b hb e => mirLab_inj hC H₁ a (hγl a ha).1 b (hγl b hb).1 e) hγ)
    (fun a ha => by
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ⟨hlabi a₀ (hγl a₀ ha₀).1, mirLab_lt hC H₁ hc (hγl a₀ ha₀).1 (hγl a₀ ha₀).2⟩)
    (hlabi c hc)
    (fun h => by
      obtain ⟨a₀, ha₀, e⟩ := List.mem_map.mp h
      have := mirLab_inj hC H₁ a₀ (hγl a₀ ha₀).1 c hc e
      exact hcγ (this ▸ ha₀))
    hend ho₁
  have hgc : c + R₂.length - R₁.length ∈
      ((TState.ofWord C θ (R₂ ++ Z)).run C (γ.map (fun a => a + R₂.length - R₁.length))).labels := by
    rw [TC.mem_labels_run C _ _ hndt]
    refine ⟨(hlab c hc hcR).1, fun h => ?_⟩
    obtain ⟨a₀, ha₀, e⟩ := List.mem_map.mp h
    have := (hγl a₀ ha₀).2
    omega
  obtain ⟨P', x', k', y', S', b', ho'⟩ := TState.occ_exists
    (TState.invG_run K.ax K.S1 K.Sle K.τS _ _ ht) hgc
  obtain ⟨x₃, k₃, y₃, b₃, ho₃, hw₃⟩ := M₂.occ _ hgc P' x' k' y' S' b' ho'
  rw [hfc, ew₂] at ho₃
  obtain ⟨eS, ex, ek, ey, -, -⟩ := TState.occ_unique K.ax ho₂ ho₃
  have eS' : S' = S := by
    have := congrArg (winv C.inv) eS
    rw [hww, hww] at this
    exact this.symm
  subst eS'
  refine ⟨P', x', k', y', b', ho', ?_⟩
  have : winv C.inv (x ++ k ++ y) = winv C.inv (x' ++ k' ++ y') := by
    rw [← hw₁, ← hw₃, hw₂, ex, ek, ey]
  have := congrArg (winv C.inv) this
  rwa [hww, hww] at this

theorem left_det' (hC : C.Axioms) {A A' Z R₁ R₂ : List α} (hA : A = Z ++ R₁) (hA' : A' = Z ++ R₂)
    (H₁ : C.WordHyp θ A) (H₂ : C.WordHyp θ A') {γ : List ℕ} {c : ℕ} (hγ : γ.Nodup)
    (hγl : ∀ a ∈ γ, a ∈ (TState.ofWord C θ A).labels ∧ a < c)
    (hc : c ∈ (TState.ofWord C θ A).labels) (hcγ : c ∉ γ)
    (hend : ∀ P x k y S b, (TState.ofWord C θ A).Occ C c P x k y S b →
      (P ++ (x ++ k ++ y)).length < Z.length)
    {P x k y S b : List α} (ho : ((TState.ofWord C θ A).run C γ).Occ C c P x k y S b) :
    ∃ x' k' y' S' b', ((TState.ofWord C θ A').run C γ).Occ C c P x' k' y' S' b' ∧
      x ++ k ++ y = x' ++ k' ++ y' := by
  subst hA hA'
  exact left_det hC H₁ H₂ hγ hγl hc hcγ hend ho

theorem right_det' (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    {A A' Z R₁ R₂ : List α} (hA : A = R₁ ++ Z) (hA' : A' = R₂ ++ Z)
    (H₁ : C.WordHyp θ A) (H₂ : C.WordHyp θ A') {γ : List ℕ} {c : ℕ} (hγ : γ.Nodup)
    (hγl : ∀ a ∈ γ, a ∈ (TState.ofWord C θ A).labels ∧ c < a)
    (hc : c ∈ (TState.ofWord C θ A).labels) (hcR : R₁.length < c)
    {P x k y S b : List α} (ho : ((TState.ofWord C θ A).run C γ).Occ C c P x k y S b) :
    ∃ P' x' k' y' b', ((TState.ofWord C θ A').run C
        (γ.map (fun a => a + R₂.length - R₁.length))).Occ C (c + R₂.length - R₁.length)
        P' x' k' y' S b' ∧ x ++ k ++ y = x' ++ k' ++ y' := by
  subst hA hA'
  exact right_det hC hcan H₁ H₂ hγ hγl hc hcR ho

end Det

section Single

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem canCfgW_sublist (lam m : ℕ → ℕ) (tie : ℕ → Bool) (A : List α) :
    List.Sublist (C.canCfgW θ lam m tie A) (TState.ofWord C θ A).labels := by
  unfold RankCtx.canCfgW SideSys.canCfg
  exact List.filter_sublist

theorem canCfgW_sorted (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) (lam m : ℕ → ℕ)
    (tie : ℕ → Bool) : (C.canCfgW θ lam m tie A).Pairwise (· < ·) :=
  (TState.ofWord_sorted hC H).sublist (canCfgW_sublist lam m tie A)

theorem canCfgW_nodup (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) (lam m : ℕ → ℕ)
    (tie : ℕ → Bool) : (C.canCfgW θ lam m tie A).Nodup :=
  (TState.ofWord_nodup hC H).sublist (canCfgW_sublist lam m tie A)

theorem single_split (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    {tie : ℕ → Bool} {c : ℕ} (hcf : c ∉ C.canCfgW θ lam m tie A)
    {P x k y S b : List α} (ho : (TState.ofWord C θ A).Occ C c P x k y S b) :
    ∃ PL xL bL yR SR bR,
      ((TState.ofWord C θ A).run C ((C.canCfgW θ lam m tie A).filter
        (fun a => decide (a < c)))).Occ C c PL xL k y S bL ∧
      ((TState.ofWord C θ A).run C ((C.canCfgW θ lam m tie A).filter
        (fun a => !decide (a < c)))).Occ C c P x k yR SR bR ∧
      C.canR θ lam m tie A =
        (PL ++ (xL ++ k ++ y).take ((xL ++ k ++ y).length -
          (C.S * b.length + (C.τ + 1) * b.length))) ++
        ((x ++ k ++ yR).drop ((x ++ k ++ y).length - (C.S * b.length + (C.τ + 1) * b.length)) ++
          SR) := by
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  set cf := C.canCfgW θ lam m tie A with hcfdef
  set γL := cf.filter (fun a => decide (a < c)) with hγL
  set γR := cf.filter (fun a => !decide (a < c)) with hγR
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hsort := TState.ofWord_sorted hC H
  have hcfnd : cf.Nodup := canCfgW_nodup hC H lam m tie
  have hperm : (γL ++ γR).Perm cf := List.filter_append_perm _ _
  have hndLR : (γL ++ γR).Nodup := hperm.nodup_iff.mpr hcfnd
  have hL : ∀ a ∈ γL, a < c := by
    intro a ha
    rw [hγL, List.mem_filter] at ha
    simpa using ha.2
  have hR : ∀ a ∈ γR, c < a := by
    intro a ha
    rw [hγR, List.mem_filter] at ha
    have h1 : ¬ a < c := by simpa using ha.2
    have h2 : a ≠ c := fun e => hcf (e ▸ ha.1)
    omega
  have hLR : (TState.ofWord C θ A).run C (γL ++ γR) = (TState.ofWord C θ A).run C (γR ++ γL) :=
    TState.ofWord_run_perm hC H List.perm_append_comm hndLR
  obtain ⟨PL, xL, bL, yR, SR, bR, bF, hoL, hoR, hoF, hbL, hbR, hbF⟩ :=
    final_occ K hs hnd hsort hL hR hLR ho
  refine ⟨PL, xL, bL, yR, SR, bR, hoL, hoR, ?_⟩
  have hW : C.canR θ lam m tie A = PL ++ (xL ++ k ++ yR) ++ SR := by
    rw [RankCtx.canR_eq, ← hcfdef, ← TState.ofWord_run_perm hC H hperm hndLR]
    exact TState.occ_word hoF
  rw [hW]
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, -, hfL, -⟩ := occAux_data _ _ _ hoL
  obtain ⟨-, -, hfR, -⟩ := occAux_data _ _ _ hoR
  obtain ⟨-, -, hfF, -⟩ := occAux_data _ _ _ hoF
  have hbl := (hC.root_primitive b hbr).length_pos
  have hγRnd : γR.Nodup := (List.nodup_append.mp hndLR).2.1
  have hγLnd : γL.Nodup := (List.nodup_append.mp hndLR).1
  have hcR : c ∉ γR := fun h => absurd (hR c h) (lt_irrefl c)
  have hcL : c ∉ γL := fun h => absurd (hL c h) (lt_irrefl c)
  have nR := near_ends K hs hγRnd hcR ho hoR
  have nL := near_ends K hs hγLnd hcL ho hoL
  obtain ⟨-, hlong⟩ := TState.ofWord_occ hC H ho
  obtain ⟨-, -, a₀, ha₀, hfa₀, hθa₀⟩ := hlong
  have hkl : k.length ≤ (x ++ k ++ y).length := by simp only [List.length_append]; omega
  have ea₀ : a₀.length = b.length :=
    hC.root_length_eq hbr ha₀ hfb hfa₀ (by omega)
  have hθ := H.θ_low
  have hθb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ θ * b.length := Nat.mul_le_mul_right _ hθ
  rw [ea₀] at hθa₀
  have e2 : (2 * C.S + 3 * C.τ + 3) * b.length =
      2 * (C.S * b.length + (C.τ + 1) * b.length) + (C.τ + 1) * b.length := by ring
  have hτb : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
  apply cut_identity hfL hfF hfR hbl hbL hbF hbR (by omega) nR.2
  · simp only [List.length_append] at hθa₀ ⊢; omega
  · simp only [List.length_append] at hθa₀ ⊢; omega

end Single

section Gap

variable {α : Type*} {C : RankCtx α}

theorem gap_step {ι : Type*} [DecidableEq ι] (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C)
    (ht : t.InvG C) {a₀ : ι} {P x k y x' k' y' N M₀ d Z₁ Z₂ c c' : List α} (hd : d ∈ C.Root)
    (hN : C.Sep N)
    (ho : s.Occ C a₀ P x k y (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₁)) c)
    (ho' : t.Occ C a₀ P x' k' y' (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₂)) c')
    (hu : x ++ k ++ y = x' ++ k' ++ y') :
    ∃ W, (s.step C a₀).word = W ++ (List.replicate C.τ d).flatten ++ Z₁ ∧
      (t.step C a₀).word = W ++ (List.replicate C.τ d).flatten ++ Z₂ := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, -, -, T, -⟩ :=
    TState.turn_data K.ax K.τS hs ho
  obtain ⟨a₂, v₂, L'₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, ha₂, hv₂, -, -, T₂, -⟩ :=
    TState.turn_data K.ax K.τS ht ho'
  rw [← hu] at hv₂
  obtain ⟨-, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hlen : (C.τ + 1) * c.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hal : a.length = c.length :=
    K.ax.root_length_eq hcr ha hfc (RankCtx.IsCompl.fracPower hv) hlen
  have hal₂ : a₂.length = c.length :=
    K.ax.root_length_eq hcr ha₂ hfc (RankCtx.IsCompl.fracPower hv₂) hlen
  have hcl := (K.ax.root_primitive c hcr).length_pos
  obtain ⟨rfl, rfl⟩ := isCompl_unique K.ax ha hv hv₂ (by omega) (by
    have : c.length ≤ (C.τ + 1) * c.length := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  obtain ⟨W, e₁, e₂⟩ := word_step K.ax (M₀ := M₀) hd hN T T₂
  refine ⟨W, ?_, ?_⟩
  · rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs ho ha hv, ← e₁]
  · have hv' : C.IsCompl a (x' ++ k' ++ y') v := by rw [← hu]; exact hv
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht ho' ha hv', ← e₂]

theorem left_phase (K : TC.Std C) {s t : TState ℕ α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hsort : s.labels.Pairwise (· < ·)) (ht : t.InvG C) (hndt : t.labels.Nodup)
    (hsortt : t.labels.Pairwise (· < ·)) {D : ℕ → Prop} {Z : List α} (h : PSim C s t D Z)
    {γ : List ℕ} {a₀ : ℕ} (hγ : γ.Nodup) (hγD : ∀ a ∈ γ, D a) (ha₀D : D a₀)
    (hγa : ∀ a ∈ γ, a < a₀)
    {P x k y P' x' k' y' N M₀ d Z₁ Z₂ c c' : List α} (hd : d ∈ C.Root) (hN : C.Sep N)
    (ho : s.Occ C a₀ P x k y (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₁)) c)
    (ho' : t.Occ C a₀ P' x' k' y' (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₂)) c') :
    ∃ W, (s.run C (γ ++ [a₀])).word = W ++ (List.replicate C.τ d).flatten ++ Z₁ ∧
      (t.run C (γ ++ [a₀])).word = W ++ (List.replicate C.τ d).flatten ++ Z₂ := by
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
  obtain ⟨W, e₁, e₂⟩ := gap_step K (TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs)
    (TState.invG_run K.ax K.S1 K.Sle K.τS γ t ht) hd hN ho₁ ho₂ hu₂
  refine ⟨W, ?_, ?_⟩
  · rw [TC.run_append]
    exact e₁
  · rw [TC.run_append]
    exact e₂

theorem succOf_sorted {a b : ℕ} : ∀ l : List ℕ, l.Pairwise (· < ·) → a ∈ l → b ∈ l → a < b →
    (∀ c ∈ l, a < c → b ≤ c) → succOf a l = some b := by
  intro l
  induction l with
  | nil => intro _ ha; simp at ha
  | cons c l ih =>
    intro hs ha hb hab hbet
    rw [List.pairwise_cons] at hs
    by_cases hca : c = a
    · subst hca
      rw [succOf_cons_self]
      cases l with
      | nil =>
        rcases List.mem_cons.mp hb with e | e
        · omega
        · simp at e
      | cons d l' =>
        simp only [List.head?_cons, Option.some.injEq]
        have hd : c < d := hs.1 d (by simp)
        have h1 := hbet d (by simp) hd
        rcases List.mem_cons.mp hb with e | e
        · omega
        · rcases List.mem_cons.mp e with e' | e'
          · exact e'.symm
          · have := (List.pairwise_cons.mp hs.2).1 b e'
            omega
    · rw [succOf_cons_ne hca]
      have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hca
        · exact e
      have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with e | e
        · exfalso
          have := hs.1 a ha'
          omega
        · exact e
      exact ih hs.2 ha' hb' hab (fun c' hc' => hbet c' (List.mem_cons_of_mem _ hc'))

theorem r78_block {θ : ℕ} {lam m : ℕ → ℕ} {X : List α} (K : Std C θ lam m X) :
    ∃ (a U V : List α), a ∈ C.Root ∧ X ++ X = U ++ (List.replicate C.τ a).flatten ++ V := by
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := K.r78
  have hXl := K.prim.length_pos
  have hr : kr % X.length ≤ X.length := (Nat.mod_lt _ hXl).le
  have hrot' : X.rotate kr = X.drop (kr % X.length) ++ X.take (kr % X.length) := by
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take hr]
  obtain ⟨t, rfl⟩ : ∃ t, mm = C.τ + t := ⟨mm - C.τ, by omega⟩
  refine ⟨a₀ ++ a₁, X.take (kr % X.length),
    (List.replicate t (a₀ ++ a₁)).flatten ++ a₀ ++ X₁ ++ X.drop (kr % X.length), ha, ?_⟩
  have e1 : X ++ X = X.take (kr % X.length) ++ (X.drop (kr % X.length) ++
      X.take (kr % X.length)) ++ X.drop (kr % X.length) := by
    calc X ++ X = (X.take (kr % X.length) ++ X.drop (kr % X.length)) ++
          (X.take (kr % X.length) ++ X.drop (kr % X.length)) := by rw [List.take_append_drop]
      _ = _ := by simp only [List.append_assoc]
  rw [e1, ← hrot', hrot, flatten_replicate_add]
  simp only [List.append_assoc]

theorem mem_of_succOf_some {a b : ℕ} : ∀ l : List ℕ, succOf a l = some b → a ∈ l := by
  intro l
  induction l with
  | nil => intro h; simp [succOf] at h
  | cons d l ih =>
    intro h
    by_cases hda : d = a
    · subst hda
      simp
    · rw [succOf_cons_ne hda] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem succOf_sorted_le {a b : ℕ} : ∀ l : List ℕ, l.Pairwise (· < ·) → succOf a l = some b →
    ∀ c ∈ l, a < c → b ≤ c := by
  intro l
  induction l with
  | nil => intro _ h; simp [succOf] at h
  | cons d l ih =>
    intro hs h c hc hac
    rw [List.pairwise_cons] at hs
    by_cases hda : d = a
    · subst hda
      rw [succOf_cons_self] at h
      cases l with
      | nil => simp at h
      | cons e l' =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hc with h1 | h1
        · omega
        · rcases List.mem_cons.mp h1 with h2 | h2
          · omega
          · exact ((List.pairwise_cons.mp hs.2).1 c h2).le
    · rw [succOf_cons_ne hda] at h
      rcases List.mem_cons.mp hc with h1 | h1
      · subst h1
        have := hs.1 a (mem_of_succOf_some l h)
        omega
      · exact ih hs.2 h c h1 hac

theorem left_phase_ofWord (hC : C.Axioms) {θ : ℕ} {A A' Z R₁ R₂ : List α} (hA : A = Z ++ R₁)
    (hA' : A' = Z ++ R₂) (H₁ : C.WordHyp θ A) (H₂ : C.WordHyp θ A') {γ : List ℕ} {a₀ : ℕ}
    (hγ : γ.Nodup) (hγl : ∀ a ∈ γ, a ∈ (TState.ofWord C θ A).labels ∧ a < a₀)
    (ha₀ : a₀ ∈ (TState.ofWord C θ A).labels)
    (hend : ∀ P x k y S b, (TState.ofWord C θ A).Occ C a₀ P x k y S b →
      (P ++ (x ++ k ++ y)).length < Z.length)
    {P x k y P' x' k' y' N M₀ d Z₁ Z₂ c c' : List α} (hd : d ∈ C.Root) (hN : C.Sep N)
    (ho : (TState.ofWord C θ A).Occ C a₀ P x k y
      (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₁)) c)
    (ho' : (TState.ofWord C θ A').Occ C a₀ P' x' k' y'
      (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₂)) c') :
    ∃ W, ((TState.ofWord C θ A).run C (γ ++ [a₀])).word =
        W ++ (List.replicate C.τ d).flatten ++ Z₁ ∧
      ((TState.ofWord C θ A').run C (γ ++ [a₀])).word =
        W ++ (List.replicate C.τ d).flatten ++ Z₂ := by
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
  exact left_phase K hs hnd hsort (TState.ofWord_invG hC H₂) (TState.ofWord_nodup hC H₂)
    (TState.ofWord_sorted hC H₂) h0 hγ hD ⟨ha₀, hend⟩ (fun a ha => (hγl a ha).2) hd hN ho ho'

theorem mirror_run_word (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    {θ : ℕ} {A : List α} (H : C.WordHyp θ A) {γ : List ℕ}
    (hγ : ∀ a ∈ γ, a ∈ (TState.ofWord C θ A).labels) :
    ((TState.ofWord C θ A).run C γ).word =
      winv C.inv (((TState.ofWord C θ (winv C.inv A)).run C (γ.map (mirLab C θ A))).word) := by
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have Hi := wordHyp_winv hC hcan H
  have M := msim_run K hcan (mirLab_inj hC H) γ _ _ (TState.ofWord_invG hC H)
    (TState.ofWord_nodup hC H) (TState.ofWord_invG hC Hi) (TState.ofWord_nodup hC Hi)
    (fun a h => h) hγ (ofWord_msim hC H Hi)
  rw [M.word, winv_winv hC.inv_inv]

end Gap

section Compl

variable {α : Type*} {C : RankCtx α}

theorem winv_take (inv : α → α) (w : List α) (ℓ : ℕ) :
    (winv inv w).take ℓ = winv inv (w.drop (w.length - ℓ)) := by
  unfold winv
  rw [← List.map_take, List.take_reverse]

theorem winv_drop (inv : α → α) (w : List α) (ℓ : ℕ) :
    (winv inv w).drop ℓ = winv inv (w.take (w.length - ℓ)) := by
  unfold winv
  rw [← List.map_drop, List.drop_reverse]

theorem compl_take {a u v : List α} (hv : C.IsCompl a u v) (ha : 0 < a.length)
    (hu : a.length ≤ u.length) {ℓ : ℕ} (hℓ : ℓ ≤ v.length) :
    v.take ℓ = winv C.inv (((List.replicate C.n (u.take a.length)).flatten).drop
      (C.n * a.length - ℓ)) := by
  obtain ⟨w, hw, rfl⟩ := hv
  have hl := congrArg List.length hw
  rw [List.length_append, length_flatten_replicate] at hl
  have hn : 1 ≤ C.n := by
    by_contra h0
    have : C.n = 0 := by omega
    rw [this] at hl
    omega
  have hua : u.take a.length = a := by
    have e1 : (u ++ w).take a.length = u.take a.length := List.take_append_of_le_length hu
    rw [hw, show C.n = (C.n - 1) + 1 by omega, List.replicate_succ, List.flatten_cons,
      List.take_left' rfl] at e1
    exact e1.symm
  rw [winv_length] at hℓ
  rw [hua, winv_take]
  congr 1
  rw [← hw, List.drop_append, List.drop_eq_nil_of_le (as := u) (by omega), List.nil_append]
  congr 1
  omega

theorem compl_drop {a u v : List α} (hv : C.IsCompl a u v) (ha : 0 < a.length)
    (hu : a.length ≤ u.length) {ℓ : ℕ} (hℓ : ℓ ≤ v.length) :
    v.drop (v.length - ℓ) = winv C.inv (((List.replicate C.n
      (u.drop (u.length - a.length))).flatten).take ℓ) := by
  obtain ⟨w, hw, rfl⟩ := hv
  rw [winv_length] at hℓ
  rw [winv_drop, winv_length, show w.length - (w.length - ℓ) = ℓ by omega]
  congr 1
  have hl := congrArg List.length hw
  rw [List.length_append, length_flatten_replicate] at hl
  set M := u.drop (u.length - a.length) with hM
  have hMl : M.length = a.length := by rw [hM, List.length_drop]; omega
  have h1 : FracPower a (u.take (u.length - a.length) ++ M ++ w.take ℓ) := by
    refine ⟨C.n, ?_⟩
    rw [← hw, hM, List.take_append_drop]
    exact ((List.prefix_append_right_inj u).mpr (List.take_prefix ℓ w)).isInfix
  have h2 : FracPower M ([] ++ M ++ ((List.replicate C.n M).flatten).take ℓ) := by
    refine ⟨C.n + 1, ?_⟩
    rw [List.nil_append, List.replicate_succ, List.flatten_cons]
    exact ((List.prefix_append_right_inj M).mpr (List.take_prefix ℓ _)).isInfix
  have hlen : (((List.replicate C.n M).flatten).take ℓ).length = ℓ := by
    rw [List.length_take, length_flatten_replicate, hMl]
    omega
  exact frac_tail_eq h1 h2 ha hMl hMl.ge (by rw [hlen, List.length_take]; omega)

theorem side_short (hC : C.Axioms) {D b w : List α} (hD : C.Side D) (hb : b ∈ C.Root)
    (hf : FracPower b w) (hDw : D <:+: w) : D.length < C.S * b.length := by
  by_contra h
  push Not at h
  obtain ⟨c', hc', hp⟩ := hC.pow_prefix_of_frac hb (S71.fracPower_infix hf hDw) h
  exact hC.side_runs D hD c' hc' hp.isInfix

theorem turn_cut (hC : C.Axioms) {P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {A₀ B blk : List α}
    (hv : v = A₀ ++ blk ++ B) (hD : D₂.length ≤ A₀.length) (hE : E₁.length ≤ B.length) :
    ∃ W Z, C.can (P ++ v ++ S) = W ++ blk ++ Z ∧ C.cls W = C.cls (P ++ A₀) ∧
      C.cls Z = C.cls (B ++ S) := by
  have h1 := T.hv
  obtain ⟨A₁, hA₁⟩ : D₂ <+: A₀ := List.prefix_of_prefix_length_le
    (show D₂ <+: v from ⟨v' ++ E₁, by rw [h1]; simp only [List.append_assoc]⟩)
    (show A₀ <+: v from ⟨blk ++ B, by rw [hv]; simp only [List.append_assoc]⟩) hD
  obtain ⟨B₁, hB₁⟩ : E₁ <:+ B := List.suffix_of_suffix_length_le
    (show E₁ <:+ v from ⟨D₂ ++ v', by rw [h1]⟩) (show B <:+ v from ⟨A₀ ++ blk, by rw [hv]⟩) hE
  have hv' : v' = A₁ ++ blk ++ B₁ := by
    have e : D₂ ++ v' ++ E₁ = D₂ ++ (A₁ ++ blk ++ B₁) ++ E₁ := by
      rw [← h1, hv, ← hA₁, ← hB₁]
      simp only [List.append_assoc]
    exact List.append_cancel_left (List.append_cancel_right e)
  refine ⟨L' ++ D₃ ++ A₁, B₁ ++ E₃ ++ R', ?_, ?_, ?_⟩
  · rw [T.hres, hv']
    simp only [List.append_assoc]
  · rw [T.hL, ← hA₁]
    simp only [hC.cls_append, ← hC.tri_cls _ _ _ T.triD, mul_assoc]
  · rw [T.hR, ← hB₁]
    simp only [hC.cls_append, ← hC.tri_cls _ _ _ T.triE, mul_assoc]

theorem compl_block (hC : C.Axioms) {a u v : List α} (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    {t : ℕ} (ht : t + (C.τ + 1) * a.length ≤ v.length) :
    ∃ d ∈ C.Root, d.length = a.length ∧
      (v.drop t).take ((C.τ + 1) * a.length) = (List.replicate (C.τ + 1) d).flatten := by
  have hfv : FracPower (winv C.inv a) v := by
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨C.n, ?_⟩
    rw [← winv_pow, ← hw, winv_append]
    exact (List.prefix_append _ _).isInfix
  have hsplit : v = v.take t ++ (v.drop t).take ((C.τ + 1) * a.length) ++
      (v.drop t).drop ((C.τ + 1) * a.length) := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  rw [hsplit] at hfv
  obtain ⟨d, hd, hdl, hdw⟩ := hC.frac_block (hC.root_inv a ha) hfv
    (by rw [List.length_take, List.length_drop, winv_length]; omega)
  exact ⟨d, hd, by rw [hdl, winv_length], hdw⟩

def tcut (C : RankCtx α) (uL : List α) (ρ : ℕ) : ℕ :=
  C.n * ρ - uL.length - (2 * C.S + 2 * C.τ + 2) * ρ

def bcut (C : RankCtx α) (μ : ℕ) (uR : List α) (ρ : ℕ) : ℕ :=
  μ + (2 * C.S + 2 * C.τ + 2) * ρ - uR.length - C.τ * ρ

def lwin (C : RankCtx α) (uL : List α) (ρ : ℕ) : List α :=
  winv C.inv (((List.replicate C.n (uL.take ρ)).flatten).drop
    (C.n * ρ - (tcut C uL ρ + (C.τ + 1) * ρ)))

def rwin (C : RankCtx α) (μ : ℕ) (uR : List α) (ρ : ℕ) : List α :=
  winv C.inv (((List.replicate C.n (uR.drop (uR.length - ρ))).flatten).take
    (bcut C μ uR ρ + C.τ * ρ))

theorem single_split2 (hC : C.Axioms) {θ : ℕ} {A : List α} (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    {tie : ℕ → Bool} {c : ℕ} (hcf : c ∈ C.canCfgW θ lam m tie A)
    {P x k y S b : List α} (ho : (TState.ofWord C θ A).Occ C c P x k y S b) :
    ∃ PL xL bL yR SR bR W Z d,
      ((TState.ofWord C θ A).run C ((C.canCfgW θ lam m tie A).filter
        (fun a => decide (a < c)))).Occ C c PL xL k y S bL ∧
      ((TState.ofWord C θ A).run C ((C.canCfgW θ lam m tie A).filter
        (fun a => decide (c < a)))).Occ C c P x k yR SR bR ∧
      C.canR θ lam m tie A = W ++ (List.replicate C.τ d).flatten ++ Z ∧ d ∈ C.Root ∧
      C.cls W = C.cls (PL ++ (lwin C (xL ++ k ++ y) b.length).take
        (tcut C (xL ++ k ++ y) b.length)) ∧
      C.cls Z = C.cls ((rwin C (x ++ k ++ y).length (x ++ k ++ yR) b.length).drop
        (C.τ * b.length) ++ SR) ∧
      (lwin C (xL ++ k ++ y) b.length).drop (tcut C (xL ++ k ++ y) b.length) =
        (List.replicate (C.τ + 1) d).flatten ∧
      (rwin C (x ++ k ++ y).length (x ++ k ++ yR) b.length).take (C.τ * b.length) =
        (List.replicate C.τ d).flatten := by
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  set cf := C.canCfgW θ lam m tie A with hcfdef
  set γL := cf.filter (fun a => decide (a < c)) with hγL
  set γR := cf.filter (fun a => decide (c < a)) with hγR
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hsort := TState.ofWord_sorted hC H
  have hcfnd : cf.Nodup := canCfgW_nodup hC H lam m tie
  have hL : ∀ a ∈ γL, a < c := by
    intro a ha
    rw [hγL, List.mem_filter] at ha
    simpa using ha.2
  have hR : ∀ a ∈ γR, c < a := by
    intro a ha
    rw [hγR, List.mem_filter] at ha
    simpa using ha.2
  have hnd3 : (γL ++ γR ++ [c]).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hcfnd.filter _, hcfnd.filter _, fun a ha b hb e => ?_⟩, List.nodup_singleton c,
      fun a ha b hb e => ?_⟩
    · have := hL a ha
      have := hR b hb
      omega
    · rw [List.mem_singleton] at hb
      subst e hb
      rcases List.mem_append.mp ha with h | h
      · exact absurd (hL a h) (lt_irrefl a)
      · exact absurd (hR a h) (lt_irrefl a)
  have hperm : cf.Perm (γL ++ γR ++ [c]) := by
    rw [List.perm_ext_iff_of_nodup hcfnd hnd3]
    intro a
    simp only [List.mem_append, List.mem_singleton, hγL, hγR, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · intro ha
      rcases Nat.lt_trichotomy a c with h | h | h
      · exact Or.inl (Or.inl ⟨ha, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨ha, h⟩)
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | h)
      · exact h
      · exact h
      · rw [h]
        exact hcf
  have hndLR : (γL ++ γR).Nodup := (List.nodup_append.mp hnd3).1
  have hLR : (TState.ofWord C θ A).run C (γL ++ γR) = (TState.ofWord C θ A).run C (γR ++ γL) :=
    TState.ofWord_run_perm hC H List.perm_append_comm hndLR
  obtain ⟨PL, xL, bL, yR, SR, bR, bF, hoL, hoR, hoF, hbL, hbR, hbF⟩ :=
    final_occ K hs hnd hsort hL hR hLR ho
  have hs₂ := TState.invG_run K.ax K.S1 K.Sle K.τS (γL ++ γR) _ hs
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, -, hun, T, -⟩ :=
    TState.turn_data K.ax K.τS hs₂ hoF
  have hW : C.canR θ lam m tie A = C.can (PL ++ v ++ SR) := by
    rw [RankCtx.canR_eq, ← hcfdef, TState.ofWord_run_perm hC H hperm hcfnd, TC.run_append]
    exact TState.step_word_of_occ K.ax K.S1 K.Sle K.τS _ hs₂ hoF ha hv
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, -, hfF, hkF⟩ := occAux_data _ _ _ hoF
  have hbl := (hC.root_primitive b hbr).length_pos
  have hbk : b.length ≤ k.length := by
    have : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hal : a.length = b.length := hC.root_length_eq hbr ha (RankCtx.fracPower_core hfb)
    (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv)) hkb
  have hγLnd : γL.Nodup := (List.nodup_append.mp hndLR).1
  have hγRnd : γR.Nodup := (List.nodup_append.mp hndLR).2.1
  have hcL : c ∉ γL := fun h => absurd (hL c h) (lt_irrefl c)
  have hcR : c ∉ γR := fun h => absurd (hR c h) (lt_irrefl c)
  have nL := near_ends K hs hγLnd hcL ho hoL
  have nL' := near_ends_rev K hs hγLnd hcL ho hoL
  have nR := near_ends K hs hγRnd hcR ho hoR
  have nR' := near_ends_rev K hs hγRnd hcR ho hoR
  obtain ⟨-, hlong⟩ := TState.ofWord_occ hC H ho
  obtain ⟨a₀, ha₀, hfa₀, hθa₀⟩ := hlong.2.2
  have ea₀ : a₀.length = b.length := hC.root_length_eq hbr ha₀ hfb hfa₀
    (by simp only [List.length_append]; omega)
  rw [ea₀] at hθa₀
  have hsemi := H.semi' P (x ++ k ++ y) S b hlong.1 hlong.2.1 hbr hfb hθa₀
  have hθ := H.θ_low
  have hθb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ θ * b.length := Nat.mul_le_mul_right _ hθ
  obtain ⟨w, hw, hvw⟩ := id hv
  have hlw := congrArg List.length hw
  rw [List.length_append, length_flatten_replicate] at hlw
  have hvl : v.length = w.length := by rw [hvw, winv_length]
  have e1 : (2 * C.S + 2 * C.τ + 2) * b.length =
      2 * (C.S * b.length) + 2 * (C.τ * b.length) + 2 * b.length := by ring
  have e2 : (4 * C.S + 3 * C.τ + 4) * b.length =
      4 * (C.S * b.length) + 3 * (C.τ * b.length) + 4 * b.length := by ring
  have e3 : (2 * C.S + 3 * C.τ + 3) * b.length =
      2 * (C.S * b.length) + 3 * (C.τ * b.length) + 3 * b.length := by ring
  have e4 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  simp only [List.length_append] at nL nL' nR nR' hsemi hθa₀ hlw
  rw [hal] at hlw
  have htc : tcut C (xL ++ k ++ y) b.length + C.τ * b.length +
      bcut C (x ++ k ++ y).length (x ++ k ++ yR) b.length = v.length := by
    unfold tcut bcut
    simp only [List.length_append]
    omega
  have ht1 : C.S * b.length ≤ tcut C (xL ++ k ++ y) b.length := by
    unfold tcut
    simp only [List.length_append]
    omega
  have hβ1 : C.S * b.length + b.length ≤ bcut C (x ++ k ++ y).length (x ++ k ++ yR) b.length := by
    unfold bcut
    simp only [List.length_append]
    omega
  set t := tcut C (xL ++ k ++ y) b.length with ht
  set β := bcut C (x ++ k ++ y).length (x ++ k ++ yR) b.length with hβ
  obtain ⟨d, hd, hdl, hdw⟩ := compl_block hC ha hv (t := t) (by rw [hal, e4]; omega)
  rw [hal] at hdw
  have hdτ : (v.drop t).take (C.τ * b.length) = (List.replicate C.τ d).flatten := by
    have := congrArg (List.take (C.τ * b.length)) hdw
    rw [List.take_take, show min (C.τ * b.length) ((C.τ + 1) * b.length) = C.τ * b.length by
      rw [e4]; omega, flatten_replicate_succ', List.take_left' (by
        rw [length_flatten_replicate, hdl, hal])] at this
    exact this
  have hvdec : v = v.take t ++ (List.replicate C.τ d).flatten ++ v.drop (t + C.τ * b.length) := by
    rw [← hdτ, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hfv : FracPower (winv C.inv a) v := by
    refine ⟨C.n, ?_⟩
    rw [hvw, ← winv_pow, ← hw, winv_append]
    exact (List.prefix_append _ _).isInfix
  have hia := hC.root_inv a ha
  have hD := side_short hC ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩ hia hfv
    ⟨[], v' ++ E₁, by rw [T.hv]; simp only [List.nil_append, List.append_assoc]⟩
  have hE := side_short hC ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩ hia hfv
    ⟨D₂ ++ v', [], by rw [T.hv]; simp only [List.append_nil]⟩
  rw [winv_length, hal] at hD hE
  obtain ⟨W, Z, hWZ, hclsW, hclsZ⟩ := turn_cut hC T hvdec
    (by rw [List.length_take]; omega)
    (by rw [List.length_drop]; omega)
  have hufl : (xL ++ k ++ yR).length = xL.length + k.length + yR.length := by
    simp only [List.length_append]
  have hlwin : lwin C (xL ++ k ++ y) b.length = v.take (t + (C.τ + 1) * b.length) := by
    rw [compl_take hv (by omega) (by rw [hal, hufl]; omega) (by rw [e4]; omega), hal]
    unfold lwin
    rw [← ht, take3_le _ _ _ (by omega), take3_le _ _ _ (by omega)]
  have hrwin : rwin C (x ++ k ++ y).length (x ++ k ++ yR) b.length = v.drop t := by
    have := compl_drop hv (by omega) (by rw [hal, hufl]; omega) (ℓ := β + C.τ * b.length)
      (by omega)
    rw [show v.length - (β + C.τ * b.length) = t by omega, hal] at this
    rw [this]
    unfold rwin
    rw [← hβ]
    congr 3
    have hds : ∀ A₁ : List α, (A₁ ++ k ++ yR).drop ((A₁ ++ k ++ yR).length - b.length) =
        (k ++ yR).drop ((k ++ yR).length - b.length) := by
      intro A₁
      rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (as := A₁)
        (by simp only [List.length_append]; omega), List.nil_append]
      congr 1
      simp only [List.length_append]
      omega
    rw [hds xL, hds x]
  refine ⟨PL, xL, bL, yR, SR, bR, W, Z, d, hoL, hoR, by rw [hW, hWZ], hd, ?_, ?_, ?_, ?_⟩
  · rw [hclsW, hlwin, List.take_take, show min t (t + (C.τ + 1) * b.length) = t by omega]
  · rw [hclsZ, hrwin, List.drop_drop]
  · rw [hlwin, List.drop_take, show t + (C.τ + 1) * b.length - t = (C.τ + 1) * b.length by omega]
    exact hdw
  · rw [hrwin]
    exact hdτ

end Compl

end S71c

end BurnsideOdd
