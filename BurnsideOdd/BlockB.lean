import BurnsideOdd.Block

namespace BurnsideOdd

namespace Blk

open RankCtx S71 S71b S71c

variable {α ι : Type*}

section Gap

variable [DecidableEq ι] {C : RankCtx α}

theorem gap_step (hC : C.Axioms) {s : TState ι α} (hnd : s.labels.Nodup)
    {i q ℓ : ι} (hiq : succOf i s.labels = some q) (hℓi : ℓ ≠ i) (hℓq : ℓ ≠ q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ G : List α}
    (ho : s.Occ C i P x k y S b) (ho₂ : s.Occ C q P₂ x₂ k₂ y₂ S₂ b₂)
    (hG : y ++ S = G ++ (k₂ ++ (y₂ ++ S₂)))
    {P' x' k' y' S' b' P₂' x₂' k₂' y₂' S₂' b₂' : List α}
    (ho' : (s.step C ℓ).Occ C i P' x' k' y' S' b')
    (ho₂' : (s.step C ℓ).Occ C q P₂' x₂' k₂' y₂' S₂' b₂') :
    k' = k ∧ k₂' = k₂ ∧ y' ++ S' = G ++ (k₂' ++ (y₂' ++ S₂')) := by
  by_cases hℓ : ℓ ∈ s.labels
  · have hi : i ∈ s.labels := succOf_mem_self _ hiq
    rcases before_total _ hℓ hi hℓi with hb | hb
    · have hbq : Before ℓ q s.labels := before_succOf _ hnd hb hiq
      obtain ⟨e1, e2⟩ := occAux_step_after s.tail [] s.head hnd hb ho ho'
      obtain ⟨e3, e4⟩ := occAux_step_after s.tail [] s.head hnd hbq ho₂ ho₂'
      refine ⟨e1, e3, ?_⟩
      rw [e2, hG, e3, e4]
    · have hbq : Before q ℓ s.labels := by
        rcases before_succ_cases _ hnd hb with h | ⟨q', hq', hb'⟩
        · rw [hiq] at h
          exact absurd (Option.some.inj h) (Ne.symm hℓq)
        · rw [hiq] at hq'
          rw [Option.some.inj hq']
          exact hb'
      obtain ⟨e1, e2⟩ := occAux_step_before s.tail [] s.head hnd hb ho ho'
      obtain ⟨e3, e4⟩ := occAux_step_before s.tail [] s.head hnd hbq ho₂ ho₂'
      refine ⟨e1, e3, ?_⟩
      have w12 := (TState.occ_word ho₂).symm.trans (TState.occ_word ho)
      have h1 : (P₂ ++ x₂) ++ (k₂ ++ (y₂ ++ S₂)) = (P ++ x ++ k ++ G) ++ (k₂ ++ (y₂ ++ S₂)) := by
        have e : P ++ (x ++ k ++ y) ++ S = (P ++ x ++ k) ++ (y ++ S) := by
          simp [List.append_assoc]
        rw [e, hG] at w12
        simpa [List.append_assoc] using w12
      have hP2 := List.append_cancel_right h1
      have w12' := (TState.occ_word ho₂').symm.trans (TState.occ_word ho')
      have h2 : (P ++ x ++ k) ++ (y' ++ S') = (P ++ x ++ k) ++ (G ++ (k₂' ++ (y₂' ++ S₂'))) := by
        have e : P' ++ (x' ++ k' ++ y') ++ S' = (P' ++ x') ++ k' ++ (y' ++ S') := by
          simp [List.append_assoc]
        have e' : P₂' ++ (x₂' ++ k₂' ++ y₂') ++ S₂' = (P₂' ++ x₂') ++ (k₂' ++ (y₂' ++ S₂')) := by
          simp [List.append_assoc]
        rw [e, e', e2, e4, hP2, e1] at w12'
        simpa [List.append_assoc] using w12'.symm
      exact List.append_cancel_left h2
  · rw [TState.step_of_not_mem C ℓ s hℓ] at ho' ho₂'
    obtain ⟨-, -, e1, e2, e3, -⟩ := TState.occ_unique hC ho ho'
    obtain ⟨-, -, e4, e5, e6, -⟩ := TState.occ_unique hC ho₂ ho₂'
    subst e1 e2 e3 e4 e5 e6
    exact ⟨rfl, rfl, hG⟩

theorem gap_run (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i q : ι} :
    ∀ (σ : List ι) (s : TState ι α), s.InvG C → s.labels.Nodup → i ∉ σ → q ∉ σ →
      succOf i s.labels = some q →
      ∀ {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ G : List α},
        s.Occ C i P x k y S b → s.Occ C q P₂ x₂ k₂ y₂ S₂ b₂ →
        y ++ S = G ++ (k₂ ++ (y₂ ++ S₂)) →
        ∀ {P' x' k' y' S' b' P₂' x₂' k₂' y₂' S₂' b₂' : List α},
          (s.run C σ).Occ C i P' x' k' y' S' b' → (s.run C σ).Occ C q P₂' x₂' k₂' y₂' S₂' b₂' →
          y' ++ S' = G ++ (k₂' ++ (y₂' ++ S₂')) := by
  intro σ
  induction σ with
  | nil =>
    intro s _ _ _ _ _ P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ G ho ho₂ hG P' x' k' y' S' b' P₂' x₂' k₂' y₂'
      S₂' b₂' ho' ho₂'
    obtain ⟨-, -, e1, e2, e3, -⟩ := TState.occ_unique hC ho ho'
    obtain ⟨-, -, e4, e5, e6, -⟩ := TState.occ_unique hC ho₂ ho₂'
    subst e1 e2 e3 e4 e5 e6
    exact hG
  | cons ℓ σ ih =>
    intro s hs hnd hiσ hqσ hiq P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ G ho ho₂ hG P' x' k' y' S' b' P₂'
      x₂' k₂' y₂' S₂' b₂' ho' ho₂'
    have hℓi : ℓ ≠ i := fun e => hiσ (by rw [e]; exact List.mem_cons_self)
    have hℓq : ℓ ≠ q := fun e => hqσ (by rw [e]; exact List.mem_cons_self)
    have hiσ' : i ∉ σ := fun h => hiσ (List.mem_cons_of_mem _ h)
    have hqσ' : q ∉ σ := fun h => hqσ (List.mem_cons_of_mem _ h)
    have hs₁ := TState.invG_step hC hS1 hSle hτS ℓ s hs
    have hnd₁ : (s.step C ℓ).labels.Nodup := by
      rw [TState.labels_step]
      exact hnd.erase ℓ
    have hiq₁ : succOf i (s.step C ℓ).labels = some q :=
      TState.succOf_run C [ℓ] s (by simp [Ne.symm hℓi]) (by simp [Ne.symm hℓq]) hiq
    have hi₁ : i ∈ (s.step C ℓ).labels := succOf_mem_self _ hiq₁
    have hq₁ : q ∈ (s.step C ℓ).labels := succOf_mem _ hiq₁
    obtain ⟨Pa, xa, ka, ya, Sa, ba, hoa⟩ := TState.occ_exists hs₁ hi₁
    obtain ⟨Pb, xb, kb, yb, Sb, bb, hob⟩ := TState.occ_exists hs₁ hq₁
    obtain ⟨-, -, hG₁⟩ := gap_step hC hnd hiq hℓi hℓq ho ho₂ hG hoa hob
    exact ih (s.step C ℓ) hs₁ hnd₁ hiσ' hqσ' hiq₁ hoa hob hG₁ ho' ho₂'

theorem occ_gap_run (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {i q : ι} (hiq : succOf i s.labels = some q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : s.Occ C i P x k y S b) (ho₂ : s.Occ C q P₂ x₂ k₂ y₂ S₂ b₂) (hsep : C.Sep W)
    (hS : S = W ++ ((x₂ ++ k₂ ++ y₂) ++ S₂))
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hqσ : q ∉ σ)
    {P' x' k' y' S' b' P₂' x₂' k₂' y₂' S₂' b₂' : List α}
    (ho' : (s.run C σ).Occ C i P' x' k' y' S' b')
    (ho₂' : (s.run C σ).Occ C q P₂' x₂' k₂' y₂' S₂' b₂') :
    S' = W ++ ((x₂' ++ k₂' ++ y₂') ++ S₂') := by
  have hG : y ++ S = (y ++ W ++ x₂) ++ (k₂ ++ (y₂ ++ S₂)) := by
    rw [hS]
    simp [List.append_assoc]
  have hG' := gap_run hC hS1 hSle hτS σ s hs hnd hiσ hqσ hiq ho ho₂ hG ho' ho₂'
  have hy := TState.y_len_of_sep hC hS1 hSle hτS hs hnd hiq ho ho₂ hsep hS hσ hiσ ho'
  have hx := TState.x_len_of_sep hC hS1 hSle hτS hs hnd hiq ho ho₂ hsep hS hσ hqσ ho₂'
  have hG'' : y' ++ S' = y ++ (W ++ x₂ ++ (k₂' ++ (y₂' ++ S₂'))) := by
    rw [hG']
    simp [List.append_assoc]
  obtain ⟨hyy, hSS⟩ := List.append_inj hG'' hy
  have hw := (TState.occ_word ho₂').symm.trans (TState.occ_word ho')
  have h1 : (P₂' ++ x₂') ++ (k₂' ++ (y₂' ++ S₂')) =
      (P' ++ x' ++ k' ++ y' ++ W) ++ x₂ ++ (k₂' ++ (y₂' ++ S₂')) := by
    rw [hSS] at hw
    simpa [List.append_assoc] using hw
  have h2 := List.append_cancel_right h1
  obtain ⟨-, hxx⟩ := List.append_inj' h2 hx
  rw [hSS, hxx]
  simp [List.append_assoc]

end Gap

section Iso

variable [DecidableEq ι] {C : RankCtx α}

theorem side_D₁ {L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side D₁ :=
  ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩

theorem side_E₂ {L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side E₂ :=
  ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩

theorem sep_of_pow (hSτ : C.S ≤ C.τ) {a G₀ G₁ : List α} (ha : a ∈ C.Root) :
    C.Sep (G₀ ++ (List.replicate C.τ a).flatten ++ G₁) :=
  ⟨(List.replicate C.τ a).flatten, a, ha, ⟨C.τ, List.infix_refl _⟩, ⟨G₀, G₁, rfl⟩,
    by rw [length_flatten_replicate]; exact Nat.mul_le_mul_right _ hSτ⟩

theorem hat_iso_right_step (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {t : TState ι α} (ht : t.InvG C) (hnd : t.labels.Nodup)
    {i q : ι} (hiq : succOf i t.labels = some q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : t.Occ C i P x k y S b) (ho₂ : t.Occ C q P₂ x₂ k₂ y₂ S₂ b₂) (hiso : C.StrongIsoIn W)
    (hS : S = W ++ ((x₂ ++ k₂ ++ y₂) ++ S₂))
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : List α} (hq : (t.step C q).Occ C i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have hsepW : C.Sep W := h71_sep_of_strongIso hSτ hiso
  obtain ⟨a, ha, b', hb', d, hd, M₁, M₂, G₀, G₁, hW⟩ := hiso
  have hiq' : i ≠ q := succOf_ne _ hnd hiq
  have hyq : yq = y := TState.iso_left_of_sep hC hS1 hSle hτS ht hnd hiq ho ho₂ hsepW hS hq
  obtain ⟨hkq, hPxq⟩ := occAux_step_pred t.tail [] t.head hnd hiq ho hq
  obtain ⟨Po, xo, yo, So, bo, hoo, -, -, -, hxo, -⟩ := TState.occ_step hC hS1 hSle hτS hiq' t ht ho
  obtain ⟨-, hxe, -, -, -, -⟩ := TState.occ_unique hC hq hoo
  have hxl : xq.length = x.length := by
    rw [hxe]
    refine hxo (fun hp => ?_)
    exact succOf_asymm _ hnd hiq (succOf_of_predOf hnd hp)
  obtain ⟨hPq, hxq⟩ := List.append_inj' hPxq hxl
  obtain ⟨a₂, v₂, L₂, D₁, D₂, D₃, v₂', E₁, E₂, E₃, R₂, ha₂, hv₂, -, -, T₂, -⟩ :=
    TState.turn_data hC hτS ht ho₂
  have hword := TState.step_word_of_occ hC hS1 hSle hτS t ht ho₂ ha₂ hv₂
  rw [T₂.hres] at hword
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P ++ (x ++ k ++ y) ++ G₀ ++ (List.replicate C.τ a).flatten ++ M₁ ++
      (List.replicate C.τ b').flatten ++ M₂ := ⟨_, rfl⟩
  have hP₂ : P₂ = Q ++ ((List.replicate C.τ d).flatten ++ G₁) := by
    have h1 := (TState.occ_word ho₂).symm.trans (TState.occ_word ho)
    rw [hS, ← hW] at h1
    have h2 : P₂ ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) =
        (Q ++ ((List.replicate C.τ d).flatten ++ G₁)) ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) := by
      rw [hQ]
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  have hL₂ := T₂.hL
  rw [hP₂] at hL₂
  obtain ⟨c', hLc, -⟩ : ∃ c', L₂ = Q ++ c' ∧
      (List.replicate C.τ d).flatten ++ G₁ = c' ++ D₁ := by
    rcases List.append_eq_append_iff.mp hL₂.symm with ⟨a', -, hD⟩ | ⟨c', h1, h2⟩
    · exfalso
      exact pow_not_in_side hC hSτ (side_D₁ T₂) hd ⟨a', G₁, by rw [hD, List.append_assoc]⟩
    · exact ⟨c', h1, h2⟩
  have hSq : Sq = (G₀ ++ (List.replicate C.τ a).flatten ++ M₁) ++
      (List.replicate C.τ b').flatten ++ (M₂ ++ (c' ++ D₃ ++ v₂' ++ E₃ ++ R₂)) := by
    have h1 := (TState.occ_word hq).symm.trans hword
    rw [hPq, hxq, hkq, hyq, hLc, hQ] at h1
    have h2 : (P ++ (x ++ k ++ y)) ++ Sq = (P ++ (x ++ k ++ y)) ++
        ((G₀ ++ (List.replicate C.τ a).flatten ++ M₁) ++
          (List.replicate C.τ b').flatten ++ (M₂ ++ (c' ++ D₃ ++ v₂' ++ E₃ ++ R₂))) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_left h2
  have hSform : S = (G₀ ++ (List.replicate C.τ a).flatten ++ M₁) ++
      (List.replicate C.τ b').flatten ++
        (M₂ ++ (List.replicate C.τ d).flatten ++ G₁ ++ ((x₂ ++ k₂ ++ y₂) ++ S₂)) := by
    rw [hS, ← hW]
    simp [List.append_assoc]
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word ho]
    exact ht.1
  have h1 : (C.τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  rw [hPq, hxq, hkq, hyq, hSq] at hhatq
  rw [hSform] at hhat hA hM
  have hsepN : C.Sep (G₀ ++ (List.replicate C.τ a).flatten) := by
    simpa using sep_of_pow (G₀ := G₀) (G₁ := []) hSτ ha
  exact hat_local_right_tau hC hSτ hb' hsepN hA hM hb hfb h1 hμ hhat hhatq

theorem hat_iso_left_step (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {t : TState ι α} (ht : t.InvG C) (hnd : t.labels.Nodup)
    {p i : ι} (hpi : succOf p t.labels = some i)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : t.Occ C i P x k y S b) (ho₂ : t.Occ C p P₂ x₂ k₂ y₂ S₂ b₂) (hiso : C.StrongIsoIn W)
    (hS₂ : S₂ = W ++ ((x ++ k ++ y) ++ S))
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : List α} (hq : (t.step C p).Occ C i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have hsepW : C.Sep W := h71_sep_of_strongIso hSτ hiso
  obtain ⟨a, ha, b', hb', d, hd, M₁, M₂, G₀, G₁, hW⟩ := hiso
  have hip : i ≠ p := (succOf_ne _ hnd hpi).symm
  have hxq : xq = x := TState.iso_right_of_sep hC hS1 hSle hτS ht hnd hpi ho₂ ho hsepW hS₂ hq
  obtain ⟨hkq, hySq⟩ := occAux_step_succ t.tail [] t.head hnd hpi ho hq
  obtain ⟨Po, xo, yo, So, bo, hoo, -, -, -, -, hyo⟩ := TState.occ_step hC hS1 hSle hτS hip t ht ho
  obtain ⟨-, -, -, hye, -, -⟩ := TState.occ_unique hC hq hoo
  have hyl : yq.length = y.length := by
    rw [hye]
    exact hyo (succOf_asymm _ hnd hpi)
  obtain ⟨hyq, hSq⟩ := List.append_inj hySq hyl
  obtain ⟨a₂, v₂, L₂, D₁, D₂, D₃, v₂', E₁, E₂, E₃, R₂, ha₂, hv₂, -, -, T₂, -⟩ :=
    TState.turn_data hC hτS ht ho₂
  have hword := TState.step_word_of_occ hC hS1 hSle hτS t ht ho₂ ha₂ hv₂
  rw [T₂.hres] at hword
  obtain ⟨Rest, hRest⟩ : ∃ Rest, Rest = M₁ ++ (List.replicate C.τ b').flatten ++ M₂ ++
      (List.replicate C.τ d).flatten ++ G₁ ++ ((x ++ k ++ y) ++ S) := ⟨_, rfl⟩
  have hR₂ := T₂.hR
  have hS₂' : S₂ = (G₀ ++ (List.replicate C.τ a).flatten) ++ Rest := by
    rw [hS₂, ← hW, hRest]
    simp [List.append_assoc]
  rw [hS₂'] at hR₂
  obtain ⟨a', hRa⟩ : ∃ a', R₂ = a' ++ Rest := by
    rcases List.append_eq_append_iff.mp hR₂.symm with ⟨a', -, h2⟩ | ⟨c', h1, -⟩
    · exact ⟨a', h2⟩
    · exfalso
      exact pow_not_in_side hC hSτ (side_E₂ T₂) ha ⟨G₀, c', by rw [h1, List.append_assoc]⟩
  have hPq : Pq = (L₂ ++ D₃ ++ v₂' ++ E₃ ++ a' ++ M₁) ++ (List.replicate C.τ b').flatten ++
      (M₂ ++ ((List.replicate C.τ d).flatten ++ G₁)) := by
    have h1 := (TState.occ_word hq).symm.trans hword
    rw [hxq, hkq, hyq, hSq, hRa, hRest] at h1
    have h2 : Pq ++ ((x ++ k ++ y) ++ S) =
        ((L₂ ++ D₃ ++ v₂' ++ E₃ ++ a' ++ M₁) ++ (List.replicate C.τ b').flatten ++
          (M₂ ++ ((List.replicate C.τ d).flatten ++ G₁))) ++ ((x ++ k ++ y) ++ S) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  have hPform : P = (P₂ ++ (x₂ ++ k₂ ++ y₂) ++ G₀ ++ (List.replicate C.τ a).flatten ++ M₁) ++
      (List.replicate C.τ b').flatten ++ (M₂ ++ ((List.replicate C.τ d).flatten ++ G₁)) := by
    have h1 := (TState.occ_word ho).symm.trans (TState.occ_word ho₂)
    rw [hS₂, ← hW] at h1
    have h2 : P ++ ((x ++ k ++ y) ++ S) =
        ((P₂ ++ (x₂ ++ k₂ ++ y₂) ++ G₀ ++ (List.replicate C.τ a).flatten ++ M₁) ++
          (List.replicate C.τ b').flatten ++ (M₂ ++ ((List.replicate C.τ d).flatten ++ G₁))) ++
          ((x ++ k ++ y) ++ S) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word ho]
    exact ht.1
  have h1 : (C.τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  rw [hPq, hxq, hkq, hyq, hSq] at hhatq
  rw [hPform] at hhat hA hM
  have hsepN : C.Sep ((List.replicate C.τ d).flatten ++ G₁) := by
    simpa using sep_of_pow (G₀ := []) (G₁ := G₁) hSτ hd
  exact hat_local_left_tau hC hSτ hb' hsepN hA hM hb hfb h1 hμ hhat hhatq

theorem mu_run (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hBd : s.Bounded C) {i : ι} {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) {P' x' k' y' S' b' : List α}
    (ho' : (s.run C σ).Occ C i P' x' k' y' S' b') :
    (x' ++ k' ++ y').length + (2 * C.S + C.τ + 1) * b'.length ≤ C.n * b'.length := by
  have hi : i ∈ s.labels := occAux_mem _ _ _ ho
  have hB := hBd i hi P x k y S b ho
  obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hσ hiσ ho ho'
  rw [hbl]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b.length
  have e1 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + C.τ * b.length + b.length := by
    ring
  have e2 : (4 * C.S + 3 * C.τ + 3) * b.length =
      4 * (C.S * b.length) + 3 * (C.τ * b.length) + 3 * b.length := by ring
  have e3 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  omega

theorem hatAt_perm (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) {ρ ρ' : List ι}
    (hp : ρ.Perm ρ') (hnd : ρ.Nodup) {i : ι} {w : List α} :
    s.HatAt C i ρ w ↔ s.HatAt C i ρ' w := by
  unfold TState.HatAt
  rw [TState.run_perm_of_invG hC hS1 hSle hτS hp hnd s hs]

theorem hat_iso_right (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hBd : s.Bounded C) {i q : ι} (hiq : succOf i s.labels = some q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : s.Occ C i P x k y S b) (ho₂ : s.Occ C q P₂ x₂ k₂ y₂ S₂ b₂) (hiso : C.StrongIsoIn W)
    (hS : S = W ++ ((x₂ ++ k₂ ++ y₂) ++ S₂))
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hqσ : q ∉ σ) {w wq : List α}
    (h₁ : s.HatAt C i σ w) (h₂ : s.HatAt C i (σ ++ [q]) wq) : wq = w := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have ht := TState.invG_run hC hS1 hSle hτS σ s hs
  have hndt := TState.labels_run_nodup C σ s hnd
  have hiqt : succOf i (s.run C σ).labels = some q := TState.succOf_run C σ s hiσ hqσ hiq
  obtain ⟨P', x', k', y', S', b', Pa, Sa, ho', hhat⟩ := h₁
  obtain ⟨P₂', x₂', k₂', y₂', S₂', b₂', ho₂'⟩ := TState.occ_exists ht (succOf_mem _ hiqt)
  have hS' := occ_gap_run hC hS1 hSle hτS hs hnd hiq ho ho₂ (h71_sep_of_strongIso hSτ hiso) hS
    hσ hiσ hqσ ho' ho₂'
  have hμ := mu_run hC hS1 hSle hτS hs hnd hBd ho hσ hiσ ho'
  obtain ⟨Pq, xq, kq, yq, Sq, bq, Pq', Sq', hq, hhatq⟩ := h₂
  rw [TState.run_append_singleton] at hq
  exact hat_iso_right_step hC hS1 hSτ hτS ht hndt hiqt ho' ho₂' hiso hS' hμ hhat hq hhatq

theorem hat_iso_left (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hBd : s.Bounded C) {p i : ι} (hpi : succOf p s.labels = some i)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : s.Occ C i P x k y S b) (ho₂ : s.Occ C p P₂ x₂ k₂ y₂ S₂ b₂) (hiso : C.StrongIsoIn W)
    (hS₂ : S₂ = W ++ ((x ++ k ++ y) ++ S))
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hpσ : p ∉ σ) {w wq : List α}
    (h₁ : s.HatAt C i σ w) (h₂ : s.HatAt C i (σ ++ [p]) wq) : wq = w := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have ht := TState.invG_run hC hS1 hSle hτS σ s hs
  have hndt := TState.labels_run_nodup C σ s hnd
  have hpit : succOf p (s.run C σ).labels = some i := TState.succOf_run C σ s hpσ hiσ hpi
  obtain ⟨P', x', k', y', S', b', Pa, Sa, ho', hhat⟩ := h₁
  obtain ⟨P₂', x₂', k₂', y₂', S₂', b₂', ho₂'⟩ := TState.occ_exists ht (succOf_mem_self _ hpit)
  have hS₂' := occ_gap_run hC hS1 hSle hτS hs hnd hpi ho₂ ho (h71_sep_of_strongIso hSτ hiso) hS₂
    hσ hpσ hiσ ho₂' ho'
  have hμ := mu_run hC hS1 hSle hτS hs hnd hBd ho hσ hiσ ho'
  obtain ⟨Pq, xq, kq, yq, Sq, bq, Pq', Sq', hq, hhatq⟩ := h₂
  rw [TState.run_append_singleton] at hq
  exact hat_iso_left_step hC hS1 hSτ hτS ht hndt hpit ho' ho₂' hiso hS₂' hμ hhat hq hhatq

end Iso

section Holds

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem hatIsoInert_holds (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) :
    HatIsoInert C θ A := by
  intro a f u haf ho hiso γ hγ _
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hS1 := H.S_pos
  have hSle := H.S_le
  have hτS := H.τ_le
  obtain ⟨P, x, k, y, S, b, hu, hoa, -⟩ := ho.state hC H
  obtain ⟨Pf, xf, kf, yf, Sf, bf, hof⟩ := TState.occ_exists hs (succOf_mem _ haf)
  have hle : a + u.length ≤ f := by
    by_contra hc
    rw [show f - (a + u.length) = 0 by omega] at hiso
    unfold win at hiso
    rw [List.take_zero] at hiso
    exact h71_strongIso_ne_nil hC (le_trans H.S_pos hSτ) hiso
  rw [hu] at hle hiso
  have hS := h71_gap_split hC H hoa hof hle
  have haf' : a ≠ f := succOf_ne _ hnd haf
  constructor
  · intro haγ z z' B B' h h'
    have haγ' : a ∈ toggle f γ := (mem_toggle_of_ne haf').mpr haγ
    rw [TState.side_of_mem haγ] at h
    rw [TState.side_of_mem haγ'] at h'
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hh₁, -⟩ := h
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hh₂, -⟩ := h'
    have hz : (TState.ofWord C θ A).HatAt C a (γ.erase a) z :=
      ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hh₁⟩
    have hz' : (TState.ofWord C θ A).HatAt C a ((toggle f γ).erase a) z' :=
      ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hh₂⟩
    have hρ : (γ.erase a).Nodup := hγ.erase a
    have haρ : a ∉ γ.erase a := not_mem_erase_self hγ a
    by_cases hfγ : f ∈ γ
    · have et : toggle f γ = γ.erase f := by simp [toggle, hfγ]
      rw [et, List.erase_comm] at hz'
      have hfρ : f ∈ γ.erase a := (List.mem_erase_of_ne (Ne.symm haf')).mpr hfγ
      rw [hatAt_perm hC hS1 hSle hτS hs (perm_erase_append hfρ) hρ] at hz
      have e := hat_iso_right hC hS1 hSτ hτS hs hnd hBd haf hoa hof hiso hS (hρ.erase f)
        (fun hm => haρ (List.mem_of_mem_erase hm)) (not_mem_erase_self hρ f) hz' hz
      rw [e]
    · have et : toggle f γ = f :: γ := by simp [toggle, hfγ]
      have e2 : (f :: γ).erase a = f :: γ.erase a := by
        simp [Ne.symm haf']
      rw [et, e2] at hz'
      have hfρ : f ∉ γ.erase a := fun hm => hfγ (List.mem_of_mem_erase hm)
      have hnd' : (f :: γ.erase a).Nodup := List.nodup_cons.mpr ⟨hfρ, hρ⟩
      rw [hatAt_perm hC hS1 hSle hτS hs (List.perm_append_singleton f _).symm hnd'] at hz'
      have e := hat_iso_right hC hS1 hSτ hτS hs hnd hBd haf hoa hof hiso hS hρ haρ hfρ hz hz'
      rw [e]
  · intro hfγ z z' B B' h h'
    have hfγ' : f ∈ toggle a γ := (mem_toggle_of_ne (Ne.symm haf')).mpr hfγ
    rw [TState.side_of_mem hfγ] at h
    rw [TState.side_of_mem hfγ'] at h'
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hh₁, -⟩ := h
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hh₂, -⟩ := h'
    have hz : (TState.ofWord C θ A).HatAt C f (γ.erase f) z :=
      ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hh₁⟩
    have hz' : (TState.ofWord C θ A).HatAt C f ((toggle a γ).erase f) z' :=
      ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hh₂⟩
    have hρ : (γ.erase f).Nodup := hγ.erase f
    have hfρ : f ∉ γ.erase f := not_mem_erase_self hγ f
    by_cases haγ : a ∈ γ
    · have et : toggle a γ = γ.erase a := by simp [toggle, haγ]
      rw [et, List.erase_comm] at hz'
      have haρ : a ∈ γ.erase f := (List.mem_erase_of_ne haf').mpr haγ
      rw [hatAt_perm hC hS1 hSle hτS hs (perm_erase_append haρ) hρ] at hz
      have e := hat_iso_left hC hS1 hSτ hτS hs hnd hBd haf hof hoa hiso hS (hρ.erase a)
        (fun hm => hfρ (List.mem_of_mem_erase hm)) (not_mem_erase_self hρ a) hz' hz
      rw [e]
    · have et : toggle a γ = a :: γ := by simp [toggle, haγ]
      have e2 : (a :: γ).erase f = a :: γ.erase f := by
        simp [haf']
      rw [et, e2] at hz'
      have haρ : a ∉ γ.erase f := fun hm => haγ (List.mem_of_mem_erase hm)
      have hnd' : (a :: γ.erase f).Nodup := List.nodup_cons.mpr ⟨haρ, hρ⟩
      rw [hatAt_perm hC hS1 hSle hτS hs (List.perm_append_singleton a _).symm hnd'] at hz'
      have e := hat_iso_left hC hS1 hSτ hτS hs hnd hBd haf hof hoa hiso hS hρ hfρ haρ hz hz'
      rw [e]

theorem noIso_holds (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ)
    {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ) : NoIso C θ A seq :=
  noIso_of_cand hC H hSτ (hatIsoInert_holds hC H hSτ) hc

end Holds

section C5

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem side_B [DecidableEq ι] (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) {a : ι} {γ : List ι}
    (hγ : γ.Nodup) {P x k y S b : List α} (ho : s.Occ C a P x k y S b) {z : List α} {B : ℕ}
    (h : s.Side C γ a z B) : B = b.length := by
  by_cases ha : a ∈ γ
  · obtain ⟨-, -, -, -, -, -, hB, -⟩ := TState.side_hat_data hC hS1 hSle hτS hs hγ ha ho h
    exact hB
  · obtain ⟨-, -, -, -, -, -, -, hB⟩ := TState.side_occ_data hC hS1 hSle hτS hs hγ ha ho h
    exact hB

theorem side_succ_of_iso (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) {a f : ℕ}
    (haf : succOf a (TState.ofWord C θ A).labels = some f) {u : List α} (ho : OccAt C θ A a u)
    (hiso : C.StrongIsoIn (win A (a + u.length) (f - (a + u.length))))
    {σ : List ℕ} (hσ : σ.Nodup) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels)
    (hfσ : f ∉ σ) {z : List α} {B : ℕ} (hz : (TState.ofWord C θ A).Side C σ a z B) :
    ∃ z' B', (TState.ofWord C θ A).Side C (f :: σ) a z' B' ∧ z'.length = z.length ∧ B' = B := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hal : a ∈ (TState.ofWord C θ A).labels := succOf_mem_self _ haf
  have hfl : f ∈ (TState.ofWord C θ A).labels := succOf_mem _ haf
  have hσf : (f :: σ).Nodup := List.nodup_cons.mpr ⟨hfσ, hσ⟩
  obtain ⟨z', B', hz'⟩ := TState.side_exists hC H.S_pos H.S_le H.τ_le hs hnd hBd hal hσf
  have et : toggle f σ = f :: σ := by simp [toggle, hfσ]
  obtain ⟨i1, -⟩ := h71_inert hC H hSτ (hatIsoInert_holds hC H hSτ) haf ho hiso hσ hσl
  have hlen := i1 z z' B B' hz (by rw [et]; exact hz')
  obtain ⟨P, x, k, y, S, b, hoa⟩ := TState.occ_exists hs hal
  have hB := side_B hC H.S_pos H.S_le H.τ_le hs hσ hoa hz
  have hB' := side_B hC H.S_pos H.S_le H.τ_le hs hσf hoa hz'
  exact ⟨z', B', hz', hlen.symm, by rw [hB, hB']⟩

end C5

end Blk

end BurnsideOdd
