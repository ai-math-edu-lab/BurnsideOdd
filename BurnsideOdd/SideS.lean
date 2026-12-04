import BurnsideOdd.BlockB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace SideS

open RankCtx S71 S71b S71c Blk

variable {α ι : Type*}

section Words

variable {C : RankCtx α}

def StrongIsoS (C : RankCtx α) (G : List α) : Prop :=
  ∃ G₁ d G₂, C.Sep G₁ ∧ d ∈ C.Root ∧ C.Sep G₂ ∧
    G₁ ++ (List.replicate C.τ d).flatten ++ G₂ <:+: G

def SepBlock (C : RankCtx α) (G : List α) : Prop :=
  ∃ G₁ d, C.Sep G₁ ∧ d ∈ C.Root ∧ G₁ ++ (List.replicate C.τ d).flatten <:+: G

theorem sep_mono' {G G' : List α} (h : C.Sep G) (hG : G <:+: G') : C.Sep G' := by
  obtain ⟨w, b, hb, hf, hw, hl⟩ := h
  exact ⟨w, b, hb, hf, hw.trans hG, hl⟩

theorem sep_pow {a : List α} (ha : a ∈ C.Root) {k : ℕ} (hk : C.S ≤ k) :
    C.Sep (List.replicate k a).flatten :=
  ⟨(List.replicate k a).flatten, a, ha, ⟨k, List.infix_refl _⟩, List.infix_refl _,
    by rw [length_flatten_replicate]; exact Nat.mul_le_mul_right _ hk⟩

theorem sep_not_in_side (hC : C.Axioms) {D G : List α} (hD : C.Side D) (h : C.Sep G)
    (hG : G <:+: D) : False := by
  obtain ⟨w, b, hb, hf, hw, hl⟩ := h
  have := hC.runs hD hb hf (hw.trans hG)
  omega

theorem sepBlock_mono {G G' : List α} (h : SepBlock C G) (hG : G <:+: G') : SepBlock C G' := by
  obtain ⟨G₁, d, h1, hd, hi⟩ := h
  exact ⟨G₁, d, h1, hd, hi.trans hG⟩

theorem sep_of_strongIsoS {G : List α} (h : StrongIsoS C G) : C.Sep G := by
  obtain ⟨G₁, d, G₂, h1, -, -, hi⟩ := h
  exact sep_mono' h1 (List.IsInfix.trans ⟨[], (List.replicate C.τ d).flatten ++ G₂,
    by simp [List.append_assoc]⟩ hi)

theorem strongIsoS_ne_nil (hC : C.Axioms) (hS1 : 1 ≤ C.S) : ¬ StrongIsoS C [] := by
  intro h
  have hs := sep_of_strongIsoS h
  exact hC.sep_ne_nil hS1 hs rfl

theorem strongIsoS_of_parts {G G₁ M₁ d M₂ G₂ : List α} (h1 : C.Sep G₁) (hd : d ∈ C.Root)
    (h2 : C.Sep G₂)
    (hi : G₁ ++ M₁ ++ (List.replicate C.τ d).flatten ++ M₂ ++ G₂ <:+: G) : StrongIsoS C G :=
  ⟨G₁ ++ M₁, d, M₂ ++ G₂, sep_mono' h1 (List.prefix_append _ _).isInfix, hd,
    sep_mono' h2 (List.suffix_append _ _).isInfix, by simpa [List.append_assoc] using hi⟩

theorem strongIsoS_of_strongIso (hSτ : C.S ≤ C.τ) {G : List α} (h : C.StrongIsoIn G) :
    StrongIsoS C G := by
  obtain ⟨a, ha, b, hb, d, hd, M₁, M₂, hi⟩ := h
  exact strongIsoS_of_parts (sep_pow ha hSτ) hb (sep_pow hd hSτ) hi

theorem sepBlock_of_two (hSτ : C.S ≤ C.τ) {a b M G : List α} (ha : a ∈ C.Root) (hb : b ∈ C.Root)
    (hi : (List.replicate C.τ a).flatten ++ M ++ (List.replicate C.τ b).flatten <:+: G) :
    SepBlock C G :=
  ⟨(List.replicate C.τ a).flatten ++ M, b, sep_mono' (sep_pow ha hSτ)
    (List.prefix_append _ _).isInfix, hb, hi⟩

end Words

section Iso

variable [DecidableEq ι] {C : RankCtx α}

theorem hat_iso_right_stepS (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {t : TState ι α} (ht : t.InvG C) (hnd : t.labels.Nodup)
    {i q : ι} (hiq : succOf i t.labels = some q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : t.Occ C i P x k y S b) (ho₂ : t.Occ C q P₂ x₂ k₂ y₂ S₂ b₂) (hiso : StrongIsoS C W)
    (hS : S = W ++ ((x₂ ++ k₂ ++ y₂) ++ S₂))
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : List α} (hq : (t.step C q).Occ C i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have hsepW : C.Sep W := sep_of_strongIsoS hiso
  obtain ⟨G₁, d, G₂, hs1, hd, hs2, Gl, Gr, hW⟩ := hiso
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
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P ++ (x ++ k ++ y) ++ Gl ++ G₁ ++ (List.replicate C.τ d).flatten :=
    ⟨_, rfl⟩
  have hP₂ : P₂ = Q ++ (G₂ ++ Gr) := by
    have h1 := (TState.occ_word ho₂).symm.trans (TState.occ_word ho)
    rw [hS, ← hW] at h1
    have h2 : P₂ ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) =
        (Q ++ (G₂ ++ Gr)) ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) := by
      rw [hQ]
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  have hL₂ := T₂.hL
  rw [hP₂] at hL₂
  obtain ⟨c', hLc⟩ : ∃ c', L₂ = Q ++ c' := by
    rcases List.append_eq_append_iff.mp hL₂.symm with ⟨a', -, hD⟩ | ⟨c', h1, -⟩
    · exfalso
      exact sep_not_in_side hC (side_D₁ T₂) hs2 ⟨a', Gr, by rw [hD, List.append_assoc]⟩
    · exact ⟨c', h1⟩
  have hSq : Sq = ((Gl ++ G₁) ++ []) ++ (List.replicate C.τ d).flatten ++
      (c' ++ D₃ ++ v₂' ++ E₃ ++ R₂) := by
    have h1 := (TState.occ_word hq).symm.trans hword
    rw [hPq, hxq, hkq, hyq, hLc, hQ] at h1
    have h2 : (P ++ (x ++ k ++ y)) ++ Sq = (P ++ (x ++ k ++ y)) ++
        (((Gl ++ G₁) ++ []) ++ (List.replicate C.τ d).flatten ++
          (c' ++ D₃ ++ v₂' ++ E₃ ++ R₂)) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_left h2
  have hSform : S = ((Gl ++ G₁) ++ []) ++ (List.replicate C.τ d).flatten ++
      (G₂ ++ Gr ++ ((x₂ ++ k₂ ++ y₂) ++ S₂)) := by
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
  have hsepN : C.Sep (Gl ++ G₁) := sep_mono' hs1 (List.suffix_append _ _).isInfix
  exact hat_local_right_tau hC hSτ hd hsepN hA hM hb hfb h1 hμ hhat hhatq

theorem hat_iso_left_stepS (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {t : TState ι α} (ht : t.InvG C) (hnd : t.labels.Nodup)
    {p i : ι} (hpi : succOf p t.labels = some i)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : t.Occ C i P x k y S b) (ho₂ : t.Occ C p P₂ x₂ k₂ y₂ S₂ b₂) (hiso : StrongIsoS C W)
    (hS₂ : S₂ = W ++ ((x ++ k ++ y) ++ S))
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : List α} (hq : (t.step C p).Occ C i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have hsepW : C.Sep W := sep_of_strongIsoS hiso
  obtain ⟨G₁, d, G₂, hs1, hd, hs2, Gl, Gr, hW⟩ := hiso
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
  obtain ⟨Rest, hRest⟩ : ∃ Rest, Rest = (List.replicate C.τ d).flatten ++ G₂ ++ Gr ++
      ((x ++ k ++ y) ++ S) := ⟨_, rfl⟩
  have hR₂ := T₂.hR
  have hS₂' : S₂ = (Gl ++ G₁) ++ Rest := by
    rw [hS₂, ← hW, hRest]
    simp [List.append_assoc]
  rw [hS₂'] at hR₂
  obtain ⟨a', hRa⟩ : ∃ a', R₂ = a' ++ Rest := by
    rcases List.append_eq_append_iff.mp hR₂.symm with ⟨a', -, h2⟩ | ⟨c', h1, -⟩
    · exact ⟨a', h2⟩
    · exfalso
      exact sep_not_in_side hC (side_E₂ T₂) hs1 ⟨Gl, c', by rw [h1, List.append_assoc]⟩
  have hPq : Pq = (L₂ ++ D₃ ++ v₂' ++ E₃ ++ a') ++ (List.replicate C.τ d).flatten ++
      ([] ++ (G₂ ++ Gr)) := by
    have h1 := (TState.occ_word hq).symm.trans hword
    rw [hxq, hkq, hyq, hSq, hRa, hRest] at h1
    have h2 : Pq ++ ((x ++ k ++ y) ++ S) =
        ((L₂ ++ D₃ ++ v₂' ++ E₃ ++ a') ++ (List.replicate C.τ d).flatten ++
          ([] ++ (G₂ ++ Gr))) ++ ((x ++ k ++ y) ++ S) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  have hPform : P = (P₂ ++ (x₂ ++ k₂ ++ y₂) ++ Gl ++ G₁) ++ (List.replicate C.τ d).flatten ++
      ([] ++ (G₂ ++ Gr)) := by
    have h1 := (TState.occ_word ho).symm.trans (TState.occ_word ho₂)
    rw [hS₂, ← hW] at h1
    have h2 : P ++ ((x ++ k ++ y) ++ S) =
        ((P₂ ++ (x₂ ++ k₂ ++ y₂) ++ Gl ++ G₁) ++ (List.replicate C.τ d).flatten ++
          ([] ++ (G₂ ++ Gr))) ++ ((x ++ k ++ y) ++ S) := by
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
  have hsepN : C.Sep (G₂ ++ Gr) := sep_mono' hs2 (List.prefix_append _ _).isInfix
  exact hat_local_left_tau hC hSτ hd hsepN hA hM hb hfb h1 hμ hhat hhatq

theorem hat_iso_rightS (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hBd : s.Bounded C) {i q : ι} (hiq : succOf i s.labels = some q)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : s.Occ C i P x k y S b) (ho₂ : s.Occ C q P₂ x₂ k₂ y₂ S₂ b₂) (hiso : StrongIsoS C W)
    (hS : S = W ++ ((x₂ ++ k₂ ++ y₂) ++ S₂))
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hqσ : q ∉ σ) {w wq : List α}
    (h₁ : s.HatAt C i σ w) (h₂ : s.HatAt C i (σ ++ [q]) wq) : wq = w := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have ht := TState.invG_run hC hS1 hSle hτS σ s hs
  have hndt := TState.labels_run_nodup C σ s hnd
  have hiqt : succOf i (s.run C σ).labels = some q := TState.succOf_run C σ s hiσ hqσ hiq
  obtain ⟨P', x', k', y', S', b', Pa, Sa, ho', hhat⟩ := h₁
  obtain ⟨P₂', x₂', k₂', y₂', S₂', b₂', ho₂'⟩ := TState.occ_exists ht (succOf_mem _ hiqt)
  have hS' := occ_gap_run hC hS1 hSle hτS hs hnd hiq ho ho₂ (sep_of_strongIsoS hiso) hS
    hσ hiσ hqσ ho' ho₂'
  have hμ := mu_run hC hS1 hSle hτS hs hnd hBd ho hσ hiσ ho'
  obtain ⟨Pq, xq, kq, yq, Sq, bq, Pq', Sq', hq, hhatq⟩ := h₂
  rw [TState.run_append_singleton] at hq
  exact hat_iso_right_stepS hC hS1 hSτ hτS ht hndt hiqt ho' ho₂' hiso hS' hμ hhat hq hhatq

theorem hat_iso_leftS (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hBd : s.Bounded C) {p i : ι} (hpi : succOf p s.labels = some i)
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ W : List α}
    (ho : s.Occ C i P x k y S b) (ho₂ : s.Occ C p P₂ x₂ k₂ y₂ S₂ b₂) (hiso : StrongIsoS C W)
    (hS₂ : S₂ = W ++ ((x ++ k ++ y) ++ S))
    {σ : List ι} (hσ : σ.Nodup) (hiσ : i ∉ σ) (hpσ : p ∉ σ) {w wq : List α}
    (h₁ : s.HatAt C i σ w) (h₂ : s.HatAt C i (σ ++ [p]) wq) : wq = w := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have ht := TState.invG_run hC hS1 hSle hτS σ s hs
  have hndt := TState.labels_run_nodup C σ s hnd
  have hpit : succOf p (s.run C σ).labels = some i := TState.succOf_run C σ s hpσ hiσ hpi
  obtain ⟨P', x', k', y', S', b', Pa, Sa, ho', hhat⟩ := h₁
  obtain ⟨P₂', x₂', k₂', y₂', S₂', b₂', ho₂'⟩ := TState.occ_exists ht (succOf_mem_self _ hpit)
  have hS₂' := occ_gap_run hC hS1 hSle hτS hs hnd hpi ho₂ ho (sep_of_strongIsoS hiso) hS₂
    hσ hpσ hiσ ho₂' ho'
  have hμ := mu_run hC hS1 hSle hτS hs hnd hBd ho hσ hiσ ho'
  obtain ⟨Pq, xq, kq, yq, Sq, bq, Pq', Sq', hq, hhatq⟩ := h₂
  rw [TState.run_append_singleton] at hq
  exact hat_iso_left_stepS hC hS1 hSτ hτS ht hndt hpit ho' ho₂' hiso hS₂' hμ hhat hq hhatq

end Iso

section Holds

variable {C : RankCtx α} {θ : ℕ} {A : List α}

def HatIsoInertS (C : RankCtx α) (θ : ℕ) (A : List α) : Prop :=
  ∀ (a f : ℕ) (u : List α), succOf a (TState.ofWord C θ A).labels = some f → OccAt C θ A a u →
    StrongIsoS C (win A (a + u.length) (f - (a + u.length))) →
    ∀ γ : List ℕ, γ.Nodup → (∀ c ∈ γ, c ∈ (TState.ofWord C θ A).labels) →
      (a ∈ γ → ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C γ a z B →
        (TState.ofWord C θ A).Side C (toggle f γ) a z' B' → z.length = z'.length) ∧
      (f ∈ γ → ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C γ f z B →
        (TState.ofWord C θ A).Side C (toggle a γ) f z' B' → z.length = z'.length)

theorem hatIsoInertS_holds (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) :
    HatIsoInertS C θ A := by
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
    exact strongIsoS_ne_nil hC hS1 hiso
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
      have e := hat_iso_rightS hC hS1 hSτ hτS hs hnd hBd haf hoa hof hiso hS (hρ.erase f)
        (fun hm => haρ (List.mem_of_mem_erase hm)) (not_mem_erase_self hρ f) hz' hz
      rw [e]
    · have et : toggle f γ = f :: γ := by simp [toggle, hfγ]
      have e2 : (f :: γ).erase a = f :: γ.erase a := by
        simp [Ne.symm haf']
      rw [et, e2] at hz'
      have hfρ : f ∉ γ.erase a := fun hm => hfγ (List.mem_of_mem_erase hm)
      have hnd' : (f :: γ.erase a).Nodup := List.nodup_cons.mpr ⟨hfρ, hρ⟩
      rw [hatAt_perm hC hS1 hSle hτS hs (List.perm_append_singleton f _).symm hnd'] at hz'
      have e := hat_iso_rightS hC hS1 hSτ hτS hs hnd hBd haf hoa hof hiso hS hρ haρ hfρ hz hz'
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
      have e := hat_iso_leftS hC hS1 hSτ hτS hs hnd hBd haf hof hoa hiso hS (hρ.erase a)
        (fun hm => hfρ (List.mem_of_mem_erase hm)) (not_mem_erase_self hρ a) hz' hz
      rw [e]
    · have et : toggle a γ = a :: γ := by simp [toggle, haγ]
      have e2 : (a :: γ).erase f = a :: γ.erase f := by
        simp [haf']
      rw [et, e2] at hz'
      have haρ : a ∉ γ.erase f := fun hm => haγ (List.mem_of_mem_erase hm)
      have hnd' : (a :: γ.erase f).Nodup := List.nodup_cons.mpr ⟨haρ, hρ⟩
      rw [hatAt_perm hC hS1 hSle hτS hs (List.perm_append_singleton a _).symm hnd'] at hz'
      have e := hat_iso_leftS hC hS1 hSτ hτS hs hnd hBd haf hof hoa hiso hS hρ hfρ haρ hz hz'
      rw [e]

theorem h71_inertS (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) {a f : ℕ}
    (haf : succOf a (TState.ofWord C θ A).labels = some f) {u : List α} (ho : OccAt C θ A a u)
    (hiso : StrongIsoS C (win A (a + u.length) (f - (a + u.length))))
    {γ : List ℕ} (hγ : γ.Nodup) (hγl : ∀ c ∈ γ, c ∈ (TState.ofWord C θ A).labels) :
    (∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C γ a z B →
      (TState.ofWord C θ A).Side C (toggle f γ) a z' B' → z.length = z'.length) ∧
    (∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C γ f z B →
      (TState.ofWord C θ A).Side C (toggle a γ) f z' B' → z.length = z'.length) := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  obtain ⟨P, x, k, y, S, b, hu, hoa, -⟩ := ho.state hC H
  obtain ⟨Pf, xf, kf, yf, Sf, bf, hof⟩ := TState.occ_exists hs (succOf_mem _ haf)
  have hle : a + u.length ≤ f := by
    by_contra hc
    have hiso' := hiso
    rw [show f - (a + u.length) = 0 by omega] at hiso'
    unfold win at hiso'
    rw [List.take_zero] at hiso'
    exact strongIsoS_ne_nil hC H.S_pos hiso'
  have hiso₀ := hiso
  rw [hu] at hle hiso₀
  have hS := h71_gap_split hC H hoa hof hle
  obtain ⟨k1, k2⟩ := TState.sep_inert_kept hC H.S_pos H.S_le H.τ_le hs hnd haf hoa hof
    (sep_of_strongIsoS hiso₀) hS
  obtain ⟨t1, t2⟩ := hatIsoInertS_holds hC H hSτ a f u haf ho hiso γ hγ hγl
  refine ⟨fun z z' B B' h h' => ?_, fun z z' B B' h h' => ?_⟩
  · by_cases haγ : a ∈ γ
    · exact t1 haγ z z' B B' h h'
    · exact k1 γ z z' B B' hγ haγ h h'
  · by_cases hfγ : f ∈ γ
    · exact t2 hfγ z z' B B' h h'
    · exact k2 γ z z' B B' hγ hfγ h h'

theorem side_succ_of_isoS (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) {a f : ℕ}
    (haf : succOf a (TState.ofWord C θ A).labels = some f) {u : List α} (ho : OccAt C θ A a u)
    (hiso : StrongIsoS C (win A (a + u.length) (f - (a + u.length))))
    {σ : List ℕ} (hσ : σ.Nodup) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels)
    (hfσ : f ∉ σ) {z : List α} {B : ℕ} (hz : (TState.ofWord C θ A).Side C σ a z B) :
    ∃ z' B', (TState.ofWord C θ A).Side C (f :: σ) a z' B' ∧ z'.length = z.length ∧ B' = B := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hal : a ∈ (TState.ofWord C θ A).labels := succOf_mem_self _ haf
  have hσf : (f :: σ).Nodup := List.nodup_cons.mpr ⟨hfσ, hσ⟩
  obtain ⟨z', B', hz'⟩ := TState.side_exists hC H.S_pos H.S_le H.τ_le hs hnd hBd hal hσf
  have et : toggle f σ = f :: σ := by simp [toggle, hfσ]
  obtain ⟨i1, -⟩ := h71_inertS hC H hSτ haf ho hiso hσ hσl
  have hlen := i1 z z' B B' hz (by rw [et]; exact hz')
  obtain ⟨P, x, k, y, S, b, hoa⟩ := TState.occ_exists hs hal
  have hB := side_B hC H.S_pos H.S_le H.τ_le hs hσ hoa hz
  have hB' := side_B hC H.S_pos H.S_le H.τ_le hs hσf hoa hz'
  exact ⟨z', B', hz', hlen.symm, by rw [hB, hB']⟩

end Holds

end SideS

end BurnsideOdd
