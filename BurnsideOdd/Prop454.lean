import BurnsideOdd.StepInduction

namespace BurnsideOdd

variable {α ι : Type*}

noncomputable def TState.run [DecidableEq ι] (C : RankCtx α) (σ : List ι)
    (s : TState ι α) : TState ι α :=
  σ.foldl (fun s i => s.step C i) s

def HeredComm [DecidableEq ι] (C : RankCtx α) (l : List ι) (s : TState ι α) : Prop :=
  l.Nodup ∧ ∀ σ : List ι, σ.Nodup → (∀ i ∈ σ, i ∈ l) → ∀ x ∈ l, ∀ y ∈ l, x ≠ y →
    x ∉ σ → y ∉ σ → FirstHyp C x y [] (s.run C σ).head (s.run C σ).tail

theorem TState.run_perm [DecidableEq ι] (C : RankCtx α) {l₁ l₂ : List ι}
    (h : l₁.Perm l₂) (s : TState ι α) (hg : HeredComm C l₁ s) :
    s.run C l₁ = s.run C l₂ := by
  unfold TState.run
  refine foldl_step_perm (fun i s => s.step C i) (HeredComm C) ?_ ?_ ?_ h s hg.1 hg
  · intro l l' s hp hgs
    obtain ⟨hnd, hh⟩ := hgs
    refine ⟨hp.nodup_iff.mp hnd, ?_⟩
    intro σ hσ hsub x hx y hy hxy hxσ hyσ
    exact hh σ hσ (fun i hi => hp.mem_iff.mpr (hsub i hi)) x (hp.mem_iff.mpr hx) y
      (hp.mem_iff.mpr hy) hxy hxσ hyσ
  · intro x l s hgs
    obtain ⟨hnd, hh⟩ := hgs
    have hx : x ∉ l := (List.nodup_cons.mp hnd).1
    refine ⟨(List.nodup_cons.mp hnd).2, ?_⟩
    intro σ hσ hsub a ha b hb hab haσ hbσ
    have hσ' : (x :: σ).Nodup := List.nodup_cons.mpr ⟨fun hxs => hx (hsub x hxs), hσ⟩
    have hsub' : ∀ i ∈ x :: σ, i ∈ x :: l := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp
      · exact List.mem_cons_of_mem _ (hsub i hi)
    have haσ' : a ∉ x :: σ := by
      intro h'
      rcases List.mem_cons.mp h' with rfl | h'
      · exact hx ha
      · exact haσ h'
    have hbσ' : b ∉ x :: σ := by
      intro h'
      rcases List.mem_cons.mp h' with rfl | h'
      · exact hx hb
      · exact hbσ h'
    exact hh (x :: σ) hσ' hsub' a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      hab haσ' hbσ'
  · intro x y l s hxy hgs
    obtain ⟨-, hh⟩ := hgs
    have h0 := hh [] List.nodup_nil (by intro i hi; cases hi) x (by simp) y (by simp) hxy
      (by simp) (by simp)
    exact TState.step_comm C x y s h0

theorem stepComm_adjacent_of_turns [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    {x y : ι} (hxy : x ≠ y) {pre g k₁ G k₂ G₂ H₁ H₂ b₁ b₂ : List α}
    {t : List (ι × List α × List α)}
    (e₁ : C.turnAt (pre ++ g) k₁ (G ++ flat ((y, k₂, G₂) :: t)) =
      pre ++ H₁ ++ flat ((y, k₂, G₂) :: t))
    (e₂ : C.turnAt (pre ++ g ++ k₁ ++ G) k₂ (G₂ ++ flat t) =
      (pre ++ g ++ k₁) ++ H₂ ++ flat t)
    (hb₁ : b₁ ∈ C.Root) (hk₁ : FracPower b₁ k₁)
    (hlen₁ : (C.τ + 1) * b₁.length ≤ k₁.length)
    (hb₂ : b₂ ∈ C.Root) (hk₂ : FracPower b₂ k₂)
    (hlen₂ : (C.τ + 1) * b₂.length ≤ k₂.length)
    (ht₁ : ∃ P₁ x₁ y₁ S₁ a₁ v₁,
      C.TurnWitness (pre ++ g) k₁ (G ++ k₂ ++ (G₂ ++ flat t)) P₁ x₁ y₁ S₁ a₁ v₁)
    (ht₂ : ∃ Q x₂ y₂ S₂ a₂ v₂,
      C.TurnWitness ((pre ++ g) ++ k₁ ++ G) k₂ (G₂ ++ flat t) Q x₂ y₂ S₂ a₂ v₂)
    (ht₁' : ∀ P₀ x' y' S₀, pre ++ H₁ = P₀ ++ x' → G₂ ++ flat t = y' ++ S₀ →
      C.MaxOcc P₀ (x' ++ k₂ ++ y') S₀ → ∃ c ∈ C.Root, ∃ v, C.IsCompl c (x' ++ k₂ ++ y') v)
    (ht₂' : ∀ P₀ x' y' S₀, pre ++ g = P₀ ++ x' → H₂ ++ flat t = y' ++ S₀ →
      C.MaxOcc P₀ (x' ++ k₁ ++ y') S₀ → ∃ c ∈ C.Root, ∃ v, C.IsCompl c (x' ++ k₁ ++ y') v) :
    StepComm C x y pre g ((x, k₁, G) :: (y, k₂, G₂) :: t) := by
  have hB₁ : C.turnAt (pre ++ g) k₁ (G ++ k₂ ++ (G₂ ++ flat t)) =
      (pre ++ H₁) ++ k₂ ++ (G₂ ++ flat t) := by
    have h := e₁
    simp only [flat, List.append_assoc] at h ⊢
    exact h
  have hB₂ : C.turnAt ((pre ++ g) ++ k₁ ++ G) k₂ (G₂ ++ flat t) =
      (pre ++ g) ++ k₁ ++ (H₂ ++ flat t) := by
    rw [e₂]
    simp [List.append_assoc]
  have hcomm := hC.turnAt_comm hb₁ hk₁ hlen₁ hb₂ hk₂ hlen₂ ht₁ ht₂ hB₁ hB₂ ht₁' ht₂'
  exact stepAux_comm_adjacent C hxy e₁ e₂ hcomm

end BurnsideOdd
