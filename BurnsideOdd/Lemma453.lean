import BurnsideOdd.CorrespondingRight

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.lemma_4_53 (hC : C.Axioms)
    {a₁ a₂ P₁ u₁'' X' v₁ S₁ Q X u'' v₂ S₂ Z₁ Z₂ : List α}
    (hA : P₁ ++ (u₁'' ++ X') ++ S₁ = Q ++ (X ++ u'') ++ S₂)
    (hmax₁ : C.MaxOcc P₁ (u₁'' ++ X') S₁) (hmax₂ : C.MaxOcc Q (X ++ u'') S₂)
    (ha₁ : a₁ ∈ C.Root) (ha₂ : a₂ ∈ C.Root)
    (hv₁ : C.IsCompl a₁ (u₁'' ++ X') v₁) (hv₂ : C.IsCompl a₂ (X ++ u'') v₂)
    (hB₁ : C.can (P₁ ++ v₁ ++ S₁) = Z₁ ++ u'' ++ S₂)
    (hB₂ : C.can (Q ++ v₂ ++ S₂) = P₁ ++ u₁'' ++ Z₂)
    (hlen₁ : (C.τ + 1) * a₁.length ≤ u₁''.length)
    (hlen₂ : (C.τ + 1) * a₂.length ≤ u''.length) :
    ∃ Qt Y, C.can (P₁ ++ v₁ ++ S₁) = Qt ++ (Y ++ u'') ++ S₂ ∧ C.MaxOcc Qt (Y ++ u'') S₂ ∧
      ∃ Y' St, C.can (Q ++ v₂ ++ S₂) = P₁ ++ (u₁'' ++ Y') ++ St ∧
        C.MaxOcc P₁ (u₁'' ++ Y') St ∧
        ∀ c₁ ct w₁c w₂c, c₁ ∈ C.Root → ct ∈ C.Root →
          C.IsCompl c₁ (u₁'' ++ Y') w₁c → C.IsCompl ct (Y ++ u'') w₂c →
          C.can (Qt ++ w₂c ++ S₂) = C.can (P₁ ++ w₁c ++ St) := by
  have hz₁ : FracPower a₁ (u₁'' ++ X') := by
    obtain ⟨w, hw, -⟩ := hv₁
    have hp : u₁'' ++ X' <+: (List.replicate C.n a₁).flatten := ⟨w, hw⟩
    exact ⟨C.n, hp.isInfix⟩
  have hz₂ : FracPower a₂ (X ++ u'') := by
    obtain ⟨w, hw, -⟩ := hv₂
    have hp : X ++ u'' <+: (List.replicate C.n a₂).flatten := ⟨w, hw⟩
    exact ⟨C.n, hp.isInfix⟩
  have hfr₂ : C.IsFrac u'' := isFrac_infix hmax₂.1 ⟨X, [], by simp⟩
  obtain ⟨P₀, x, w, S₀, hZ₁, hS₂, hM₂⟩ := C.exists_maxOcc hfr₂ Z₁ S₂
  have hw : w = [] := by
    have hmax₂' : C.MaxOcc Q (X ++ u'') (w ++ S₀) := by
      rw [← hS₂]
      exact hmax₂
    have hfr : C.IsFrac (u'' ++ w) :=
      isFrac_infix hM₂.1 ⟨x, [], by simp [List.append_assoc]⟩
    exact hC.no_right_extension hmax₂' ha₂ hz₂ hlen₂ hfr
  have hS₂' : S₂ = S₀ := by simp [hS₂, hw]
  rw [hw, List.append_nil, ← hS₂'] at hM₂
  have hB₁' : C.can (P₁ ++ v₁ ++ S₁) = P₀ ++ (x ++ u'') ++ S₂ := by
    rw [hB₁, hZ₁]
    simp [List.append_assoc]
  have hfr₁ : C.IsFrac u₁'' := isFrac_infix hmax₁.1 ⟨[], X', by simp⟩
  obtain ⟨P₀', x', w', S₀', hP₁, hZ₂, hM₁⟩ := C.exists_maxOcc hfr₁ P₁ Z₂
  have hx' : x' = [] := by
    have hmax₁' : C.MaxOcc (P₀' ++ x') (u₁'' ++ X') S₁ := by
      rw [← hP₁]
      exact hmax₁
    have hfr : C.IsFrac (x' ++ u₁'') := isFrac_infix hM₁.1 ⟨[], w', by simp⟩
    exact hC.no_left_extension hmax₁' ha₁ hz₁ hlen₁ hfr
  have hP₁' : P₁ = P₀' := by simp [hP₁, hx']
  rw [hx', List.nil_append, ← hP₁'] at hM₁
  have hB₂' : C.can (Q ++ v₂ ++ S₂) = P₁ ++ (u₁'' ++ w') ++ S₀' := by
    rw [hB₂, hZ₂]
    simp [List.append_assoc]
  refine ⟨P₀, x, hB₁', hM₂, w', S₀', hB₂', hM₁, ?_⟩
  intro c₁ ct w₁c w₂c hc₁ hct hw₁ hw₂
  have hc₁a : c₁ = a₁ := by
    have hXu : ([] : List α) ++ u₁'' <+: (List.replicate C.n a₁).flatten := by
      obtain ⟨ww, hww, -⟩ := hv₁
      exact ⟨X' ++ ww, by rw [← hww]; simp⟩
    have hYu : ([] : List α) ++ u₁'' <+: (List.replicate C.n c₁).flatten := by
      obtain ⟨ww, hww, -⟩ := hw₁
      exact ⟨w' ++ ww, by rw [← hww]; simp⟩
    have hrot := hC.rotate_eq_of_common ha₁ hc₁ hXu hYu hlen₁
    simpa using hrot
  rw [hc₁a] at hw₁
  exact hC.turns_commute_close hA hv₁ hv₂ hB₁' hB₂' hw₂ hw₁ ha₂ hct hlen₂

end RankCtx

end BurnsideOdd
