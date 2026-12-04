import BurnsideOdd.InverseTurn

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.rotate_eq_of_common (hC : C.Axioms) {a c X Y u'' : List α} {K M : ℕ}
    (ha : a ∈ C.Root) (hc : c ∈ C.Root)
    (hXu : X ++ u'' <+: (List.replicate K a).flatten)
    (hYu : Y ++ u'' <+: (List.replicate M c).flatten)
    (hlen : (C.τ + 1) * a.length ≤ u''.length) :
    c.rotate Y.length = a.rotate X.length := by
  have hapos := (hC.root_primitive a ha).length_pos
  have hcpos := (hC.root_primitive c hc).length_pos
  have letters : ∀ {b Z : List α} {N : ℕ}, Z ++ u'' <+: (List.replicate N b).flatten →
      ∀ i, i < u''.length → u''[i]? = pw b (Z.length + i) := by
    intro b Z N hZ i hi
    have hj : Z.length + i < (Z ++ u'').length := by
      rw [List.length_append]
      omega
    have hle : Z.length ≤ Z.length + i := by omega
    rw [pw_eq_of_prefix hZ hj, ← List.getElem?_eq_getElem hj, List.getElem?_append_right hle,
      Nat.add_sub_cancel_left]
  have hA := letters hXu
  have hCc := letters hYu
  have i1 : u'' <:+: X ++ u'' := ⟨X, [], by simp⟩
  have i2 : u'' <:+: Y ++ u'' := ⟨Y, [], by simp⟩
  have hfa : FracPower a u'' := ⟨K, i1.trans hXu.isInfix⟩
  have hfc : FracPower c u'' := ⟨M, i2.trans hYu.isInfix⟩
  have hcl : c.length = a.length := hC.root_length_eq ha hc hfa hfc hlen
  have hau : a.length ≤ u''.length := by
    have h3 : a.length ≤ (C.τ + 1) * a.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i a.length with hi | hi
  · have hiu : i < u''.length := by omega
    have h1 : i < (c.rotate Y.length).length := by
      rw [List.length_rotate, hcl]
      exact hi
    have h2 : i < (a.rotate X.length).length := by
      rw [List.length_rotate]
      exact hi
    rw [← pw_of_lt h1, ← pw_of_lt h2, pw_rotate hcpos, pw_rotate hapos, ← hA i hiu,
      ← hCc i hiu]
  · have h1 : (c.rotate Y.length).length ≤ i := by
      rw [List.length_rotate, hcl]
      exact hi
    have h2 : (a.rotate X.length).length ≤ i := by
      rw [List.length_rotate]
      exact hi
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem Axioms.turns_commute_general (hC : C.Axioms)
    {a₁ a₂ ct P₁ u₁ v₁ S₁ Q X u'' v₂ S₂ Qt Y w₂c u₁'' Y' St w₁c : List α}
    (hA : P₁ ++ u₁ ++ S₁ = Q ++ (X ++ u'') ++ S₂)
    (hv₁ : C.IsCompl a₁ u₁ v₁) (hv₂ : C.IsCompl a₂ (X ++ u'') v₂)
    (hB₁ : C.can (P₁ ++ v₁ ++ S₁) = Qt ++ (Y ++ u'') ++ S₂)
    (hB₂ : C.can (Q ++ v₂ ++ S₂) = P₁ ++ (u₁'' ++ Y') ++ St)
    (hw₂ : C.IsCompl ct (Y ++ u'') w₂c)
    (hphase : ct.rotate Y.length = a₂.rotate X.length)
    (hw₁ : C.IsCompl a₁ (u₁'' ++ Y') w₁c)
    (ha₂ : 0 < a₂.length) (hct : 0 < ct.length) :
    C.can (Qt ++ w₂c ++ S₂) = C.can (P₁ ++ w₁c ++ St) := by
  have hXp : X <+: (List.replicate C.n a₂).flatten := by
    obtain ⟨w, hw, -⟩ := hv₂
    exact ⟨u'' ++ w, by rw [← hw, List.append_assoc]⟩
  have hYp : Y <+: (List.replicate C.n ct).flatten := by
    obtain ⟨w, hw, -⟩ := hw₂
    exact ⟨u'' ++ w, by rw [← hw, List.append_assoc]⟩
  have hXw := append_rotate_pow ha₂ hXp C.n
  have hYw := append_rotate_pow hct hYp C.n
  rw [hphase] at hYw
  have E1 := congrArg C.cls hXw
  have E2 := congrArg C.cls hYw
  have E3 := congrArg C.cls hA
  have E4 := congrArg C.cls hB₁
  have E5 := congrArg C.cls hB₂
  rw [hC.can_cls] at E4 E5
  have Fv₁ := hC.cls_compl hv₁
  have Fv₂ := hC.cls_compl hv₂
  have Fw₂ := hC.cls_compl hw₂
  have Fw₁ := hC.cls_compl hw₁
  simp only [hC.cls_append] at E1 E2 E3 E4 E5 Fv₂ Fw₂ Fw₁
  have hA₂ := eq_mul_inv_of_mul_eq E1.symm
  have hCt := eq_mul_inv_of_mul_eq E2.symm
  have hS₁ := eq_inv_mul_of_mul_eq E3
  have h4a := eq_mul_inv_of_mul_eq E4.symm
  have hQt := eq_mul_inv_of_mul_eq h4a
  have hSt := eq_inv_mul_of_mul_eq E5.symm
  apply hC.can_eq_of_cls
  simp only [hC.cls_append]
  rw [Fw₂, Fw₁, hQt, hSt, Fv₁, Fv₂, hS₁, hCt, hA₂]
  group

theorem Axioms.turns_commute_close (hC : C.Axioms)
    {a₁ a₂ ct P₁ u₁ v₁ S₁ Q X u'' v₂ S₂ Qt Y w₂c u₁'' Y' St w₁c : List α}
    (hA : P₁ ++ u₁ ++ S₁ = Q ++ (X ++ u'') ++ S₂)
    (hv₁ : C.IsCompl a₁ u₁ v₁) (hv₂ : C.IsCompl a₂ (X ++ u'') v₂)
    (hB₁ : C.can (P₁ ++ v₁ ++ S₁) = Qt ++ (Y ++ u'') ++ S₂)
    (hB₂ : C.can (Q ++ v₂ ++ S₂) = P₁ ++ (u₁'' ++ Y') ++ St)
    (hw₂ : C.IsCompl ct (Y ++ u'') w₂c) (hw₁ : C.IsCompl a₁ (u₁'' ++ Y') w₁c)
    (ha₂ : a₂ ∈ C.Root) (hct : ct ∈ C.Root)
    (hlen : (C.τ + 1) * a₂.length ≤ u''.length) :
    C.can (Qt ++ w₂c ++ S₂) = C.can (P₁ ++ w₁c ++ St) := by
  have hXu : X ++ u'' <+: (List.replicate C.n a₂).flatten := by
    obtain ⟨w, hw, -⟩ := hv₂
    exact ⟨w, hw⟩
  have hYu : Y ++ u'' <+: (List.replicate C.n ct).flatten := by
    obtain ⟨w, hw, -⟩ := hw₂
    exact ⟨w, hw⟩
  have hphase := hC.rotate_eq_of_common ha₂ hct hXu hYu hlen
  exact hC.turns_commute_general hA hv₁ hv₂ hB₁ hB₂ hw₂ hphase hw₁
    (hC.root_primitive a₂ ha₂).length_pos (hC.root_primitive ct hct).length_pos

end RankCtx

end BurnsideOdd
