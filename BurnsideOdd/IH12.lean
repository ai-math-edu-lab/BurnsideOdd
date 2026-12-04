import BurnsideOdd.Induction

namespace BurnsideOdd

namespace Ind12

open Ind

variable {m n τ k : ℕ}

theorem freeMod_nil_of {Rel : ℕ → Set (Wd m)} {α j : ℕ} {D : Wd m}
    (h : FreeMod n Rel α j D) : FreeMod n Rel α j [] :=
  h.infix List.nil_infix

section Components

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

theorem can_mem_r (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (A : Wd m) : D.can A ∈ D.Can := by
  rw [h1, hext A]
  exact ⟨T.can k A, T.toTower.can_mem k le_rfl A, rfl⟩

theorem equiv_r (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B) (A : Wd m) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk (D.can A) ∈ relN (setData T D).Rel (k + 1) :=
  (h8 A (D.can A)).mpr (h6 _ (can_mem_r T D hext h1 A)).symm

theorem tri_of_common_prefix (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B) {A₁ Q D₁ D₃ : Wd m}
    (hD₁ : FreeMod n (setData T D).Rel τ (k + 1) D₁)
    (hD₃ : FreeMod n (setData T D).Rel τ (k + 1) D₃)
    (hA : A₁ = Q ++ D₁) (hC : D.can A₁ = Q ++ D₃) :
    CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ := by
  refine ⟨hD₁, freeMod_nil_of hD₁, hD₃, ?_⟩
  have e := equiv_r T D hext h1 h6 h8 A₁
  rw [hC, hA] at e
  have hN : (relN (setData T D).Rel (k + 1)).Normal := by
    unfold relN
    infer_instance
  have e2 : FreeGroup.mk D₁ * FreeGroup.mk ([] : Wd m) * (FreeGroup.mk D₃)⁻¹ =
      FreeGroup.mk D₁ * ((FreeGroup.mk (Q ++ D₁))⁻¹ * FreeGroup.mk (Q ++ D₃))⁻¹ *
        (FreeGroup.mk D₁)⁻¹ := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.one_eq_mk]
    group
  rw [e2]
  exact hN.conj_mem _ (inv_mem e) _

theorem prefix_side (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (hBase : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (hMid : ∀ A B, A ∈ D.Can → B ∈ D.Can →
      (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B)
    (A A₁ : Wd m) (hA : A ∈ D.Can) (hpre : A₁ <+: A) :
    ∃ P D₁ : Wd m, A₁ = P ++ D₁ ∧ P <+: D.can A₁ ∧
      FreeMod n (setData T D).Rel τ (k + 1) D₁ := by
  obtain ⟨A₂, rfl⟩ := hpre
  have hB : D.can (FreeGroup.invRev A₂) ∈ D.Can := can_mem_r T D hext h1 _
  have hH := hMid _ _ hA hB
  unfold Dec10.Holds at hH
  obtain ⟨htri, hAd, hBd, -, hcd⟩ := hH
  generalize D.dec (A₁ ++ A₂) (D.can (FreeGroup.invRev A₂)) = d at htri hAd hBd hcd
  generalize hBdef : D.can (FreeGroup.invRev A₂) = B at hB hBd hcd
  have e1 : (FreeGroup.mk (FreeGroup.invRev A₂))⁻¹ * FreeGroup.mk B ∈
      relN (setData T D).Rel (k + 1) := by
    rw [h8, h6 B hB, hBdef]
  have hcan : D.can (A₁ ++ A₂ ++ B) = D.can A₁ := by
    rw [← h8]
    have e2 : (FreeGroup.mk (A₁ ++ A₂ ++ B))⁻¹ * FreeGroup.mk A₁ =
        ((FreeGroup.mk (FreeGroup.invRev A₂))⁻¹ * FreeGroup.mk B)⁻¹ := by
      rw [← FreeGroup.inv_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      group
    rw [e2]
    exact inv_mem e1
  rw [hcan] at hcd
  have s1 : A₂ <:+ A₁ ++ A₂ := List.suffix_append A₁ A₂
  have s2 : d.X <:+ A₁ ++ A₂ := by
    rw [hAd]
    exact List.suffix_append _ _
  have hX : d.X.length ≤ A₂.length := by
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    obtain ⟨Y, hY⟩ := List.suffix_of_suffix_length_le s1 s2 hlt.le
    have hYne : Y ≠ [] := by
      intro h
      rw [h, List.nil_append] at hY
      rw [← hY] at hlt
      exact lt_irrefl _ hlt
    have hBW : B = FreeGroup.invRev A₂ ++ (FreeGroup.invRev Y ++ d.D₂ ++ d.B') := by
      rw [hBd, ← hY, FreeGroup.invRev_append]
      simp only [List.append_assoc]
    have hWin : FreeGroup.invRev Y ++ d.D₂ ++ d.B' <:+: B :=
      ⟨FreeGroup.invRev A₂, [], by rw [hBW, List.append_nil]⟩
    have hWne : FreeGroup.invRev Y ++ d.D₂ ++ d.B' ≠ [] := by
      intro h
      simp only [List.append_eq_nil_iff] at h
      have hl := congrArg List.length h.1.1
      rw [FreeGroup.invRev_length, List.length_nil] at hl
      exact hYne (List.eq_nil_of_length_eq_zero hl)
    apply hBase B _ hB hWin hWne
    have e3 : FreeGroup.mk (FreeGroup.invRev Y ++ d.D₂ ++ d.B') =
        (FreeGroup.mk (FreeGroup.invRev A₂))⁻¹ * FreeGroup.mk B := by
      rw [hBW, ← FreeGroup.mul_mk (L₁ := FreeGroup.invRev A₂), inv_mul_cancel_left]
    rw [e3]
    exact e1
  obtain ⟨A₂₀, hA₂₀⟩ := List.suffix_of_suffix_length_le s2 s1 hX
  have hcut : A₁ ++ A₂₀ = d.A' ++ d.D₁ := by
    have h := hAd
    rw [← hA₂₀, ← List.append_assoc] at h
    exact List.append_cancel_right h
  have p1 : d.A' <+: A₁ ++ A₂₀ := by
    rw [hcut]
    exact List.prefix_append _ _
  have pC : d.A' <+: D.can A₁ := ⟨d.D₃ ++ d.B', by rw [hcd, List.append_assoc]⟩
  by_cases hlen : d.A'.length ≤ A₁.length
  · obtain ⟨T₁, hT₁⟩ := List.prefix_of_prefix_length_le p1 (List.prefix_append A₁ A₂₀) hlen
    refine ⟨d.A', T₁, hT₁.symm, pC, ?_⟩
    have hp : T₁ <+: d.D₁ := by
      refine ⟨A₂₀, ?_⟩
      apply List.append_cancel_left (as := d.A')
      rw [← List.append_assoc, hT₁, hcut]
    exact htri.1.infix hp.isInfix
  · replace hlen := Nat.lt_of_not_le hlen
    have hpA : A₁ <+: d.A' :=
      List.prefix_of_prefix_length_le (List.prefix_append A₁ A₂₀) p1 hlen.le
    exact ⟨A₁, [], (List.append_nil A₁).symm, hpA.trans pC, freeMod_nil_of htri.1⟩

end Components

def TailFree (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop :=
  ∀ A A₁ : Wd m, A ∈ D.Can → A₁ <+: A →
    ∃ P D₃ : Wd m, P <+: A₁ ∧ D.can A₁ = P ++ D₃ ∧ FreeMod n (setData T D).Rel τ (k + 1) D₃

theorem ih12_of_others (T : TowerFull m n τ 0 (k : ℕ∞)) (_hspec : T.toTower.RelSpecUpTo k)
    (D : RankData m) (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (hBase : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (hMid : ∀ A B, A ∈ D.Can → B ∈ D.Can →
      (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B)
    (htail : TailFree T D) :
    ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
      ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
        A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃ := by
  intro A A₁ hA hpre
  obtain ⟨P₁, T₁, hA₁, hP₁, hT₁⟩ := prefix_side T D hext h1 h6 h8 hBase hMid A A₁ hA hpre
  obtain ⟨P₂, T₃, hP₂, hC, hT₃⟩ := htail A A₁ hA hpre
  have q1 : P₁ <+: A₁ := ⟨T₁, hA₁.symm⟩
  by_cases hl : P₁.length ≤ P₂.length
  · obtain ⟨S, hS⟩ := List.prefix_of_prefix_length_le q1 hP₂ hl
    obtain ⟨U, hU⟩ := hP₂
    have hTU : T₁ = S ++ U := by
      apply List.append_cancel_left (as := P₁)
      rw [← hA₁, ← List.append_assoc, hS, hU]
    have fU : FreeMod n (setData T D).Rel τ (k + 1) U := by
      rw [hTU] at hT₁
      exact hT₁.infix (List.suffix_append S U).isInfix
    exact ⟨P₂, U, T₃, tri_of_common_prefix T D hext h1 h6 h8 fU hT₃ hU.symm hC, hU.symm, hC⟩
  · replace hl := Nat.lt_of_not_le hl
    obtain ⟨S, hS⟩ := List.prefix_of_prefix_length_le hP₂ q1 hl.le
    obtain ⟨V, hV⟩ := hP₁
    have hTV : T₃ = S ++ V := by
      apply List.append_cancel_left (as := P₂)
      rw [← hC, ← hV, ← hS, List.append_assoc]
    have fV : FreeMod n (setData T D).Rel τ (k + 1) V := by
      rw [hTV] at hT₃
      exact hT₃.infix (List.suffix_append S V).isInfix
    exact ⟨P₁, T₁, V, tri_of_common_prefix T D hext h1 h6 h8 hT₁ fV hA₁ hV.symm, hA₁, hV.symm⟩

end Ind12

end BurnsideOdd
