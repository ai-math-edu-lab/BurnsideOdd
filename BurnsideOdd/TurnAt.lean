import BurnsideOdd.Stability

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

def TurnWitness (C : RankCtx α) (P k S P' x y S' c v : List α) : Prop :=
  P = P' ++ x ∧ S = y ++ S' ∧ C.MaxOcc P' (x ++ k ++ y) S' ∧ c ∈ C.Root ∧
    C.IsCompl c (x ++ k ++ y) v

open Classical in
noncomputable def turnAt (C : RankCtx α) (P k S : List α) : List α :=
  if h : ∃ r P' x y S' c v, C.TurnWitness P k S P' x y S' c v ∧
      r = C.can (P' ++ v ++ S') then h.choose else P ++ k ++ S

theorem Axioms.turnAt_eq (hC : C.Axioms) {P k S P' x y S' c v b : List α}
    (hw : C.TurnWitness P k S P' x y S' c v) (hb : b ∈ C.Root) (hkb : FracPower b k)
    (hlen : (C.τ + 1) * b.length ≤ k.length) :
    C.turnAt P k S = C.can (P' ++ v ++ S') := by
  have hex : ∃ r P' x y S' c v, C.TurnWitness P k S P' x y S' c v ∧
      r = C.can (P' ++ v ++ S') := ⟨_, P', x, y, S', c, v, hw, rfl⟩
  unfold turnAt
  rw [dif_pos hex]
  obtain ⟨P₂, x₂, y₂, S₂, c₂, v₂, hw₂, hr⟩ := hex.choose_spec
  rw [hr]
  obtain ⟨hP, hS, hM, hc, hv⟩ := hw
  obtain ⟨hP₂, hS₂, hM₂, hc₂, hv₂⟩ := hw₂
  obtain ⟨hx, hy⟩ :=
    hC.maxOcc_unique hM hM₂ (hP.symm.trans hP₂) (hS.symm.trans hS₂) hb hkb hlen
  rw [← hx] at hP₂
  rw [← hy] at hS₂
  rw [← hx, ← hy] at hv₂
  have hPP : P' = P₂ := List.append_cancel_right (hP.symm.trans hP₂)
  have hSS : S' = S₂ := List.append_cancel_left (hS.symm.trans hS₂)
  obtain ⟨w, hwe, hve⟩ := hv
  obtain ⟨w₂, hwe₂, hve₂⟩ := hv₂
  have hkc : FracPower c k := ⟨C.n, ⟨x, y ++ w, by rw [← hwe]; simp [List.append_assoc]⟩⟩
  have hcl : c.length = b.length := hC.root_length_eq hb hc hkb hkc hlen
  have hXu : ([] : List α) ++ (x ++ k ++ y) <+: (List.replicate C.n c).flatten :=
    ⟨w, by simpa using hwe⟩
  have hYu : ([] : List α) ++ (x ++ k ++ y) <+: (List.replicate C.n c₂).flatten :=
    ⟨w₂, by simpa using hwe₂⟩
  have hlen' : (C.τ + 1) * c.length ≤ (x ++ k ++ y).length := by
    rw [hcl]
    simp only [List.length_append]
    omega
  have hrot := hC.rotate_eq_of_common hc hc₂ hXu hYu hlen'
  have hcc : c₂ = c := by simpa using hrot
  rw [hcc] at hwe₂
  have hww : w₂ = w := List.append_cancel_left (hwe₂.trans hwe.symm)
  rw [← hPP, ← hSS, hve, hve₂, hww]

theorem Axioms.turnAt_of_maxOcc (hC : C.Axioms) {k P₀ x y S₀ c v b : List α}
    (hb : b ∈ C.Root) (hkb : FracPower b k) (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hM : C.MaxOcc P₀ (x ++ k ++ y) S₀) (hc : c ∈ C.Root)
    (hv : C.IsCompl c (x ++ k ++ y) v) :
    C.turnAt (P₀ ++ x) k (y ++ S₀) = C.can (P₀ ++ v ++ S₀) :=
  hC.turnAt_eq ⟨rfl, rfl, hM, hc, hv⟩ hb hkb hlen

theorem Axioms.turnAt_comm (hC : C.Axioms) {P k₁ G k₂ S W₁ W₂ b₁ b₂ : List α}
    (hb₁ : b₁ ∈ C.Root) (hk₁ : FracPower b₁ k₁)
    (hlen₁ : (C.τ + 1) * b₁.length ≤ k₁.length)
    (hb₂ : b₂ ∈ C.Root) (hk₂ : FracPower b₂ k₂)
    (hlen₂ : (C.τ + 1) * b₂.length ≤ k₂.length)
    (ht₁ : ∃ P₁ x₁ y₁ S₁ a₁ v₁, C.TurnWitness P k₁ (G ++ k₂ ++ S) P₁ x₁ y₁ S₁ a₁ v₁)
    (ht₂ : ∃ Q x₂ y₂ S₂ a₂ v₂, C.TurnWitness (P ++ k₁ ++ G) k₂ S Q x₂ y₂ S₂ a₂ v₂)
    (hB₁ : C.turnAt P k₁ (G ++ k₂ ++ S) = W₁ ++ k₂ ++ S)
    (hB₂ : C.turnAt (P ++ k₁ ++ G) k₂ S = P ++ k₁ ++ W₂)
    (ht₁' : ∀ P₀ x y S₀, W₁ = P₀ ++ x → S = y ++ S₀ → C.MaxOcc P₀ (x ++ k₂ ++ y) S₀ →
      ∃ c ∈ C.Root, ∃ v, C.IsCompl c (x ++ k₂ ++ y) v)
    (ht₂' : ∀ P₀ x y S₀, P = P₀ ++ x → W₂ = y ++ S₀ → C.MaxOcc P₀ (x ++ k₁ ++ y) S₀ →
      ∃ c ∈ C.Root, ∃ v, C.IsCompl c (x ++ k₁ ++ y) v) :
    C.turnAt W₁ k₂ S = C.turnAt P k₁ W₂ := by
  obtain ⟨P₁, x₁, y₁, S₁, a₁, v₁, hw₁⟩ := ht₁
  obtain ⟨Q, x₂, y₂, S₂, a₂, v₂, hw₂⟩ := ht₂
  have e₁ := hC.turnAt_eq hw₁ hb₁ hk₁ hlen₁
  have e₂ := hC.turnAt_eq hw₂ hb₂ hk₂ hlen₂
  obtain ⟨hP, hS₁eq, hmax₁, ha₁, hv₁⟩ := hw₁
  obtain ⟨hQ, hS₂eq, hmax₂, ha₂, hv₂⟩ := hw₂
  have hA : P₁ ++ ((x₁ ++ k₁) ++ y₁) ++ S₁ = Q ++ (x₂ ++ (k₂ ++ y₂)) ++ S₂ := by
    have eA₁ : P₁ ++ ((x₁ ++ k₁) ++ y₁) ++ S₁ = P ++ k₁ ++ (G ++ k₂ ++ S) := by
      rw [hP, hS₁eq]
      simp [List.append_assoc]
    have eA₂ : Q ++ (x₂ ++ (k₂ ++ y₂)) ++ S₂ = P ++ k₁ ++ (G ++ k₂ ++ S) := by
      calc Q ++ (x₂ ++ (k₂ ++ y₂)) ++ S₂ = (Q ++ x₂) ++ k₂ ++ (y₂ ++ S₂) := by
            simp [List.append_assoc]
        _ = (P ++ k₁ ++ G) ++ k₂ ++ S := by rw [← hQ, ← hS₂eq]
        _ = P ++ k₁ ++ (G ++ k₂ ++ S) := by simp [List.append_assoc]
    rw [eA₁, eA₂]
  have hmax₂' : C.MaxOcc Q (x₂ ++ (k₂ ++ y₂)) S₂ := by
    rw [← List.append_assoc]
    exact hmax₂
  have hv₂' : C.IsCompl a₂ (x₂ ++ (k₂ ++ y₂)) v₂ := by
    rw [← List.append_assoc]
    exact hv₂
  have hB₁L : C.can (P₁ ++ v₁ ++ S₁) = W₁ ++ (k₂ ++ y₂) ++ S₂ := by
    rw [← e₁, hB₁, hS₂eq]
    simp [List.append_assoc]
  have hB₂L : C.can (Q ++ v₂ ++ S₂) = P₁ ++ (x₁ ++ k₁) ++ W₂ := by
    rw [← e₂, hB₂, hP]
    simp [List.append_assoc]
  have hla₁ : a₁.length = b₁.length := by
    obtain ⟨w, hw, -⟩ := hv₁
    have hk : FracPower a₁ k₁ :=
      ⟨C.n, ⟨x₁, y₁ ++ w, by rw [← hw]; simp [List.append_assoc]⟩⟩
    exact hC.root_length_eq hb₁ ha₁ hk₁ hk hlen₁
  have hla₂ : a₂.length = b₂.length := by
    obtain ⟨w, hw, -⟩ := hv₂
    have hk : FracPower a₂ k₂ :=
      ⟨C.n, ⟨x₂, y₂ ++ w, by rw [← hw]; simp [List.append_assoc]⟩⟩
    exact hC.root_length_eq hb₂ ha₂ hk₂ hk hlen₂
  have hl₁ : (C.τ + 1) * a₁.length ≤ (x₁ ++ k₁).length := by
    rw [hla₁, List.length_append]
    omega
  have hl₂ : (C.τ + 1) * a₂.length ≤ (k₂ ++ y₂).length := by
    rw [hla₂, List.length_append]
    omega
  obtain ⟨Qt, Y, hE₁, hM₂, Y', St, hE₂, hM₁, hall⟩ :=
    hC.lemma_4_53 hA hmax₁ hmax₂' ha₁ ha₂ hv₁ hv₂' hB₁L hB₂L hl₁ hl₂
  have hW₁ : W₁ = Qt ++ Y := by
    have h0 := hB₁
    rw [e₁, hE₁, hS₂eq] at h0
    have h : W₁ ++ (k₂ ++ (y₂ ++ S₂)) = (Qt ++ Y) ++ (k₂ ++ (y₂ ++ S₂)) := by
      simpa [List.append_assoc] using h0.symm
    exact List.append_cancel_right h
  have hW₂ : W₂ = Y' ++ St := by
    have h0 := hB₂
    rw [e₂, hE₂, hP] at h0
    have h : (P₁ ++ x₁ ++ k₁) ++ W₂ = (P₁ ++ x₁ ++ k₁) ++ (Y' ++ St) := by
      simpa [List.append_assoc] using h0.symm
    exact List.append_cancel_left h
  have hM₂' : C.MaxOcc Qt (Y ++ k₂ ++ y₂) S₂ := by
    rw [List.append_assoc]
    exact hM₂
  obtain ⟨ct, hct, w₂, hw₂⟩ := ht₁' Qt Y y₂ S₂ hW₁ hS₂eq hM₂'
  obtain ⟨c₁, hc₁, w₁, hw₁⟩ := ht₂' P₁ x₁ Y' St hP hW₂ hM₁
  have t₁ := hC.turnAt_of_maxOcc hb₂ hk₂ hlen₂ hM₂' hct hw₂
  have t₂ := hC.turnAt_of_maxOcc hb₁ hk₁ hlen₁ hM₁ hc₁ hw₁
  have hw₂' : C.IsCompl ct (Y ++ (k₂ ++ y₂)) w₂ := by
    rw [← List.append_assoc]
    exact hw₂
  rw [hW₁, hS₂eq, t₁, hP, hW₂, t₂]
  exact hall c₁ ct w₁ w₂ hc₁ hct hw₁ hw₂'

end RankCtx

end BurnsideOdd
