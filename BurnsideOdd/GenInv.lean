import BurnsideOdd.AfterTurn

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.exists_compl (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root)
    (hw : FracPower c w) (hlen : w.length ≤ C.n * c.length) :
    ∃ c' ∈ C.Root, c'.length = c.length ∧ ∃ v, C.IsCompl c' w v := by
  have hcl := (hC.root_primitive c hc).length_pos
  obtain ⟨ρ, hρ⟩ := hw.letters
  have hl' : (c.rotate ρ).length = c.length := List.length_rotate _ _
  have hpre : w <+: (List.replicate w.length (c.rotate ρ)).flatten :=
    prefix_pow_of_letters (by rw [hl']; exact hcl)
      (fun i hi => by rw [hρ i hi, pw_rotate hcl])
  have hp1 : (List.replicate C.n (c.rotate ρ)).flatten <+:
      (List.replicate (C.n + w.length) (c.rotate ρ)).flatten := by
    rw [flatten_replicate_add]
    exact List.prefix_append _ _
  have hp2 : w <+: (List.replicate (C.n + w.length) (c.rotate ρ)).flatten := by
    have h3 : (List.replicate w.length (c.rotate ρ)).flatten <+:
        (List.replicate (w.length + C.n) (c.rotate ρ)).flatten := by
      rw [flatten_replicate_add]
      exact List.prefix_append _ _
    rw [Nat.add_comm C.n w.length]
    exact hpre.trans h3
  have hlen' : w.length ≤ (List.replicate C.n (c.rotate ρ)).flatten.length := by
    rw [length_flatten_replicate, hl']
    exact hlen
  obtain ⟨rest, hrest⟩ := List.prefix_of_prefix_length_le hp2 hp1 hlen'
  exact ⟨c.rotate ρ, hC.root_rotate c hc ρ, hl', winv C.inv rest, rest, hrest, rfl⟩

def CoreG (C : RankCtx α) (P k S x y : List α) (c : ℕ) : Prop :=
  ∃ P₁ S₁ a v, P = P₁ ++ x ∧ S = y ++ S₁ ∧ C.MaxOcc P₁ (x ++ k ++ y) S₁ ∧ a ∈ C.Root ∧
    C.IsCompl a (x ++ k ++ y) v ∧ (C.τ + 1) * a.length ≤ k.length ∧
    (x ++ k ++ y).length + c * (C.S * a.length + (C.τ + 1) * a.length) +
      (2 * (C.S * a.length) + (C.τ + 2) * a.length) ≤ C.n * a.length

theorem IsCompl.fracPower {a u v : List α} (h : C.IsCompl a u v) : FracPower a u := by
  obtain ⟨w, hw, -⟩ := h
  have hp : u <+: (List.replicate C.n a).flatten := ⟨w, hw⟩
  exact ⟨C.n, hp.isInfix⟩

theorem fracPower_core {a x k y : List α} (h : FracPower a (x ++ k ++ y)) : FracPower a k := by
  obtain ⟨n, hn⟩ := h
  have i1 : k <:+: x ++ k ++ y := ⟨x, y, rfl⟩
  exact ⟨n, i1.trans hn⟩

theorem Axioms.coreG_grow (hC : C.Axioms) {k x y P' S' x' y' P₁' S₁' a v : List α} {c : ℕ}
    (ha : a ∈ C.Root) (hv : C.IsCompl a (x ++ k ++ y) v)
    (hk : (C.τ + 1) * a.length ≤ k.length)
    (hbud : (x ++ k ++ y).length + (c + 1) * (C.S * a.length + (C.τ + 1) * a.length) +
      (2 * (C.S * a.length) + (C.τ + 2) * a.length) ≤ C.n * a.length)
    (hP' : P' = P₁' ++ x') (hS' : S' = y' ++ S₁') (hM : C.MaxOcc P₁' (x' ++ k ++ y') S₁')
    (hgrow : (x' ++ k ++ y').length <
      (x ++ k ++ y).length + (C.S * a.length + (C.τ + 1) * a.length)) :
    C.CoreG P' k S' x' y' c := by
  have hfa := IsCompl.fracPower hv
  obtain ⟨c', hc', hcf⟩ := hM.1
  have hcl : c'.length = a.length :=
    hC.root_length_eq ha hc' (fracPower_core hfa) (fracPower_core hcf) hk
  have e : (c + 1) * (C.S * a.length + (C.τ + 1) * a.length) =
      c * (C.S * a.length + (C.τ + 1) * a.length) +
        (C.S * a.length + (C.τ + 1) * a.length) := by ring
  have hle : (x' ++ k ++ y').length ≤ C.n * c'.length := by
    rw [hcl]
    omega
  obtain ⟨c'', hc'', hl'', v'', hv''⟩ := hC.exists_compl hc' hcf hle
  refine ⟨P₁', S₁', c'', v'', hP', hS', hM, hc'', hv'', ?_, ?_⟩
  · rw [hl'', hcl]
    exact hk
  · rw [hl'', hcl]
    omega

theorem Sep.mono {G G' : List α} (h : C.Sep G) (hGG : G <:+: G') : C.Sep G' := by
  obtain ⟨w, b, hb, hw, hwG, hlen⟩ := h
  exact ⟨w, b, hb, hw, hwG.trans hGG, hlen⟩

theorem CoreG.mono {P k S x y : List α} {c c' : ℕ} (h : C.CoreG P k S x y c) (hc : c' ≤ c) :
    C.CoreG P k S x y c' := by
  obtain ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, hbud⟩ := h
  have h1 : c' * (C.S * a.length + (C.τ + 1) * a.length) ≤
      c * (C.S * a.length + (C.τ + 1) * a.length) :=
    Nat.mul_le_mul_right _ hc
  exact ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, by omega⟩

theorem Axioms.coreG_ne_nil (hC : C.Axioms) {P k S x y : List α} {c : ℕ}
    (h : C.CoreG P k S x y c) : k ≠ [] := by
  obtain ⟨P₁, S₁, a, v, -, -, -, ha, -, hk, -⟩ := h
  have hal := (hC.root_primitive a ha).length_pos
  intro h0
  rw [h0, List.length_nil] at hk
  have h2 : a.length ≤ (C.τ + 1) * a.length := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem CoreG.change_right {P k x y N X X' : List α} {c : ℕ}
    (h : C.CoreG P k (y ++ N ++ X) x y c) (hN : N ≠ []) : C.CoreG P k (y ++ N ++ X') x y c := by
  obtain ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, hbud⟩ := h
  have hS₁ : S₁ = N ++ X := by
    have h3 : y ++ (N ++ X) = y ++ S₁ := by
      rw [← hS]
      simp [List.append_assoc]
    exact (List.append_cancel_left h3).symm
  rw [hS₁] at hM
  exact ⟨P₁, N ++ X', a, v, hP, by simp [List.append_assoc], hM.change_right hN, ha, hv, hk,
    hbud⟩

theorem Axioms.coreG_turnable (hC : C.Axioms) {P k S x y : List α} {c : ℕ}
    (h : C.CoreG P k S x y c) :
    ∀ P₀ x' y' S₀, P = P₀ ++ x' → S = y' ++ S₀ → C.MaxOcc P₀ (x' ++ k ++ y') S₀ →
      ∃ c ∈ C.Root, ∃ v, C.IsCompl c (x' ++ k ++ y') v := by
  obtain ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, -⟩ := h
  intro P₀ x' y' S₀ hP' hS' hM'
  obtain ⟨hx, hy⟩ := hC.maxOcc_unique hM hM' (hP.symm.trans hP') (hS.symm.trans hS') ha
    (fracPower_core (IsCompl.fracPower hv)) hk
  refine ⟨a, ha, v, ?_⟩
  rw [← hx, ← hy]
  exact hv

theorem Axioms.coreG_blocking (hC : C.Axioms) {P k S x y : List α} {c : ℕ}
    (h : C.CoreG P k S x y c) :
    ∃ a ∈ C.Root, ∃ kb, k = (List.replicate C.τ a).flatten ++ kb := by
  obtain ⟨P₁, S₁, a, v, -, -, -, ha, hv, hk, -⟩ := h
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨ρ, hρ⟩ := (fracPower_core (IsCompl.fracPower hv)).letters
  have hl' : (a.rotate ρ).length = a.length := List.length_rotate _ _
  have hpre : k <+: (List.replicate k.length (a.rotate ρ)).flatten :=
    prefix_pow_of_letters (by rw [hl']; exact hal)
      (fun i hi => by rw [hρ i hi, pw_rotate hal])
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have h2 : C.τ * 1 ≤ C.τ * a.length := Nat.mul_le_mul_left _ hal
  have hτk : C.τ ≤ k.length := by omega
  have hp1 : (List.replicate C.τ (a.rotate ρ)).flatten <+:
      (List.replicate k.length (a.rotate ρ)).flatten := by
    obtain ⟨d, hd⟩ : ∃ d, k.length = C.τ + d := ⟨k.length - C.τ, by omega⟩
    rw [hd, flatten_replicate_add]
    exact List.prefix_append _ _
  have hlen : (List.replicate C.τ (a.rotate ρ)).flatten.length ≤ k.length := by
    rw [length_flatten_replicate, hl']
    omega
  obtain ⟨kb, hkb⟩ := List.prefix_of_prefix_length_le hp1 hpre hlen
  exact ⟨a.rotate ρ, hC.root_rotate a ha ρ, kb, hkb.symm⟩

end RankCtx

theorem sep_budget (cl cr : Bool) {T A B lch lcj lv : ℕ} (hB : B ≤ T + 2 * A)
    (hch : lch < T + A) (hch0 : cl = false → lch = 0)
    (hcj : lcj < T + A) (hcj0 : cr = false → lcj = 0)
    (hv : (cl.toNat + cr.toNat) * (B + (T + A)) + T + 2 * A < lv) :
    lch + lcj + B ≤ lv := by
  cases cl <;> cases cr <;> simp only [Bool.toNat_false, Bool.toNat_true] at hv
  · have h1 := hch0 rfl
    have h2 := hcj0 rfl
    omega
  · have h1 := hch0 rfl
    omega
  · have h2 := hcj0 rfl
    omega
  · omega

def InvG (C : RankCtx α) :
    List α → List α → List α → Bool → List (ι × List α × List α) → Prop
  | _, _, _, _, [] => True
  | pre, g, yp, cl, (_, k, G) :: t =>
    ∃ x y, ∃ cr : Bool,
      C.CoreG (pre ++ g) k (G ++ flat t) x y (cl.toNat + cr.toNat) ∧
      (pre ≠ [] → ∃ N₂, g = N₂ ++ x ∧ C.Sep N₂) ∧
      (pre ≠ [] → cl = false → ∃ M, g = yp ++ M ++ x ∧ C.Sep M) ∧
      (t ≠ [] → ∃ N₁, G = y ++ N₁ ∧ C.Sep N₁) ∧
      (t = [] → cr = false) ∧
      InvG C (pre ++ g ++ k) G y cr t

theorem invG_change_left (C : RankCtx α) :
    ∀ (t : List (ι × List α × List α)) (pre₁ pre₂ g yp Q₁ Q₂ B : List α) (cl : Bool),
      B ≠ [] → pre₁ = Q₁ ++ B → pre₂ = Q₂ ++ B → InvG C pre₁ g yp cl t →
      InvG C pre₂ g yp cl t := by
  intro t
  induction t with
  | nil =>
    intro pre₁ pre₂ g yp Q₁ Q₂ B cl _ _ _ _
    simp only [InvG]
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro pre₁ pre₂ g yp Q₁ Q₂ B cl hB e₁ e₂ h
    simp only [InvG] at h ⊢
    obtain ⟨x, y, cr, hcore, hN₂, hM, hN₁, hcr, hi⟩ := h
    have hne₁ : pre₁ ≠ [] := by rw [e₁]; simp [hB]
    obtain ⟨N₂, hg, hsep⟩ := hN₂ hne₁
    obtain ⟨P₁, S₁, a, v, hP, hS, hMo, ha, hv, hk, hbud⟩ := hcore
    have hP₁ : P₁ = Q₁ ++ (B ++ N₂) := by
      have h3 : (pre₁ ++ N₂) ++ x = P₁ ++ x := by
        rw [← hP, hg]
        simp [List.append_assoc]
      rw [← List.append_cancel_right h3, e₁]
      simp [List.append_assoc]
    rw [hP₁] at hMo
    have hMo' : C.MaxOcc (Q₂ ++ (B ++ N₂)) (x ++ k ++ y) S₁ := hMo.change_left (by simp [hB])
    refine ⟨x, y, cr, ⟨Q₂ ++ (B ++ N₂), S₁, a, v, ?_, hS, hMo', ha, hv, hk, hbud⟩,
      fun _ => ⟨N₂, hg, hsep⟩, fun _ => hM hne₁, hN₁, hcr, ?_⟩
    · rw [e₂, hg]
      simp [List.append_assoc]
    · exact ih (pre₁ ++ g ++ k) (pre₂ ++ g ++ k) G y Q₁ Q₂ (B ++ g ++ k) cr (by simp [hB])
        (by rw [e₁]; simp [List.append_assoc]) (by rw [e₂]; simp [List.append_assoc]) hi

end BurnsideOdd
