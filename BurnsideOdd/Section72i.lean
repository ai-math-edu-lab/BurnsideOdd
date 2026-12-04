import BurnsideOdd.Section72h

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

def CutExact (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ {X Z P w Sw b v : Wd m}, S47h.TurnG (T.ctxS (i + 1) τ) X Z P w Sw b v →
    τ * b.length ≤ w.length →
    ∃ P₁ e T₂ S₁ M x D₁ E₁ E₂ : Wd m,
      P = P₁ ++ e ++ D₁ ∧ Sw = T₂ ++ S₁ ∧ Z = P₁ ++ M ++ S₁ ∧
      (T.ctxS (i + 1) τ).Side D₁ ∧ (T.ctxS (i + 1) τ).Side E₁ ∧
      (T.ctxS (i + 1) τ).Side E₂ ∧
      e <+: E₁ ++ x ∧ T₂ <:+ FreeGroup.invRev x ++ E₂ ∧
      (x = [] ∨ ∃ s, s <:+ w ∧ s.length + n * b.length < w.length + τ * b.length ∧
        FreeGroup.invRev x <+: s ++ Sw)

theorem cuts_out (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ)) (G : CutExact T i) (hτ1 : 1 ≤ τ)
    {X Z P w S b v : Wd m} (t : S47h.TurnG (T.ctxS (i + 1) τ) X Z P w S b v)
    (hτw : τ * b.length ≤ w.length)
    (hout : w.length + τ * b.length ≤ n * b.length ∨ (n + τ + 1) * b.length ≤ w.length) :
    CutsOfL (T.ctxS (i + 1) τ) (2 * (T.ctxS (i + 1) τ).S) P S Z := by
  have hbl := S47.root_pos hC t.root
  rcases hout with hlow | hhigh
  · obtain ⟨P₁, e, T₂, S₁, M, x, D₁, E₁, E₂, h1, h2, h3, sD, sE₁, sE₂, he, hT, hx⟩ := G t hτw
    have hx0 : x = [] := by
      rcases hx with hx | ⟨s, -, hs, -⟩
      · exact hx
      · omega
    subst hx0
    rw [List.append_nil] at he
    have hT' : T₂ <:+ E₂ := by simpa [FreeGroup.invRev] using hT
    have se := (S47.side_short hC sE₁).infix he.isInfix
    have sT := (S47.side_short hC sE₂).infix hT'.isInfix
    refine ⟨P₁, e ++ D₁, T₂, S₁, M, by rw [h1, List.append_assoc], h2, h3, ?_, sT.mono (by omega)⟩
    exact (se.append (S47.side_short hC sD)).mono (by omega)
  · have hX : P ++ w ++ S ∈ (T.ctxS (i + 1) τ).Can := t.hA ▸ t.can
    have e1 : (n + τ + 1) * b.length = n * b.length + τ * b.length + b.length := by ring
    have hvh := S47h.compl_high_of_ge t.compl (C := T.ctxS (i + 1) τ) (by
      show n * b.length ≤ w.length
      omega)
    have hZ := (hch b t.root P w S v hX t.max hvh).1 (by
      show (n + τ) * b.length ≤ w.length
      have : (n + τ) * b.length = n * b.length + τ * b.length := by ring
      omega)
    exact ⟨P, [], [], S, v, by simp, by simp, by rw [t.hB, hZ],
      S47.short_nil hC (by show 1 ≤ 2 * τ; omega), S47.short_nil hC (by show 1 ≤ 2 * τ; omega)⟩

def GapC1EstOut (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ (X Z P' S' u a v Pz Qz e₁ e₂ M' T₁ T₂ b : Wd m),
    S47h.TurnG (T.ctxS (i + 1) τ) X Z P' u S' a v →
    (mu n τ - τ) * a.length < u.length →
    (u.length + τ * a.length ≤ n * a.length ∨ (n + τ + 1) * a.length ≤ u.length) →
    b ∈ Rt T (i + 1) →
    P' = Pz ++ (List.replicate (2 * τ + 2) b).flatten ++ e₁ ++ T₁ →
    S' = T₂ ++ e₂ ++ (List.replicate (2 * τ + 2) b).flatten ++ Qz →
    Z = Pz ++ (List.replicate (2 * τ + 2) b).flatten ++ e₁ ++ M' ++ e₂ ++
      (List.replicate (2 * τ + 2) b).flatten ++ Qz →
    S47.Short (T.ctxS (i + 1) τ) (2 * τ) T₁ → S47.Short (T.ctxS (i + 1) τ) (2 * τ) T₂ →
    dArt T i ((List.replicate (τ + 1) b).flatten ++ (e₁ ++ M' ++ e₂) ++
        (List.replicate (τ + 1) b).flatten) + ((n : ℚ) - 30 * τ - 12) ≤
      dArt T i ((List.replicate (τ + 1) b).flatten ++ (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++
        (List.replicate (τ + 1) b).flatten)

def GapC1BlkOut (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ (A : Wd m) (k : ℕ) (a u Rw : Wd m), A ∈ T.Cycl i →
    FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1) → Long725 T i A k a u Rw →
    A.rotate k = u ++ Rw → ¬ Bounded T (i + 1) (8 * τ) Rw →
    (u.length + τ * a.length ≤ n * a.length ∨ (n + τ + 1) * a.length ≤ u.length) →
    ∃ (b M P Q : Wd m) (k' : ℕ), b ∈ Rt T (i + 1) ∧
      P ++ (List.replicate (2 * τ + 2) b).flatten ++ M ++ (List.replicate (2 * τ + 2) b).flatten ++
        Q ∈ T.Can i ∧
      cl1 T i ((List.replicate (τ + 1) b).flatten ++ M ++ (List.replicate (τ + 1) b).flatten) =
        cl1 T i (A.rotate k') ∧
      dArt T i ((List.replicate (τ + 1) b).flatten ++ M ++ (List.replicate (τ + 1) b).flatten) +
        ((n : ℚ) - 30 * τ - 12) ≤ dPrime T i A

theorem gapC1BlkOut_of (T : Tower m n τ 0 R) (h11 : T.H11) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ)) (G : CutExact T i)
    (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n) (E : GapC1EstOut T i) : GapC1BlkOut T i := by
  classical
  intro A k a u Rw hA hAn L hsh hnb hout
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have hμ : τ + 1 ≤ mu n τ - τ := by unfold mu; omega
  obtain ⟨c, wR, hc, hfw, hin, hlw⟩ : ∃ c wR : Wd m, c ∈ Rt T (i + 1) ∧ FracPower c wR ∧
      wR <:+: Rw ∧ 8 * τ * c.length < wR.length := by
    by_contra hcon
    apply hnb
    intro c wR hc hf hin
    by_contra hlt
    exact hcon ⟨c, wR, hc, hf, hin, by omega⟩
  obtain ⟨ρ₁, ρ₂, hRw⟩ := hin
  have hcl : 0 < c.length := (hC.root_primitive c hc).length_pos
  have e8 : 8 * τ * c.length = 2 * τ * c.length + (2 * τ + 2) * c.length +
      (4 * τ - 2) * c.length := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  have e42 : 2 * τ * c.length ≤ (4 * τ - 2) * c.length := Nat.mul_le_mul_right _ (by omega)
  have hfrest : FracPower c (wR.drop (2 * τ * c.length)) :=
    S47.frac_sub hfw (List.drop_suffix _ _).isInfix
  obtain ⟨j, hj⟩ := S44.rot_pow_prefix hcl hfrest (k := 2 * τ + 2) (by
    rw [List.length_drop]; omega)
  set b := c.rotate j with hbdef
  have hb : b ∈ Rt T (i + 1) := hC.root_rotate c hc j
  have hbl : b.length = c.length := List.length_rotate _ _
  obtain ⟨ω₂, hω₂⟩ := hj
  set ω₁ := wR.take (2 * τ * c.length) with hω₁def
  set blk := (List.replicate (2 * τ + 2) b).flatten with hblk
  have hwR : wR = ω₁ ++ blk ++ ω₂ := by
    rw [List.append_assoc, hω₂, hω₁def, List.take_append_drop]
  have hω₁l : ω₁.length = 2 * τ * c.length := by rw [hω₁def, List.length_take]; omega
  have hblkl : blk.length = (2 * τ + 2) * c.length := by rw [hblk, length_flatten_replicate, hbl]
  have hω₂l : 2 * τ * c.length ≤ ω₂.length := by
    have := congrArg List.length hwR
    simp only [List.length_append] at this
    omega
  have hfω₁ : FracPower c ω₁ := S47.frac_sub hfw ⟨[], blk ++ ω₂, by rw [hwR]; simp [List.append_assoc]⟩
  have hfω₂ : FracPower c ω₂ := S47.frac_sub hfw ⟨ω₁ ++ blk, [], by rw [hwR]; simp⟩
  have hRw' : Rw = ρ₁ ++ ω₁ ++ blk ++ ω₂ ++ ρ₂ := by rw [← hRw, hwR]; simp [List.append_assoc]
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q : Wd m, P ++ (List.replicate τ (A.rotate k)).flatten ++ Q ∈ T.Can i := by
    have hAne : A ≠ [] := ne_nil_of_pow_not_mem hAn
    obtain ⟨ρ, K, hρ, hK, hAρ⟩ := S41.exists_primitive_root _ A (le_refl _) hAne
    have hpowK : ∀ L, (List.replicate L A).flatten = (List.replicate (L * K) ρ).flatten := by
      intro L; rw [hAρ, S41.pow_mul]
    have hρrel : ∀ l, l ≤ i → (List.replicate n ρ).flatten ∉ T.Rel l := by
      intro l hl hmem
      apply hAn
      rw [hAρ]
      exact pow_mem_of_root (by omega) hmem
    obtain ⟨Lw, Rw₀, hw⟩ := cycl_witness T hA
    have hρρ : FreeGroup.IsReduced (ρ ++ ρ) := by
      apply T.isReduced_append_self_of_pow hτ hi (W := Lw ++ (List.replicate τ A).flatten ++ Rw₀)
        _ hw
      rw [hpowK]
      exact ((TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right τ hK)).isInfix).trans
        ⟨Lw, Rw₀, rfl⟩
    have hτK : τ ≤ τ * K := Nat.le_mul_of_pos_right τ hK
    have hw' : Lw ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀) ∈ T.Can i := by
      rw [hpowK, show τ * K = τ + (τ * K - τ) by omega, rp_add] at hw
      simpa only [List.append_assoc] using hw
    have hbig : ∀ M, τ ≤ M → Lw ++ (List.replicate M ρ).flatten ++
        ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀) ∈ T.Can i :=
      fun M hM => h11 i hi ρ _ _ _ _ hρ hρρ hρrel hw' hw' M hM
    have h1 := hbig ((τ + 1) * K) (le_trans hτK (Nat.mul_le_mul_right _ (by omega)))
    rw [← hpowK] at h1
    obtain ⟨s, t, hst⟩ := (rot_pow_infix A k τ).trans
      (⟨Lw, (List.replicate (τ * K - τ) ρ).flatten ++ Rw₀, rfl⟩ :
        (List.replicate (τ + 1) A).flatten <:+: Lw ++ (List.replicate (τ + 1) A).flatten ++
          ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀))
    exact ⟨s, t, by rw [hst]; exact h1⟩
  set Q' := (List.replicate (τ - 2) (u ++ Rw)).flatten ++ Q with hQ'
  have hX : (P ++ u ++ Rw) ++ u ++ (Rw ++ Q') ∈ T.Can i := by
    have e2 : (List.replicate τ (A.rotate k)).flatten = (List.replicate 2 (A.rotate k)).flatten ++
        (List.replicate (τ - 2) (A.rotate k)).flatten := by
      rw [← rp_add, Nat.add_sub_cancel' hτ]
    rw [e2, S41.pow_two, hsh] at hPQ
    simpa only [List.append_assoc, hQ'] using hPQ
  set P' := P ++ u ++ Rw with hP'
  set S' := Rw ++ Q' with hS'
  have hRne : Rw ≠ [] := by
    rintro rfl
    apply hnb
    intro c' w' _ _ hin'
    have := hin'.length_le
    simp only [List.length_nil, Nat.le_zero] at this
    rw [this]; exact Nat.zero_le _
  have maxR := maxR_of_long T hC L hsh hμ
  have maxL := maxL_of_long T hC L hsh hμ
  have hM : (T.ctxS (i + 1) τ).MaxOcc P' u S' := by
    refine ⟨⟨a, L.root, L.frac⟩, fun x y L₀ R₀ hL hR hf => ⟨?_, ?_⟩⟩
    · by_contra hx
      have hlast : [x.getLast hx] <:+ Rw := by
        have h1 : [x.getLast hx] <:+ P' := by
          rw [hL]
          exact List.IsSuffix.trans ⟨x.dropLast, List.dropLast_append_getLast hx⟩
            (List.suffix_append _ _)
        exact List.suffix_of_suffix_length_le h1 (by rw [hP']; exact List.suffix_append _ _)
          (by simp only [List.length_singleton]; exact List.length_pos_iff.mpr hRne)
      apply maxL _ hlast (List.cons_ne_nil _ _)
      obtain ⟨c', hc', hf'⟩ := hf
      exact ⟨c', hc', S47.frac_sub hf' ⟨x.dropLast, y, by
        conv_rhs => rw [← List.dropLast_append_getLast hx]
        simp [List.append_assoc]⟩⟩
    · by_contra hy
      have hfirst : [y.head hy] <+: Rw := by
        have h1 : [y.head hy] <+: S' := by
          rw [hR]
          exact List.IsPrefix.trans ⟨y.tail, by simp⟩ (List.prefix_append _ _)
        exact List.prefix_of_prefix_length_le h1 (by rw [hS']; exact List.prefix_append _ _)
          (by simp only [List.length_singleton]; exact List.length_pos_iff.mpr hRne)
      apply maxR _ hfirst (List.cons_ne_nil _ _)
      obtain ⟨c', hc', hf'⟩ := hf
      exact ⟨c', hc', S47.frac_sub hf' ⟨x, y.tail, by
        conv_rhs => rw [← List.cons_head_tail hy]
        simp [List.append_assoc]⟩⟩
  obtain ⟨a', ha', ha'l, v, hv⟩ := S47h.exists_complG hC L.root L.frac
  have t : S47h.TurnG (T.ctxS (i + 1) τ) (P' ++ u ++ S')
      ((T.ctxS (i + 1) τ).can (P' ++ v ++ S')) P' u S' a' v := ⟨rfl, hX, hM, ha', hv, rfl⟩
  have hlong : (mu n τ - τ) * a'.length < u.length := by rw [ha'l]; exact L.long
  have hτu : (T.ctxS (i + 1) τ).τ * a'.length ≤ u.length := by
    show τ * a'.length ≤ u.length
    have : τ * a'.length ≤ (mu n τ - τ) * a'.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hout' : u.length + τ * a'.length ≤ n * a'.length ∨
      (n + τ + 1) * a'.length ≤ u.length := by rw [ha'l]; exact hout
  obtain ⟨P₁, T₁, T₂, S₁, M', hP₁, hS₁, hZ, sT₁, sT₂⟩ := cuts_out T hC hch G (by omega) t hτu hout'
  obtain ⟨e₁, he₁⟩ : ∃ e₁, ω₂ ++ ρ₂ = e₁ ++ T₁ := by
    have h1 : T₁ <:+ P' := ⟨P₁, hP₁.symm⟩
    have h2 : ω₂ ++ ρ₂ <:+ P' := ⟨P ++ u ++ ρ₁ ++ ω₁ ++ blk, by
      rw [hP', hRw']; simp [List.append_assoc]⟩
    by_cases hle : T₁.length ≤ (ω₂ ++ ρ₂).length
    · obtain ⟨e, he⟩ := List.suffix_of_suffix_length_le h1 h2 hle
      exact ⟨e, he.symm⟩
    · exfalso
      obtain ⟨e, he⟩ := List.suffix_of_suffix_length_le h2 h1 (by omega)
      have := sT₁ c hc ω₂ ⟨e, ρ₂, by rw [← he]; simp [List.append_assoc]⟩ hfω₂
      simp only [show (T.ctxS (i + 1) τ).S = τ from rfl] at this
      omega
  obtain ⟨e₂, he₂⟩ : ∃ e₂, ρ₁ ++ ω₁ = T₂ ++ e₂ := by
    have h1 : T₂ <+: S' := ⟨S₁, hS₁.symm⟩
    have h2 : ρ₁ ++ ω₁ <+: S' := ⟨blk ++ ω₂ ++ ρ₂ ++ Q', by
      rw [hS', hRw']; simp [List.append_assoc]⟩
    by_cases hle : T₂.length ≤ (ρ₁ ++ ω₁).length
    · obtain ⟨e, he⟩ := List.prefix_of_prefix_length_le h1 h2 hle
      exact ⟨e, he.symm⟩
    · exfalso
      obtain ⟨e, he⟩ := List.prefix_of_prefix_length_le h2 h1 (by omega)
      have := sT₂ c hc ω₁ ⟨ρ₁, e, by rw [← he]⟩ hfω₁
      simp only [show (T.ctxS (i + 1) τ).S = τ from rfl] at this
      omega
  have hP'd : P' = (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ e₁ ++ T₁ := by
    rw [hP', hRw']; simp only [List.append_assoc]; rw [he₁]
  have hS'd : S' = T₂ ++ e₂ ++ blk ++ (ω₂ ++ ρ₂ ++ Q') := by
    rw [hS', hRw']
    have : ρ₁ ++ ω₁ ++ blk ++ ω₂ ++ ρ₂ ++ Q' = (ρ₁ ++ ω₁) ++ (blk ++ ω₂ ++ ρ₂ ++ Q') := by
      simp only [List.append_assoc]
    rw [this, he₂]; simp only [List.append_assoc]
  have hP₁d : P₁ = (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ e₁ := by
    have := hP₁.symm.trans hP'd
    exact List.append_cancel_right this
  have hS₁d : S₁ = e₂ ++ blk ++ (ω₂ ++ ρ₂ ++ Q') := by
    have := hS₁.symm.trans hS'd
    simp only [List.append_assoc] at this ⊢
    exact List.append_cancel_left this
  have hZd : (T.ctxS (i + 1) τ).can (P' ++ v ++ S') =
      (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ e₁ ++ M' ++ e₂ ++ blk ++ (ω₂ ++ ρ₂ ++ Q') := by
    rw [hZ, hP₁d, hS₁d]; simp only [List.append_assoc]
  obtain ⟨y, hy⟩ : ∃ y, y = (List.replicate (τ + 1) b).flatten := ⟨_, rfl⟩
  have hblky : blk = y ++ y := by
    rw [hblk, hy, ← flatten_replicate_add, show τ + 1 + (τ + 1) = 2 * τ + 2 by ring]
  have hrot : A.rotate (k + (u ++ ρ₁ ++ ω₁ ++ y).length) =
      y ++ (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++ y := by
    rw [← List.rotate_rotate, hsh, hRw', hblky]
    have e : u ++ (ρ₁ ++ ω₁ ++ (y ++ y) ++ ω₂ ++ ρ₂) =
        (u ++ ρ₁ ++ ω₁ ++ y) ++ (y ++ (ω₂ ++ ρ₂)) := by
      simp only [List.append_assoc]
    rw [e, List.rotate_append_length_eq, he₁]
    have e' : u ++ ρ₁ ++ ω₁ ++ y = u ++ (ρ₁ ++ ω₁) ++ y := by simp only [List.append_assoc]
    rw [e', he₂]
    simp only [List.append_assoc]
  have hcan : T.can i (P' ++ v ++ S') ∈ T.Can i := T.can_mem i hi _
  have eZ : (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ (e₁ ++ M' ++ e₂) ++ blk ++ (ω₂ ++ ρ₂ ++ Q') =
      (T.ctxS (i + 1) τ).can (P' ++ v ++ S') := by
    rw [hZd]; simp only [List.append_assoc]
  have eX : (P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++ blk ++
      (ω₂ ++ ρ₂ ++ Q') = P' ++ u ++ S' := by
    rw [hP'd, hS'd]; simp only [List.append_assoc]
  have hy3 : ∀ Mm : Wd m, cl1 T i (y ++ Mm ++ y) = cl1 T i y * cl1 T i Mm * cl1 T i y :=
    fun Mm => by rw [cl1_append, cl1_append]
  have hmid : cl1 T i (e₁ ++ M' ++ e₂) = cl1 T i (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) := by
    have hvu : cl1 T i v = cl1 T i u := by
      rcases hv with hv | hv
      · exact cl1_compl T hv ha'
      · rw [hv.1, cl1_append, show cl1 T i (List.replicate (T.ctxS (i + 1) τ).n a').flatten = 1
          from cl1_root_pow T ha', one_mul]
    have h1 : cl1 T i ((T.ctxS (i + 1) τ).can (P' ++ v ++ S')) = cl1 T i (P' ++ v ++ S') :=
      cl1_of_cls T (T.cls_can hi _)
    have hZX : cl1 T i ((P ++ u ++ ρ₁ ++ ω₁) ++ blk ++ (e₁ ++ M' ++ e₂) ++ blk ++
        (ω₂ ++ ρ₂ ++ Q')) = cl1 T i ((P ++ u ++ ρ₁ ++ ω₁) ++ blk ++
          (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++ blk ++ (ω₂ ++ ρ₂ ++ Q')) := by
      rw [eZ, eX, h1]
      simp only [cl1_append, hvu]
    simp only [cl1_append] at hZX ⊢
    have h2 := mul_right_cancel (mul_right_cancel hZX)
    exact mul_left_cancel h2
  refine ⟨b, e₁ ++ M' ++ e₂, P ++ u ++ ρ₁ ++ ω₁, ω₂ ++ ρ₂ ++ Q',
    k + (u ++ ρ₁ ++ ω₁ ++ y).length, hb, ?_, ?_, ?_⟩
  · have e : P ++ u ++ ρ₁ ++ ω₁ ++ (List.replicate (2 * τ + 2) b).flatten ++ (e₁ ++ M' ++ e₂) ++
        (List.replicate (2 * τ + 2) b).flatten ++ (ω₂ ++ ρ₂ ++ Q') =
        T.can i (P' ++ v ++ S') := eZ
    rw [e]; exact hcan
  · rw [← hy, hrot, hy3, hy3, hmid]
  · have hE := E (P' ++ u ++ S') _ P' S' u a' v (P ++ u ++ ρ₁ ++ ω₁) (ω₂ ++ ρ₂ ++ Q') e₁ e₂ M'
      T₁ T₂ b t hlong hout' hb hP'd hS'd hZd sT₁ sT₂
    have hle := dArt_rotate_le T i A (k + (u ++ ρ₁ ++ ω₁ ++ y).length)
    rw [hrot] at hle
    rw [← hy] at hE ⊢
    linarith

section Ex

variable {α : Type*} {C : RankCtx α}

open S47

theorem sum_ex_longN (hC : C.Axioms) {kk : ℕ} (hkS : C.S + 2 * C.τ + 2 ≤ kk)
    {L' D₃ v' E₃ R' d : List α}
    (sD : Short C C.S D₃) (sE : Short C C.S E₃) (hd : d ∈ C.Root) (hfv : FracPower d v')
    (hlv : (C.τ + 1) * d.length ≤ v'.length) {bV : ℚ} (h0V : 0 ≤ bV)
    (hV : ∀ t ∈ occs C (kk : ℚ) (L' ++ (D₃ ++ v' ++ E₃) ++ R'),
      VC (L' ++ D₃) v' (E₃ ++ R') t → meas C t.2.1 ≤ bV) :
    ∑ t ∈ occs C (kk : ℚ) (L' ++ (D₃ ++ v' ++ E₃) ++ R'), ex C (kk : ℚ) L'
      (D₃ ++ v' ++ E₃) t ≤ bV + ((C.S : ℚ) + C.τ + 1 + kk) +
        ((C.τ : ℚ) + 1 + C.S + kk) := by
  set k : ℚ := (kk : ℚ) with hkdef
  set Q := D₃ ++ v' ++ E₃ with hQ
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ k := by
    rw [hkdef]; have : C.τ + 1 ≤ kk := by omega
    exact_mod_cast this
  have hBX : ∀ t ∈ occs C k (L' ++ Q ++ R'),
      L' ++ D₃ ++ v' ++ (E₃ ++ R') = t.1 ++ t.2.1 ++ t.2.2 := by
    intro t ht
    rw [← (mem_occs.mp ht).1, hQ]
    simp [List.append_assoc]
  have facts : ∀ t ∈ occs C k (L' ++ Q ++ R'), ∀ c ∈ C.Root, FracPower c t.2.1 →
      t.2.1.length = (lpart L' t).length + (mpart L' D₃ t).length +
        (mpart (L' ++ D₃) v' t).length + (mpart (L' ++ D₃ ++ v') E₃ t).length +
        (rpart L' Q t).length ∧
      (mpart L' D₃ t).length < C.S * c.length ∧
      (mpart (L' ++ D₃ ++ v') E₃ t).length < C.S * c.length ∧
      (mpart L' Q t).length = (mpart L' D₃ t).length + (mpart (L' ++ D₃) v' t).length +
        (mpart (L' ++ D₃ ++ v') E₃ t).length := by
    intro t ht c hc hf
    have hB := (mem_occs.mp ht).1
    have hm : mpart L' Q t = mpart L' D₃ t ++ mpart (L' ++ D₃) v' t ++
        mpart (L' ++ D₃ ++ v') E₃ t := by
      rw [hQ, mpart_add, mpart_add, List.append_assoc L' D₃ v']
    have hpw := parts_eq L' Q t
    have hmi : FracPower c (mpart L' Q t) :=
      frac_sub hf ⟨lpart L' t, rpart L' Q t, hpw.symm⟩
    have hml := congrArg List.length hm
    simp only [List.length_append] at hml
    have hwl := congrArg List.length hpw
    simp only [List.length_append] at hwl
    refine ⟨by omega, ?_, ?_, hml⟩
    · have hi := mpart_infix (L' := L') (Q := D₃) (R' := v' ++ E₃ ++ R') (t := t)
        (by rw [← hB, hQ]; simp [List.append_assoc])
      exact sD c hc _ hi (frac_sub hmi ⟨[], mpart (L' ++ D₃) v' t ++
        mpart (L' ++ D₃ ++ v') E₃ t, by rw [hm]; simp [List.append_assoc]⟩)
    · have hi := mpart_infix (L' := L' ++ D₃ ++ v') (Q := E₃) (R' := R') (t := t)
        (by rw [← hB, hQ]; simp [List.append_assoc])
      exact sE c hc _ hi (frac_sub hmi ⟨mpart L' D₃ t ++ mpart (L' ++ D₃) v' t, [],
        by rw [hm, List.append_nil]⟩)
  have lens : ∀ t : List α × List α × List α,
      (lpart L' t).length = min (L'.length - t.1.length) t.2.1.length ∧
      (rpart L' Q t).length = t.2.1.length -
        (L'.length + D₃.length + v'.length + E₃.length - t.1.length) ∧
      (mpart (L' ++ D₃) v' t).length = min (L'.length + D₃.length + v'.length - t.1.length -
        (L'.length + D₃.length - t.1.length)) (t.2.1.length -
        (L'.length + D₃.length - t.1.length)) ∧
      (mpart L' D₃ t).length = min (L'.length + D₃.length - t.1.length -
        (L'.length - t.1.length)) (t.2.1.length - (L'.length - t.1.length)) ∧
      (mpart (L' ++ D₃ ++ v') E₃ t).length = min (L'.length + D₃.length + v'.length +
        E₃.length - t.1.length - (L'.length + D₃.length + v'.length - t.1.length))
        (t.2.1.length - (L'.length + D₃.length + v'.length - t.1.length)) := by
    intro t
    refine ⟨lpart_length _ _, ?_, ?_, ?_, ?_⟩
    · rw [rpart_length, hQ]; simp only [List.length_append]; congr 1; omega
    · rw [mpart_length]; simp only [List.length_append]
    · rw [mpart_length]; simp only [List.length_append]
    · rw [mpart_length]; simp only [List.length_append]
  have notV : ∀ t ∈ occs C k (L' ++ Q ++ R'), ∀ c ∈ C.Root, FracPower c t.2.1 →
      ¬ VC (L' ++ D₃) v' (E₃ ++ R') t →
      (mpart (L' ++ D₃) v' t).length < (C.τ + 1) * c.length ∧
      ¬ (t.1.length ≤ L'.length + D₃.length ∧
        L'.length + D₃.length + v'.length ≤ t.1.length + t.2.1.length) := by
    intro t ht c hc hf hnv
    have hM := (mem_occs.mp ht).2.1
    refine ⟨?_, fun ⟨h1, h2⟩ => hnv (full_overlap_V hC (hBX t ht) hM hc hf hd hfv hlv ?_)⟩
    · by_contra hn
      push Not at hn
      exact hnv (big_overlap_V hC (hBX t ht) hM hc hf hd hfv hn)
    · rw [(lens t).2.2.1]
      omega
  have hEq : L' ++ Q ++ R' = L' ++ D₃ ++ v' ++ (E₃ ++ R') := by
    simp [hQ, List.append_assoc]
  refine sum_three (VC (L' ++ D₃) v' (E₃ ++ R')) (LH C L') (RH C L' Q) h0V (by linarith)
    (by linarith) ?_ (fun a ha b hb h h' => VC.uniq hC (k := k) (by rw [← hEq]; exact ha)
      (by rw [← hEq]; exact hb) hd hfv hlv h h')
    (fun a ha b hb h h' => LH.uniq hC ha hb h h') (fun a ha b hb h h' => RH.uniq hC ha hb h h')
    (fun t ht hv => le_trans (ex_le_meas t) (hV t ht hv)) ?_ ?_
  ·
    intro t ht hnv hL hR
    obtain ⟨c, hc, hf, hbig⟩ := occ_root hC hk ht
    by_cases hI : t.1.length + t.2.1.length ≤ L'.length ∨ (L' ++ Q).length ≤ t.1.length
    · exact ex_zero hC hk ht hI
    · exfalso
      push Not at hI
      simp only [hQ, List.length_append] at hI
      obtain ⟨f1, f2, f3, -⟩ := facts t ht c hc hf
      obtain ⟨n1, n2⟩ := notV t ht c hc hf hnv
      have hcp := root_pos hC hc
      have hbig' : kk * c.length ≤ t.2.1.length := by
        apply nat_le_of_rat; push_cast; rw [hkdef] at hbig; linarith
      have hkc : (C.S + 2 * C.τ + 2) * c.length ≤ kk * c.length := Nat.mul_le_mul_right _ hkS
      have e5 : (C.S + 2 * C.τ + 2) * c.length = C.S * c.length + 2 * (C.τ * c.length) +
          2 * c.length := by ring
      have e1 : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      by_cases hp : t.1.length < L'.length
      · have a1 : t.1.length + t.2.1.length < L'.length + D₃.length + v'.length := by omega
        have a2 : (rpart L' Q t).length = 0 := by rw [(lens t).2.1]; omega
        have a3 : (mpart (L' ++ D₃ ++ v') E₃ t).length = 0 := by
          rw [(lens t).2.2.2.2]; omega
        exact hL ⟨c, hc, hf, by omega, by omega⟩
      · have a0 : (lpart L' t).length = 0 := by rw [(lens t).1]; omega
        by_cases hp2 : t.1.length ≤ L'.length + D₃.length
        · have a1 : t.1.length + t.2.1.length < L'.length + D₃.length + v'.length := by omega
          have a2 : (rpart L' Q t).length = 0 := by rw [(lens t).2.1]; omega
          have a3 : (mpart (L' ++ D₃ ++ v') E₃ t).length = 0 := by
            rw [(lens t).2.2.2.2]; omega
          omega
        · have a3 : (mpart L' D₃ t).length = 0 := by rw [(lens t).2.2.2.1]; omega
          exact hR ⟨c, hc, hf, by omega, by simp only [hQ, List.length_append]; omega⟩
  · intro t ht hnv hL
    obtain ⟨c, hc, hf, -⟩ := occ_root hC hk ht
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have e := ex_mul hC hk ht hc hf
    obtain ⟨u1, -, -, u4⟩ := uncharged_le hC hk ht hc hf
    obtain ⟨f1, f2, f3, f4⟩ := facts t ht c hc hf
    obtain ⟨n1, n2⟩ := notV t ht c hc hf hnv
    obtain ⟨c', hc', -, hl', hx'⟩ := hL
    have hcp' := root_pos hC hc'
    have hℓ0 : 0 < (lpart L' t).length := lt_of_lt_of_le (Nat.mul_pos (by omega) hcp') hl'
    have hp : t.1.length < L'.length := by
      have := (lens t).1; omega
    have a1 : t.1.length + t.2.1.length < L'.length + D₃.length + v'.length := by omega
    have hρ : (rpart L' Q t).length = 0 := by rw [(lens t).2.1]; omega
    have he3 : (mpart (L' ++ D₃ ++ v') E₃ t).length = 0 := by rw [(lens t).2.2.2.2]; omega
    have q2 : ((mpart L' D₃ t).length : ℚ) < C.S * c.length := by exact_mod_cast f2
    have q1 : ((mpart (L' ++ D₃) v' t).length : ℚ) < (C.τ + 1) * c.length := by
      exact_mod_cast n1
    have q3 : ((mpart L' Q t).length : ℚ) = (mpart L' D₃ t).length +
        (mpart (L' ++ D₃) v' t).length := by
      rw [f4, he3]; push_cast; ring
    have q4 : ((rpart L' Q t).length : ℚ) = 0 := by rw [hρ]; simp
    refine (div_lt_of hcp ?_).le
    rw [e]
    nlinarith
  · intro t ht hnv hL hR
    obtain ⟨c, hc, hf, -⟩ := occ_root hC hk ht
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have e := ex_mul hC hk ht hc hf
    obtain ⟨-, u2, u3, -⟩ := uncharged_le hC hk ht hc hf
    obtain ⟨f1, f2, f3, f4⟩ := facts t ht c hc hf
    obtain ⟨n1, n2⟩ := notV t ht c hc hf hnv
    obtain ⟨c', hc', -, hl', hx'⟩ := hR
    have hcp' := root_pos hC hc'
    have hρ0 : 0 < (rpart L' Q t).length := lt_of_lt_of_le (Nat.mul_pos (by omega) hcp') hl'
    have a1 : L'.length + D₃.length + v'.length + E₃.length < t.1.length + t.2.1.length := by
      have := (lens t).2.1; omega
    have hp : L'.length + D₃.length < t.1.length := by omega
    have hℓ : (lpart L' t).length = 0 := by rw [(lens t).1]; omega
    have hd3 : (mpart L' D₃ t).length = 0 := by rw [(lens t).2.2.2.1]; omega
    have q2 : ((mpart (L' ++ D₃ ++ v') E₃ t).length : ℚ) < C.S * c.length := by
      exact_mod_cast f3
    have q1 : ((mpart (L' ++ D₃) v' t).length : ℚ) < (C.τ + 1) * c.length := by
      exact_mod_cast n1
    have q3 : ((mpart L' Q t).length : ℚ) = (mpart (L' ++ D₃) v' t).length +
        (mpart (L' ++ D₃ ++ v') E₃ t).length := by
      rw [f4, hd3]; push_cast; ring
    have q4 : ((lpart L' t).length : ℚ) = 0 := by rw [hℓ]; simp
    refine (div_lt_of hcp ?_).le
    rw [e]
    nlinarith

end Ex

section Pts

variable {α : Type*} {C : RankCtx α}

open S47 Classical

theorem overlap_split {P w S P' w' S' : List α} (h : P ++ w ++ S = P' ++ w' ++ S')
    (h1 : P.length ≤ P'.length) (h2 : P'.length ≤ P.length + w.length)
    (h3 : P.length + w.length ≤ P'.length + w'.length) :
    ∃ l o r, w = l ++ o ∧ w' = o ++ r ∧ P' = P ++ l ∧ S = r ++ S' := by
  have e : P ++ (w ++ S) = P' ++ (w' ++ S') := by simpa [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp e with ⟨a', hP', hwS⟩ | ⟨c', hP, hw'S⟩
  · have hl : P'.length = P.length + a'.length := by rw [hP', List.length_append]
    rcases List.append_eq_append_iff.mp hwS with ⟨a'', ha', hS⟩ | ⟨c'', hw, hw'S'⟩
    · have hl2 : a'.length = w.length + a''.length := by rw [ha', List.length_append]
      have h0 : a'' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0
      rw [List.append_nil] at ha'
      subst ha'
      exact ⟨a', [], w', by simp, by simp, hP', by simpa using hS⟩
    · have hl2 : w.length = a'.length + c''.length := by rw [hw, List.length_append]
      rcases List.append_eq_append_iff.mp hw'S'.symm with ⟨x, hx, hS⟩ | ⟨y, hy, hS⟩
      · exact ⟨a', c'', x, hw, hx, hP', hS⟩
      · have hl3 : c''.length = w'.length + y.length := by rw [hy, List.length_append]
        have h0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst h0
        exact ⟨a', c'', [], hw, by rw [hy]; simp, hP', by simpa using hS.symm⟩
  · have hl : P.length = P'.length + c'.length := by rw [hP, List.length_append]
    have h0 : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    rw [List.append_nil] at hP
    subst hP
    have e2 : w ++ S = w' ++ S' := by simpa using hw'S.symm
    rcases List.append_eq_append_iff.mp e2 with ⟨x, hx, hS⟩ | ⟨y, hy, hS⟩
    · exact ⟨[], w, x, by simp, hx, by simp, hS⟩
    · have hl3 : w.length = w'.length + y.length := by rw [hy, List.length_append]
      have h0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0
      exact ⟨[], w, [], by simp, by rw [hy]; simp, by simp, by simpa using hS.symm⟩

theorem triple_eq {P w S P' w' S' : List α} (h : P ++ w ++ S = P' ++ w' ++ S')
    (h1 : P.length = P'.length) (h2 : P.length + w.length = P'.length + w'.length) :
    ((P, w, S) : List α × List α × List α) = (P', w', S') := by
  obtain ⟨e1, e2⟩ := List.append_inj h (by simp only [List.length_append]; omega)
  obtain ⟨e3, e4⟩ := List.append_inj e1 h1
  rw [e3, e4, e2]

theorem occ_overlap (hC : C.Axioms) {k : ℚ} {X : List α} {t t' : List α × List α × List α}
    (ht : t ∈ occs C k X) (ht' : t' ∈ occs C k X) (hne : t ≠ t')
    (h1 : t.1.length ≤ t'.1.length) (h2 : t'.1.length ≤ t.1.length + t.2.1.length)
    (h3 : t.1.length + t.2.1.length ≤ t'.1.length + t'.2.1.length)
    {c : List α} (hc : c ∈ C.Root) (hf : FracPower c t.2.1 ∨ FracPower c t'.2.1) :
    t.1.length + t.2.1.length < t'.1.length + (C.τ + 1) * c.length := by
  obtain ⟨P, w, S⟩ := t
  obtain ⟨P', w', S'⟩ := t'
  simp only at h1 h2 h3 hf ⊢
  obtain ⟨hX, hM, -⟩ := mem_occs.mp ht
  obtain ⟨hX', hM', -⟩ := mem_occs.mp ht'
  simp only at hX hM hX' hM'
  obtain ⟨l, o, r, hw, hw', hP', hS⟩ := overlap_split (hX.symm.trans hX') h1 h2 h3
  subst hw hw' hP' hS
  simp only [List.length_append] at h1 h2 h3 ⊢
  by_contra hcon
  push Not at hcon
  have hlo : (C.τ + 1) * c.length ≤ o.length := by omega
  have hfo : FracPower c o := by
    rcases hf with hf | hf
    · exact frac_sub hf ⟨l, [], by simp⟩
    · exact frac_sub hf ⟨[], r, by simp⟩
  obtain ⟨c₁, hc₁, hf₁⟩ := hM.1
  obtain ⟨c₂, hc₂, hf₂⟩ := hM'.1
  have e1 : c₁.length = c.length :=
    hC.root_length_eq hc hc₁ hfo (frac_sub hf₁ ⟨l, [], by simp⟩) hlo
  have e2 : c₂.length = c.length :=
    hC.root_length_eq hc hc₂ hfo (frac_sub hf₂ ⟨[], r, by simp⟩) hlo
  have hcp := root_pos hC hc
  have hcc : c.length ≤ (C.τ + 1) * c.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hg := frac_glue (c := c₁) (d := c₂) (x₁ := l) (x₂ := o) (y := r) (by omega) (by omega)
    hf₁ hf₂ (by omega)
  have hr : r = [] := (hM.2 [] r P S' (by simp) rfl ⟨c₁, hc₁, by simpa using hg⟩).2
  subst hr
  have hl : l = [] := (hM'.2 l [] P S' rfl (by simp) ⟨c₁, hc₁, by simpa using hg⟩).1
  subst hl
  exact hne (by simp)

theorem occ_nested {k : ℚ} {X : List α} {t t' : List α × List α × List α}
    (ht : t ∈ occs C k X) (ht' : t' ∈ occs C k X)
    (h1 : t.1.length ≤ t'.1.length)
    (h2 : t'.1.length + t'.2.1.length ≤ t.1.length + t.2.1.length) : t = t' := by
  obtain ⟨P, w, S⟩ := t
  obtain ⟨P', w', S'⟩ := t'
  simp only at h1 h2 ⊢
  obtain ⟨hX, hM, -⟩ := mem_occs.mp ht
  obtain ⟨hX', hM', -⟩ := mem_occs.mp ht'
  simp only at hX hM hX' hM'
  obtain ⟨e1, e2⟩ := inside_eq hM.1 (hX'.symm.trans hX) hM' h1 h2
  exact triple_eq (hX.symm.trans hX') e1.symm (by omega)

def Cross (p : ℕ) (t : List α × List α × List α) : Prop :=
  t.1.length < p ∧ p < t.1.length + t.2.1.length

theorem cross_three (hC : C.Axioms) {k : ℚ} (hk2 : 2 * ((C.τ : ℚ) + 1) ≤ k) {X : List α}
    {p : ℕ} {t₁ t₂ t₃ : List α × List α × List α} (h₁ : t₁ ∈ occs C k X)
    (h₂ : t₂ ∈ occs C k X) (h₃ : t₃ ∈ occs C k X) (c₁ : Cross p t₁) (c₂ : Cross p t₂)
    (c₃ : Cross p t₃) (n12 : t₁ ≠ t₂) (n23 : t₂ ≠ t₃) (s12 : t₁.1.length < t₂.1.length)
    (s23 : t₂.1.length < t₃.1.length) : False := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ k := by linarith
  obtain ⟨c, hc, hf, hbig⟩ := occ_root hC hk h₂
  unfold Cross at c₁ c₂ c₃
  have e12 : t₁.1.length + t₁.2.1.length < t₂.1.length + t₂.2.1.length := by
    by_contra hn
    push Not at hn
    exact n12 (occ_nested h₁ h₂ s12.le hn)
  have e23 : t₂.1.length + t₂.2.1.length < t₃.1.length + t₃.2.1.length := by
    by_contra hn
    push Not at hn
    exact n23 (occ_nested h₂ h₃ s23.le hn)
  have o12 := occ_overlap hC h₁ h₂ n12 s12.le (by omega) e12.le hc (Or.inr hf)
  have o23 := occ_overlap hC h₂ h₃ n23 s23.le (by omega) e23.le hc (Or.inl hf)
  have hlt : t₂.2.1.length < 2 * ((C.τ + 1) * c.length) := by omega
  have hcq : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have h5 : 2 * ((C.τ : ℚ) + 1) * c.length ≤ k * c.length := mul_le_mul_of_nonneg_right hk2 hcq
  have h6 : (t₂.2.1.length : ℚ) < 2 * (((C.τ : ℚ) + 1) * c.length) := by exact_mod_cast hlt
  nlinarith

theorem cross_card (hC : C.Axioms) {k : ℚ} (hk2 : 2 * ((C.τ : ℚ) + 1) ≤ k) (X : List α)
    (p : ℕ) : ((occs C k X).filter (Cross p)).card ≤ 2 := by
  by_contra hn
  push Not at hn
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hn
  simp only [Finset.mem_filter] at ha hb hc
  have hs : ∀ {t t' : List α × List α × List α}, t ∈ occs C k X → t' ∈ occs C k X → t ≠ t' →
      t.1.length ≠ t'.1.length := by
    intro t t' ht ht' hne heq
    rcases le_total (t.1.length + t.2.1.length) (t'.1.length + t'.2.1.length) with h | h
    · exact hne (occ_nested ht' ht heq.symm.le h).symm
    · exact hne (occ_nested ht ht' heq.le h)
  have sab := hs ha.1 hb.1 hab
  have sac := hs ha.1 hc.1 hac
  have sbc := hs hb.1 hc.1 hbc
  rcases Nat.lt_or_gt_of_ne sab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne sac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne sbc with h3 | h3
  · exact cross_three hC hk2 ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 hab hbc h1 h3
  · exact cross_three hC hk2 ha.1 hc.1 hb.1 ha.2 hc.2 hb.2 hac hbc.symm h2 h3
  · omega
  · exact cross_three hC hk2 hc.1 ha.1 hb.1 hc.2 ha.2 hb.2 hac.symm hab h2 h1
  · exact cross_three hC hk2 hb.1 ha.1 hc.1 hb.2 ha.2 hc.2 hab.symm hac h1 h2
  · omega
  · exact cross_three hC hk2 hb.1 hc.1 ha.1 hb.2 hc.2 ha.2 hbc hac.symm h3 h2
  · exact cross_three hC hk2 hc.1 hb.1 ha.1 hc.2 hb.2 ha.2 hbc.symm hab.symm h3 h1

theorem sum_two_kinds {ι : Type*} {s : Finset ι} {f : ι → ℚ} (A H : ι → Prop) {K J : ℚ}
    (hA : (s.filter A).card ≤ 2) (hH : ∀ a ∈ s, ∀ b ∈ s, H a → H b → a = b)
    (hz : ∀ t ∈ s, ¬ A t → f t = 0) (b1 : ∀ t ∈ s, A t → f t ≤ K)
    (b2 : ∀ t ∈ s, A t → ¬ H t → f t ≤ J) (hJK : J ≤ K) (hJ0 : 0 ≤ J) :
    ∑ t ∈ s, f t ≤ K + J := by
  have e1 : ∑ t ∈ s.filter A, f t = ∑ t ∈ s, f t :=
    Finset.sum_filter_of_ne (fun t ht hne => by
      by_contra h
      exact hne (hz t ht h))
  rw [← e1, ← Finset.sum_filter_add_sum_filter_not (s.filter A) H]
  have c1 : ((s.filter A).filter H).card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
    simp only [Finset.mem_filter] at ha hb
    exact hH a ha.1.1 b hb.1.1 ha.2 hb.2)
  have c12 : ((s.filter A).filter H).card + ((s.filter A).filter (fun t => ¬ H t)).card ≤ 2 := by
    rw [Finset.card_filter_add_card_filter_not]; exact hA
  have i1 : ∑ t ∈ (s.filter A).filter H, f t ≤ ((s.filter A).filter H).card • K :=
    Finset.sum_le_card_nsmul _ _ _ (fun t ht => by
      simp only [Finset.mem_filter] at ht
      exact b1 t ht.1.1 ht.1.2)
  have i2 : ∑ t ∈ (s.filter A).filter (fun t => ¬ H t), f t ≤
      ((s.filter A).filter (fun t => ¬ H t)).card • J :=
    Finset.sum_le_card_nsmul _ _ _ (fun t ht => by
      simp only [Finset.mem_filter] at ht
      exact b2 t ht.1.1 ht.1.2 ht.2)
  rw [nsmul_eq_mul] at i1 i2
  set x := ((s.filter A).filter H).card
  set y := ((s.filter A).filter (fun t => ¬ H t)).card
  have : (x : ℚ) * K + y * J ≤ K + J := by
    rcases Nat.lt_or_ge x 1 with h | h
    · have h0 : x = 0 := by omega
      have h2 : (y : ℚ) ≤ 2 := by exact_mod_cast (show y ≤ 2 by omega)
      rw [h0]; push_cast; nlinarith
    · have h1 : x = 1 := by omega
      have h2 : (y : ℚ) ≤ 1 := by exact_mod_cast (show y ≤ 1 by omega)
      rw [h1]; push_cast; nlinarith
  linarith

theorem sum_cross_mid {ι : Type*} {s : Finset ι} {f : ι → ℚ} (A B : ι → Prop) {K : ℚ}
    (hA : (s.filter A).card ≤ 2) (hB : (s.filter B).card ≤ 2)
    (hz : ∀ t ∈ s, ¬ A t → ¬ B t → f t = 0) (hb : ∀ t ∈ s, f t ≤ K) (hK : 0 ≤ K) :
    ∑ t ∈ s, f t ≤ 4 * K := by
  have e1 : ∑ t ∈ s.filter (fun t => A t ∨ B t), f t = ∑ t ∈ s, f t :=
    Finset.sum_filter_of_ne (fun t ht hne => by
      by_contra h
      push Not at h
      exact hne (hz t ht h.1 h.2))
  rw [← e1]
  have i1 := Finset.sum_le_card_nsmul (s.filter (fun t => A t ∨ B t)) f K
    (fun t ht => hb t (Finset.mem_filter.mp ht).1)
  rw [nsmul_eq_mul] at i1
  have c : (s.filter (fun t => A t ∨ B t)).card ≤ 4 := by
    rw [Finset.filter_or]
    exact le_trans (Finset.card_union_le _ _) (by omega)
  have : ((s.filter (fun t => A t ∨ B t)).card : ℚ) ≤ 4 := by exact_mod_cast c
  nlinarith

noncomputable def gM (C : RankCtx α) (L' Q : List α) (t : List α × List α × List α) : ℚ :=
  ((mpart L' Q t).length : ℚ) / rlen C t.2.1

noncomputable def gL (C : RankCtx α) (k : ℚ) (L' : List α) (t : List α × List α × List α) : ℚ :=
  (if Big C k (lpart L' t) then 0 else ((lpart L' t).length : ℚ)) / rlen C t.2.1

noncomputable def gR (C : RankCtx α) (k : ℚ) (L' Q : List α) (t : List α × List α × List α) :
    ℚ :=
  (if Big C k (rpart L' Q t) then 0 else ((rpart L' Q t).length : ℚ)) / rlen C t.2.1

theorem sum_ex_shortN (hC : C.Axioms) {kk m : ℕ} (hkk : 2 * C.τ + 2 ≤ kk) (hm : m ≤ kk)
    {L' Q R' : List α} (sQ : Short C m Q) :
    ∑ t ∈ occs C (kk : ℚ) (L' ++ Q ++ R'), ex C (kk : ℚ) L' Q t ≤
      ((kk : ℚ) + (C.τ + 1)) + ((kk : ℚ) + (C.τ + 1)) + 4 * m := by
  set k : ℚ := (kk : ℚ) with hkdef
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ k := by
    rw [hkdef]; exact_mod_cast (show C.τ + 1 ≤ kk by omega)
  have hk2 : 2 * ((C.τ : ℚ) + 1) ≤ k := by
    rw [hkdef]; exact_mod_cast (show 2 * (C.τ + 1) ≤ kk by omega)
  have hmk : (m : ℚ) ≤ k := by rw [hkdef]; exact_mod_cast hm
  have data : ∀ t ∈ occs C k (L' ++ Q ++ R'), ∃ c ∈ C.Root, FracPower c t.2.1 ∧
      (rlen C t.2.1 : ℚ) = c.length ∧ (0 : ℚ) < c.length ∧ kk * c.length ≤ t.2.1.length ∧
      (mpart L' Q t).length < m * c.length := by
    intro t ht
    obtain ⟨c, hc, hf, hbig⟩ := occ_root hC hk ht
    have hr := rlen_eq hC hc hf (big_heavy hC hk hc hbig)
    have hB := (mem_occs.mp ht).1
    have hmi := mpart_infix hB
    have hfm : FracPower c (mpart L' Q t) := frac_sub hf ⟨lpart L' t, rpart L' Q t,
      (parts_eq L' Q t).symm⟩
    refine ⟨c, hc, hf, by rw [hr], by exact_mod_cast root_pos hC hc,
      nat_le_of_rat (by push_cast; rw [hkdef] at hbig; exact hbig), sQ c hc _ hmi hfm⟩
  have split : ∀ t ∈ occs C k (L' ++ Q ++ R'), ex C k L' Q t = gM C L' Q t + gL C k L' t +
      gR C k L' Q t := by
    intro t ht
    obtain ⟨c, hc, hf, hr, hcp, -, -⟩ := data t ht
    have e := ex_mul hC hk ht hc hf
    unfold gM gL gR
    rw [hr, ← add_div, ← add_div, eq_div_iff hcp.ne']
    exact e
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hM : ∑ t ∈ occs C k (L' ++ Q ++ R'), gM C L' Q t ≤ 4 * m := by
    refine sum_cross_mid (Cross L'.length) (Cross (L' ++ Q).length)
      (cross_card hC hk2 _ _) (cross_card hC hk2 _ _) ?_ ?_ (Nat.cast_nonneg _)
    · intro t ht h1 h2
      obtain ⟨c, hc, hf, hr, hcp, hbig, hlt⟩ := data t ht
      suffices h : (mpart L' Q t).length = 0 by unfold gM; rw [h]; simp
      have hml := mpart_length L' Q t
      have hkc : m * c.length ≤ kk * c.length := Nat.mul_le_mul_right _ hm
      unfold Cross at h1 h2
      simp only [List.length_append] at hml h2 ⊢
      omega
    · intro t ht
      obtain ⟨c, hc, hf, hr, hcp, hbig, hlt⟩ := data t ht
      unfold gM
      rw [hr, div_le_iff₀ hcp]
      exact_mod_cast hlt.le
  have hL : ∑ t ∈ occs C k (L' ++ Q ++ R'), gL C k L' t ≤ k + (C.τ + 1) := by
    refine sum_two_kinds (Cross L'.length) (LH C L') (cross_card hC hk2 _ _)
      (fun a ha b hb h h' => LH.uniq hC ha hb h h') ?_ ?_ ?_ hk (by linarith)
    · intro t ht h1
      obtain ⟨hB, -, hbt⟩ := mem_occs.mp ht
      unfold gL
      by_cases hb : Big C k (lpart L' t)
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        have hll := lpart_length L' t
        unfold Cross at h1
        by_cases hs : L'.length ≤ t.1.length
        · have : (lpart L' t).length = 0 := by omega
          rw [this]; simp
        · exfalso
          have : lpart L' t = t.2.1 := List.take_of_length_le (by omega)
          rw [this] at hb
          exact hb hbt
    · intro t ht _
      obtain ⟨c, hc, hf, hr, hcp, -, -⟩ := data t ht
      obtain ⟨u1, -, -, -⟩ := uncharged_le hC hk ht hc hf
      unfold gL
      rw [hr, div_le_iff₀ hcp]
      exact u1
    · intro t ht h1 hnL
      obtain ⟨c, hc, hf, hr, hcp, -, -⟩ := data t ht
      obtain ⟨-, u2, -, -⟩ := uncharged_le hC hk ht hc hf
      have hsm : ((lpart L' t).length : ℚ) < (C.τ + 1) * c.length := by
        by_contra hn
        push Not at hn
        exact hnL ⟨c, hc, hf, by exact_mod_cast hn, h1.2⟩
      unfold gL
      rw [hr, div_le_iff₀ hcp]
      linarith
  have hR : ∑ t ∈ occs C k (L' ++ Q ++ R'), gR C k L' Q t ≤ k + (C.τ + 1) := by
    refine sum_two_kinds (Cross (L' ++ Q).length) (RH C L' Q) (cross_card hC hk2 _ _)
      (fun a ha b hb h h' => RH.uniq hC ha hb h h') ?_ ?_ ?_ hk (by linarith)
    · intro t ht h1
      obtain ⟨hB, -, hbt⟩ := mem_occs.mp ht
      unfold gR
      by_cases hb : Big C k (rpart L' Q t)
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        have hrl := rpart_length L' Q t
        unfold Cross at h1
        by_cases hs : (L' ++ Q).length ≤ t.1.length
        · exfalso
          have : rpart L' Q t = t.2.1 := by
            unfold rpart; rw [show (L' ++ Q).length - t.1.length = 0 by omega, List.drop_zero]
          rw [this] at hb
          exact hb hbt
        · have : (rpart L' Q t).length = 0 := by omega
          rw [this]; simp
    · intro t ht _
      obtain ⟨c, hc, hf, hr, hcp, -, -⟩ := data t ht
      obtain ⟨-, -, u3, -⟩ := uncharged_le hC hk ht hc hf
      unfold gR
      rw [hr, div_le_iff₀ hcp]
      exact u3
    · intro t ht h1 hnR
      obtain ⟨c, hc, hf, hr, hcp, -, -⟩ := data t ht
      obtain ⟨-, -, -, u4⟩ := uncharged_le hC hk ht hc hf
      have hsm : ((rpart L' Q t).length : ℚ) < (C.τ + 1) * c.length := by
        by_contra hn
        push Not at hn
        exact hnR ⟨c, hc, hf, by exact_mod_cast hn, h1.1⟩
      unfold gR
      rw [hr, div_le_iff₀ hcp]
      linarith
  linarith

end Pts

end S72e

end BurnsideOdd
