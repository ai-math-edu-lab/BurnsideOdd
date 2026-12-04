import BurnsideOdd.Section47d

namespace BurnsideOdd

namespace S47h

open Classical S47 S47d

variable {α : Type*} {C : RankCtx α}

def ComplHigh (C : RankCtx α) (a u v : List α) : Prop :=
  u = (List.replicate C.n a).flatten ++ v ∧ ∃ N, v <+: (List.replicate N a).flatten

def TailC (C : RankCtx α) (a u R Rt : List α) : Prop :=
  ∃ s, s <:+ u ∧ (s = [] ∨ s.length + C.n * a.length < u.length + C.τ * a.length) ∧
    Rt <:+ s ++ R

def ClassifHigh (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → ComplHigh C a u v →
    ((C.n + C.τ) * a.length ≤ u.length → C.can (L ++ v ++ R) = L ++ v ++ R) ∧
    (u.length < (C.n + C.τ) * a.length →
      (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
      (∃ L' Q₁ Q₂ Rt, C.can (L ++ v ++ R) = L' ++ Q₁ ++ Q₂ ++ Rt ∧ L' <+: L ∧
        (∃ D, C.Side D ∧ Q₁ <:+: D) ∧ C.Side Q₂ ∧ TailC C a u R Rt))

structure TurnG (C : RankCtx α) (A B L u R a v : List α) : Prop where
  hA : A = L ++ u ++ R
  can : A ∈ C.Can
  max : C.MaxOcc L u R
  root : a ∈ C.Root
  compl : C.IsCompl a u v ∨ ComplHigh C a u v
  hB : B = C.can (L ++ v ++ R)

theorem ComplHigh.prefix {a u v : List α} (h : ComplHigh C a u v) :
    ∃ N, u <+: (List.replicate N a).flatten := by
  obtain ⟨hu, N, hv⟩ := h
  refine ⟨C.n + N, ?_⟩
  rw [flatten_replicate_add, hu]
  exact (List.prefix_append_right_inj _).mpr hv

theorem ComplHigh.fracPower {a u v : List α} (h : ComplHigh C a u v) : FracPower a u := by
  obtain ⟨N, hN⟩ := h.prefix
  exact ⟨N, hN.isInfix⟩

theorem ComplHigh.fracPower_v {a u v : List α} (h : ComplHigh C a u v) : FracPower a v := by
  obtain ⟨-, N, hN⟩ := h
  exact ⟨N, hN.isInfix⟩

theorem ComplHigh.length {a u v : List α} (h : ComplHigh C a u v) :
    u.length = C.n * a.length + v.length := by
  rw [h.1, List.length_append, length_flatten_replicate]

theorem TurnData.toG {A B L u R a v : List α} (t : TurnData C A B L u R a v) :
    TurnG C A B L u R a v :=
  ⟨t.hA, t.can, t.max, t.root, Or.inl t.compl, t.hB⟩

theorem compl_fracPower {a u v : List α} (h : C.IsCompl a u v ∨ ComplHigh C a u v) :
    FracPower a u := by
  rcases h with h | h
  · exact RankCtx.IsCompl.fracPower h
  · exact h.fracPower

theorem compl_prefix {a u v : List α} (h : C.IsCompl a u v ∨ ComplHigh C a u v) :
    ∃ N, u <+: (List.replicate N a).flatten := by
  rcases h with ⟨w, hw, -⟩ | h
  · exact ⟨C.n, ⟨w, hw⟩⟩
  · exact h.prefix

theorem compl_take {a u v : List α} (h : C.IsCompl a u v ∨ ComplHigh C a u v)
    (hl : a.length ≤ u.length) : u.take a.length = a := by
  obtain ⟨N, hN⟩ := compl_prefix h
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    have := hN.length_le
    simp only [List.replicate_zero, List.flatten_nil, List.length_nil, Nat.le_zero] at this
    rw [this] at hl
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha
    simp
  · have h1 : a <+: (List.replicate N a).flatten := by
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [List.replicate_succ, List.flatten_cons]
      exact List.prefix_append _ _
    have h2 : a <+: u := List.prefix_of_prefix_length_le h1 hN hl
    obtain ⟨t, ht⟩ := h2
    rw [← ht, List.take_left' rfl]

theorem TurnG.det (hC : C.Axioms) {A B B' L u R a a' v v' : List α}
    (t : TurnG C A B L u R a v) (t' : TurnG C A B' L u R a' v')
    (hl : (C.τ + 1) * a.length ≤ u.length) : B = B' := by
  have hlen : a'.length = a.length :=
    hC.root_length_eq t.root t'.root (compl_fracPower t.compl) (compl_fracPower t'.compl) hl
  have hal : a.length ≤ u.length := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hl
  have haa : a' = a := by
    rw [← compl_take t.compl hal, ← compl_take t'.compl (by rw [hlen]; exact hal), hlen]
  subst haa
  have hvv : v = v' := by
    rcases t.compl with ⟨w, hw, hv⟩ | ⟨hu, -⟩ <;> rcases t'.compl with ⟨w', hw', hv'⟩ | ⟨hu', -⟩
    · rw [hv, hv', List.append_cancel_left (hw.trans hw'.symm)]
    · have h1 := congrArg List.length hw
      have h2 := congrArg List.length hu'
      simp only [List.length_append, length_flatten_replicate] at h1 h2
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv0 : v' = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hv, hw0, hv0]
      rfl
    · have h1 := congrArg List.length hw'
      have h2 := congrArg List.length hu
      simp only [List.length_append, length_flatten_replicate] at h1 h2
      have hw0 : w' = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hv', hw0, hv0]
      rfl
    · exact List.append_cancel_left (hu.symm.trans hu')
  rw [t.hB, t'.hB, hvv]

theorem short_frac (hC : C.Axioms) {a y : List α} (ha : a ∈ C.Root) (hf : FracPower a y)
    {k : ℕ} (hk : C.τ + 1 ≤ k) (hl : y.length < k * a.length) : Short C k y := by
  intro c hc x hx hfx
  by_cases h : (C.τ + 1) * c.length ≤ x.length
  · have e := hC.root_length_eq hc ha hfx (frac_sub hf hx) h
    have := hx.length_le
    rw [e] at hl
    omega
  · have : (C.τ + 1) * c.length ≤ k * c.length := Nat.mul_le_mul_right _ hk
    omega

theorem high_decomp (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root) (hf : FracPower c w)
    (hl : C.n * c.length ≤ w.length) :
    ∃ a ∈ C.Root, a.length = c.length ∧ ∃ v, ComplHigh C a w v := by
  have hcl := root_pos hC hc
  obtain ⟨ρ, hρ⟩ := hf.letters
  have hl' : (c.rotate ρ).length = c.length := List.length_rotate _ _
  have hpre : w <+: (List.replicate w.length (c.rotate ρ)).flatten :=
    prefix_pow_of_letters (by rw [hl']; exact hcl) (fun i hi => by rw [hρ i hi, pw_rotate hcl])
  refine ⟨c.rotate ρ, hC.root_rotate c hc ρ, hl', ?_⟩
  generalize c.rotate ρ = a at hl' hpre
  have hnw : C.n ≤ w.length := le_trans (Nat.le_mul_of_pos_right _ hcl) hl
  have h1 : (List.replicate C.n a).flatten <+: (List.replicate w.length a).flatten :=
    TowerFull.pow_prefix_le hnw
  have h2 : (List.replicate C.n a).flatten <+: w :=
    List.prefix_of_prefix_length_le h1 hpre (by rw [length_flatten_replicate, hl']; exact hl)
  obtain ⟨v, hv⟩ := h2
  refine ⟨v, hv.symm, w.length - C.n, ?_⟩
  have e : (List.replicate w.length a).flatten =
      (List.replicate C.n a).flatten ++ (List.replicate (w.length - C.n) a).flatten := by
    rw [← flatten_replicate_add, Nat.add_sub_cancel' hnw]
  have hpre' : (List.replicate C.n a).flatten ++ v <+:
      (List.replicate C.n a).flatten ++ (List.replicate (w.length - C.n) a).flatten := by
    rw [hv, ← e]; exact hpre
  exact (List.prefix_append_right_inj _).mp hpre'

theorem exists_complG (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root) (hf : FracPower c w) :
    ∃ a ∈ C.Root, a.length = c.length ∧ ∃ v, C.IsCompl a w v ∨ ComplHigh C a w v := by
  by_cases h : w.length ≤ C.n * c.length
  · obtain ⟨a, ha, hal, v, hv⟩ := hC.exists_compl hc hf h
    exact ⟨a, ha, hal, v, Or.inl hv⟩
  · obtain ⟨a, ha, hal, v, hv⟩ := high_decomp hC hc hf (by omega)
    exact ⟨a, ha, hal, v, Or.inr hv⟩

theorem compl_high_of_ge {a u v : List α} (h : C.IsCompl a u v ∨ ComplHigh C a u v)
    (hl : C.n * a.length ≤ u.length) : ComplHigh C a u v := by
  rcases h with ⟨w, hw, hv⟩ | h
  · have h1 := congrArg List.length hw
    simp only [List.length_append, length_flatten_replicate] at h1
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    rw [List.append_nil] at hw
    refine ⟨?_, 0, ?_⟩
    · rw [hv, hw]; simp [winv]
    · rw [hv]; exact List.nil_prefix
  · exact h

end S47h

namespace TowerFull

open S47 S47h

variable {m n τ : ℕ} {R : ℕ∞}

theorem classifHigh_zero (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) :
    ClassifHigh (T.toTower.ctxS r S) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  intro a ha L u R v hA hmax hv
  have ha' : (List.replicate n a).flatten ∈ T.Rel (i + 1) := ha
  obtain ⟨hal, -⟩ := T.toTower.root_facts h3 ha'
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  obtain ⟨N, hpre⟩ := hv.prefix
  have hul : u.length = n * a.length + v.length := hv.length
  obtain ⟨hu, N', hvN⟩ := hv
  have hA' : L ++ u ++ R ∈ T.Can i := hA
  constructor
  · intro hbig
    have hbig' : (n + τ) * a.length ≤ u.length := hbig
    have e1 : (n + τ) * a.length = n * a.length + τ * a.length := by ring
    have hvl2 : v.length ≤ N' * a.length := by
      have h := hvN.length_le
      rw [length_flatten_replicate] at h
      exact h
    have hτN : τ ≤ N' := Nat.le_of_mul_le_mul_right (by omega) hal
    have hτv : (List.replicate τ a).flatten <+: v :=
      List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hvN
        (by rw [length_flatten_replicate]; omega)
    have hu' : u = (List.replicate n a).flatten ++ v := hu
    have hA'' : L ++ ((List.replicate n a).flatten ++ v) ++ R ∈ T.Can i := by
      rw [← hu']; exact hA'
    exact (T.lemma_4_25_type1 hi h3 ha' hA'' hτv).2
  · intro _
    have hτu : τ * a.length ≤ u.length := by
      have : τ * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hτn
      omega
    have hcompl : TurnCompl n a u v := Or.inr hu
    rcases T.lemma_4_25_i_gen hi h3 hS hτn (N := N) ha' hA' hmL hmR hpre hτu hcompl with
      ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h⟩ | ⟨L', D₁, D₃', E₃, Rt, h⟩ | ⟨L', E₃, Rt, h⟩
    · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨h.hL, h.hR, h.hv, h.hres, h.hne, h.triD,
        h.triE⟩⟩
    · right
      obtain ⟨D₂, D₃, t, triD, hD₃⟩ := h.triD
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sD : (T.toTower.ctxS (i + 1) S).Side D₃ := ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      have iD : D₃' <:+: D₃ := ⟨[], t, by rw [hD₃, List.nil_append]⟩
      exact ⟨L', D₃', E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres],
        ⟨D₁, h.hL.symm⟩, ⟨D₃, sD, iD⟩, sE, h.tail⟩
    · right
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      exact ⟨L', [], E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp, h.hL,
        ⟨E₃, sE, List.nil_infix⟩, sE, h.tail⟩

end TowerFull

namespace S47h

open Classical S47 S47d

variable {α : Type*} {C : RankCtx α}

theorem turn_high_cases (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hch : ClassifHigh C)
    {L u R a v : List α} (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : ComplHigh C a u v) :
    ((C.n + C.τ + 1) * a.length ≤ u.length ∧ C.can (L ++ v ++ R) = L ++ v ++ R) ∨
    (∃ L' Qa Qb R', C.can (L ++ v ++ R) = L' ++ Qa ++ Qb ++ R' ∧ L' <+: L ∧ R' <:+ R ∧
      Short C C.τ Qa ∧ Short C (2 * C.S + 2 * C.τ) (Qa ++ Qb)) := by
  have hul : u.length = C.n * a.length + v.length := hv.length
  obtain ⟨hT1, hT234⟩ := hch a ha L u R v hA hmax hv
  have hS1 : C.S ≤ C.τ + 1 := by omega
  by_cases hbig : (C.n + C.τ + 1) * a.length ≤ u.length
  · left
    refine ⟨hbig, hT1 ?_⟩
    have : (C.n + C.τ) * a.length ≤ (C.n + C.τ + 1) * a.length := Nat.mul_le_mul_right _ (by omega)
    omega
  right
  have hbig' := Nat.lt_of_not_le hbig
  have e1 : (C.n + C.τ + 1) * a.length = C.n * a.length + (C.τ + 1) * a.length := by ring
  have e2 : (C.n + C.τ) * a.length = C.n * a.length + C.τ * a.length := by ring
  have e3 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  by_cases h1 : (C.n + C.τ) * a.length ≤ u.length
  ·
    refine ⟨L, [], v, R, by rw [hT1 h1]; simp, List.prefix_refl _, List.suffix_refl _,
      short_nil hC hτ1, ?_⟩
    rw [List.nil_append]
    exact (short_frac hC ha hv.fracPower_v le_rfl (by omega)).mono (by omega)
  have hlt := Nat.lt_of_not_le h1
  have hvl : v.length < C.τ * a.length := by omega
  rcases hT234 hlt with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ |
    ⟨L', Q₁, Q₂, Rt, hres, hL', ⟨D, hD, hQ₁⟩, hQ₂, s, hsu, hs, hRt⟩
  ·
    have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
    have sv' : Short C (C.τ + 1) v' :=
      short_frac hC ha (frac_sub hv.fracPower_v hv'v) le_rfl (by have := hv'v.length_le; omega)
    refine ⟨L', D₃, v' ++ E₃, R', by rw [T.hres]; simp [List.append_assoc], ⟨D₁, T.hL.symm⟩,
      ⟨E₂, T.hR.symm⟩, (side_short hC T.side_D₃).mono hS, ?_⟩
    have := ((side_short hC T.side_D₃).append sv').append (side_short hC T.side_E₃)
    rw [← List.append_assoc]
    exact this.mono (by omega)
  ·
    have sQ₁ : Short C C.S Q₁ := (side_short hC hD).infix hQ₁
    have sQ₂ : Short C C.S Q₂ := side_short hC hQ₂
    have hsl : s.length < 2 * C.τ * a.length := by
      rcases hs with hs | hs
      · rw [hs]
        have := root_pos hC ha
        simp only [List.length_nil]
        positivity
      · have : 2 * C.τ * a.length = C.τ * a.length + C.τ * a.length := by ring
        omega
    rcases le_or_gt Rt.length R.length with hle | hlt
    · have hRR : Rt <:+ R := List.suffix_of_suffix_length_le hRt (List.suffix_append s R) hle
      refine ⟨L', Q₁, Q₂, Rt, by rw [hres], hL', hRR, sQ₁.mono hS, ?_⟩
      exact (sQ₁.append sQ₂).mono (by omega)
    · obtain ⟨s', hs'⟩ := List.suffix_of_suffix_length_le (List.suffix_append s R) hRt hlt.le
      obtain ⟨p, hp⟩ := hRt
      have hps : p ++ s' = s := by
        rw [← hs', ← List.append_assoc] at hp
        exact List.append_cancel_right hp
      have hs's : s' <:+ s := ⟨p, hps⟩
      have hfs : FracPower a s' := frac_sub hv.fracPower (hs's.trans hsu).isInfix
      have hs'l : s'.length < 2 * C.τ * a.length := lt_of_le_of_lt hs's.length_le hsl
      have ss' : Short C (2 * C.τ) s' := short_frac hC ha hfs (by omega) hs'l
      refine ⟨L', Q₁, Q₂ ++ s', R, by rw [hres, ← hs']; simp [List.append_assoc], hL',
        List.suffix_refl _, sQ₁.mono hS, ?_⟩
      rw [← List.append_assoc]
      exact ((sQ₁.append sQ₂).append ss').mono (by omega)

theorem sum_ex_long' (hC : C.Axioms) {L' D₃ v' E₃ R' d : List α} {m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ 3 * C.τ + 1) (hm₂ : m₂ ≤ 3 * C.τ + 1)
    (sD : Short C m₁ D₃) (sE : Short C m₂ E₃) (hd : d ∈ C.Root) (hfv : FracPower d v')
    (hlv : (C.τ + 1) * d.length ≤ v'.length) {bV : ℚ} (h0V : 0 ≤ bV)
    (hV : ∀ t ∈ occs C (5 * C.τ + 3) (L' ++ (D₃ ++ v' ++ E₃) ++ R'),
      VC (L' ++ D₃) v' (E₃ ++ R') t → ex C (5 * C.τ + 3) L' (D₃ ++ v' ++ E₃) t ≤ bV) :
    ∑ t ∈ occs C (5 * C.τ + 3) (L' ++ (D₃ ++ v' ++ E₃) ++ R'), ex C (5 * C.τ + 3) L'
      (D₃ ++ v' ++ E₃) t ≤ bV + ((m₁ : ℚ) + C.τ + 1 + (5 * C.τ + 3)) +
        (C.τ + 1 + (m₂ : ℚ) + (5 * C.τ + 3)) := by
  set k : ℚ := 5 * C.τ + 3 with hkdef
  set Q := D₃ ++ v' ++ E₃ with hQ
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hm0 : (0 : ℚ) ≤ m₁ := Nat.cast_nonneg _
  have hm0' : (0 : ℚ) ≤ m₂ := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ k := by rw [hkdef]; linarith
  have hBX : ∀ t ∈ occs C k (L' ++ Q ++ R'),
      L' ++ D₃ ++ v' ++ (E₃ ++ R') = t.1 ++ t.2.1 ++ t.2.2 := by
    intro t ht
    rw [← (mem_occs.mp ht).1, hQ]
    simp [List.append_assoc]
  have facts : ∀ t ∈ occs C k (L' ++ Q ++ R'), ∀ c ∈ C.Root, FracPower c t.2.1 →
      t.2.1.length = (lpart L' t).length + (mpart L' D₃ t).length +
        (mpart (L' ++ D₃) v' t).length + (mpart (L' ++ D₃ ++ v') E₃ t).length +
        (rpart L' Q t).length ∧
      (mpart L' D₃ t).length < m₁ * c.length ∧
      (mpart (L' ++ D₃ ++ v') E₃ t).length < m₂ * c.length ∧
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
    (fun t ht hv => hV t ht hv) ?_ ?_
  · intro t ht hnv hL hR
    obtain ⟨c, hc, hf, hbig⟩ := occ_root hC hk ht
    by_cases hI : t.1.length + t.2.1.length ≤ L'.length ∨ (L' ++ Q).length ≤ t.1.length
    · exact ex_zero hC hk ht hI
    · exfalso
      push Not at hI
      simp only [hQ, List.length_append] at hI
      obtain ⟨f1, f2, f3, -⟩ := facts t ht c hc hf
      obtain ⟨n1, n2⟩ := notV t ht c hc hf hnv
      have hcp := root_pos hC hc
      have hm1c : m₁ * c.length ≤ 3 * (C.τ * c.length) + c.length := by
        have := Nat.mul_le_mul_right c.length hm₁
        have e : (3 * C.τ + 1) * c.length = 3 * (C.τ * c.length) + c.length := by ring
        omega
      have hm2c : m₂ * c.length ≤ 3 * (C.τ * c.length) + c.length := by
        have := Nat.mul_le_mul_right c.length hm₂
        have e : (3 * C.τ + 1) * c.length = 3 * (C.τ * c.length) + c.length := by ring
        omega
      have hbig' : (5 * C.τ + 3) * c.length ≤ t.2.1.length := by
        apply nat_le_of_rat; push_cast; rw [hkdef] at hbig; linarith
      have e5 : (5 * C.τ + 3) * c.length = 5 * (C.τ * c.length) + 3 * c.length := by ring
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
    have q2 : ((mpart L' D₃ t).length : ℚ) < m₁ * c.length := by exact_mod_cast f2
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
    have q2 : ((mpart (L' ++ D₃ ++ v') E₃ t).length : ℚ) < m₂ * c.length := by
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

theorem dsum_window (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hch : ClassifHigh C)
    (hn : 28 * C.τ + 16 ≤ C.n) {P w S a v : List α} (hAc : P ++ w ++ S ∈ C.Can)
    (hM : C.MaxOcc P w S) (ha : a ∈ C.Root) (hv : ComplHigh C a w v)
    (hhi : w.length < (C.n + C.τ + 1) * a.length) :
    dsum C (5 * C.τ + 3) (C.can (P ++ v ++ S)) ≤ dsum C (5 * C.τ + 3) (P ++ w ++ S) - 1 := by
  have hal := root_pos hC ha
  have hap : (0 : ℚ) < a.length := by exact_mod_cast hal
  have hfa : FracPower a w := hv.fracPower
  have hwl : w.length = C.n * a.length + v.length := hv.length
  have h22 : (22 * C.τ + 13) * a.length ≤ w.length := by
    have : (22 * C.τ + 13) * a.length ≤ C.n * a.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hS1 : C.S ≤ C.τ + 1 := by omega
  have e1 : (C.n + C.τ + 1) * a.length = C.n * a.length + (C.τ + 1) * a.length := by ring
  have e2 : (C.n + C.τ) * a.length = C.n * a.length + C.τ * a.length := by ring
  have e3 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  obtain ⟨hT1, hT234⟩ := hch a ha P w S v hAc hM hv
  by_cases hbig : (C.n + C.τ) * a.length ≤ w.length
  ·
    rw [hT1 hbig]
    have hvl : v.length < (C.τ + 1) * a.length := by omega
    have sm : SmallMid C [] v [] := ⟨short_nil hC hτ1, short_frac hC ha hv.fracPower_v le_rfl hvl,
      short_nil hC (by omega), Or.inr (short_nil hC hτ1)⟩
    have h := lemma_4_67_short' hC hM ha hfa h22 (List.prefix_refl P) (List.suffix_refl S) sm
    simpa using h
  have hlt := Nat.lt_of_not_le hbig
  have hvl : v.length < C.τ * a.length := by omega
  rcases hT234 hlt with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ |
    ⟨L', Q₁, Q₂, Rt, hres, hL', ⟨D, hD, hQ₁⟩, hQ₂, s, hsu, hs, hRt⟩
  ·
    have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
    have sm : SmallMid C D₃ v' E₃ := ⟨(side_short hC T.side_D₃).mono hS,
      short_frac hC ha (frac_sub hv.fracPower_v hv'v) le_rfl (by have := hv'v.length_le; omega),
      (side_short hC T.side_E₃).mono hS1, Or.inr ((side_short hC T.side_E₃).mono hS)⟩
    have h := lemma_4_67_short' hC hM ha hfa h22 ⟨D₁, T.hL.symm⟩ ⟨E₂, T.hR.symm⟩ sm
    rw [T.hres]
    simpa [List.append_assoc] using h
  ·
    rw [hres]
    have sQ₁ : Short C C.τ Q₁ := ((side_short hC hD).infix hQ₁).mono hS
    have sQ₂ : Short C C.τ Q₂ := (side_short hC hQ₂).mono hS
    have hsl : s.length < 2 * C.τ * a.length := by
      rcases hs with hs | hs
      · rw [hs]
        simp only [List.length_nil]
        positivity
      · have : 2 * C.τ * a.length = C.τ * a.length + C.τ * a.length := by ring
        omega
    rcases le_or_gt Rt.length S.length with hle | hlt2
    · have hRS : Rt <:+ S := List.suffix_of_suffix_length_le hRt (List.suffix_append s S) hle
      have sm : SmallMid C Q₁ Q₂ [] := ⟨sQ₁, sQ₂.mono (by omega), short_nil hC (by omega),
        Or.inl sQ₂⟩
      have h := lemma_4_67_short' hC hM ha hfa h22 hL' hRS sm
      simpa [List.append_assoc] using h
    obtain ⟨s', hs'⟩ := List.suffix_of_suffix_length_le (List.suffix_append s S) hRt hlt2.le
    obtain ⟨p, hp⟩ := hRt
    have hps : p ++ s' = s := by
      rw [← hs', ← List.append_assoc] at hp
      exact List.append_cancel_right hp
    have hs's : s' <:+ s := ⟨p, hps⟩
    have hfs : FracPower a s' := frac_sub hfa (hs's.trans hsu).isInfix
    have hs'l : s'.length < 2 * C.τ * a.length := lt_of_le_of_lt hs's.length_le hsl
    rw [← hs']
    by_cases hlong : (C.τ + 1) * a.length ≤ s'.length
    swap
    ·
      have sm : SmallMid C Q₁ Q₂ s' := ⟨sQ₁, sQ₂.mono (by omega),
        short_frac hC ha hfs le_rfl (Nat.lt_of_not_le hlong), Or.inl sQ₂⟩
      have h := lemma_4_67_short' hC hM ha hfa h22 hL' (List.suffix_refl S) sm
      simpa [List.append_assoc] using h
    have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
    have hk : (C.τ : ℚ) + 1 ≤ 5 * C.τ + 3 := by linarith
    have hh : (C.τ + 1) * a.length ≤ w.length := by
      have : (C.τ + 1) * a.length ≤ (22 * C.τ + 13) * a.length :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h5 : (5 * C.τ + 3) * a.length ≤ w.length := by
      have : (5 * C.τ + 3) * a.length ≤ (22 * C.τ + 13) * a.length :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hu : Big C (5 * C.τ + 3) w := ⟨a, ha, hfa, by exact_mod_cast h5⟩
    obtain ⟨L₂, hL₂⟩ := hL'
    have h1 := account hC hk (L := P) (u := w) (R := S) (L' := L')
      (Q := (Q₁ ++ Q₂) ++ s' ++ []) (R' := S) (L₂ := L₂) (R₂ := []) hM hu hL₂.symm (by simp)
    rw [meas_eq hC ha hfa hh] at h1
    have sD : Short C (C.S + C.S) (Q₁ ++ Q₂) :=
      ((side_short hC hD).infix hQ₁).append (side_short hC hQ₂)
    have sQ : Short C (C.S + C.S + 2 * C.τ) ((Q₁ ++ Q₂) ++ s' ++ []) := by
      rw [List.append_nil]
      exact sD.append (short_frac hC ha hfs (by omega) hs'l)
    have hb0 : (0 : ℚ) ≤ ((C.S + C.S + 2 * C.τ : ℕ) : ℚ) + 2 * (5 * C.τ + 3) := by positivity
    have h2 := sum_ex_long' hC (m₁ := C.S + C.S) (m₂ := 1) (L' := L') (R' := S) (by omega)
      (by omega) sD (short_nil hC le_rfl) ha hfs hlong hb0 (fun t ht _ => by
        obtain ⟨c, hc, hf, -⟩ := occ_root hC hk ht
        have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
        have e := ex_mul hC hk ht hc hf
        obtain ⟨u1, -, u3, -⟩ := uncharged_le hC hk ht hc hf
        have hB := (mem_occs.mp ht).1
        have hmi := mpart_infix hB
        have hfm : FracPower c (mpart L' ((Q₁ ++ Q₂) ++ s' ++ []) t) :=
          frac_sub hf ⟨lpart L' t, rpart L' _ t, (parts_eq L' _ t).symm⟩
        have hml : ((mpart L' ((Q₁ ++ Q₂) ++ s' ++ []) t).length : ℚ) <
            ((C.S + C.S + 2 * C.τ : ℕ) : ℚ) * c.length := by
          exact_mod_cast sQ c hc _ hmi hfm
        refine (div_lt_of hcp ?_).le
        rw [e]
        nlinarith)
    have e4 : L' ++ Q₁ ++ Q₂ ++ (s' ++ S) = L' ++ ((Q₁ ++ Q₂) ++ s' ++ []) ++ S := by
      simp [List.append_assoc]
    rw [e4]
    have hmeas : (C.n : ℚ) ≤ w.length / a.length := by
      rw [le_div_iff₀ hap]
      exact_mod_cast (by omega : C.n * a.length ≤ w.length)
    have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
    have hn' : (28 * C.τ + 16 : ℚ) ≤ C.n := by exact_mod_cast hn
    push_cast at h2
    linarith

theorem highDescentMid_of (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ)
    (hch : ClassifHigh C) (hn : 28 * C.τ + 16 ≤ C.n) : HighDescentMid C (HighTurn C) := by
  intro A hA P w S c hAw hM hc hf hlo hhi
  obtain ⟨a, ha, hal, v, hv⟩ := high_decomp hC hc hf (by omega)
  refine ⟨C.can (P ++ v ++ S), hC.can_mem _, ⟨P, w, S, a, v, hAw, hA, hM, ha, hv.1, rfl⟩, ?_⟩
  rw [hAw]
  exact dsum_window hC hS hτ1 hch hn (hAw ▸ hA) hM ha hv (by rw [hal]; exact hhi)

theorem step_or_self {μ : ℚ} {X Y : List α}
    (h : Step C μ (fun A B => HighTurn C A B ∨ HighTurn C A B) X Y) :
    Step C μ (HighTurn C) X Y :=
  h.imp id (fun h' => h'.elim id id)

theorem cor_4_72_full (hC : C.Axioms) (hS : C.S ≤ C.τ) (hS1 : 1 ≤ C.S) (hcl : Classif C)
    (hch : ClassifHigh C) (hτ5 : 5 ≤ C.τ) (hn : 32 * C.τ + 6 ≤ C.n) {A : List α}
    (hA : A ∈ C.Can) :
    ∃ A', A' ∈ SCan C (lam C) ∧
      Relation.ReflTransGen (fun X Y => Step C ((C.n : ℚ) / 2 + 9 * C.τ) (HighTurn C) X Y ∨
        Step471 C ((C.n : ℚ) / 2 + 9 * C.τ) (lam C) X Y) A A' := by
  obtain ⟨A', hA', hr⟩ := cor_4_72_mid hC hS hS1 hcl hτ5 hn
    (highDescentMid_of hC hS (by omega) hch (by omega)) hA
  exact ⟨A', hA', rtg_mono (fun _ _ h => h.imp step_or_self id) hr⟩

theorem cor_4_72_full_form (hC : C.Axioms) (hS : C.S ≤ C.τ) (hS1 : 1 ≤ C.S) (hcl : Classif C)
    (hch : ClassifHigh C) (hτ5 : 5 ≤ C.τ) (hn : 32 * C.τ + 6 ≤ C.n) {A : List α}
    (hA : A ∈ C.Can) :
    ∃ A', A' ∈ SCan C (lam C) ∧
      (QuotientGroup.mk (C.cls A) : C.G ⧸ RelR C) = QuotientGroup.mk (C.cls A') := by
  obtain ⟨A', hA', hr⟩ := cor_4_72_full hC hS hS1 hcl hch hτ5 hn hA
  refine ⟨A', hA', cls_eq_of_rtg (fun X Y h => ?_) hr⟩
  rcases h with (⟨L, u, R, a, v, t, -⟩ | h) | h
  · exact turn_cls_eq hC t
  · exact h.cls_eq hC
  · exact h.cls_eq hC

end S47h

namespace TowerFull

open S47 S47d S47h

variable {m n τ : ℕ} {R : ℕ∞}

theorem cor_4_72_tower (T : TowerFull m n τ 0 R) (r : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hτ5 : 5 ≤ τ) (hn : 32 * τ + 6 ≤ n)
    (hspec : T.toTower.RelSpecAt r) {A : Wd m} (hA : A ∈ T.Can (r - 1)) :
    ∃ A', A' ∈ SCan (T.toTower.ctxS r τ) (lam (T.toTower.ctxS r τ)) ∧
      (QuotientGroup.mk ((T.toTower.ctxS r τ).cls A) : (T.toTower.ctxS r τ).G ⧸
        RelR (T.toTower.ctxS r τ)) = QuotientGroup.mk ((T.toTower.ctxS r τ).cls A') := by
  obtain ⟨hC, hcl, hS⟩ := T.s47_hyps r hr hR (by omega) (by omega) (by omega) hspec
  have hch := T.classifHigh_zero r τ hr hR (T.ih3At_of_relSpec hspec hR (by omega) hr) (by omega)
  exact cor_4_72_full_form hC hS (show 1 ≤ τ by omega) hcl hch hτ5 hn hA

end TowerFull

end BurnsideOdd
