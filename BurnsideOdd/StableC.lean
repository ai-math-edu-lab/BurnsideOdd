import BurnsideOdd.StableB

namespace BurnsideOdd

namespace Stb

open RankCtx

variable {α ι : Type*}

section Upd

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem upd_left (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ Ml b : List α}
    (hL' : L' = (P₁ ++ x ++ k) ++ Ml) (hkne : k ≠ [])
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hyS' : y ++ S₁ = Ml ++ (D₁ ++ (u ++ R)))
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1) :
    ∃ y' S', Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧ C.MaxOcc P₁ (x ++ k ++ y') S' ∧
      y'.length < y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      y.length < y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      ∃ ov, ov < (C.τ + 1) * a.length ∧
        (P₁ ++ x ++ k ++ y').length ≤ (L' ++ D₃).length + ov := by
  have hbl := (hC.root_primitive b hb).length_pos
  have hal := (hC.root_primitive a ha).length_pos
  have hpos : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hbl
  have hposa : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hL'l := congrArg List.length hL'
  simp only [List.length_append] at hL'l
  have main : ∀ X, y = Ml ++ X → D₁ ++ (u ++ R) = X ++ S₁ →
      ∃ y' S', Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧ C.MaxOcc P₁ (x ++ k ++ y') S' ∧
        y'.length < y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        y.length < y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ∃ ov, ov < (C.τ + 1) * a.length ∧
          (P₁ ++ x ++ k ++ y').length ≤ (L' ++ D₃).length + ov := by
    intro X hyX hXS
    have hno : ∀ as, X = (D₁ ++ u) ++ as → R = as ++ S₁ → False := by
      intro as hXa hRa
      have hfr : C.IsFrac ((x ++ k ++ Ml ++ D₁) ++ u ++ as) := by
        have e : (x ++ k ++ Ml ++ D₁) ++ u ++ as = x ++ k ++ y := by
          rw [hyX, hXa]
          simp [List.append_assoc]
        rw [e]
        exact hM.1
      have hLe : L = P₁ ++ (x ++ k ++ Ml ++ D₁) := by
        rw [T.hL, hL']
        simp [List.append_assoc]
      have h0 := (hmax.2 (x ++ k ++ Ml ++ D₁) as P₁ S₁ hLe hRa hfr).1
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact hkne (List.eq_nil_of_length_eq_zero (by omega))
    have hXS' : (D₁ ++ u) ++ R = X ++ S₁ := by
      rw [List.append_assoc]
      exact hXS
    rcases List.append_eq_append_iff.mp hXS' with ⟨as, hXa, hRa⟩ | ⟨U', hDu, hS₁U⟩
    · exact (hno as hXa hRa).elim
    · by_cases hU' : U' = []
      · exfalso
        apply hno []
        · rw [hU'] at hDu
          simpa using hDu.symm
        · rw [hS₁U, hU']
          simp
      · have hL'' : L' = P₁ ++ (x ++ k ++ Ml) := by
          rw [hL']
          simp [List.append_assoc]
        have e : (x ++ k ++ Ml) ++ X = x ++ k ++ y := by
          rw [hyX]
          simp [List.append_assoc]
        have hz : C.MaxOcc P₁ ((x ++ k ++ Ml) ++ X) (U' ++ R) := by
          rw [e, ← hS₁U]
          exact hM
        have hzb' : FracPower b ((x ++ k ++ Ml) ++ X) := by
          rw [e]
          exact hzb
        have hlen : (C.τ + 1) * b.length ≤ (x ++ k ++ Ml).length := by
          simp only [List.length_append]
          omega
        obtain ⟨hXlen, Y, S', hB, hMn, hall⟩ :=
          hC.lemma_4_44_left ha hA hmax hv h1 h2 T hv' hL'' hDu hU' hz hb hzb' hlen hSle
        obtain ⟨c, hc, hcf⟩ := hMn.1
        obtain ⟨hcl, hYlen⟩ := hall c hc hcf
        have hz'c : C.S * c.length ≤ (x ++ k ++ Ml).length := by
          rw [hcl]
          have h3 : C.S * b.length ≤ (C.τ + 1) * b.length :=
            Nat.mul_le_mul_right _ hSle
          omega
        have hposn := hC.corr_end ha hA hmax hv h1 h2 T hv' hL'' hB hcf hc hz'c
        have hyl : y.length = Ml.length + X.length := by rw [hyX, List.length_append]
        have hMn2 : C.MaxOcc P₁ (x ++ k ++ (Ml ++ Y)) S' := by
          have e2 : x ++ k ++ (Ml ++ Y) = (x ++ k ++ Ml) ++ Y := by
            simp [List.append_assoc]
          rw [e2]
          exact hMn
        refine ⟨Ml ++ Y, S', by rw [hB]; simp [List.append_assoc], hMn2, by
          rw [List.length_append]; omega, by rw [List.length_append]; omega, ?_⟩
        rcases hposn with ⟨bs, hD₃⟩ | ⟨as, ds, hYa, hv'eq, hds⟩
        · refine ⟨0, hposa, ?_⟩
          have hl := congrArg List.length hD₃
          simp only [List.length_append] at hl ⊢
          omega
        · refine ⟨as.length, ?_, ?_⟩
          · have hS' : S' = ds ++ (E₃ ++ R') := by
              have h0 := hB
              rw [hYa, hv'eq] at h0
              have h3 : (D₃ ++ as) ++ (ds ++ (E₃ ++ R')) = (D₃ ++ as) ++ S' := by
                simpa [List.append_assoc] using h0
              exact (List.append_cancel_left h3).symm
            have hMn' : C.MaxOcc P₁ ((x ++ k ++ Ml ++ D₃) ++ as) (ds ++ (E₃ ++ R')) := by
              have e3 : (x ++ k ++ Ml ++ D₃) ++ as = x ++ k ++ (Ml ++ Y) := by
                rw [hYa]
                simp [List.append_assoc]
              rw [e3, ← hS']
              exact hMn2
            obtain ⟨c', hc', hcf'⟩ := hMn'.1
            have hvo : FracPower (winv C.inv a) (as ++ ds) := by
              rw [← hv'eq]
              exact hfv'
            have h3 := (hC.overlap_lt hMn' hds hc' hcf' hc₀ hvo).2
            have h4 : (C.τ + 1) * min c'.length (winv C.inv a).length ≤
                (C.τ + 1) * (winv C.inv a).length := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
            have h5 : (C.τ + 1) * (winv C.inv a).length = (C.τ + 1) * a.length := by rw [hc₀l]
            omega
          · rw [hYa]
            simp only [List.length_append]
            omega
  rcases List.append_eq_append_iff.mp hyS' with ⟨B, hMlB, hS₁⟩ | ⟨X, hyX, hXS⟩
  · by_cases hB : B = []
    · exact main [] (by simp [hMlB, hB]) (by simp [hS₁, hB])
    · have hM' : C.MaxOcc P₁ (x ++ k ++ y) (B ++ (D₃ ++ v' ++ E₃ ++ R')) := by
        rw [hS₁] at hM
        exact hM.change_right hB
      refine ⟨y, B ++ (D₃ ++ v' ++ E₃ ++ R'), by rw [hMlB]; simp [List.append_assoc], hM',
        by omega, by omega, 0, hposa, ?_⟩
      have hl := congrArg List.length hMlB
      simp only [List.length_append] at hl ⊢
      omega
  · exact main X hyX hXS

theorem upd_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ Mr b : List α}
    (hR' : R' = Mr ++ (k ++ y ++ S₁)) (hkne : k ≠ [])
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hPx' : P₁ ++ x = ((L ++ u) ++ E₂) ++ Mr)
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1) :
    ∃ P' x', (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧ C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
      x'.length < x.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      x.length < x'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      ∃ ov, ov < (C.τ + 1) * a.length ∧ (L' ++ D₃ ++ v').length ≤ P'.length + ov := by
  have hbl := (hC.root_primitive b hb).length_pos
  have hal := (hC.root_primitive a ha).length_pos
  have hpos : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hbl
  have hposa : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hR : R = E₂ ++ Mr ++ (k ++ y ++ S₁) := by
    rw [T.hR, hR']
    simp [List.append_assoc]
  have main : ∀ X, x = X ++ Mr → P₁ ++ X = (L ++ u) ++ E₂ →
      ∃ P' x', (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧ C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
        x'.length < x.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        x.length < x'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ∃ ov, ov < (C.τ + 1) * a.length ∧ (L' ++ D₃ ++ v').length ≤ P'.length + ov := by
    intro X hxX hPX
    have hno : ∀ as, L = P₁ ++ as → X = as ++ (u ++ E₂) → False := by
      intro as hLa hXa
      have hfr : C.IsFrac (as ++ u ++ (E₂ ++ Mr ++ k ++ y)) := by
        have e : as ++ u ++ (E₂ ++ Mr ++ k ++ y) = x ++ k ++ y := by
          rw [hxX, hXa]
          simp [List.append_assoc]
        rw [e]
        exact hM.1
      have hRe : R = (E₂ ++ Mr ++ k ++ y) ++ S₁ := by
        rw [hR]
        simp [List.append_assoc]
      have h0 := (hmax.2 as (E₂ ++ Mr ++ k ++ y) P₁ S₁ hLa hRe hfr).2
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact hkne (List.eq_nil_of_length_eq_zero (by omega))
    have hPX' : P₁ ++ X = L ++ (u ++ E₂) := by
      rw [hPX]
      simp [List.append_assoc]
    rcases List.append_eq_append_iff.mp hPX' with ⟨as, hLa, hXa⟩ | ⟨U', hP₁U, hUE⟩
    · exact (hno as hLa hXa).elim
    · by_cases hU' : U' = []
      · exfalso
        apply hno []
        · rw [hP₁U, hU']
          simp
        · rw [hU'] at hUE
          simpa using hUE.symm
      · have hR'' : R' = (Mr ++ k ++ y) ++ S₁ := by
          rw [hR']
          simp [List.append_assoc]
        have e : X ++ (Mr ++ k ++ y) = x ++ k ++ y := by
          rw [hxX]
          simp [List.append_assoc]
        have hz : C.MaxOcc (L ++ U') (X ++ (Mr ++ k ++ y)) S₁ := by
          rw [e, ← hP₁U]
          exact hM
        have hzb' : FracPower b (X ++ (Mr ++ k ++ y)) := by
          rw [e]
          exact hzb
        have hlen : (C.τ + 1) * b.length ≤ (Mr ++ k ++ y).length := by
          simp only [List.length_append]
          omega
        obtain ⟨hXlen, P', Y, hB, hMn, hall⟩ :=
          hC.lemma_4_44_right ha hA hmax hv h1 h2 T hv' hR'' hUE hU' hz hb hzb' hlen hSle
        obtain ⟨c, hc, hcf⟩ := hMn.1
        obtain ⟨hcl, hYlen⟩ := hall c hc hcf
        have hz'c : C.S * c.length ≤ (Mr ++ k ++ y).length := by
          rw [hcl]
          have h3 : C.S * b.length ≤ (C.τ + 1) * b.length :=
            Nat.mul_le_mul_right _ hSle
          omega
        have hposn := hC.corr_start ha hA hmax hv h1 h2 T hv' hR'' hB hcf hc hz'c
        have hxl : x.length = X.length + Mr.length := by rw [hxX, List.length_append]
        have hMn2 : C.MaxOcc P' ((Y ++ Mr) ++ k ++ y) S₁ := by
          have e2 : (Y ++ Mr) ++ k ++ y = Y ++ (Mr ++ k ++ y) := by
            simp [List.append_assoc]
          rw [e2]
          exact hMn
        have hB' : (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ (Y ++ Mr) := by
          rw [hB]
          simp [List.append_assoc]
        refine ⟨P', Y ++ Mr, hB', hMn2, by rw [List.length_append]; omega,
          by rw [List.length_append]; omega, ?_⟩
        have hB2 : L' ++ D₃ ++ v' ++ E₃ = P' ++ Y := by
          have h3 : (L' ++ D₃ ++ v' ++ E₃) ++ Mr = (P' ++ Y) ++ Mr := by
            rw [hB']
            simp [List.append_assoc]
          exact List.append_cancel_right h3
        rcases hposn with ⟨as, hE₃⟩ | ⟨cs, bs, hYb, hv'eq, hcs⟩
        · refine ⟨0, hposa, ?_⟩
          have hl := congrArg List.length hB2
          have hl2 := congrArg List.length hE₃
          simp only [List.length_append] at hl hl2 ⊢
          omega
        · refine ⟨bs.length, ?_, ?_⟩
          · have hP' : P' = (L' ++ D₃) ++ cs := by
              have h0 := hB2
              rw [hYb, hv'eq] at h0
              have h3 : ((L' ++ D₃) ++ cs) ++ (bs ++ E₃) = P' ++ (bs ++ E₃) := by
                simpa [List.append_assoc] using h0
              exact (List.append_cancel_right h3).symm
            have hMn' : C.MaxOcc ((L' ++ D₃) ++ cs) (bs ++ (E₃ ++ Mr ++ k ++ y)) S₁ := by
              have e3 : bs ++ (E₃ ++ Mr ++ k ++ y) = (Y ++ Mr) ++ k ++ y := by
                rw [hYb]
                simp [List.append_assoc]
              rw [e3, ← hP']
              exact hMn2
            obtain ⟨c', hc', hcf'⟩ := hMn'.1
            have hvo : FracPower (winv C.inv a) (cs ++ bs) := by
              rw [← hv'eq]
              exact hfv'
            have h3 := (hC.overlap_lt_left hMn' hcs hc' hcf' hc₀ hvo).2
            have h4 : (C.τ + 1) * min c'.length (winv C.inv a).length ≤
                (C.τ + 1) * (winv C.inv a).length := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
            have h5 : (C.τ + 1) * (winv C.inv a).length = (C.τ + 1) * a.length := by rw [hc₀l]
            omega
          · have hl := congrArg List.length hB2
            have hl2 := congrArg List.length hv'eq
            have hl3 := congrArg List.length hYb
            simp only [List.length_append] at hl hl2 hl3 ⊢
            omega
  rcases List.append_eq_append_iff.mp hPx' with ⟨as, hLas, hxas⟩ | ⟨B, hP₁B, hMrB⟩
  · exact main as hxas hLas.symm
  · by_cases hB : B = []
    · exact main [] (by simp [hMrB, hB]) (by simp [hP₁B, hB])
    · have hM' : C.MaxOcc ((L' ++ D₃ ++ v' ++ E₃) ++ B) (x ++ k ++ y) S₁ := by
        rw [hP₁B] at hM
        exact hM.change_left hB
      refine ⟨(L' ++ D₃ ++ v' ++ E₃) ++ B, x, by rw [hMrB]; simp [List.append_assoc], hM',
        by omega, by omega, 0, hposa, ?_⟩
      simp only [List.length_append]
      omega

theorem upd_left_iso (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {P₁ z S₁ W : List α}
    (hiso : L = (P₁ ++ z) ++ W) (hW : IsoWord C W) (hM : C.MaxOcc P₁ z S₁)
    (hS₁ : S₁ = W ++ (u ++ R)) :
    ∃ M', L' = (P₁ ++ z) ++ M' ∧ C.MaxOcc P₁ z (M' ++ (D₃ ++ v' ++ E₃ ++ R')) := by
  obtain ⟨c, hc, hci⟩ := hW
  have T' := T
  rw [hiso] at T'
  have hfc : FracPower c (List.replicate C.τ c).flatten := ⟨C.τ, List.infix_refl _⟩
  have hlen : C.S * c.length ≤ (List.replicate C.τ c).flatten.length := by
    rw [length_flatten_replicate]
    exact Nat.mul_le_mul_right _ hSτ
  obtain ⟨M', hM'ne, hWM, hL'⟩ := hC.isolated_left T' hc hfc hci hlen
  refine ⟨M', hL', ?_⟩
  have h0 : C.MaxOcc P₁ z (M' ++ (D₁ ++ (u ++ R))) := by
    rw [hS₁, hWM] at hM
    simpa [List.append_assoc] using hM
  exact h0.change_right hM'ne

theorem upd_right_iso (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {P₁ z S₁ W : List α}
    (hiso : P₁ = (L ++ u) ++ W) (hW : IsoWord C W) (hM : C.MaxOcc P₁ z S₁)
    (hR : R = W ++ (z ++ S₁)) :
    ∃ M', R' = M' ++ (z ++ S₁) ∧ C.MaxOcc ((L' ++ D₃ ++ v' ++ E₃) ++ M') z S₁ := by
  obtain ⟨c, hc, hci⟩ := hW
  have T' := T
  rw [hR] at T'
  have hfc : FracPower c (List.replicate C.τ c).flatten := ⟨C.τ, List.infix_refl _⟩
  have hlen : C.S * c.length ≤ (List.replicate C.τ c).flatten.length := by
    rw [length_flatten_replicate]
    exact Nat.mul_le_mul_right _ hSτ
  obtain ⟨M', hM'ne, hWM, hR'⟩ := hC.isolated_right T' hc hfc hci hlen
  refine ⟨M', hR', ?_⟩
  have h0 : C.MaxOcc ((L ++ u ++ E₂) ++ M') z S₁ := by
    rw [hiso, hWM] at hM
    simpa [List.append_assoc] using hM
  exact h0.change_left hM'ne

end Upd

structure TurnData (C : RankCtx α) (pre g k G rest : List α) where
  P₁ : List α
  x : List α
  y : List α
  S₁ : List α
  c : List α
  v : List α
  L' : List α
  D₁ : List α
  D₂ : List α
  D₃ : List α
  v' : List α
  E₁ : List α
  E₂ : List α
  E₃ : List α
  R' : List α
  H₁ : List α
  H₂ : List α
  hP : pre ++ g = P₁ ++ x
  hS : G ++ rest = y ++ S₁
  hM : C.MaxOcc P₁ (x ++ k ++ y) S₁
  hc : c ∈ C.Root
  hv : C.IsCompl c (x ++ k ++ y) v
  hk : (C.τ + 1) * c.length ≤ k.length
  T : C.Type2 P₁ S₁ v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
  hL' : L' = pre ++ H₁
  hR' : R' = H₂ ++ rest

theorem TurnA.data {C : RankCtx α} {pre g k G rest : List α} (h : TurnA C pre g k G rest) :
    Nonempty (TurnData C pre g k G rest) := by
  obtain ⟨P₁, x, y, S₁, c, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', H₁, H₂, hP, hS, hM, hc, hv,
    hk, T, hL', hR'⟩ := h
  exact ⟨⟨P₁, x, y, S₁, c, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', H₁, H₂, hP, hS, hM, hc, hv,
    hk, T, hL', hR'⟩⟩

namespace TurnData

variable {C : RankCtx α} {pre g k G rest : List α}

def H (d : TurnData C pre g k G rest) : List α := d.H₁ ++ d.D₃ ++ d.v' ++ d.E₃ ++ d.H₂

theorem turn (hC : C.Axioms) (d : TurnData C pre g k G rest) :
    C.turnAt (pre ++ g) k (G ++ rest) = pre ++ d.H ++ rest := by
  have e := hC.turnAt_eq ⟨d.hP, d.hS, d.hM, d.hc, d.hv⟩ d.hc
    (fracPower_core (IsCompl.fracPower d.hv)) d.hk
  rw [e, d.T.hres, d.hL', d.hR']
  simp [H, List.append_assoc]

theorem word_new (d : TurnData C pre g k G rest) :
    pre ++ d.H ++ rest = d.L' ++ d.D₃ ++ d.v' ++ d.E₃ ++ d.R' := by
  rw [d.hL', d.hR']
  simp [H, List.append_assoc]

theorem hG (d : TurnData C pre g k G rest) : G = d.y ++ (d.E₂ ++ d.H₂) := by
  have h1 : d.S₁ = (d.E₂ ++ d.H₂) ++ rest := by
    rw [d.T.hR, d.hR']
    simp [List.append_assoc]
  have h2 : G ++ rest = (d.y ++ (d.E₂ ++ d.H₂)) ++ rest := by
    rw [d.hS, h1]
    simp [List.append_assoc]
  exact List.append_cancel_right h2

theorem hg (d : TurnData C pre g k G rest) : g = (d.H₁ ++ d.D₁) ++ d.x := by
  have h1 : d.P₁ = pre ++ (d.H₁ ++ d.D₁) := by
    rw [d.T.hL, d.hL']
    simp [List.append_assoc]
  have h2 : pre ++ g = pre ++ ((d.H₁ ++ d.D₁) ++ d.x) := by
    rw [d.hP, h1]
    simp [List.append_assoc]
  exact List.append_cancel_left h2

theorem word_old (d : TurnData C pre g k G rest) :
    pre ++ g ++ k ++ G ++ rest = d.P₁ ++ (d.x ++ k ++ d.y) ++ d.S₁ := by
  have e : pre ++ g ++ k ++ G ++ rest = (pre ++ g) ++ k ++ (G ++ rest) := by
    simp [List.append_assoc]
  rw [e, d.hP, d.hS]
  simp [List.append_assoc]

theorem remainder (hC : C.Axioms) (hSτ : C.S ≤ C.τ) (d : TurnData C pre g k G rest) {K : ℕ}
    (hbud : (d.x ++ k ++ d.y).length + (4 * C.τ + 1 + K * (2 * C.τ + 1)) * d.c.length ≤
      C.n * d.c.length) :
    (2 * C.τ + 1 + K * (2 * C.τ + 1)) * d.c.length ≤ d.v'.length ∧
      (C.τ + 1) * d.c.length ≤ d.v'.length ∧
      C.τ * d.c.length ≤ (d.x ++ k ++ d.y).length ∧
      (d.x ++ k ++ d.y).length < C.n * d.c.length := by
  have hcost := hC.cost_remainder d.hc d.hv d.T
  have hl := d.hv.length
  have hS := Nat.mul_le_mul_right d.c.length hSτ
  have e1 : (4 * C.τ + 1 + K * (2 * C.τ + 1)) * d.c.length =
      (2 * C.τ + 1 + K * (2 * C.τ + 1)) * d.c.length + 2 * (C.τ * d.c.length) := by ring
  have e2 : (2 * C.τ + 1 + K * (2 * C.τ + 1)) * d.c.length =
      (C.τ + 1) * d.c.length + (C.τ * d.c.length + K * (2 * C.τ + 1) * d.c.length) := by ring
  have hkl : k.length ≤ (d.x ++ k ++ d.y).length := by simp only [List.length_append]; omega
  have e3 : (C.τ + 1) * d.c.length = C.τ * d.c.length + d.c.length := by ring
  have hv'ne := d.T.hne
  have hv'pos : 0 < d.v'.length := List.length_pos_of_ne_nil hv'ne
  have hvl : d.v'.length ≤ d.v.length := by
    rw [d.T.hv]
    simp only [List.length_append]
    omega
  refine ⟨by omega, by omega, by have := d.hk; omega, by omega⟩

end TurnData

theorem occ_mk [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b pre g G : List α}
    {U V : List (ι × List α × List α)} (hm : ∀ e ∈ U, e.1 ≠ m)
    (h1 : pre ++ g ++ flat U = P ++ x) (h3 : G ++ flat V = y ++ S)
    (hM : C.MaxOcc P (x ++ k ++ y) S) (hb : b ∈ C.Root) (hf : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) :
    OccAux C m P x k y S b pre g (U ++ (m, k, G) :: V) := by
  rw [occAux_split U _ pre g hm, occAux_head]
  exact ⟨by rw [preAt_gapAt]; exact h1, rfl, h3, hM, hb, hf, hk⟩

theorem step_first [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {s : TState ι α} {i : ι}
    {k G : List α} {t₂ : List (ι × List α × List α)} (ht : s.tail = (i, k, G) :: t₂)
    (d : TurnData C [] s.head k G (flat t₂)) : s.step C i = ⟨d.H, t₂⟩ := by
  unfold TState.step
  rw [ht, stepAux_head]
  have hgap : gapOf C [] s.head k G t₂ = d.H := by
    unfold gapOf
    rw [d.turn hC, drop_take_mid]
  rw [hgap]

theorem step_after [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {s : TState ι α} {i p : ι}
    (hpi : p ≠ i) {kp Gp k G : List α} {t₀ t₂ : List (ι × List α × List α)}
    (ht : s.tail = t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂) (hnot : ∀ q ∈ t₀, q.1 ≠ i)
    (d : TurnData C (preAt [] s.head (t₀ ++ [(p, kp, Gp)])) (gapAt s.head (t₀ ++ [(p, kp, Gp)]))
      k G (flat t₂)) :
    s.step C i = ⟨s.head, t₀ ++ (p, kp, d.H) :: t₂⟩ := by
  unfold TState.step
  rw [ht, stepAux_split C hpi kp Gp k G t₂ t₀ [] s.head hnot]
  have hX : preAt [] s.head (t₀ ++ [(p, kp, Gp)]) = preAt [] s.head t₀ ++ gapAt s.head t₀ ++ kp :=
    preAt_concat _ _ _ _ _ _
  have hY : gapAt s.head (t₀ ++ [(p, kp, Gp)]) = Gp := gapAt_concat _ _ _ _ _
  have e : C.turnAt ((preAt [] s.head t₀ ++ gapAt s.head t₀ ++ kp) ++ Gp) k (G ++ flat t₂) =
      (preAt [] s.head t₀ ++ gapAt s.head t₀ ++ kp) ++ d.H ++ flat t₂ := by
    have e1 : C.turnAt ((preAt [] s.head t₀ ++ gapAt s.head t₀ ++ kp) ++ Gp) k (G ++ flat t₂) =
        C.turnAt (preAt [] s.head (t₀ ++ [(p, kp, Gp)]) ++ gapAt s.head (t₀ ++ [(p, kp, Gp)])) k
          (G ++ flat t₂) := by rw [hX, hY]
    rw [e1, d.turn hC]
    exact congrArg (fun z => z ++ d.H ++ flat t₂) hX
  have hgap : gapOf C (preAt [] s.head t₀ ++ gapAt s.head t₀ ++ kp) Gp k G t₂ = d.H := by
    unfold gapOf
    rw [e, drop_take_mid]
  rw [hgap]

theorem occ_before_core [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι} {h : List α}
    {a₁ Y Zo Zn : List (ι × List α × List α)} {a n n' : ι} {ka Ga kn Go Gn : List α}
    (hsol : SolA C l [] h (a₁ ++ (a, ka, Ga) :: (Y ++ (n, kn, Go) :: Zo)))
    (hal : a ∈ l) (hkn : kn ≠ []) (hna : ∀ e ∈ a₁, e.1 ≠ a) {P x y S b : List α}
    (hold : OccAux C a P x ka y S b [] h (a₁ ++ (a, ka, Ga) :: (Y ++ (n, kn, Go) :: Zo))) :
    ∃ S', OccAux C a P x ka y S' b [] h (a₁ ++ (a, ka, Ga) :: (Y ++ (n', kn, Gn) :: Zn)) := by
  obtain ⟨e1, -, e3, eM, eb, ef, ek⟩ := occAux_at hna hold
  have hA := solA_split _ _ _ _ hsol
  simp only [SolA] at hA
  obtain ⟨P₁, x₁, y₁, N, c, v, hP, hGa, hM, hc, hv, hk⟩ := (hA.2.1 hal).right_end
  obtain ⟨hx, hy⟩ := hC.maxOcc_unique eM hM (by rw [← e1, ← hP, preAt_gapAt])
    (by rw [← e3, hGa]; simp [List.append_assoc]) eb (fracPower_core ef) ek
  subst hx hy
  have h4 : y ++ S = y ++ ((N ++ flat Y ++ kn) ++ (Go ++ flat Zo)) := by
    rw [← e3, hGa, flat_append]
    simp [flat, List.append_assoc]
  have hS := List.append_cancel_left h4
  have hM' : C.MaxOcc P (x ++ ka ++ y) ((N ++ flat Y ++ kn) ++ (Gn ++ flat Zn)) := by
    rw [hS] at eM
    exact eM.change_right (by simp [hkn])
  refine ⟨(N ++ flat Y ++ kn) ++ (Gn ++ flat Zn), occ_mk hna (by simpa using e1) ?_ hM' eb ef ek⟩
  rw [hGa, flat_append]
  simp [flat, List.append_assoc]

theorem occ_after_core [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {ho hn : List α} {Xo Xn b₂ : List (ι × List α × List α)} {a cl : ι} {kc Gc ka Ga : List α}
    (hsol : SolA C l [] ho (Xo ++ (cl, kc, Gc) :: (a, ka, Ga) :: b₂))
    (hal : a ∈ l) (hkc : kc ≠ []) (hna : ∀ e ∈ Xo ++ [(cl, kc, Gc)], e.1 ≠ a)
    (hna' : ∀ e ∈ Xn ++ [(cl, kc, Gc)], e.1 ≠ a) {P x y S b : List α}
    (hold : OccAux C a P x ka y S b [] ho (Xo ++ (cl, kc, Gc) :: (a, ka, Ga) :: b₂)) :
    ∃ P', OccAux C a P' x ka y S b [] hn (Xn ++ (cl, kc, Gc) :: (a, ka, Ga) :: b₂) := by
  have eo : Xo ++ (cl, kc, Gc) :: (a, ka, Ga) :: b₂ = (Xo ++ [(cl, kc, Gc)]) ++ (a, ka, Ga) :: b₂ := by
    simp
  have en : Xn ++ (cl, kc, Gc) :: (a, ka, Ga) :: b₂ = (Xn ++ [(cl, kc, Gc)]) ++ (a, ka, Ga) :: b₂ := by
    simp
  rw [eo] at hsol hold
  rw [en]
  obtain ⟨e1, -, e3, eM, eb, ef, ek⟩ := occAux_at hna hold
  have hA := solA_split _ _ _ _ hsol
  simp only [SolA] at hA
  rw [preAt_concat, gapAt_concat] at hA
  obtain ⟨x₁, y₁, S₁, N, c, v, hg, hS, hM, hc, hv, hk⟩ := (hA.2.1 hal).left_end
  have hPx : P ++ x = (preAt [] ho Xo ++ gapAt ho Xo ++ kc ++ N) ++ x₁ := by
    rw [← e1, ← preAt_gapAt, preAt_concat, gapAt_concat, hg]
    simp [List.append_assoc]
  obtain ⟨hx, hy⟩ := hC.maxOcc_unique eM hM hPx (by rw [← e3, hS]) eb (fracPower_core ef) ek
  subst hx hy
  have hPe : P = (preAt [] ho Xo ++ gapAt ho Xo) ++ (kc ++ N) := by
    have h3 := List.append_cancel_right hPx
    rw [h3]
    simp [List.append_assoc]
  have hSe : S = S₁ := by
    have h3 : y ++ S = y ++ S₁ := by rw [← e3, hS]
    exact List.append_cancel_left h3
  subst hSe
  have hM' : C.MaxOcc ((preAt [] hn Xn ++ gapAt hn Xn) ++ (kc ++ N)) (x ++ ka ++ y) S := by
    have h0 : C.MaxOcc ((preAt [] ho Xo ++ gapAt ho Xo) ++ (kc ++ N)) (x ++ ka ++ y) S := by
      rw [← hPe]
      exact eM
    exact h0.change_left (by simp [hkc])
  refine ⟨(preAt [] hn Xn ++ gapAt hn Xn) ++ (kc ++ N), occ_mk hna' ?_ e3 hM' eb ef ek⟩
  rw [← preAt_gapAt, preAt_concat, gapAt_concat, hg]
  simp [List.append_assoc]

section PQ

variable [DecidableEq ι] {C : RankCtx α}

theorem occ_p (hC : C.Axioms) (hSle : C.S ≤ C.τ + 1) {h : List α}
    {t₀ t₂ : List (ι × List α × List α)} {p i : ι} {kp Gp k G : List α}
    (hA : h ++ flat (t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂) ∈ C.Can)
    (d : TurnData C (preAt [] h (t₀ ++ [(p, kp, Gp)])) (gapAt h (t₀ ++ [(p, kp, Gp)])) k G
      (flat t₂))
    (hv' : (C.τ + 1) * d.c.length ≤ d.v'.length)
    (h1 : C.τ * d.c.length ≤ (d.x ++ k ++ d.y).length)
    (h2 : (d.x ++ k ++ d.y).length < C.n * d.c.length)
    (hnp : ∀ e ∈ t₀, e.1 ≠ p) {P x y S b : List α}
    (hold : OccAux C p P x kp y S b [] h (t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂)) :
    ∃ y' S' b', OccAux C p P x kp y' S' b' [] h (t₀ ++ (p, kp, d.H) :: t₂) ∧
      b'.length = b.length ∧
      y'.length < y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      y.length < y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      ∃ ov, ov < (C.τ + 1) * d.c.length ∧
        (P ++ x ++ kp ++ y').length ≤ (d.L' ++ d.D₃).length + ov := by
  obtain ⟨e1, -, e3, eM, eb, ef, ek⟩ := occAux_at hnp hold
  have hpre : preAt [] h t₀ ++ gapAt h t₀ = P ++ x := by rw [preAt_gapAt]; exact e1
  have hpre' : preAt [] h (t₀ ++ [(p, kp, Gp)]) = (P ++ x) ++ kp := by
    rw [preAt_concat, hpre]
  have hgp : gapAt h (t₀ ++ [(p, kp, Gp)]) = Gp := gapAt_concat _ _ _ _ _
  have hA' : d.P₁ ++ (d.x ++ k ++ d.y) ++ d.S₁ ∈ C.Can := by
    rw [← d.word_old]
    have e : preAt [] h (t₀ ++ [(p, kp, Gp)]) ++ gapAt h (t₀ ++ [(p, kp, Gp)]) ++ k ++ G ++
        flat t₂ = h ++ flat (t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂) := by
      rw [preAt_gapAt, flat_append, flat_append]
      simp [flat, List.append_assoc]
    rw [e]
    exact hA
  have hL' : d.L' = (P ++ x ++ kp) ++ d.H₁ :=
    d.hL'.trans (congrArg (fun z => z ++ d.H₁) hpre')
  have hkne : kp ≠ [] := hC.core_ne_nil eb ek
  have hGp : Gp = (d.H₁ ++ d.D₁) ++ d.x := hgp.symm.trans d.hg
  have hyS : y ++ S = d.H₁ ++ (d.D₁ ++ ((d.x ++ k ++ d.y) ++ d.S₁)) := by
    rw [← e3]
    have e4 : Gp ++ flat ((i, k, G) :: t₂) = (d.H₁ ++ d.D₁ ++ d.x) ++ k ++ (G ++ flat t₂) :=
      (congrArg (fun z => z ++ flat ((i, k, G) :: t₂)) hGp).trans
        (by simp [flat, List.append_assoc])
    rw [e4, d.hS]
    simp [List.append_assoc]
  obtain ⟨y', S', hB, hMn, hlt1, hlt2, ov, hov, hend⟩ :=
    upd_left hC d.hc hA' d.hM d.hv h1 h2 d.T hv' hL' hkne eM hyS eb ef ek hSle
  obtain ⟨c', hc', hcf'⟩ := hMn.1
  have hcl : c'.length = b.length :=
    hC.root_length_eq eb hc' (fracPower_core ef) (fracPower_core hcf') ek
  refine ⟨y', S', c', occ_mk hnp (by simpa using e1) ?_ hMn hc' hcf' (by rw [hcl]; exact ek),
    hcl, hlt1, hlt2, ov, hov, hend⟩
  rw [← hB, TurnData.H, d.hR']
  simp [List.append_assoc]

theorem occ_p_iso (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {h : List α}
    {t₀ t₂ : List (ι × List α × List α)} {p i : ι} {kp Gp k G : List α}
    (d : TurnData C (preAt [] h (t₀ ++ [(p, kp, Gp)])) (gapAt h (t₀ ++ [(p, kp, Gp)])) k G
      (flat t₂))
    (hnp : ∀ e ∈ t₀, e.1 ≠ p) {P x y S b : List α}
    (hold : OccAux C p P x kp y S b [] h (t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂))
    (hiso : IsoPos C P (x ++ kp ++ y) d.P₁) :
    ∃ S', OccAux C p P x kp y S' b [] h (t₀ ++ (p, kp, d.H) :: t₂) ∧
      (P ++ x ++ kp ++ y).length ≤ d.L'.length := by
  obtain ⟨e1, -, e3, eM, eb, ef, ek⟩ := occAux_at hnp hold
  have hpre : preAt [] h t₀ ++ gapAt h t₀ = P ++ x := by rw [preAt_gapAt]; exact e1
  have hpre' : preAt [] h (t₀ ++ [(p, kp, Gp)]) = (P ++ x) ++ kp := by
    rw [preAt_concat, hpre]
  obtain ⟨W, hW, hWi⟩ := hiso
  have hword : P ++ (x ++ kp ++ y) ++ S = d.P₁ ++ (d.x ++ k ++ d.y) ++ d.S₁ := by
    rw [← d.word_old, preAt_gapAt, flat_append]
    rw [show P ++ (x ++ kp ++ y) ++ S = (P ++ x) ++ kp ++ (y ++ S) by simp [List.append_assoc],
      ← e3, ← e1]
    simp [flat, List.append_assoc]
  have hS₁ : S = W ++ ((d.x ++ k ++ d.y) ++ d.S₁) := by
    rw [hW] at hword
    have h3 : (P ++ (x ++ kp ++ y)) ++ S =
        (P ++ (x ++ kp ++ y)) ++ (W ++ ((d.x ++ k ++ d.y) ++ d.S₁)) := by
      rw [hword]
      simp [List.append_assoc]
    exact List.append_cancel_left h3
  obtain ⟨M', hL'2, hMn⟩ := upd_left_iso hC hSτ d.T hW hWi eM hS₁
  have hH₁ : d.H₁ = y ++ M' := by
    have e5 : preAt [] h (t₀ ++ [(p, kp, Gp)]) ++ d.H₁ = (P ++ x ++ kp) ++ d.H₁ :=
      congrArg (fun z => z ++ d.H₁) hpre'
    have e6 := d.hL'.symm.trans hL'2
    have h3 : (P ++ x ++ kp) ++ d.H₁ = (P ++ x ++ kp) ++ (y ++ M') :=
      e5.symm.trans (e6.trans (by simp [List.append_assoc]))
    exact List.append_cancel_left h3
  refine ⟨M' ++ (d.D₃ ++ d.v' ++ d.E₃ ++ d.R'),
    occ_mk hnp (by simpa using e1) ?_ hMn eb ef ek, ?_⟩
  · rw [TurnData.H, hH₁, d.hR']
    simp [List.append_assoc]
  · rw [hL'2]
    simp only [List.length_append]
    omega

theorem occ_q (hC : C.Axioms) (hSle : C.S ≤ C.τ + 1) {h h' : List α}
    {t₁ U t₃ : List (ι × List α × List α)} {i q : ι} {k G kq Gq : List α}
    (hA : h ++ flat (t₁ ++ (i, k, G) :: (q, kq, Gq) :: t₃) ∈ C.Can)
    (d : TurnData C (preAt [] h t₁) (gapAt h t₁) k G (flat ((q, kq, Gq) :: t₃)))
    (hv' : (C.τ + 1) * d.c.length ≤ d.v'.length)
    (h1 : C.τ * d.c.length ≤ (d.x ++ k ++ d.y).length)
    (h2 : (d.x ++ k ++ d.y).length < C.n * d.c.length)
    (hnq : ∀ e ∈ t₁ ++ [(i, k, G)], e.1 ≠ q) (hnq' : ∀ e ∈ U, e.1 ≠ q)
    (hU : [] ++ h' ++ flat U = preAt [] h t₁ ++ d.H) {P x y S b : List α}
    (hold : OccAux C q P x kq y S b [] h (t₁ ++ (i, k, G) :: (q, kq, Gq) :: t₃)) :
    ∃ P' x' b', OccAux C q P' x' kq y S b' [] h' (U ++ (q, kq, Gq) :: t₃) ∧
      b'.length = b.length ∧
      x'.length < x.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      x.length < x'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      ∃ ov, ov < (C.τ + 1) * d.c.length ∧ (d.L' ++ d.D₃ ++ d.v').length ≤ P'.length + ov := by
  have et : t₁ ++ (i, k, G) :: (q, kq, Gq) :: t₃ = (t₁ ++ [(i, k, G)]) ++ (q, kq, Gq) :: t₃ := by
    simp
  rw [et] at hold
  obtain ⟨e1, -, e3, eM, eb, ef, ek⟩ := occAux_at hnq hold
  have hA' : d.P₁ ++ (d.x ++ k ++ d.y) ++ d.S₁ ∈ C.Can := by
    rw [← d.word_old, preAt_gapAt]
    have e : [] ++ h ++ flat t₁ ++ k ++ G ++ flat ((q, kq, Gq) :: t₃) =
        h ++ flat (t₁ ++ (i, k, G) :: (q, kq, Gq) :: t₃) := by
      rw [flat_append]
      simp [flat, List.append_assoc]
    rw [e]
    exact hA
  have hkne : kq ≠ [] := hC.core_ne_nil eb ek
  have hR' : d.R' = d.H₂ ++ (kq ++ y ++ S) := by
    rw [d.hR', List.append_assoc kq y S, ← e3]
    simp [flat, List.append_assoc]
  have hPx' : P ++ x = ((d.P₁ ++ (d.x ++ k ++ d.y)) ++ d.E₂) ++ d.H₂ := by
    rw [← e1, flat_append]
    have e4 : [] ++ h ++ (flat t₁ ++ flat [(i, k, G)]) = (preAt [] h t₁ ++ gapAt h t₁) ++ k ++ G := by
      rw [preAt_gapAt]
      simp [flat, List.append_assoc]
    rw [e4, d.hP]
    exact (congrArg (fun z => d.P₁ ++ d.x ++ k ++ z) d.hG).trans (by simp [List.append_assoc])
  obtain ⟨P', x', hB, hMn, hlt1, hlt2, ov, hov, hst⟩ :=
    upd_right hC d.hc hA' d.hM d.hv h1 h2 d.T hv' hR' hkne eM hPx' eb ef ek hSle
  obtain ⟨c', hc', hcf'⟩ := hMn.1
  have hcl : c'.length = b.length :=
    hC.root_length_eq eb hc' (fracPower_core ef) (fracPower_core hcf') ek
  refine ⟨P', x', c', occ_mk hnq' ?_ e3 hMn hc' hcf' (by rw [hcl]; exact ek), hcl, hlt1, hlt2,
    ov, hov, hst⟩
  rw [hU, ← hB, TurnData.H, d.hL']
  simp [List.append_assoc]

theorem occ_q_iso (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {h h' : List α}
    {t₁ U t₃ : List (ι × List α × List α)} {i q : ι} {k G kq Gq : List α}
    (d : TurnData C (preAt [] h t₁) (gapAt h t₁) k G (flat ((q, kq, Gq) :: t₃)))
    (hnq : ∀ e ∈ t₁ ++ [(i, k, G)], e.1 ≠ q) (hnq' : ∀ e ∈ U, e.1 ≠ q)
    (hU : [] ++ h' ++ flat U = preAt [] h t₁ ++ d.H) {P x y S b : List α}
    (hold : OccAux C q P x kq y S b [] h (t₁ ++ (i, k, G) :: (q, kq, Gq) :: t₃))
    (hiso : IsoPos C d.P₁ (d.x ++ k ++ d.y) P) :
    ∃ P', OccAux C q P' x kq y S b [] h' (U ++ (q, kq, Gq) :: t₃) ∧
      (d.L' ++ d.D₃ ++ d.v').length ≤ P'.length := by
  have et : t₁ ++ (i, k, G) :: (q, kq, Gq) :: t₃ = (t₁ ++ [(i, k, G)]) ++ (q, kq, Gq) :: t₃ := by
    simp
  rw [et] at hold
  obtain ⟨e1, -, e3, eM, eb, ef, ek⟩ := occAux_at hnq hold
  obtain ⟨W, hW, hWi⟩ := hiso
  have hword : P ++ (x ++ kq ++ y) ++ S = d.P₁ ++ (d.x ++ k ++ d.y) ++ d.S₁ := by
    rw [← d.word_old, preAt_gapAt]
    have e5 : P ++ (x ++ kq ++ y) ++ S = (P ++ x) ++ kq ++ (y ++ S) := by
      simp [List.append_assoc]
    rw [e5, ← e1, ← e3, flat_append]
    simp [flat, List.append_assoc]
  have hS₁ : d.S₁ = W ++ ((x ++ kq ++ y) ++ S) := by
    rw [hW] at hword
    have h3 : (d.P₁ ++ (d.x ++ k ++ d.y)) ++ d.S₁ =
        (d.P₁ ++ (d.x ++ k ++ d.y)) ++ (W ++ ((x ++ kq ++ y) ++ S)) := by
      rw [← hword]
      simp [List.append_assoc]
    exact List.append_cancel_left h3
  obtain ⟨M', hR'2, hMn⟩ := upd_right_iso hC hSτ d.T hW hWi eM hS₁
  have hH₂ : d.H₂ = M' ++ x := by
    have h4 := d.hR'.symm.trans hR'2
    have e6 : flat ((q, kq, Gq) :: t₃) = kq ++ (y ++ S) := by
      rw [← e3]
      simp [flat, List.append_assoc]
    have h5 := (congrArg (fun z => d.H₂ ++ z) e6).symm.trans h4
    have h3 : d.H₂ ++ (kq ++ (y ++ S)) = (M' ++ x) ++ (kq ++ (y ++ S)) :=
      h5.trans (by simp [List.append_assoc])
    exact List.append_cancel_right h3
  refine ⟨(d.L' ++ d.D₃ ++ d.v' ++ d.E₃) ++ M', occ_mk hnq' ?_ e3 hMn eb ef ek, ?_⟩
  · rw [hU, TurnData.H, hH₂, d.hL']
    simp [List.append_assoc]
  · simp only [List.length_append]
    omega

end PQ

theorem isoPos_of_isolated_before [DecidableEq ι] {C : RankCtx α} {s : TState ι α} {m m' : ι}
    (hiso : Isolated C s m m') {P x km y S b P' x' km' y' S' b' : List α}
    (h₁ : s.Occ C m P x km y S b) (h₂ : s.Occ C m' P' x' km' y' S' b')
    (hlen : (P ++ x).length + km.length ≤ (P' ++ x').length) (hne : km' ≠ []) :
    IsoPos C P (x ++ km ++ y) P' := by
  rcases hiso P x km y S b P' x' km' y' S' b' h₁ h₂ with h | ⟨W, hW, -⟩
  · exact h
  · exfalso
    have l1 := congrArg List.length hW
    simp only [List.length_append] at l1 hlen
    have : 0 < km'.length := List.length_pos_of_ne_nil hne
    omega

theorem fracPower_v' {C : RankCtx α} {pre g k G rest : List α} (d : TurnData C pre g k G rest) :
    FracPower (winv C.inv d.c) d.v' := by
  have hvb : d.v <+: (List.replicate C.n (winv C.inv d.c)).flatten := ⟨_, d.hv.append_winv⟩
  have hv'v : d.v' <:+: d.v := ⟨d.D₂, d.E₁, d.T.hv.symm⟩
  exact ⟨C.n, hv'v.trans hvb.isInfix⟩

theorem iso_pq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι}
    {s : TState ι α} {t₀ t₃ : List (ι × List α × List α)} {p i q : ι}
    {kp Gp k G kq Gq : List α}
    (ht : s.tail = t₀ ++ (p, kp, Gp) :: (i, k, G) :: (q, kq, Gq) :: t₃)
    (hnd : s.labels.Nodup) (hA : s.word ∈ C.Can) (hsol : SolA C l [] s.head s.tail)
    (d : TurnData C (preAt [] s.head (t₀ ++ [(p, kp, Gp)])) (gapAt s.head (t₀ ++ [(p, kp, Gp)]))
      k G (flat ((q, kq, Gq) :: t₃)))
    {K : ℕ} (hrem : (2 * C.τ + 1 + K * (2 * C.τ + 1)) * d.c.length ≤ d.v'.length)
    (h1 : C.τ * d.c.length ≤ (d.x ++ k ++ d.y).length)
    (h2 : (d.x ++ k ++ d.y).length < C.n * d.c.length)
    (hK1 : Close C s p i → 1 ≤ K) (hK2 : Close C s q i → 1 ≤ K)
    (hK3 : Close C s p i → Close C s q i → 2 ≤ K) :
    Isolated C ⟨s.head, t₀ ++ (p, kp, d.H) :: (q, kq, Gq) :: t₃⟩ p q := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have hcl := (hC.root_primitive d.c d.hc).length_pos
  have hτ := hC.tau_pos d.hc
  have hv' : (C.τ + 1) * d.c.length ≤ d.v'.length := by
    have e : (2 * C.τ + 1 + K * (2 * C.τ + 1)) * d.c.length =
        (C.τ + 1) * d.c.length + (C.τ * d.c.length + K * (2 * C.τ + 1) * d.c.length) := by ring
    omega
  have hnd' : ((t₀ ++ (p, kp, Gp) :: (i, k, G) :: (q, kq, Gq) :: t₃).map (fun e => e.1)).Nodup := by
    rw [← ht]; exact hnd
  have hnp : ∀ e ∈ t₀, e.1 ≠ p := not_mem_left hnd'
  have hnd2 : (((t₀ ++ [(p, kp, Gp)]) ++ (i, k, G) :: (q, kq, Gq) :: t₃).map (fun e => e.1)).Nodup := by
    simpa using hnd'
  have hni : ∀ e ∈ t₀ ++ [(p, kp, Gp)], e.1 ≠ i := not_mem_left hnd2
  have hnd3 : (((t₀ ++ [(p, kp, Gp)] ++ [(i, k, G)]) ++ (q, kq, Gq) :: t₃).map (fun e => e.1)).Nodup := by
    simpa using hnd'
  have hnq : ∀ e ∈ t₀ ++ [(p, kp, Gp)] ++ [(i, k, G)], e.1 ≠ q := not_mem_left hnd3
  have hpi : p ≠ i := by
    intro h0
    exact hni (p, kp, Gp) (by simp) h0
  have hqp : q ≠ p := fun h0 => hnq (p, kp, Gp) (by simp) h0.symm
  have hnq' : ∀ e ∈ t₀ ++ [(p, kp, d.H)], e.1 ≠ q := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hnq e (by simp [he])
    · rw [List.mem_singleton.mp he]
      exact fun h0 => hqp h0.symm
  have hnq0 : ∀ e ∈ (t₀ ++ [(p, kp, Gp)]) ++ [(i, k, G)], e.1 ≠ q := by
    simpa [List.append_assoc] using hnq
  have hsol' : SolA C l [] s.head (t₀ ++ (p, kp, Gp) :: (i, k, G) :: (q, kq, Gq) :: t₃) := by
    rw [← ht]; exact hsol
  obtain ⟨Pp, xp, kp₀, yp, Sp, bp, hop⟩ := occAux_of_solA p _ [] s.head hsol'
    (by simp)
  have hop' := hop
  obtain ⟨-, ekp, -, -, -, -, -⟩ := occAux_at hnp hop'
  subst ekp
  obtain ⟨Pq, xq, kq₀, yq, Sq, bq, hoq⟩ := occAux_of_solA q _ [] s.head hsol' (by simp)
  have hoq' : OccAux C q Pq xq kq₀ yq Sq bq [] s.head
      ((t₀ ++ [(p, kp, Gp)] ++ [(i, k, G)]) ++ (q, kq, Gq) :: t₃) := by
    simpa [List.append_assoc] using hoq
  obtain ⟨-, ekq, -, -, -, -, -⟩ := occAux_at hnq hoq'
  subst ekq
  have hoi : s.Occ C i d.P₁ d.x k d.y d.S₁ d.c := by
    show OccAux C i _ _ _ _ _ _ [] s.head s.tail
    rw [ht]
    have e : t₀ ++ (p, kp, Gp) :: (i, k, G) :: (q, kq, Gq) :: t₃ =
        (t₀ ++ [(p, kp, Gp)]) ++ (i, k, G) :: ((q, kq, Gq) :: t₃) := by simp
    rw [e]
    exact occ_mk hni (by rw [← preAt_gapAt]; exact d.hP) d.hS d.hM d.hc
      (IsCompl.fracPower d.hv) d.hk
  have hkp : kp ≠ [] := by
    obtain ⟨-, -, -, -, hb, -, hk⟩ := occAux_at hnp hop
    exact hC.core_ne_nil hb hk
  have hkq : kq ≠ [] := by
    obtain ⟨-, -, -, -, hb, -, hk⟩ := occAux_at hnq hoq'
    exact hC.core_ne_nil hb hk
  have hkne : k ≠ [] := hC.core_ne_nil d.hc d.hk
  have eP₁ : d.P₁ ++ d.x = [] ++ s.head ++ flat t₀ ++ kp ++ Gp := by
    rw [← d.hP, preAt_gapAt, flat_append]
    simp [flat, List.append_assoc]
  have hposp : (Pp ++ xp).length + kp.length ≤ (d.P₁ ++ d.x).length := by
    obtain ⟨e1, -⟩ := occAux_at hnp hop
    rw [eP₁, ← e1]
    simp only [List.length_append]
    omega
  have hposq : (d.P₁ ++ d.x).length + k.length ≤ (Pq ++ xq).length := by
    obtain ⟨e1, -⟩ := occAux_at hnq hoq'
    have e2 : [] ++ s.head ++ flat (t₀ ++ [(p, kp, Gp)] ++ [(i, k, G)]) =
        ([] ++ s.head ++ flat t₀ ++ kp ++ Gp) ++ k ++ G := by
      rw [flat_append, flat_append]
      simp [flat, List.append_assoc]
    rw [eP₁, ← e1, e2]
    simp only [List.length_append]
    omega
  have hopS : s.Occ C p Pp xp kp yp Sp bp := by
    show OccAux C p _ _ _ _ _ _ [] s.head s.tail
    rw [ht]
    exact hop
  have hoqS : s.Occ C q Pq xq kq yq Sq bq := by
    show OccAux C q _ _ _ _ _ _ [] s.head s.tail
    rw [ht]
    exact hoq
  have hA₀ : s.head ++ flat (t₀ ++ (p, kp, Gp) :: (i, k, G) :: (q, kq, Gq) :: t₃) ∈ C.Can := by
    rw [← ht]; exact hA
  obtain ⟨yp', Sp', bp', hnp', ovp, hovp, hendp, hisop⟩ : ∃ yp' Sp' bp',
      OccAux C p Pp xp kp yp' Sp' bp' [] s.head (t₀ ++ (p, kp, d.H) :: (q, kq, Gq) :: t₃) ∧
      ∃ ovp, ovp < (C.τ + 1) * d.c.length ∧
        (Pp ++ xp ++ kp ++ yp').length ≤ (d.L' ++ d.D₃).length + ovp ∧
        (Isolated C s p i → ovp = 0) := by
    by_cases hip : Isolated C s p i
    · have hiso := isoPos_of_isolated_before hip hopS hoi hposp hkne
      obtain ⟨S', hocc, hlen⟩ := occ_p_iso hC hSτ d hnp hop hiso
      refine ⟨yp, S', bp, hocc, 0, Nat.mul_pos (by omega) hcl, ?_, fun _ => rfl⟩
      simp only [List.length_append] at hlen ⊢
      omega
    · obtain ⟨y', S', b', hocc, -, -, -, ov, hov, hend⟩ :=
        occ_p hC hSle hA₀ d hv' h1 h2 hnp hop
      exact ⟨y', S', b', hocc, ov, hov, hend, fun h0 => absurd h0 hip⟩
  have epre : preAt [] s.head (t₀ ++ [(p, kp, Gp)]) = [] ++ s.head ++ flat t₀ ++ kp := by
    rw [preAt_concat, preAt_gapAt]
  have hU : [] ++ s.head ++ flat (t₀ ++ [(p, kp, d.H)]) =
      preAt [] s.head (t₀ ++ [(p, kp, Gp)]) ++ d.H := by
    have e1 : [] ++ s.head ++ flat (t₀ ++ [(p, kp, d.H)]) =
        ([] ++ s.head ++ flat t₀ ++ kp) ++ d.H := by
      rw [flat_append]
      simp [flat, List.append_assoc]
    exact e1.trans (congrArg (fun z => z ++ d.H) epre.symm)
  have hoq'' : OccAux C q Pq xq kq yq Sq bq [] s.head
      ((t₀ ++ [(p, kp, Gp)]) ++ (i, k, G) :: (q, kq, Gq) :: t₃) := by
    simpa [List.append_assoc] using hoq
  obtain ⟨Pq', xq', bq', hnq'', ovq, hovq, hstq, hisoq⟩ : ∃ Pq' xq' bq',
      OccAux C q Pq' xq' kq yq Sq bq' [] s.head ((t₀ ++ [(p, kp, d.H)]) ++ (q, kq, Gq) :: t₃) ∧
      ∃ ovq, ovq < (C.τ + 1) * d.c.length ∧
        (d.L' ++ d.D₃ ++ d.v').length ≤ Pq'.length + ovq ∧ (Isolated C s q i → ovq = 0) := by
    by_cases hiq : Isolated C s q i
    · have hiso := isoPos_of_isolated_before hiq.symm hoi hoqS hposq hkq
      obtain ⟨P', hocc, hlen⟩ := occ_q_iso hC hSτ d hnq0 hnq' hU hoq'' hiso
      exact ⟨P', xq, bq, hocc, 0, Nat.mul_pos (by omega) hcl, by omega, fun _ => rfl⟩
    · obtain ⟨P', x', b', hocc, -, -, -, ov, hov, hst⟩ :=
        occ_q hC hSle (by simpa [List.append_assoc] using hA₀) d hv' h1 h2 hnq0 hnq' hU hoq''
      exact ⟨P', x', b', hocc, ov, hov, hst, fun h0 => absurd h0 hiq⟩
  have hbud : ovp + ovq + C.τ * d.c.length ≤ d.v'.length := by
    have e : (2 * C.τ + 1 + K * (2 * C.τ + 1)) * d.c.length =
        (2 * C.τ + 1) * d.c.length + K * ((2 * C.τ + 1) * d.c.length) := by ring
    have e2 : (2 * C.τ + 1) * d.c.length = (C.τ + 1) * d.c.length + C.τ * d.c.length := by ring
    by_cases hp' : Isolated C s p i
    · have := hisop hp'
      by_cases hq' : Isolated C s q i
      · have := hisoq hq'
        omega
      · have hk := hK2 hq'
        have hm : (2 * C.τ + 1) * d.c.length ≤ K * ((2 * C.τ + 1) * d.c.length) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
    · by_cases hq' : Isolated C s q i
      · have := hisoq hq'
        have hk := hK1 hp'
        have hm : (2 * C.τ + 1) * d.c.length ≤ K * ((2 * C.τ + 1) * d.c.length) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have hk := hK3 hp' hq'
        have hm : 2 * ((2 * C.τ + 1) * d.c.length) ≤ K * ((2 * C.τ + 1) * d.c.length) :=
          Nat.mul_le_mul_right _ hk
        omega
  set w := (d.v'.drop ovp).take (C.τ * d.c.length) with hw
  have hwl : w.length = C.τ * d.c.length := by
    rw [hw, List.length_take, List.length_drop]
    omega
  have hiw : IsoWord C w := by
    have hfw : FracPower (winv C.inv d.c) w := by
      obtain ⟨nv, hnv⟩ := fracPower_v' d
      have i1 : w <:+: d.v' := by
        have i2 : w <+: d.v'.drop ovp := List.take_prefix _ _
        exact i2.isInfix.trans (List.drop_suffix _ _).isInfix
      exact ⟨nv, i1.trans hnv⟩
    have hcl' : (winv C.inv d.c).length = d.c.length := winv_length _ _
    obtain ⟨a', ha', -, kb, hwk⟩ := blocking hC (hC.root_inv d.c d.hc) hfw (by rw [hcl', hwl])
    exact ⟨a', ha', ⟨[], kb, by rw [hwk]; simp⟩⟩
  have hword : (⟨s.head, t₀ ++ (p, kp, d.H) :: (q, kq, Gq) :: t₃⟩ : TState ι α).word =
      d.L' ++ d.D₃ ++ d.v' ++ d.E₃ ++ d.R' := by
    show s.head ++ flat (t₀ ++ (p, kp, d.H) :: (q, kq, Gq) :: t₃) = _
    rw [← d.word_new]
    have e1 : s.head ++ flat (t₀ ++ (p, kp, d.H) :: (q, kq, Gq) :: t₃) =
        ([] ++ s.head ++ flat t₀ ++ kp) ++ d.H ++ flat ((q, kq, Gq) :: t₃) := by
      rw [flat_append]
      simp [flat, List.append_assoc]
    exact e1.trans (congrArg (fun z => z ++ d.H ++ flat ((q, kq, Gq) :: t₃)) epre.symm)
  intro P x kk y S b P' x' kk' y' S' b' h₁ h₂
  have hnp'' : OccAux C p Pp xp kp yp' Sp' bp' [] s.head
      (t₀ ++ (p, kp, d.H) :: (q, kq, Gq) :: t₃) := hnp'
  obtain ⟨u1, u2, u3, u4, -, -⟩ := TState.occ_unique hC h₁ hnp''
  have hnq3 : OccAux C q Pq' xq' kq yq Sq bq' [] s.head
      (t₀ ++ (p, kp, d.H) :: (q, kq, Gq) :: t₃) := by
    simpa [List.append_assoc] using hnq''
  obtain ⟨v1, v2, v3, v4, -, -⟩ := TState.occ_unique hC h₂ hnq3
  subst u1 u2 u3 u4 v1 v2 v3 v4
  left
  have hA1 := TState.occ_word h₁
  have hA3 := TState.occ_word h₂
  rw [hword] at hA1 hA3
  refine isoPos_of_pos hA1 (R := (d.v'.drop ovp).drop (C.τ * d.c.length) ++ d.E₃ ++ d.R')
    (Q := d.L' ++ d.D₃ ++ d.v'.take ovp) ?_ hA3 ?_ ?_ hiw
  · rw [hw]
    have e : d.v' = d.v'.take ovp ++ ((d.v'.drop ovp).take (C.τ * d.c.length) ++
        (d.v'.drop ovp).drop (C.τ * d.c.length)) := by
      rw [List.take_append_drop, List.take_append_drop]
    calc d.L' ++ d.D₃ ++ d.v' ++ d.E₃ ++ d.R' =
        d.L' ++ d.D₃ ++ (d.v'.take ovp ++ ((d.v'.drop ovp).take (C.τ * d.c.length) ++
          (d.v'.drop ovp).drop (C.τ * d.c.length))) ++ d.E₃ ++ d.R' := by rw [← e]
      _ = _ := by simp only [List.append_assoc]
  · simp only [List.length_append, List.length_take] at hendp ⊢
    omega
  · simp only [List.length_append, List.length_take] at hstq ⊢
    omega

theorem core_ne_nil_at {C : RankCtx α} (hC : C.Axioms) {l : List ι} {pre g : List α}
    {X Y : List (ι × List α × List α)} {c : ι} {kc Gc : List α}
    (hsol : SolA C l pre g (X ++ (c, kc, Gc) :: Y)) : kc ≠ [] := by
  have h := solA_split _ _ _ _ hsol
  simp only [SolA] at h
  obtain ⟨b, hb, -, hk⟩ := h.1.root
  exact hC.core_ne_nil hb hk

theorem mem_split_label {t : List (ι × List α × List α)} {a : ι} (h : a ∈ t.map (fun e => e.1)) :
    ∃ t₁ ka Ga t₂, t = t₁ ++ (a, ka, Ga) :: t₂ := by
  obtain ⟨e, he, hea⟩ := List.mem_map.mp h
  obtain ⟨t₁, t₂, ht⟩ := List.append_of_mem he
  obtain ⟨a', ka, Ga⟩ := e
  simp only at hea
  subst hea
  exact ⟨t₁, ka, Ga, t₂, ht⟩

theorem not_mem_of_nodup_left {t₁ t₂ : List (ι × List α × List α)} {a : ι}
    (hnd : ((t₁ ++ t₂).map (fun e => e.1)).Nodup) (ha : a ∈ t₂.map (fun e => e.1)) :
    ∀ e ∈ t₁, e.1 ≠ a := by
  intro e he hea
  rw [List.map_append, List.nodup_append] at hnd
  exact hnd.2.2 e.1 (List.mem_map.mpr ⟨e, he, rfl⟩) a ha hea

theorem upd_rel_right [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    {l : List ι} {s s' : TState ι α} {t₁ t₂ U : List (ι × List α × List α)} {i : ι}
    {k G h' : List α} (ht : s.tail = t₁ ++ (i, k, G) :: t₂) (hs' : s' = ⟨h', U ++ t₂⟩)
    (hnd : s.labels.Nodup) (hnd' : s'.labels.Nodup) (hA : s.word ∈ C.Can)
    (hsol : SolA C l [] s.head s.tail) (hall : ∀ e ∈ s.tail, e.1 ∈ l)
    (d : TurnData C (preAt [] s.head t₁) (gapAt s.head t₁) k G (flat t₂))
    (hU : [] ++ h' ++ flat U = preAt [] s.head t₁ ++ d.H)
    (hv' : (C.τ + 1) * d.c.length ≤ d.v'.length)
    (h1 : C.τ * d.c.length ≤ (d.x ++ k ++ d.y).length)
    (h2 : (d.x ++ k ++ d.y).length < C.n * d.c.length)
    {a : ι} (ha : a ∈ t₂.map (fun e => e.1)) {P x ka y S b : List α}
    (hold : s.Occ C a P x ka y S b) {P' x' ka' y' S' b' : List α}
    (hnew : s'.Occ C a P' x' ka' y' S' b') :
    ka' = ka ∧ b'.length = b.length ∧ y' = y ∧
      (∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q → x' = x) ∧
      x'.length < x.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      x.length < x'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      (Isolated C s a i → x' = x) := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  obtain ⟨b₁, ka₀, Ga, b₂, hb⟩ := mem_split_label ha
  subst hb
  subst hs'
  have hndo : ((t₁ ++ (i, k, G) :: (b₁ ++ (a, ka₀, Ga) :: b₂)).map (fun e => e.1)).Nodup := by
    rw [← ht]; exact hnd
  have hndn : ((U ++ (b₁ ++ (a, ka₀, Ga) :: b₂)).map (fun e => e.1)).Nodup := hnd'
  have hsol' : SolA C l [] s.head (t₁ ++ (i, k, G) :: (b₁ ++ (a, ka₀, Ga) :: b₂)) := by
    rw [← ht]; exact hsol
  have hold' : OccAux C a P x ka y S b [] s.head
      (t₁ ++ (i, k, G) :: (b₁ ++ (a, ka₀, Ga) :: b₂)) := by
    have h0 : OccAux C a P x ka y S b [] s.head s.tail := hold
    rw [ht] at h0; exact h0
  have hnew' : OccAux C a P' x' ka' y' S' b' [] h' (U ++ (b₁ ++ (a, ka₀, Ga) :: b₂)) := hnew
  have hal : a ∈ l := hall (a, ka₀, Ga) (by rw [ht]; simp)
  rcases List.eq_nil_or_concat b₁ with hb₁ | ⟨b₁', e₀, hb₁⟩
  ·
    subst hb₁
    simp only [List.nil_append] at hndo hndn hsol' hold' hnew' d
    have et : t₁ ++ (i, k, G) :: (a, ka₀, Ga) :: b₂ = (t₁ ++ [(i, k, G)]) ++ (a, ka₀, Ga) :: b₂ := by
      simp
    have hnq : ∀ e ∈ t₁ ++ [(i, k, G)], e.1 ≠ a := by
      rw [et] at hndo; exact not_mem_left hndo
    have hnq' : ∀ e ∈ U, e.1 ≠ a := not_mem_left hndn
    have hold'' := hold'
    rw [et] at hold''
    obtain ⟨-, eka, -, -, -, -, -⟩ := occAux_at hnq hold''
    subst eka
    have hA' : s.head ++ flat (t₁ ++ (i, k, G) :: (a, ka₀, Ga) :: b₂) ∈ C.Can := by
      have h0 : s.word ∈ C.Can := hA
      have e : s.word = s.head ++ flat s.tail := rfl
      rw [e, ht] at h0
      exact h0
    obtain ⟨P'', x'', b'', hocc, hbl, hlt1, hlt2, -⟩ :=
      occ_q hC hSle hA' d hv' h1 h2 hnq hnq' hU hold'
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hC.occAux_unique _ _ _ hnew' hocc
    subst u1 u2 u3 u4 u5
    refine ⟨rfl, u6.symm.trans hbl, rfl, fun q kq Gq t₃ hq hne => ?_, by omega, by omega,
      fun hiso => ?_⟩
    · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hq
      exact absurd hq.1.1 hne
    ·
      have hoi : s.Occ C i d.P₁ d.x k d.y d.S₁ d.c := by
        show OccAux C i _ _ _ _ _ _ [] s.head s.tail
        rw [ht]
        have hni : ∀ e ∈ t₁, e.1 ≠ i := not_mem_left hndo
        exact occ_mk hni (by rw [← preAt_gapAt]; exact d.hP) d.hS d.hM d.hc
          (IsCompl.fracPower d.hv) d.hk
      have hpos : (d.P₁ ++ d.x).length + k.length ≤ (P ++ x).length := by
        obtain ⟨e1, -⟩ := occAux_at hnq hold''
        rw [← e1, ← d.hP, preAt_gapAt, flat_append]
        simp only [List.length_append, flat, List.length_nil, List.nil_append]
        omega
      obtain ⟨-, -, -, -, hb0, -, hk0⟩ := occAux_at hnq hold''
      have hkne := hC.core_ne_nil hb0 hk0
      have hiso' := isoPos_of_isolated_before hiso.symm hoi hold hpos hkne
      obtain ⟨P₃, hocc₃, -⟩ := occ_q_iso hC hSτ d hnq hnq' hU hold' hiso'
      obtain ⟨-, w2, -⟩ := hC.occAux_unique _ _ _ hocc hocc₃
      exact w2
  ·
    obtain ⟨cl, kc, Gc⟩ := e₀
    rw [List.concat_eq_append] at hb₁
    subst hb₁
    have eo : t₁ ++ (i, k, G) :: (b₁' ++ [(cl, kc, Gc)] ++ (a, ka₀, Ga) :: b₂) =
        (t₁ ++ (i, k, G) :: b₁') ++ (cl, kc, Gc) :: (a, ka₀, Ga) :: b₂ := by simp
    have en : U ++ (b₁' ++ [(cl, kc, Gc)] ++ (a, ka₀, Ga) :: b₂) =
        (U ++ b₁') ++ (cl, kc, Gc) :: (a, ka₀, Ga) :: b₂ := by simp
    rw [eo] at hsol' hold' hndo
    rw [en] at hnew' hndn
    have hna : ∀ e ∈ (t₁ ++ (i, k, G) :: b₁') ++ [(cl, kc, Gc)], e.1 ≠ a := by
      have h0 : ((((t₁ ++ (i, k, G) :: b₁') ++ [(cl, kc, Gc)]) ++ (a, ka₀, Ga) :: b₂).map
          (fun e => e.1)).Nodup := by simpa using hndo
      exact not_mem_left h0
    have hna' : ∀ e ∈ (U ++ b₁') ++ [(cl, kc, Gc)], e.1 ≠ a := by
      have h0 : ((((U ++ b₁') ++ [(cl, kc, Gc)]) ++ (a, ka₀, Ga) :: b₂).map
          (fun e => e.1)).Nodup := by simpa using hndn
      exact not_mem_left h0
    have hkc := core_ne_nil_at hC hsol'
    have hna0 : ∀ e ∈ (t₁ ++ (i, k, G) :: b₁') ++ [(cl, kc, Gc)], e.1 ≠ a := hna
    have hold3 : OccAux C a P x ka y S b [] s.head
        (((t₁ ++ (i, k, G) :: b₁') ++ [(cl, kc, Gc)]) ++ (a, ka₀, Ga) :: b₂) := by
      simpa using hold'
    obtain ⟨-, eka, -, -, -, -, -⟩ := occAux_at hna0 hold3
    subst eka
    obtain ⟨P'', hocc⟩ := occ_after_core hC hsol' hal hkc hna hna' hold'
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hC.occAux_unique _ _ _ hnew' hocc
    subst u1 u2 u3 u4 u5
    have hbl := (hC.root_primitive b (occAux_root _ _ _ hold')).length_pos
    have : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hbl
    exact ⟨rfl, u6.symm, rfl, fun _ _ _ _ _ _ => rfl, by omega, by omega, fun _ => rfl⟩

theorem upd_rel_left [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    {l : List ι} {s : TState ι α} {t₀ t₂ : List (ι × List α × List α)} {p i : ι}
    {kp Gp k G : List α} (ht : s.tail = t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂)
    (hnd : s.labels.Nodup) (hA : s.word ∈ C.Can)
    (hsol : SolA C l [] s.head s.tail) (hall : ∀ e ∈ s.tail, e.1 ∈ l)
    (d : TurnData C (preAt [] s.head (t₀ ++ [(p, kp, Gp)])) (gapAt s.head (t₀ ++ [(p, kp, Gp)]))
      k G (flat t₂))
    (hv' : (C.τ + 1) * d.c.length ≤ d.v'.length)
    (h1 : C.τ * d.c.length ≤ (d.x ++ k ++ d.y).length)
    (h2 : (d.x ++ k ++ d.y).length < C.n * d.c.length)
    {a : ι} (ha : a ∈ (t₀ ++ [(p, kp, Gp)]).map (fun e => e.1)) {P x ka y S b : List α}
    (hold : s.Occ C a P x ka y S b) {P' x' ka' y' S' b' : List α}
    (hnew : (⟨s.head, t₀ ++ (p, kp, d.H) :: t₂⟩ : TState ι α).Occ C a P' x' ka' y' S' b') :
    ka' = ka ∧ b'.length = b.length ∧ x' = x ∧ (a ≠ p → y' = y) ∧
      y'.length < y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      y.length < y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      (Isolated C s a i → y' = y) := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have hndo : ((t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂).map (fun e => e.1)).Nodup := by
    rw [← ht]; exact hnd
  have hsol' : SolA C l [] s.head (t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂) := by
    rw [← ht]; exact hsol
  have hold' : OccAux C a P x ka y S b [] s.head (t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂) := by
    have h0 : OccAux C a P x ka y S b [] s.head s.tail := hold
    rw [ht] at h0; exact h0
  have hnew' : OccAux C a P' x' ka' y' S' b' [] s.head (t₀ ++ (p, kp, d.H) :: t₂) := hnew
  have hA₀ : s.head ++ flat (t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂) ∈ C.Can := by
    have h0 : s.word ∈ C.Can := hA
    have e : s.word = s.head ++ flat s.tail := rfl
    rw [e, ht] at h0
    exact h0
  have hnp : ∀ e ∈ t₀, e.1 ≠ p := not_mem_left hndo
  rw [List.map_append, List.mem_append] at ha
  rcases ha with ha | ha
  ·
    obtain ⟨a₁, ka₀, Ga, a₂, hta⟩ := mem_split_label ha
    subst hta
    have eo : (a₁ ++ (a, ka₀, Ga) :: a₂) ++ (p, kp, Gp) :: (i, k, G) :: t₂ =
        a₁ ++ (a, ka₀, Ga) :: (a₂ ++ (p, kp, Gp) :: (i, k, G) :: t₂) := by simp
    have en : (a₁ ++ (a, ka₀, Ga) :: a₂) ++ (p, kp, d.H) :: t₂ =
        a₁ ++ (a, ka₀, Ga) :: (a₂ ++ (p, kp, d.H) :: t₂) := by simp
    rw [eo] at hsol' hold' hndo
    rw [en] at hnew'
    have hna : ∀ e ∈ a₁, e.1 ≠ a := not_mem_left hndo
    have hal : a ∈ l := hall (a, ka₀, Ga) (by rw [ht]; simp)
    have hkp : kp ≠ [] := by
      have e2 : a₁ ++ (a, ka₀, Ga) :: (a₂ ++ (p, kp, Gp) :: (i, k, G) :: t₂) =
          (a₁ ++ (a, ka₀, Ga) :: a₂) ++ (p, kp, Gp) :: ((i, k, G) :: t₂) := by simp
      rw [e2] at hsol'
      exact core_ne_nil_at hC hsol'
    obtain ⟨-, eka, -, -, -, -, -⟩ := occAux_at hna hold'
    subst eka
    obtain ⟨S'', hocc⟩ := occ_before_core (n' := p) (Gn := d.H) (Zn := t₂) hC hsol' hal hkp hna hold'
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hC.occAux_unique _ _ _ hnew' hocc
    subst u1 u2 u3 u4 u5
    have hbl := (hC.root_primitive b (occAux_root _ _ _ hold')).length_pos
    have : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hbl
    exact ⟨rfl, u6.symm, rfl, fun _ => rfl, by omega, by omega, fun _ => rfl⟩
  ·
    have hap : a = p := by simpa using ha
    subst hap
    obtain ⟨-, eka, -, -, -, -, -⟩ := occAux_at hnp hold'
    subst eka
    obtain ⟨y'', S'', b'', hocc, hbl, hlt1, hlt2, -⟩ := occ_p hC hSle hA₀ d hv' h1 h2 hnp hold'
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hC.occAux_unique _ _ _ hnew' hocc
    subst u1 u2 u3 u4 u5
    refine ⟨rfl, u6.symm.trans hbl, rfl, fun h0 => absurd rfl h0, hlt1, hlt2, fun hiso => ?_⟩
    have hni : ∀ e ∈ t₀ ++ [(a, ka', Gp)], e.1 ≠ i := by
      have h0 : (((t₀ ++ [(a, ka', Gp)]) ++ (i, k, G) :: t₂).map (fun e => e.1)).Nodup := by
        simpa using hndo
      exact not_mem_left h0
    have hoi : s.Occ C i d.P₁ d.x k d.y d.S₁ d.c := by
      show OccAux C i _ _ _ _ _ _ [] s.head s.tail
      rw [ht]
      have e : t₀ ++ (a, ka', Gp) :: (i, k, G) :: t₂ = (t₀ ++ [(a, ka', Gp)]) ++ (i, k, G) :: t₂ := by
        simp
      rw [e]
      exact occ_mk hni (by rw [← preAt_gapAt]; exact d.hP) d.hS d.hM d.hc
        (IsCompl.fracPower d.hv) d.hk
    have hpos : (P' ++ x').length + ka'.length ≤ (d.P₁ ++ d.x).length := by
      obtain ⟨e1, -⟩ := occAux_at hnp hold'
      rw [← d.hP, preAt_gapAt, ← e1, flat_append]
      simp only [List.length_append, flat, List.length_nil, List.nil_append]
      omega
    have hkne := hC.core_ne_nil d.hc d.hk
    have hiso' := isoPos_of_isolated_before hiso hold hoi hpos hkne
    obtain ⟨S₃, hocc₃, -⟩ := occ_p_iso hC hSτ d hnp hold' hiso'
    obtain ⟨-, -, -, w4, -⟩ := hC.occAux_unique _ _ _ hocc hocc₃
    exact w4

theorem adj_append {β : Type*} {c₁ c₃ U V : List β} {e e' : β}
    (h : c₁ ++ e :: e' :: c₃ = U ++ V) :
    (∃ dd, U = c₁ ++ e :: e' :: dd) ∨ (∃ dd, V = dd ++ e :: e' :: c₃) ∨
      (U = c₁ ++ [e] ∧ V = e' :: c₃) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hU, hV⟩ | ⟨c', hc, hV⟩
  · rcases a' with _ | ⟨x, _ | ⟨y, r⟩⟩
    · right; left
      exact ⟨[], by simpa using hV.symm⟩
    · simp only [List.singleton_append, List.cons.injEq] at hV
      right; right
      exact ⟨by rw [hU, hV.1], hV.2.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at hV
      left
      exact ⟨r, by rw [hU, hV.1, hV.2.1]⟩
  · right; left
    exact ⟨c', hV⟩

theorem before_or {a b : ι} (hab : a ≠ b) :
    ∀ t : List (ι × List α × List α), a ∈ t.map (fun e => e.1) → b ∈ t.map (fun e => e.1) →
      (∃ t₁ ka Ga t₂ kb Gb t₃, t = t₁ ++ (a, ka, Ga) :: (t₂ ++ (b, kb, Gb) :: t₃)) ∨
      (∃ t₁ kb Gb t₂ ka Ga t₃, t = t₁ ++ (b, kb, Gb) :: (t₂ ++ (a, ka, Ga) :: t₃)) := by
  intro t
  induction t with
  | nil => intro ha; simp at ha
  | cons e t ih =>
    obtain ⟨ℓ, k, G⟩ := e
    intro ha hb
    simp only [List.map_cons, List.mem_cons] at ha hb
    by_cases hℓa : ℓ = a
    · subst hℓa
      have hb' : b ∈ t.map (fun e => e.1) := by
        rcases hb with hb | hb
        · exact absurd hb.symm hab
        · exact hb
      obtain ⟨t₂, kb, Gb, t₃, ht⟩ := mem_split_label hb'
      left
      exact ⟨[], k, G, t₂, kb, Gb, t₃, by rw [ht]; rfl⟩
    · by_cases hℓb : ℓ = b
      · subst hℓb
        have ha' : a ∈ t.map (fun e => e.1) := by
          rcases ha with ha | ha
          · exact absurd ha.symm hℓa
          · exact ha
        obtain ⟨t₂, ka, Ga, t₃, ht⟩ := mem_split_label ha'
        right
        exact ⟨[], k, G, t₂, ka, Ga, t₃, by rw [ht]; rfl⟩
      · have ha' : a ∈ t.map (fun e => e.1) := ha.resolve_left (fun h => hℓa h.symm)
        have hb' : b ∈ t.map (fun e => e.1) := hb.resolve_left (fun h => hℓb h.symm)
        rcases ih ha' hb' with ⟨t₁, ka, Ga, t₂, kb, Gb, t₃, ht⟩ | ⟨t₁, kb, Gb, t₂, ka, Ga, t₃, ht⟩
        · left
          exact ⟨(ℓ, k, G) :: t₁, ka, Ga, t₂, kb, Gb, t₃, by rw [ht]; rfl⟩
        · right
          exact ⟨(ℓ, k, G) :: t₁, kb, Gb, t₂, ka, Ga, t₃, by rw [ht]; rfl⟩

theorem occ_exists_at [DecidableEq ι] {C : RankCtx α} {l : List ι} {s : TState ι α}
    (hsol : SolA C l [] s.head s.tail) {m : ι} (hm : m ∈ s.labels) :
    ∃ P x k y S b, s.Occ C m P x k y S b :=
  occAux_of_solA m _ [] _ hsol hm

theorem occ_core_at [DecidableEq ι] {C : RankCtx α} {s : TState ι α} (hnd : s.labels.Nodup)
    {t₁ t₂ : List (ι × List α × List α)} {m : ι} {km Gm : List α}
    (ht : s.tail = t₁ ++ (m, km, Gm) :: t₂) {P x k y S b : List α}
    (h : s.Occ C m P x k y S b) : k = km := by
  have hnd' : ((t₁ ++ (m, km, Gm) :: t₂).map (fun e => e.1)).Nodup := by rw [← ht]; exact hnd
  have h' : OccAux C m P x k y S b [] s.head (t₁ ++ (m, km, Gm) :: t₂) := by
    have h0 : OccAux C m P x k y S b [] s.head s.tail := h
    rw [ht] at h0; exact h0
  exact (occAux_at (not_mem_left hnd') h').2.1.symm

theorem adj_transfer [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {s s' : TState ι α} (hnd : s.labels.Nodup) (hnd' : s'.labels.Nodup)
    (hsol : SolA C l [] s.head s.tail) (hsol' : SolA C l [] s'.head s'.tail)
    {o₁ o₂ n₁ n₂ : List (ι × List α × List α)} {m m' : ι} {km Gm km' Gm' Gn' : List α}
    (ho : s.tail = o₁ ++ (m, km, Gm) :: (m', km', Gm') :: o₂)
    (hn : s'.tail = n₁ ++ (m, km, Gm) :: (m', km', Gn') :: n₂)
    (hY : ∀ P x k y S b P' x' k' y' S' b', s.Occ C m P x k y S b →
      s'.Occ C m P' x' k' y' S' b' → y' = y)
    (hX : ∀ P x k y S b P' x' k' y' S' b', s.Occ C m' P x k y S b →
      s'.Occ C m' P' x' k' y' S' b' → x' = x)
    (hiso : Isolated C s m m') : Isolated C s' m m' := by
  have hm : m ∈ s.labels := by
    show m ∈ s.tail.map (fun e => e.1)
    rw [ho]; simp
  have hm' : m' ∈ s.labels := by
    show m' ∈ s.tail.map (fun e => e.1)
    rw [ho]; simp
  have hmn : m ∈ s'.labels := by
    show m ∈ s'.tail.map (fun e => e.1)
    rw [hn]; simp
  have hmn' : m' ∈ s'.labels := by
    show m' ∈ s'.tail.map (fun e => e.1)
    rw [hn]; simp
  obtain ⟨P, x, k, y, S, b, h₁⟩ := occ_exists_at hsol hm
  obtain ⟨P', x', k', y', S', b', h₂⟩ := occ_exists_at hsol hm'
  obtain ⟨Pn, xn, kn, yn, Sn, bn, g₁⟩ := occ_exists_at hsol' hmn
  obtain ⟨Pn', xn', kn', yn', Sn', bn', g₂⟩ := occ_exists_at hsol' hmn'
  have e1 := occ_core_at hnd ho h₁
  have ho' : s.tail = (o₁ ++ [(m, km, Gm)]) ++ (m', km', Gm') :: o₂ := by rw [ho]; simp
  have e2 := occ_core_at hnd ho' h₂
  have e3 := occ_core_at hnd' hn g₁
  have hn' : s'.tail = (n₁ ++ [(m, km, Gm)]) ++ (m', km', Gn') :: n₂ := by rw [hn]; simp
  have e4 := occ_core_at hnd' hn' g₂
  subst e1 e2 e3 e4
  obtain ⟨W, hW, hWi⟩ := (isolated_adj_iff hC hnd ho h₁ h₂).mp hiso
  refine (isolated_adj_iff hC hnd' hn g₁ g₂).mpr ⟨W, ?_, hWi⟩
  rw [hY _ _ _ _ _ _ _ _ _ _ _ _ h₁ g₁, hX _ _ _ _ _ _ _ _ _ _ _ _ h₂ g₂]
  exact hW

theorem label_ne_of_nodup {A B : List (ι × List α × List α)} {a b : ι}
    (hnd : ((A ++ B).map (fun e => e.1)).Nodup) (ha : a ∈ A.map (fun e => e.1))
    (hb : b ∈ B.map (fun e => e.1)) : a ≠ b := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  exact not_mem_of_nodup_left hnd hb e he

theorem last_eq {β : Type*} {A A' : List β} {x x' : β} (h : A ++ [x] = A' ++ [x']) :
    A = A' ∧ x = x' := by
  have h2 := List.append_inj' h rfl
  exact ⟨h2.1, by simpa using h2.2⟩

theorem isolated_transfer_ord [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {s s' : TState ι α} {t₁ t₂ U : List (ι × List α × List α)} {i : ι} {k G : List α}
    (ht : s.tail = t₁ ++ (i, k, G) :: t₂) (hs't : s'.tail = U ++ t₂)
    (hU0 : t₁ = [] → U = [])
    (hU1 : ∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → ∃ Hp, U = t₀ ++ [(p, kp, Hp)])
    (hnd : s.labels.Nodup) (hnd' : s'.labels.Nodup)
    (hsol : SolA C l [] s.head s.tail) (hsol' : SolA C l [] s'.head s'.tail)
    (hall' : ∀ e ∈ s'.tail, e.1 ∈ l)
    (hY : ∀ a P x ka y S b P' x' ka' y' S' b', s.Occ C a P x ka y S b →
      s'.Occ C a P' x' ka' y' S' b' →
      (∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → a ≠ p) → y' = y)
    (hX : ∀ a P x ka y S b P' x' ka' y' S' b', s.Occ C a P x ka y S b →
      s'.Occ C a P' x' ka' y' S' b' →
      (∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q) → x' = x)
    (hPQ : ∀ t₀ p kp Gp q kq Gq t₃, t₁ = t₀ ++ [(p, kp, Gp)] → t₂ = (q, kq, Gq) :: t₃ →
      Isolated C s' p q)
    {m m' : ι} (hmm : m ≠ m') {c₁ c₂ c₃ : List (ι × List α × List α)} {km Gm km' Gm' : List α}
    (hsplit : s'.tail = c₁ ++ (m, km, Gm) :: (c₂ ++ (m', km', Gm') :: c₃))
    (hiso : Isolated C s m m') : Isolated C s' m m' := by
  have hndo : ((t₁ ++ ((i, k, G) :: t₂)).map (fun e => e.1)).Nodup := by rw [← ht]; exact hnd
  rcases c₂ with _ | ⟨⟨m₁, k₁, G₁⟩, c₂⟩
  ·
    simp only [List.nil_append] at hsplit
    have hadj := hsplit.symm.trans hs't
    rcases adj_append hadj with ⟨dd, hUd⟩ | ⟨dd, ht₂⟩ | ⟨hUe, ht₂⟩
    ·
      rcases List.eq_nil_or_concat t₁ with h0 | ⟨t₀, ⟨p, kp, Gp⟩, h1⟩
      · have := hU0 h0
        rw [this] at hUd
        simp at hUd
      · rw [List.concat_eq_append] at h1
        obtain ⟨Hp, hUp⟩ := hU1 t₀ p kp Gp h1
        rw [hUp] at hUd
        subst h1
        have hpq : ∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → ∀ a, a ∈ (t₀ ++ [(p, kp, Gp)]).map
            (fun e => e.1) → a ≠ q := by
          intro q kq Gq t₃ hq a ha
          exact label_ne_of_nodup hndo ha (by rw [hq]; simp)
        rcases List.eq_nil_or_concat dd with hdd | ⟨dd', z, hdd⟩
        · subst hdd
          have h3 : t₀ ++ [(p, kp, Hp)] = (c₁ ++ [(m, km, Gm)]) ++ [(m', km', Gm')] := by
            rw [hUd]; simp
          obtain ⟨h4, h5⟩ := last_eq h3
          simp only [Prod.mk.injEq] at h5
          obtain ⟨rfl, rfl, rfl⟩ := h5
          subst h4
          refine adj_transfer hC hnd hnd' hsol hsol' (o₁ := c₁) (o₂ := (i, k, G) :: t₂)
            (Gm' := Gp) (by rw [ht]; simp) hsplit
            (fun P x k y S b P' x' k' y' S' b' h₁ h₂ => hY _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ ?_)
            (fun P x k y S b P' x' k' y' S' b' h₁ h₂ => hX _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ ?_) hiso
          · intro t₀' p' kp' Gp' h6
            obtain ⟨-, h7⟩ := last_eq h6
            simp only [Prod.mk.injEq] at h7
            rw [← h7.1]
            exact hmm
          · intro q kq Gq t₃ hq
            exact hpq q kq Gq t₃ hq _ (by simp)
        · rw [List.concat_eq_append] at hdd
          subst hdd
          have h3 : t₀ ++ [(p, kp, Hp)] = (c₁ ++ (m, km, Gm) :: (m', km', Gm') :: dd') ++ [z] := by
            rw [hUd]; simp
          obtain ⟨h4, -⟩ := last_eq h3
          subst h4
          refine adj_transfer hC hnd hnd' hsol hsol' (o₁ := c₁)
            (o₂ := dd' ++ (p, kp, Gp) :: (i, k, G) :: t₂) (Gm' := Gm') (by rw [ht]; simp) hsplit
            (fun P x k y S b P' x' k' y' S' b' h₁ h₂ => hY _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ ?_)
            (fun P x k y S b P' x' k' y' S' b' h₁ h₂ => hX _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ ?_) hiso
          · intro t₀' p' kp' Gp' h6
            obtain ⟨-, h7⟩ := last_eq h6
            simp only [Prod.mk.injEq] at h7
            rw [← h7.1]
            have hnd2 : (((c₁ ++ (m, km, Gm) :: (m', km', Gm') :: dd') ++
                ([(p, kp, Gp)] ++ (i, k, G) :: t₂)).map (fun e => e.1)).Nodup := by
              simpa using hndo
            exact label_ne_of_nodup hnd2 (by simp) (by simp)
          · intro q kq Gq t₃ hq
            exact hpq q kq Gq t₃ hq m' (by simp)
    ·
      subst ht₂
      refine adj_transfer hC hnd hnd' hsol hsol' (o₁ := t₁ ++ (i, k, G) :: dd) (o₂ := c₃)
        (Gm' := Gm') (by rw [ht]; simp) hsplit
        (fun P x k y S b P' x' k' y' S' b' h₁ h₂ => hY _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ ?_)
        (fun P x k y S b P' x' k' y' S' b' h₁ h₂ => hX _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ ?_) hiso
      · intro t₀' p' kp' Gp' h6
        subst h6
        exact (label_ne_of_nodup hndo (b := m) (a := p') (by simp) (by simp)).symm
      · intro q kq Gq t₃ hq
        rcases dd with _ | ⟨d₀, dd⟩
        · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hq
          rw [← hq.1.1]
          exact hmm.symm
        · simp only [List.cons_append, List.cons.injEq] at hq
          obtain ⟨hq1, hq2⟩ := hq
          subst hq1
          have hnd3 : (((t₁ ++ [(i, k, G)]) ++ [(q, kq, Gq)]) ++
              (dd ++ (m, km, Gm) :: (m', km', Gm') :: c₃)).map (fun e => e.1) |>.Nodup := by
            simpa using hndo
          exact (label_ne_of_nodup hnd3 (a := q) (b := m') (by simp) (by simp)).symm
    ·
      rcases List.eq_nil_or_concat t₁ with h0 | ⟨t₀, ⟨p, kp, Gp⟩, h1⟩
      · have := hU0 h0
        rw [this] at hUe
        simp at hUe
      · rw [List.concat_eq_append] at h1
        obtain ⟨Hp, hUp⟩ := hU1 t₀ p kp Gp h1
        rw [hUp] at hUe
        obtain ⟨-, h5⟩ := last_eq hUe
        simp only [Prod.mk.injEq] at h5
        rw [← h5.1]
        exact hPQ t₀ p kp Gp m' km' Gm' c₃ h1 ht₂
  ·
    have hm : m ∈ l := hall' (m, km, Gm) (by rw [hsplit]; simp)
    have hm' : m' ∈ l := hall' (m', km', Gm') (by rw [hsplit]; simp)
    exact isolated_nonadj hC hsol' hnd' hsplit hm hm'

theorem isolated_transfer [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {s s' : TState ι α} {t₁ t₂ U : List (ι × List α × List α)} {i : ι} {k G : List α}
    (ht : s.tail = t₁ ++ (i, k, G) :: t₂) (hs't : s'.tail = U ++ t₂)
    (hU0 : t₁ = [] → U = [])
    (hU1 : ∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → ∃ Hp, U = t₀ ++ [(p, kp, Hp)])
    (hnd : s.labels.Nodup) (hnd' : s'.labels.Nodup)
    (hsol : SolA C l [] s.head s.tail) (hsol' : SolA C l [] s'.head s'.tail)
    (hall' : ∀ e ∈ s'.tail, e.1 ∈ l)
    (hY : ∀ a P x ka y S b P' x' ka' y' S' b', s.Occ C a P x ka y S b →
      s'.Occ C a P' x' ka' y' S' b' →
      (∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → a ≠ p) → y' = y)
    (hX : ∀ a P x ka y S b P' x' ka' y' S' b', s.Occ C a P x ka y S b →
      s'.Occ C a P' x' ka' y' S' b' →
      (∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q) → x' = x)
    (hPQ : ∀ t₀ p kp Gp q kq Gq t₃, t₁ = t₀ ++ [(p, kp, Gp)] → t₂ = (q, kq, Gq) :: t₃ →
      Isolated C s' p q)
    {m m' : ι} (hmm : m ≠ m') (hm : m ∈ s'.labels) (hm' : m' ∈ s'.labels)
    (hiso : Isolated C s m m') : Isolated C s' m m' := by
  rcases before_or hmm s'.tail hm hm' with ⟨c₁, ka, Ga, c₂, kb, Gb, c₃, h⟩ |
    ⟨c₁, kb, Gb, c₂, ka, Ga, c₃, h⟩
  · exact isolated_transfer_ord hC ht hs't hU0 hU1 hnd hnd' hsol hsol' hall' hY hX hPQ hmm h hiso
  · exact (isolated_transfer_ord hC ht hs't hU0 hU1 hnd hnd' hsol hsol' hall' hY hX hPQ
      hmm.symm h hiso.symm).symm

theorem occAux_facts [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t → b ∈ C.Root ∧ (C.τ + 1) * b.length ≤ k.length := by
  intro t
  induction t with
  | nil => intro _ _ h; simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g h
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at h
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.2⟩
    · rw [occAux_tail C hℓ] at h
      exact ih _ _ h

theorem closeCount_step [DecidableEq ι] {C : RankCtx α} {l : List ι} {s s' : TState ι α}
    {i m : ι} (hi : i ∈ l) (him : i ≠ m)
    (htr : ∀ m', m' ∈ l.erase i → m' ≠ m → Close C s' m m' → Close C s m m') :
    closeCount C (l.erase i) s' m ≤ closeCount C l s m ∧
      (Close C s m i → closeCount C (l.erase i) s' m + 1 ≤ closeCount C l s m) := by
  classical
  unfold closeCount
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
    (List.perm_cons_erase hi).countP_eq, List.countP_cons]
  have hmono : (l.erase i).countP (fun m' => decide (m' ≠ m ∧ Close C s' m m')) ≤
      (l.erase i).countP (fun m' => decide (m' ≠ m ∧ Close C s m m')) := by
    apply List.countP_mono_left
    intro x hx hfx
    simp only [decide_eq_true_eq] at hfx ⊢
    exact ⟨hfx.1, htr x hx hfx.1 hfx.2⟩
  constructor
  · split <;> omega
  · intro hc
    have hd : decide (i ≠ m ∧ Close C s m i) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨him, hc⟩
    simp only [hd, ↓reduceIte]
    omega

theorem c2_step_arith {τ S n K K' B U U' : ℕ} (hSτ : S ≤ τ)
    (hold : U + (4 * τ + 1 + K * (2 * τ + 1)) * B ≤ n * B)
    (hcase : (U' ≤ U ∧ K' ≤ K) ∨ (U' < U + (S * B + (τ + 1) * B) ∧ K' + 1 ≤ K)) :
    U' + (4 * τ + 1 + K' * (2 * τ + 1)) * B ≤ n * B := by
  have e1 : (4 * τ + 1 + K * (2 * τ + 1)) * B = (4 * τ + 1) * B + K * ((2 * τ + 1) * B) := by ring
  have e2 : (4 * τ + 1 + K' * (2 * τ + 1)) * B = (4 * τ + 1) * B + K' * ((2 * τ + 1) * B) := by
    ring
  have e3 : (2 * τ + 1) * B = τ * B + (τ + 1) * B := by ring
  have hSB : S * B ≤ τ * B := Nat.mul_le_mul_right _ hSτ
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := Nat.mul_le_mul_right ((2 * τ + 1) * B) h2
    omega
  · have := Nat.mul_le_mul_right ((2 * τ + 1) * B) h2
    have e4 : (K' + 1) * ((2 * τ + 1) * B) = K' * ((2 * τ + 1) * B) + (2 * τ + 1) * B := by ring
    omega

theorem closeCount_ge_one [DecidableEq ι] {C : RankCtx α} {l : List ι} {s : TState ι α}
    {i p : ι} (hp : p ∈ l) (hpi : p ≠ i) (hc : Close C s i p) : 1 ≤ closeCount C l s i := by
  classical
  unfold closeCount
  apply List.length_pos_of_mem (a := p)
  rw [List.mem_filter]
  exact ⟨hp, by simp only [decide_eq_true_eq]; exact ⟨hpi, hc⟩⟩

theorem closeCount_ge_two [DecidableEq ι] {C : RankCtx α} {l : List ι} {s : TState ι α}
    {i p q : ι} (hp : p ∈ l) (hq : q ∈ l) (hpi : p ≠ i) (hqi : q ≠ i) (hpq : p ≠ q)
    (hcp : Close C s i p) (hcq : Close C s i q) : 2 ≤ closeCount C l s i := by
  classical
  unfold closeCount
  have hpF : p ∈ l.filter (fun m' => decide (m' ≠ i ∧ Close C s i m')) := by
    rw [List.mem_filter]
    exact ⟨hp, by simp only [decide_eq_true_eq]; exact ⟨hpi, hcp⟩⟩
  have hqF : q ∈ (l.filter (fun m' => decide (m' ≠ i ∧ Close C s i m'))).erase p := by
    rw [List.mem_erase_of_ne (Ne.symm hpq), List.mem_filter]
    exact ⟨hq, by simp only [decide_eq_true_eq]; exact ⟨hqi, hcq⟩⟩
  have h1 := List.length_erase_of_mem hpF
  have h2 := List.length_pos_of_mem hqF
  omega

theorem occAux_mem [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t → m ∈ t.map (fun e => e.1) := by
  intro t
  induction t with
  | nil => intro _ _ h; simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g h
    by_cases hℓ : ℓ = m
    · subst hℓ; simp
    · rw [occAux_tail C hℓ] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)

theorem c2_after_step [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    {l : List ι} {s s' : TState ι α} {t₁ t₂ U : List (ι × List α × List α)} {i : ι}
    {k G : List α} (hs : Stable C l s) (hl : s.labels = l) (hi : i ∈ l)
    (hs' : s' = s.step C i) (ht : s.tail = t₁ ++ (i, k, G) :: t₂) (hs't : s'.tail = U ++ t₂)
    (hU0 : t₁ = [] → U = [])
    (hU1 : ∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → ∃ Hp, U = t₀ ++ [(p, kp, Hp)])
    (hRel : ∀ a P x ka y S b P' x' ka' y' S' b', a ≠ i → s.Occ C a P x ka y S b →
      s'.Occ C a P' x' ka' y' S' b' →
      ka' = ka ∧ b'.length = b.length ∧
      ((∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → a ≠ p) → y' = y) ∧
      ((∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q) → x' = x) ∧
      x'.length + y'.length < x.length + y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      x.length + y.length < x'.length + y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      (Isolated C s a i → x' = x ∧ y' = y))
    (hPQ : ∀ t₀ p kp Gp q kq Gq t₃, t₁ = t₀ ++ [(p, kp, Gp)] → t₂ = (q, kq, Gq) :: t₃ →
      Isolated C s' p q) :
    C2 C (l.erase i) s' := by
  have hnd : s.labels.Nodup := by rw [hl]; exact hs.1.1
  have hsol : SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have hsol' : SolA C l [] s'.head s'.tail := by
    rw [hs']
    exact hs.1.2 [i] (List.nodup_singleton i)
      (by intro j hj; rw [List.mem_singleton.mp hj]; exact hi)
  have hlab' : s'.labels = l.erase i := by rw [hs', TState.labels_step, hl]
  have hnd' : s'.labels.Nodup := by rw [hlab']; exact hs.1.1.erase i
  have hall' : ∀ e ∈ s'.tail, e.1 ∈ l := fun e he => by
    have h0 : e.1 ∈ s'.labels := List.mem_map.mpr ⟨e, he, rfl⟩
    rw [hlab'] at h0
    exact List.mem_of_mem_erase h0
  have hne : ∀ a P' x' ka' y' S' b', s'.Occ C a P' x' ka' y' S' b' → a ≠ i := by
    intro a P' x' ka' y' S' b' h₂ h0
    have h3 : a ∈ s'.labels := occAux_mem _ _ _ h₂
    rw [hlab', h0] at h3
    exact hs.1.1.not_mem_erase h3
  have hY : ∀ a P x ka y S b P' x' ka' y' S' b', s.Occ C a P x ka y S b →
      s'.Occ C a P' x' ka' y' S' b' →
      (∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → a ≠ p) → y' = y := by
    intro a P x ka y S b P' x' ka' y' S' b' h₁ h₂ hc
    exact (hRel a P x ka y S b P' x' ka' y' S' b' (hne _ _ _ _ _ _ _ h₂) h₁ h₂).2.2.1 hc
  have hX : ∀ a P x ka y S b P' x' ka' y' S' b', s.Occ C a P x ka y S b →
      s'.Occ C a P' x' ka' y' S' b' →
      (∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q) → x' = x := by
    intro a P x ka y S b P' x' ka' y' S' b' h₁ h₂ hc
    exact (hRel a P x ka y S b P' x' ka' y' S' b' (hne _ _ _ _ _ _ _ h₂) h₁ h₂).2.2.2.1 hc
  intro m hm P' x' k' y' S' b' hnew
  obtain ⟨hmi, hml⟩ := (hs.1.1.mem_erase_iff).mp hm
  obtain ⟨P, x, ka, y, S, b, hold⟩ := occ_exists_at hsol (by rw [hl]; exact hml)
  obtain ⟨e1, e2, -, -, hsz, -, hiso⟩ := hRel m P x ka y S b P' x' k' y' S' b' hmi hold hnew
  subst e1
  have htr : ∀ m', m' ∈ l.erase i → m' ≠ m → Close C s' m m' → Close C s m m' := by
    intro m' hm' hne' hc hiso'
    exact hc (isolated_transfer hC ht hs't hU0 hU1 hnd hnd' hsol hsol' hall' hY hX hPQ
      (Ne.symm hne') (by rw [hlab']; exact hm) (by rw [hlab']; exact hm') hiso')
  obtain ⟨hc1, hc2⟩ := closeCount_step hi (Ne.symm hmi) htr
  obtain ⟨-, hbud⟩ := hs.2 m hml _ _ _ _ _ _ hold
  obtain ⟨-, hk'⟩ := occAux_facts _ _ _ hnew
  rw [e2] at hk' ⊢
  constructor
  · simp only [List.length_append]
    omega
  · apply c2_step_arith hSτ hbud
    by_cases h0 : Isolated C s m i
    · obtain ⟨rfl, rfl⟩ := hiso h0
      exact Or.inl ⟨le_refl _, hc1⟩
    · refine Or.inr ⟨?_, hc2 h0⟩
      simp only [List.length_append]
      omega

theorem conv_r4 {t₂ : List (ι × List α × List α)} {a : ι} {X : Prop}
    (ha : a ∈ t₂.map (fun e => e.1))
    (r4 : ∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q → X) :
    (∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q) → X := by
  intro hc
  cases t₂ with
  | nil => simp at ha
  | cons e t₃ =>
    obtain ⟨q, kq, Gq⟩ := e
    exact r4 q kq Gq t₃ rfl (hc q kq Gq t₃ rfl)

theorem step_hyps [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    {l : List ι} {s : TState ι α} (hs : Stable C l s) (hA : s.word ∈ C.Can)
    (hl : s.labels = l) {i : ι} (hi : i ∈ l) :
    ∃ (t₁ t₂ U : List (ι × List α × List α)) (k G : List α),
      s.tail = t₁ ++ (i, k, G) :: t₂ ∧ (s.step C i).tail = U ++ t₂ ∧ (t₁ = [] → U = []) ∧
      (∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → ∃ Hp, U = t₀ ++ [(p, kp, Hp)]) ∧
      (∀ a P x ka y S b P' x' ka' y' S' b', a ≠ i → s.Occ C a P x ka y S b →
        (s.step C i).Occ C a P' x' ka' y' S' b' →
        ka' = ka ∧ b'.length = b.length ∧
        ((∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → a ≠ p) → y' = y) ∧
        ((∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q) → x' = x) ∧
        x'.length + y'.length < x.length + y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        x.length + y.length < x'.length + y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        (Isolated C s a i → x' = x ∧ y' = y)) ∧
      (∀ t₀ p kp Gp q kq Gq t₃, t₁ = t₀ ++ [(p, kp, Gp)] → t₂ = (q, kq, Gq) :: t₃ →
        Isolated C (s.step C i) p q) := by
  have hnd : s.labels.Nodup := by rw [hl]; exact hs.1.1
  have hsol : SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have hall : ∀ e ∈ s.tail, e.1 ∈ l := fun e he => by
    rw [← hl]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hnd' : (s.step C i).labels.Nodup := by rw [TState.labels_step]; exact hnd.erase i
  have hil : i ∈ s.labels := by rw [hl]; exact hi
  obtain ⟨t₁, k, G, t₂, ht⟩ := mem_split_label hil
  have hndo : ((t₁ ++ (i, k, G) :: t₂).map (fun e => e.1)).Nodup := by rw [← ht]; exact hnd
  have hni : ∀ e ∈ t₁, e.1 ≠ i := not_mem_left hndo
  have hsolA := solA_split t₁ _ [] s.head (by rw [← ht]; exact hsol)
  simp only [SolA] at hsolA
  obtain ⟨d⟩ := (hsolA.2.1 hi).data
  have hoi : s.Occ C i d.P₁ d.x k d.y d.S₁ d.c := by
    show OccAux C i _ _ _ _ _ _ [] s.head s.tail
    rw [ht]
    exact occ_mk hni (by rw [← preAt_gapAt]; exact d.hP) d.hS d.hM d.hc
      (IsCompl.fracPower d.hv) d.hk
  obtain ⟨-, hbudi⟩ := hs.2 i hi _ _ _ _ _ _ hoi
  obtain ⟨hrem, hv', h1, h2⟩ := d.remainder hC hSτ hbudi
  have hmemlab : ∀ a P x ka y S b, s.Occ C a P x ka y S b → a ≠ i →
      a ∈ (t₁ ++ (i, k, G) :: t₂).map (fun e => e.1) := by
    intro a P x ka y S b h _
    rw [← ht]
    exact occAux_mem _ _ _ h
  rcases List.eq_nil_or_concat t₁ with h0 | ⟨t₀, e₀, h1'⟩
  · subst h0
    have hst : s.step C i = ⟨d.H, t₂⟩ := step_first hC ht d
    refine ⟨[], t₂, [], k, G, ht, by rw [hst]; rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · intro t₀ p kp Gp h
      simp at h
    · intro a P x ka y S b P' x' ka' y' S' b' hai hold hnew
      have hat : a ∈ t₂.map (fun e => e.1) := by
        have := hmemlab a P x ka y S b hold hai
        simp only [List.nil_append, List.map_cons, List.mem_cons] at this
        exact this.resolve_left hai
      obtain ⟨r1, r2, r3, r4, r5, r5', r6⟩ := upd_rel_right hC hSτ ht (s' := s.step C i)
        (h' := d.H) (U := []) (by rw [hst]; rfl) hnd hnd' hA hsol hall d
        (by show [] ++ d.H ++ [] = [] ++ d.H; simp) hv' h1 h2 hat hold hnew
      subst r3
      exact ⟨r1, r2, fun _ => rfl, conv_r4 hat r4, by omega, by omega, fun hiso => ⟨r6 hiso, rfl⟩⟩
    · intro t₀ p kp Gp q kq Gq t₃ h
      simp at h
  · obtain ⟨p, kp, Gp⟩ := e₀
    rw [List.concat_eq_append] at h1'
    subst h1'
    have ht' : s.tail = t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂ := by rw [ht]; simp
    have hnot : ∀ q ∈ t₀, q.1 ≠ i := fun q hq => hni q (by simp [hq])
    have hpi : p ≠ i := hni (p, kp, Gp) (by simp)
    have hst : s.step C i = ⟨s.head, t₀ ++ (p, kp, d.H) :: t₂⟩ := step_after hC hpi ht' hnot d
    have epre : preAt [] s.head (t₀ ++ [(p, kp, Gp)]) = [] ++ s.head ++ flat t₀ ++ kp := by
      rw [preAt_concat, preAt_gapAt]
    have hU : [] ++ s.head ++ flat (t₀ ++ [(p, kp, d.H)]) =
        preAt [] s.head (t₀ ++ [(p, kp, Gp)]) ++ d.H := by
      have e1 : [] ++ s.head ++ flat (t₀ ++ [(p, kp, d.H)]) =
          ([] ++ s.head ++ flat t₀ ++ kp) ++ d.H := by
        rw [flat_append]
        simp [flat, List.append_assoc]
      exact e1.trans (congrArg (fun z => z ++ d.H) epre.symm)
    have hst' : s.step C i = ⟨s.head, (t₀ ++ [(p, kp, d.H)]) ++ t₂⟩ := by rw [hst]; simp
    refine ⟨t₀ ++ [(p, kp, Gp)], t₂, t₀ ++ [(p, kp, d.H)], k, G, ht, by rw [hst'],
      fun h => by simp at h, ?_, ?_, ?_⟩
    · intro t₀' p' kp' Gp' h
      obtain ⟨h3, h4⟩ := last_eq h
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl⟩ := h4
      subst h3
      exact ⟨d.H, rfl⟩
    · intro a P x ka y S b P' x' ka' y' S' b' hai hold hnew
      have hmem := hmemlab a P x ka y S b hold hai
      rw [List.map_append, List.mem_append] at hmem
      rcases hmem with ha | ha
      · have hnew' : (⟨s.head, t₀ ++ (p, kp, d.H) :: t₂⟩ : TState ι α).Occ C a P' x' ka' y' S'
            b' := by rw [← hst]; exact hnew
        obtain ⟨r1, r2, r3, r4, r5, r5', r6⟩ :=
          upd_rel_left hC hSτ ht' hnd hA hsol hall d hv' h1 h2 ha hold hnew'
        subst r3
        refine ⟨r1, r2, fun hc => r4 (hc t₀ p kp Gp rfl), fun _ => rfl, by omega, by omega,
          fun hiso => ⟨rfl, r6 hiso⟩⟩
      · have ha' : a ∈ t₂.map (fun e => e.1) := by
          simp only [List.map_cons, List.mem_cons] at ha
          exact ha.resolve_left hai
        obtain ⟨r1, r2, r3, r4, r5, r5', r6⟩ := upd_rel_right hC hSτ ht (s' := s.step C i)
          (h' := s.head) (U := t₀ ++ [(p, kp, d.H)]) hst' hnd hnd' hA hsol hall d hU hv' h1 h2
          ha' hold hnew
        subst r3
        exact ⟨r1, r2, fun _ => rfl, conv_r4 ha' r4, by omega, by omega,
          fun hiso => ⟨r6 hiso, rfl⟩⟩
    · intro t₀' p' kp' Gp' q kq Gq t₃ h hq
      obtain ⟨h3, h4⟩ := last_eq h
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl⟩ := h4
      subst h3 hq
      have hpl : p ∈ l := hall (p, kp, Gp) (by rw [ht']; simp)
      have hql : q ∈ l := hall (q, kq, Gq) (by rw [ht']; simp)
      have hqi : q ≠ i := by
        intro h0
        have h5 : ((t₀ ++ [(p, kp, Gp)] ++ [(i, k, G)]) ++ (q, kq, Gq) :: t₃).map
            (fun e => e.1) |>.Nodup := by simpa using hndo
        exact not_mem_left h5 (i, k, G) (by simp) h0.symm
      have hpq : p ≠ q := by
        intro h0
        have h5 : ((t₀ ++ [(p, kp, Gp)] ++ [(i, k, G)]) ++ (q, kq, Gq) :: t₃).map
            (fun e => e.1) |>.Nodup := by simpa using hndo
        exact not_mem_left h5 (p, kp, Gp) (by simp) h0
      rw [hst]
      exact iso_pq hC hSτ ht' hnd hA hsol d hrem h1 h2
        (fun hc => closeCount_ge_one hpl hpi hc.symm)
        (fun hc => closeCount_ge_one hql hqi hc.symm)
        (fun hc hc' => closeCount_ge_two hpl hql hpi hqi hpq hc.symm hc'.symm)

theorem cor_4_58 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    {l : List ι} {s : TState ι α} (hs : Stable C l s) (hA : s.word ∈ C.Can)
    (hl : s.labels = l) {i : ι} (hi : i ∈ l) : Stable C (l.erase i) (s.step C i) := by
  obtain ⟨t₁, t₂, U, k, G, ht, hs't, hU0, hU1, hRel, hPQ⟩ := step_hyps hC hSτ hs hA hl hi
  exact ⟨cor_4_58_c1 hs.1 hi, c2_after_step hC hSτ hs hl hi rfl ht hs't hU0 hU1 hRel hPQ⟩

theorem rel_after_step [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ)
    {l : List ι} {s : TState ι α} (hs : Stable C l s) (hA : s.word ∈ C.Can)
    (hl : s.labels = l) {i : ι} (hi : i ∈ l) {m : ι} (hmi : m ≠ i)
    {P x km y S b P' x' km' y' S' b' : List α} (hold : s.Occ C m P x km y S b)
    (hnew : (s.step C i).Occ C m P' x' km' y' S' b') :
    km' = km ∧ b'.length = b.length ∧
      x'.length + y'.length < x.length + y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      x.length + y.length < x'.length + y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      (Isolated C s m i → x' = x ∧ y' = y) ∧
      closeCount C (l.erase i) (s.step C i) m ≤ closeCount C l s m ∧
      (Close C s m i → closeCount C (l.erase i) (s.step C i) m + 1 ≤ closeCount C l s m) := by
  obtain ⟨t₁, t₂, U, k, G, ht, hs't, hU0, hU1, hRel, hPQ⟩ := step_hyps hC hSτ hs hA hl hi
  obtain ⟨e1, e2, hY₀, hX₀, hsz1, hsz2, hiso⟩ := hRel m P x km y S b P' x' km' y' S' b' hmi hold hnew
  refine ⟨e1, e2, hsz1, hsz2, hiso, ?_⟩
  have hnd : s.labels.Nodup := by rw [hl]; exact hs.1.1
  have hsol : SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have hsol' : SolA C l [] (s.step C i).head (s.step C i).tail :=
    hs.1.2 [i] (List.nodup_singleton i) (by intro j hj; rw [List.mem_singleton.mp hj]; exact hi)
  have hlab' : (s.step C i).labels = l.erase i := by rw [TState.labels_step, hl]
  have hnd' : (s.step C i).labels.Nodup := by rw [hlab']; exact hs.1.1.erase i
  have hall' : ∀ e ∈ (s.step C i).tail, e.1 ∈ l := fun e he => by
    have h0 : e.1 ∈ (s.step C i).labels := List.mem_map.mpr ⟨e, he, rfl⟩
    rw [hlab'] at h0
    exact List.mem_of_mem_erase h0
  have hne : ∀ a P' x' ka' y' S' b', (s.step C i).Occ C a P' x' ka' y' S' b' → a ≠ i := by
    intro a P' x' ka' y' S' b' h₂ h0
    have h3 : a ∈ (s.step C i).labels := occAux_mem _ _ _ h₂
    rw [hlab', h0] at h3
    exact hs.1.1.not_mem_erase h3
  have hY : ∀ a P x ka y S b P' x' ka' y' S' b', s.Occ C a P x ka y S b →
      (s.step C i).Occ C a P' x' ka' y' S' b' →
      (∀ t₀ p kp Gp, t₁ = t₀ ++ [(p, kp, Gp)] → a ≠ p) → y' = y := by
    intro a P x ka y S b P' x' ka' y' S' b' h₁ h₂ hc
    exact (hRel a P x ka y S b P' x' ka' y' S' b' (hne _ _ _ _ _ _ _ h₂) h₁ h₂).2.2.1 hc
  have hX : ∀ a P x ka y S b P' x' ka' y' S' b', s.Occ C a P x ka y S b →
      (s.step C i).Occ C a P' x' ka' y' S' b' →
      (∀ q kq Gq t₃, t₂ = (q, kq, Gq) :: t₃ → a ≠ q) → x' = x := by
    intro a P x ka y S b P' x' ka' y' S' b' h₁ h₂ hc
    exact (hRel a P x ka y S b P' x' ka' y' S' b' (hne _ _ _ _ _ _ _ h₂) h₁ h₂).2.2.2.1 hc
  have hm : m ∈ (s.step C i).labels := occAux_mem _ _ _ hnew
  have htr : ∀ m', m' ∈ l.erase i → m' ≠ m → Close C (s.step C i) m m' → Close C s m m' := by
    intro m' hm' hne' hc hiso'
    exact hc (isolated_transfer hC ht hs't hU0 hU1 hnd hnd' hsol hsol' hall' hY hX hPQ
      (Ne.symm hne') hm (by rw [hlab']; exact hm') hiso')
  exact closeCount_step hi (Ne.symm hmi) htr

theorem lemma_4_59 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ) :
    ∀ (σ l : List ι) (s : TState ι α), Stable C l s → s.word ∈ C.Can → s.labels = l →
      σ.Nodup → (∀ i ∈ σ, i ∈ l) → ∀ w, w ∈ l → w ∉ σ →
      ∀ P x kw y S b P' x' kw' y' S' b', s.Occ C w P x kw y S b →
        (s.run C σ).Occ C w P' x' kw' y' S' b' →
        kw' = kw ∧ b'.length = b.length ∧ ∃ j, j ≤ closeCount C l s w ∧
          (j = 0 → x' = x ∧ y' = y) ∧
          (j ≠ 0 → x'.length + y'.length < x.length + y.length +
              j * (C.S * b.length + (C.τ + 1) * b.length) ∧
            x.length + y.length < x'.length + y'.length +
              j * (C.S * b.length + (C.τ + 1) * b.length)) := by
  intro σ
  induction σ with
  | nil =>
    intro l s _ _ _ _ _ w _ _ P x kw y S b P' x' kw' y' S' b' h₁ h₂
    obtain ⟨u1, u2, u3, u4, -, u6⟩ := TState.occ_unique hC h₁ h₂
    subst u1 u2 u3 u4
    exact ⟨rfl, u6, 0, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  | cons i σ ih =>
    intro l s hs hA hl hσ hsub w hwl hwσ P x kw y S b P' x' kw' y' S' b' h₁ h₂
    have hil : i ∈ l := hsub i (by simp)
    have hwi : w ≠ i := fun h => hwσ (by simp [h])
    have hσ' := List.nodup_cons.mp hσ
    have hsol : SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
    have hs₁ := cor_4_58 hC hSτ hs hA hl hil
    have hA₁ := word_step_mem hC hsol hA hil
    have hl₁ : (s.step C i).labels = l.erase i := by rw [TState.labels_step, hl]
    have hsub₁ : ∀ j ∈ σ, j ∈ l.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hσ'.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub j (List.mem_cons_of_mem _ hj))
    have hwl₁ : w ∈ l.erase i := (List.mem_erase_of_ne hwi).mpr hwl
    have hsol₁ : SolA C (l.erase i) [] (s.step C i).head (s.step C i).tail :=
      hs₁.1.2 [] List.nodup_nil (by intro j hj; cases hj)
    obtain ⟨Pm, xm, km, ym, Sm, bm, hm⟩ :=
      occ_exists_at hsol₁ (by rw [hl₁]; exact hwl₁)
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rel_after_step hC hSτ hs hA hl hil hwi h₁ hm
    rw [run_cons] at h₂
    obtain ⟨q1, q2, j, hj, hj0, hj1⟩ := ih (l.erase i) (s.step C i) hs₁ hA₁ hl₁ hσ'.2 hsub₁ w
      hwl₁ (fun h => hwσ (List.mem_cons_of_mem _ h)) _ _ _ _ _ _ _ _ _ _ _ _ hm h₂
    subst r1 q1
    refine ⟨rfl, q2.trans r2, ?_⟩
    rw [r2] at hj1
    by_cases hiso : Isolated C s w i
    · obtain ⟨rfl, rfl⟩ := r5 hiso
      exact ⟨j, hj.trans r6, hj0, hj1⟩
    · have hD : 0 < C.S * b.length + (C.τ + 1) * b.length := by
        have hbl := (hC.root_primitive b (occAux_root _ _ _ h₁)).length_pos
        have : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hbl
        omega
      refine ⟨j + 1, by have := r7 hiso; omega, fun h => absurd h (by omega), fun _ => ?_⟩
      have e : (j + 1) * (C.S * b.length + (C.τ + 1) * b.length) =
          j * (C.S * b.length + (C.τ + 1) * b.length) + (C.S * b.length + (C.τ + 1) * b.length) :=
        by ring
      rw [e]
      by_cases hj' : j = 0
      · obtain ⟨rfl, rfl⟩ := hj0 hj'
        subst hj'
        omega
      · have := hj1 hj'
        omega

end Stb

end BurnsideOdd
