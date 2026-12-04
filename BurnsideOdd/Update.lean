import BurnsideOdd.Corr

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.update_left (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ N₂ b : List α}
    (hL : L = (P₁ ++ x ++ k) ++ N₂) (hsep : C.Sep N₂)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hyS : y ++ S₁ = N₂ ++ (u ++ R))
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1) :
    ∃ Ml, Ml ≠ [] ∧ N₂ = Ml ++ D₁ ∧ L' = (P₁ ++ x ++ k) ++ Ml ∧
      ∃ y' S', Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧ C.MaxOcc P₁ (x ++ k ++ y') S' ∧
        y'.length < y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        y.length < y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ((∃ B, B ≠ [] ∧ Ml = y' ++ B) ∨
          (∃ Y, y' = Ml ++ Y ∧ ((∃ bs, D₃ = Y ++ bs) ∨
            (∃ as ds, Y = D₃ ++ as ∧ v' = as ++ ds ∧ ds ≠ [])))) := by
  have hbl := (hC.root_primitive b hb).length_pos
  have hpos : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hbl
  have T' := T
  rw [hL] at T'
  obtain ⟨w, bw, hbw, hw, hwN, hwlen⟩ := hsep
  obtain ⟨Ml, hMl, hN₂, hL'⟩ := hC.isolated_left T' hbw hw hwN hwlen
  refine ⟨Ml, hMl, hN₂, hL', ?_⟩
  have hyS' : y ++ S₁ = Ml ++ (D₁ ++ (u ++ R)) := by
    rw [hyS, hN₂]
    simp [List.append_assoc]
  have main : ∀ X, y = Ml ++ X → D₁ ++ (u ++ R) = X ++ S₁ →
      ∃ y' S', Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧ C.MaxOcc P₁ (x ++ k ++ y') S' ∧
        y'.length < y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        y.length < y'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ((∃ B, B ≠ [] ∧ Ml = y' ++ B) ∨
          (∃ Y, y' = Ml ++ Y ∧ ((∃ bs, D₃ = Y ++ bs) ∨
            (∃ as ds, Y = D₃ ++ as ∧ v' = as ++ ds ∧ ds ≠ [])))) := by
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
        rw [hL, hN₂]
        simp [List.append_assoc]
      have h0 := (hmax.2 (x ++ k ++ Ml ++ D₁) as P₁ S₁ hLe hRa hfr).1
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact hMl (List.eq_nil_of_length_eq_zero (by omega))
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
        refine ⟨Ml ++ Y, S', by rw [hB]; simp [List.append_assoc], ?_, ?_, ?_,
          Or.inr ⟨Y, rfl, hposn⟩⟩
        · have e2 : x ++ k ++ (Ml ++ Y) = (x ++ k ++ Ml) ++ Y := by
            simp [List.append_assoc]
          rw [e2]
          exact hMn
        · rw [List.length_append]
          omega
        · rw [List.length_append]
          omega
  rcases List.append_eq_append_iff.mp hyS' with ⟨B, hMlB, hS₁⟩ | ⟨X, hyX, hXS⟩
  · by_cases hB : B = []
    · exact main [] (by simp [hMlB, hB]) (by simp [hS₁, hB])
    · have hM' : C.MaxOcc P₁ (x ++ k ++ y) (B ++ (D₃ ++ v' ++ E₃ ++ R')) := by
        rw [hS₁] at hM
        exact hM.change_right hB
      exact ⟨y, B ++ (D₃ ++ v' ++ E₃ ++ R'), by rw [hMlB]; simp [List.append_assoc], hM',
        by omega, by omega, Or.inl ⟨B, hB, hMlB⟩⟩
  · exact main X hyX hXS

theorem Axioms.update_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ N₁ b : List α}
    (hR : R = N₁ ++ (k ++ y ++ S₁)) (hsep : C.Sep N₁)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hPx : P₁ ++ x = (L ++ u) ++ N₁)
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1) :
    ∃ Mr, Mr ≠ [] ∧ N₁ = E₂ ++ Mr ∧ R' = Mr ++ (k ++ y ++ S₁) ∧
      ∃ P' x', (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧ C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
        x'.length < x.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        x.length < x'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ((∃ B, B ≠ [] ∧ Mr = B ++ x') ∨
          (∃ Y, x' = Y ++ Mr ∧ ((∃ as, E₃ = as ++ Y) ∨
            (∃ cs bs, Y = bs ++ E₃ ∧ v' = cs ++ bs ∧ cs ≠ [])))) := by
  have hbl := (hC.root_primitive b hb).length_pos
  have hpos : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hbl
  have T' := T
  rw [hR] at T'
  obtain ⟨w, bw, hbw, hw, hwN, hwlen⟩ := hsep
  obtain ⟨Mr, hMr, hN₁, hR'⟩ := hC.isolated_right T' hbw hw hwN hwlen
  refine ⟨Mr, hMr, hN₁, hR', ?_⟩
  have hPx' : P₁ ++ x = ((L ++ u) ++ E₂) ++ Mr := by
    rw [hPx, hN₁]
    simp [List.append_assoc]
  have main : ∀ X, x = X ++ Mr → P₁ ++ X = (L ++ u) ++ E₂ →
      ∃ P' x', (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧ C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
        x'.length < x.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        x.length < x'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ((∃ B, B ≠ [] ∧ Mr = B ++ x') ∨
          (∃ Y, x' = Y ++ Mr ∧ ((∃ as, E₃ = as ++ Y) ∨
            (∃ cs bs, Y = bs ++ E₃ ∧ v' = cs ++ bs ∧ cs ≠ [])))) := by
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
        rw [hR, hN₁]
        simp [List.append_assoc]
      have h0 := (hmax.2 as (E₂ ++ Mr ++ k ++ y) P₁ S₁ hLa hRe hfr).2
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact hMr (List.eq_nil_of_length_eq_zero (by omega))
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
        refine ⟨P', Y ++ Mr, by rw [hB]; simp [List.append_assoc], ?_, ?_, ?_,
          Or.inr ⟨Y, rfl, hposn⟩⟩
        · have e2 : (Y ++ Mr) ++ k ++ y = Y ++ (Mr ++ k ++ y) := by
            simp [List.append_assoc]
          rw [e2]
          exact hMn
        · rw [List.length_append]
          omega
        · rw [List.length_append]
          omega
  rcases List.append_eq_append_iff.mp hPx' with ⟨as, hLas, hxas⟩ | ⟨B, hP₁B, hMrB⟩
  · exact main as hxas hLas.symm
  · by_cases hB : B = []
    · exact main [] (by simp [hMrB, hB]) (by simp [hP₁B, hB])
    · have hM' : C.MaxOcc ((L' ++ D₃ ++ v' ++ E₃) ++ B) (x ++ k ++ y) S₁ := by
        rw [hP₁B] at hM
        exact hM.change_left hB
      exact ⟨(L' ++ D₃ ++ v' ++ E₃) ++ B, x, by rw [hMrB]; simp [List.append_assoc], hM',
        by omega, by omega, Or.inl ⟨B, hB, hMrB⟩⟩

end RankCtx

end BurnsideOdd
