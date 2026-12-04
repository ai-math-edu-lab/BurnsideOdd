import BurnsideOdd.Section72f

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

section Ctx

variable {α : Type*} {C : RankCtx α}

theorem maxOcc_restrR {P w S₁ S₂ : List α} (h : C.MaxOcc P w (S₁ ++ S₂)) : C.MaxOcc P w S₁ :=
  ⟨h.1, fun x y L₀ R₀ hL hR hf =>
    h.2 x y L₀ (R₀ ++ S₂) hL (by rw [hR, List.append_assoc]) hf⟩

theorem maxOcc_restrL {P₁ P₂ w S : List α} (h : C.MaxOcc (P₁ ++ P₂) w S) : C.MaxOcc P₂ w S :=
  ⟨h.1, fun x y L₀ R₀ hL hR hf =>
    h.2 x y (P₁ ++ L₀) R₀ (by rw [hL, List.append_assoc]) hR hf⟩

theorem maxOcc_extR {P w S₁ S₂ : List α} (h : C.MaxOcc P w S₁) (hne : S₁ ≠ []) :
    C.MaxOcc P w (S₁ ++ S₂) := by
  refine ⟨h.1, fun x y L₀ R₀ hL hR hf => ?_⟩
  rcases List.append_eq_append_iff.mp hR.symm with ⟨a', hS₁, -⟩ | ⟨c', hy, -⟩
  · exact h.2 x y L₀ a' hL hS₁ hf
  · exfalso
    have hf' : C.IsFrac (x ++ w ++ S₁) := by
      obtain ⟨c, hc, hfc⟩ := hf
      exact ⟨c, hc, S47.frac_sub hfc ⟨[], c', by rw [hy]; simp [List.append_assoc]⟩⟩
    exact hne (h.2 x S₁ L₀ [] hL (by simp) hf').2

theorem maxOcc_extL {P₁ P₂ w S : List α} (h : C.MaxOcc P₁ w S) (hne : P₁ ≠ []) :
    C.MaxOcc (P₂ ++ P₁) w S := by
  refine ⟨h.1, fun x y L₀ R₀ hL hR hf => ?_⟩
  rcases List.append_eq_append_iff.mp hL with ⟨a', -, hP₁⟩ | ⟨c', -, hx⟩
  · exact h.2 x y a' R₀ hP₁ hR hf
  · exfalso
    have hf' : C.IsFrac (P₁ ++ w ++ y) := by
      obtain ⟨c, hc, hfc⟩ := hf
      exact ⟨c, hc, S47.frac_sub hfc ⟨c', [], by rw [hx]; simp [List.append_assoc]⟩⟩
    exact hne (h.2 P₁ y [] R₀ (by simp) hR hf').1

theorem pos_cover {P w S A y B : List α} (h : P ++ w ++ S = A ++ y ++ B)
    (h1 : P.length ≤ A.length) (h2 : A.length + y.length ≤ P.length + w.length) :
    ∃ x w', w = x ++ y ++ w' ∧ A = P ++ x ∧ B = w' ++ S := by
  have e : P ++ (w ++ S) = A ++ (y ++ B) := by simpa [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp e with ⟨a', hA, hwS⟩ | ⟨c', hP, hyB⟩
  · have hl : A.length = P.length + a'.length := by rw [hA, List.length_append]
    have e2 : w ++ S = (a' ++ y) ++ B := by rw [hwS, List.append_assoc]
    rcases List.append_eq_append_iff.mp e2 with ⟨e, he, hS⟩ | ⟨e, hw, hB⟩
    · have hl2 := congrArg List.length he
      simp only [List.length_append] at hl2
      have he0 : e = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst he0
      exact ⟨a', [], by rw [List.append_nil] at he; rw [he]; simp, hA, by simpa using hS.symm⟩
    · exact ⟨a', e, hw, hA, hB⟩
  · have hl := congrArg List.length hP
    simp only [List.length_append] at hl
    have hc0 : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0
    rw [List.append_nil] at hP
    subst hP
    have e2 : w ++ S = y ++ B := by simpa using hyB.symm
    rcases List.append_eq_append_iff.mp e2 with ⟨e, he, hS⟩ | ⟨e, hw, hB⟩
    · have hl2 := congrArg List.length he
      simp only [List.length_append] at hl2
      have he0 : e = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst he0
      exact ⟨[], [], by rw [List.append_nil] at he; rw [he]; simp, by simp, by simpa using hS.symm⟩
    · exact ⟨[], e, by rw [hw]; simp, by simp, hB⟩

theorem cover_uniq (hC : C.Axioms) {A y B b : List α} (hb : b ∈ C.Root) (hfy : FracPower b y)
    (hy : (C.τ + 1) * b.length ≤ y.length) {t t' : List α × List α × List α}
    (ht : A ++ y ++ B = t.1 ++ t.2.1 ++ t.2.2) (hM : C.MaxOcc t.1 t.2.1 t.2.2)
    (h1 : t.1.length ≤ A.length) (h2 : A.length + y.length ≤ t.1.length + t.2.1.length)
    (ht' : A ++ y ++ B = t'.1 ++ t'.2.1 ++ t'.2.2) (hM' : C.MaxOcc t'.1 t'.2.1 t'.2.2)
    (h1' : t'.1.length ≤ A.length) (h2' : A.length + y.length ≤ t'.1.length + t'.2.1.length) :
    t = t' := by
  obtain ⟨P, w, S⟩ := t
  obtain ⟨P', w', S'⟩ := t'
  simp only at ht hM h1 h2 ht' hM' h1' h2'
  obtain ⟨x, v, hw, hA, hB⟩ := pos_cover ht.symm h1 h2
  obtain ⟨x', v', hw', hA', hB'⟩ := pos_cover ht'.symm h1' h2'
  subst hw hw'
  obtain ⟨ex, ev⟩ := hC.maxOcc_unique hM hM' (hA.symm.trans hA') (hB.symm.trans hB') hb hfy hy
  subst ex ev
  have eP : P = P' := List.append_cancel_right (hA.symm.trans hA')
  have eS : S = S' := List.append_cancel_left (hB.symm.trans hB')
  subst eP eS
  rfl

theorem inside_eq {A y B : List α} (hy : C.IsFrac y) {P w S : List α}
    (ht : P ++ w ++ S = A ++ y ++ B) (hM : C.MaxOcc P w S)
    (h1 : A.length ≤ P.length) (h2 : P.length + w.length ≤ A.length + y.length) :
    P.length = A.length ∧ P.length + w.length = A.length + y.length := by
  obtain ⟨e, f, hy', hP, hS⟩ := pos_cover ht.symm h1 h2
  have hfr : C.IsFrac (e ++ w ++ f) := by rw [← hy']; exact hy
  obtain ⟨he, hf⟩ := hM.2 e f A B hP hS hfr
  subst he hf
  constructor
  · rw [hP]; simp
  · rw [hP, hy']; simp

end Ctx

section Insert

variable {α : Type*} {C : RankCtx α}

open S47

theorem dsum_insert (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {U x₁ x₂ V p c : List α}
    {N : ℕ} (hc : c ∈ C.Root) (hf : FracPower c (x₁ ++ p ++ x₂))
    (hf' : FracPower c (x₁ ++ x₂)) (hp : p.length = N * c.length)
    (h₁ : (C.τ + 1) * c.length ≤ x₁.length) (h₂ : (C.τ + 1) * c.length ≤ x₂.length)
    (hbig : k * c.length ≤ ((x₁ ++ x₂).length : ℚ)) :
    dsum C k (U ++ x₁ ++ x₂ ++ V) + N ≤ dsum C k (U ++ x₁ ++ p ++ x₂ ++ V) := by
  classical
  have hcp := root_pos hC hc
  have hcq : (0 : ℚ) < c.length := by exact_mod_cast hcp
  obtain ⟨Y, hY⟩ : ∃ Y, Y = U ++ x₁ ++ x₂ ++ V := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = U ++ x₁ ++ p ++ x₂ ++ V := ⟨_, rfl⟩
  rw [← hY, ← hZ]
  obtain ⟨P₀, s, t, S₀, hU, hV, hMW⟩ := C.exists_maxOcc ⟨c, hc, hf'⟩ U V
  obtain ⟨c₀, hc₀, hfW⟩ := hMW.1
  have hc₀l : c₀.length = c.length :=
    hC.root_length_eq hc hc₀ (frac_sub hf' ⟨[], x₂, rfl⟩)
      (frac_sub hfW ⟨s, x₂ ++ t, by simp [List.append_assoc]⟩) h₁
  set tW : List α × List α × List α := (P₀, s ++ (x₁ ++ x₂) ++ t, S₀) with htW
  have hYW : Y = P₀ ++ (s ++ (x₁ ++ x₂) ++ t) ++ S₀ := by
    rw [hY, hU, hV]; simp [List.append_assoc]
  have hWbig : Big C k (s ++ (x₁ ++ x₂) ++ t) := by
    refine ⟨c₀, hc₀, hfW, ?_⟩
    rw [hc₀l]
    have : ((x₁ ++ x₂).length : ℚ) ≤ (s ++ (x₁ ++ x₂) ++ t).length := by
      exact_mod_cast (by simp only [List.length_append]; omega)
    linarith
  have hWmem : tW ∈ occs C k Y := mem_occs.mpr ⟨hYW, hMW, hWbig⟩
  have hfT : FracPower c₀ (s ++ x₁ ++ p ++ x₂ ++ t) := by
    have g1 := frac_glue (c := c₀) (d := c) (x₁ := s) (x₂ := x₁) (y := p ++ x₂)
      (by rw [hc₀l]; exact hcp) hc₀l (frac_sub hfW ⟨[], x₂ ++ t, by simp [List.append_assoc]⟩)
      (by rw [← List.append_assoc]; exact hf) (by rw [hc₀l]; nlinarith)
    have g2 := frac_glue (c := c₀) (d := c₀) (x₁ := s ++ x₁ ++ p) (x₂ := x₂) (y := t)
      (by rw [hc₀l]; exact hcp) rfl (by simpa [List.append_assoc] using g1)
      (frac_sub hfW ⟨s ++ x₁, [], by simp [List.append_assoc]⟩) (by rw [hc₀l]; nlinarith)
    exact g2
  obtain ⟨P₁, x', y', S₁, hP₀, hS₀, hMZ⟩ := C.exists_maxOcc ⟨c₀, hc₀, hfT⟩ P₀ S₀
  set tZ : List α × List α × List α := (P₁, x' ++ (s ++ x₁ ++ p ++ x₂ ++ t) ++ y', S₁) with htZ
  have hZZ : Z = P₁ ++ (x' ++ (s ++ x₁ ++ p ++ x₂ ++ t) ++ y') ++ S₁ := by
    rw [hZ, hU, hV, hP₀, hS₀]; simp [List.append_assoc]
  have hlenT : (s ++ x₁ ++ p ++ x₂ ++ t).length =
      (s ++ (x₁ ++ x₂) ++ t).length + N * c.length := by
    simp only [List.length_append, hp]; omega
  have hTbig : Big C k (s ++ x₁ ++ p ++ x₂ ++ t) := by
    refine ⟨c₀, hc₀, hfT, ?_⟩
    rw [hc₀l]
    have : ((x₁ ++ x₂).length : ℚ) ≤ (s ++ x₁ ++ p ++ x₂ ++ t).length := by
      exact_mod_cast (by simp only [List.length_append]; omega)
    linarith
  have hZmem : tZ ∈ occs C k Z :=
    mem_occs.mpr ⟨hZZ, hMZ, (meas_le hC hk hTbig hMZ.1 ⟨x', y', rfl⟩).2⟩
  have hgain : meas C (s ++ (x₁ ++ x₂) ++ t) + N ≤ meas C tZ.2.1 := by
    have h1 := (meas_le hC hk hTbig hMZ.1 ⟨x', y', rfl⟩).1
    have hheavyW : (C.τ + 1) * c₀.length ≤ (s ++ (x₁ ++ x₂) ++ t).length := by
      rw [hc₀l]; simp only [List.length_append]; omega
    have hheavyT : (C.τ + 1) * c₀.length ≤ (s ++ x₁ ++ p ++ x₂ ++ t).length := by
      rw [hlenT]; omega
    rw [meas_eq hC hc₀ hfW hheavyW]
    rw [meas_eq hC hc₀ hfT hheavyT, hlenT, hc₀l] at h1
    have hcne : (c.length : ℚ) ≠ 0 := hcq.ne'
    have e : (((s ++ (x₁ ++ x₂) ++ t).length + N * c.length : ℕ) : ℚ) / c.length =
        ((s ++ (x₁ ++ x₂) ++ t).length : ℚ) / c.length + N := by
      push_cast
      field_simp
    rw [hc₀l]
    linarith
  have hWpos1 : P₀.length ≤ U.length := by rw [hU, List.length_append]; omega
  have hWpos2 : (U ++ x₁).length + x₂.length ≤ P₀.length + (s ++ (x₁ ++ x₂) ++ t).length := by
    rw [hU]; simp only [List.length_append]; omega
  have hZpos1 : tZ.1.length ≤ U.length := by
    show P₁.length ≤ U.length
    rw [hU, hP₀]; simp only [List.length_append]; omega
  have hZpos2 : (U ++ x₁ ++ p ++ x₂).length ≤ tZ.1.length + tZ.2.1.length := by
    show _ ≤ P₁.length + (x' ++ (s ++ x₁ ++ p ++ x₂ ++ t) ++ y').length
    rw [hU, hP₀]; simp only [List.length_append]; omega
  have hfx₁ : FracPower c x₁ := frac_sub hf' ⟨[], x₂, rfl⟩
  have hfx₂ : FracPower c x₂ := frac_sub hf' ⟨x₁, [], by simp⟩
  have classify : ∀ z ∈ occs C k Y, z = tW ∨ z.1.length + z.2.1.length < (U ++ x₁).length ∨
      (U ++ x₁).length < z.1.length := by
    intro z hz
    obtain ⟨hzY, hzM, -⟩ := mem_occs.mp hz
    by_contra hcon
    push Not at hcon
    obtain ⟨hne, hc1, hc2⟩ := hcon
    by_cases hA : z.1.length ≤ U.length ∧ U.length + x₁.length ≤ z.1.length + z.2.1.length
    · apply hne
      exact cover_uniq hC hc hfx₁ h₁ (A := U) (B := x₂ ++ V)
        (by rw [← hzY, hY]; simp [List.append_assoc]) hzM hA.1 hA.2
        (by rw [← hYW, hY]; simp [List.append_assoc]) hMW hWpos1
        (by simp only [htW, List.length_append] at hWpos2 ⊢; omega)
    by_cases hB : (U ++ x₁).length + x₂.length ≤ z.1.length + z.2.1.length
    · apply hne
      exact cover_uniq hC hc hfx₂ h₂ (A := U ++ x₁) (B := V)
        (by rw [← hzY, hY]) hzM hc2 hB
        (by rw [← hYW, hY]) hMW (by simp only [htW, List.length_append] at hWpos1 ⊢; omega) hWpos2
    · simp only [List.length_append] at hc1 hc2 hB hA
      have hin := inside_eq (C := C) (A := U) (y := x₁ ++ x₂) (B := V) ⟨c, hc, hf'⟩
        (P := z.1) (w := z.2.1) (S := z.2.2) (by rw [← hzY, hY]; simp [List.append_assoc]) hzM
        (by omega) (by simp only [List.length_append]; omega)
      omega
  let φ : List α × List α × List α → List α × List α × List α := fun z =>
    if z = tW then tZ else if z.1.length + z.2.1.length < (U ++ x₁).length then
      (z.1, z.2.1, Z.drop (z.1.length + z.2.1.length))
    else (Z.take (z.1.length + p.length), z.2.1, z.2.2)
  have φW : φ tW = tZ := if_pos rfl
  have φL : ∀ z, z ≠ tW → z.1.length + z.2.1.length < (U ++ x₁).length →
      φ z = (z.1, z.2.1, Z.drop (z.1.length + z.2.1.length)) := by
    intro z h1 h2
    show (if z = tW then tZ else _) = _
    rw [if_neg h1, if_pos h2]
  have φR : ∀ z, z ≠ tW → (U ++ x₁).length < z.1.length →
      φ z = (Z.take (z.1.length + p.length), z.2.1, z.2.2) := by
    intro z h1 h2
    show (if z = tW then tZ else _) = _
    rw [if_neg h1, if_neg (by omega)]
  have dataL : ∀ z ∈ occs C k Y, z.1.length + z.2.1.length < (U ++ x₁).length →
      ∃ r, r ≠ [] ∧ U ++ x₁ = z.1 ++ z.2.1 ++ r ∧ z.2.2 = r ++ (x₂ ++ V) := by
    intro z hz hl
    obtain ⟨hzY, -, -⟩ := mem_occs.mp hz
    have e : z.1 ++ z.2.1 ++ z.2.2 = (U ++ x₁) ++ (x₂ ++ V) := by
      rw [← hzY, hY]; simp [List.append_assoc]
    rcases S47.cut2 e with ⟨r, hX, hS⟩ | ⟨Y₁, hP, -⟩ | ⟨w₁, w₂, hw, hX, -⟩
    · refine ⟨r, fun h0 => ?_, hX, hS⟩
      subst h0
      rw [hX] at hl
      simp at hl
    · rw [hP] at hl; simp only [List.length_append] at hl; omega
    · rw [hX, hw] at hl; simp only [List.length_append] at hl; omega
  have dataR : ∀ z ∈ occs C k Y, (U ++ x₁).length < z.1.length →
      ∃ l, l ≠ [] ∧ z.1 = U ++ x₁ ++ l ∧ x₂ ++ V = l ++ z.2.1 ++ z.2.2 := by
    intro z hz hl
    obtain ⟨hzY, -, -⟩ := mem_occs.mp hz
    have e : z.1 ++ z.2.1 ++ z.2.2 = (U ++ x₁) ++ (x₂ ++ V) := by
      rw [← hzY, hY]; simp [List.append_assoc]
    rcases S47.cut2 e with ⟨r, hX, -⟩ | ⟨l, hP, hS⟩ | ⟨w₁, w₂, -, hX, -⟩
    · rw [hX] at hl; simp only [List.length_append] at hl; omega
    · refine ⟨l, fun h0 => ?_, hP, hS⟩
      subst h0
      rw [hP] at hl
      simp at hl
    · rw [hX] at hl; simp only [List.length_append] at hl; omega
  have mapsTo : ∀ z ∈ occs C k Y, φ z ∈ occs C k Z := by
    intro z hz
    obtain ⟨-, hzM, hzB⟩ := mem_occs.mp hz
    rcases classify z hz with h | h | h
    · rw [h, φW]; exact hZmem
    · have hne : z ≠ tW := fun e => by rw [e] at h; simp only [htW, List.length_append] at h hWpos2; omega
      rw [φL z hne h]
      obtain ⟨r, hr, hX, hS⟩ := dataL z hz h
      have e1 : Z = z.1 ++ z.2.1 ++ (r ++ (p ++ x₂ ++ V)) := by
        have e0 : U ++ x₁ ++ p ++ x₂ ++ V = (U ++ x₁) ++ (p ++ x₂ ++ V) := by
          simp only [List.append_assoc]
        rw [hZ, e0, hX]
        simp only [List.append_assoc]
      have e2 : Z.drop (z.1.length + z.2.1.length) = r ++ (p ++ x₂ ++ V) := by
        rw [e1, List.drop_left' (by simp)]
      rw [e2]
      refine mem_occs.mpr ⟨e1, ?_, hzB⟩
      rw [hS] at hzM
      exact maxOcc_extR (maxOcc_restrR hzM) hr
    · have hne : z ≠ tW := fun e => by rw [e] at h; simp only [htW, List.length_append] at h hWpos1; omega
      rw [φR z hne h]
      obtain ⟨l, hl, hP, hS⟩ := dataR z hz h
      have e1 : Z = (U ++ x₁ ++ p ++ l) ++ z.2.1 ++ z.2.2 := by
        have e0 : U ++ x₁ ++ p ++ x₂ ++ V = (U ++ x₁ ++ p) ++ (x₂ ++ V) := by
          simp only [List.append_assoc]
        rw [hZ, e0, hS]
        simp only [List.append_assoc]
      have e2 : Z.take (z.1.length + p.length) = U ++ x₁ ++ p ++ l := by
        rw [e1, List.append_assoc, List.take_left' (by rw [hP]; simp only [List.length_append]; omega)]
      rw [e2]
      refine mem_occs.mpr ⟨e1, ?_, hzB⟩
      rw [hP] at hzM
      have := maxOcc_extL (P₂ := U ++ x₁ ++ p) (maxOcc_restrL (P₁ := U ++ x₁) hzM) hl
      simpa [List.append_assoc] using this
  have inj : Set.InjOn φ (occs C k Y) := by
    intro z hz z' hz' heq
    obtain ⟨hzY, -, -⟩ := mem_occs.mp hz
    obtain ⟨hzY', -, -⟩ := mem_occs.mp hz'
    have hYeq : z.1 ++ z.2.1 ++ z.2.2 = z'.1 ++ z'.2.1 ++ z'.2.2 := hzY.symm.trans hzY'
    have neL : ∀ z, z.1.length + z.2.1.length < (U ++ x₁).length → z ≠ tW := fun z h e => by
      rw [e] at h; simp only [htW, List.length_append] at h hWpos2; omega
    have neR : ∀ z, (U ++ x₁).length < z.1.length → z ≠ tW := fun z h e => by
      rw [e] at h; simp only [htW, List.length_append] at h hWpos1; omega
    rcases classify z hz with h | h | h <;> rcases classify z' hz' with h' | h' | h'
    · rw [h, h']
    · exfalso
      rw [h, φW, φL z' (neL z' h') h'] at heq
      have e1 := congrArg (fun q : List α × List α × List α => q.1.length + q.2.1.length) heq
      simp only at e1
      simp only [List.length_append] at e1 hZpos2 h'
      omega
    · exfalso
      rw [h, φW, φR z' (neR z' h') h'] at heq
      have e1 := congrArg (fun q : List α × List α × List α => q.1.length) heq
      simp only at e1
      obtain ⟨l, -, hP, hS⟩ := dataR z' hz' h'
      have : (Z.take (z'.1.length + p.length)).length = z'.1.length + p.length := by
        rw [List.length_take]
        have : z'.1.length + p.length ≤ Z.length := by
          have := congrArg List.length hS
          rw [hP, hZ]; simp only [List.length_append] at this ⊢; omega
        omega
      rw [this] at e1
      simp only [List.length_append] at e1 hZpos1 h'
      omega
    · exfalso
      rw [h', φW, φL z (neL z h) h] at heq
      have e1 := congrArg (fun q : List α × List α × List α => q.1.length + q.2.1.length) heq
      simp only at e1
      simp only [List.length_append] at e1 hZpos2 h
      omega
    · rw [φL z (neL z h) h, φL z' (neL z' h') h'] at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2, -⟩ := heq
      rw [e1, e2] at hYeq
      have e3 := List.append_cancel_left hYeq
      exact Prod.ext e1 (Prod.ext e2 e3)
    · exfalso
      rw [φL z (neL z h) h, φR z' (neR z' h') h'] at heq
      have e1 := congrArg (fun q : List α × List α × List α => q.1.length) heq
      simp only at e1
      obtain ⟨l, -, hP, hS⟩ := dataR z' hz' h'
      have : z'.1.length ≤ (Z.take (z'.1.length + p.length)).length := by
        rw [List.length_take]
        have := congrArg List.length hS
        rw [hZ, hP]; simp only [List.length_append] at this ⊢; omega
      simp only [List.length_append] at h h'
      omega
    · exfalso
      rw [h', φW, φR z (neR z h) h] at heq
      have e1 := congrArg (fun q : List α × List α × List α => q.1.length) heq
      simp only at e1
      have : z.1.length ≤ (Z.take (z.1.length + p.length)).length := by
        rw [List.length_take]
        obtain ⟨l, -, hP, hS⟩ := dataR z hz h
        have := congrArg List.length hS
        rw [hZ, hP]; simp only [List.length_append] at this ⊢; omega
      simp only [List.length_append] at hZpos1 h
      omega
    · exfalso
      rw [φR z (neR z h) h, φL z' (neL z' h') h'] at heq
      have e1 := congrArg (fun q : List α × List α × List α => q.1.length) heq
      simp only at e1
      have : z.1.length ≤ (Z.take (z.1.length + p.length)).length := by
        rw [List.length_take]
        obtain ⟨l, -, hP, hS⟩ := dataR z hz h
        have := congrArg List.length hS
        rw [hZ, hP]; simp only [List.length_append] at this ⊢; omega
      simp only [List.length_append] at h h'
      omega
    · rw [φR z (neR z h) h, φR z' (neR z' h') h'] at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, e2, e3⟩ := heq
      rw [e2, e3] at hYeq
      have e1 := List.append_cancel_right (List.append_cancel_right hYeq)
      exact Prod.ext e1 (Prod.ext e2 e3)
  have term : ∀ z ∈ occs C k Y, meas C z.2.1 + (if z = tW then (N : ℚ) else 0) ≤
      meas C (φ z).2.1 := by
    intro z hz
    by_cases h : z = tW
    · rw [if_pos h, h, φW]; exact hgain
    · rw [if_neg h, add_zero]
      rcases classify z hz with h' | h' | h'
      · exact absurd h' h
      · rw [φL z h h']
      · rw [φR z h h']
  have s1 : dsum C k Y + N = ∑ z ∈ occs C k Y, (meas C z.2.1 + (if z = tW then (N : ℚ) else 0)) := by
    rw [Finset.sum_add_distrib]
    have : ∑ z ∈ occs C k Y, (if z = tW then (N : ℚ) else 0) = N := by
      rw [Finset.sum_eq_single_of_mem tW hWmem (fun b _ hb => if_neg hb), if_pos rfl]
    rw [this]
    rfl
  have s2 : ∑ z ∈ occs C k Y, meas C (φ z).2.1 = ∑ z ∈ (occs C k Y).image φ, meas C z.2.1 :=
    (Finset.sum_image (f := fun z : List α × List α × List α => meas C z.2.1) inj).symm
  have s3 : ∑ z ∈ (occs C k Y).image φ, meas C z.2.1 ≤ dsum C k Z := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun z _ _ => meas_nonneg _)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    exact mapsTo z' hz'
  have s4 := Finset.sum_le_sum term
  linarith

end Insert

section Del

variable {α : Type*} {C : RankCtx α}

open S47

theorem take_of_prefix {a b : List α} (h : a <+: b) {l : ℕ} (hl : l ≤ a.length) :
    a.take l = b.take l := by
  obtain ⟨t, rfl⟩ := h
  exact (List.take_append_of_le_length hl).symm

theorem ins_decomp {c x : List α} {n N : ℕ} (hx : x <+: (List.replicate N c).flatten) {l : ℕ}
    (hl : l ≤ x.length) : ∃ p, (List.replicate n c).flatten ++ x = x.take l ++ p ++ x.drop l ∧
      p.length = n * c.length := by
  set cn := (List.replicate n c).flatten with hcn
  have hcnl : cn.length = n * c.length := length_flatten_replicate n c
  refine ⟨sub (cn ++ x) l (n * c.length), ?_, ?_⟩
  · conv_lhs => rw [decomp_sub (cn ++ x) l (n * c.length)]
    have e1 : (cn ++ x).drop (l + n * c.length) = x.drop l := by
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
      congr 1; omega
    have e2 : (cn ++ x).take l = x.take l := by
      have h1 : cn ++ x <+: (List.replicate (N + n) c).flatten := by
        rw [Nat.add_comm, flatten_replicate_add]
        exact (List.prefix_append_right_inj cn).mpr hx
      have hxN : x.length ≤ (List.replicate N c).flatten.length := hx.length_le
      rw [take_of_prefix h1 (by simp only [List.length_append]; omega), take_of_prefix hx hl,
        flatten_replicate_add, List.take_append_of_le_length (by omega)]
    rw [e1, e2]
  · unfold sub
    rw [List.length_take, List.length_drop, List.length_append, hcnl]
    omega

theorem del_gain (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {K : ℕ} (hkK : k ≤ K)
    (hτK : 2 * (C.τ + 1) ≤ K) {x R₀ c : List α} {n N : ℕ} (hc : c ∈ C.Root)
    (hx : x <+: (List.replicate N c).flatten) (hxl : (2 * K) * c.length ≤ x.length)
    {j : ℕ} (hj : j ≤ (x ++ R₀).length) :
    ∃ Z, ((List.replicate n c).flatten ++ x ++ R₀) ~r Z ∧
      dsum C k ((x ++ R₀).rotate j) + n ≤ dsum C k Z := by
  have hcp := root_pos hC hc
  have hcq : (0 : ℚ) < c.length := by exact_mod_cast hcp
  set q := (C.τ + 1) * c.length with hq
  have h2K : (2 * K) * c.length = 2 * (K * c.length) := by ring
  have hmK : 2 * q ≤ K * c.length := by
    rw [hq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hτK
  have hfx : FracPower c x := ⟨N, hx.isInfix⟩
  have hfcx : FracPower c ((List.replicate n c).flatten ++ x) := by
    refine ⟨N + n, ?_⟩
    rw [Nat.add_comm, flatten_replicate_add]
    exact ((List.prefix_append_right_inj _).mpr hx).isInfix
  have hKq : ∀ y : List α, K * c.length ≤ y.length → k * c.length ≤ (y.length : ℚ) := by
    intro y hy
    have h1 : ((K * c.length : ℕ) : ℚ) ≤ y.length := by exact_mod_cast hy
    push_cast at h1
    have := cast_mul_le hkK c.length
    linarith
  rw [List.rotate_eq_drop_append_take hj]
  by_cases hjx : j ≤ x.length
  · rw [List.drop_append_of_le_length hjx, List.take_append_of_le_length hjx]
    by_cases ha : K * c.length ≤ x.length - j
    ·
      obtain ⟨p, hp, hpl⟩ := ins_decomp (n := n) hx (l := j + q) (by omega)
      have hd : x.drop j = (x.drop j).take q ++ (x.drop j).drop q := (List.take_append_drop _ _).symm
      have ht : x.take (j + q) = x.take j ++ (x.drop j).take q := List.take_add
      have hdd : x.drop (j + q) = (x.drop j).drop q := by rw [List.drop_drop]
      have hlen1 : ((x.drop j).take q).length = q := by
        rw [List.length_take, List.length_drop]; omega
      have hlen2 : ((x.drop j).drop q).length = x.length - j - q := by
        rw [List.length_drop, List.length_drop]
      refine ⟨[] ++ (x.drop j).take q ++ p ++ (x.drop j).drop q ++ (R₀ ++ x.take j), ?_, ?_⟩
      · rw [hp, ht, hdd]
        have e : x.take j ++ (x.drop j).take q ++ p ++ (x.drop j).drop q ++ R₀ =
            x.take j ++ ((x.drop j).take q ++ p ++ (x.drop j).drop q ++ R₀) := by
          simp only [List.append_assoc]
        rw [e]
        refine List.IsRotated.trans List.isRotated_append ?_
        simp only [List.nil_append, List.append_assoc]
        exact List.IsRotated.refl _
      · have e : x.drop j ++ R₀ ++ x.take j =
            [] ++ (x.drop j).take q ++ (x.drop j).drop q ++ (R₀ ++ x.take j) := by
          rw [hd]; simp only [List.nil_append, List.append_assoc]; rw [← hd]
        rw [e]
        refine dsum_insert hC hk hc ?_ ?_ hpl (by rw [hlen1]) (by rw [hlen2]; omega) ?_
        · rw [ht, hdd] at hp
          exact frac_sub hfcx ⟨x.take j, [], by rw [hp]; simp [List.append_assoc]⟩
        · rw [← hd]; exact frac_sub hfx (List.drop_suffix _ _).isInfix
        · rw [← hd]; exact hKq _ (by rw [List.length_drop]; omega)
    ·
      have hjK : K * c.length ≤ j := by omega
      obtain ⟨p, hp, hpl⟩ := ins_decomp (n := n) hx (l := q) (by omega)
      have hd : x.take j = (x.take j).take q ++ (x.take j).drop q := (List.take_append_drop _ _).symm
      have ht : x.take q = (x.take j).take q := by rw [List.take_take]; congr 1; omega
      have hdd : x.drop q = (x.take j).drop q ++ x.drop j := by
        conv_lhs => rw [← List.take_append_drop j x]
        rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
      have hlen1 : ((x.take j).take q).length = q := by
        rw [List.length_take, List.length_take]; omega
      have hlen2 : ((x.take j).drop q).length = j - q := by
        rw [List.length_drop, List.length_take]; omega
      refine ⟨(x.drop j ++ R₀) ++ (x.take j).take q ++ p ++ (x.take j).drop q ++ [], ?_, ?_⟩
      · rw [hp, ht, hdd]
        have e : (x.take j).take q ++ p ++ ((x.take j).drop q ++ x.drop j) ++ R₀ =
            ((x.take j).take q ++ p ++ (x.take j).drop q) ++ (x.drop j ++ R₀) := by
          simp only [List.append_assoc]
        rw [e]
        refine List.IsRotated.trans List.isRotated_append ?_
        simp only [List.append_nil, List.append_assoc]
        exact List.IsRotated.refl _
      · have e : x.drop j ++ R₀ ++ x.take j =
            (x.drop j ++ R₀) ++ (x.take j).take q ++ (x.take j).drop q ++ [] := by
          conv_lhs => rw [hd]
          simp only [List.append_nil, List.append_assoc]
        rw [e]
        refine dsum_insert hC hk hc ?_ ?_ hpl (by rw [hlen1]) (by rw [hlen2]; omega) ?_
        · rw [ht, hdd] at hp
          exact frac_sub hfcx ⟨[], x.drop j, by rw [hp]; simp [List.append_assoc]⟩
        · rw [← hd]; exact frac_sub hfx (List.take_prefix _ _).isInfix
        · rw [← hd]; exact hKq _ (by rw [List.length_take]; omega)
  ·
    have hjx' : x.length ≤ j := by omega
    rw [List.drop_append, List.take_append, List.drop_of_length_le hjx', List.nil_append,
      List.take_of_length_le hjx']
    set j' := j - x.length
    obtain ⟨p, hp, hpl⟩ := ins_decomp (n := n) hx (l := q) (by omega)
    have hlen1 : (x.take q).length = q := by rw [List.length_take]; omega
    have hlen2 : (x.drop q).length = x.length - q := List.length_drop
    refine ⟨R₀.drop j' ++ x.take q ++ p ++ x.drop q ++ R₀.take j', ?_, ?_⟩
    · rw [hp]
      have e : x.take q ++ p ++ x.drop q ++ R₀ =
          (x.take q ++ p ++ x.drop q ++ R₀.take j') ++ R₀.drop j' := by
        simp only [List.append_assoc, List.take_append_drop]
      rw [e]
      refine List.IsRotated.trans List.isRotated_append ?_
      simp only [List.append_assoc]
      exact List.IsRotated.refl _
    · have e : R₀.drop j' ++ (x ++ R₀.take j') =
          R₀.drop j' ++ x.take q ++ x.drop q ++ R₀.take j' := by
        simp only [List.append_assoc, List.take_append_drop]
      rw [e]
      refine dsum_insert hC hk hc ?_ ?_ hpl (by rw [hlen1]) (by rw [hlen2]; omega) ?_
      · exact frac_sub hfcx ⟨[], [], by rw [hp]; simp⟩
      · rw [List.take_append_drop]; exact hfx
      · rw [List.take_append_drop]; exact hKq _ (by omega)

end Del

section CutGlue

variable {α : Type*} {C : RankCtx α}

open S47

theorem dsum_cut (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) (U V : List α) :
    dsum C k (U ++ [] ++ V) ≤ dsum C k U + dsum C k V +
      ∑ t ∈ occs C k (U ++ [] ++ V), ex C k U [] t := by
  classical
  set B := U ++ [] ++ V with hBdef
  set sL := (occs C k B).filter (fun t => Big C k (lpart U t)) with hsL
  set sR := (occs C k B).filter (fun t => Big C k (rpart U [] t)) with hsR
  have exL : ∀ t ∈ sL, ∃ z ∈ occs C k U, ∃ x y, t.1 = z.1 ++ x ∧
      z.2.1 = x ++ lpart U t ++ y := by
    intro t ht
    obtain ⟨ht, hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨T, c, hT, -, -, -, -, -, -⟩ := lp_data hC hk ht hb
    have hb' := hb
    obtain ⟨c₁, hc₁, hf₁, -⟩ := hb
    obtain ⟨P₀, x, y, S₀, hP, hS, hM⟩ := C.exists_maxOcc ⟨c₁, hc₁, hf₁⟩ t.1 T
    refine ⟨(P₀, x ++ lpart U t ++ y, S₀), mem_occs.mpr ⟨?_, hM,
      (meas_le hC hk hb' hM.1 ⟨x, y, rfl⟩).2⟩, x, y, hP, rfl⟩
    calc U = t.1 ++ lpart U t ++ T := hT
      _ = _ := by rw [hP, hS]; simp [List.append_assoc]
  have exR : ∀ t ∈ sR, ∃ z ∈ occs C k V, ∃ x y, t.2.2 = y ++ z.2.2 ∧
      z.2.1 = x ++ rpart U [] t ++ y := by
    intro t ht
    obtain ⟨ht, hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨T, c, hT, -, -, -, -, -, -⟩ := rp_data hC hk ht hb
    have hb' := hb
    obtain ⟨c₁, hc₁, hf₁, -⟩ := hb
    obtain ⟨P₀, x, y, S₀, hP, hS, hM⟩ := C.exists_maxOcc ⟨c₁, hc₁, hf₁⟩ T t.2.2
    refine ⟨(P₀, x ++ rpart U [] t ++ y, S₀), mem_occs.mpr ⟨?_, hM,
      (meas_le hC hk hb' hM.1 ⟨x, y, rfl⟩).2⟩, x, y, hS, rfl⟩
    rw [hT, hP, hS]; simp [List.append_assoc]
  let φL : List α × List α × List α → List α × List α × List α := fun t =>
    if h : ∃ z ∈ occs C k U, ∃ x y, t.1 = z.1 ++ x ∧ z.2.1 = x ++ lpart U t ++ y then
      Classical.choose h else t
  let φR : List α × List α × List α → List α × List α × List α := fun t =>
    if h : ∃ z ∈ occs C k V, ∃ x y, t.2.2 = y ++ z.2.2 ∧ z.2.1 = x ++ rpart U [] t ++ y then
      Classical.choose h else t
  have specL : ∀ t ∈ sL, φL t ∈ occs C k U ∧ ∃ x y, t.1 = (φL t).1 ++ x ∧
      (φL t).2.1 = x ++ lpart U t ++ y := by
    intro t ht
    have h := exL t ht
    have e : φL t = Classical.choose h := dif_pos h
    rw [e]
    exact Classical.choose_spec h
  have specR : ∀ t ∈ sR, φR t ∈ occs C k V ∧ ∃ x y, t.2.2 = y ++ (φR t).2.2 ∧
      (φR t).2.1 = x ++ rpart U [] t ++ y := by
    intro t ht
    have h := exR t ht
    have e : φR t = Classical.choose h := dif_pos h
    rw [e]
    exact Classical.choose_spec h
  have injL : Set.InjOn φL sL := by
    intro t ht t' ht' heq
    obtain ⟨hz, x, y, hPx, hZx⟩ := specL t ht
    obtain ⟨-, x', y', hPx', hZx'⟩ := specL t' ht'
    rw [← heq] at hPx' hZx'
    obtain ⟨hA, hM₀, -⟩ := mem_occs.mp hz
    obtain ⟨T, c, hT, hTS, hM, hc, hf, hl, -⟩ := lp_data hC hk (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp ht).2
    obtain ⟨T', c', hT', hTS', hM', hc', hf', hl', -⟩ := lp_data hC hk
      (Finset.mem_filter.mp ht').1 (Finset.mem_filter.mp ht').2
    obtain ⟨e1, e2, e3⟩ := left_inj hC (K := []) (by rw [List.append_nil]; exact hA) hM₀.1 hT hTS
      hM hc hf hl hPx hZx hT' hTS' hM' hc' hf' hl' hPx' hZx'
    unfold lpart at e2
    rw [List.take_append_drop, List.take_append_drop] at e2
    exact Prod.ext e1 (Prod.ext e2 e3)
  have injR : Set.InjOn φR sR := by
    intro t ht t' ht' heq
    obtain ⟨hz, x, y, hSy, hZy⟩ := specR t ht
    obtain ⟨-, x', y', hSy', hZy'⟩ := specR t' ht'
    rw [← heq] at hSy' hZy'
    obtain ⟨hA, hM₀, -⟩ := mem_occs.mp hz
    obtain ⟨T, c, hT, hTS, hM, hc, hf, hl, -⟩ := rp_data hC hk (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp ht).2
    obtain ⟨T', c', hT', hTS', hM', hc', hf', hl', -⟩ := rp_data hC hk
      (Finset.mem_filter.mp ht').1 (Finset.mem_filter.mp ht').2
    obtain ⟨e1, e2, e3⟩ := right_inj hC (K := []) (by rw [List.nil_append]; exact hA) hM₀.1 hT
      hTS hM hc hf hl hSy hZy hT' hTS' hM' hc' hf' hl' hSy' hZy'
    unfold rpart at e2
    rw [List.take_append_drop, List.take_append_drop] at e2
    exact Prod.ext e1 (Prod.ext e2 e3)
  have sumL : ∑ t ∈ occs C k B, fL C k U t ≤ dsum C k U := by
    have h1 : ∑ t ∈ occs C k B, fL C k U t ≤ ∑ z ∈ sL.image φL, meas C z.2.1 := by
      rw [Finset.sum_image injL]
      unfold fL
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum (fun t ht => ?_)
      obtain ⟨hz, x, y, -, hZx⟩ := specL t ht
      obtain ⟨-, hM₀, -⟩ := mem_occs.mp hz
      exact (meas_le hC hk (Finset.mem_filter.mp ht).2 hM₀.1 ⟨x, y, hZx.symm⟩).1
    refine le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
      (fun z _ _ => meas_nonneg _))
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact (specL t ht).1
  have sumR : ∑ t ∈ occs C k B, fR C k U [] t ≤ dsum C k V := by
    have h1 : ∑ t ∈ occs C k B, fR C k U [] t ≤ ∑ z ∈ sR.image φR, meas C z.2.1 := by
      rw [Finset.sum_image injR]
      unfold fR
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum (fun t ht => ?_)
      obtain ⟨hz, x, y, -, hZy⟩ := specR t ht
      obtain ⟨-, hM₀, -⟩ := mem_occs.mp hz
      exact (meas_le hC hk (Finset.mem_filter.mp ht).2 hM₀.1 ⟨x, y, hZy.symm⟩).1
    refine le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
      (fun z _ _ => meas_nonneg _))
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact (specR t ht).1
  have split : dsum C k B = ∑ t ∈ occs C k B, fL C k U t + ∑ t ∈ occs C k B, fR C k U [] t +
      ∑ t ∈ occs C k B, ex C k U [] t := by
    unfold dsum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    unfold ex
    ring
  rw [split]
  linarith

theorem glue_dataU {U V P w S : List α} (hM : C.MaxOcc P w S) (hU : U = P ++ w ++ S)
    (hw : C.IsFrac w) :
    ∃ y S₀, S ++ V = y ++ S₀ ∧ C.MaxOcc P (w ++ y) S₀ := by
  obtain ⟨P₀, x, y, S₀, hP, hS, hMZ⟩ := C.exists_maxOcc hw P (S ++ V)
  have hx : x = [] := by
    rcases List.append_eq_append_iff.mp hS with ⟨a', hy, -⟩ | ⟨c', hS', -⟩
    ·
      have hfr : C.IsFrac (x ++ w ++ S) := by
        obtain ⟨c, hc, hf⟩ := hMZ.1
        exact ⟨c, hc, frac_sub hf ⟨[], a', by rw [hy]; simp [List.append_assoc]⟩⟩
      exact (hM.2 x S P₀ [] hP (by simp) hfr).1
    · have hfr : C.IsFrac (x ++ w ++ y) := hMZ.1
      exact (hM.2 x y P₀ c' hP hS' hfr).1
  subst hx
  rw [List.append_nil] at hP
  subst hP
  exact ⟨y, S₀, hS, by simpa using hMZ⟩

theorem glue_dataV {U V P w S : List α} (hM : C.MaxOcc P w S) (hV : V = P ++ w ++ S)
    (hw : C.IsFrac w) :
    ∃ x P₀, U ++ P = P₀ ++ x ∧ C.MaxOcc P₀ (x ++ w) S := by
  obtain ⟨P₀, x, y, S₀, hP, hS, hMZ⟩ := C.exists_maxOcc hw (U ++ P) S
  have hy : y = [] := by
    rcases List.append_eq_append_iff.mp hP with ⟨a', -, hP'⟩ | ⟨c', -, hx⟩
    · have hfr : C.IsFrac (x ++ w ++ y) := hMZ.1
      exact (hM.2 x y a' S₀ hP' hS hfr).2
    · have hfr : C.IsFrac (P ++ w ++ y) := by
        obtain ⟨c, hc, hf⟩ := hMZ.1
        exact ⟨c, hc, frac_sub hf ⟨c', [], by rw [hx]; simp [List.append_assoc]⟩⟩
      exact (hM.2 P y [] S₀ (by simp) hS hfr).2
  subst hy
  rw [List.nil_append] at hS
  subst hS
  exact ⟨x, P₀, hP, by simpa using hMZ⟩

theorem dsum_glue (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) (U V : List α) :
    dsum C k U + dsum C k V ≤ dsum C k (U ++ V) := by
  classical
  have hk0 : (0 : ℚ) < k := by have := Nat.cast_nonneg (α := ℚ) C.τ; linarith
  have exU : ∀ z ∈ occs C k U, ∃ Z ∈ occs C k (U ++ V), Z.1 = z.1 ∧
      ∃ y, Z.2.1 = z.2.1 ++ y ∧ z.2.2 ++ V = y ++ Z.2.2 := by
    intro z hz
    obtain ⟨hU, hM, hb⟩ := mem_occs.mp hz
    obtain ⟨y, S₀, hS, hMZ⟩ := glue_dataU (V := V) hM hU hM.1
    have hbig := (meas_le hC hk hb hMZ.1 ⟨[], y, by simp⟩).2
    refine ⟨(z.1, z.2.1 ++ y, S₀), mem_occs.mpr ⟨?_, hMZ, hbig⟩, rfl, y, rfl, hS⟩
    rw [hU]; simp only [List.append_assoc]; rw [hS]
  have exV : ∀ z ∈ occs C k V, ∃ Z ∈ occs C k (U ++ V), Z.2.2 = z.2.2 ∧
      ∃ x, Z.2.1 = x ++ z.2.1 ∧ U ++ z.1 = Z.1 ++ x := by
    intro z hz
    obtain ⟨hV, hM, hb⟩ := mem_occs.mp hz
    obtain ⟨x, P₀, hP, hMZ⟩ := glue_dataV (U := U) hM hV hM.1
    have hbig := (meas_le hC hk hb hMZ.1 ⟨x, [], by simp⟩).2
    refine ⟨(P₀, x ++ z.2.1, z.2.2), mem_occs.mpr ⟨?_, hMZ, hbig⟩, rfl, x, rfl, hP⟩
    rw [hV]
    have e : U ++ (z.1 ++ z.2.1 ++ z.2.2) = (U ++ z.1) ++ z.2.1 ++ z.2.2 := by
      simp only [List.append_assoc]
    rw [e, hP]; simp only [List.append_assoc]
  let φU : List α × List α × List α → List α × List α × List α := fun z =>
    if h : ∃ Z ∈ occs C k (U ++ V), Z.1 = z.1 ∧
        ∃ y, Z.2.1 = z.2.1 ++ y ∧ z.2.2 ++ V = y ++ Z.2.2 then Classical.choose h else z
  let φV : List α × List α × List α → List α × List α × List α := fun z =>
    if h : ∃ Z ∈ occs C k (U ++ V), Z.2.2 = z.2.2 ∧
        ∃ x, Z.2.1 = x ++ z.2.1 ∧ U ++ z.1 = Z.1 ++ x then Classical.choose h else z
  have specU : ∀ z ∈ occs C k U, φU z ∈ occs C k (U ++ V) ∧ (φU z).1 = z.1 ∧
      ∃ y, (φU z).2.1 = z.2.1 ++ y ∧ z.2.2 ++ V = y ++ (φU z).2.2 := by
    intro z hz
    have h := exU z hz
    have e : φU z = Classical.choose h := dif_pos h
    rw [e]
    exact Classical.choose_spec h
  have specV : ∀ z ∈ occs C k V, φV z ∈ occs C k (U ++ V) ∧ (φV z).2.2 = z.2.2 ∧
      ∃ x, (φV z).2.1 = x ++ z.2.1 ∧ U ++ z.1 = (φV z).1 ++ x := by
    intro z hz
    have h := exV z hz
    have e : φV z = Classical.choose h := dif_pos h
    rw [e]
    exact Classical.choose_spec h
  have injU : ∀ z ∈ occs C k U, ∀ z' ∈ occs C k U, φU z = φU z' → z = z' := by
    intro z hz z' hz' heq
    obtain ⟨-, e1, y, e2, e3⟩ := specU z hz
    obtain ⟨-, e1', y', e2', e3'⟩ := specU z' hz'
    obtain ⟨hU, hM, -⟩ := mem_occs.mp hz
    obtain ⟨hU', hM', -⟩ := mem_occs.mp hz'
    rw [heq] at e1 e2
    have hP : z.1 = z'.1 := e1.symm.trans e1'
    have hw : z.2.1 ++ y = z'.2.1 ++ y' := e2.symm.trans e2'
    have hSU : z.2.1 ++ z.2.2 = z'.2.1 ++ z'.2.2 := by
      have := hU.symm.trans hU'
      rw [hP, List.append_assoc, List.append_assoc] at this
      exact List.append_cancel_left this
    have hww : z.2.1 = z'.2.1 := by
      rcases List.append_eq_append_iff.mp hSU with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      ·
        have hfr : C.IsFrac ([] ++ z.2.1 ++ a') := by rw [List.nil_append, ← h1]; exact hM'.1
        have := (hM.2 [] a' z.1 z'.2.2 (by simp) h2 hfr).2
        rw [h1, this, List.append_nil]
      · have hfr : C.IsFrac ([] ++ z'.2.1 ++ c') := by rw [List.nil_append, ← h1]; exact hM.1
        have := (hM'.2 [] c' z'.1 z.2.2 (by simp) h2 hfr).2
        rw [h1, this, List.append_nil]
    have hS : z.2.2 = z'.2.2 := by rw [hww] at hSU; exact List.append_cancel_left hSU
    exact Prod.ext hP (Prod.ext hww hS)
  have injV : ∀ z ∈ occs C k V, ∀ z' ∈ occs C k V, φV z = φV z' → z = z' := by
    intro z hz z' hz' heq
    obtain ⟨-, e1, x, e2, e3⟩ := specV z hz
    obtain ⟨-, e1', x', e2', e3'⟩ := specV z' hz'
    obtain ⟨hV, hM, -⟩ := mem_occs.mp hz
    obtain ⟨hV', hM', -⟩ := mem_occs.mp hz'
    rw [heq] at e1 e2
    have hS : z.2.2 = z'.2.2 := e1.symm.trans e1'
    have hPw : z.1 ++ z.2.1 = z'.1 ++ z'.2.1 := by
      have := hV.symm.trans hV'
      rw [hS] at this
      exact List.append_cancel_right this
    have hww : z.2.1 = z'.2.1 := by
      have hPw' : z'.1 ++ z'.2.1 = z.1 ++ z.2.1 := hPw.symm
      rcases List.append_eq_append_iff.mp hPw' with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      ·
        have hfr : C.IsFrac (a' ++ z.2.1 ++ []) := by rw [List.append_nil, ← h2]; exact hM'.1
        have := (hM.2 a' [] z'.1 z.2.2 h1 (by simp) hfr).1
        rw [h2, this, List.nil_append]
      · have hfr : C.IsFrac (c' ++ z'.2.1 ++ []) := by rw [List.append_nil, ← h2]; exact hM.1
        have := (hM'.2 c' [] z.1 z'.2.2 h1 (by simp) hfr).1
        rw [h2, this, List.nil_append]
    have hP : z.1 = z'.1 := by rw [hww] at hPw; exact List.append_cancel_right hPw
    exact Prod.ext hP (Prod.ext hww hS)
  set W := occs C k (U ++ V)
  have fibU : ∀ Z ∈ W, ∀ a ∈ (occs C k U).filter (fun z => φU z = Z),
      ∀ b ∈ (occs C k U).filter (fun z => φU z = Z), a = b := by
    intro Z _ a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact injU a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  have fibV : ∀ Z ∈ W, ∀ a ∈ (occs C k V).filter (fun z => φV z = Z),
      ∀ b ∈ (occs C k V).filter (fun z => φV z = Z), a = b := by
    intro Z _ a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact injV a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  have measU : ∀ z ∈ occs C k U, meas C z.2.1 ≤ meas C (φU z).2.1 := by
    intro z hz
    obtain ⟨hZ, -, y, e2, -⟩ := specU z hz
    obtain ⟨-, hMZ, -⟩ := mem_occs.mp hZ
    exact (meas_le hC hk (mem_occs.mp hz).2.2 hMZ.1 ⟨[], y, by rw [e2]; simp⟩).1
  have measV : ∀ z ∈ occs C k V, meas C z.2.1 ≤ meas C (φV z).2.1 := by
    intro z hz
    obtain ⟨hZ, -, x, e2, -⟩ := specV z hz
    obtain ⟨-, hMZ, -⟩ := mem_occs.mp hZ
    exact (meas_le hC hk (mem_occs.mp hz).2.2 hMZ.1 ⟨x, [], by rw [e2]; simp⟩).1
  have both : ∀ z ∈ occs C k U, ∀ z' ∈ occs C k V, φU z = φV z' →
      meas C z.2.1 + meas C z'.2.1 ≤ meas C (φU z).2.1 := by
    intro z hz z' hz' heq
    obtain ⟨hZ, e1, y, e2, e3⟩ := specU z hz
    obtain ⟨-, e1', x, e2', e3'⟩ := specV z' hz'
    obtain ⟨hU, -, hbU⟩ := mem_occs.mp hz
    obtain ⟨hV, -, hbV⟩ := mem_occs.mp hz'
    obtain ⟨-, hMZ, -⟩ := mem_occs.mp hZ
    obtain ⟨cZ, hcZ, hfZ⟩ := hMZ.1
    rw [← heq] at e2' e3'
    have hl1 := congrArg List.length e3'
    have hl2 := congrArg List.length hU
    have hl3 := congrArg List.length e2
    have hl4 := congrArg List.length e2'
    simp only [List.length_append] at hl1 hl2 hl3 hl4
    rw [e1] at hl1
    have hsum : z.2.1.length + z'.2.1.length ≤ (φU z).2.1.length := by omega
    have hfw : FracPower cZ z.2.1 := frac_sub hfZ ⟨[], y, by rw [e2]; simp⟩
    have hfw' : FracPower cZ z'.2.1 := frac_sub hfZ ⟨x, [], by rw [e2']; simp⟩
    obtain ⟨c₁, hc₁, hf₁, hl₁⟩ := hbU
    obtain ⟨c₂, hc₂, hf₂, hl₂⟩ := hbV
    have hh₁ := big_heavy hC hk hc₁ hl₁
    have hh₂ := big_heavy hC hk hc₂ hl₂
    have e₁ := hC.root_length_eq hc₁ hcZ hf₁ hfw hh₁
    have e₂ := hC.root_length_eq hc₂ hcZ hf₂ hfw' hh₂
    have hZh : (C.τ + 1) * cZ.length ≤ (φU z).2.1.length := by rw [e₁]; omega
    rw [meas_eq hC hcZ hfw (by rw [e₁]; exact hh₁), meas_eq hC hcZ hfw' (by rw [e₂]; exact hh₂),
      meas_eq hC hcZ hfZ hZh, ← add_div]
    have hcp : (0 : ℚ) < cZ.length := by exact_mod_cast root_pos hC hcZ
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsum) hcp.le
  have fiber : ∀ Z ∈ W, (∑ z ∈ (occs C k U).filter (fun z => φU z = Z), meas C z.2.1) +
      (∑ z ∈ (occs C k V).filter (fun z => φV z = Z), meas C z.2.1) ≤ meas C Z.2.1 := by
    intro Z hZ
    rcases ((occs C k U).filter (fun z => φU z = Z)).eq_empty_or_nonempty with h1 | ⟨a, ha⟩ <;>
      rcases ((occs C k V).filter (fun z => φV z = Z)).eq_empty_or_nonempty with h2 | ⟨b, hb⟩
    · rw [h1, h2]; simp only [Finset.sum_empty, add_zero]; exact meas_nonneg _
    · rw [h1, Finset.sum_empty, zero_add,
        Finset.sum_eq_single_of_mem b hb (fun c hc hne => absurd (fibV Z hZ c hc b hb) hne)]
      have hb' := Finset.mem_filter.mp hb
      rw [← hb'.2]; exact measV b hb'.1
    · rw [h2, Finset.sum_empty, add_zero,
        Finset.sum_eq_single_of_mem a ha (fun c hc hne => absurd (fibU Z hZ c hc a ha) hne)]
      have ha' := Finset.mem_filter.mp ha
      rw [← ha'.2]; exact measU a ha'.1
    · rw [Finset.sum_eq_single_of_mem a ha (fun c hc hne => absurd (fibU Z hZ c hc a ha) hne),
        Finset.sum_eq_single_of_mem b hb (fun c hc hne => absurd (fibV Z hZ c hc b hb) hne)]
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have := both a ha'.1 b hb'.1 (ha'.2.trans hb'.2.symm)
      rw [ha'.2] at this
      exact this
  have sU : ∑ Z ∈ W, ∑ z ∈ (occs C k U).filter (fun z => φU z = Z), meas C z.2.1 =
      dsum C k U := Finset.sum_fiberwise_of_maps_to (fun z hz => (specU z hz).1) _
  have sV : ∑ Z ∈ W, ∑ z ∈ (occs C k V).filter (fun z => φV z = Z), meas C z.2.1 =
      dsum C k V := Finset.sum_fiberwise_of_maps_to (fun z hz => (specV z hz).1) _
  rw [← sU, ← sV, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fiber

theorem ex_lt_two (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {U V : List α}
    {t : List α × List α × List α} (ht : t ∈ occs C k (U ++ [] ++ V)) :
    ex C k U [] t < 2 * k := by
  classical
  obtain ⟨hB, hM, -⟩ := mem_occs.mp ht
  obtain ⟨c, hc, hf⟩ := hM.1
  have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
  have hk0 : (0 : ℚ) < k := by have := Nat.cast_nonneg (α := ℚ) C.τ; linarith
  have e := ex_mul hC hk ht hc hf
  have hm : (mpart U [] t).length = 0 := by
    have := (mpart_infix hB).length_le
    simpa using this
  have hfl : FracPower c (lpart U t) := frac_sub hf ⟨[], mpart U [] t ++ rpart U [] t, by
    rw [List.nil_append, ← List.append_assoc]; exact (parts_eq U [] t).symm⟩
  have hfr : FracPower c (rpart U [] t) := frac_sub hf ⟨lpart U t ++ mpart U [] t, [],
    by rw [List.append_nil]; exact (parts_eq U [] t).symm⟩
  have b1 : (if Big C k (lpart U t) then 0 else ((lpart U t).length : ℚ)) < k * c.length := by
    split_ifs with h
    · positivity
    · exact not_big_lt hc hfl h
  have b2 : (if Big C k (rpart U [] t) then 0 else ((rpart U [] t).length : ℚ)) <
      k * c.length := by
    split_ifs with h
    · positivity
    · exact not_big_lt hc hfr h
  rw [hm, Nat.cast_zero, zero_add] at e
  refine div_lt_of hcp ?_
  rw [e]
  linarith

theorem sum_ex_single (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k)
    {S P S' s₁ p₁ P' b : List α} (hb : b ∈ C.Root) (hf : FracPower b (s₁ ++ p₁))
    (hS : S = S' ++ s₁) (hP : P = p₁ ++ P')
    (hs : (C.τ + 1) * b.length ≤ s₁.length ∨ S' = [])
    (hp : (C.τ + 1) * b.length ≤ p₁.length ∨ P' = [])
    (hl : (C.τ + 1) * b.length ≤ s₁.length ∨ (C.τ + 1) * b.length ≤ p₁.length) :
    ∑ t ∈ occs C k (S ++ [] ++ P), ex C k S [] t < 2 * k := by
  classical
  have hk0 : (0 : ℚ) < k := by have := Nat.cast_nonneg (α := ℚ) C.τ; linarith
  have hfs₁ : FracPower b s₁ := frac_sub hf ⟨[], p₁, by simp⟩
  have hfp₁ : FracPower b p₁ := frac_sub hf ⟨s₁, [], by simp⟩
  obtain ⟨P₀, x, y, S₀, hS', hP', hMW⟩ := C.exists_maxOcc ⟨b, hb, hf⟩ S' P'
  set tW : List α × List α × List α := (P₀, x ++ (s₁ ++ p₁) ++ y, S₀) with htW
  have hword : S ++ [] ++ P = S' ++ s₁ ++ (p₁ ++ P') := by
    rw [hS, hP]; simp [List.append_assoc]
  have hWw : S ++ [] ++ P = tW.1 ++ tW.2.1 ++ tW.2.2 := by
    rw [hword, hS', hP']; simp [htW, List.append_assoc]
  have hlS : S.length = S'.length + s₁.length := by rw [hS, List.length_append]
  have hWa : tW.1.length ≤ S'.length := by
    simp only [htW, hS', List.length_append]; omega
  have hWe : S'.length + s₁.length + p₁.length ≤ tW.1.length + tW.2.1.length := by
    simp only [htW, hS', List.length_append]; omega
  have cross : ∀ t ∈ occs C k (S ++ [] ++ P), t.1.length < S.length →
      S.length < t.1.length + t.2.1.length → t = tW := by
    intro t ht h1 h2
    obtain ⟨hB, hM, -⟩ := mem_occs.mp ht
    have hB' : S' ++ s₁ ++ (p₁ ++ P') = t.1 ++ t.2.1 ++ t.2.2 := hword.symm.trans hB
    have hW' : S' ++ s₁ ++ (p₁ ++ P') = tW.1 ++ tW.2.1 ++ tW.2.2 := hword.symm.trans hWw
    have hB2 : (S' ++ s₁) ++ p₁ ++ P' = t.1 ++ t.2.1 ++ t.2.2 := by
      rw [← hB']; simp [List.append_assoc]
    have hW2 : (S' ++ s₁) ++ p₁ ++ P' = tW.1 ++ tW.2.1 ++ tW.2.2 := by
      rw [← hW']; simp [List.append_assoc]
    have hB3 : S' ++ (s₁ ++ p₁) ++ P' = t.1 ++ t.2.1 ++ t.2.2 := by
      rw [← hB']; simp [List.append_assoc]
    have useP : (C.τ + 1) * b.length ≤ p₁.length →
        S'.length + s₁.length + p₁.length ≤ t.1.length + t.2.1.length → t = tW := by
      intro hl' he
      exact cover_uniq hC hb hfp₁ hl' hB2 hM (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega) hW2 hMW
        (by simp only [htW, hS', List.length_append]; omega)
        (by simp only [List.length_append]; omega)
    have useS : (C.τ + 1) * b.length ≤ s₁.length → t.1.length ≤ S'.length → t = tW := by
      intro hl' ha
      exact cover_uniq hC hb hfs₁ hl' hB' hM ha (by omega) hW' hMW hWa (by omega)
    have inside : S'.length ≤ t.1.length →
        t.1.length + t.2.1.length ≤ S'.length + (s₁ ++ p₁).length →
        t.1.length = S'.length ∧ t.1.length + t.2.1.length = S'.length + (s₁ ++ p₁).length :=
      fun ha he => inside_eq ⟨b, hb, hf⟩ hB3.symm hM ha he
    have htot := congrArg List.length hB'
    simp only [List.length_append] at htot
    by_cases ha : t.1.length ≤ S'.length
    · rcases hs with hs | hs
      · exact useS hs ha
      · have hS0 : S'.length = 0 := by rw [hs]; rfl
        rcases hl with hl | hl
        · exact useS hl ha
        · by_cases he : S'.length + s₁.length + p₁.length ≤ t.1.length + t.2.1.length
          · exact useP hl he
          · have := inside (by omega) (by simp only [List.length_append]; omega)
            simp only [List.length_append] at this
            omega
    · by_cases he : t.1.length + t.2.1.length ≤ S'.length + (s₁ ++ p₁).length
      · have := inside (by omega) he
        omega
      · simp only [List.length_append] at he
        rcases hp with hp | hp
        · exact useP hp (by omega)
        · rw [hp] at htot
          simp only [List.length_nil] at htot
          omega
  have hzero : ∀ t ∈ occs C k (S ++ [] ++ P), t ≠ tW → ex C k S [] t = 0 := by
    intro t ht hne
    refine ex_zero hC hk ht ?_
    by_contra hcon
    push Not at hcon
    simp only [List.append_nil] at hcon
    exact hne (cross t ht (by omega) hcon.1)
  by_cases hW : tW ∈ occs C k (S ++ [] ++ P)
  · rw [Finset.sum_eq_single_of_mem tW hW (fun t ht hne => hzero t ht hne)]
    exact ex_lt_two hC hk hW
  · rw [Finset.sum_eq_zero (fun t ht => hzero t ht (fun h => hW (h ▸ ht)))]
    linarith

end CutGlue

theorem dArt_rotate_le (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) (j : ℕ) :
    dArt T i (X.rotate j) ≤ dPrime T i X := by
  rcases Nat.eq_zero_or_pos X.length with h | h
  · have hX : X = [] := List.eq_nil_of_length_eq_zero h
    subst hX
    rw [List.rotate_nil]
    exact dArt_le_dPrime T i []
  · rw [← List.rotate_mod]
    exact Finset.le_sup' (fun j => dArt T i (X.rotate j))
      (Finset.mem_range.mpr (by have := Nat.mod_lt j h; omega))

theorem dArt_le_of_rotated (T : Tower m n τ δ R) (i : ℕ) {X Z : Wd m} (h : X ~r Z) :
    dArt T i Z ≤ dPrime T i X := by
  obtain ⟨j, rfl⟩ := h
  exact dArt_rotate_le T i X j

theorem dPrime_attained (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) :
    ∃ j, j ≤ X.length ∧ dPrime T i X = dArt T i (X.rotate j) := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_sup' (⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ :
    (Finset.range (X.length + 1)).Nonempty) (fun j => dArt T i (X.rotate j))
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), h⟩

theorem l6_block (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {y₁ y₂ M b : Wd m} (hb : b ∈ Rt T (i + 1)) (hf : FracPower b (y₁ ++ y₂))
    (h₁ : (τ + 1) * b.length ≤ y₁.length) (h₂ : (τ + 1) * b.length ≤ y₂.length) :
    dPrime T i (y₂ ++ M ++ y₁) < dArt T i (y₂ ++ M ++ y₁) + 2 * (3 * τ + 2) := by
  have hk : ((T.ctxS (i + 1) τ).τ : ℚ) + 1 ≤ ((3 * τ + 2 : ℕ) : ℚ) := by
    show (τ : ℚ) + 1 ≤ ((3 * τ + 2 : ℕ) : ℚ)
    push_cast; linarith [(Nat.cast_nonneg τ : (0 : ℚ) ≤ τ)]
  have hk2 : (2 : ℚ) * (3 * τ + 2) = 2 * ((3 * τ + 2 : ℕ) : ℚ) := by push_cast; ring
  rw [hk2]
  obtain ⟨X, hX⟩ : ∃ X, X = y₂ ++ M ++ y₁ := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨j, hj, hd⟩ := dPrime_attained T i X
  rw [hd, List.rotate_eq_drop_append_take hj]
  have key : ∀ {S' s₁ p₁ P' : Wd m},
      X.drop j = S' ++ s₁ → X.take j = p₁ ++ P' → FracPower b (s₁ ++ p₁) →
      ((τ + 1) * b.length ≤ s₁.length ∨ S' = []) → ((τ + 1) * b.length ≤ p₁.length ∨ P' = []) →
      ((τ + 1) * b.length ≤ s₁.length ∨ (τ + 1) * b.length ≤ p₁.length) →
      dArt T i (X.drop j ++ X.take j) < dArt T i X + 2 * ((3 * τ + 2 : ℕ) : ℚ) := by
    intro S' s₁ p₁ P' hS hP hf' hs hp hl
    have h1 := dsum_cut (C := T.ctxS (i + 1) τ) hC hk (X.drop j) (X.take j)
    have h2 := dsum_glue (C := T.ctxS (i + 1) τ) hC hk (X.take j) (X.drop j)
    have h3 := sum_ex_single (C := T.ctxS (i + 1) τ) hC hk hb hf' hS hP hs hp hl
    rw [List.append_nil] at h1 h3
    rw [List.take_append_drop] at h2
    unfold dArt
    linarith
  by_cases hj1 : j ≤ y₂.length
  · have e1 : X = y₂ ++ (M ++ y₁) := by rw [hX, List.append_assoc]
    have ht : X.take j = y₂.take j ++ [] := by
      rw [e1, List.take_append_of_le_length hj1, List.append_nil]
    have hd' : X.drop j = (y₂.drop j ++ M) ++ y₁ := by
      rw [e1, List.drop_append_of_le_length hj1, List.append_assoc]
    refine key hd' ht ?_ (Or.inl h₁) (Or.inr rfl) (Or.inl h₁)
    exact S47.frac_sub hf ⟨[], y₂.drop j, by
      rw [List.nil_append, List.append_assoc, List.take_append_drop]⟩
  by_cases hj2 : j ≤ (y₂ ++ M).length
  · have e1 : X = (y₂ ++ M) ++ y₁ := hX
    have hl2 : y₂.length ≤ j := by omega
    have ht : X.take j = y₂ ++ M.take (j - y₂.length) := by
      rw [e1, List.take_append_of_le_length hj2, List.take_append, List.take_of_length_le hl2]
    have hd' : X.drop j = M.drop (j - y₂.length) ++ y₁ := by
      rw [e1, List.drop_append_of_le_length hj2, List.drop_append, List.drop_of_length_le hl2,
        List.nil_append]
    exact key hd' ht hf (Or.inl h₁) (Or.inl h₂) (Or.inl h₁)
  · have e1 : X = (y₂ ++ M) ++ y₁ := hX
    have hl2 : (y₂ ++ M).length ≤ j := by omega
    have ht : X.take j = y₂ ++ (M ++ y₁.take (j - (y₂ ++ M).length)) := by
      rw [e1, List.take_append, List.take_of_length_le hl2, List.append_assoc]
    have hd' : X.drop j = [] ++ y₁.drop (j - (y₂ ++ M).length) := by
      rw [e1, List.drop_append, List.drop_of_length_le hl2]
    refine key hd' ht ?_ (Or.inr rfl) (Or.inl h₂) (Or.inr h₂)
    exact S47.frac_sub hf ⟨y₁.take (j - (y₂ ++ M).length), [], by
      rw [List.append_nil, ← List.append_assoc, List.take_append_drop]⟩

theorem dPrime_del (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {A x R₀ c : Wd m} {k N : ℕ} (hc : c ∈ Rt T (i + 1))
    (hrot : A.rotate k = (List.replicate n c).flatten ++ x ++ R₀)
    (hx : x <+: (List.replicate N c).flatten) (hxl : (6 * τ + 4) * c.length ≤ x.length) :
    dPrime T i (x ++ R₀) + n ≤ dPrime T i A := by
  obtain ⟨j, hj, hd⟩ := dPrime_attained T i (x ++ R₀)
  have hk : ((T.ctxS (i + 1) τ).τ : ℚ) + 1 ≤ ((3 * τ + 2 : ℕ) : ℚ) := by
    show (τ : ℚ) + 1 ≤ ((3 * τ + 2 : ℕ) : ℚ)
    push_cast; linarith [(Nat.cast_nonneg τ : (0 : ℚ) ≤ τ)]
  obtain ⟨Z, hZ, hle⟩ := del_gain (C := T.ctxS (i + 1) τ) hC hk (K := 3 * τ + 2) le_rfl
    (by show 2 * (τ + 1) ≤ 3 * τ + 2; omega) (n := n) hc hx
    (by rw [show 2 * (3 * τ + 2) = 6 * τ + 4 by ring]; exact hxl) hj
  have h1 : dArt T i Z ≤ dPrime T i A := by
    refine dArt_le_of_rotated T i (List.IsRotated.trans ?_ hZ)
    rw [← hrot]
    exact ⟨k, rfl⟩
  rw [hd]
  exact le_trans hle h1

theorem gapDel_of (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms) (hτ : 1 ≤ τ) :
    GapDel T i := by
  intro A k a u Rw c x R₀ _ _ _ _ hc ⟨N, hxN⟩ hrot _ hlong
  have hcl : 0 < c.length := (hC.root_primitive c hc).length_pos
  have hxl : (6 * τ + 4) * c.length ≤ x.length := by
    rw [List.length_append, length_flatten_replicate] at hlong
    have e1 : (n + 10 * τ + 3) * c.length = n * c.length + (10 * τ + 3) * c.length := by ring
    have e2 : (6 * τ + 4) * c.length ≤ (10 * τ + 3) * c.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h := dPrime_del T hC hc hrot hxN hxl
  have hτ0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  linarith

theorem pow_split3 {α : Type*} (b : List α) (τ : ℕ) :
    (List.replicate (2 * τ + 2) b).flatten =
      (List.replicate (τ + 1) b).flatten ++ (List.replicate τ b).flatten ++ b := by
  rw [show 2 * τ + 2 = (τ + 1) + τ + 1 by ring, flatten_replicate_add, flatten_replicate_add,
    S41.pow_one]

section Cuts

variable {α : Type*} {C : RankCtx α}

def CutsOfL (C : RankCtx α) (k : ℕ) (P S Z : List α) : Prop :=
  ∃ P₁ T₁ T₂ S₁ M, P = P₁ ++ T₁ ∧ S = T₂ ++ S₁ ∧ Z = P₁ ++ M ++ S₁ ∧ S47.Short C k T₁ ∧
    S47.Short C k T₂

end Cuts

theorem maxL_of_long (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {A : Wd m} {k : ℕ} {a u Rw : Wd m} (L : Long725 T i A k a u Rw)
    (hsh : A.rotate k = u ++ Rw) (hμ : τ + 1 ≤ mu n τ - τ) :
    ∀ x : Wd m, x <:+ Rw → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (x ++ u) := by
  rintro x ⟨t, ht⟩ hx ⟨c, hc, hf⟩
  have hl : (τ + 1) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ hμ) L.long.le
  have hca : c.length = a.length :=
    hC.root_length_eq L.root hc L.frac (S47.frac_sub hf ⟨x, [], by simp⟩) hl
  have hin : x ++ u <:+: (List.replicate 3 A).flatten := by
    refine List.IsInfix.trans ?_ (rot_pow_infix A k 2)
    rw [S41.pow_two, hsh]
    exact ⟨u ++ t, Rw, by rw [← ht]; simp [List.append_assoc]⟩
  have h1 := L.maxl 3 c (x ++ u) hc hf hin (by
    rw [hca, List.length_append]; have := L.long; omega)
  rw [List.length_append] at h1
  exact hx (List.eq_nil_of_length_eq_zero (by omega))

end S72e

end BurnsideOdd
