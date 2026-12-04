import BurnsideOdd.Section72g

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

section Gen

variable {α : Type*} {C : RankCtx α}

open S47

theorem sum_ex_gen (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k)
    (hk2 : 2 * ((C.τ : ℚ) + 1) ≤ k) (S P : List α) :
    ∑ t ∈ occs C k (S ++ [] ++ P), ex C k S [] t ≤ 2 * k + 2 * (C.τ + 1) := by
  classical
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  set B := S ++ [] ++ P with hBdef
  have parts : ∀ t ∈ occs C k B, ∀ c ∈ C.Root, FracPower c t.2.1 →
      ex C k S [] t * c.length ≤ min ((lpart S t).length : ℚ) (k * c.length) +
        min ((rpart S [] t).length : ℚ) (k * c.length) := by
    intro t ht c hc hf
    obtain ⟨hB, -, -⟩ := mem_occs.mp ht
    have e := ex_mul hC hk ht hc hf
    have hm : (mpart S [] t).length = 0 := by
      have := (mpart_infix hB).length_le
      simpa using this
    obtain ⟨u1, u2, u3, u4⟩ := uncharged_le hC hk ht hc hf
    rw [hm, Nat.cast_zero, zero_add] at e
    rw [e]
    exact add_le_add (le_min u2 u1) (le_min u4 u3)
  have crossing : ∀ t ∈ occs C k B, ex C k S [] t ≠ 0 →
      t.1.length < S.length ∧ S.length < t.1.length + t.2.1.length := by
    intro t ht hne
    by_contra hcon
    apply hne
    refine ex_zero hC hk ht ?_
    simp only [List.append_nil]
    by_cases h : t.1.length < S.length
    · left; exact not_lt.mp (fun h' => hcon ⟨h, h'⟩)
    · right; omega
  have lshort : ∀ t ∈ occs C k B, ¬ LH C S t → S.length < t.1.length + t.2.1.length →
      ∀ c ∈ C.Root, FracPower c t.2.1 → (lpart S t).length < (C.τ + 1) * c.length :=
    fun t _ hL hx c hc hf => by
      by_contra h; exact hL ⟨c, hc, hf, by omega, hx⟩
  have rshort : ∀ t ∈ occs C k B, ¬ RH C S [] t → t.1.length < S.length →
      ∀ c ∈ C.Root, FracPower c t.2.1 → (rpart S [] t).length < (C.τ + 1) * c.length :=
    fun t _ hR hx c hc hf => by
      by_contra h; exact hR ⟨c, hc, hf, by omega, by simpa using hx⟩
  have heavy : ∀ t ∈ occs C k B, t.1.length < S.length →
      S.length < t.1.length + t.2.1.length → LH C S t ∨ RH C S [] t := by
    intro t ht h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, -, -⟩ := mem_occs.mp ht
    obtain ⟨c, hc, hf, hl⟩ := occ_root hC hk ht
    have a1 := lshort t ht hcon.1 h2 c hc hf
    have a2 := rshort t ht hcon.2 h1 c hc hf
    have hm : (mpart S [] t).length = 0 := by
      have := (mpart_infix hB).length_le
      simpa using this
    have hw := congrArg List.length (parts_eq S [] t)
    simp only [List.length_append] at hw
    have : (t.2.1.length : ℚ) < 2 * ((C.τ : ℚ) + 1) * c.length := by
      have : t.2.1.length < 2 * ((C.τ + 1) * c.length) := by omega
      have h' : ((t.2.1.length : ℕ) : ℚ) < ((2 * ((C.τ + 1) * c.length) : ℕ) : ℚ) := by
        exact_mod_cast this
      push_cast at h'; linarith
    have := cast_mul_le hk2 c.length
    linarith
  have boundL : ∀ t ∈ occs C k B, ¬ RH C S [] t → ex C k S [] t ≤ k + (C.τ + 1) := by
    intro t ht hR
    by_cases hz : ex C k S [] t = 0
    · rw [hz]; linarith
    obtain ⟨h1, -⟩ := crossing t ht hz
    obtain ⟨-, hM, -⟩ := mem_occs.mp ht
    obtain ⟨c, hc, hf⟩ := hM.1
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have p := parts t ht c hc hf
    have r := rshort t ht hR h1 c hc hf
    have r' : ((rpart S [] t).length : ℚ) < ((C.τ : ℚ) + 1) * c.length := by
      exact_mod_cast r
    have m1 := min_le_right ((lpart S t).length : ℚ) (k * c.length)
    have m2 := min_le_left ((rpart S [] t).length : ℚ) (k * c.length)
    refine le_of_mul_le_mul_right ?_ hcp
    nlinarith
  have boundR : ∀ t ∈ occs C k B, ¬ LH C S t → ex C k S [] t ≤ k + (C.τ + 1) := by
    intro t ht hL
    by_cases hz : ex C k S [] t = 0
    · rw [hz]; linarith
    obtain ⟨-, h2⟩ := crossing t ht hz
    obtain ⟨-, hM, -⟩ := mem_occs.mp ht
    obtain ⟨c, hc, hf⟩ := hM.1
    have hcp : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
    have p := parts t ht c hc hf
    have l := lshort t ht hL h2 c hc hf
    have l' : ((lpart S t).length : ℚ) < ((C.τ : ℚ) + 1) * c.length := by
      exact_mod_cast l
    have m1 := min_le_left ((lpart S t).length : ℚ) (k * c.length)
    have m2 := min_le_right ((rpart S [] t).length : ℚ) (k * c.length)
    refine le_of_mul_le_mul_right ?_ hcp
    nlinarith
  by_cases hboth : ∃ t₀ ∈ occs C k B, LH C S t₀ ∧ RH C S [] t₀
  · obtain ⟨t₀, ht₀, hL₀, hR₀⟩ := hboth
    rw [Finset.sum_eq_single_of_mem t₀ ht₀ (fun t ht hne => by
      by_contra hz
      obtain ⟨h1, h2⟩ := crossing t ht hz
      rcases heavy t ht h1 h2 with h | h
      · exact hne (LH.uniq hC ht ht₀ h hL₀)
      · exact hne (RH.uniq hC ht ht₀ h hR₀))]
    have := ex_lt_two hC hk ht₀
    linarith
  · push Not at hboth
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun t => LH C S t)]
    have s1 : ∑ t ∈ (occs C k B).filter (fun t => LH C S t), ex C k S [] t ≤ k + (C.τ + 1) := by
      refine sum_le_one (fun a ha b hb => ?_) (fun a ha => ?_) (by linarith)
      · rw [Finset.mem_filter] at ha hb
        exact LH.uniq hC ha.1 hb.1 ha.2 hb.2
      · rw [Finset.mem_filter] at ha
        exact boundL a ha.1 (hboth a ha.1 ha.2)
    have s2 : ∑ t ∈ (occs C k B).filter (fun t => ¬ LH C S t), ex C k S [] t ≤
        k + (C.τ + 1) := by
      rw [← Finset.sum_filter_of_ne (p := fun t => RH C S [] t) (fun t ht hz => by
        rw [Finset.mem_filter] at ht
        obtain ⟨h1, h2⟩ := crossing t ht.1 hz
        exact (heavy t ht.1 h1 h2).resolve_left ht.2)]
      refine sum_le_one (fun a ha b hb => ?_) (fun a ha => ?_) (by linarith)
      · simp only [Finset.mem_filter] at ha hb
        exact RH.uniq hC ha.1.1 hb.1.1 ha.2 hb.2
      · simp only [Finset.mem_filter] at ha
        exact boundR a ha.1.1 ha.1.2
    linarith

end Gen

end S72e

end BurnsideOdd
