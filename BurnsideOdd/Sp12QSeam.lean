import BurnsideOdd.Sp12QJoint

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12Q

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U Sp12P

section General

variable {α : Type*} {C : RankCtx α}

theorem seam_stop (hC : C.Axioms) (tau : C.τ = 12) {A P x rest w S a : List α}
    (hA : A = P ++ x ++ rest) (hxw : x <+: w) (hmax : C.MaxOcc P w S) (ha : a ∈ C.Root)
    (hfa : FracPower a w) (long : 13 * a.length ≤ x.length) :
    ∀ b v, OccAt C 63 A b v → b < P.length → ∀ e ∈ C.Root, FracPower e v →
      b + v.length < P.length + 13 * e.length := by
  intro b v oc bl e he fe
  by_contra h
  push Not at h
  have hel := (hC.root_primitive e he).length_pos
  have hne : P ≠ [] := by
    intro h0; rw [h0, List.length_nil] at bl; omega
  obtain ⟨P', z, hP⟩ : ∃ P' z, P = P' ++ [z] :=
    ⟨P.dropLast, P.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hPl : P.length = P'.length + 1 := by rw [hP, List.length_append, List.length_singleton]
  obtain ⟨r, hr⟩ := hxw
  let j := min (13 * e.length) x.length
  have hjx : j ≤ x.length := Nat.min_le_right _ _
  have htk : (x.take j).length = j := by rw [List.length_take]; omega
  have hA' : A = P' ++ ([z] ++ x.take j) ++ (x.drop j ++ rest) := by
    rw [hA, hP]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.append_assoc (List.take j x), List.take_append_drop]
  have sg : seg A (P.length - 1) (P.length + j) = [z] ++ x.take j :=
    S71d.seg_eq hA' (by omega) (by simp only [List.length_append, List.length_singleton, htk]; omega)
  have fseg : FracPower e (seg A (P.length - 1) (P.length + j)) :=
    occ_segment oc fe (by omega) (by omega) (by omega)
  rw [sg] at fseg
  have hxt : w.take j = x.take j := by
    rw [← hr, List.take_append_of_le_length hjx]
  have hwl : j ≤ w.length := by rw [← hr, List.length_append]; omega
  have hmax' : C.MaxOcc (P' ++ [z]) (w.take j ++ w.drop j) S := by
    rw [List.take_append_drop, ← hP]; exact hmax
  have key := hC.overlap_lt_left (Y := P') (q := [z]) (c := w.take j) (p := w.drop j) (X := S)
    hmax' (List.cons_ne_nil _ _) ha (by rw [List.take_append_drop]; exact hfa) he
    (by rw [hxt]; exact fseg)
  rw [tau, List.length_take, min_eq_left hwl] at key
  have m1 := Nat.min_le_left a.length e.length
  have m2 := Nat.min_le_right a.length e.length
  have := key.2
  omega

end General

theorem long_xy {m n : ℕ} (hn : 449 ≤ n) {x Q y w s a : Wd m} (hw : w = x ++ Q ++ y)
    (hQ : Q.length < 48 * a.length)
    (lx : (x.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * ((12 : ℕ) : ℚ) + 1) * a.length)
    (ly : (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * ((12 : ℕ) : ℚ) + 1) * a.length)
    (hsl : s.length + n * a.length < w.length + 12 * a.length) :
    13 * a.length ≤ x.length ∧ 13 * a.length ≤ y.length := by
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have hs : (n : ℚ) * a.length < (w.length : ℚ) + 12 * a.length := by
    have : n * a.length < w.length + 12 * a.length := by omega
    exact_mod_cast this
  have hwq : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have hQq : (Q.length : ℚ) < 48 * a.length := by exact_mod_cast hQ
  have h449 : (449 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
  push_cast at lx ly
  constructor
  · by_contra h
    push Not at h
    have hq : (x.length : ℚ) < 13 * a.length := by exact_mod_cast h
    nlinarith
  · by_contra h
    push Not at h
    have hq : (y.length : ℚ) < 13 * a.length := by exact_mod_cast h
    nlinarith

theorem prepJointEntry {m n : ℕ} (hn : 449 ≤ n) : PrepJointEntry m n := by
  intro r s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄
    A₀ B₀ x t y u Y Q slot seam hC vis eL eR
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨cA, cB, -, -, -, pA, sB, -, -, eA, eB, lP, rS, ha, hfw, hmax, hw, hQ, -, lx, ly, -, -, -⟩ :=
    seam
  obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, K, s', hP, hM, h1, h2, h4, hR, hwl, triD, triE, hp, heK, hs,
    hsS, hsl, hmaxK⟩ := hC
  obtain ⟨-, -, -, ⟨fw, -⟩, -⟩ := slot.1.1
  obtain ⟨-, -, data, -⟩ := fw
  have hal := (ax.root_primitive a ha).length_pos
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 48 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have ⟨lgx, lgy⟩ := long_xy hn hw hQl lx ly (by simpa [ctxR_n, ctxR_τ] using hsl)
  have spellL : P = L₀ ++ e' ++ D₁ := by rw [hP, hp, List.append_assoc]
  have cutL : e' <+: E₁ ++ K := ⟨D₃, heK⟩
  have sE₁ : S47.Short (ctxR s.val) 12 E₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
      (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, List.infix_refl _⟩)
  have sD₁ : S47.Short (ctxR s.val) 12 D₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
      (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩)
  have preL : P <+: A₀ := List.IsPrefix.trans ⟨x ++ t, by rw [eA, List.append_assoc]⟩ pA
  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = P ++ x ++ (t ++ restA) := by rw [← hrestA, eA]; simp only [List.append_assoc]
  have stopL := seam_stop ax rfl hA₀ ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ hmax ha hfw lgx
  have L₀P : L₀.length ≤ P.length := by rw [hP, List.length_append]; omega
  obtain ⟨c, hc, i, il, bi, fm, fi⟩ := read_cancel_prefix s.val ax spellL cutL sE₁ sD₁ preL eL
    (fun b v oc bl => stopL b v oc (by omega))
  obtain ⟨S', hS'⟩ := rS
  set inv := (ctxR s.val).inv with hinv
  have ii : ∀ z, inv (inv z) = z := ax.inv_inv
  have eqR : winv inv S' ++ winv inv s' = winv inv E₂ ++ K := by
    have h := congrArg (winv inv) hsS
    rw [← hS'] at h
    simp only [winv_append, winv_winv ii, List.append_assoc] at h
    exact List.append_cancel_left h
  have spellR : winv inv S = winv inv R₀ ++ winv inv S' ++ [] := by
    rw [← hS', winv_append, List.append_nil]
  have cutR : winv inv S' <+: winv inv E₂ ++ K := ⟨winv inv s', eqR⟩
  have sE₂ : S47.Short (ctxR s.val) 12 (winv inv E₂) :=
    LayLarge.short_winv s.val ax (FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
      (Or.inr ⟨E₂, ⟨E₁, E₂, W₃, triE, Or.inr (Or.inl rfl)⟩, List.infix_refl _⟩))
  have snil : S47.Short (ctxR s.val) 12 ([] : Wd m) := S47.short_nil ax (by decide)
  obtain ⟨preB, hpreB⟩ := sB
  have hB₀ : winv inv B₀ = winv inv S ++ winv inv y ++ (winv inv u ++ winv inv preB) := by
    rw [← hpreB, eB]; simp only [winv_append, List.append_assoc]
  have preR : winv inv S <+: winv inv B₀ := ⟨_, by rw [hB₀, List.append_assoc]⟩
  have hyw : winv inv y <+: winv inv w := ⟨winv inv Q ++ winv inv x, by
    rw [hw]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 13 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have stopR := seam_stop ax rfl hB₀ hyw (ax.maxOcc_winv hmax) (ax.root_inv a ha)
    (fracPower_winv inv hfw) lgy'
  have R₀S : (winv inv R₀).length ≤ (winv inv S).length := by
    rw [winv_length, winv_length, ← hS', List.length_append]; omega
  obtain ⟨e, he, j, jl, bj, rm, fj⟩ := read_cancel_prefix s.val ax spellR cutR sE₂ snil preR eR
    (fun b v oc bl => stopR b v oc (by omega))
  have hel := (ax.root_primitive e he).length_pos
  have hcl := (ax.root_primitive c hc).length_pos
  have bi' : 12 * c.length < i := by split_ifs at bi <;> omega
  have bj' : 12 * e.length < j := by simp only [ite_true] at bj; omega
  exact opposite_mark_reads s.val hn data.1 hc he (pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀)
    fm rm il jl bi' bj' fi fj

theorem prepJoint {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) : PrepJoint m n 12 :=
  prepJoint_of_entry odd hn (prepJointEntry hn)

end BurnsideOdd.Sp12Q
