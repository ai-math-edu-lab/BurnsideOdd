import BurnsideOdd.Sp12QLong

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12Q

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U Sp12P

section General

variable {α : Type*} {C : RankCtx α}

theorem noread (hC : C.Axioms) (tau : C.τ = 12) {P x rest w S a : List α}
    (hxw : x <+: w) (hmax : C.MaxOcc P w S) (ha : a ∈ C.Root) (hfa : FracPower a w)
    (long : 13 * a.length ≤ x.length) : ¬ ReadsInto C P (x ++ rest) := by
  rintro ⟨e, he, z, P', j, hP, hj, big, fe⟩
  have hel := (hC.root_primitive e he).length_pos
  obtain ⟨r, hr⟩ := hxw
  let j' := min j x.length
  have hjx : j' ≤ x.length := Nat.min_le_right _ _
  have h1 : (x ++ rest).take j' = x.take j' := List.take_append_of_le_length hjx
  have sub : [z] ++ x.take j' <+: [z] ++ (x ++ rest).take j := by
    rw [List.prefix_append_right_inj, ← h1]; exact List.take_prefix_take_left (Nat.min_le_left _ _)
  have fz : FracPower e ([z] ++ x.take j') := S47.frac_sub fe sub.isInfix
  have hxt : w.take j' = x.take j' := by rw [← hr, List.take_append_of_le_length hjx]
  have hwl : j' ≤ w.length := by rw [← hr, List.length_append]; omega
  have hmax' : C.MaxOcc (P' ++ [z]) (w.take j' ++ w.drop j') S := by
    rw [List.take_append_drop, ← hP]; exact hmax
  have key := hC.overlap_lt_left (Y := P') (q := [z]) (c := w.take j') (p := w.drop j') (X := S)
    hmax' (List.cons_ne_nil _ _) ha (by rw [List.take_append_drop]; exact hfa) he
    (by rw [hxt]; exact fz)
  rw [tau, List.length_take, min_eq_left hwl] at key
  have m1 := Nat.min_le_left a.length e.length
  have m2 := Nat.min_le_right a.length e.length
  have := key.2
  omega

theorem noread_pre (hC : C.Axioms) (tau : C.τ = 12) {L p x rest w S a : List α}
    (sp : S47.Short C 24 p) (hxw : x <+: w) (hmax : C.MaxOcc (L ++ p) w S) (ha : a ∈ C.Root)
    (hfa : FracPower a w) (long : 13 * a.length ≤ x.length) :
    ¬ ReadsInto C L (p ++ x ++ rest) := by
  rintro ⟨e, he, z, L', j, hL, hj, big, fe⟩
  have hel := (hC.root_primitive e he).length_pos
  by_cases hjp : j ≤ p.length
  · have t1 : (p ++ x ++ rest).take j = p.take j := by
      rw [List.append_assoc, List.take_append_of_le_length hjp]
    rw [t1] at fe
    have f2 : FracPower e (p.take j) := S47.frac_sub fe (List.suffix_append _ _).isInfix
    have := sp e he (p.take j) (List.take_prefix _ _).isInfix f2
    rw [List.length_take, min_eq_left hjp] at this
    omega
  · push Not at hjp
    have t1 : (p ++ x ++ rest).take j = p ++ (x ++ rest).take (j - p.length) := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
    rw [t1] at fe
    have fp : FracPower e p := S47.frac_sub fe ⟨[z], (x ++ rest).take (j - p.length), by
      simp only [List.append_assoc]⟩
    have lp := sp e he p (List.infix_refl _) fp
    obtain ⟨r, hr⟩ := hxw
    let j' := min (j - p.length) x.length
    have hjx : j' ≤ x.length := Nat.min_le_right _ _
    have hne : [z] ++ p ≠ [] := by simp
    obtain ⟨s, z', hs⟩ : ∃ s z', [z] ++ p = s ++ [z'] :=
      ⟨([z] ++ p).dropLast, ([z] ++ p).getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hLp : L ++ p = (L' ++ s) ++ [z'] := by
      rw [hL, List.append_assoc, hs, ← List.append_assoc]
    have h1 : (x ++ rest).take j' = x.take j' := List.take_append_of_le_length hjx
    have pre : [z'] ++ x.take j' <+: [z'] ++ (x ++ rest).take (j - p.length) := by
      rw [List.prefix_append_right_inj, ← h1]
      exact List.take_prefix_take_left (Nat.min_le_left _ _)
    have suf : [z'] ++ (x ++ rest).take (j - p.length) <:+
        [z] ++ (p ++ (x ++ rest).take (j - p.length)) :=
      ⟨s, by rw [← List.append_assoc [z] p, hs, List.append_assoc]⟩
    have fz : FracPower e ([z'] ++ x.take j') := S47.frac_sub fe (pre.isInfix.trans suf.isInfix)
    have hxt : w.take j' = x.take j' := by rw [← hr, List.take_append_of_le_length hjx]
    have hwl : j' ≤ w.length := by rw [← hr, List.length_append]; omega
    have hmax' : C.MaxOcc ((L' ++ s) ++ [z']) (w.take j' ++ w.drop j') S := by
      rw [List.take_append_drop, ← hLp]; exact hmax
    have key := hC.overlap_lt_left (Y := L' ++ s) (q := [z']) (c := w.take j') (p := w.drop j')
      (X := S) hmax' (List.cons_ne_nil _ _) ha (by rw [List.take_append_drop]; exact hfa) he
      (by rw [hxt]; exact fz)
    rw [tau, List.length_take, min_eq_left hwl] at key
    have m1 := Nat.min_le_left a.length e.length
    have m2 := Nat.min_le_right a.length e.length
    have := key.2
    omega

end General

theorem protect_left24 {m n r : ℕ} (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q p : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (loss : P = d.l₀ ++ p) (sp : S47.Short (ctxR d.T) 24 p) (two : 1 < d.nr) :
    d.nl ≤ d.ol + 1 := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨lgx, -⟩ := seam_longUpper d hn seam vis
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = d.l₀ ++ [] ++ (p ++ x ++ (t ++ restA)) := by
    rw [← hrestA, eA, loss]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [loss] at hmax
  have nr := noread_pre ax rfl (rest := t ++ restA) sp ⟨Q ++ y, by rw [hw, List.append_assoc]⟩
    hmax ha hfw lgx
  rw [← List.append_nil d.l₀] at nr
  exact d.left_test odd hn cA hA₀ le_rfl (Or.inr ⟨two, S47.short_nil ax (by decide), nr⟩)

theorem protect_right {m n r : ℕ} (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q F : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (loss : S = F ++ d.r₀) (sF : S47.Short (ctxR d.T) 12 F) (two : 1 < d.nl) :
    d.nr ≤ d.orr + 1 := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨-, lgy⟩ := seam_longUpper d hn seam vis
  obtain ⟨-, cB, -, -, -, -, sB, -, -, -, eB, -, -, ha, hfw, hmax, hw, -⟩ := seam
  set inv := (ctxR d.T).inv with hinv
  obtain ⟨preB, hpreB⟩ := sB
  have hB₀ : winv inv B₀ = winv inv d.r₀ ++ winv inv F ++ (winv inv y ++ (winv inv u ++ winv inv preB)) := by
    rw [← hpreB, eB, loss]; simp only [winv_append, List.append_assoc]
  have hyw : winv inv y <+: winv inv w := ⟨winv inv Q ++ winv inv x, by
    rw [hw]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 13 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have nr := noread ax rfl (rest := winv inv u ++ winv inv preB) hyw (ax.maxOcc_winv hmax)
    (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'
  have eS : winv inv S = winv inv d.r₀ ++ winv inv F := by rw [loss, winv_append]
  rw [eS] at nr
  exact d.right_test odd hn cB hB₀ le_rfl (Or.inr ⟨two, LayLarge.short_winv d.T ax sF, nr⟩)

theorem lossR_of_shapeA {m n r : ℕ} (d : Sp12P.Window m n r) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (h : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) :
    ∃ F, S = F ++ d.r₀ ∧ S47.Short (ctxR d.T) 12 F := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  rcases h with ⟨-, -, hR, -⟩ | ⟨D₁, D₂, E₁, E₂, T2, -⟩ | ⟨p, -, -, -, hR, -⟩
  · exact ⟨[], by rw [hR, List.nil_append], S47.short_nil ax (by decide)⟩
  · exact ⟨E₂, T2.hR, FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
      (Or.inr ⟨E₂, ⟨E₁, E₂, W₃, T2.triE, Or.inr (Or.inl rfl)⟩, List.infix_refl _⟩)⟩
  · exact ⟨[], by rw [hR, List.nil_append], S47.short_nil ax (by decide)⟩

end BurnsideOdd.Sp12Q
