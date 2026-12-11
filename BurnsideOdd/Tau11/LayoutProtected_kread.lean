import BurnsideOdd.Tau11.LayoutProtected_tests
import BurnsideOdd.Sp12WK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E

section Words

variable {α : Type*} {C : RankCtx α}

theorem line_split11 (hC : C.Axioms) (tau : C.τ = 11) {c b u : List α} (hc : c ∈ C.Root)
    (hb : b ∈ C.Root) (fc : FracPower c u) (fb : FracPower b u) :
    (∃ k, b = c.rotate k) ∨
      (u.length + 1 < c.length + b.length ∧ (11 * c.length ≤ u.length → b.length < 11 * c.length)) := by
  have cpos := (hC.root_primitive c hc).length_pos
  by_cases hl : c.length + b.length - Nat.gcd c.length b.length ≤ u.length
  · exact Or.inl (common_frac_power (hC.root_primitive c hc) (hC.root_primitive b hb) fc fb hl)
  · right
    have g := Nat.gcd_pos_of_pos_left b.length cpos
    have gl := Nat.gcd_le_left b.length cpos
    refine ⟨by omega, fun h12 => ?_⟩
    obtain ⟨r, hr⟩ := fc.letters
    let c' := c.rotate r
    have cl : c'.length = c.length := List.length_rotate _ _
    have sub : GapMid.pw c' 11 <:+: u := by
      apply S71b.infix_of_getElem (o:=0)
      · simp only [Nat.zero_add, length_pw, cl]; exact h12
      · intro i hi
        simp only [Nat.zero_add]
        have hi' : i < 11 * c'.length := by simpa only [length_pw] using hi
        rw [hr i (by rw [cl] at hi'; omega), S71.getElem?_pow hi']
        exact BurnsideOdd.pw_rotate cpos r i
    have := length_lt_of_cor_4_6 (τ := 11) (a := c') (B := b)
      (fun k h => by
        have := hC.cor_4_6 c' (hC.root_rotate c hc r) _ (hC.root_rotate b hb k)
        rw [tau] at this; exact this h)
      (S71.fracPower_infix fb sub)
    rwa [cl] at this

theorem noread_K11 (hC : C.Axioms) (tau : C.τ = 11) (hred : ∀ b ∈ C.Root, L515.PwRed C.inv b)
    {U K₁ D₁ x rest w S a : List α}
    (sD : S47.Short C 11 D₁) (hmax : C.MaxOcc (U ++ (K₁ ++ D₁)) w S) (ha : a ∈ C.Root)
    (hfw : FracPower a w) (hxw : x <+: w) (long : 12 * a.length ≤ x.length)
    (hK : FracPower (winv C.inv a) K₁) (hKl : K₁.length < 22 * a.length) :
    ¬ CLUnprep.Reads34 C U (K₁ ++ (D₁ ++ (x ++ rest))) := by
  rintro ⟨c, hc, z, Q, j, hU, hj, big, fe⟩
  have cpos := (hC.root_primitive c hc).length_pos
  have apos := (hC.root_primitive a ha).length_pos
  have hai : winv C.inv a ∈ C.Root := hC.root_inv a ha
  have hail : (winv C.inv a).length = a.length := winv_length _ _
  have sufz : (K₁ ++ (D₁ ++ (x ++ rest))).take j <:+ [z] ++ (K₁ ++ (D₁ ++ (x ++ rest))).take j :=
    List.suffix_append _ _
  have u1t : K₁.take (min j K₁.length) = (K₁ ++ (D₁ ++ (x ++ rest))).take (min j K₁.length) :=
    (List.take_append_of_le_length (Nat.min_le_right _ _)).symm
  have u1c : FracPower c (K₁.take (min j K₁.length)) := S47.frac_sub fe (by
    rw [u1t]; exact ((List.take_prefix_take_left (Nat.min_le_left _ _)).isInfix).trans sufz.isInfix)
  have u1a : FracPower (winv C.inv a) (K₁.take (min j K₁.length)) := S47.frac_sub hK (List.take_prefix _ _).isInfix
  have u1l : (K₁.take (min j K₁.length)).length = min j K₁.length := by rw [List.length_take]; omega
  have hD : K₁.length < j → min (j - K₁.length) D₁.length < 11 * c.length := by
    intro lt
    have e1 : (K₁ ++ (D₁ ++ (x ++ rest))).take j = K₁ ++ (D₁ ++ (x ++ rest)).take (j - K₁.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    have e2 : D₁.take (min (j - K₁.length) D₁.length) =
        (D₁ ++ (x ++ rest)).take (min (j - K₁.length) D₁.length) :=
      (List.take_append_of_le_length (Nat.min_le_right _ _)).symm
    have s2 : (D₁ ++ (x ++ rest)).take (j - K₁.length) <:+ [z] ++ (K₁ ++ (D₁ ++ (x ++ rest))).take j := by
      rw [e1]; exact ⟨[z] ++ K₁, by simp only [List.append_assoc]⟩
    have sub : D₁.take (min (j - K₁.length) D₁.length) <:+: [z] ++ (K₁ ++ (D₁ ++ (x ++ rest))).take j := by
      rw [e2]
      exact ((List.take_prefix_take_left (Nat.min_le_left _ _)).isInfix).trans s2.isInfix
    have := sD c hc _ (List.take_prefix _ _).isInfix (S47.frac_sub fe sub)
    rwa [List.length_take, min_eq_left (Nat.min_le_right _ _)] at this
  have hX : K₁.length + D₁.length < j →
      j - (K₁.length + D₁.length) < 12 * min a.length c.length ∧
        j - (K₁.length + D₁.length) ≤ x.length ∧
        FracPower c (x.take (j - (K₁.length + D₁.length))) := by
    intro lt
    have tl : K₁ ++ (D₁ ++ (x ++ rest)) = (K₁ ++ D₁) ++ (x ++ rest) := by rw [List.append_assoc]
    rw [tl] at fe hj
    have pl : (K₁ ++ D₁).length = K₁.length + D₁.length := List.length_append
    have t1 : ((K₁ ++ D₁) ++ (x ++ rest)).take j =
        (K₁ ++ D₁) ++ (x ++ rest).take (j - (K₁ ++ D₁).length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    rw [t1] at fe
    have hjx : min (j - (K₁ ++ D₁).length) x.length ≤ x.length := Nat.min_le_right _ _
    have hne : [z] ++ (K₁ ++ D₁) ≠ [] := by simp
    obtain ⟨s, z', hs⟩ : ∃ s z', [z] ++ (K₁ ++ D₁) = s ++ [z'] :=
      ⟨([z] ++ (K₁ ++ D₁)).dropLast, ([z] ++ (K₁ ++ D₁)).getLast hne,
        (List.dropLast_append_getLast hne).symm⟩
    have hLp : U ++ (K₁ ++ D₁) = (Q ++ s) ++ [z'] := by
      rw [hU, List.append_assoc, hs, ← List.append_assoc]
    have h1 : (x ++ rest).take (min (j - (K₁ ++ D₁).length) x.length) =
        x.take (min (j - (K₁ ++ D₁).length) x.length) := List.take_append_of_le_length hjx
    have pre : [z'] ++ x.take (min (j - (K₁ ++ D₁).length) x.length) <+:
        [z'] ++ (x ++ rest).take (j - (K₁ ++ D₁).length) := by
      rw [List.prefix_append_right_inj, ← h1]
      exact List.take_prefix_take_left (Nat.min_le_left _ _)
    have suf : [z'] ++ (x ++ rest).take (j - (K₁ ++ D₁).length) <:+
        [z] ++ ((K₁ ++ D₁) ++ (x ++ rest).take (j - (K₁ ++ D₁).length)) :=
      ⟨s, by rw [← List.append_assoc [z] (K₁ ++ D₁), hs, List.append_assoc]⟩
    have fz : FracPower c ([z'] ++ x.take (min (j - (K₁ ++ D₁).length) x.length)) :=
      S47.frac_sub fe (pre.isInfix.trans suf.isInfix)
    obtain ⟨r, hr⟩ := hxw
    have hxt : w.take (min (j - (K₁ ++ D₁).length) x.length) =
        x.take (min (j - (K₁ ++ D₁).length) x.length) := by
      rw [← hr, List.take_append_of_le_length hjx]
    have hwl : min (j - (K₁ ++ D₁).length) x.length ≤ w.length :=
      le_trans hjx (show x <+: w from ⟨r, hr⟩).length_le
    have hmax' : C.MaxOcc ((Q ++ s) ++ [z'])
        (w.take (min (j - (K₁ ++ D₁).length) x.length) ++ w.drop (min (j - (K₁ ++ D₁).length) x.length)) S := by
      rw [List.take_append_drop, ← hLp]; exact hmax
    have key := hC.overlap_lt_left (Y := Q ++ s) (q := [z'])
      (c := w.take (min (j - (K₁ ++ D₁).length) x.length))
      (p := w.drop (min (j - (K₁ ++ D₁).length) x.length))
      (X := S) hmax' (List.cons_ne_nil _ _) ha (by rw [List.take_append_drop]; exact hfw) hc
      (by rw [hxt]; exact fz)
    rw [tau, List.length_take, min_eq_left hwl] at key
    have k2 := key.2
    have fx : FracPower c (x.take (min (j - (K₁ ++ D₁).length) x.length)) :=
      S47.frac_sub fz (List.suffix_append _ _).isInfix
    rw [pl] at fx k2
    have m1 := Nat.min_le_left a.length c.length
    have jle : j - (K₁.length + D₁.length) ≤ x.length := by
      by_contra! h
      rw [min_eq_right h.le] at k2
      omega
    rw [min_eq_left jle] at fx k2
    exact ⟨by omega, jle, fx⟩
  have dshort : K₁.length + D₁.length < j → D₁.length < 11 * c.length := fun h => by
    have := hD (by omega); rwa [min_eq_right (by omega)] at this
  rcases line_split11 hC tau hc hai u1c u1a with ⟨k, hk⟩ | ⟨lt1, ce⟩
  ·
    have dl : c.length = a.length := by rw [← hail, hk, List.length_rotate]
    by_cases c1 : j ≤ K₁.length
    · omega
    by_cases c2 : j ≤ K₁.length + D₁.length
    · have := hD (by omega); rw [min_eq_left (by omega)] at this; omega
    obtain ⟨xUpper, xle, fx⟩ := hX (by omega)
    have := dshort (by omega)
    have crot : c ~r winv C.inv a := ⟨k, hk.symm⟩
    have fxa : FracPower a (x.take (j - (K₁.length + D₁.length))) :=
      S47.frac_sub hfw ((List.take_prefix _ x).trans hxw).isInfix
    have oh := LemF12C.opp_half hC.inv_inv hC.inv_ne apos (hred a ha) fxa (FinWide.frac_of_rot crot fx)
    rw [List.length_take, min_eq_left xle] at oh
    omega
  ·
    rw [hail, u1l] at lt1 ce
    by_cases c1 : j ≤ K₁.length
    · rw [min_eq_left c1] at lt1 ce
      by_cases b12 : 11 * c.length ≤ j
      · have := ce b12; omega
      · omega
    rw [min_eq_right (by omega : K₁.length ≤ j)] at lt1 ce
    by_cases c2 : j ≤ K₁.length + D₁.length
    · have := hD (by omega); rw [min_eq_left (by omega)] at this
      by_cases b12 : 11 * c.length ≤ K₁.length
      · have := ce b12; omega
      · omega
    obtain ⟨xUpper, xle, fx⟩ := hX (by omega)
    have dD := dshort (by omega)
    have m2 := Nat.min_le_right a.length c.length
    by_cases b12 : 11 * c.length ≤ K₁.length
    · have a12 := ce b12
      by_cases xa : j - (K₁.length + D₁.length) < a.length
      · omega
      · exfalso
        refine Sp12W.k0_trick hC hred hc ha (p₁ := K₁.take a.length) (p₃ := x.take a.length)
          (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) ?_ ?_ ?_ ?_ (by omega)
        · exact S47.frac_sub u1c (List.take_prefix_take_left (by omega)).isInfix
        · exact S47.frac_sub hK (List.take_prefix _ _).isInfix
        · exact S47.frac_sub fx (List.take_prefix_take_left (by omega)).isInfix
        · exact S47.frac_sub hfw ((List.take_prefix _ x).trans hxw).isInfix
    · omega

end Words

end BurnsideOdd.CLPROT
