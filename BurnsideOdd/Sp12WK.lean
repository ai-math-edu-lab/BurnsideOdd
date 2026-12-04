import BurnsideOdd.Sp12WFinal
import BurnsideOdd.LemF12C
import BurnsideOdd.TieBreak3

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12W

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P

section Words

variable {α : Type*} {C : RankCtx α}

theorem frac_self (w : List α) : FracPower w w := ⟨1, by simp⟩

theorem line_split (hC : C.Axioms) (tau : C.τ = 12) {c b u : List α} (hc : c ∈ C.Root)
    (hb : b ∈ C.Root) (fc : FracPower c u) (fb : FracPower b u) :
    (∃ k, b = c.rotate k) ∨
      (u.length + 1 < c.length + b.length ∧ (12 * c.length ≤ u.length → b.length < 12 * c.length)) := by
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
    have sub : GapMid.pw c' 12 <:+: u := by
      apply S71b.infix_of_getElem (o:=0)
      · simp only [Nat.zero_add, length_pw, cl]; exact h12
      · intro i hi
        simp only [Nat.zero_add]
        have hi' : i < 12 * c'.length := by simpa only [length_pw] using hi
        rw [hr i (by rw [cl] at hi'; omega), S71.getElem?_pow hi']
        exact BurnsideOdd.pw_rotate cpos r i
    have := length_lt_of_cor_4_6 (τ := 12) (a := c') (B := b)
      (fun k h => by
        have := hC.cor_4_6 c' (hC.root_rotate c hc r) _ (hC.root_rotate b hb k)
        rw [tau] at this; exact this h)
      (S71.fracPower_infix fb sub)
    rwa [cl] at this

theorem k0_trick (hC : C.Axioms) (hred : ∀ b ∈ C.Root, L515.PwRed C.inv b) {c a p₁ p₃ : List α}
    (hc : c ∈ C.Root) (ha : a ∈ C.Root) (l1 : p₁.length = a.length) (l3 : p₃.length = a.length)
    (f1c : FracPower c p₁) (f1a : FracPower (winv C.inv a) p₁)
    (f3c : FracPower c p₃) (f3a : FracPower a p₃) (dle : c.length ≤ a.length) : False := by
  have cpos := (hC.root_primitive c hc).length_pos
  have apos := (hC.root_primitive a ha).length_pos
  have hail : (winv C.inv a).length = a.length := winv_length _ _
  have r1 : winv C.inv a ~r p₁ :=
    FinWide.rot_of_same (by omega) (by omega) f1a (frac_self p₁) (by omega)
  have r3 : a ~r p₃ := FinWide.rot_of_same apos (by omega) f3a (frac_self p₃) (by omega)
  have r1' : a ~r winv C.inv p₁ := by
    have := FinWide.winv_rot C.inv r1
    rwa [winv_winv hC.inv_inv] at this
  obtain ⟨k, hk⟩ := (r3.symm.trans r1').symm
  rw [List.rotate_eq_drop_append_take_mod] at hk
  set q := winv C.inv p₁ with hq
  set m := k % q.length
  have fqc : FracPower (winv C.inv c) q := fracPower_winv C.inv f1c
  have hA := LemF12C.opp_half hC.inv_inv hC.inv_ne cpos (hred c hc)
    (S47.frac_sub f3c (by rw [←hk]; exact (List.prefix_append _ _).isInfix))
    (S47.frac_sub fqc (List.drop_suffix m q).isInfix)
  have hB := LemF12C.opp_half hC.inv_inv hC.inv_ne cpos (hred c hc)
    (S47.frac_sub f3c (by rw [←hk]; exact (List.suffix_append _ _).isInfix))
    (S47.frac_sub fqc (List.take_prefix m q).isInfix)
  have ql : q.length = a.length := by rw [hq, winv_length]; omega
  have mlt : m < q.length := Nat.mod_lt _ (by omega)
  have tot : (q.drop m).length + (q.take m).length = a.length := by
    simp only [List.length_drop, List.length_take]; omega
  omega

theorem noread_K (hC : C.Axioms) (tau : C.τ = 12) (hred : ∀ b ∈ C.Root, L515.PwRed C.inv b)
    {U K₁ D₁ x rest w S a : List α}
    (sD : S47.Short C 12 D₁) (hmax : C.MaxOcc (U ++ (K₁ ++ D₁)) w S) (ha : a ∈ C.Root)
    (hfw : FracPower a w) (hxw : x <+: w) (long : 13 * a.length ≤ x.length)
    (hK : FracPower (winv C.inv a) K₁) (hKl : K₁.length < 24 * a.length) :
    ¬ ReadsInto C U (K₁ ++ (D₁ ++ (x ++ rest))) := by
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
  have hD : K₁.length < j → min (j - K₁.length) D₁.length < 12 * c.length := by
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
      j - (K₁.length + D₁.length) < 13 * min a.length c.length ∧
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
  have dshort : K₁.length + D₁.length < j → D₁.length < 12 * c.length := fun h => by
    have := hD (by omega); rwa [min_eq_right (by omega)] at this
  rcases line_split hC tau hc hai u1c u1a with ⟨k, hk⟩ | ⟨lt1, ce⟩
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
      by_cases b12 : 12 * c.length ≤ j
      · have := ce b12; omega
      · omega
    rw [min_eq_right (by omega : K₁.length ≤ j)] at lt1 ce
    by_cases c2 : j ≤ K₁.length + D₁.length
    · have := hD (by omega); rw [min_eq_left (by omega)] at this
      by_cases b12 : 12 * c.length ≤ K₁.length
      · have := ce b12; omega
      · omega
    obtain ⟨xUpper, xle, fx⟩ := hX (by omega)
    have dD := dshort (by omega)
    have m2 := Nat.min_le_right a.length c.length
    by_cases b12 : 12 * c.length ≤ K₁.length
    · have a12 := ce b12
      by_cases xa : j - (K₁.length + D₁.length) < a.length
      · omega
      · exfalso
        refine k0_trick hC hred hc ha (p₁ := K₁.take a.length) (p₃ := x.take a.length)
          (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) ?_ ?_ ?_ ?_ (by omega)
        · exact S47.frac_sub u1c (List.take_prefix_take_left (by omega)).isInfix
        · exact S47.frac_sub hK (List.take_prefix _ _).isInfix
        · exact S47.frac_sub fx (List.take_prefix_take_left (by omega)).isInfix
        · exact S47.frac_sub hfw ((List.take_prefix _ x).trans hxw).isInfix
    · omega

end Words

section Window

variable {m n r : ℕ}

def LeftRead (d : Sp12P.Window m n r) : Prop :=
  ∃ A₀ D tail, A₀ ∈ (rankData d.T (tieCR d.T) d.dec).Can ∧ A₀ = d.l₀ ++ D ++ tail ∧
    S47.Short (ctxR d.T) 12 D ∧ ¬ ReadsInto (ctxR d.T) (d.l₀ ++ D) tail

theorem leftRead_of_24 {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q p : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (loss : P = d.l₀ ++ p) (sp : S47.Short (ctxR d.T) 24 p) : LeftRead d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨lgx, -⟩ := Sp12Q.seam_longUpper d hn seam vis
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = d.l₀ ++ [] ++ (p ++ x ++ (t ++ restA)) := by
    rw [← hrestA, eA, loss]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [loss] at hmax
  have nr := Sp12Q.noread_pre ax rfl (rest := t ++ restA) sp ⟨Q ++ y, by rw [hw, List.append_assoc]⟩
    hmax ha hfw lgx
  rw [← List.append_nil d.l₀] at nr
  exact ⟨A₀, [], _, cA, hA₀, S47.short_nil ax (by decide), nr⟩

theorem leftRead_of_K {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q E₁ K₁ D₁ : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (loss : P = d.l₀ ++ E₁ ++ K₁ ++ D₁) (sE : S47.Short (ctxR d.T) 12 E₁)
    (sD : S47.Short (ctxR d.T) 12 D₁) (hK : FracPower (winv (ctxR d.T).inv a) K₁)
    (hKl : K₁.length < 24 * a.length) : LeftRead d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have hred : ∀ b ∈ (ctxR d.T).Root, L515.PwRed (ctxR d.T).inv b :=
    fun b hb => L515.PwRed.of_cycRed (RankR.ctxR_root_red d.T (by omega) (by omega) hb)
  obtain ⟨lgx, -⟩ := Sp12Q.seam_longUpper d hn seam vis
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = d.l₀ ++ E₁ ++ (K₁ ++ (D₁ ++ (x ++ (t ++ restA)))) := by
    rw [← hrestA, eA, loss]; simp only [List.append_assoc]
  have hmax' : (ctxR d.T).MaxOcc ((d.l₀ ++ E₁) ++ (K₁ ++ D₁)) w S := by
    rw [loss] at hmax; simpa only [List.append_assoc] using hmax
  have nr := noread_K ax rfl hred (rest := t ++ restA) sD hmax' ha hfw
    ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ lgx hK hKl
  exact ⟨A₀, E₁, _, cA, hA₀, sE, nr⟩

theorem leftRead_of_shape {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) : LeftRead d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have side (p : Wd m) (D₂ D₃ : Wd m) (tri : (ctxR d.T).Tri p D₂ D₃) : S47.Short (ctxR d.T) 12 p :=
    FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
      (Or.inr ⟨p, ⟨p, D₂, D₃, tri, Or.inl rfl⟩, List.infix_refl _⟩)
  have hfw : FracPower a w := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hfw, -⟩ := seam; exact hfw
  rcases left24_or_K ax sh with ⟨p, hP, sp⟩ | -
  · exact leftRead_of_24 hn seam vis hP sp
  rcases sh with hA | hB3 | hB4
  · rcases hA with ⟨hL, -⟩ | ⟨D₁, D₂, E₁, E₂, T2, -⟩ | ⟨p, hP, hM, hW2, hR, hW4, -, -, hwl, hpt⟩
    · exact leftRead_of_24 hn seam vis (p := []) (by rw [hL, List.append_nil]) (S47.short_nil ax (by decide))
    · exact leftRead_of_24 hn seam vis T2.hL (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side D₁ D₂ W₁ T2.triD))
    · rcases hpt with ⟨D₂, D₃, t', E₁, E₂, triD, -, -, -⟩ |
        ⟨hQ1, e', D₁, D₂, D₃, E₁, E₂, triD, triE, hpe, he' | ⟨K, s, hK, hs, hsS, hsl, -⟩⟩
      · exact leftRead_of_24 hn seam vis hP (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side p D₂ D₃ triD))
      · have se : S47.Short (ctxR d.T) 12 e' :=
          FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
            (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
        exact leftRead_of_24 hn seam vis hP (by rw [hpe]; exact se.append (side D₁ D₂ D₃ triD))
      · rcases List.append_eq_append_iff.mp hK with ⟨a', hE, -⟩ | ⟨c', he', hKc⟩
        · have se : S47.Short (ctxR d.T) 12 e' :=
            FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
              (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, ⟨[], a', by rw [hE]; simp⟩⟩)
          exact leftRead_of_24 hn seam vis hP (by rw [hpe]; exact se.append (side D₁ D₂ D₃ triD))
        · have e3 : s ++ S = (winv (ctxR d.T).inv K ++ E₂ ++ W₄) ++ S := by
            rw [hsS, hR]; simp only [List.append_assoc]
          have hs' := List.append_cancel_right e3
          have Kw : winv (ctxR d.T).inv K <:+: w :=
            (show winv (ctxR d.T).inv K <+: s from ⟨E₂ ++ W₄, by rw [hs']; simp only [List.append_assoc]⟩).isInfix.trans
              hs.isInfix
          have fK : FracPower (winv (ctxR d.T).inv a) K := by
            have := fracPower_winv (ctxR d.T).inv (S47.frac_sub hfw Kw)
            rwa [winv_winv ax.inv_inv] at this
          have fK₁ : FracPower (winv (ctxR d.T).inv a) c' :=
            S47.frac_sub fK (by rw [hKc]; exact (List.prefix_append _ _).isInfix)
          have lK : c'.length ≤ s.length := by
            have l1 := congrArg List.length hs'
            have l2 := congrArg List.length hKc
            simp only [List.length_append, winv_length] at l1 l2
            omega
          rw [Nat.add_mul, ctxR_τ] at hwl
          rw [ctxR_τ] at hsl
          have sE : S47.Short (ctxR d.T) 12 E₁ := side E₁ E₂ W₃ triE
          exact leftRead_of_K hn seam vis (E₁ := E₁) (K₁ := c') (D₁ := D₁)
            (by rw [hP, hpe, he']; simp only [List.append_assoc]) sE (side D₁ D₂ D₃ triD) fK₁ (by omega)
  · obtain ⟨p, D₂, D₃, t', E₁, E₂, hP, -, -, -, -, -, triD, -⟩ := hB3
    exact leftRead_of_24 hn seam vis hP (Sp12Q.short_mono (by change 12 ≤ 24; norm_num) (side p D₂ D₃ triD))
  · obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP, -, -, -, -, -, -, triD, triE, hp, he'⟩ := hB4
    have se : S47.Short (ctxR d.T) 12 e' :=
      FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
    exact leftRead_of_24 hn seam vis hP (by rw [hp]; exact se.append (side D₁ D₂ D₃ triD))

theorem protect_leftR_two {d : Sp12P.Window m n r} (odd : n % 2 = 1) (hn : 449 ≤ n)
    (lr : LeftRead d) (two : 1 < d.nr) : d.nl ≤ d.ol + 1 := by
  obtain ⟨A₀, D, tail, cA, eq, sD, nr⟩ := lr
  exact d.left_test odd hn cA eq le_rfl (Or.inr ⟨two, sD, nr⟩)

theorem protect_leftR_one {d : Sp12P.Window m n r} (odd : n % 2 = 1) (hn : 449 ≤ n)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (lr : LeftRead d) (one : 0 < d.nr) : d.nl ≤ d.ol + 2 := by
  obtain ⟨A₀, D, tail, cA, eq, sD, nr⟩ := lr
  obtain ⟨h1, h2⟩ := Sp12Q.mid_in_raw d vis
  exact Win.left_testW d odd hn cA eq (by omega) (by omega) (Win.blk_left_one d hn one le_rfl) sD nr

theorem protect_leftR_far {d : Sp12P.Window m n r} (odd : n % 2 = 1) (hn : 449 ≤ n)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (lr : LeftRead d) (anch : d.b ≤ d.ev) : d.nl ≤ d.ol + 1 := by
  obtain ⟨A₀, D, tail, cA, eq, sD, nr⟩ := lr
  obtain ⟨h1, h2⟩ := Sp12Q.mid_in_raw d vis
  exact Win.left_testW d odd hn cA eq le_rfl (by omega) (Win.blk_left_far d hn vis anch le_rfl) sD nr

end Window

end BurnsideOdd.Sp12W
