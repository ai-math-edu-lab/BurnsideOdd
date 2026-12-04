import BurnsideOdd.Sp12AZOnC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U Sp12C Sp12D
  Sp12E Sp12P Sp12W Sp12AG

theorem oneL4_arith {m : ℕ} {q e s₀ sl pp qq w1 w2 w3 : ℕ} {L₀ : Wd m} (pq : pp ≤ qq)
    (vl : clamp q e (s₀ + sl) < clamp q e (s₀ + (sl + (WinLow.cut1 L₀ pp qq - pp))))
    (m1 : clamp q e (s₀ + (sl + (WinLow.cut1 L₀ pp qq - pp))) <
      clamp q e (s₀ + sl + (max pp (min (L₀.length + w1) qq) - pp)))
    (m2 : clamp q e (s₀ + sl + (max pp (min (L₀.length + w1 + w2) qq) - pp)) <
      clamp q e (s₀ + sl + (max pp (min (L₀.length + w1 + w2 + w3) qq) - pp))) :
    pp + (max q (s₀ + sl) - (s₀ + sl)) < L₀.length ∧ L₀.length < qq ∧
      L₀.length + w1 + w2 ≤ pp + (min e (s₀ + sl + (qq - pp)) - (s₀ + sl)) := by
  have e1 : WinLow.cut1 L₀ pp qq = max pp (min L₀.length qq) := rfl
  rw [e1] at vl m1
  generalize hc : s₀ + sl = c at *
  have k1b := mp_le (a := L₀.length) pq
  obtain ⟨M1lo, M1hi⟩ := mp_le (a := L₀.length + w1) pq
  obtain ⟨M2lo, M2hi⟩ := mp_le (a := L₀.length + w1 + w2) pq
  obtain ⟨M3lo, M3hi⟩ := mp_le (a := L₀.length + w1 + w2 + w3) pq
  obtain ⟨a1, a2, a3⟩ := clamp_lt' vl
  obtain ⟨b1, b2, b3⟩ := clamp_lt' m1
  obtain ⟨c1, c2, c3⟩ := clamp_lt' m2
  have pk : pp < max pp (min L₀.length qq) := by omega
  obtain ⟨pl, hk⟩ := mp_gt pk
  have m23 : max pp (min (L₀.length + w1 + w2) qq) < qq := by omega
  obtain ⟨l2q, hm2⟩ := mp_lt pq m23
  have mono := mp_mono (pp := pp) (qq := qq) (show L₀.length ≤ L₀.length + w1 by omega)
  generalize max pp (min L₀.length qq) = k1 at *
  generalize max pp (min (L₀.length + w1) qq) = M1 at *
  generalize max pp (min (L₀.length + w1 + w2) qq) = M2 at *
  generalize max pp (min (L₀.length + w1 + w2 + w3) qq) = M3 at *
  omega

section Window

variable {m n r : ℕ}

theorem leftReadA_w4 (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (vl : VisL d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.s₀ d.pp d.qq d.S₀)
    (mf : MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄ d.s₀ d.pp d.qq d.S₀)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄)
    (h4 : W₄ = []) : LeftReadA d ∧ d.l₀.length < d.qq := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  have slot' := slot
  obtain ⟨-, -, -, ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩, sl⟩ := slot'
  obtain ⟨hMW, sW₁, sW₃, -, -⟩ := sl
  have hM : d.mid.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMW]; simp only [List.length_append]
  have h4l : W₄.length = 0 := by rw [h4]; rfl
  have hX : d.X = d.l₀ ++ d.mid ++ d.r₀ := d.fw.2.2.2.2.2.1.1
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have pq := d.stretch.1.2.2.1
  have qX := d.stretch.1.2.2.2.1
  obtain ⟨m1, m2, -⟩ := mf
  obtain ⟨nlz, lq, sfar⟩ := oneL4_arith (w1 := W₁.length) (w2 := W₂.length) (w3 := W₃.length)
    pq vl m1 m2
  change d.near < d.l₀.length at nlz
  change _ ≤ d.far at sfar
  have live : d.near < d.far := by omega
  have s1 : S47.Short (ctxR d.T) 14 (seg d.X d.l₀.length (d.l₀.length + W₁.length + W₂.length)) :=
    (d.raw_short hn live).infix (S71d.seg_sub _ nlz.le sfar)
  have e3 : seg d.X (d.l₀.length + W₁.length + W₂.length)
      (d.l₀.length + W₁.length + W₂.length + W₃.length) = W₃ := by
    have := GapMid.seg_eq (C := d.X) (U := d.l₀ ++ W₁ ++ W₂) (M := W₃) (W := W₄ ++ d.r₀)
      (by rw [hX, hMW]; simp only [List.append_assoc])
    simpa only [List.length_append, Nat.add_assoc] using this
  have s2 : S47.Short (ctxR d.T) 12 (seg d.X (d.l₀.length + W₁.length + W₂.length)
      (d.l₀.length + d.mid.length)) := by
    rw [show d.l₀.length + d.mid.length = d.l₀.length + W₁.length + W₂.length + W₃.length by omega, e3]
    exact FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl sW₃
  have sM := mid_short2 (T := d.T) hX (s := d.l₀.length + W₁.length + W₂.length) (by omega) (by omega) s1 s2
  have ha : a ∈ (ctxR d.T).Root := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ha, -⟩ := seam; exact ha
  have hal := (ax.root_primitive a ha).length_pos
  have hv : ∀ v' b, v' <:+: d.mid → b ∈ (ctxR d.T).Root → FracPower b v' → b.length = a.length →
      v'.length < 39 * a.length := by
    intro v' b hv' hb fb hbl
    have := sM b hb v' hv' fb
    omega
  obtain ⟨lgx, -⟩ := seamUpper_of hn seam hv
  exact ⟨leftReadA_of_shape hn seam lgx sh, lq⟩

end Window

end BurnsideOdd.Sp12AZ
