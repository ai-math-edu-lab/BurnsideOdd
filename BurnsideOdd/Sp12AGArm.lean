import BurnsideOdd.Sp12AGData
import BurnsideOdd.Sp12EH
import BurnsideOdd.Sp12WFinal2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AG

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P
  Sp12W

variable {m n r : ℕ}

theorem clamp_lt' {q e x y : ℕ} (h : clamp q e x < clamp q e y) : q < y ∧ x < e ∧ x < y := by
  unfold clamp at h; omega

theorem clamp_nlt' {q e x y : ℕ} (h : ¬ clamp q e x < clamp q e y) (xy : x ≤ y) (ye : y ≤ e)
    (qy : q < y) : y ≤ x := by
  unfold clamp at h; omega

theorem mp_le {pp qq a : ℕ} (pq : pp ≤ qq) : pp ≤ max pp (min a qq) ∧ max pp (min a qq) ≤ qq := by
  omega

theorem mp_lt {pp qq a : ℕ} (pq : pp ≤ qq) (h : max pp (min a qq) < qq) : a < qq ∧ max pp (min a qq) = max pp a := by
  omega

theorem mp_gt {pp qq a : ℕ} (h : pp < max pp (min a qq)) : pp < a ∧ max pp (min a qq) = min a qq := by
  omega

theorem mp_mono {pp qq a b : ℕ} (h : a ≤ b) : max pp (min a qq) ≤ max pp (min b qq) := by
  omega

theorem oneL_arith {q e s₀ sl pp qq w1 w2 w3 w4 : ℕ} {L₀ M : Wd m} (pq : pp ≤ qq)
    (hM : M.length = w1 + w2 + w3 + w4)
    (vl : clamp q e (s₀ + sl) < clamp q e (s₀ + (sl + (WinLow.cut1 L₀ pp qq - pp))))
    (nvr : ¬ clamp q e (s₀ + sl + (WinLow.cut2 L₀ M pp qq - pp)) < clamp q e (s₀ + sl + (qq - pp)))
    (m1 : clamp q e (s₀ + (sl + (WinLow.cut1 L₀ pp qq - pp))) <
      clamp q e (s₀ + sl + (max pp (min (L₀.length + w1) qq) - pp)))
    (m2 : clamp q e (s₀ + sl + (max pp (min (L₀.length + w1 + w2) qq) - pp)) <
      clamp q e (s₀ + sl + (max pp (min (L₀.length + w1 + w2 + w3) qq) - pp)))
    (m3 : clamp q e (s₀ + sl + (max pp (min (L₀.length + w1) qq) - pp)) <
        clamp q e (s₀ + sl + (max pp (min (L₀.length + w1 + w2) qq) - pp)) ∨
      clamp q e (s₀ + sl + (max pp (min (L₀.length + w1 + w2 + w3) qq) - pp)) <
        clamp q e (s₀ + sl + (WinLow.cut2 L₀ M pp qq - pp)))
    (anch : s₀ + sl + (qq - pp) ≤ e) :
    pp + (max q (s₀ + sl) - (s₀ + sl)) < L₀.length ∧ L₀.length < qq ∧
      L₀.length + w1 + w2 < qq ∧ qq ≤ L₀.length + M.length ∧
      (0 < w2 ∨ L₀.length + w1 + w2 + w3 < qq) := by
  have e1 : WinLow.cut1 L₀ pp qq = max pp (min L₀.length qq) := rfl
  have e2 : WinLow.cut2 L₀ M pp qq = max (max pp (min L₀.length qq)) (min (L₀.length + M.length) qq) := rfl
  rw [e2] at nvr m3
  rw [e1] at vl m1
  generalize hk1 : max pp (min L₀.length qq) = k1 at vl m1 nvr m3
  generalize hc : s₀ + sl = c at *
  have k1b := mp_le (a := L₀.length) pq
  rw [hk1] at k1b
  obtain ⟨M1lo, M1hi⟩ := mp_le (a := L₀.length + w1) pq
  obtain ⟨M2lo, M2hi⟩ := mp_le (a := L₀.length + w1 + w2) pq
  obtain ⟨M3lo, M3hi⟩ := mp_le (a := L₀.length + w1 + w2 + w3) pq
  generalize hM1 : max pp (min (L₀.length + w1) qq) = M1 at m1 m3 M1lo M1hi
  generalize hM2 : max pp (min (L₀.length + w1 + w2) qq) = M2 at m2 m3 M2lo M2hi
  generalize hM3 : max pp (min (L₀.length + w1 + w2 + w3) qq) = M3 at m2 m3 M3lo M3hi
  obtain ⟨a1, a2, a3⟩ := clamp_lt' vl
  obtain ⟨b1, b2, b3⟩ := clamp_lt' m1
  obtain ⟨c1, c2, c3⟩ := clamp_lt' m2
  have pk : pp < k1 := by omega
  obtain ⟨-, hk⟩ := mp_gt (a := L₀.length) (qq := qq) (by rw [hk1]; exact pk)
  rw [hk1] at hk
  have kq : k1 < qq := by omega
  have lq : L₀.length < qq := by omega
  have kl : k1 = L₀.length := by omega
  have a2q : L₀.length + w1 + w2 < qq := by
    have := (mp_lt (a := L₀.length + w1 + w2) pq (by rw [hM2]; omega)).1
    exact this
  generalize hk2 : max k1 (min (L₀.length + M.length) qq) = k2 at nvr m3
  have k2q : k2 ≤ qq := by omega
  have bk := clamp_nlt' nvr (by omega) (by omega) (by omega)
  have k2e : k2 = qq := by omega
  have qe : qq ≤ L₀.length + M.length := by omega
  refine ⟨by omega, lq, a2q, qe, ?_⟩
  rcases m3 with h | h
  · obtain ⟨-, -, h3⟩ := clamp_lt' h
    left
    by_contra h0
    have : M2 ≤ M1 := by rw [← hM1, ← hM2]; exact mp_mono (by omega)
    omega
  · obtain ⟨-, -, h3⟩ := clamp_lt' h
    right
    exact (mp_lt (a := L₀.length + w1 + w2 + w3) pq (by rw [hM3]; omega)).1

theorem oneR_arith {q e s₀ sl pp qq w1 : ℕ} {L₀ M : Wd m} (pq : pp ≤ qq)
    (hw : w1 ≤ M.length)
    (nvl : ¬ clamp q e (s₀ + sl) < clamp q e (s₀ + (sl + (WinLow.cut1 L₀ pp qq - pp))))
    (vr : clamp q e (s₀ + sl + (WinLow.cut2 L₀ M pp qq - pp)) < clamp q e (s₀ + sl + (qq - pp)))
    (m1 : clamp q e (s₀ + (sl + (WinLow.cut1 L₀ pp qq - pp))) <
      clamp q e (s₀ + sl + (max pp (min (L₀.length + w1) qq) - pp)))
    (anch : q ≤ s₀ + sl) :
    pp + (max q (s₀ + sl) - (s₀ + sl)) = pp ∧ L₀.length ≤ pp ∧ pp < L₀.length + w1 ∧
      L₀.length + M.length < qq ∧
      L₀.length + M.length ≤ pp + (min e (s₀ + sl + (qq - pp)) - (s₀ + sl)) := by
  have e1 : WinLow.cut1 L₀ pp qq = max pp (min L₀.length qq) := rfl
  have e2 : WinLow.cut2 L₀ M pp qq = max (max pp (min L₀.length qq)) (min (L₀.length + M.length) qq) := rfl
  rw [e2] at vr
  rw [e1] at nvl m1
  generalize hk1 : max pp (min L₀.length qq) = k1 at nvl m1 vr
  generalize hc : s₀ + sl = c at *
  have k1b := mp_le (a := L₀.length) pq
  rw [hk1] at k1b
  obtain ⟨M1lo, M1hi⟩ := mp_le (a := L₀.length + w1) pq
  generalize hM1 : max pp (min (L₀.length + w1) qq) = M1 at m1 M1lo M1hi
  generalize hk2 : max k1 (min (L₀.length + M.length) qq) = k2 at vr
  have k2lo : k1 ≤ k2 := by omega
  have k2m : min (L₀.length + M.length) qq ≤ k2 := by omega
  obtain ⟨a1, a2, a3⟩ := clamp_lt' vr
  obtain ⟨b1, b2, b3⟩ := clamp_lt' m1
  have k2q : k2 < qq := by omega
  have em : L₀.length + M.length < qq := by omega
  have k1c : k1 = pp := by
    by_contra hne
    have := clamp_nlt' nvl (by omega) (by omega) (by omega)
    omega
  have lp : L₀.length ≤ pp := by
    have : min L₀.length qq ≤ pp := by omega
    omega
  have pw : pp < L₀.length + w1 := (mp_gt (a := L₀.length + w1) (qq := qq) (by rw [hM1]; omega)).1
  refine ⟨by omega, lp, pw, em, ?_⟩
  omega

namespace Win

variable (d : Sp12P.Window m n r)

theorem blk_left_farG (hn : 449 ≤ n) {P' u' S' : Wd m}
    (tr : Turned d.T (tieCR d.T) d.X P' u' S') (after : d.qq ≤ P'.length)
    (sd : SideBit d.T (seg d.X d.qq P'.length))
    (anch : d.b ≤ d.ev) (live : d.near < d.far) {K : ℕ} (K1 : d.ol+1 ≤ K) :
    ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c≤x →
      x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(d.k₁-d.pp)) →
      XBlock d.T d.X d.near d.far (d.pp+(x-d.c)+(d.ol*d.Y.length+d.Y.length)+d.w.length) := by
  intro j₀ x hj hx lo hi
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have len := length_pat d.Y d.w K
  have mK := Nat.mul_le_mul_right d.Y.length K1
  rw [Nat.add_mul] at mK
  have pq := d.stretch.1.2.2.1
  have kk := Sp12W.Win.k12 d
  have k1q : d.k₁ ≤ d.qq := by
    simp only [Sp12P.Window.k₁, WinLow.cut1]; omega
  have k1p : d.pp ≤ d.k₁ := by
    simp only [Sp12P.Window.k₁, WinLow.cut1]; omega
  change d.s₀+d.S₀.length ≤ x at lo
  have hc : d.c = d.s₀ + d.S₀.length := rfl
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have far : d.far = d.qq := by
    dsimp only [Sp12P.Window.far]; rw [min_eq_right (show d.b ≤ d.ev from anch)]
    dsimp only [Sp12P.Window.b]; omega
  apply xblock_guard d.T hn (g := P'.length) (u' := u') ⟨P', S', tr.1, rfl⟩
  · rw [far]; omega
  · omega
  · rw [far]; exact FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl sd
  · exact d.raw_short hn live

theorem blk_right_farG (hn : 449 ≤ n) {P u S : Wd m}
    (tr : Turned d.T (tieCR d.T) d.X P u S) (ge : P.length + u.length ≤ d.pp)
    (side : S47.Short (ctxR d.T) 12 (seg d.X (P.length+u.length) d.pp))
    (anch : d.q ≤ d.c) (live : d.near < d.far) {K : ℕ} (K1 : d.orr+1 ≤ K) :
    ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c+(d.k₂-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-(d.orr*d.Y.length+d.Y.length)-d.w.length) := by
  intro j₀ x hj hx lo hi
  have len := length_pat d.Y d.w K
  have mK := Nat.mul_le_mul_right d.Y.length K1
  rw [Nat.add_mul] at mK
  have near : d.near = d.pp := by
    dsimp only [Sp12P.Window.near]; rw [max_eq_right anch]; omega
  apply xblockL_guard d.T hn (g := P.length) (u' := u) ⟨P,S,tr.1,rfl⟩
  · omega
  · omega
  · rw [near]; exact side
  · exact d.raw_short hn live

end Win

end BurnsideOdd.Sp12AG
