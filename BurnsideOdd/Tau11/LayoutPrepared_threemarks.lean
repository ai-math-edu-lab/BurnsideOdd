import BurnsideOdd.Tau11.LayoutPrepared_strong2
import BurnsideOdd.Tau11.LayoutPrepared_count7mw

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d S47h Sp12D Sp12E AssemblyGeometry

section
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

set_option maxHeartbeats 1600000 in
theorem threeMarks_of (odd : n % 2 = 1) (floor : 413 ≤ n) {w : AssemblyGeometry.Window s}
    {g : AssemblyGeometry.ProductCuts w} (tight : Tight s.val w.V) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) : ThreeMarks w g W₁ W₂ W₃ W₄ := by
  intro hM h2 w1 w3 w4 sat
  by_contra none
  let d := pwin w g tight
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have wpos : 0 < w.mark.length := by
    have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have len := pat.t_le
    have pos := (ax.root_primitive _ pat.root).length_pos
    change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
    omega
  have hMl : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := slot_mid slot
  have noThree : ∀ j, j + 2 ≤ 11 - 2 →
      mPos g.s₀ g.pp g.qq g.sL g.left.length ≤ w.q + w.kr % w.V.length + j * w.V.length →
      w.q + w.kr % w.V.length + (j+2) * w.V.length + w.mark.length ≤
        mPos g.s₀ g.pp g.qq g.sL (g.left.length + W₁.length + W₂.length + W₃.length + W₄.length) →
      False := by
    intro j hj lo hi
    apply none
    have yl : d.Y.length = w.V.length := List.length_rotate ..
    have len2 := length_pat d.Y d.w 2
    rw [yl] at len2
    have dw : d.w.length = w.mark.length := rfl
    have ds : d.start j = w.q + w.kr % w.V.length + j*w.V.length := rfl
    have dc : d.c = g.s₀ + g.sL.length := rfl
    have db : d.b = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
    have dev : d.ev = w.q + 11*w.V.length := rfl
    have e2 : (j+2)*w.V.length = j*w.V.length + 2*w.V.length := by ring
    have m0 := mPos_lo (s₀ := g.s₀) (pp := g.pp) (qq := g.qq) (S₀ := g.sL) (x := g.left.length)
    have pq := d.stretch.1.2.2.1
    have m4 := mPos_hi (s₀ := g.s₀) (S₀ := g.sL) pq
      (x := g.left.length + W₁.length + W₂.length + W₃.length + W₄.length)
    have dpp0 : d.pp = g.pp := rfl
    have dqq0 : d.qq = g.qq := rfl
    rw [dpp0, dqq0] at m4 pq
    have hk := Nat.mul_le_mul_right w.V.length hj
    have hmod := Nat.mod_lt w.kr vp
    have wv : w.mark.length ≤ w.V.length := by
      have := (d.patData floor).w_le; rw [yl] at this; exact this
    have fits : d.start j + (Pat d.Y d.w 2).length ≤ d.ev := by
      rw [ds, dev, len2, dw]; omega
    have sp := d.pat_spell floor fits
    have lo' : d.c ≤ d.start j := by rw [dc, ds]; simp only [mPos] at m0 lo; omega
    have hi' : d.start j + (Pat d.Y d.w 2).length ≤ d.b := by
      rw [ds, len2, dw, db]; simp only [mPos] at hi m4; omega
    have al := (d.align lo' hi').symm.trans sp
    have hX : g.X = g.left ++ g.middle ++ g.right := d.fw.2.2.2.2.2.1.1
    have seg_mid : seg g.X g.left.length (g.left.length + g.middle.length) = g.middle :=
      GapMid.seg_eq hX
    have dpp : d.pp = g.pp := rfl
    have dX : d.X = g.X := rfl
    rw [dpp, dX, dc, ds] at al
    change GapMid.Pat d.Y d.w 2 <:+: g.middle
    rw [← al, ← seg_mid]
    apply seg_sub
    · rw [len2, dw] at *; simp only [mPos] at lo hi m4; omega
    · rw [len2, dw, hMl]; simp only [mPos] at lo hi m4; omega
  obtain ⟨I0, I3, I6, t1, t2, t3, t4, t5, t6, cnt, kI3, k1, k2, k3, k4, k5, k6, kernel, k8, kBase, kMid,
      k11, k12, eL, eR, two, hbs, hpq⟩ :=
    prep_count7m s.val (by norm_num) odd (by omega) (by omega) s.property.1 slot.1 noThree
  have hL := inside_clamp_le (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 11 - 2) (N' := 10) (q := w.q) (e := w.q + 11*w.V.length)
    (c := g.s₀ + g.sL.length) (l := mPos g.s₀ g.pp g.qq g.sL g.left.length) (by norm_num) wpos
  obtain ⟨xM, hxM, iM⟩ : ∃ x, x ≤ 1 ∧ (x = 1 ↔ MMidR w g W₁ W₂ W₃ W₄) := by
    classical exact ⟨if MMidR w g W₁ W₂ W₃ W₄ then 1 else 0, ind.1, ind.2⟩
  obtain ⟨hR, hRx⟩ := inside_clamp_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length)
    (c := mPos g.s₀ g.pp g.qq g.sL
      (g.left.length + W₁.length + W₂.length + W₃.length + W₄.length))
    (l := g.s₀ + g.sL.length + (g.qq - g.pp)) wpos hxM (fun h => iM.mp h)
  change _ ≤ cntR w g W₁ W₂ W₃ W₄ - xM at hR
  change xM ≤ cntR w g W₁ W₂ W₃ W₄ at hRx
  have key : 10 ≤ I0 + (cntL w g + (cntR w g W₁ W₂ W₃ W₄ - xM)) + I3 + I6 +
      (t1 + t2 + t3 + t4 + t5 + t6) :=
    le_trans cnt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add hL hR) I0) I3) I6) _)
  clear hL hR cnt
  obtain ⟨xF, yF, eF, hxF, hyF, iF, jF⟩ : ∃ x y, natFlanks w g = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧
      (x = 1 ↔ w.q < g.s₀) ∧ (y = 1 ↔ g.s₃ < w.q + 11*w.V.length) := pair
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClips w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ g.raw < w.q ∧ w.q < c0 g) ∧
      (y = 1 ↔ c4 g W₁ W₂ W₃ W₄ < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natCharge w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g ∧ LE w ∧ 0 < cntL w g) ∧
      (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄ ∧ REx w g W₁ W₂ W₃ W₄ ∧ 0 < cntR w g W₁ W₂ W₃ W₄) := pair
  have eM : natMarks w g W₁ W₂ W₃ W₄ =
      cntL w g + cntR w g W₁ W₂ W₃ W₄ - natCharge w g W₁ W₂ W₃ W₄ := rfl
  have kL : xK = 1 → (g.raw < w.q ∧ w.q < c0 g) ∧ 0 < cntL w g := fun h => by
    obtain ⟨c, -, p⟩ := iK.mp h; exact ⟨c, p⟩
  have kR : yK = 1 → (c4 g W₁ W₂ W₃ W₄ < w.q + 11*w.V.length ∧
      w.q + 11*w.V.length < g.rawEnd) ∧ 0 < cntR w g W₁ W₂ W₃ W₄ := fun h => by
    obtain ⟨c, -, p⟩ := jK.mp h; exact ⟨c, p⟩
  have x1 : xK = 1 → yK = 1 → xM = 1 := fun h h' => iM.mpr
    (((jK.mp h').2.1).resolve_left (fun r => two (iK.mp h).2.1 r))
  have x2 : 1 ≤ I0 → yK = 1 → xM = 1 := fun h h' => iM.mpr
    (((jK.mp h').2.1).resolve_left (fun r => two (eL h) r))
  have x3 : ¬ (xK = 1 ∧ 1 ≤ I6) := fun h => two (iK.mp h.1).2.1 (eR h.2)
  have x4 : ¬ (1 ≤ I0 ∧ 1 ≤ I6) := fun h => two (eL h.1) (eR h.2)
  clear iK jK eL eR two iM
  obtain ⟨two2, fe, s2, j1, m2⟩ := sat
  have qdef : w.q = q0 s.val (s.val.dec (k+1+1)) w.left w.side w.right w.L := rfl
  simp only [c0, c4, cutAt, ProductCuts.raw, ProductCuts.rawEnd] at iC jC kL kR
  rw [← qdef] at kBase kMid k11 k12
  have r1 : t1 ≤ xF := by have := kBase; clear * - this iF k3 hxF; by_cases h : w.q < g.s₀ <;> simp_all <;> omega
  have r6 : t6 ≤ yF := by have := kMid; clear * - this jF k8 hyF; by_cases h : g.s₃ < w.q + 11 * w.V.length <;> simp_all <;> omega
  have r2 : t2 + xC ≤ 1 := by clear * - k11 iC k4 hxC; by_cases h : xC = 1 <;> simp_all <;> omega
  have r5 : t5 + yC ≤ 1 := by clear * - k12 jC kernel hyC hbs; by_cases h : yC = 1 <;> simp_all <;> omega
  have i0 : 1 ≤ I0 → xF = 1 := fun h => by
    have := kBase; by_contra hh; have : ¬ w.q < g.s₀ := fun l => hh (iF.mpr l); have := (kBase this).1; omega
  have i6 : 1 ≤ I6 → yF = 1 := fun h => by
    by_contra hh; have : ¬ g.s₃ < w.q + 11 * w.V.length := fun l => hh (jF.mpr l); have := (kMid this).1; omega
  have ch1 : I0 + I6 + xK + yK ≤ 1 + xM := by
    have a1 : ¬ (1 ≤ I0 ∧ xK = 1) := fun ⟨h, h'⟩ => by
      have := iF.mp (i0 h); have := (kL h').1; omega
    have a2 : ¬ (1 ≤ I6 ∧ yK = 1) := fun ⟨h, h'⟩ => by
      have := jF.mp (i6 h); have := (kR h').1; omega
    clear * - a1 a2 x1 x2 x3 x4 hxK hyK hxM k1 k2
    by_cases p1 : 1 ≤ I0 <;> by_cases p2 : 1 ≤ I6 <;> by_cases p3 : xK = 1 <;> by_cases p4 : yK = 1 <;>
      simp_all <;> omega
  have chM : xK + yK ≤ cntL w g + cntR w g W₁ W₂ W₃ W₄ := by
    by_cases p3 : xK = 1 <;> by_cases p4 : yK = 1
    · have := (kL p3).2; have := (kR p4).2; omega
    · have := (kL p3).2; omega
    · have := (kR p4).2; omega
    · omega
  have ends : xF + yF + xC + yC = 2 := by rw [eF, eC] at fe; omega
  have mm : cntL w g + cntR w g W₁ W₂ W₃ W₄ - (xK + yK) = 2 * (xC + yC) := by
    rw [eM, eK, eC] at m2; exact m2
  clear * - key ch1 chM ends mm r1 r6 r2 r5 kI3 k5 k6 hRx hxM hxK hyK hxF hyF hxC hyC
  omega

end

section
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem satType3''_of_marks (floor : 413 ≤ n) {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w}
    {P wd S a v W₁ W₂ W₃ W₄ : Wd m} (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (marks : ThreeMarks w g W₁ W₂ W₃ W₄) : SatType3 (strongSat'' m n) w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro p D₂ D₃ t E₁ E₂ hp hM h2 hr h4 suf fr len tri hD ne tri' w3 sat
  obtain ⟨A₀, B₀, x, t₀, y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  obtain ⟨-,-,-,-,-,-,-,hZ,tg,-,-,-,-,-,-,-,hw,-,hlow,-⟩ := seam
  have big : 11 * a.length ≤ wd.length := by
    have hwl : x.length + y.length ≤ wd.length := by rw [hw]; simp only [List.length_append]; omega
    by_contra hb
    push Not at hb
    have c1 : (wd.length : ℚ) < 11 * a.length := by exact_mod_cast hb
    have c2 : ((x.length + y.length : ℕ) : ℚ) ≤ wd.length := by exact_mod_cast hwl
    have hnq : (413 : ℚ) ≤ n := by exact_mod_cast floor
    have ha : (0 : ℚ) ≤ a.length := by positivity
    push_cast at hlow c2
    nlinarith
  right
  refine ⟨Y, P, wd, S, a, v, p, W₁, W₃, W₄ ++ S, W₄, tg, big, ⟨?_, hp, ne, ⟨D₂, D₃, t, tri, hD⟩,
    ⟨E₁, E₂, tri'⟩, ⟨W₄, suf, ⟨[], rfl⟩⟩⟩, rfl, hM, marks hM h2 ne w3 h4 sat⟩
  have hB := tg.hB
  rw [hZ, hM, hr] at hB
  show (ctxR s.val).can (P ++ v ++ S) = _
  rw [← hB]
  simp only [List.append_assoc]

end

end BurnsideOdd.CLPREP
