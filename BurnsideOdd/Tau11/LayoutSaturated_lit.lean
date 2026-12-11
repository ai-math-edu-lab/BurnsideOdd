import BurnsideOdd.Tau11.LayoutSaturated_sat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLSAT2

open Classical
open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry CLPREP

section Main
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem arms_literal {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w}
    {P wd S a v W₁ W₂ W₃ W₄ : Wd m} (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (hX : g.X = P ++ v ++ S) (two0 : natArms w g W₁ W₂ W₃ W₄ = 2) :
    natArmsD w g P [] v [] [] = 2 := by
  have hXo : g.X = g.left ++ g.middle ++ g.right := slot.1.1.1.2.2.2.1.1.2.2.2.2.2.1.1
  have hMl := slot_mid slot
  obtain ⟨A₀, B₀, x, t₀, y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hLP, hRS, -⟩ := seam
  have l1 := hLP.length_le
  have l2 := hRS.length_le
  have e := congrArg List.length (hX.symm.trans hXo)
  simp only [List.length_append] at e
  have lo : c0 g ≤ c0D g P := by
    unfold c0 c0D cutAt
    exact mPos_mono (by omega)
  have hi : c4D g P [] v [] [] ≤ c4 g W₁ W₂ W₃ W₄ := by
    unfold c4 c4D cutAt
    exact mPos_mono (by simp only [List.length_nil]; omega)
  unfold natArms at two0
  unfold natArmsD
  split_ifs at two0 ⊢ <;> omega

set_option maxHeartbeats 8000000 in
theorem literal_false (odd : n % 2 = 1) (floor : 413 ≤ n) {w : AssemblyGeometry.Window s}
    {g : AssemblyGeometry.ProductCuts w} {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (hX : g.X = P ++ v ++ S)
    (hfv : ∃ b ∈ (ctxR s.val).Root, FracPower b v) (two0 : natArms w g W₁ W₂ W₃ W₄ = 2)
    (cap : natArmsD w g P [] v [] [] = 2 →
      natMarksD w g P [] v [] [] ≤ 2 * natClipsD w g P [] v [] []) : False := by
  have mk2 := cap (arms_literal slot hX two0)
  obtain ⟨b0, hb0, -⟩ := id hfv
  have ds : DSlot w g P [] v [] [] S :=
    ⟨by rw [hX]; simp only [List.append_nil], Or.inl rfl, Or.inl rfl, hfv,
      ⟨b0, hb0, ⟨0, List.nil_infix⟩⟩, Or.inr rfl⟩
  obtain ⟨q, e, t, hq, he, t0, t1, t2, t3, t4, t5, t6, t7, t8, tBase, tMid, mono, wpos, wle, zin,
      ⟨cnt, s3, s5, p0, p4, p6, pBase, eL, eR⟩, hpq, hbs, two⟩ :=
    Dec.prep_count_f s.val (by norm_num) odd (by omega) (by omega) s.property.1 g.win.1
      ds.1 ds.2.1 ds.2.2.1 ds.2.2.2.1 ds.2.2.2.2.1
  subst he
  have hq' : q = w.q := hq
  subst hq'
  have hmk : w.mark = w0 w.a₀ w.a₁ w.mm := rfl
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  generalize hZ : (fun j => w.q + w.kr % w.V.length + j * w.V.length) = Z at cnt s3 s5 p0 p4 p6 pBase eL eR
  have hZj : ∀ j, Z j = w.q + w.kr % w.V.length + j * w.V.length := fun j => by rw [← hZ]
  have hz : ∀ j, Z (j+1) = Z j + w.V.length := fun j => by
    rw [hZj, hZj]; ring
  have zin' : ∀ j, j ≤ 9 → w.q ≤ Z j ∧ Z j + (w0 w.a₀ w.a₁ w.mm).length ≤ w.q + 11 * w.V.length := fun j hj => by
    rw [hZj]; exact zin j (by omega)
  obtain ⟨P0, hP0⟩ : ∃ x, mPos g.s₀ g.pp g.qq g.sL (P).length = x := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ x, mPos g.s₀ g.pp g.qq g.sL
      ((P).length + (([] : Wd m)).length) = x := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ x, mPos g.s₀ g.pp g.qq g.sL ((P).length + (([] : Wd m)).length +
      (v).length) = x := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ x, mPos g.s₀ g.pp g.qq g.sL ((P).length + (([] : Wd m)).length +
      (v).length + (([] : Wd m)).length) = x := ⟨_, rfl⟩
  have hP4 : mPos g.s₀ g.pp g.qq g.sL ((P).length + (([] : Wd m)).length +
      (v).length + (([] : Wd m)).length + ([] : Wd m).length) = P3 := by
    rw [show ∀ x, x + ([] : Wd m).length = x from fun x => rfl, hP3]
  rw [hP0] at t3; rw [hP1] at t4; rw [hP2] at t5; rw [hP3] at t6; rw [hP4] at t7
  obtain ⟨i0, hi0⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 0) (t 1)).card = x := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 2) (t 3)).card = x := ⟨_, rfl⟩
  obtain ⟨i4, hi4⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 4) (t 5)).card = x := ⟨_, rfl⟩
  obtain ⟨i6, hi6⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 6) (t 7)).card = x := ⟨_, rfl⟩
  obtain ⟨i7, hi7⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 7) (t 8)).card = x := ⟨_, rfl⟩
  obtain ⟨iBase, hiBase⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 9) (t 10)).card = x := ⟨_, rfl⟩
  have e67 : t 6 = t 7 := by rw [t6, t7]
  have z6 : i6 = 0 := by rw [← hi6]; exact inside_empty wpos (by rw [e67])
  have hL : i2 ≤ cntLD w g (P) := by
    rw [← hi2, t2, t3, ← hP0, ← hZ]
    exact inside_clamp_le (N := 11 - 2) (N' := 10) (by norm_num) wpos
  obtain ⟨xM, -, hxM, iM⟩ := ind_of (MMidRD w g (P) (([] : Wd m))
      (v) (([] : Wd m)) [])
  obtain ⟨hR, hRx⟩ := inside_clamp_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length)
    (c := mPos g.s₀ g.pp g.qq g.sL ((P).length + (([] : Wd m)).length +
      (v).length + (([] : Wd m)).length + ([] : Wd m).length))
    (l := g.s₀ + g.sL.length + (g.qq - g.pp)) wpos hxM (fun h => iM.mp h)
  change _ ≤ cntRD w g (P) (([] : Wd m)) (v)
    (([] : Wd m)) [] - xM at hR
  change xM ≤ cntRD w g (P) (([] : Wd m)) (v)
    (([] : Wd m)) [] at hRx
  have hR' : i7 ≤ cntRD w g (P) (([] : Wd m)) (v)
      (([] : Wd m)) [] - xM := by
    rw [← hi7, t7, t8, ← hZ, ← hP4]
    exact hR
  obtain ⟨xF, yF, eF, hxF, hyF, iF, jF⟩ : ∃ x y, natFlanks w g = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧
      (x = 1 ↔ w.q < g.s₀) ∧ (y = 1 ↔ g.s₃ < w.q + 11*w.V.length) := pair
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClipsD w g (P) (([] : Wd m))
      (v) (([] : Wd m)) [] = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧
      (x = 1 ↔ g.raw < w.q ∧ w.q < c0D g (P)) ∧
      (y = 1 ↔ c4D g (P) (([] : Wd m)) (v) (([] : Wd m)) [] <
        w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natChargeD w g (P) (([] : Wd m))
      (v) (([] : Wd m)) [] = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧
      (x = 1 ↔ ClipLD w g (P) ∧ LE w ∧ 0 < cntLD w g (P)) ∧
      (y = 1 ↔ ClipRD w g (P) (([] : Wd m)) (v) (([] : Wd m)) [] ∧
        RExD w g (P) (([] : Wd m)) (v) (([] : Wd m)) [] ∧
        0 < cntRD w g (P) (([] : Wd m)) (v) (([] : Wd m)) []) := pair
  have eM : natMarksD w g (P) (([] : Wd m)) (v) (([] : Wd m)) [] =
      cntLD w g (P) + cntRD w g (P) (([] : Wd m)) (v)
        (([] : Wd m)) [] - natChargeD w g (P) (([] : Wd m)) (v)
        (([] : Wd m)) [] := rfl
  have hc0 : c0D g (P) = P0 := hP0
  have hc4 : c4D g (P) (([] : Wd m)) (v) (([] : Wd m)) [] = P3 := hP4
  have hraw : g.raw = g.s₀ + g.sL.length := rfl
  have hrawE : g.rawEnd = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  rw [hc0] at iC
  rw [hc4] at jC
  have kL : xK = 1 → (g.raw < w.q ∧ w.q < P0) ∧ 0 < cntLD w g (P) := fun h => by
    obtain ⟨c, -, pos⟩ := iK.mp h
    unfold ClipLD at c; rw [hc0] at c; exact ⟨c, pos⟩
  have kR : yK = 1 → (P3 < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd) ∧
      0 < cntRD w g (P) (([] : Wd m)) (v) (([] : Wd m)) [] :=
    fun h => by
      obtain ⟨c, -, pos⟩ := jK.mp h
      unfold ClipRD at c; rw [hc4] at c; exact ⟨c, pos⟩
  have x1 : xK = 1 → yK = 1 → xM = 1 := fun h h' => iM.mpr
    (((jK.mp h').2.1).resolve_left (fun r => two (iK.mp h).2.1 r))
  have x2 : 1 ≤ i0 → yK = 1 → xM = 1 := fun h h' => iM.mpr
    (((jK.mp h').2.1).resolve_left (fun r => two (eL (by omega)) r))
  have x3 : ¬ (xK = 1 ∧ 1 ≤ iBase) := fun h => two (iK.mp h.1).2.1 (eR (by omega))
  have x4 : ¬ (1 ≤ i0 ∧ 1 ≤ iBase) := fun h => two (eL (by omega)) (eR (by omega))
  have a1 : ¬ (1 ≤ i0 ∧ xK = 1) := fun ⟨h, h'⟩ => by
    have lt := inside_lt wpos (show 1 ≤ _ from hi0 ▸ h)
    rw [t0, t1] at lt
    have := (kL h').1
    simp only [clamp, hraw] at lt this
    omega
  have a2 : ¬ (1 ≤ iBase ∧ yK = 1) := fun ⟨h, h'⟩ => by
    have lt := inside_lt wpos (show 1 ≤ _ from hiBase ▸ h)
    rw [tBase, tMid] at lt
    have := (kR h').1
    simp only [clamp, hrawE] at lt this
    omega
  have ch1 : i0 + iBase + xK + yK ≤ 1 + xM := by
    have b0 : i0 ≤ 1 := hi0 ▸ p0
    have bBase : iBase ≤ 1 := hiBase ▸ pBase
    clear * - a1 a2 x1 x2 x3 x4 hxK hyK hxM b0 bBase
    by_cases q1 : 1 ≤ i0 <;> by_cases q2 : 1 ≤ iBase <;> by_cases q3 : xK = 1 <;> by_cases q4 : yK = 1 <;>
      simp_all <;> omega
  have chM : xK + yK ≤ cntLD w g (P) +
      cntRD w g (P) (([] : Wd m)) (v) (([] : Wd m)) [] := by
    by_cases p3 : xK = 1 <;> by_cases p4 : yK = 1
    · have := (kL p3).2; have := (kR p4).2; omega
    · have := (kL p3).2; omega
    · have := (kR p4).2; omega
    · omega
  have kC : xK ≤ xC ∧ yK ≤ yC := by
    constructor
    · by_cases p3 : xK = 1
      · have := iC.mpr (kL p3).1; omega
      · omega
    · by_cases p4 : yK = 1
      · have := jC.mpr (kR p4).1; omega
      · omega
  rw [eM, eK, eC] at mk2
  generalize hcL : cntLD w g (P) = cL at hL chM mk2
  generalize hcR : cntRD w g (P) (([] : Wd m)) (v)
    (([] : Wd m)) [] = cR at hR' hRx chM mk2
  obtain ⟨f1, ef1, bf1, if1⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 1)
  obtain ⟨f2, ef2, bf2, if2⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 2)
  obtain ⟨f3, ef3, bf3, if3⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 3)
  obtain ⟨f4, ef4, bf4, if4⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 4)
  obtain ⟨f5, ef5, bf5, if5⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 5)
  obtain ⟨f6, ef6, bf6, if6⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 6)
  obtain ⟨f7, ef7, bf7, if7⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 7)
  obtain ⟨f8, ef8, bf8, if8⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 8)
  obtain ⟨fBase, efBase, bfBase, ifBase⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 9)
  rw [ef1, ef2, ef3, ef4, ef5, ef6, ef7, ef8, efBase, hi0, hi2, hi4, hi6, hi7, hiBase] at cnt
  have z7 : f7 = 0 := by
    have : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 7 := by
      rintro ⟨j, hj, h1, h2, hf⟩
      exact hf 6 (by omega) ⟨by rw [e67]; exact h1, by rw [e67]; exact h2⟩
    by_contra h; exact this (if7.mp (by omega))
  have cl12 : f1 + xC ≤ 1 ∧ f2 + xC ≤ 1 := by
    by_cases hx : xC = 1
    · have hr := (iC.mp hx).1
      have n1 : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 1 := by
        rintro ⟨j, hj, h1, h2, -⟩
        have := zin' j (by omega)
        rw [t1] at h1; simp only [clamp, hraw] at h1 hr; omega
      have n2 : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 2 := by
        rintro ⟨j, hj, h1, h2, -⟩
        have := zin' j (by omega)
        rw [t2] at h1; simp only [clamp, hraw] at h1 hr; omega
      have : f1 ≠ 1 := fun h => n1 (if1.mp h); have : f2 ≠ 1 := fun h => n2 (if2.mp h); omega
    · omega
  have cl89 : f8 + yC ≤ 1 ∧ fBase + yC ≤ 1 := by
    by_cases hx : yC = 1
    · have hr := (jC.mp hx).2
      have n8 : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 8 := by
        rintro ⟨j, hj, h1, h2, -⟩
        have := zin' j (by omega)
        rw [t8] at h2; simp only [clamp, hrawE] at h2 hr; omega
      have nBase : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 9 := by
        rintro ⟨j, hj, h1, h2, -⟩
        have := zin' j (by omega)
        rw [tBase] at h2; simp only [clamp, hrawE] at h2 hr; omega
      have : f8 ≠ 1 := fun h => n8 (if8.mp h); have : fBase ≠ 1 := fun h => nBase (ifBase.mp h); omega
    · omega
  have b4 : i4 ≤ 1 := hi4 ▸ p4
  have e34 : t 3 = t 4 := by rw [t3, t4, ← hP0, ← hP1]; rfl
  have e56 : t 5 = t 6 := by rw [t5, t6, ← hP2, ← hP3]; rfl
  have z4 : f4 = 0 := by
    have : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 4 := by
      rintro ⟨j, hj, h1, h2, hf⟩
      exact hf 3 (by omega) ⟨by rw [e34]; exact h1, by rw [e34]; exact h2⟩
    by_contra h; exact this (if4.mp (by omega))
  have z6' : f6 = 0 := by
    have : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 6 := by
      rintro ⟨j, hj, h1, h2, hf⟩
      exact hf 5 (by omega) ⟨by rw [e56]; exact h1, by rw [e56]; exact h2⟩
    by_contra h; exact this (if6.mp (by omega))
  clear * - cnt hL hR' hRx z6 b4 ch1 chM mk2 kC bf1 bf2 bf3 bf4 bf5 bf6 bf8 bfBase z7 z4 z6' cl12 cl89
    hxC hyC hxK hyK hxM
  omega

end Main

end BurnsideOdd.CLSAT2
