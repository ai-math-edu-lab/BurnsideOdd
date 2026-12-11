import BurnsideOdd.Tau11.LayoutOrdinary_sep

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

private theorem take_seg {α : Type*} (W : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.length) :
    W.take i ++ seg W i j = W.take j := by
  have e1 := GapMid.split3 W hij hj
  have e2 := (List.take_append_drop j W).symm
  exact List.append_cancel_right (e1.symm.trans e2)

theorem left_separators (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) {j : ℕ}
    (lo : g.pp < c.l) (hi : c.e < g.qq)
    (stop : markStart w (j+4) + w.mark.length ≤ w.q + 11*w.V.length)
    (s2 : markStart w (j+2) + w.mark.length ≤ rawCut g c.p)
    (hraw : g.raw ≤ markStart w j) :
    ∃ U F d : Wd m, U ++ F ++ GapMid.pw d 11 <+: commonL c ∧ (ctxR s.val).Sep F ∧
      d ∈ (ctxR s.val).Root ∧ g.pp ≤ U.length ∧
      U.length = g.pp + (markStart w j - g.raw) ∧ w.mark <+: F ∧
      (U ++ F ++ GapMid.pw d 11).length ≤ g.pp + (markStart w (j+1) - g.raw) + w.mark.length := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have z1 : markStart w (j+1) = markStart w j + w.V.length := by
    simp only [markStart, Nat.add_mul, Nat.one_mul]; omega
  have z2 : markStart w (j+2) = markStart w j + 2*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z4 : markStart w (j+4) = markStart w j + 4*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  obtain ⟨x0, hx0⟩ : ∃ x, x = g.pp + (markStart w j - g.raw) := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, x = g.pp + (markStart w (j+1) - g.raw) := ⟨_, rfl⟩
  have r0 : rawCut g x0 = markStart w j := by simp only [rawCut]; omega
  have r0h : rawCut g (x0+w.mark.length) = markStart w j + w.mark.length := by
    simp only [rawCut]; omega
  have r1 : rawCut g x1 = markStart w (j+1) := by simp only [rawCut]; omega
  have r1h : rawCut g (x1+w.mark.length) = markStart w (j+1) + w.mark.length := by
    simp only [rawCut]; omega
  have cpX : x1 + w.mark.length ≤ c.p := by
    simp only [rawCut] at s2
    omega
  have hp : c.p = c.armL.length + c.sideL.length + c.center.length := rfl
  have hcl : (commonL c).length = c.armL.length + c.sideL.length + c.center.length := by
    simp only [commonL, List.length_append]
  have hXl := congrArg List.length (commonL_X c)
  rw [List.length_append] at hXl
  have Xp : c.p ≤ g.X.length := by omega
  have m0 : seg g.X x0 (x0+w.mark.length) = w.mark := by
    rw [raw_word g (by omega) (by omega) (by omega), r0, r0h]
    exact grid_word w j (by omega)
  have m1 : seg g.X x1 (x1+w.mark.length) = w.mark := by
    rw [raw_word g (by omega) (by omega) (by omega), r1, r1h]
    exact grid_word w (j+1) (by omega)
  obtain ⟨L1,R1,hJ⟩ := pat.pow
  change L1 ++ GapMid.pw (w.a₀ ++ w.a₁) 11 ++ R1 = w.mark at hJ
  have hl : L1.length + (GapMid.pw (w.a₀ ++ w.a₁) 11).length + R1.length = w.mark.length := by
    rw [← hJ]; simp only [List.length_append]
  have hpw : (GapMid.pw (w.a₀ ++ w.a₁) 11).length = 11 * (w.a₀ ++ w.a₁).length := length_pw _ _
  obtain ⟨o, ho⟩ : ∃ y, y = x1 + L1.length := ⟨_, rfl⟩
  have splitJ := GapMid.seg_split g.X L1 (GapMid.pw (w.a₀ ++ w.a₁) 11 ++ R1)
    (show x1 ≤ x1+w.mark.length by omega) (by omega) (by rw [m1, ← hJ, List.append_assoc])
  rw [← ho] at splitJ
  have splitP := GapMid.seg_split g.X (GapMid.pw (w.a₀ ++ w.a₁) 11) R1
    (show o ≤ x1+w.mark.length by omega) (by omega) splitJ.2
  have power : seg g.X o (o + 11*(w.a₀ ++ w.a₁).length) = GapMid.pw (w.a₀ ++ w.a₁) 11 := by
    have := splitP.1
    rwa [length_pw] at this
  refine ⟨g.X.take x0, seg g.X x0 o, w.a₀ ++ w.a₁, ?_, ?_, pat.root, ?_, ?_, ?_, ?_⟩
  · have e : g.X.take x0 ++ seg g.X x0 o ++ GapMid.pw (w.a₀ ++ w.a₁) 11 =
        g.X.take (o + 11*(w.a₀ ++ w.a₁).length) := by
      rw [← power, take_seg g.X (show x0 ≤ o by omega) (by omega),
        take_seg g.X (by omega) (by omega)]
    rw [e]
    have cX : commonL c <+: g.X := ⟨_, (commonL_X c).symm⟩
    apply List.prefix_of_prefix_length_le (List.take_prefix _ _) cX
    rw [List.length_take]
    omega
  · refine ⟨GapMid.pw (w.a₀ ++ w.a₁) 11, w.a₀ ++ w.a₁, pat.root, ⟨11, List.infix_refl _⟩, ?_,
      by rw [length_pw]; exact le_rfl⟩
    have sub : seg g.X x0 (x0+w.mark.length) <:+: seg g.X x0 o :=
      seg_sub _ le_rfl (by omega)
    rw [m0, ← hJ] at sub
    exact List.IsInfix.trans ⟨L1, R1, rfl⟩ sub
  · simp only [List.length_take]
    omega
  · simp only [List.length_take]
    omega
  · rw [← GapMid.seg_append g.X (show x0 ≤ x0 + w.mark.length by omega) (by omega) (by omega), m0]
    exact List.prefix_append _ _
  · rw [List.length_append, List.length_append, List.length_take, hpw,
      GapMid.length_seg g.X (show x0 ≤ o by omega) (by omega)]
    omega

end BurnsideOdd.LayoutOrdinary
