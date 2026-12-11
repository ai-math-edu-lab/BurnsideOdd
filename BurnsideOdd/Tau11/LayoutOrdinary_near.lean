import BurnsideOdd.Tau11.LayoutOrdinary_wpos

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem left_near (floor : 413 ≤ n) (tight : Tight s.val w.V) (c : LayoutCuts.Seam g A B)
    {j : ℕ} (pa : PosAt c j) (hraw : g.raw ≤ markStart w j) {W c₀ : Wd m} {i' j' : ℕ}
    (hc₀ : c₀ ∈ (ctxR s.val).Root) (fc₀ : FracPower c₀ (S71d.seg W i' j'))
    (jp : c.p ≤ j') (idd : i' ≤ c.d) (pref : commonL c <+: W) :
    g.pp + (markStart w j - g.raw) + w.mark.length < i' ∧
      S47.Short (ctxR s.val) 13 (S71d.seg W (g.pp + (markStart w j - g.raw) + w.mark.length) i') := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,start,stop,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z1 : markStart w (j+1) = markStart w j + w.V.length := by
    simp only [markStart, Nat.add_mul, Nat.one_mul]; omega
  have z2 : markStart w (j+2) = markStart w j + 2*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z4 : markStart w (j+4) = markStart w j + 4*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  simp only [rawCut] at s2 sp1 dz2
  have hp : c.p = c.d + c.center.length := rfl
  obtain ⟨K, hK⟩ : ∃ x, x = g.pp + (markStart w j - g.raw) + w.mark.length := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = g.pp + (markStart w (j+2) - g.raw) + w.mark.length := ⟨_, rfl⟩
  have N1 : g.pp ≤ K := by omega
  have N2 : K ≤ E := by omega
  have N3 : E ≤ g.qq := by omega
  have N4 : E ≤ c.p := by omega
  have rK : w.q ≤ rawCut g K := by simp only [rawCut]; omega
  have rE : rawCut g E ≤ w.q + 11*w.V.length := by simp only [rawCut]; omega
  have nf := (stream_facts floor tight N1 N2 N3 rK rE).2 (by omega)
  obtain ⟨r, hr⟩ := pref
  have hW : W = commonL c ++ r := hr.symm
  have cl := commonL_len c
  have near : K < i' := by
    by_contra! hle
    apply nf
    refine ⟨c₀, hc₀, ?_⟩
    rw [← seg_common hW (commonL_X c) (by rw [cl]; exact N4)]
    exact S47.frac_sub fc₀ (seg_sub _ hle (by omega))
  rw [← hK]
  refine ⟨near, ?_⟩
  rw [seg_common hW (commonL_X c) (by rw [cl]; omega)]
  have rI : rawCut g i' ≤ w.q + 11*w.V.length := by simp only [rawCut]; omega
  exact (stream_facts floor tight N1 near.le (by omega) rK rI).1

theorem right_near (floor : 413 ≤ n) (tight : Tight s.val w.V) (c : LayoutCuts.Seam g A B)
    {j : ℕ} (pa : PosAt c j) {W c₀ : Wd m} {i' j' : ℕ}
    (hc₀ : c₀ ∈ (ctxR s.val).Root) (fc₀ : FracPower c₀ (S71d.seg W i' j'))
    (jd : g.X.length - c.d ≤ j') (ipp : i' ≤ g.X.length - c.p) (pref : commonR c <+: W) :
    g.X.length - (g.pp + (markStart w (j+4) - g.raw)) < i' ∧
      S47.Short (ctxR s.val) 13
        (S71d.seg W (g.X.length - (g.pp + (markStart w (j+4) - g.raw))) i') := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,start,stop,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z2 : markStart w (j+2) = markStart w j + 2*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z3 : markStart w (j+3) = markStart w j + 3*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z4 : markStart w (j+4) = markStart w j + 4*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  simp only [rawCut] at sp0 dz2 sp3 sp4
  have hXl := X_len c
  have hp : c.p = c.d + c.center.length := rfl
  obtain ⟨x2, hx2⟩ : ∃ x, x = g.pp + (markStart w (j+2) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x, x = g.pp + (markStart w (j+4) - g.raw) := ⟨_, rfl⟩
  have N1 : g.pp ≤ x2 := by omega
  have N2 : x2 ≤ x4 := by omega
  have N3 : x4 ≤ g.qq := by omega
  have N5 : c.d ≤ x2 := by omega
  have NX : x4 ≤ g.X.length := by omega
  have r2 : w.q ≤ rawCut g x2 := by simp only [rawCut]; omega
  have r4 : rawCut g x4 ≤ w.q + 11*w.V.length := by simp only [rawCut]; omega
  have nf0 := (stream_facts floor tight N1 N2 N3 r2 r4).2 (by omega)
  obtain ⟨r, hr⟩ := pref
  have hW : W = commonR c ++ r := hr.symm
  have clR : (commonR c).length = g.X.length - c.d := by
    rw [commonR_eq c]; simp only [inverseWord, winv_length, List.length_drop]
  have hXi := commonR_X c
  have iXl : (inverseWord s g.X).length = g.X.length := winv_length _ _
  have segN : S71d.seg (inverseWord s g.X) (g.X.length - x4) (g.X.length - x2) =
      inverseWord s (S71d.seg g.X x2 x4) := by
    rw [inverseWord, seg_winv _ _ (by omega) (by omega),
      show g.X.length - (g.X.length - x2) = x2 by omega,
      show g.X.length - (g.X.length - x4) = x4 by omega]
  have near : g.X.length - x4 < i' := by
    by_contra! hle
    apply notFrac_winv ax nf0
    refine ⟨c₀, hc₀, ?_⟩
    change FracPower c₀ (inverseWord s (S71d.seg g.X x2 x4))
    rw [← segN, ← seg_common hW hXi (by rw [clR]; omega)]
    exact S47.frac_sub fc₀ (seg_sub _ hle (by omega))
  rw [← hx4]
  refine ⟨near, ?_⟩
  rw [seg_common hW hXi (by rw [clR]; omega), inverseWord, seg_winv _ _ (by omega) (by omega),
    show g.X.length - (g.X.length - x4) = x4 by omega]
  apply short_winv ax
  have rA : w.q ≤ rawCut g (g.X.length - i') := by simp only [rawCut]; omega
  exact (stream_facts floor tight (by omega) (by omega) N3 rA r4).1

end BurnsideOdd.LayoutOrdinary
