import BurnsideOdd.Tau10.EqualityRows_located

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem glue_X (floor : 377 ≤ n) (tight : Tight s.val w.V) (c : Ordinary g A B)
    {iL eR : ℕ} {cL cR : Wd m} (hcL : cL ∈ (ctxR s.val).Root)
    (lL : cL.length = c.b.length) (lR : cR.length = c.b.length)
    (fL : FracPower cL (S71d.seg g.X iL c.p)) (fR : FracPower cR (S71d.seg g.X c.d eR))
    (h1 : iL ≤ c.d) (h2 : c.p ≤ eR) (cen : c.b.length ≤ c.center.length)
    (lo : g.pp ≤ iL) (hi : eR ≤ g.qq) (win1 : w.q ≤ rawCut g iL)
    (win2 : rawCut g eR ≤ w.q + 10*w.V.length) : eR - iL < 12 * c.b.length := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,qX,_,_⟩ := raw_coordinates g
  have hp : c.p = c.d + c.center.length := rfl
  have cLp := (ax.root_primitive _ hcL).length_pos
  have eX : eR ≤ g.X.length := by omega
  have sp1 := GapMid.seg_append g.X (show iL ≤ c.p by omega) h2 eX
  have sp2 := GapMid.seg_append g.X h1 (show c.d ≤ eR by omega) eX
  have l1 := GapMid.length_seg g.X (show iL ≤ c.p by omega) (show c.p ≤ g.X.length by omega)
  have l2 := GapMid.length_seg g.X h1 (show c.d ≤ g.X.length by omega)
  have lU := GapMid.length_seg g.X (show iL ≤ eR by omega) eX
  have lR' := GapMid.length_seg g.X (show c.d ≤ eR by omega) eX
  obtain ⟨r, hr⟩ := fL.letters
  have left : ∀ t, t < c.p - iL → t < (S71d.seg g.X iL eR).length →
      (S71d.seg g.X iL eR)[t]? = BurnsideOdd.pw cL (r + t) := by
    intro t ht _
    rw [← sp1, List.getElem?_append_left (by rw [l1]; exact ht)]
    exact hr t (by rw [l1]; exact ht)
  have right : ∀ t, c.d - iL ≤ t → t + cL.length < (S71d.seg g.X iL eR).length →
      (S71d.seg g.X iL eR)[t]? = (S71d.seg g.X iL eR)[t + cL.length]? := by
    intro t ht ht2
    rw [lU] at ht2
    rw [← sp2, List.getElem?_append_right (by rw [l2]; omega),
      List.getElem?_append_right (by rw [l2]; omega), l2]
    have := fR.period (t - (c.d - iL)) (by rw [lR', lR]; rw [lL] at ht2; omega)
    rw [lR] at this
    rw [lL, show t + c.b.length - (c.d - iL) = t - (c.d - iL) + c.b.length by omega]
    exact this
  have all := LayoutOrdinary.glue_letters cLp left right (by rw [lL]; omega)
  have fU := LayoutOrdinary.frac_of_letters cLp all
  have sh := (stream_facts floor tight lo (show iL ≤ eR by omega) hi win1 win2).1 _
    (ax.root_rotate _ hcL r) _ (List.infix_refl _) fU
  rw [List.length_rotate, lL, lU] at sh
  exact sh

theorem joint_arith {N b x Q y l r cen iL jL iR jR cd X : ℕ}
    (seam : x + Q + y + l + cen + r = N) (hQ : Q < 40*b)
    (left : jL + l + x < cd + N + 10*b) (right : jR + r + y < (X - (cd + cen)) + N + 10*b)
    (glue : (X - iR) - iL < 12*b) (h1 : iL ≤ cd) (h2 : iR ≤ X - (cd + cen)) (h3 : cd + cen ≤ X)
    (hij : iL ≤ jL) (hijR : iR ≤ jR) : (jL - iL) + (jR - iR) < N + 72*b := by
  omega

theorem shorter_end (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) (pl : ∃ j, PosAt c j ∧ g.raw ≤ start w j ∧ start w (j+4)+w.mark.length ≤ g.rawEnd) (fL : FactorTurn s A c.P c.x c.b)
    (fR : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    (∃ i' j' c₀, SeamQ s fL.W i' j' c₀ c.b.length ∧ i' ≤ c.d ∧ i' ≤ (fL.L ++ fL.D₃).length ∧
      (fL.L ++ fL.D₃ ++ fL.M).length ≤ j' ∧ c.p ≤ j' ∧ commonL c <+: fL.W ∧
      fL.W = fL.L ++ fL.D₃ ++ fL.M ++ fL.E₃ ++ fL.R ∧ 126*c.b.length < j' - i' ∧
      j' - i' < ((n+73)/2) * c.b.length) ∨
    (∃ i' j' c₀, SeamQ s fR.W i' j' c₀ c.b.length ∧ i' ≤ g.X.length - c.p ∧
      i' ≤ (fR.L ++ fR.D₃).length ∧ (fR.L ++ fR.D₃ ++ fR.M).length ≤ j' ∧
      g.X.length - c.d ≤ j' ∧ commonR c <+: fR.W ∧
      fR.W = fR.L ++ fR.D₃ ++ fR.M ++ fR.E₃ ++ fR.R ∧ 126*c.b.length < j' - i' ∧
      j' - i' < ((n+73)/2) * c.b.length) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨j,pa,hraw,hend⟩ := pl
  obtain ⟨left, hL⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨right, hR⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  obtain ⟨iL, jL, cL, ⟨mL, wL, ijL, hcL, fcL, lcL⟩, nearL, idL, iLDL, jML, jpL, jbL, longL, fXL,
    hWWL, prefL⟩ := left_q odd floor tight c pos pa hraw fL hL hR
  obtain ⟨iR, jR, cR, ⟨mR, wR, ijR, hcR, fcR, lcR⟩, nearR, ipR, iLDR, jMR, jdR, jbR, longR, fXR,
    hWWR, prefR⟩ := right_q odd floor tight c pos pa fR hL hR
  obtain ⟨_, _, cen⟩ := seam_basic c floor tight pos
  obtain ⟨lo,hi,beginWin,stop,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨_, Qs, _, _⟩ := c.seam_lengths floor tight pos
  have hXl := X_len c
  have hp : c.p = c.d + c.center.length := rfl
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z4 : start w (j+4) = start w j + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  simp only [rawCut] at sp4
  have g' := glue_X floor tight c hcL lcL (by rw [winv_length]; exact lcR) fXL fXR idL
    (by omega) cen (by omega) (by omega) (by simp only [rawCut]; omega)
    (by simp only [rawCut]; omega)

  have sp := c.input_spelling
  have vs := v_split c hL hR
  have cl := c.below_complement.length
  change c.u.length + c.v.length = n * c.b.length at cl
  have lu : c.u.length = c.x.length + c.Q.length + c.y.length := by
    rw [sp, List.length_append, List.length_append]
  have lv : c.v.length = left.length + c.center.length + right.length := by
    rw [vs, List.length_append (as := left ++ c.center) (bs := right),
      List.length_append (as := left) (bs := c.center)]
  have ry := winv_length (ctxR s.val).inv c.y
  have key := joint_arith (N := n*c.b.length) (b := c.b.length) (x := c.x.length) (Q := c.Q.length)
    (y := c.y.length) (l := left.length) (cen := c.center.length) (r := right.length)
    (iL := iL) (jL := jL) (iR := iR) (jR := jR) (cd := c.d) (X := g.X.length)
    (by omega) Qs jbL (by rw [← hp]; exact jbR) g' idL (by rw [← hp]; exact ipR) (by omega)
    ijL ijR
  obtain ⟨H, hH⟩ : ∃ H, H = (n+73)/2 := ⟨_, rfl⟩
  have h2H : 2 * H = n + 73 := by omega
  have eH : 2 * (H * c.b.length) = n * c.b.length + 73 * c.b.length := by
    rw [← Nat.mul_assoc, h2H, Nat.add_mul]
  rw [← hH]
  by_cases hl : 2 * (jL - iL) < n * c.b.length + 72 * c.b.length
  · exact Or.inl ⟨iL, jL, cL, ⟨mL, wL, ijL, hcL, fcL, lcL⟩, idL, iLDL, jML, jpL, prefL, hWWL,
      longL, by omega⟩
  · exact Or.inr ⟨iR, jR, cR, ⟨mR, wR, ijR, hcR, fcR, lcR⟩, ipR, iLDR, jMR, jdR, prefR, hWWR,
      longR, by omega⟩

end BurnsideOdd.TenRows.EqualityRows
