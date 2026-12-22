import BurnsideOdd.Tau10.EqualityRows_wide
import BurnsideOdd.Tau10.EqualityRows_common

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem both_scans85 (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) (pl : ∃ j, PosAt c j ∧ g.raw ≤ start w j ∧ start w (j+4)+w.mark.length ≤ g.rawEnd) (fL : FactorTurn s A c.P c.x c.b)
    (fR : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    fL.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧
    fR.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-85) := by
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

  obtain ⟨dl,er,_⟩ := seam_basic c floor tight pos
  have trimL := congrArg List.length hL
  have trimR := congrArg List.length hR
  simp only [List.length_append] at trimL trimR
  obtain ⟨canA,canB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xb,yb,_⟩ := c.selected
  have top (a : Wd m) (le : (a.length:ℚ) ≤ ((n:ℚ)/2+31)*c.b.length) :
      2*a.length≤n*c.b.length+62*c.b.length := by
    exact_mod_cast (show (2:ℚ)*a.length ≤ (n:ℚ)*c.b.length+62*c.b.length by nlinarith)
  have x := top c.x (by convert xb using 2 <;> ring)
  have y := top c.y (by convert yb using 2 <;> ring)
  have lower := Nat.mul_le_mul_right c.b.length floor
  have leftBound : 2*(jL-iL)<n*c.b.length+206*c.b.length := by omega
  have rightBound : 2*(jR-iR)<n*c.b.length+206*c.b.length := by omega
  have lscan := bounded85 odd floor fL canA mL wL ijL hcL fcL lcL iLDL jML hWWL (by omega)
  have len : c.reflectedRoot.length=c.b.length := by simp [Ordinary.reflectedRoot,inverseWord,winv_length]
  have rscan := bounded85 odd floor fR (ordinary_inverse_can odd floor canB) mR wR ijR hcR fcR
    (lcR.trans len.symm) iLDR jMR hWWR (by rw [len];omega)
  exact ⟨⟨factor_W_can fL floor,lscan⟩,⟨factor_W_can fR floor,rscan⟩⟩

end BurnsideOdd.TenRows.EqualityRows
