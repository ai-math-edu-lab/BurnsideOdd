import BurnsideOdd.Tau10.EqualityRows_occ
import BurnsideOdd.Tau10.EqualityRows_faces
import BurnsideOdd.Tau10.EqualityRows_placed

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem commonL_len (c : Ordinary g A B) : (commonL c).length = c.p := by
  show _ = c.armL.length + c.sideL.length + c.center.length
  rw [List.length_append, List.length_append]

theorem X_len (c : Ordinary g A B) :
    g.X.length = c.p + c.sideR.length + c.armR.length := by
  have h := congrArg List.length (commonL_X c)
  rw [List.length_append, commonL_len, List.length_append] at h
  omega

theorem seg_common {Co W X rW rX : Wd m} (hW : W = Co ++ rW) (hX : X = Co ++ rX) {u v : ℕ}
    (hv : v ≤ Co.length) : S71d.seg W u v = S71d.seg X u v := by
  rw [hW, hX, LayoutOrdinary.seg_append_left hv, LayoutOrdinary.seg_append_left hv]

theorem left_q (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hraw : g.raw ≤ start w j) (f : FactorTurn s A c.P c.x c.b) {left right : Wd m}
    (hL : left ++ P719.dQ c.D₃ c.D₁ c.D₂ = c.D₂) (hR : P719.lcp c.E₃ c.E₁ ++ right = c.E₁) :
    ∃ i' j' c₀, SeamQ s f.W i' j' c₀ c.b.length ∧
      g.pp + (start w j - g.raw) + w.mark.length < i' ∧ i' ≤ c.d ∧
      i' ≤ (f.L ++ f.D₃).length ∧ (f.L ++ f.D₃ ++ f.M).length ≤ j' ∧ c.p ≤ j' ∧
      j' + left.length + c.x.length < c.d + n*c.b.length + 10*c.b.length ∧
      126*c.b.length < j' - i' ∧ FracPower c₀ (S71d.seg g.X i' c.p) ∧
      f.W = f.L ++ f.D₃ ++ f.M ++ f.E₃ ++ f.R ∧ commonL c <+: f.W := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,beginWin,stop,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z2 : start w (j+2) = start w j + 2*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z4 : start w (j+4) = start w j + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  simp only [rawCut] at s2
  obtain ⟨a, hpre, hbare, htr⟩ := left_face2 c floor hL hR
  obtain ⟨vb, _, lx, _⟩ := c.seam_lengths floor tight pos
  obtain ⟨d2, _, _⟩ := seam_basic c floor tight pos
  obtain ⟨canA,_⟩ := c.selected
  have hXl := X_len c
  obtain ⟨K, hK⟩ : ∃ x, x = g.pp + (start w j - g.raw) + w.mark.length := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = g.pp + (start w (j+2) - g.raw) + w.mark.length := ⟨_, rfl⟩
  have N1 : g.pp ≤ K := by omega
  have N2 : K ≤ E := by omega
  have N3 : E ≤ g.qq := by omega
  have N4 : E ≤ c.p := by omega
  have NX : E ≤ g.X.length := by omega
  have rK : w.q ≤ rawCut g K := by simp only [rawCut]; omega
  have rE : rawCut g E ≤ w.q + 10*w.V.length := by simp only [rawCut]; omega
  have nf := (stream_facts floor tight N1 N2 N3 rK rE).2 (by omega)
  have hpl : a.pre.length = c.d := by rw [hpre, List.length_append]
  have hpm : (a.pre ++ c.center).length = c.p := by rw [List.length_append, hpl]
  have mark : GapMid.pw (w.a₀++w.a₁) 10 <:+: c.center := pat.pow.trans (c.center_mark pos)
  have htl : left.length < 10*c.b.length := by
    have := congrArg List.length hL; rw [List.length_append] at this; omega
  have hZ := GapMid.split3 g.X N2 NX
  obtain ⟨i', j', c₀, hmax, hj, hij, hc₀, fc₀, lenc, near, ipre, iLD, jM, jP, jb, long, fZ, hWW,
    pref⟩ := seam_occ odd floor a f canA (old_can c floor) (by rw [hbare]; exact vb)
      (center_length c floor tight pos) pat.root mark (by rw [htr]; exact htl) lx hZ nf
      (by rw [hpm, List.length_append, List.length_take, GapMid.length_seg g.X N2 NX]; omega)
  rw [List.length_take] at near
  rw [hpl] at ipre jb
  rw [hpm] at jP fZ
  rw [htr] at jb
  have pref' : commonL c <+: f.W := by
    rw [hpre] at pref; simpa only [commonL, List.append_assoc] using pref
  exact ⟨i', j', c₀, ⟨hmax, hj, hij, hc₀, fc₀, lenc⟩, by omega, ipre, iLD, jM, jP, jb, long, fZ,
    hWW, pref'⟩

theorem right_q (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {left right : Wd m}
    (hL : left ++ P719.dQ c.D₃ c.D₁ c.D₂ = c.D₂) (hR : P719.lcp c.E₃ c.E₁ ++ right = c.E₁) :
    ∃ i' j' c₀, SeamQ s f.W i' j' c₀ c.b.length ∧
      g.X.length - (g.pp + (start w (j+4) - g.raw)) < i' ∧ i' ≤ g.X.length - c.p ∧
      i' ≤ (f.L ++ f.D₃).length ∧ (f.L ++ f.D₃ ++ f.M).length ≤ j' ∧ g.X.length - c.d ≤ j' ∧
      j' + right.length + c.y.length < (g.X.length - c.p) + n*c.b.length + 10*c.b.length ∧
      126*c.b.length < j' - i' ∧
      FracPower (inverseWord s c₀) (S71d.seg g.X c.d (g.X.length - i')) ∧
      f.W = f.L ++ f.D₃ ++ f.M ++ f.E₃ ++ f.R ∧ commonR c <+: f.W := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,beginWin,stop,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z2 : start w (j+2) = start w j + 2*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z4 : start w (j+4) = start w j + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  simp only [rawCut] at sp0 dz2 sp4
  obtain ⟨a, hpre, hbare, htr⟩ := right_face2 c floor hL hR
  obtain ⟨vb, _, _, ly⟩ := c.seam_lengths floor tight pos
  obtain ⟨_, e1, _⟩ := seam_basic c floor tight pos
  obtain ⟨_,canB,_⟩ := c.selected
  have hXl := X_len c
  have iwl (x : Wd m) : (inverseWord s x).length = x.length := winv_length _ _
  have ilen : c.reflectedRoot.length = c.b.length := by
    simp [Ordinary.reflectedRoot, inverseWord, winv_length]
  obtain ⟨x2, hx2⟩ : ∃ x, x = g.pp + (start w (j+2) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x, x = g.pp + (start w (j+4) - g.raw) := ⟨_, rfl⟩
  have N1 : g.pp ≤ x2 := by omega
  have N2 : x2 ≤ x4 := by omega
  have N3 : x4 ≤ g.qq := by omega
  have N5 : c.d ≤ x2 := by omega
  have NX : x4 ≤ g.X.length := by omega
  have r2 : w.q ≤ rawCut g x2 := by simp only [rawCut]; omega
  have r4 : rawCut g x4 ≤ w.q + 10*w.V.length := by simp only [rawCut]; omega
  have nf0 := (stream_facts floor tight N1 N2 N3 r2 r4).2 (by omega)
  have hpl : a.pre.length = g.X.length - c.p := by
    rw [hpre, iwl, List.length_append]; omega
  have hpm : (a.pre ++ inverseWord s c.center).length = g.X.length - c.d := by
    rw [List.length_append, hpl, iwl]
    have : c.p = c.d + c.center.length := rfl
    omega
  have mark0 : GapMid.pw (w.a₀++w.a₁) 10 <:+: c.center := pat.pow.trans (c.center_mark pos)
  have mark : GapMid.pw (inverseWord s (w.a₀++w.a₁)) 10 <:+: inverseWord s c.center := by
    rw [inverseWord, ← GapMid.winv_pw]; exact S47.winv_infix _ mark0
  have htl : (inverseWord s right).length < 10*c.reflectedRoot.length := by
    have := congrArg List.length hR; rw [List.length_append] at this; rw [iwl, ilen]; omega
  have hZ : inverseWord s g.X = inverseWord s (g.X.drop x4) ++ inverseWord s (S71d.seg g.X x2 x4) ++
      inverseWord s (g.X.take x2) := by
    conv_lhs => rw [GapMid.split3 g.X N2 NX]
    simp only [inverseWord, winv_append, List.append_assoc]
  obtain ⟨i', j', c₀, hmax, hj, hij, hc₀, fc₀, lenc, near, ipre, iLD, jM, jP, jb, long, fZ, hWW,
    pref⟩ := seam_occ odd floor a f (ordinary_inverse_can odd floor canB) (inv_old_can c floor)
      (by rw [hbare, iwl, ilen]; exact vb)
      (by rw [iwl, ilen]; exact center_length c floor tight pos) (ax.root_inv _ pat.root) mark (by rw [htr]; exact htl)
      (by have := ly; simp only [iwl, inverseWord, winv_length, List.length_rotate,
        Ordinary.reflectedRoot] at this ⊢; omega) hZ (LayoutOrdinary.notFrac_winv ax nf0)
      (by rw [hpm, List.length_append, iwl, iwl, List.length_drop,
        GapMid.length_seg g.X N2 NX]; omega)
  rw [iwl, List.length_drop] at near
  rw [hpl] at ipre jb
  rw [hpm] at jP fZ
  rw [htr, iwl, iwl, ilen] at jb
  rw [ilen] at lenc long
  have iXl : (inverseWord s g.X).length = g.X.length := iwl _
  have fX : FracPower (inverseWord s c₀) (S71d.seg g.X c.d (g.X.length - i')) := by
    rw [seg_winv _ _ (by omega) (by omega),
      show g.X.length - (g.X.length - c.d) = c.d by omega] at fZ
    have := fracPower_winv (ctxR s.val).inv fZ
    rwa [winv_winv ax.inv_inv] at this
  have pref' : commonR c <+: f.W := by
    rw [hpre] at pref; simpa only [commonR] using pref
  exact ⟨i', j', c₀, ⟨hmax, hj, hij, hc₀, fc₀, lenc⟩, by omega, ipre, iLD, jM, jP, jb, long, fX,
    hWW, pref'⟩

end BurnsideOdd.TenRows.EqualityRows
