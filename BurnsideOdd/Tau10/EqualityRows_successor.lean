import BurnsideOdd.Tau10.EqualityRows_rightend

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem left_wsucc (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hraw : g.raw ≤ start w j) (flank : w.q ≤ g.raw)
    (f : FactorTurn s A c.P c.x c.b) {P u S D S' : Wd m}
    (on : Turned s.val (tieCR s.val) g.X P u S) (side : (ctxR s.val).Side D)
    (tail : S = D ++ g.X.drop g.pp) (len : P.length+u.length+D.length = g.pp)
    (occW : (ctxR s.val).LongOcc 53 f.W P u S') (Wb : S47.Bounded (ctxR s.val) ((n:ℚ)-106) f.W)
    (hat : WHat s f.W P) :
    WSucc s f.W P (g.pp + (start w j - g.raw) + w.mark.length) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,beginWin,endWin,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨s0raw,_⟩ := rawEnd_le g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z2 : start w (j+2) = start w j + 2*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z4 : start w (j+4) = start w j + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  simp only [rawCut] at s2
  obtain ⟨K, hK⟩ : ∃ x, x = g.pp + (start w j - g.raw) + w.mark.length := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = g.pp + (start w (j+2) - g.raw) + w.mark.length := ⟨_, rfl⟩
  have hp : c.p = c.armL.length + c.sideL.length + c.center.length := rfl
  have hcl0 : (commonL c).length = c.armL.length + c.sideL.length + c.center.length := by
    simp only [commonL, List.length_append]
  have hXl := congrArg List.length (commonL_X c)
  rw [List.length_append] at hXl
  have N1 : g.pp ≤ K := by omega
  have N2 : K ≤ E := by omega
  have N3 : E ≤ c.p := by omega
  have N4 : c.p ≤ g.X.length := by omega
  have N5 : E ≤ g.qq := by omega
  have N6 : 2*w.V.length ≤ E - K := by omega
  have NK : K ≤ g.X.length := by omega
  have NE : E ≤ g.X.length := by omega
  have rpp : w.q ≤ rawCut g g.pp := by simp only [rawCut]; omega
  have rK : w.q ≤ rawCut g K := by simp only [rawCut]; omega
  have rE : rawCut g E ≤ w.q + 10*w.V.length := by simp only [rawCut]; omega
  have hcl : (commonL c).length = c.p := by omega
  obtain ⟨shUpper, _⟩ := stream_facts floor tight le_rfl (N1.trans N2) N5 rpp rE
  obtain ⟨_, nf2⟩ := stream_facts floor tight N1 N2 N5 rK rE
  have nf := nf2 N6
  have e0 : g.X = (P ++ u ++ D) ++ g.X.drop g.pp := by
    calc g.X = P ++ u ++ S := on.1.1
      _ = _ := by rw [tail]; simp only [List.append_assoc]
  have takepp : g.X.take g.pp = P ++ u ++ D := by
    have h := congrArg (List.take g.pp) e0
    rw [List.take_left' (by simp only [List.length_append]; omega)] at h
    exact h
  have takep : g.X.take c.p = commonL c := by
    have h := congrArg (List.take c.p) (commonL_X c)
    rw [List.take_left' hcl] at h
    exact h
  obtain ⟨r, hW⟩ := left_common c odd floor tight pos f
  have hWdec : f.W = (P ++ u) ++ D ++ seg g.X g.pp K ++ seg g.X K E ++ (seg g.X E c.p ++ r) := by
    rw [hW, ← takep, ← take_seg' g.X N3 N4, ← take_seg' g.X N2 NE, ← take_seg' g.X N1 NK, takepp]
    simp only [List.append_assoc]
  have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-106+74≤n; linarith)
    (⟨factor_W_can f floor, Wb⟩ : f.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-106))
  have sh2 : S47.Short (ctxR s.val) 12 (seg g.X g.pp K ++ seg g.X K E) := by
    rw [GapMid.seg_append g.X N1 N2 NE]; exact shUpper
  have far := succ_beyond s.val floor hWdec HW occW (S47.side_short ax side) sh2 nf
  have lseg := GapMid.length_seg g.X N1 NK
  intro q su
  refine ⟨?_, hat q su⟩
  have h := far q su
  rw [List.length_append, List.length_append, List.length_append, lseg] at h
  rw [← hK]; omega

theorem right_wsucc (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hend : start w (j+4) + w.mark.length ≤ g.rawEnd)
    (flank : g.rawEnd ≤ w.q + 10*w.V.length)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {P u S S' : Wd m} (on : Turned s.val (tieCR s.val) g.X P u S) (hqq : g.qq ≤ P.length)
    (bit : SideBit s.val (seg g.X g.qq P.length))
    (occW : (ctxR s.val).LongOcc 53 f.W (inverseWord s S) (inverseWord s u) S')
    (Wb : S47.Bounded (ctxR s.val) ((n:ℚ)-106) f.W)
    (hat : WHat s f.W (inverseWord s S)) :
    WSucc s f.W (inverseWord s S) (g.X.length - (g.pp + (start w (j+4) - g.raw))) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,beginWin,endWin,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨s0raw,rawEnds3⟩ := rawEnd_le g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z1 : start w (j+1) = start w j + w.V.length := by
    simp only [start, Nat.add_mul, Nat.one_mul]; omega
  have z2 : start w (j+2) = start w j + 2*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z4 : start w (j+4) = start w j + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  simp only [rawCut] at sp0 dz2 sp4
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have hPX := congrArg List.length on.1.1
  simp only [List.length_append] at hPX
  obtain ⟨x2, hx2⟩ : ∃ x, x = g.pp + (start w (j+2) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x, x = g.pp + (start w (j+4) - g.raw) := ⟨_, rfl⟩
  have N1 : c.d ≤ x2 := by omega
  have N2 : x2 ≤ x4 := by omega
  have N3 : x4 ≤ g.qq := by omega
  have N4 : g.qq ≤ P.length := hqq
  have N5 : P.length ≤ g.X.length := by omega
  have N6 : 2*w.V.length ≤ x4 - x2 := by omega
  have Ng : g.pp ≤ x2 := by omega
  have NqX : g.qq ≤ g.X.length := qX
  have Nx4X : x4 ≤ g.X.length := by omega
  have Nx2X : x2 ≤ g.X.length := by omega
  have NdX : c.d ≤ g.X.length := by omega
  have hSu : S.length + u.length + (P.length - g.qq) + (g.qq - x4) = g.X.length - x4 := by omega
  have r2 : w.q ≤ rawCut g x2 := by simp only [rawCut]; omega
  have r4 : rawCut g x4 ≤ w.q + 10*w.V.length := by simp only [rawCut]; omega
  have rq : rawCut g g.qq ≤ w.q + 10*w.V.length := by simp only [rawCut]; omega
  obtain ⟨shUpper, _⟩ := stream_facts floor tight Ng (N2.trans N3) le_rfl r2 rq
  obtain ⟨_, nf2⟩ := stream_facts floor tight Ng N2 N3 r2 r4
  have nf0 := nf2 N6
  have lseg1 := GapMid.length_seg g.X N4 N5
  have lseg2 := GapMid.length_seg g.X N3 NqX
  have dropP : g.X.drop P.length = u ++ S := by
    rw [on.1.1, List.append_assoc, List.drop_left]
  have dropd : g.X.drop c.d = seg g.X c.d x2 ++ seg g.X x2 x4 ++ seg g.X x4 g.qq ++
      seg g.X g.qq P.length ++ g.X.drop P.length := by
    have h1 := take_seg' g.X N1 Nx2X
    have h2 := take_seg' g.X N2 Nx4X
    have h3 := take_seg' g.X N3 NqX
    have h4 := take_seg' g.X N4 N5
    have h := (List.take_append_drop P.length g.X)
    rw [← h4, ← h3, ← h2, ← h1] at h
    have h' := (List.take_append_drop c.d g.X).trans h.symm
    simp only [List.append_assoc] at h'
    have := List.append_cancel_left h'
    simpa only [List.append_assoc] using this
  clear sp0 sp1 dz2 s2 sp3 sp4 z1 z2 z4 hx2 lo hi beginWin endWin ld dp pe
  have iwl (x : Wd m) : (inverseWord s x).length = x.length := winv_length _ _
  have iwa (x y : Wd m) : inverseWord s (x ++ y) = inverseWord s y ++ inverseWord s x :=
    winv_append _ _ _
  obtain ⟨r, hW⟩ := right_common c odd floor tight pos f
  have hWdec : f.W = (inverseWord s S ++ inverseWord s u) ++ inverseWord s (seg g.X g.qq P.length) ++
      inverseWord s (seg g.X x4 g.qq) ++ inverseWord s (seg g.X x2 x4) ++
      (inverseWord s (seg g.X c.d x2) ++ r) := by
    rw [hW, commonR_eq c, dropd, dropP]
    simp only [iwa, List.append_assoc]
  have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-106+74≤n; linarith)
    (⟨factor_W_can f floor, Wb⟩ : f.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-106))
  have sh1 : S47.Short (ctxR s.val) 10 (inverseWord s (seg g.X g.qq P.length)) := by
    apply LayoutOrdinary.short_winv ax
    rcases bit with h0 | ⟨D, sd, hsub⟩
    · rw [h0]; exact short_nil ax 10 (by decide)
    · exact (S47.side_short ax sd).infix hsub
  have sh2 : S47.Short (ctxR s.val) 12
      (inverseWord s (seg g.X x4 g.qq) ++ inverseWord s (seg g.X x2 x4)) := by
    rw [← iwa, GapMid.seg_append g.X N2 N3 NqX]
    exact LayoutOrdinary.short_winv ax shUpper
  have far := succ_beyond s.val floor hWdec HW occW sh1 sh2 (LayoutOrdinary.notFrac_winv ax nf0)
  intro q su
  refine ⟨?_, hat q su⟩
  have h := far q su
  rw [List.length_append, List.length_append, List.length_append, iwl, iwl, iwl, iwl,
    lseg1, lseg2] at h
  rw [← hx4, ← hSu]; exact h

theorem left_wpos (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hraw : g.raw ≤ start w j) (flank : w.q ≤ g.raw)
    (f : FactorTurn s A c.P c.x c.b) {P u S D S' : Wd m}
    (on : Turned s.val (tieCR s.val) g.X P u S) (side : (ctxR s.val).Side D)
    (tail : S = D ++ g.X.drop g.pp) (len : P.length+u.length+D.length = g.pp)
    (occW : (ctxR s.val).LongOcc 53 f.W P u S') (Wb : S47.Bounded (ctxR s.val) ((n:ℚ)-106) f.W)
    :
    ∀ q, succOf P.length (TState.ofWord (ctxR s.val) 53 f.W).labels = some q →
      g.pp + (start w j - g.raw) + w.mark.length ≤ q := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,beginWin,endWin,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨s0raw,_⟩ := rawEnd_le g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z2 : start w (j+2) = start w j + 2*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z4 : start w (j+4) = start w j + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  simp only [rawCut] at s2
  obtain ⟨K, hK⟩ : ∃ x, x = g.pp + (start w j - g.raw) + w.mark.length := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = g.pp + (start w (j+2) - g.raw) + w.mark.length := ⟨_, rfl⟩
  have hp : c.p = c.armL.length + c.sideL.length + c.center.length := rfl
  have hcl0 : (commonL c).length = c.armL.length + c.sideL.length + c.center.length := by
    simp only [commonL, List.length_append]
  have hXl := congrArg List.length (commonL_X c)
  rw [List.length_append] at hXl
  have N1 : g.pp ≤ K := by omega
  have N2 : K ≤ E := by omega
  have N3 : E ≤ c.p := by omega
  have N4 : c.p ≤ g.X.length := by omega
  have N5 : E ≤ g.qq := by omega
  have N6 : 2*w.V.length ≤ E - K := by omega
  have NK : K ≤ g.X.length := by omega
  have NE : E ≤ g.X.length := by omega
  have rpp : w.q ≤ rawCut g g.pp := by simp only [rawCut]; omega
  have rK : w.q ≤ rawCut g K := by simp only [rawCut]; omega
  have rE : rawCut g E ≤ w.q + 10*w.V.length := by simp only [rawCut]; omega
  have hcl : (commonL c).length = c.p := by omega
  obtain ⟨shUpper, _⟩ := stream_facts floor tight le_rfl (N1.trans N2) N5 rpp rE
  obtain ⟨_, nf2⟩ := stream_facts floor tight N1 N2 N5 rK rE
  have nf := nf2 N6
  have e0 : g.X = (P ++ u ++ D) ++ g.X.drop g.pp := by
    calc g.X = P ++ u ++ S := on.1.1
      _ = _ := by rw [tail]; simp only [List.append_assoc]
  have takepp : g.X.take g.pp = P ++ u ++ D := by
    have h := congrArg (List.take g.pp) e0
    rw [List.take_left' (by simp only [List.length_append]; omega)] at h
    exact h
  have takep : g.X.take c.p = commonL c := by
    have h := congrArg (List.take c.p) (commonL_X c)
    rw [List.take_left' hcl] at h
    exact h
  obtain ⟨r, hW⟩ := left_common c odd floor tight pos f
  have hWdec : f.W = (P ++ u) ++ D ++ seg g.X g.pp K ++ seg g.X K E ++ (seg g.X E c.p ++ r) := by
    rw [hW, ← takep, ← take_seg' g.X N3 N4, ← take_seg' g.X N2 NE, ← take_seg' g.X N1 NK, takepp]
    simp only [List.append_assoc]
  have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-106+74≤n; linarith)
    (⟨factor_W_can f floor, Wb⟩ : f.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-106))
  have sh2 : S47.Short (ctxR s.val) 12 (seg g.X g.pp K ++ seg g.X K E) := by
    rw [GapMid.seg_append g.X N1 N2 NE]; exact shUpper
  have far := succ_beyond s.val floor hWdec HW occW (S47.side_short ax side) sh2 nf
  have lseg := GapMid.length_seg g.X N1 NK
  intro q su
  have h := far q su
  rw [List.length_append, List.length_append, List.length_append, lseg] at h
  rw [← hK]; omega

theorem right_wpos (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hend : start w (j+4) + w.mark.length ≤ g.rawEnd)
    (flank : g.rawEnd ≤ w.q + 10*w.V.length)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {P u S S' : Wd m} (on : Turned s.val (tieCR s.val) g.X P u S) (hqq : g.qq ≤ P.length)
    (bit : SideBit s.val (seg g.X g.qq P.length))
    (occW : (ctxR s.val).LongOcc 53 f.W (inverseWord s S) (inverseWord s u) S')
    (Wb : S47.Bounded (ctxR s.val) ((n:ℚ)-106) f.W)
    :
    ∀ q, succOf (inverseWord s S).length (TState.ofWord (ctxR s.val) 53 f.W).labels = some q →
      g.X.length - (g.pp + (start w (j+4) - g.raw)) ≤ q := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,beginWin,endWin,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨s0raw,rawEnds3⟩ := rawEnd_le g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z1 : start w (j+1) = start w j + w.V.length := by
    simp only [start, Nat.add_mul, Nat.one_mul]; omega
  have z2 : start w (j+2) = start w j + 2*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z4 : start w (j+4) = start w j + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  simp only [rawCut] at sp0 dz2 sp4
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have hPX := congrArg List.length on.1.1
  simp only [List.length_append] at hPX
  obtain ⟨x2, hx2⟩ : ∃ x, x = g.pp + (start w (j+2) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x, x = g.pp + (start w (j+4) - g.raw) := ⟨_, rfl⟩
  have N1 : c.d ≤ x2 := by omega
  have N2 : x2 ≤ x4 := by omega
  have N3 : x4 ≤ g.qq := by omega
  have N4 : g.qq ≤ P.length := hqq
  have N5 : P.length ≤ g.X.length := by omega
  have N6 : 2*w.V.length ≤ x4 - x2 := by omega
  have Ng : g.pp ≤ x2 := by omega
  have NqX : g.qq ≤ g.X.length := qX
  have Nx4X : x4 ≤ g.X.length := by omega
  have Nx2X : x2 ≤ g.X.length := by omega
  have NdX : c.d ≤ g.X.length := by omega
  have hSu : S.length + u.length + (P.length - g.qq) + (g.qq - x4) = g.X.length - x4 := by omega
  have r2 : w.q ≤ rawCut g x2 := by simp only [rawCut]; omega
  have r4 : rawCut g x4 ≤ w.q + 10*w.V.length := by simp only [rawCut]; omega
  have rq : rawCut g g.qq ≤ w.q + 10*w.V.length := by simp only [rawCut]; omega
  obtain ⟨shUpper, _⟩ := stream_facts floor tight Ng (N2.trans N3) le_rfl r2 rq
  obtain ⟨_, nf2⟩ := stream_facts floor tight Ng N2 N3 r2 r4
  have nf0 := nf2 N6
  have lseg1 := GapMid.length_seg g.X N4 N5
  have lseg2 := GapMid.length_seg g.X N3 NqX
  have dropP : g.X.drop P.length = u ++ S := by
    rw [on.1.1, List.append_assoc, List.drop_left]
  have dropd : g.X.drop c.d = seg g.X c.d x2 ++ seg g.X x2 x4 ++ seg g.X x4 g.qq ++
      seg g.X g.qq P.length ++ g.X.drop P.length := by
    have h1 := take_seg' g.X N1 Nx2X
    have h2 := take_seg' g.X N2 Nx4X
    have h3 := take_seg' g.X N3 NqX
    have h4 := take_seg' g.X N4 N5
    have h := (List.take_append_drop P.length g.X)
    rw [← h4, ← h3, ← h2, ← h1] at h
    have h' := (List.take_append_drop c.d g.X).trans h.symm
    simp only [List.append_assoc] at h'
    have := List.append_cancel_left h'
    simpa only [List.append_assoc] using this
  clear sp0 sp1 dz2 s2 sp3 sp4 z1 z2 z4 hx2 lo hi beginWin endWin ld dp pe
  have iwl (x : Wd m) : (inverseWord s x).length = x.length := winv_length _ _
  have iwa (x y : Wd m) : inverseWord s (x ++ y) = inverseWord s y ++ inverseWord s x :=
    winv_append _ _ _
  obtain ⟨r, hW⟩ := right_common c odd floor tight pos f
  have hWdec : f.W = (inverseWord s S ++ inverseWord s u) ++ inverseWord s (seg g.X g.qq P.length) ++
      inverseWord s (seg g.X x4 g.qq) ++ inverseWord s (seg g.X x2 x4) ++
      (inverseWord s (seg g.X c.d x2) ++ r) := by
    rw [hW, commonR_eq c, dropd, dropP]
    simp only [iwa, List.append_assoc]
  have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-106+74≤n; linarith)
    (⟨factor_W_can f floor, Wb⟩ : f.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-106))
  have sh1 : S47.Short (ctxR s.val) 10 (inverseWord s (seg g.X g.qq P.length)) := by
    apply LayoutOrdinary.short_winv ax
    rcases bit with h0 | ⟨D, sd, hsub⟩
    · rw [h0]; exact short_nil ax 10 (by decide)
    · exact (S47.side_short ax sd).infix hsub
  have sh2 : S47.Short (ctxR s.val) 12
      (inverseWord s (seg g.X x4 g.qq) ++ inverseWord s (seg g.X x2 x4)) := by
    rw [← iwa, GapMid.seg_append g.X N2 N3 NqX]
    exact LayoutOrdinary.short_winv ax shUpper
  have far := succ_beyond s.val floor hWdec HW occW sh1 sh2 (LayoutOrdinary.notFrac_winv ax nf0)
  intro q su
  have h := far q su
  rw [List.length_append, List.length_append, List.length_append, iwl, iwl, iwl, iwl,
    lseg1, lseg2] at h
  rw [← hx4, ← hSu]; exact h

end BurnsideOdd.TenRows.EqualityRows
