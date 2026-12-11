import BurnsideOdd.Tau11.LayoutOrdinary_lanch

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem drop_d (c : LayoutCuts.Seam g A B) : g.X.drop c.d = c.center ++ c.sideR ++ c.armR := by
  have e : g.X = (c.armL ++ c.sideL) ++ (c.center ++ c.sideR ++ c.armR) := by
    simpa only [List.append_assoc] using c.split
  have h := congrArg (List.drop c.d) e
  rw [List.drop_left' (by simp only [List.length_append, LayoutCuts.Seam.d, LayoutCuts.Seam.l,
    LayoutCuts.Seam.armL])] at h
  exact h

theorem commonR_eq (c : LayoutCuts.Seam g A B) : commonR c = inverseWord s (g.X.drop c.d) := by
  rw [drop_d c]; simp only [commonR, inverseWord, winv_append, List.append_assoc]

theorem short_nil {α : Type*} {C : RankCtx α} (hC : C.Axioms) (j : ℕ) (hj : 0 < j) :
    S47.Short C j [] := by
  intro c hc x hx _
  have h1 := hx.length_le
  simp only [List.length_nil, Nat.le_zero] at h1
  have : x = [] := List.eq_nil_of_length_eq_zero h1
  have := (hC.root_primitive _ hc).length_pos
  subst x
  simp only [List.length_nil]
  exact Nat.mul_pos hj this

set_option maxHeartbeats 1000000 in
theorem right_anchored (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hend : markStart w (j+4) + w.mark.length ≤ g.rawEnd)
    (flank : g.s₃ < w.q + 11*w.V.length)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {P u S S' : Wd m} (on : Turned s.val (tieCR s.val) g.X P u S) (hqq : g.qq ≤ P.length)
    (bit : SideBit s.val (seg g.X g.qq P.length))
    (occW : (ctxR s.val).LongOcc 58 f.W (inverseWord s S) (inverseWord s u) S')
    (Wb : S47.Bounded (ctxR s.val) ((n:ℚ)-116) f.W)
    (wsucc : WSucc s f.W (inverseWord s S) (g.X.length - (g.pp + (markStart w (j+4) - g.raw)))) :
    EndRest s (inverseWord s g.X) f.W (commonR c) (inverseWord s S) (inverseWord s u) S' := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,start,stop,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨s0raw,rawEnds3⟩ := rawEnd_le g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z1 : markStart w (j+1) = markStart w j + w.V.length := by
    simp only [markStart, Nat.add_mul, Nat.one_mul]; omega
  have z2 : markStart w (j+2) = markStart w j + 2*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z3 : markStart w (j+3) = markStart w j + 3*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z4 : markStart w (j+4) = markStart w j + 4*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  simp only [rawCut] at sp0 sp1 dz2 s2 sp3 sp4
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have hPX := congrArg List.length on.1.1
  simp only [List.length_append] at hPX
  obtain ⟨x1, hx1⟩ : ∃ x, x = g.pp + (markStart w (j+1) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x, x = g.pp + (markStart w (j+3) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x, x = g.pp + (markStart w (j+4) - g.raw) := ⟨_, rfl⟩
  have m3 : seg g.X x3 (x3+w.mark.length) = w.mark := by
    rw [raw_word g (by omega) (by omega) (by omega)]
    have e1 : rawCut g x3 = markStart w (j+3) := by simp only [rawCut]; omega
    have e2 : rawCut g (x3+w.mark.length) = markStart w (j+3) + w.mark.length := by
      simp only [rawCut]; omega
    rw [e1, e2]; exact grid_word w (j+3) (by omega)
  have m4 : seg g.X x4 (x4+w.mark.length) = w.mark := by
    rw [raw_word g (by omega) (by omega) (by omega)]
    have e1 : rawCut g x4 = markStart w (j+4) := by simp only [rawCut]; omega
    have e2 : rawCut g (x4+w.mark.length) = markStart w (j+4) + w.mark.length := by
      simp only [rawCut]; omega
    rw [e1, e2]; exact grid_word w (j+4) (by omega)
  obtain ⟨L1,R1,hJ⟩ := pat.pow
  change L1 ++ GapMid.pw (w.a₀ ++ w.a₁) 11 ++ R1 = w.mark at hJ
  have hl : L1.length + (GapMid.pw (w.a₀ ++ w.a₁) 11).length + R1.length = w.mark.length := by
    rw [← hJ]; simp only [List.length_append]
  have hpw : (GapMid.pw (w.a₀ ++ w.a₁) 11).length = 11 * (w.a₀ ++ w.a₁).length := length_pw _ _
  obtain ⟨o3, ho3⟩ : ∃ y, y = x3 + L1.length := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ y, y = o3 + 11*(w.a₀ ++ w.a₁).length := ⟨_, rfl⟩
  have splitJ := GapMid.seg_split g.X L1 (GapMid.pw (w.a₀ ++ w.a₁) 11 ++ R1)
    (show x3 ≤ x3+w.mark.length by omega) (by omega) (by rw [m3, ← hJ, List.append_assoc])
  rw [← ho3] at splitJ
  have splitP := GapMid.seg_split g.X (GapMid.pw (w.a₀ ++ w.a₁) 11) R1
    (show o3 ≤ x3+w.mark.length by omega) (by omega) splitJ.2
  have power : seg g.X o3 e3 = GapMid.pw (w.a₀ ++ w.a₁) 11 := by
    have := splitP.1; rwa [hpw, ← he3] at this
  have N1 : x1 ≤ o3 := by omega
  have N2 : o3 ≤ e3 := by omega
  have N3 : e3 ≤ x4 := by omega
  have N3' : e3 ≤ x4 + w.mark.length := by omega
  have N4 : x4 + w.mark.length ≤ g.qq := by omega
  have N4' : x4 ≤ x4 + w.mark.length := by omega
  have N6 : P.length ≤ g.X.length := by omega
  have N7 : g.pp ≤ x1 := by omega
  have N8 : c.d ≤ o3 := by omega
  have NBase : 2*w.V.length ≤ o3 - x1 := by omega
  have N1q : x1 ≤ g.qq := by omega
  have No3q : o3 ≤ g.qq := by omega
  have NqX : g.qq ≤ g.X.length := qX
  have No3X : o3 ≤ g.X.length := by omega
  have Ne3X : e3 ≤ g.X.length := by omega
  have N4X : x4 + w.mark.length ≤ g.X.length := by omega
  have Nx1X : x1 ≤ g.X.length := by omega
  have NdX : c.d ≤ g.X.length := by omega
  have hSu : S.length + u.length + (P.length - g.qq) + (g.qq - o3) = g.X.length - o3 := by omega
  have hUl : S.length + u.length ≤ g.X.length - (x4 + w.mark.length) := by omega
  have hU4 : g.X.length - (x4 + w.mark.length) + w.mark.length = g.X.length - x4 := by omega
  have rx1 : rawCut g x1 = markStart w (j+1) := by simp only [rawCut]; omega
  have rqq : rawCut g g.qq = g.rawEnd := by simp only [rawCut]; omega
  have ro3 : rawCut g o3 ≤ w.q + 11*w.V.length := by simp only [rawCut]; omega
  have win1 : w.q ≤ rawCut g x1 := by rw [rx1]; omega
  have winq : rawCut g g.qq ≤ w.q + 11*w.V.length := by rw [rqq]; omega
  obtain ⟨shUpper, _⟩ := stream_facts floor tight N7 N1q le_rfl win1 winq
  obtain ⟨_, nf2⟩ := stream_facts floor tight N7 N1 No3q win1 ro3
  have nf0 := nf2 NBase
  have Pdec : P = g.X.take x1 ++ seg g.X x1 o3 ++ seg g.X o3 g.qq ++ seg g.X g.qq P.length := by
    have hP : g.X.take P.length = P := by
      rw [on.1.1, List.append_assoc, List.take_left]
    rw [take_seg' g.X N1 No3X, take_seg' g.X No3q NqX, take_seg' g.X hqq N6, hP]
  have dropo3 : g.X.drop o3 = seg g.X o3 e3 ++ seg g.X e3 (x4 + w.mark.length) ++
      g.X.drop (x4 + w.mark.length) := by
    have t1 := take_seg' g.X N2 Ne3X
    have t2 := take_seg' g.X N3' N4X
    have h := (List.take_append_drop (x4 + w.mark.length) g.X)
    rw [← t2, ← t1] at h
    have h' := (List.take_append_drop o3 g.X).trans h.symm
    simp only [List.append_assoc] at h'
    have := List.append_cancel_left h'
    simpa only [List.append_assoc] using this
  have dropd : g.X.drop c.d = (g.X.take o3).drop c.d ++ g.X.drop o3 := by
    conv_lhs => rw [← List.take_append_drop o3 g.X]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; exact le_min N8 NdX)]
  have seg4 : seg g.X e3 (x4 + w.mark.length) = seg g.X e3 x4 ++ w.mark := by
    rw [← GapMid.seg_append g.X N3 N4' N4X, m4]
  have lseg1 := GapMid.length_seg g.X hqq N6
  have lseg2 := GapMid.length_seg g.X No3q NqX
  have hx4' : x4 = g.pp + (markStart w (j+4) - g.raw) := hx4
  clear sp0 sp1 dz2 s2 sp3 sp4 z1 z2 z3 z4 hx1 hx3 hx4 ho3 he3 hl hpw lo hi start stop ld dp pe
  have iwl (x : Wd m) : (inverseWord s x).length = x.length := winv_length _ _
  have iwa (x y : Wd m) : inverseWord s (x ++ y) = inverseWord s y ++ inverseWord s x :=
    winv_append _ _ _
  obtain ⟨U, hU⟩ : ∃ U, U = inverseWord s (g.X.drop (x4 + w.mark.length)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = inverseWord s (seg g.X e3 (x4 + w.mark.length)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = inverseWord s (w.a₀ ++ w.a₁) := ⟨_, rfl⟩
  have droot : d ∈ (ctxR s.val).Root := by rw [hd]; exact ax.root_inv _ pat.root
  have dpow : GapMid.pw d 11 = inverseWord s (seg g.X o3 e3) := by
    rw [hd, power]; exact (GapMid.winv_pw _ _ _).symm
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = inverseWord s (g.X.drop o3) := ⟨_, rfl⟩
  have hZdef : Z = U ++ F ++ GapMid.pw d 11 := by
    rw [hZ, dropo3, hU, hF, dpow]; simp only [iwa, List.append_assoc]
  have Zlen : Z.length = g.X.length - o3 := by rw [hZ, iwl, List.length_drop]
  have Ulen : U.length = g.X.length - (x4 + w.mark.length) := by rw [hU, iwl, List.length_drop]
  have Zc : commonR c = Z ++ inverseWord s ((g.X.take o3).drop c.d) := by
    rw [commonR_eq c, dropd, hZ]; exact iwa _ _
  have hXZ : inverseWord s g.X = Z ++ inverseWord s (g.X.take o3) := by
    conv_lhs => rw [← List.take_append_drop o3 g.X]
    rw [iwa, hZ]
  obtain ⟨r, hW⟩ := right_common c odd floor tight pos f
  have hW2 : f.W = Z ++ (inverseWord s ((g.X.take o3).drop c.d) ++ r) := by
    rw [hW, Zc, List.append_assoc]
  have markPow : GapMid.pw d 11 <:+: inverseWord s w.mark := by
    have := S47.winv_infix (ctxR s.val).inv
      (show GapMid.pw (w.a₀ ++ w.a₁) 11 <:+: w.mark from ⟨L1, R1, hJ⟩)
    rw [GapMid.winv_pw] at this
    rw [hd]; exact this
  have msep : (ctxR s.val).Sep (inverseWord s w.mark) :=
    ⟨GapMid.pw d 11, d, droot, ⟨11, List.infix_refl _⟩, markPow, by rw [length_pw]; exact le_rfl⟩
  have F0 : U ++ inverseWord s w.mark <+: U ++ F := by
    rw [hF, seg4, iwa (seg g.X e3 x4) w.mark]
    exact (List.prefix_append_right_inj U).mpr (List.prefix_append _ _)
  have sepF : (ctxR s.val).Sep F := by
    refine ⟨GapMid.pw d 11, d, droot, ⟨11, List.infix_refl _⟩, ?_, by rw [length_pw]; exact le_rfl⟩
    rw [hF, seg4, iwa (seg g.X e3 x4) w.mark]
    exact markPow.trans (List.prefix_append _ _).isInfix
  have scanI := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX g)
  have HX := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81≤n; linarith) scanI
  have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-116+81≤n; linarith)
    (⟨factor_W_can f floor, Wb⟩ : f.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-116))
  have occI : (ctxR s.val).LongOcc 58 (inverseWord s g.X) (inverseWord s S) (inverseWord s u)
      (inverseWord s P) := longOcc_winv ax on.1
  have hu : (inverseWord s S).length + (inverseWord s u).length ≤ U.length := by
    rw [iwl, iwl, Ulen]; exact hUl
  have hY : inverseWord s g.X = (inverseWord s S ++ inverseWord s u) ++
      inverseWord s (seg g.X g.qq P.length) ++ inverseWord s (seg g.X o3 g.qq) ++
      inverseWord s (seg g.X x1 o3) ++ inverseWord s (g.X.take x1) := by
    conv_lhs => rw [on.1.1, Pdec]
    simp only [iwa, List.append_assoc]
  have sh1 : S47.Short (ctxR s.val) 11 (inverseWord s (seg g.X g.qq P.length)) := by
    apply short_winv ax
    rcases bit with h0 | ⟨D, sd, hsub⟩
    · rw [h0]; exact short_nil ax 11 (by decide)
    · exact (S47.side_short ax sd).infix hsub
  have sh2 : S47.Short (ctxR s.val) 13
      (inverseWord s (seg g.X o3 g.qq) ++ inverseWord s (seg g.X x1 o3)) := by
    rw [← iwa, GapMid.seg_append g.X N1 No3q NqX]
    exact short_winv ax shUpper
  have nf : ¬ (ctxR s.val).IsFrac (inverseWord s (seg g.X x1 o3)) := notFrac_winv ax nf0
  have farX := succ_beyond s.val floor hY HX occI sh1 sh2 nf
  have farX' : ∀ q, succOf (inverseWord s S).length
      (TState.ofWord (ctxR s.val) 58 (inverseWord s g.X)).labels = some q → Z.length ≤ q := by
    intro q su
    have h := farX q su
    rw [List.length_append, List.length_append, List.length_append, iwl, iwl, iwl, iwl,
      lseg1, lseg2] at h
    rw [Zlen, ← hSu]; exact h
  refine ⟨Wb, Or.inl ⟨?_, iso_of_far s.val floor hXZ hZdef sepF droot HX occI hu farX', ?_⟩⟩
  · have sh := shared_guard_end11 s.val floor (X := Z) (R := inverseWord s (g.X.take o3))
      (R' := inverseWord s ((g.X.take o3).drop c.d) ++ r) hZdef sepF droot
      (by rw [← hXZ]; exact HX) (by rw [← hW2]; exact HW) (by rw [← hXZ]; exact occI) hu
    rw [← hXZ, ← hW2] at sh
    exact sh
  · have pre : U ++ inverseWord s w.mark <+: f.W := by
      apply F0.trans
      rw [hW2, hZdef]
      exact ⟨GapMid.pw d 11 ++ (inverseWord s ((g.X.take o3).drop c.d) ++ r),
        by simp only [List.append_assoc]⟩
    exact near_of_pre s.val floor pre msep HW occW hu (fun q su => by
      obtain ⟨h1, h2⟩ := wsucc q su
      refine ⟨?_, h2⟩
      rw [List.length_append, iwl, Ulen, hU4, hx4']
      exact h1)

end BurnsideOdd.LayoutOrdinary
