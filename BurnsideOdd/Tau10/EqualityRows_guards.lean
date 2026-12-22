import BurnsideOdd.Tau10.EqualityRows_edges

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71d GapMid RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem raw_not_fraction {p} (r : RealizedRow w p) (floor : 377≤n)
    {c : Wd m} (hc : c ∈ (ctxR s.val).Root) :
    ¬ FracPower c (seg r.a.cuts.X r.a.cuts.pp r.a.cuts.qq) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  obtain ⟨i,early,lo,hi⟩ := r.rawFour
  obtain ⟨U,W,frame,off⟩ := CoreWide.block_of_midWide s.val _ (N:=9) w.kr
    w.pre.2.1.1.length_pos w.pre.2.2.2.1
  change U.length = w.q+w.kr%w.V.length at off
  obtain ⟨S,word,pos⟩ := CoreWide.core_word frame pat.eq (j:=i) (K:=3) (by omega)
  have read := GapMid.seg_eq word
  rw [pos,List.length_rotate,off] at read
  have edge : start w i + (Pat (w.V.rotate w.kr) w.mark 3).length =
        start w (i+3)+w.mark.length := by
    simp only [start,length_pat,List.length_rotate,Nat.add_mul]; omega
  change seg (output w) (start w i) (start w i+(Pat (w.V.rotate w.kr) w.mark 3).length) = _ at read
  rw [edge] at read
  have sub := seg_sub (output w) lo hi
  rw [read,r.a.copy] at sub
  intro frac
  have bound := S71b.frac_window_lt_two ax pat.prim pat.notRoot pat.root
    (k:=0) (by simpa using pat.powY) hc (pat.frac 3) (S47.frac_sub frac sub)
  rw [length_pat] at bound
  omega

theorem live_edits {p} (r : RealizedRow w p) (full : Full r.b) :
    (¬ r.a.clipped false → r.a.cuts.sL ≠ [] ∧ 0 < r.a.edits.gap) ∧
    (¬ r.a.clipped true → r.a.cuts.sR ≠ [] ∧ r.a.edits.gap < (labels r.a.cuts).length) := by
  obtain ⟨e,_⟩ := facing_equality r full
  constructor
  · intro clip
    have len := e false
    have nonempty : r.a.cuts.sL ≠ [] := by
      intro nil
      simp [facing,Layout.span,ProductCuts.raw,Span.live,bit,clip,nil] at len
    exact ⟨nonempty,Nat.pos_of_ne_zero (fun h => nonempty (r.a.edits.beginning h).2.1)⟩
  · intro clip
    have len := e true
    have nonempty : r.a.cuts.sR ≠ [] := by
      intro nil
      have eq := r.a.endSide
      rw [nil,List.length_nil,Nat.add_zero] at eq
      simp [facing,Layout.span,Span.live,bit,clip,eq] at len
    exact ⟨nonempty,lt_of_le_of_ne r.a.edits.bound (fun eq => nonempty (r.a.edits.ending eq).1)⟩

theorem left_guard {p} (r : RealizedRow w p) (h : Full r.b) (nc : ¬r.a.clipped false) :
    ∃ P u S e, Turned s.val (tieCR s.val) r.a.cuts.X P u S ∧
      (ctxR s.val).Side e ∧ P.length+u.length+e.length = r.a.cuts.pp ∧
      S=e++r.a.cuts.X.drop r.a.cuts.pp := by
  obtain ⟨P,u,S,e,on,side,spell⟩ := r.a.edits.leftLanding.resolve_right
    (fun h' => ((live_edits r h).1 nc).1 h'.1)
  have size := congrArg List.length on.1.1
  rw [spell] at size
  simp only [List.length_append,List.length_drop] at size
  have bounds := r.a.cuts.win.1.2.2.2.1.2.1.1
  exact ⟨P,u,S,e,on,side,by have := bounds.2.2.1; have := bounds.2.2.2.1; omega,spell⟩

theorem right_guard {p} (r : RealizedRow w p) (floor : 377≤n) (h : Full r.b)
    (nc : ¬r.a.clipped true) :
    ∃ P u S, Turned s.val (tieCR s.val) r.a.cuts.X P u S ∧ r.a.cuts.qq ≤ P.length ∧
      SideBit s.val (seg r.a.cuts.X r.a.cuts.qq P.length) := by
  obtain ⟨P,u,S,on,old,cut⟩ := r.a.edits.rightLanding.resolve_right
    (fun h' => ((live_edits r h).2 nc).1 h'.1)
  have before : r.a.cuts.pp < P.length := by
    by_contra! late
    rcases cut with left | ⟨_,_,c,hc,frac⟩
    · obtain ⟨i,_,low,high⟩ := r.rawFour
      have := mark_positive (w:=w)
      have ord := marks_order (w:=w) (show i < i+3 by omega)
      unfold ProductCuts.rawEnd at high
      omega
    · exact raw_not_fraction r floor hc (S47.frac_sub frac (seg_sub _ late le_rfl))
  exact ⟨P,u,S,on,old before⟩

theorem return85 (odd : n%2=1) (floor : 377≤n) {A W : Wd m} {q : ℚ}
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (turn : turnR (ctxR s.val) A W q) (big : 11≤q)
    (scan : W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-85)) : canRw s.val (tieCR s.val) W=A := by
  let T := s.val
  have H := N37.hyp_tieCRB T (by decide) (by omega) odd s.property.1
  obtain ⟨bound,fix⟩ := (N37.S.S71c.memCan_iff_H T (tieCR T) (T.dec (k+1))
    H (by decide) (by omega) s.property.1).mp can
  have sc : A ∈ S47.SCan (ctxR T) ((n:ℚ)-85) := S47.scan_mono (by norm_num <;> linarith) bound
  have corr := tieCorrEx_tieCR_done T (by decide) (by omega) odd s.property.1 (by omega)
  have step := prop520_mu2_ex T (tieCR T) (by decide) (by omega) corr
    (by norm_num; exact sc) (by norm_num; exact scan) turn (by norm_num; exact big)
  exact step.symm.trans fix

end

end BurnsideOdd.TenRows.EqualityRows
