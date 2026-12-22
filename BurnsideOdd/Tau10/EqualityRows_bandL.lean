import BurnsideOdd.Tau10.EqualityRows_guard_band

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind S71 S71c S71d GapMid WindowBranches S47h RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private bd0 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem band_clip_L (r : RealizedRow w true) (floor : 377≤n) (clip : r.a.clipped false)
    (many : 2≤net r.trims false) {j v : ℕ} (sp : Cross w (r.a.arm false).hi j)
    (dv : v∈grid w) (apart : j+2≤v)
    (endr : start w v+w.mark.length≤r.a.cuts.rawEnd)
    {W Co T T' P : Wd m} (ex : r.a.cuts.X=Co++T) (ew : W=Co++T')
    (toco : rawPos r.a (start w v+w.mark.length)≤Co.length) (pre : P.length≤r.a.cuts.pp) :
    ClipRest s r.a.cuts.X W Co P := by
  obtain ⟨h,mem,unt⟩ := untouched r false clip many
  obtain ⟨gh,lo,hi⟩ := Finset.mem_filter.mp mem
  obtain ⟨gj,sj,ej⟩ := sp
  have window : stop w=w.q+10*w.V.length := rfl
  have mw := mark_positive (w:=w)
  have μ := mark_width (w:=w)
  have ⟨pq,qX,_,_⟩ := raw_coordinates r.a.cuts
  have R : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
  have c : r.a.cuts.raw<w.q := clip.1
  have ol : (r.a.arm false).lo=w.q := by
    change visible w (r.a.bd 0)=_;rw [bd0];unfold visible;omega
  change (r.a.arm false).lo≤start w h at lo
  change start w h+w.mark.length≤(r.a.arm false).hi at hi
  change (r.a.arm false).lo+r.trims.outer false≤start w h at unt
  have org : r.a.armOrigin false=rawPos r.a w.q := by simp [Layout.armOrigin,ol,rawPos]
  have hj : h<j := by
    by_contra! bad
    have := Nat.mul_le_mul_right w.V.length bad
    unfold start at hi ej;omega
  have gap := marks_order (w:=w) hj
  have skipped := Nat.mul_le_mul_right w.V.length apart
  rw [Nat.add_mul] at skipped
  have dist : start w j+2*w.V.length≤start w v := by unfold start;omega
  have fit : start w v+w.mark.length≤stop w := (Finset.mem_filter.mp dv).2
  rw [ol] at lo unt
  have rt := Loc4.patD_rotV s.val (hyps s.val (by omega) (by decide) (by omega)).1 w.pre.2.1 w.pre.2.2.1
  have read (t) (gt : t∈grid w) (en : start w t+w.mark.length≤r.a.cuts.rawEnd) :
      seg r.a.cuts.X (rawPos r.a (start w t)) (rawPos r.a (start w t)+w.mark.length)=w.mark := by
    have lb : r.a.cuts.raw≤start w t := by unfold start;omega
    have e := raw_read r.a lb (Nat.le_add_right ..) en
    have ar : rawPos r.a (start w t+w.mark.length)=rawPos r.a (start w t)+w.mark.length := by unfold rawPos;omega
    rwa [ar,r.reads t gt] at e
  apply guard_band (M:=w.mark) floor ex ew rt.root rt.pow (Q:=rawPos r.a w.q) (U:=rawPos r.a (start w h))
    (B:=rawPos r.a (start w j)) (E:=rawPos r.a (start w v+w.mark.length)) (v:=w.V.length)
    (by unfold rawPos;omega) mw (by unfold rawPos;omega) (by unfold rawPos;omega)
    (by unfold rawPos;omega) toco (read _ gh (by omega)) (read _ gj (by omega))
  · intro a b l ab t
    unfold rawPos at l t
    exact (stream_facts floor r.hypotheses.1 (by omega) ab (by omega)
      (by unfold rawCut;omega) (by unfold rawCut;omega)).1
  · intro a b l ab t
    unfold rawPos at l t
    exact (stream_facts floor r.hypotheses.1 (by omega) (by omega) (by omega)
      (by unfold rawCut;omega) (by unfold rawCut;omega)).2 (by omega)
  · intro i u occ iQ
    apply outer_limits r clip (show OccAt _ 53 (r.a.rawWord false) i u from occ) (org ▸ iQ)
    · rw [org];unfold rawPos;omega
    · rw [org];unfold rawPos Span.size;rw [ol];omega

end

end BurnsideOdd.TenRows.EqualityRows
