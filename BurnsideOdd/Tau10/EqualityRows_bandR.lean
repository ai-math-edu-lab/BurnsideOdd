import BurnsideOdd.Tau10.EqualityRows_guard_band

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind S71 S71c S71d GapMid WindowBranches S47h RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem band_clip_R (r : RealizedRow w true) (floor : 377≤n) (clip : r.a.clipped true)
    (many : 2≤net r.trims true) {j v : ℕ} (sp : Cross w (r.a.arm true).lo j)
    (dv : v∈grid w) (apart : v+2≤j)
    (beginR : r.a.cuts.raw≤start w v)
    {W Co T T' P : Wd m} (ex : inverseWord s r.a.cuts.X=Co++T) (ew : W=Co++T')
    (toco : r.a.cuts.X.length-rawPos r.a (start w v)≤Co.length)
    (pre : P.length≤r.a.cuts.X.length-r.a.cuts.qq) :
    ClipRest s (inverseWord s r.a.cuts.X) W Co P := by
  obtain ⟨h,mem,unt⟩ := untouched r true clip many
  obtain ⟨gh,lo,hi⟩ := Finset.mem_filter.mp mem
  obtain ⟨gj,sj,ej⟩ := sp
  have window : stop w=w.q+10*w.V.length := rfl
  have mw := mark_positive (w:=w)
  have μ := mark_width (w:=w)
  have ⟨pq,qX,_,_⟩ := raw_coordinates r.a.cuts
  have R : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
  have c : stop w<r.a.cuts.rawEnd := clip.2
  have ol : (r.a.arm true).hi=stop w := by
    change visible w (r.a.bd 6)=_;rw [bd6];unfold visible;have : w.q≤stop w := Nat.le_add_right ..;omega
  change (r.a.arm true).lo≤start w h at lo
  change start w h+w.mark.length≤(r.a.arm true).hi at hi
  change start w h+w.mark.length≤(r.a.arm true).hi-r.trims.outer true at unt
  let invAt (p : ℕ) := r.a.cuts.X.length-rawPos r.a p
  have org : r.a.armOrigin true=invAt (stop w) := by simp [invAt,Layout.armOrigin,ol,rawPos]
  have jh : j<h := by
    by_contra! bad
    have := Nat.mul_le_mul_right w.V.length bad
    unfold start at lo sj;omega
  have gap := marks_order (w:=w) jh
  have skipped := Nat.mul_le_mul_right w.V.length apart
  rw [Nat.add_mul] at skipped
  have dist : start w v+2*w.V.length≤start w j := by unfold start;omega
  have low : w.q≤start w v := by unfold start;omega
  rw [ol] at hi unt
  have iwl (t : Wd m) : (inverseWord s t).length=t.length := winv_length _ _
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have rt := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have pow : GapMid.pw (inverseWord s (w.a₀++w.a₁)) 10 <:+: inverseWord s w.mark := by
    rw [←GapMid.winv_pw];exact S47.winv_infix _ rt.pow
  have read (t) (gt : t∈grid w) (lb : r.a.cuts.raw≤start w t) :
      seg (inverseWord s r.a.cuts.X) (invAt (start w t+w.mark.length))
        (invAt (start w t+w.mark.length)+(inverseWord s w.mark).length)=inverseWord s w.mark := by
    have fit : start w t+w.mark.length≤stop w := (Finset.mem_filter.mp gt).2
    have e := raw_read r.a lb (Nat.le_add_right ..) (fit.trans c.le)
    have hh : invAt (start w t+w.mark.length)+w.mark.length≤r.a.cuts.X.length := by dsimp [invAt,rawPos];omega
    rw [iwl,seg_winv _ _ (Nat.le_add_right ..) hh]
    rw [r.reads t gt] at e
    congr 1
    convert e using 2 <;> dsimp [invAt,rawPos] <;> omega
  apply guard_band (M:=inverseWord s w.mark) floor ex ew (ax.root_inv _ rt.root) pow (Q:=invAt (stop w))
    (U:=invAt (start w h+w.mark.length)) (B:=invAt (start w j+w.mark.length)) (E:=invAt (start w v))
    (v:=w.V.length) (by dsimp [invAt,rawPos];omega) (by rwa [iwl])
    (by dsimp [invAt,rawPos];omega) (by rw [iwl];dsimp [invAt,rawPos];omega)
    (by rw [iwl];dsimp [invAt,rawPos];omega) toco (read _ gh (by omega)) (read _ gj (by omega))
  · intro a b l ab t
    dsimp [invAt,rawPos] at l t
    rw [seg_winv _ _ ab (by omega)]
    exact LayoutOrdinary.short_winv ax (stream_facts floor r.hypotheses.1 (by omega) (by omega) (by omega)
      (by unfold rawCut;omega) (by unfold rawCut;omega)).1
  · intro a b l ab t
    dsimp [invAt,rawPos] at l t
    rw [seg_winv _ _ (by omega) (by omega)]
    apply LayoutOrdinary.notFrac_winv ax
    exact (stream_facts floor r.hypotheses.1 (by omega) (by omega) (by omega)
      (by unfold rawCut;omega) (by unfold rawCut;omega)).2 (by omega)
  · intro i u occ iQ
    have oc : OccAt (ctxR s.val) 53 (r.a.rawWord true) i u := by
      simpa [Layout.rawWord,inverseWord,ctxR_winv] using occ
    apply outer_limits r clip oc (org ▸ iQ)
    · rw [org];dsimp [invAt,rawPos];omega
    · rw [org];unfold Span.size;rw [ol];dsimp [invAt,rawPos];omega

end

end BurnsideOdd.TenRows.EqualityRows
