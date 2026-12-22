import BurnsideOdd.Tau10.SlackRows_housed_frame

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem housed_two_clip (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (both : ∀ d,r.a.clipped d) (used : r.a.middleHousing=1)
    (h : PrepInput r.a.cuts r.a.ops) (ord : SlackRows.Ordinary r h) : False := by
  obtain ⟨c,on,ne,_,fl,fr,_,_⟩ := ordinary_faces r key odd floor h ord
  obtain ⟨v,hv,pos,band,vl,vr⟩ := donor_frame r key odd floor both used on
  let tight := r.hypotheses.1
  obtain ⟨sl,sr⟩ := band_scans c odd floor tight pos band fl fr
  obtain ⟨ca,cb,_⟩ := c.selected
  obtain ⟨_,_,lx,ly⟩ := c.seam_lengths floor tight pos
  have count := two_clip_counts r key odd floor both
  have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
  have gv := (Finset.mem_filter.mp hv).1
  rcases incident_gap r key (by simpa only [sp] using ne) (by rw [sp]) hv with ⟨j,jc,jv⟩|⟨j,jc,jv⟩
  · obtain ⟨P,u,S,E,turn,_,_,loc,keep⟩ := SlackRows.left_guard r key
    obtain ⟨_,ew⟩ := left_common c odd floor tight pos fl
    apply clip_conflict85 floor (scanX _) sl (commonL_X c) ew (factor_return85 fl odd floor ca lx sl) turn keep
    exact band_clip_L r floor (both false) (count false).1.ge jc gv jv
      ((Finset.mem_filter.mp gv).2.trans (both true).2.le) (commonL_X c) ew (by rwa [commonL_len]) (by omega)
  · obtain ⟨P,u,S,turn,loc,keep⟩ := reflected_guard r key floor
    obtain ⟨_,ew⟩ := right_common c odd floor tight pos fr
    have sx := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX r.a.cuts)
    have bound : 11*c.reflectedRoot.length≤(inverseWord s c.y).length := by
      simpa [EqualityRows.Ordinary.reflectedRoot,inverseWord,winv_length] using ly
    apply clip_conflict85 floor sx sr (commonR_X c) ew (factor_return85 fr odd floor (ordinary_inverse_can odd floor cb) bound sr) turn keep
    exact band_clip_R r floor (both true) (count true).1.ge jc gv jv
      ((both false).1.le.trans (by unfold start;omega)) (commonR_X c) ew
      (by rw [commonR_eq,inverseWord,winv_length,List.length_drop];omega) loc

theorem two_clip_remaining (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (row : (r.kind,Budget.tuple r.b)=(.P,0,2,2,2,1,4)) :
    r.a.middleHousing=0 ∧ ∃ h, SlackRows.Ordinary r h := by
  classical
  have key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack := by simp [ledger,row]
  have ec := congrArg (fun t : Family × Tuple => t.2.2.1) row
  change r.b.clips=2 at ec
  have cnt := congrArg (fun t : Tuple => t.2.1) r.counts
  change r.b.clips=bit (r.a.clipped false)+bit (r.a.clipped true) at cnt
  have both : ∀ d,r.a.clipped d := by
    intro d
    by_cases l : r.a.clipped false <;> by_cases g : r.a.clipped true <;>
      simp_all [bit] <;> cases d <;> assumption
  obtain ⟨h,o|f⟩ := spellings r key
  · refine ⟨?_,h,o⟩
    by_contra! used
    have b := r.housingBound
    have := (parameters r key).2.2.2.2.1
    exact housed_two_clip r key odd floor both (by omega) h o
  · exact False.elim (two_clip_forward r key odd floor both h f)

end BurnsideOdd.TenRows.SlackRows
