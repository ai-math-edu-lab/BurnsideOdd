import BurnsideOdd.Tau10.SlackRows_endpoint_right_end

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71c S71d GapMid EqualityRows RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem vacant_excluded (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) (loc : ¬r.a.clipped true → NextBound r.a) : False := by
  have anch := vacant_right_clip r key odd floor vac
  obtain ⟨c,a,e,f,i,on,pre,grid,_,fit,seed,high⟩ := vacant_right_factor r key odd floor vac
  obtain ⟨h,ord⟩ := only_ordinary r key odd floor
  obtain ⟨c',on',ne,_⟩ := ordinary_faces r key odd floor h ord
  have mid : r.a.p.ordinary≠[] := by change r.a.p=_ at on';simpa only [on'] using ne
  obtain ⟨nd,all⟩ := vacant_right_cuts r key vac mid
  obtain ⟨q,Q,b,word,mx,_,hb,fr,_,big,_,_,_,inv⟩ := high
  have sl := congrArg (fun z : List (Option ℕ) => z[3]?) grid
  have hit : r.a.firstSplit (i+3)=some (visible w (r.a.bd 5)) := by simpa [innerCuts] using sl
  have bm : visible w (r.a.bd 5)∈innerCuts r.a := by simp [innerCuts]
  obtain ⟨i',gi',hit',low,_⟩ := vacant_raw_marks r key vac _ bm
  have cross {j} (eq : r.a.firstSplit j=some (visible w (r.a.bd 5))) :
      start w j<visible w (r.a.bd 5) ∧ visible w (r.a.bd 5)<start w j+w.mark.length := by
    simpa using List.find?_some (show (r.a.ordered.map Span.hi).find? _=some _ from eq)
  have same : i+3=i' := by
    have a := cross hit;have b := cross hit'
    rcases lt_trichotomy (i+3) i' with lt|eq|gt
    · have := marks_order (w:=w) lt;omega
    · exact eq
    · have := marks_order (w:=w) gt;omega
  subst i'
  let I := e.back++c.center++e.front
  let rev := inverseWord s
  have orig : r.a.cuts.X=e.left++I++e.right := a.word.trans (by rw [e.nearX,e.farX];simp only [I,List.append_assoc])
  have revX := congrArg rev orig
  simp only [rev,inverseWord,winv_append] at revX
  have lp : rev e.right <+: rev r.a.cuts.X := ⟨rev I++rev e.left,by simpa only [List.append_assoc] using revX.symm⟩
  have size := congrArg List.length orig
  have near := congrArg List.length (pre.symm.trans e.nearX)
  simp only [I,List.length_append] at size near
  have slen : (rev e.right).length=e.right.length := winv_length ..
  apply right_end r key odd floor anch (loc anch) nd all c on f ⟨gi',cross hit⟩ low seed _ _ lp word mx hb fr big inv
  · rw [slen];simp only [List.length_append] at fit;omega
  · rw [slen];change _≤r.a.cuts.X.length-(c.armL.length+c.sideL.length+c.center.length)
    simp only [EqualityRows.Ordinary.armL,EqualityRows.Ordinary.center,List.length_append] at near size ⊢;omega

end BurnsideOdd.TenRows.SlackRows
