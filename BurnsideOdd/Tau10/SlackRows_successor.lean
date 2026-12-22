import BurnsideOdd.Tau10.SlackRows_shared

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71c S71d GapMid Loc4 Sp12U WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem vacant_isolated (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) (anch : ¬r.a.clipped false) (site : VacantSite r) :
    let C := ctxR s.val
    let X := r.a.cuts.X
    let A := r.a.ops.A
    ∃ P u S T W U V, Turned s.val (tieCR s.val) X P u S ∧ C.LongOcc 53 A P u T ∧
      SharedEnd ((TState.ofWord C 53 X).sys C) ((TState.ofWord C 53 A).sys C) W U V P.length ∧
      P.length+u.length≤r.a.cuts.pp ∧ S47.Short C 10 (seg X (P.length+u.length) r.a.cuts.pp) ∧
      ∀ q, succOf P.length (TState.ofWord C 53 X).labels=some q →
        ¬(TState.ofWord C 53 X).EssNonIso C P.length q := by
  obtain ⟨P,u,S,W,U,V,tr,shared,⟨T,occ⟩,bf,side⟩ := vacant_shared_guard r key odd floor vac anch site
  obtain ⟨p,far,sp,low,hi,bound,band⟩ := RowConstruction.four_frame r.a floor r.hypotheses.1 false anch (both_arms r key).1
  let X := r.a.cuts.X
  let Y := w.V.rotate w.kr
  let M := Pat Y w.mark 3
  change seg X p (p+M.length)=M at sp
  change r.a.cuts.pp≤p at low
  change p+M.length≤far at hi
  change far≤X.length at bound
  change S47.Short _ 12 (seg X r.a.cuts.pp far) at band
  have ts : (X.take p).length=p := by rw [List.length_take];omega
  have eq := L718.eq_of_seg sp (hi.trans bound)
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (EqualityRows.scanX r.a.cuts)
  have sh : S47.Short (ctxR s.val) 22 (seg X (P.length+u.length) (X.take p++M).length) := by
    rw [List.length_append,ts,←seg_append X bf (by omega) (by omega)]
    exact side.append (band.infix (seg_sub X le_rfl hi))
  exact ⟨P,u,S,T,W,U,V,tr,occ,shared,bf,side,RowConstruction.iso_raw10 s.val floor (RowConstruction.pattern (w:=w) floor) eq H tr.1 (by rw [ts];omega) sh⟩

theorem forward_isolated (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) :
    let C := ctxR s.val
    let X := r.a.cuts.X
    let A := r.a.ops.A
    ∃ P u S T W U V, Turned s.val (tieCR s.val) X P u S ∧ C.LongOcc 53 A P u T ∧
      SharedEnd ((TState.ofWord C 53 X).sys C) ((TState.ofWord C 53 A).sys C) W U V P.length ∧
      P.length+u.length≤r.a.cuts.pp ∧ S47.Short C 10 (seg X (P.length+u.length) r.a.cuts.pp) ∧
      ∀ q, succOf P.length (TState.ofWord C 53 X).labels=some q →
        ¬(TState.ofWord C 53 X).EssNonIso C P.length q := by
  obtain ⟨vac,anch⟩ := residual_forward r key odd floor h fw
  exact vacant_isolated r key odd floor vac anch (forward_site_data r odd floor h fw)

end BurnsideOdd.TenRows.SlackRows
