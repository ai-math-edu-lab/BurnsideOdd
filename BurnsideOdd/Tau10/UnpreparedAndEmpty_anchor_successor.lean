import BurnsideOdd.Tau10.UnpreparedAndEmpty_visible_rows
import BurnsideOdd.Tau10.UnpreparedAndEmpty_pair

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RowConstruction WindowBranches Loc4

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem visible_successor (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    {r : Bool} (anch : ¬row.a.clipped (!r)) (gv : VisibleGuard row.a r) :
    let C := ctxR s.val
    let X := row.a.rawWord (!r)
    let A := row.a.operand (!r)
    let st := TState.ofWord C 53 A
    ∃ P u S T q v v' B D, Turned s.val (tieCR s.val) X P u S ∧ C.LongOcc 53 A P u T ∧
      P.length+u.length≤outsideCut row.a (!r) ∧
      S47.Short C 10 (seg X (P.length+u.length) (outsideCut row.a (!r))) ∧
      succOf P.length st.labels=some q ∧ st.Side C [q] P.length v B ∧ st.Side C [] P.length v' D ∧
      v.length<v'.length := by
  let o := !r
  let X := row.a.rawWord o
  let C := ctxR s.val
  obtain ⟨P,u,S,tr,bf,side,W,J,J',shared⟩ := gv
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have live := live_pair row.a (ar.symm.trans (unprepared_tally row).2.1)
  have scan : X∈S47.SCan C ((n:ℚ)-115) := by
    cases r
    · simpa only [X,o,Bool.not_false,Layout.rawWord,ite_true,ctxR_winv] using
        GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (EqualityRows.scanX row.a.cuts)
    · exact EqualityRows.scanX row.a.cuts
  have can : row.a.operand o∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact inverse_fixed row.a odd floor
    · exact row.a.ops.fixedA
  have cut := (frame_cut row.a o anch (live _)).2
  have edge := arm_edge row.a live o
  have alive := live o
  have inside : P.length+u.length<(armPrefix row.a o).length := by
    change P.length+u.length≤outsideCut row.a o at bf
    unfold Span.size at edge
    omega
  obtain ⟨⟨R,ex⟩,⟨R',ea⟩⟩ := arm_prefixes row.a o
  obtain ⟨T,occ⟩ := L519.longOcc_common_prefix (R':=R') (ex ▸ tr.1) inside
  have Hx := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  obtain ⟨p,far,sp,l,h,bound,short⟩ := four_frame row.a floor row.hypotheses.1 o anch (live _)
  let frame := Pat (turnedLap (w:=w) o) (turnedMark (w:=w) o) 3
  change seg X p (p+frame.length)=frame at sp
  have ts : (X.take p).length=p := by rw [List.length_take];change far≤X.length at bound;omega
  obtain ⟨gap,root,pat⟩ : ∃ gap root, PatD C (turnedLap (w:=w) o) (turnedMark (w:=w) o) gap root := by
    cases r
    · have h := patD_inv s.val ax (pattern (w:=w) floor)
      simp only [ctxR_winv] at h;exact ⟨_,_,h⟩
    · exact ⟨_,_,pattern floor⟩
  have iso : ∀ q, succOf P.length (TState.ofWord C 53 X).labels=some q →
      ¬(TState.ofWord C 53 X).EssNonIso C P.length q := by
    apply iso_raw10 s.val floor pat (L718.eq_of_seg sp (h.trans bound)) Hx tr.1 (by rw [ts];exact bf.trans l)
    rw [List.length_append,ts,←seg_append X bf (l.trans (Nat.le_add_right ..)) (h.trans bound)]
    exact side.append (short.infix (seg_sub _ le_rfl h))
  obtain ⟨q,γ,v,v',B,D,su,_,_,on,off,len,_⟩ := SlackRows.strict_at_guard odd floor scan can tr (ea ▸ occ) shared iso
  exact ⟨P,u,S,T,q,v,v',B,D,tr,ea ▸ occ,bf,side,su,on,off,len⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
