import BurnsideOdd.Tau10.UnpreparedAndEmpty_eedge
import BurnsideOdd.Tau10.UnpreparedAndEmpty_eraw
import BurnsideOdd.Tau10.UnpreparedAndEmpty_epair

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RowConstruction WindowBranches L510 Sp12X

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private leaving from BurnsideOdd.Tau10.UnpreparedAndEmpty_clipleaves in
open private outer_before from BurnsideOdd.Tau10.UnpreparedAndEmpty_cliprows in
theorem counted_clip_excluded_at (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) (r : Bool) (e₁ e₂ : Wd m)
    (prot : ProtectedE row.a r (prepFront row.a.cuts e₁ e₂ (!r)))
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩)
    (cl : row.a.clipped (!r)) (manyD : 1<((row.a.arm r).marks w).card)
    (edgeData : ClipEdgeAt row r e₁ e₂) : False := by
  classical
  let := fbOrd m
  obtain ⟨i,mi,L,z,S,S',c,hc,l,d,U,many,pd,word,og,ofix,before,shared,lim,next⟩ := edgeData
  let o := !r
  let C := ctxR s.val
  let X := row.a.rawWord o
  let A := row.a.operand o
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have scan := EqualityRows.scanX row.a.cuts
  have H : C.WordHyp 53 X := by
    apply GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith)
    cases r
    · simpa only [X,o,Layout.rawWord,Bool.not_false,ite_true,ctxR_winv] using
        GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) scan
    · exact scan
  have can : A∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact inverse_fixed row.a odd floor
    · exact row.a.ops.fixedA
  obtain ⟨H',empty⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor can
  have raw := prepared_raw_edge floor row.toRealizedRow e key slots r manyD mi og before (lim false)
  have fixed (q) (su : succOf L.length (TState.ofWord C 53 A).labels=some q) :
      ¬(TState.ofWord C 53 A).EssNonIso C L.length q := by
    rcases next q su with eq|later
    · subst q
      exact four_tests floor H' ofix (prepared_pair_square odd floor row.toRealizedRow e key slots r prot mi og ofix before (succOf_mem _ su)) su
    · exact later.2
  obtain ⟨W,J,J',hs⟩ := shared
  have el : (TState.ofWord C 53 X).labels=W++J := hs.e₁
  have er : (TState.ofWord C 53 A).labels=W++J' := hs.e₂
  have live := live_pair row.a ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key))
  obtain ⟨P,u,R,D,on,cut,_⟩ := facing_at_cut row.a floor (original_p row.a (empty_data row.toRealizedRow e key).1) o (live _)
  have clen := congrArg List.length cut
  simp only [List.length_take,List.length_append] at clen
  have outer := outer_before row.a o cl
  have ci := mark_coords row.a o mi
  have pos := mark_pos w
  have edge := arm_edge row.a live o
  have endP : P.length+u.length<(armPrefix row.a o).length := by omega
  have pvis : P.length<(readerMark row.a o i).hi := by omega
  have atP : OccAt C 53 X P.length u := ⟨P,R,on.1,rfl⟩
  have oldmem := atP.mem_labels ax H
  have pl : P.length≤L.length := by
    by_contra! later
    exact pvis.not_ge (lim false _ u atP later)
  have sorted := TState.ofWord_sorted ax H
  rw [el] at oldmem sorted
  have pm : P.length∈W := (List.mem_append.mp oldmem).resolve_right fun t =>
    (List.pairwise_append.mp sorted).2.2 _ hs.ha _ t |>.not_ge pl
  obtain ⟨⟨V,hv⟩,⟨V',hv'⟩⟩ := arm_prefixes row.a o
  obtain ⟨R',oc'⟩ := L519.longOcc_common_prefix (R':=V') (hv ▸ on.1) endP
  obtain ⟨bound,_,_⟩ := thr_ok (by decide : 4≤10) (by omega : 32*10+14≤n)
  have eq := marked_prefix ax bound H H' on.1 (hv' ▸ oc') el er pm hs.side
    (fun x xw q nq su => by
      obtain rfl := leaving sorted hs.ha hs.last xw nq (el ▸ su)
      exact raw q su)
    (fun x xw q nq su => by
      obtain rfl := leaving (er ▸ TState.ofWord_sorted ax H') hs.ha hs.last xw nq (er ▸ su)
      exact fixed q su)
  have no := eq.mp on.2
  change P.length∈(ctxR s.val).canCfgW (5*10+3) (thr n 10) mSeq (tieCR s.val A) A at no
  rw [empty] at no
  exact List.not_mem_nil no

theorem counted_clip_excluded (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true)
    (key : (row.kind,Budget.tuple row.b)=(.E,0,2,2,1,0,6)) : False := by
  obtain ⟨r,e₁,e₂,prot,slots,cl,edgeData⟩ := counted_edge odd floor row key
  have sum := (congrArg (fun q : Tuple => q.2.2.2.2.2) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.2.2.2) key)
  change net row.trims false+net row.trims true=6 at sum
  have cap := row.armCap (!r)
  have card := net_add_debit row.a row.trims r
  have manyD : 1<((row.a.arm r).marks w).card := by
    cases r <;> simp only [Bool.not_false,Bool.not_true] at cap <;> split_ifs at cap <;> omega
  exact counted_clip_excluded_at odd floor row 2 key r e₁ e₂ prot slots cl manyD edgeData

theorem e_twoClips (odd : n%2=1) (floor : 377≤n) : ELeaf10X m n (.E,0,2,2,1,0,6) :=
  fun _ _ _ row key => counted_clip_excluded odd floor row key

end BurnsideOdd.TenRows.UnpreparedAndEmpty
