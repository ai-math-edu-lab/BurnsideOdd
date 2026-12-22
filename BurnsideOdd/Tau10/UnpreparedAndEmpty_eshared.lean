import BurnsideOdd.Tau10.UnpreparedAndEmpty_eanchor
import BurnsideOdd.Tau10.UnpreparedAndEmpty_anchor_successor

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71c S71d GapMid RowConstruction WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem prepared_shared (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) {e₁ e₂ : Wd m}
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩) (r : Bool) (prot : ProtectedE row.a r (prepFront row.a.cuts e₁ e₂ (!r))) (anch : ¬row.a.clipped (!r))
    (pos : (!r)=true → row.a.cuts.qq≤(labels row.a.cuts).getD row.a.edits.gap 0) :
    ∃ P z S, Turned s.val (tieCR s.val) (row.a.rawWord (!r)) P z S ∧
      P.length+z.length≤outsideCut row.a (!r) ∧
      S47.Short (ctxR s.val) 10 (seg (row.a.rawWord (!r)) (P.length+z.length) (outsideCut row.a (!r))) ∧
      SharedGuard row.a (!r) P.length := by
  obtain ⟨i,gi,sp,c,hc,l,d,U,v,pre,h,post,b,back,J,tail,rest,many,_,_,word,turn,ret,_,bl,low,high,raw,stored,ind⟩ :=
    prot false (by simp)
  let o := !r
  let C := ctxR s.val
  let M := if o then FreeGroup.invRev w.mark else w.mark
  change row.a.rawWord o=J++M++tail at raw
  change pre=J++M++rest at stored
  obtain ⟨endH,pr,P,z,a,vz,N,t,Z,B,L,g,V,ht,ha,cv,tr,one,des,spell,before,atH,bf,short⟩ :=
    prepared_anchor_site floor row e key slots o anch gi (by cases r <;> exact sp) pos
  let H := GapMid.pw t 10
  have oh : (P++z++N)++H <+: row.a.rawWord o := ⟨Z,by simpa only [H,List.append_assoc] using tr.1.1.symm⟩
  have length : (readerMark row.a o i).hi≤J.length+M.length := by
    rw [ind];cases r <;> simp [o,M,readerMark] <;> omega
  have sub : (P++z++N)++H <+: J++M := List.prefix_of_prefix_length_le oh (raw ▸ List.prefix_append _ _)
    (by rw [atH,List.length_append];exact pr.trans length)
  obtain ⟨Y,spellJ⟩ := sub
  let G := Y++rest
  have rpre : pre=P++z++N++H++G := by rw [stored,←spellJ];simp only [G,List.append_assoc]
  have live := live_pair row.a ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key))
  have cut := (frame_cut row.a o anch (live _)).2
  have edge := arm_edge row.a live o
  have alive := live o
  have inside : P.length+z.length<(armPrefix row.a o).length := by
    change P.length+z.length≤outsideCut row.a o at bf
    unfold Span.size at edge
    omega
  have part : prepFront row.a.cuts e₁ e₂ o=armPrefix row.a o++prepSide e₁ e₂ o := by
    cases r <;> simp [o,prepFront,prepSide,armPrefix,slots,FreeGroup.invRev_append]
  obtain ⟨Jh,rp,hp,gh,sr,sh,front,wHat,hHat⟩ := guard_at_front odd floor row.a o part hc many word tr.1 inside
  have left : L++g <+: B := List.prefix_of_prefix_length_le
    (spell ▸ List.prefix_append _ V) ((List.prefix_append B H).trans (List.prefix_append _ Z))
    (by rw [List.length_append];exact before.le)
  obtain ⟨R,eqB⟩ := left
  have nz : R≠[] := by rintro rfl;simp only [List.append_nil] at eqB;rw [←eqB,List.length_append] at before;omega
  have suffix : V=R++H++Z := List.append_cancel_left (as:=L++g) (by
    rw [←spell,←eqB];simp only [H,List.append_assoc])
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have canX := EqualityRows.scanX row.a.cuts
  have scan : row.a.rawWord o ∈ S47.SCan C ((n:ℚ)-115) := by
    cases r
    · simpa only [o,Bool.not_false,Layout.rawWord,ite_true,ctxR_winv] using
        GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) canX
    · exact canX
  obtain ⟨a₀,ha₀,f,big⟩ := tr.1.2.2
  have lim := scan.2 a₀ ha₀ z ⟨P,_,tr.1.1.symm⟩ f
  have reserve : z.length+31*a₀.length≤n*a₀.length := by
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α:=ℚ) a₀.length] : (z.length:ℚ)+31*a₀.length≤(n:ℚ)*a₀.length)
  have ret' := ret
  rw [ret.hA,rpre] at ret'
  let tailH := Jh++(GapMid.pw c 80++d)++U
  have hh : prepFront row.a.cuts e₁ e₂ o++(GapMid.pw c 80++d)++U=P++z++tailH := by
    rw [front];simp only [tailH,List.append_assoc]
  obtain ⟨_,same⟩ := square_hats ax rfl rfl floor ht ret' hh
    (by change (n-101)*b.length<h.length;rwa [bl]) (by change h.length<(n-60)*b.length;rwa [bl])
    ha₀ f (by omega) reserve des hHat suffix nz
  refine ⟨P,z,_,tr,bf,short,physical_shared odd floor row.a o tr.1 inside ⟨_,L,rp,g,V,sr,?_,des,same.symm ▸ wHat⟩⟩
  rw [word,front];simp only [List.append_assoc]

open Loc4 in
theorem prepared_successor (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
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
  have live := live_pair row.a ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key))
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
