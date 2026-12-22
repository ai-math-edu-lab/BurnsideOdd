import BurnsideOdd.Tau10.EqualityRows_anchor_view

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem outward_guard {p} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b)
    {d : Bool} (nc : ¬r.a.clipped d) :
    ∃ P u S, Turned s.val (tieCR s.val) (r.a.rawWord d) P u S ∧
      P.length+u.length ≤ nearEdge r.a d ∧
      S47.Short (ctxR s.val) 10 (seg (r.a.rawWord d) (P.length+u.length) (nearEdge r.a d)) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨fw,_⟩ := r.a.cuts.win.1.2.2.2.1
  obtain ⟨_,_,_,_,scan,_⟩ := fw
  cases d
  · obtain ⟨P,u,S,e,on,side,b,spell⟩ := left_guard r full nc
    have eq := GapMid.seg_eq (show r.a.cuts.X=(P++u)++e++r.a.cuts.X.drop r.a.cuts.pp by
      calc _ = P++u++S := on.1.1
           _ = _ := by rw [spell];simp [List.append_assoc])
    simp only [List.length_append,b] at eq
    exact ⟨P,u,S,on,by change _≤r.a.cuts.pp;omega,eq ▸ S47.side_short ax side⟩
  · obtain ⟨P,u,S,on,ord,side⟩ := right_guard r floor full nc
    let inv := winv (ctxR s.val).inv
    have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
    have turned : Turned s.val (tieCR s.val) (inv r.a.cuts.X) (inv S) (inv u) (inv P) :=
      ⟨longOcc_winv ax on.1,by rw [show (inv S).length=S.length from winv_length ..]
                               exact (GapMid.turned_winv s.val (by decide) (by omega) H on.1).mp on.2⟩
    have sh : S47.Short (ctxR s.val) 10 (seg r.a.cuts.X r.a.cuts.qq P.length) := by
      rcases side with nil | ⟨D,old,h⟩
      · rw [nil];exact S47.short_nil ax (by decide)
      · exact (S47.side_short ax old).infix h
    have len := congrArg List.length on.1.1
    simp only [List.length_append] at len
    have sum : (inv S).length+(inv u).length=r.a.cuts.X.length-P.length := by simp [inv,winv_length];omega
    have sh' := LayLarge.short_winv s.val ax sh
    have pp := LayLarge.seg_winv (ctxR s.val).inv r.a.cuts.X (i:=r.a.cuts.X.length-P.length)
      (j:=r.a.cuts.X.length-r.a.cuts.qq) (by omega) (by omega)
    rw [show r.a.cuts.X.length-(r.a.cuts.X.length-r.a.cuts.qq)=r.a.cuts.qq by omega,
      show r.a.cuts.X.length-(r.a.cuts.X.length-P.length)=P.length by omega,ctxR_winv] at pp
    refine ⟨inv S,inv u,inv P,by simpa only [inv,ctxR_winv,Layout.rawWord,ite_true] using turned,?_,?_⟩
    · rw [sum];change _≤r.a.cuts.X.length-r.a.cuts.qq;omega
    · rw [sum];exact pp ▸ sh'

private theorem cleared (floor : 377≤n) {W u : Wd m} {g lo e : ℕ}
    (guard : OccAt (ctxR s.val) 53 W g u) (pos : g+u.length≤lo) (el : e≤W.length)
    (bounds : lo≤e) (side : S47.Short (ctxR s.val) 10 (seg W (g+u.length) lo))
    (stream : S47.Short (ctxR s.val) 12 (seg W lo e))
    (noIn : ∀ b v, OccAt (ctxR s.val) 53 W b v → b<e → e≤b+v.length → False)
    {b : ℕ} {v : Wd m} (occ : OccAt (ctxR s.val) 53 W b v) (starts : b<e) : b+v.length≤lo := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  rcases lt_trichotomy b g with bef|eq|aft
  · have := occ.lt_end ax (by change 11≤53;decide) guard bef;omega
  · subst b
    rw [occ.unique guard];exact pos
  · have en : b+v.length≤e := by by_contra! reaches;exact noIn b v occ starts reaches.le
    have short := side.append stream
    rw [GapMid.seg_append W pos bounds el,L718.seg_eq_win] at short
    obtain ⟨f,hf,frac,big⟩ := occ.root
    have price := WindowPrefix.guard_entry_bound10 s.val ax guard occ aft hf frac short en el
    change v.length < (11+(10+12))*f.length at price
    omega

open private prefix_guard from BurnsideOdd.Tau10.WindowLayout_guard in
theorem anchored_protection (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (full : Full r.b) {d : Bool} (nc : ¬r.a.clipped d) (other : ¬r.a.clipped (!d))
    (bar : FactorBarrier r.a d) (view : ArmView r.a d) (org : r.a.armOrigin d=nearEdge r.a d)
    (powers : TwoPowers (ctxR s.val) (seg (r.a.rawWord d) (nearEdge r.a d) (survivor r.a d).length)) :
    False := by
  let Z := r.a.rawWord d
  let A := r.a.operand d
  let L := survivor r.a d
  let o := nearEdge r.a d
  have ⟨lz,la⟩ := shared_arm r.a d
  have eqseg (b e) (le : e≤L.length) : seg Z b e=seg A b e := Sp12U.common_seg lz la le
  obtain ⟨P,u,S,turned,pre,side⟩ := outward_guard r floor full nc
  have scan : Z ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) := by
    obtain ⟨fw,_⟩ := r.a.cuts.win.1.2.2.2.1
    obtain ⟨_,_,_,_,sc,_⟩ := fw
    cases d
    · exact sc
    · simpa [Z,Layout.rawWord,ctxR_winv] using GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) sc
  have can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases d
    · exact r.a.ops.fixedA
    · simpa [A,Layout.operand,ctxR_winv] using PreparedLayout.can_winv s.val s.property.1 odd floor r.a.ops.fixedB
  have bounds : o≤L.length := by rw [←view.endAt,org];omega
  have pL : seg Z o L.length=L.drop o := by
    have h := Sp12U.common_seg (b:=o) lz (List.prefix_refl _) (le_refl L.length)
    change seg Z o L.length=seg L o L.length at h
    simpa [S71d.seg] using h
  change TwoPowers _ (seg Z o L.length) at powers
  rw [pL] at powers
  obtain ⟨a,ha,G,F,R,frame⟩ := powers
  let U := L.take o++F
  let mid := GapMid.pw a 10++G
  let B := U++mid++GapMid.pw a 10
  have split : B++R=L := by
    calc _ = L.take o ++ (F++(GapMid.pw a 10++G++GapMid.pw a 10)++R) := by simp [B,U,mid,List.append_assoc]
         _ = _ := by rw [frame,List.take_append_drop]
  have ub : o ≤ U.length := by simp [U,Nat.min_eq_left bounds]
  have both : U.length < B.length := by
    have := (S47.root_pos (hyps s.val (by omega) (by decide) (by omega)).1 ha)
    simp [B,mid,length_pw];omega
  have lenB : B.length≤L.length := (show B <+: L from ⟨_,split⟩).length_le
  have pg : P.length+u.length < L.length := by change _≤o at pre;omega
  have sideZ : S47.Short (ctxR s.val) 10 (seg Z (P.length+u.length) o) := side
  have thin : S47.Short (ctxR s.val) 12 (seg Z o L.length) := by
    dsimp only [o];rw [←org]; exact view.stream.infix (seg_sub _ le_rfl view.before)
  have guardA : ∃ S', (ctxR s.val).LongOcc 53 A P u S' := by
    obtain ⟨z,ez⟩ := lz
    obtain ⟨a,ea⟩ := la
    have h := turned.1
    rw [←ez] at h
    obtain ⟨v,hv⟩ := L519.longOcc_common_prefix (R':=a) h pg
    change L++a=A at ea;exact ⟨v,ea ▸ hv⟩
  obtain ⟨Sa,onA⟩ := guardA
  have zc (b v) (occ : OccAt (ctxR s.val) 53 Z b v) (early : b<B.length) : b+v.length≤U.length := by
    apply le_trans (b:=o) _ ub
    apply cleared floor ⟨P,S,turned.1,rfl⟩ pre lz.length_le bounds sideZ thin _ occ (early.trans_le lenB)
    rintro b v ⟨P,S,h,rfl⟩ e t
    exact raw_entrant_false r floor full other view h ⟨e,t⟩
  have ac (b v) (occ : OccAt (ctxR s.val) 53 A b v) (early : b<B.length) : b+v.length≤U.length := by
    apply le_trans (b:=o) _ ub
    rw [eqseg _ _ bounds] at sideZ
    rw [eqseg _ _ le_rfl] at thin
    apply cleared floor ⟨P,Sa,onA,rfl⟩ pre la.length_le bounds sideZ thin _ occ (early.trans_le lenB)
    rintro b v ⟨P,S,h,rfl⟩ e t
    exact fixed_entrant_false view bar h ⟨e,t⟩
  obtain ⟨rz,ez⟩ := (show B <+: L from ⟨_,split⟩).trans lz
  obtain ⟨ra,ea⟩ := (show B <+: L from ⟨_,split⟩).trans la
  have sep : (ctxR s.val).Sep mid := ⟨_,a,ha,⟨10,List.infix_refl _⟩,(List.prefix_append _ _).isInfix,
    by rw [length_pw];rfl⟩
  apply prefix_guard s.val s.property.1 odd floor (X:=B) (U:=U) (F:=mid) (R:=rz) (R':=ra)
    rfl sep ha (by rw [ez];exact scan) (by rw [ea];exact can) (by rw [ez];exact turned) (by change _≤o at pre;omega)
  · rw [ez];exact zc
  · rw [ea];exact ac

theorem anchor_two_sides (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.F,2,0,1,2,0,2) := by
  intro k s w r key
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,flanks,cl,arms,side,per,total⟩ := key
  have full := full_of_group r (Or.inl (by simp [ledger,Budget.tuple,kind,flanks,cl,arms,side,per,total]))
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have nc (d) : ¬r.a.clipped d := by
    intro yes;have e := c.2.1;cases d <;> simp [cl,bit,yes] at e <;> omega
  have marks := c.2.2.2.2.2
  have many : ∃ d, 1<((r.a.arm d).marks w).card := by
    by_contra! small
    have dead (d : Bool) (off : ¬(r.a.arm d).lo < (r.a.arm d).hi) : net r.trims d=0 := by
      have emp : ((r.a.arm d).marks w)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr;intro i hi
        have b := (Finset.mem_filter.mp hi).2
        change (r.a.arm d).lo ≤ start w i ∧ start w i+w.mark.length ≤ (r.a.arm d).hi at b
        have := mark_positive (w:=w);omega
      simp [net,emp]
    have lim (d) : net r.trims d≤1 := (Nat.sub_le ..).trans (small d)
    have ct := c.2.2.1
    unfold Span.live bit at ct
    split at ct <;> split at ct <;> first | omega | rename_i _ h;have := dead true h;have := lim false;omega | rename_i h _;have := dead false h;have := lim true;omega
  obtain ⟨d,hd⟩ := many
  obtain ⟨view,org,pow⟩ := anchor_view r floor full cl side hd
  exact anchored_protection r odd floor full (nc d) (nc (!d)) (type3_factor r floor kind side per d) view org pow

end

end BurnsideOdd.TenRows.EqualityRows
