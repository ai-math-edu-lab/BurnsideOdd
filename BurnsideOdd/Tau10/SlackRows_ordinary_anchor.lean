import BurnsideOdd.Tau10.SlackRows_strict
import BurnsideOdd.Tau10.SlackRows_tenth_free
import BurnsideOdd.Tau10.SlackRows_right_facing

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid EqualityRows S71c S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem left_anchor_before (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) (anch : ¬r.a.clipped false)
    {c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B} {a : Face s r.a.cuts.X c.P c.b c.center}
    (e : Extension a) (f : FactorTurn s r.a.ops.A c.P c.x c.b) {i : ℕ}
    (on : EqualityRows.Ordinary.OnRow r.a c) (pre : a.pre=c.armL++c.sideL)
    (grid : [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some) (seed : 53*c.b.length≤c.x.length)
    (high : HighInverse s f.W e.left (e.back++c.center++e.front) r.a.ops.A c.b.length) :
    e.left.length<rawPos r.a (start w i+w.mark.length) := by
  by_contra! fit
  obtain ⟨q,Q,b,word,mx,_,hb,fr,_,long,_,scan,_,d,v,hd,comp,deep,room,ret⟩ := high
  let g := r.a.cuts
  let N := r.a.p.near
  let B := N++r.a.p.side₁
  have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
  have nb : N.length≤B.length := (List.prefix_append N r.a.p.side₁).length_le
  have nx : N <+: g.X := (RowConstruction.arm_prefixes r.a false).1
  have bx : B <+: g.X := ⟨_,by simpa [B,N,Spelling.words,List.append_assoc] using r.a.spell.symm⟩
  have bx' : e.left <+: g.X := ⟨e.back++c.center++a.post,by calc
    _ = a.pre++c.center++a.post := by rw [e.nearX];simp only [List.append_assoc]
    _ = _ := a.word.symm⟩
  have bw : e.left <+: f.W := word ▸ (List.prefix_append _ _).trans (List.prefix_append _ _)
  have bEnd : e.left.length≤B.length := by
    change _≤(r.a.p.near++r.a.p.side₁).length; rw [sp];change _≤(c.armL++c.sideL).length
    rw [←pre,e.nearX,List.length_append];omega
  have co {j} (hit : r.a.firstSplit j=some (visible w (r.a.bd 1))) :
      start w j<visible w (r.a.bd 1) ∧ visible w (r.a.bd 1)<start w j+w.mark.length := by
    simpa using List.find?_some (show (r.a.ordered.map Span.hi).find? _=some _ from hit)
  have ci := co (List.cons.inj grid).1
  have reach : N.length≤e.left.length := by
    obtain ⟨pp,qq,near,far⟩ := interior_visible r key
    have bd : r.a.bd 1=project g N.length := by simp [g,N,Layout.bd,Spelling.words]
    rw [bd] at ci
    simp only [N] at ci
    unfold visible project at ci
    change r.a.cuts.pp+(start w i+w.mark.length-r.a.cuts.raw)≤_ at fit
    dsimp only [g,N] at *;omega
  have site : VacantSite r := by
    refine ⟨e.left,q,Q,d,v,?_,word ▸ scan,mx,hd,comp,deep,room,ret⟩
    intro Z px _ index
    obtain ⟨j,sj,bound⟩ := index
    have cj := co sj
    have same : i=j := by
      rcases lt_trichotomy i j with lt|eq|gt
      · have := marks_order (w:=w) lt;omega
      · exact eq
      · have := marks_order (w:=w) gt;omega
    subst j;exact List.prefix_of_prefix_length_le px bx' (bound.trans fit)
  obtain ⟨P,u,S,T,l,J,J',turn,occ,shared,bf,side,iso⟩ := vacant_isolated r key odd floor vac anch site
  have pp := (interior_visible r key).1
  have raw := anchor_front_band r key floor anch bf side bx
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have cutW := Sp12U.common_seg (b:=P.length+u.length) bx' bw le_rfl
  have gapW : S47.Short (ctxR s.val) 32 (seg f.W (P.length+u.length) e.left.length) :=
    cutW ▸ (raw.infix (seg_sub _ le_rfl bEnd)).mono (by decide)
  have frontW := (List.prefix_of_prefix_length_le nx bx' reach).trans bw
  obtain ⟨sw,ew,mw⟩ := L510.maxOcc_prefix_transfer nx frontW turn.1.1 turn.1.2.1 (bf.trans_lt pp)
  obtain ⟨tail,spl⟩ := P719.lcp_prefix_right c.D₃ c.D₁
  have ne : N=c.armL := by change r.a.p.near=_;rw [sp]
  have pe : c.P=N++tail := by rw [ne,c.two.hL,←spl];simp only [EqualityRows.Ordinary.armL,List.append_assoc]
  have np := congrArg List.length pe
  rw [List.length_append] at np
  have st := (S47.side_short ax (Blk.side_D₁ c.two)).infix (show tail <:+: c.D₁ from spl ▸ (List.suffix_append _ _).isInfix)
  have txt : r.a.ops.A=N++tail++((c.x++f.t)++f.S) := f.above.trans (by simpa only [List.append_assoc] using congrArg (fun v => v++((c.x++f.t)++f.S)) pe)
  have span : seg r.a.ops.A N.length c.P.length=tail := by rw [np];exact GapMid.seg_eq txt
  have cutA := Sp12U.common_seg (b:=P.length+u.length) nx r.a.sharedL le_rfl
  have front : S47.Short (ctxR s.val) 22 (seg r.a.ops.A (P.length+u.length) N.length) :=
    cutA ▸ raw.infix (seg_sub _ le_rfl nb)
  have endA : c.P.length≤r.a.ops.A.length := by have l := congrArg List.length f.above;simp only [List.length_append] at l;omega
  have xLong : (ctxR s.val).LongOcc 53 r.a.ops.A c.P (c.x++f.t) f.S :=
    ⟨f.above,f.turn.max,c.b,f.turn.root,f.negative.fracPower,by simp only [List.length_append];omega⟩
  have ppN : g.pp<N.length := pp
  apply anchor_contradiction odd floor (scanX _) r.a.ops.fixedA turn occ shared iso f.turn f.negative xLong
    ⟨P,sw,⟨ew,mw,turn.1.2.2⟩,rfl⟩ ⟨e.left,Q,⟨word,mx,b,hb,fr,long⟩,rfl⟩
    (bf.trans (ppN.le.trans (by omega))) (bf.trans (ppN.le.trans reach)) _ gapW
  rw [←seg_append r.a.ops.A (bf.trans ppN.le) (by omega : N.length≤c.P.length) endA,span]
  exact front.append st

theorem vacant_right_factor (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) :
    ∃ (c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (a : Face s r.a.cuts.X c.P c.b c.center)
      (e : Extension a) (f : FactorTurn s (inverseWord s r.a.ops.B) (inverseWord s c.S)
        (inverseWord s c.y) c.reflectedRoot) (i : ℕ),
      let I := e.back++c.center++e.front
      EqualityRows.Ordinary.OnRow r.a c ∧ a.pre=c.armL++c.sideL ∧
      [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some ∧
      e.left.length<rawPos r.a (start w i+w.mark.length) ∧
      e.left.length+I.length≤rawPos r.a (start w (i+3)) ∧ 53*c.b.length≤c.y.length ∧
      HighInverse s f.W (inverseWord s e.right) (inverseWord s I) (inverseWord s r.a.ops.B) c.b.length := by
  obtain ⟨h,ord⟩ := only_ordinary r key odd floor
  obtain ⟨c,a,e,fl,fr,i,on,pre,g,sep,marked,seed,seedR,left,ends⟩ := ordinary_reflected_inverse r key odd floor vac h ord
  have early : e.left.length<rawPos r.a (start w i+w.mark.length) := by
    by_cases cl : r.a.clipped false
    · obtain ⟨q,R,b,w,m,sub,hr,f,l,n,bd,sc,ret,_⟩ := left
      exact left_clip_before r key odd floor vac cl e on pre g ⟨q,R,b,w,m,sub,hr,f,l,n,bd,sc,ret⟩
    · exact left_anchor_before r key odd floor vac cl e fl on pre g seed left
  exact ⟨c,a,e,fr,i,on,pre,g,early,sep.resolve_left (by omega),seedR,ends _ w.pre.2.2.1.1 (marked early)⟩

open private grid_down from BurnsideOdd.Tau10.SlackRows_extension_band in
theorem vacant_right_clip (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) (clip : r.a.clipped true) : False := by
  obtain ⟨c,a,e,fr,i,on,pre,g,early,_,_,right⟩ := vacant_right_factor r key odd floor vac
  obtain ⟨q,Q,b,eq,mx,⟨tail,ht⟩,_,_,_,_,_,scan,image,_⟩ := right
  let I := e.back++c.center++e.front
  let inv := inverseWord s
  let Co := inv e.right++inv I
  have orig : r.a.cuts.X=e.left++I++e.right := a.word.trans (by rw [e.nearX,e.farX];simp only [I,List.append_assoc])
  have ex : inv r.a.cuts.X=Co++inv e.left := by simpa only [inv,Co,inverseWord,winv_append,List.append_assoc] using congrArg inv orig
  have ew : fr.W=Co++(tail++Q) := eq.trans (by rw [←ht];simp only [Co,I,inv,List.append_assoc])
  obtain ⟨P,u,S,guard,loc,keep⟩ := reflected_guard r key floor
  have sx := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (EqualityRows.scanX r.a.cuts)
  apply clip_conflict85 floor sx scan ex ew image guard keep
  obtain ⟨j,splits,gg,startJ,_⟩ := four_consecutive r key floor vac
  have coord {x t} (hit : r.a.firstSplit x=some t) : start w x<t ∧ t<start w x+w.mark.length := by
    simpa using List.find?_some (show (r.a.ordered.map Span.hi).find? _=some t from hit)
  have ij := coord (List.cons.inj g).1
  have jj := coord (List.cons.inj splits).1
  have id : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have := marks_order (w:=w) lt;omega
    · exact eq
    · have := marks_order (w:=w) gt;omega
  subst j
  have split := congrArg (fun l : List (Option ℕ) => l[3]?) g
  have cr := coord (show r.a.firstSplit (i+3)=some (visible w (r.a.bd 5)) by simpa [innerCuts] using split)
  have count : 2≤net r.trims true := by simpa [bit,clip] using (selected_counts r key odd floor true).ge
  apply band_clip_R r floor clip count (j:=i+3) (v:=i+1) ⟨gg,cr⟩
    (grid_down (by omega) gg) (by omega) (startJ.trans (RowConstruction.start_mono _ (by omega))) ex ew _ loc
  have step := marks_order (w:=w) (show i < i+1 by omega)
  have cc := congrArg List.length ex
  simp only [List.length_append,inv,inverseWord,winv_length] at cc
  have le : rawPos r.a (start w i+w.mark.length)≤rawPos r.a (start w (i+1)) :=
    Nat.add_le_add_left (Nat.sub_le_sub_right step _) _
  change r.a.cuts.X.length-rawPos r.a (start w (i+1))≤Co.length
  omega

end BurnsideOdd.TenRows.SlackRows
