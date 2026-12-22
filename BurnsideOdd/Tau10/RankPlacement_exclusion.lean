import BurnsideOdd.Tau10.RankPlacement_seam
import BurnsideOdd.Tau10.RankPlacement_partitions

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X Sp12Y Sp12Z

open private runTiles fracTiles from BurnsideOdd.Tau10.RankPlacement_tiles

variable {m n : ℕ} {s : Final5.Stage3 m n 10 1}

private theorem shared {X A L : Wd m} (p : L <+: X) (q : L <+: A) (i : ℕ) {j : ℕ}
    (h : j≤L.length) : seg X i j = seg A i j := by
  obtain ⟨R,rfl⟩ := p
  obtain ⟨S,rfl⟩ := q
  exact Sp12R.seg_common i h

private theorem exterior_cost (hn : 377≤n) {W u v c : Wd m} {p r a j : ℕ}
    (guard : OccAt (ctxR s.val) 53 W p u) (oc : OccAt (ctxR s.val) 53 W r v)
    (after : p<r) (hc : c∈(ctxR s.val).Root) (fc : FracPower c v)
    (unary : P719a.Lr (seg W (p+u.length) a)) (aa : p+u.length≤a)
    (reach : a≤r+v.length) (aj : j=max a r) :
    j-r < 12*c.length := by
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨b,hb,fb,_⟩ := guard.root
  have ov := guard.overlap ax oc after hb fb hc fc
  rw [ctxR_τ] at ov
  have := Nat.min_le_right b.length c.length
  let k := max r (p+u.length)
  have inside : seg W k a <:+: seg W (p+u.length) a := S71d.seg_sub W (le_max_right ..) le_rfl
  have read := S71d.seg_sub W (le_max_left r (p+u.length)) reach
  rw [seg_occ10 oc] at read
  have sh := run_one_short10 s.val hn unary c hc (seg W k a) inside (S47.frac_sub fc read)
  rw [S71d.length_seg _ (reach.trans oc.end_le),Nat.one_mul] at sh
  dsimp [k] at sh
  omega

private theorem extend_tile {X B left right W : Wd m} {i l e b : ℕ}
    (word : W=left++seg X i l++B) (tailword : B=seg X l b++right)
    (il : i≤l) (le : l≤e) (eb : e≤b) (bx : b≤X.length) :
    W=left++seg X i e++B.drop (e-l) := by
  have split : B=seg X l e++(seg X e b++right) := by
    rw [tailword,←GapMid.seg_append X le eb bx,List.append_assoc]
  have size := S71d.length_seg X (eb.trans bx) (i:=l)
  have drop : B.drop (e-l)=seg X e b++right := by
    rw [split,←size,List.drop_left]
  rw [word,drop,split,←GapMid.seg_append X il le (eb.trans bx)]
  simp only [List.append_assoc]

private theorem close_placement (odd : n%2=1) (hn : 377≤n) (w : WindowBranches.Window s)
    (cuts : WindowBranches.ProductCuts w) (g : RankPlacement10 s.val w.left w.side w.right w.V w.q)
    (sup : Supported s w.V g.L g.f) : False := by
  let C := ctxR s.val
  let W := GapMid.pw w.V 10
  let l := g.L.length
  let M := g.d++g.f++g.e
  let h := l+M.length
  obtain ⟨f⟩ := frame w g
  obtain ⟨al,hb,J,B,rword,jpre,jlong,jp,tb⟩ := live odd hn w cuts g f
  change f.a<l at al
  change h<f.b at hb
  change seg g.X h f.b++f.E++f.G=J++B at rword
  change J <+: seg g.X h f.b at jpre
  have ab := f.bounds
  obtain ⟨_,_,_,_,pq,qx,_,_,_,_,_,left,_⟩ := g.cut
  have lh : l≤h := Nat.le_add_right ..
  have bx := ab.2.2.trans qx
  have ml : seg g.X l h=M := GapMid.seg_eq g.old
  have postword : seg g.X l f.b++(f.E++f.G) = M++J++B := by
    rw [←GapMid.seg_append g.X lh hb.le bx,ml,List.append_assoc]
    simpa only [List.append_assoc] using congrArg (M++·) rword
  let post := seg g.X l f.b++(f.E++f.G)
  let leftWord := f.F++f.D++seg g.X f.a l
  have whole : W=leftWord++post := by
    calc
      W = f.F++f.D++seg g.X f.a f.b++f.E++f.G := f.word
      _ = _ := by rw [←GapMid.seg_append g.X al.le (lh.trans hb.le) bx];simp only [leftWord,post,List.append_assoc]
  have leftTiles : Tiles C leftWord 2 4 := by
    obtain ⟨A,I,_,_,leq,_,ta,pi,_⟩ := arms odd hn w cuts g f
    have le : leftEnd w g f=l := by dsimp [leftEnd,l,h] at *;omega
    rw [le] at leq
    simpa only [leftWord,leq] using ta.append (fracTiles pi)
  have join : W=(leftWord++g.d)++g.f++(g.e++J++B) := by
    calc
      _ = leftWord++post := whole
      _ = _ := by rw [show post=M++J++B from postword];simp only [M,List.append_assoc]
  have lt := leftTiles.append (runTiles (C:=C) g.leftRun)
  have rt := ((runTiles (C:=C) g.rightRun).append (fracTiles jp)).append tb
  rcases sup with unary | ⟨b,hb',fb,protect⟩
  · have few := ((lt.append (runTiles unary)).append rt).mono (by decide : 2+0+0+(0+1+1)≤4)
      (by decide : 4+1+1+(1+1+3)≤14)
    exact four_false hn w (show Tiles C W 4 14 by rw [join];exact few)
  have ms : PeriodSlot C g.f := ⟨b,hb',fb⟩
  have bounds := marked hn w join lt ms rt (by decide) (by decide)
  obtain ⟨A,can,pA,stop⟩ := protect bounds.1 (bounds.2 b hb' fb)
  have postTiles : Tiles C post 3 7 := by
    rw [show post=M++J++B from postword]
    exact (((((runTiles g.leftRun).append (fracTiles ms)).append (runTiles g.rightRun)).append
      (fracTiles jp)).append tb)
  have room : 2*w.V.length < f.b-l := by
    have jr := jpre.length_le
    rw [S71d.length_seg _ bx] at jr
    have ml' : h=l+(g.d.length+g.f.length+g.e.length) := by simp [h,M,Nat.add_assoc]
    have := bounds.1
    omega
  obtain ⟨P,u,S,I,turn,ur,cut⟩ := left.resolve_right (by omega)
  have lx : g.L <+: g.X := ⟨M++g.R,by rw [g.old];simp [M,List.append_assoc]⟩
  have wholeRaw : FracPower w.V (seg g.X f.a f.b) :=
    ⟨10,f.F++f.D,f.E++f.G,by simpa only [List.append_assoc] using f.word.symm⟩
  have stream := WindowStream.stream_short s.val hn w.pre _ wholeRaw
  have armShort : S47.Short C 53 (seg g.X f.a l) := fun c hc z sub =>
    stream c hc z (sub.trans (S71d.seg_sub _ le_rfl (lh.trans hb.le)))
  obtain ⟨r,N,U,rl,spell,np,near_nil,uu,origin⟩ := left_origin s odd hn g.scan can lx pA turn ur cut
    ab.1 al armShort
  let j := max f.a r
  let T := seg g.X j l
  let front := f.F++f.D++N++U
  have ft : Tiles C front 1 3 :=
    left_front f.leftP f.leftU np uu (by
      by_cases ea : g.pp = f.a
      · exact Or.inl (near_nil ea)
      · exact Or.inr (f.leftClip (by omega)))
  have split : leftWord=front++T := by
    dsimp [leftWord,front,T,j,l];rw [spell];simp only [List.append_assoc]
  have full : W=front++T++post := by rw [whole,split]
  have guard : OccAt C 53 g.X P.length u := ⟨P,S,turn.1,rfl⟩
  have xword : g.X=(P++u)++I++g.X.drop g.pp := by simpa only [cut,List.append_assoc] using turn.1.1
  have pg : P.length+u.length+I.length=g.pp := by
    have e := congrArg List.length xword
    simp only [List.length_append,List.length_drop] at e
    omega
  have ing : P.length+u.length < l := by omega
  have guardA : OccAt C 53 A P.length u := by
    obtain ⟨R,ex⟩ := lx;obtain ⟨R',ea⟩ := pA
    rw [←ex] at guard
    rw [←ea]
    exact occ_common10 guard ing
  have ran : P719a.Lr (seg g.X (P.length+u.length) g.pp) := by
    have e := GapMid.seg_eq xword
    simp only [List.length_append] at e
    rw [pg] at e
    rwa [e]
  have nilslot : PeriodSlot C [] := ⟨b,hb',0,List.nil_infix⟩
  by_cases empty : r=l
  · have nil : T=[] := GapMid.seg_empty _ (by dsimp [j];omega)
    have bnd := marked hn w full ft (nil ▸ nilslot) postTiles (by decide) (by decide)
    simp [nil] at bnd
  obtain ⟨v,oo,pr,reach⟩ := origin.resolve_left empty
  have jr : j≤l := max_le al.le rl
  have tl : T.length=l-j := S71d.length_seg _ lx.length_le
  have main (Y : Wd m) (oc : OccAt C 53 Y r v) (pY : g.L <+: Y)
      (gu : OccAt C 53 Y P.length u) :
      ∀ c ∈ C.Root, FracPower c v → FracPower c T ∧ j-r < 12*c.length := by
    intro c hc fc
    have sub : seg g.X j l <:+: v := by
      rw [shared lx pY j le_rfl,←seg_occ10 oc]
      exact S71d.seg_sub Y (le_max_right ..) reach
    have fT := S47.frac_sub fc sub
    refine ⟨fT,?_⟩
    by_cases ra : f.a≤r
    · have cp := S47.root_pos (RankR.hyps s.val (by omega) (by decide) (by omega)).1 hc
      dsimp [j];rw [max_eq_right ra];omega
    by_cases anchor : g.pp=f.a
    · have uri : P719a.Lr (seg Y (P.length+u.length) f.a) := by
        rw [←anchor,←shared lx pY _ (by omega : g.pp≤g.L.length)];exact ran
      exact exterior_cost hn gu oc pr hc fc uri (by omega) (by omega) rfl
    · obtain ⟨f0,d0⟩ := f.leftClip (by omega)
      have eq : T=seg g.X f.a l := by dsimp [T,j];rw [max_eq_left (by omega : r≤f.a)]
      have small := (fracTiles (C:=C) ⟨c,hc,fT⟩).append postTiles
      apply False.elim (four_false hn w ?_)
      apply Tiles.mono (k:=1+7) (p:=1+3) _ (by decide) (by decide)
      have clean : W=T++post := by rw [whole,eq];simp [leftWord,f0,d0]
      change Tiles C W _ _
      rw [clean];exact small
  rcases oo with oc | oc
  · obtain ⟨c,hc,fc,big⟩ := oc.root
    obtain ⟨fT,before⟩ := main _ oc lx guard c hc fc
    by_cases escape : f.b≤r+v.length
    · have fv := S47.frac_sub wholeRaw (S71d.seg_sub g.X al.le le_rfl)
      have read : FracPower c (seg g.X l f.b) := S47.frac_sub fc
        (seg_occ10 oc ▸ S71d.seg_sub g.X rl escape)
      have nr := w.pre.2.1
      have data := w.pre.2.2.1
      have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
      have pat := Loc4.patD_rotV s.val ax nr data
      have mark := pat.pow.trans (pat.eq ▸ (List.prefix_append _ _).isInfix)
      have lim := S71b.frac_window_lt_two ax nr.1 (fun h => nr.2.2.2 ((RankR.mem_root s.val).1 h))
        data.1 mark hc fv read
      rw [S71d.length_seg _ bx] at lim
      omega
    · have sub : FracPower c (seg g.X j (r+v.length)) := S47.frac_sub fc
        (by have sub := S71d.seg_sub g.X (le_max_right f.a r) (le_rfl (a:=r+v.length)); rwa [seg_occ10 oc] at sub)
      have ex := extend_tile (X:=g.X) (i:=j) (l:=l) (e:=r+v.length) (b:=f.b)
        full (show post=seg g.X l f.b++(f.E++f.G) by rfl) jr reach (by omega) bx
      have bound := (marked hn w ex ft ⟨c,hc,sub⟩ (postTiles.drop _) (by decide) (by decide)).2 c hc sub
      rw [S71d.length_seg _ oc.end_le] at bound
      omega
  · obtain ⟨c,hc,fc,big⟩ := oc.root
    obtain ⟨fT,before⟩ := main _ oc pA guardA c hc fc
    have sh := (marked hn w full ft ⟨c,hc,fT⟩ postTiles (by decide) (by decide)).2 c hc fT
    have lim := stop r v c (lt_of_le_of_ne rl empty) oc hc fc
    change r+v.length < l+12*c.length at lim
    omega

theorem twoExcluded {m n : ℕ} (odd : n%2=1) (floor : 377≤n) : WindowBranches.TwoExcluded m n := by
  intro s w cuts
  obtain ⟨L,D,F,E,R,word,lp,rs,du,sup,eu⟩ := seam odd floor w cuts
  obtain ⟨fw,_⟩ := cuts.win.1.2.2.2.1
  have scan := fw.2.2.2.2.1
  have can := fw.2.2.2.2.2.2.1
  obtain ⟨i,j,p,q,S,T,cut⟩ := rankTwo_stretch10 s odd floor w.pre scan word lp rs can
  have poor : GapMid2.Poor s.val F := sup.imp_right (fun ⟨b,hb,fb,_⟩ => ⟨b,hb,fb⟩)
  let g : RankPlacement10 s.val w.left w.side w.right w.V w.q :=
    ⟨cuts.X,L,D,F,E,R,i,j,p,q,S,T,scan,word,lp,rs,can,du,poor,eu,cut⟩
  exact close_placement odd floor w cuts g sup

end BurnsideOdd.RankPlacement
