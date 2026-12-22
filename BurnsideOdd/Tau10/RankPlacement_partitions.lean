import BurnsideOdd.Tau10.RankPlacement_arms

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X Sp12Y Sp12Z

open private fracTiles runTiles seamTiles from BurnsideOdd.Tau10.RankPlacement_tiles

variable {m n : ℕ} {s : Final5.Stage3 m n 10 1} {C : RankCtx (Fin m × Bool)}

theorem Tiles.drop {W : Wd m} {p k : ℕ} (orig : Tiles C W p k) (i : ℕ) :
    Tiles C (W.drop i) p k := by
  obtain ⟨ts,e,l,f,ok⟩ := orig
  subst W
  induction ts generalizing i p k with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons t ts ih =>
    let tail := (ts.map Prod.fst).flatten
    have ty := ok t (List.mem_cons_self ..)
    have ok' := fun x (hx : x∈ts) => ok x (List.mem_cons_of_mem _ hx)
    have ht := ih (i:=i-t.1.length) (p:=(ts.filter Prod.snd).length)
      (k:=ts.length) le_rfl le_rfl ok'
    change Tiles C ((t.1++tail).drop i) p k
    rw [List.drop_append]
    have sub := (List.drop_suffix i t.1).isInfix
    cases tag : t.2 <;> simp only [tag, Bool.false_eq_true,ite_false,ite_true] at ty
    · have one := runTiles (C:=C) (P719a.lr_infix ty sub)
      apply (one.append ht).mono
      · simpa [tag] using f
      · simpa [Nat.add_comm] using l
    · obtain ⟨c,hc,fc⟩ := ty
      have one := fracTiles (C:=C) ⟨c,hc,S47.frac_sub fc sub⟩
      apply (one.append ht).mono
      · simpa [tag,Nat.add_comm] using f
      · simpa [Nat.add_comm] using l

theorem marked (hn : 377≤n) (w : WindowBranches.Window s)
    {A U B : Wd m} {p q k l : ℕ} (word : GapMid.pw w.V 10 = A++U++B)
    (atiles : Tiles (ctxR s.val) A p k) (up : PeriodSlot (ctxR s.val) U)
    (btiles : Tiles (ctxR s.val) B q l) (pc : p+1+q≤5) (lc : k+1+l≤14) :
    w.V.length < U.length ∧ ∀ b ∈ (ctxR s.val).Root, FracPower b U → U.length<11*b.length := by
  obtain ⟨a,ea,la,pa,oa⟩ := atiles
  obtain ⟨b,eb,lb,pb,ob⟩ := btiles
  let ts := a ++ (U,true)::b
  have exactWord : (ts.map Prod.fst).flatten = GapMid.pw w.V 10 := by simp [ts,word,ea,eb,List.append_assoc]
  have hlen : ts.length≤14 := by simp only [ts,List.length_append,List.length_cons];omega
  have hpc : (ts.filter Prod.snd).length≤5 := by simp [ts];omega
  have bound := tile_bounds hn w ts exactWord hlen hpc (by
    intro t ht
    rcases List.mem_append.mp ht with ha | ht
    · exact oa t ha
    rcases List.mem_cons.mp ht with rfl | hb
    · simpa using up
    · exact ob t hb)
  exact bound.2 U (by simp [ts])

theorem four_false (hn : 377≤n) (w : WindowBranches.Window s)
    (t : Tiles (ctxR s.val) (GapMid.pw w.V 10) 4 14) : False := by
  obtain ⟨ts,e,l,f,o⟩ := t
  have := (tile_bounds hn w ts e l (by omega) o).1
  omega

variable (odd : n%2=1) (hn : 377≤n) (w : WindowBranches.Window s) (cuts : WindowBranches.ProductCuts w)
  (g : RankPlacement10 s.val w.left w.side w.right w.V w.q)
  (f : Frame (ctxR s.val) (GapMid.pw w.V 10) g.X g.pp g.qq)

include odd hn cuts in
theorem live :
    f.a < g.L.length ∧ g.L.length+(g.d++g.f++g.e).length < f.b ∧
    ∃ (J B : Wd m), seg g.X (g.L.length+(g.d++g.f++g.e).length) f.b++f.E++f.G = J++B ∧
      J <+: seg g.X (g.L.length+(g.d++g.f++g.e).length) f.b ∧
      w.V.length < J.length ∧ PeriodSlot (ctxR s.val) J ∧ Tiles (ctxR s.val) B 1 3 := by
  let M := g.d++g.f++g.e
  let l := leftEnd w g f
  let k := rightStart w g f
  let Z := seg g.X l k
  have ab := f.bounds
  have qx := g.cut.2.2.2.2.2.1
  have al : f.a≤l := le_max_left ..
  have lk : l≤k := by dsimp [l,k,leftEnd,rightStart];omega
  have kb : k≤f.b := by dsimp [k,rightStart];omega
  have zsub : Z <:+: M := by
    by_cases e : l=k
    · simp [Z,e,GapMid.seg_empty]
    have hl : g.L.length≤l := by dsimp [l,k,leftEnd,rightStart] at *;omega
    have hk : k≤g.L.length+M.length := by dsimp [l,k,leftEnd,rightStart,M] at *;omega
    have sub := S71d.seg_sub g.X hl hk
    have se : seg g.X g.L.length (g.L.length+M.length)=M := GapMid.seg_eq g.old
    rwa [se] at sub
  have zt := seamTiles g.leftRun g.poor g.rightRun zsub
  obtain ⟨A,I,J,B,leq,req,ta,pi,pj,tb,il,jr⟩ := arms odd hn w cuts g f
  have raw : seg g.X f.a f.b = seg g.X f.a l ++ Z ++ seg g.X k f.b := by
    rw [GapMid.seg_append g.X al lk (by omega),GapMid.seg_append g.X (al.trans lk) kb (by omega)]
  have word : GapMid.pw w.V 10=A++I++Z++J++B := by
    calc
      _ = (f.F++f.D++seg g.X f.a l)++Z++(seg g.X k f.b++f.E++f.G) := by simpa only [raw,List.append_assoc] using f.word
      _ = _ := by rw [leq,req];simp only [List.append_assoc]
  have ilen := (marked hn w (U:=I) (B:=Z++J++B) (by simpa only [List.append_assoc] using word)
    ta pi ((zt.append (fracTiles pj)).append tb) (by decide) (by decide)).1
  have jlen := (marked hn w word ((ta.append (fracTiles pi)).append zt) pj tb (by decide) (by decide)).1
  have lpos := il.length_le
  have rpos := jr.length_le
  change I.length ≤ (seg g.X f.a l).length at lpos
  change J.length ≤ (seg g.X k f.b).length at rpos
  rw [S71d.length_seg _ (by omega)] at lpos
  rw [S71d.length_seg _ (by omega)] at rpos
  have lo : f.a < g.L.length ∧ g.L.length+M.length < f.b := by
    dsimp [l,k,leftEnd,rightStart,M] at *;omega
  have kH : rightStart w g f=g.L.length+M.length := by dsimp [rightStart,M] at *;omega
  rw [kH] at req jr
  exact ⟨lo.1,lo.2,J,B,req,jr,jlen,pj,tb⟩

end BurnsideOdd.RankPlacement
