import BurnsideOdd.Tau10.RowConstruction_anchored

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

structure ArmBlock (a : Layout w) (r : Bool) (K : ℕ) where
  Y : Wd m
  M : Wd m
  G : Wd m
  root : Wd m
  H : Wd m
  P : Wd m
  u : Wd m
  S : Wd m
  pat : PatD (ctxR s.val) Y M G root
  markLen : M.length=w.mark.length
  nearEnd : a.armOrigin r ≤ H.length
  farEnd : H.length+K*Y.length+M.length ≤ a.armOrigin r+(a.arm r).size
  zpre : H++Pat Y M K <+: a.rawWord r
  apre : H++Pat Y M K <+: a.operand r
  turn : Turned s.val (tieCR s.val) (a.rawWord r) P u S
  before : P.length ≤ H.length
  scan : a.rawWord r ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115)
  fixed : a.operand r ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can
  band : ∀ f : Bool, S47.Short (ctxR s.val) 53 (seg (if f then a.operand r else a.rawWord r)
    (a.armOrigin r) (a.armOrigin r+(a.arm r).size))
  debitFirst : ∀ (t : Trims a), a.clipped r → H.length+M.length ≤ a.armOrigin r+t.outer r →
    (debit t r).Nonempty

theorem oriented_band (floor : 377 ≤ n) (tight : Tight s.val w.V) (r f : Bool)
    (pos : (a.arm r).lo < (a.arm r).hi) : S47.Short (ctxR s.val) 53
      (seg (if f then a.operand r else a.rawWord r) (a.armOrigin r) (a.armOrigin r+(a.arm r).size)) := by
  have bounds := (partition a).bounds _ (show a.arm r ∈ a.pieces by cases r <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  have sh := visible_short floor tight bounds.1 bounds.2.2
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have read := arm_read a r f le_rfl pos le_rfl
  unfold Span.size
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.sub_self,Nat.add_zero] at read
  · rw [←read]; exact fun b hb v hv fv => by have := sh b hb v hv fv; omega
  · rw [←read]
    have short := LayLarge.short_winv s.val ax sh
    simp only [ctxR_winv] at short
    exact fun b hb v hv fv => by have := short b hb v hv fv; omega

private theorem block_prefix {X A L W : Wd m} {p : ℕ} (lz : L <+: X) (la : L <+: A)
    (space : p+W.length ≤ L.length) (read : seg X p (p+W.length)=W) :
    ∃ H, H.length=p ∧ H++W <+: X ∧ H++W <+: A := by
  have xx := space.trans lz.length_le
  have word := L718.eq_of_seg read xx
  have pr : X.take p ++ W <+: X := ⟨_,word.symm⟩
  have len : (X.take p).length=p := by rw [List.length_take]; omega
  exact ⟨_,len,pr,(List.prefix_of_prefix_length_le pr lz (by rw [List.length_append,len];exact space)).trans la⟩

theorem arm_block (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V) (old : Original a)
    (r : Bool) (K : ℕ) (many : K < ((a.arm r).marks w).card) : Nonempty (ArmBlock a r K) := by
  obtain ⟨i,gl,lo,hi⟩ := mark_span (a.arm r) K many
  let x := start w i
  let y := start w (i+K)+w.mark.length
  let v := w.V.length
  have step : start w (i+K)=x+K*v := by simp [start,x,v,Nat.add_mul,Nat.add_assoc]
  have len := mark_pos w
  have xy : x<y := by dsimp [y]; omega
  have live : (a.arm r).lo < (a.arm r).hi := lo.trans_lt (xy.trans_le hi)
  have band := oriented_band a floor tight r
  have arms := raw_ends a
  have guard := guards a floor old r live
  let D := pattern (w:=w) floor
  have gi : i ∈ grid w := by rw [grid_eq,Finset.mem_range] at *; omega
  have mi : i ∈ (a.arm r).marks w := Finset.mem_filter.mpr ⟨gi,lo,by rw [step] at hi; dsimp [x] at hi; omega⟩
  have mk : i+K ∈ (a.arm r).marks w := Finset.mem_filter.mpr ⟨gl,by rw [step]; exact lo.trans (Nat.le_add_right ..),hi⟩
  have z := a.cuts.win.1.2.2.2.1.1.2.2.2.2.1
  change a.cuts.X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) at z
  have eq := grid_run i K gl
  change seg (output w) x y = _ at eq
  obtain ⟨b0,b6⟩ := bd_ends a
  cases r
  · obtain ⟨P,u,S,tr,bf,_⟩ := guard
    let I := a.arm false
    let h := a.armOrigin false+(x-I.lo)
    have begin : a.cuts.raw ≤ I.lo := by
      change a.cuts.raw ≤ visible w (a.bd 0)
      rw [b0]; change visible w (a.bd 0) ≤ _ at lo
      change _ ≤ visible w (a.bd 1) at hi
      rw [b0] at lo
      unfold visible at *; dsimp only [x,y] at xy; omega
    have hov : h=a.cuts.pp+(x-a.cuts.raw) := by dsimp only [h,Layout.armOrigin,I]; simp only [Bool.false_eq_true,ite_false]; dsimp only [I] at begin; omega
    have ws : (Pat (w.V.rotate w.kr) w.mark K).length=K*v+w.mark.length := by rw [length_pat,List.length_rotate]
    have e : a.armOrigin false+(y-I.lo) = h+(Pat (w.V.rotate w.kr) w.mark K).length := by
      rw [ws]; dsimp only [h,y]; change I.lo ≤ x at lo; omega
    have re := arm_read a false false lo xy hi
    simp only [Bool.false_eq_true,ite_false] at re
    change seg (output w) x y=seg a.cuts.X h (a.armOrigin false+(y-I.lo)) at re
    have bound := reader_mark_bound a false mk
    change a.cuts.pp+(start w (i+K)-a.cuts.raw)+w.mark.length ≤ a.p.near.length at bound
    have room : h+(Pat (w.V.rotate w.kr) w.mark K).length ≤ a.p.near.length := by
      rw [hov,ws]; rw [step] at bound; have := begin.trans lo; omega
    obtain ⟨H,hlen,pz,pa⟩ := block_prefix arms.1 a.sharedL room ((e ▸ re).symm.trans eq)
    refine ⟨⟨_,_,_,_,H,P,u,S,D,rfl,?_,?_,pz,pa,tr,?_,z,a.ops.fixedA,fun f => band f live,?_⟩⟩
    · rw [hlen]; exact Nat.le_add_right ..
    · rw [hlen,List.length_rotate]; change _ ≤ a.armOrigin false+(I.hi-I.lo)
      change y ≤ I.hi at hi; dsimp only [h,y,v] at *; omega
    · rw [hlen,hov]; omega
    · intro t clip cover
      refine ⟨i,?_⟩
      rw [debit,ite_eq_left clip]
      apply Finset.mem_filter.mpr
      refine ⟨gi,lo,?_⟩
      change x+w.mark.length ≤ I.lo+t.outer false
      rw [hlen] at cover; dsimp only [h] at cover; change I.lo ≤ x at lo; omega
  · obtain ⟨P,u,S,tr,bf,_⟩ := guard
    let I := a.arm true
    let h := a.armOrigin true+(I.hi-y)
    have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
    have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    have bound : a.cuts.raw ≤ x ∧ I.hi ≤ a.cuts.rawEnd := by
      have m := bd_mono a (by decide : 0≤5)
      change visible w (a.bd 5) ≤ x at lo
      change y ≤ visible w (a.bd 6) at hi
      change _ ∧ visible w (a.bd 6) ≤ _
      rw [b6] at hi ⊢; rw [b0] at m; unfold visible at *; omega
    have farI := bound.2
    have b := bound.1
    have eI : a.cuts.pp+(I.hi-a.cuts.raw) ≤ a.cuts.X.length := by
      have := bound.2; unfold ProductCuts.rawEnd at this; omega
    have hov : h=a.cuts.X.length-(a.cuts.pp+(y-a.cuts.raw)) := by
      change a.cuts.X.length-(a.cuts.pp+(I.hi-a.cuts.raw))+(I.hi-y)=_
      change y ≤ I.hi at hi; omega
    let Y := FreeGroup.invRev (w.G++w.mark)
    let M := FreeGroup.invRev w.mark
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    have pat := patD_inv s.val ax D
    simp only [ctxR_winv] at pat
    have ml : M.length=w.mark.length := FreeGroup.invRev_length
    have yl : Y.length=v := by
      change (FreeGroup.invRev (w.G++w.mark)).length=w.V.length
      rw [FreeGroup.invRev_length,List.length_append,Nat.add_comm]; exact lap_length w
    have ws : (Pat Y M K).length=K*v+w.mark.length := by rw [length_pat,yl,ml]
    have e : a.armOrigin true+(I.hi-x) = h+(Pat Y M K).length := by
      rw [ws]; dsimp only [h,y] at *; change _ ≤ I.hi at hi; omega
    have re := arm_read a true false lo xy hi
    change FreeGroup.invRev (seg (output w) x y)=seg (FreeGroup.invRev a.cuts.X) h (a.armOrigin true+(I.hi-x)) at re
    rw [eq,flip_run floor,e] at re
    have bound := reader_mark_bound a true mi
    change a.cuts.X.length-(a.cuts.pp+(x-a.cuts.raw)) ≤ a.p.far.length at bound
    have room : h+(Pat Y M K).length ≤ (FreeGroup.invRev a.p.far).length := by
      rw [hov,ws,FreeGroup.invRev_length]; change y ≤ I.hi at hi; dsimp only [y] at *; omega
    obtain ⟨H,hlen,pz,pa⟩ := block_prefix (flip_sub arms.2) (flip_sub a.sharedR) room re.symm
    have HX := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) z
    have tr' : Turned s.val (tieCR s.val) (FreeGroup.invRev a.cuts.X) (FreeGroup.invRev S)
        (FreeGroup.invRev u) (FreeGroup.invRev P) := by
      refine ⟨by simpa only [ctxR_winv] using longOcc_winv ax tr.1,?_⟩
      rw [FreeGroup.invRev_length]
      simpa only [ctxR_winv] using (GapMid.turned_winv s.val (by decide) (by omega) HX tr.1).mp tr.2
    have length := congrArg List.length tr.1.1
    simp only [List.length_append] at length
    refine ⟨⟨Y,M,_,_,H,_,_,_,pat,ml,?_,?_,pz,pa,tr',?_,?_,inverse_fixed a odd floor,fun f => band f live,?_⟩⟩
    · rw [hlen]; exact Nat.le_add_right ..
    · rw [hlen,yl,ml]; change _ ≤ a.armOrigin true+(I.hi-I.lo)
      change I.lo ≤ x at lo; change y ≤ I.hi at hi; dsimp only [h,y] at *; omega
    · rw [hlen,hov,FreeGroup.invRev_length]; change y ≤ I.hi at hi
      have := farI
      unfold ProductCuts.rawEnd at this; omega
    · change FreeGroup.invRev a.cuts.X ∈ _
      simpa only [ctxR_winv] using GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) z
    · intro t clip cover
      refine ⟨i+K,?_⟩
      rw [debit,ite_eq_left clip]
      apply Finset.mem_filter.mpr
      refine ⟨gl,?_,hi⟩
      change I.hi-t.outer true ≤ start w (i+K)
      rw [hlen,ml] at cover; dsimp only [h,y] at cover hi; omega

end BurnsideOdd.TenRows.RowConstruction
