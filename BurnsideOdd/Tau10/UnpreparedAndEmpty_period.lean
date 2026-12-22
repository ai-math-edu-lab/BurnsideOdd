import BurnsideOdd.Tau10.UnpreparedAndEmpty_donor
import BurnsideOdd.Tau10.RowConstruction_udonors
import BurnsideOdd.Tau10.UnpreparedAndEmpty_ray

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem inward_split (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) (r : Bool) :
    let c := if r then (row.a.arm r).lo else (row.a.arm r).hi
    ∃ i, start w i<c ∧ c<start w i+w.mark.length := by
  have sp := (empty_data row e key).1
  have cs := row.counts
  rw [(Prod.mk.inj key).2] at cs; simp only [Prod.mk.injEq] at cs
  obtain ⟨_,cl,ar,_,_,mk⟩ := cs
  obtain ⟨_,hi,mem⟩ := arm_cut_live row.a ar.symm r
  dsimp only
  by_contra! bad
  have := empty_recount row.a floor sp row.trims mem hi (fun i ⟨a,b⟩ => (bad i a).not_gt b)
  change e=clips row.a at cl;omega

theorem donor_gap (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) (r : Bool)
    {b : Wd m} (loc : Located row.a r b) :
    let t := if r then FreeGroup.invRev b else b
    t ∈ (ctxR s.val).Root ∧ FracPower t (if r then w.G++w.mark else w.mark++w.G) := by
  obtain ⟨i,mi,F,u,S,oc,hb,fr,_,beg,reach,_⟩ := loc
  obtain ⟨k,lo,hi⟩ := inward_split floor row e key r
  have ⟨ig,il,ih⟩ := Finset.mem_filter.mp mi
  have co := mark_coords row.a r mi
  have ml := lap_length w
  have pos := mark_pos w
  let I := row.a.arm r
  have bounds := (partition row.a).bounds I (show row.a.arm r ∈ row.a.pieces by
    cases r <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  let t := if r then FreeGroup.invRev b else b
  let x := if r then start w i-w.G.length else start w i
  let y := x+w.V.length
  have lfit : I.lo≤x ∧ y≤I.hi ∧ (r=true → w.G.length≤start w i) := by
    cases r
    · simp only [Bool.false_eq_true,ite_false,IsEmpty.forall_iff, and_true,x,y,I] at lo hi ⊢
      have lt : i < k := by
        by_contra! bad
        have := start_mono w bad;omega
      have st := start_mono w (show i+1≤k by omega)
      rw [start_step] at st
      exact ⟨il,by omega⟩
    · simp only [ite_true,x,y,I] at lo hi ⊢
      have lt : k < i := by
        by_contra! bad
        have := start_mono w bad;omega
      have st := start_mono w (show k+1 ≤ i by omega)
      rw [start_step] at st
      change (row.a.arm true).lo≤_ ∧ _≤(row.a.arm true).hi ∧ _;omega
  have word : seg (output w) x y = if r then w.G++w.mark else w.mark++w.G := by
    have lap := window_lap (bounds.1.trans lfit.1) (lfit.2.1.trans bounds.2.2)
    have r78 := w.pre.2.2.1.2.2.2.1
    change w.V.rotate w.kr=w.mark++w.G at r78
    have startPhase : (start w i-w.q)%w.V.length = w.kr%w.V.length := by
      unfold start;rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_right,Nat.mod_mod]
    change _ = _
    cases r
    · rw [lap]; change w.V.rotate ((start w i-w.q)%w.V.length)=_
      rw [startPhase,List.rotate_mod];exact r78
    · have good := lfit.2.2 rfl
      have ph : (x-w.q+w.G.length)%w.V.length=w.kr%w.V.length := by
        rw [←startPhase];congr 1;dsimp [x] at *;omega
      rw [lap]
      change w.V.rotate ((x-w.q)%w.V.length)=w.G++w.mark
      have adv : (w.V.rotate ((x-w.q)%w.V.length)).rotate w.G.length=w.mark++w.G := by
        rw [List.rotate_mod,List.rotate_rotate,←List.rotate_mod w.V (x-w.q+w.G.length),ph,List.rotate_mod,r78]
      have back := congrArg (fun l : Wd m => l.rotate w.mark.length) adv
      simp only [List.rotate_append_length_eq] at back
      have full (l : Wd m) (h : l.length=w.V.length) : l.rotate w.V.length=l := by
        rw [←h,List.rotate_length]
      rw [List.rotate_rotate,show w.G.length+w.mark.length=w.V.length by omega,
        full _ (List.length_rotate _ _)] at back
      exact back
  have rd := arm_read row.a r true lfit.1 (show x<y by have := w.pre.2.1.1.length_pos;dsimp [y];omega) lfit.2.1
  have f : FracPower b (if r then FreeGroup.invRev (seg (output w) x y) else seg (output w) x y) := by
    rw [rd];apply S47.frac_sub fr;rw [←GapMid.seg_eq oc.1];apply seg_sub
    · rw [co.1] at beg
      cases r <;> simp only [I,offset,x,y,ite_true,Bool.false_eq_true,ite_false] at * <;> omega
    · change row.a.armOrigin r+(if r then I.hi-x else y-I.lo) ≤ _
      change _+(I.hi-I.lo)≤_ at reach
      split <;> omega
  rw [word] at f
  cases r
  · exact ⟨hb,f⟩
  · have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    exact ⟨by simpa only [ctxR_winv,ite_true] using ax.root_inv _ hb,
      by simpa only [ite_true,FreeGroup.invRev_invRev] using fracPower_invRev f⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
