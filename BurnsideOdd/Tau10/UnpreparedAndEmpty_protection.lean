import BurnsideOdd.Tau10.UnpreparedAndEmpty_clearance

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem strict_order (row : RealizedRow w false) {i j c d : ℕ} (lt : c<d)
    (first : c ∈ chargeable row.a) (second : d ∈ chargeable row.a)
    (li : start w i<c ∧ c<start w i+w.mark.length)
    (rj : start w j<d ∧ d<start w j+w.mark.length) : i<j := by
  obtain ⟨i',_,hit,inside⟩ := cut_has_mark row first
  obtain ⟨j',_,hit',inside'⟩ := cut_has_mark row second
  obtain rfl := split_unique li inside
  obtain rfl := split_unique rj inside'
  by_contra! bad
  rcases bad.eq_or_lt with eq|low
  · rw [eq,hit] at hit';have := Option.some.inj hit';omega
  · have := mark_spacing w low;omega

theorem central_raw (row : RealizedRow w false) {l t : ℕ} (_lg : l ∈ grid w) (tg : t ∈ grid w)
    (ll : start w l<row.a.bd 1 ∧ row.a.bd 1<start w l+w.mark.length)
    (rt : start w t<row.a.bd 5 ∧ row.a.bd 5<start w t+w.mark.length) :
    row.a.cuts.raw≤start w l ∧ start w t+w.mark.length≤row.a.cuts.rawEnd := by
  have cap := (unprepared_tally row).2.1
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have live := live_pair row.a (ar.symm.trans cap)
  have a := live false;have b := live true
  change visible w (row.a.bd 0)<visible w (row.a.bd 1) at a
  change visible w (row.a.bd 5)<visible w (row.a.bd 6) at b
  obtain ⟨l0,r6⟩ := bd_ends row.a
  rw [l0] at a;rw [r6] at b;unfold visible at a b
  constructor
  · by_cases clip : row.a.clipped false
    · have ql : w.q≤start w l := by unfold start;omega
      change row.a.cuts.raw<w.q ∧ _ at clip;omega
    have pay : row.a.cuts.raw ∈ chargeable row.a := by simp [chargeable,clip]
    obtain ⟨i,_,_,inside⟩ := cut_has_mark row pay
    have ij := strict_order row (by omega : row.a.cuts.raw<row.a.bd 1) pay (by simp [chargeable]) inside ll
    have := mark_spacing w ij;omega
  · by_cases clip : row.a.clipped true
    · have e := (Finset.mem_filter.mp tg).2
      change _ ∧ stop w<row.a.cuts.rawEnd at clip;omega
    have pay : row.a.cuts.rawEnd ∈ chargeable row.a := by simp [chargeable,clip]
    obtain ⟨i,_,_,inside⟩ := cut_has_mark row pay
    have ij := strict_order row (by omega : row.a.bd 5<row.a.cuts.rawEnd) (by simp [chargeable]) pay rt inside
    have := mark_spacing w ij;omega

private theorem retained {α : Type*} {Z hit pre h post M : List α} {x y n : ℕ}
    (z : Z.take n <+: hit) (len : n≤Z.length) (xy : x≤y) (copy : y≤n) (form : hit=pre++h++post)
    (early : y≤pre.length) (read : seg Z x y=M) :
    ∃ J tail rest, Z=J++M++tail ∧ pre=J++M++rest ∧ J.length=x := by
  obtain ⟨endp,hend⟩ := z
  have same : Z.take y=pre.take y := by
    have e := congrArg (List.take y) (hend.trans form)
    rw [List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,
      Nat.min_eq_left copy,List.take_append_of_le_length (by rw [List.length_append];omega),
      List.take_append_of_le_length early] at e
    exact e
  have joint := take_seg Z xy
  rw [read] at joint
  refine ⟨Z.take x,Z.drop y,pre.drop y,?_,?_,by rw [List.length_take];omega⟩
  · rw [joint,List.take_append_drop]
  · rw [joint,same,List.take_append_drop]

theorem protected_mark_for (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (r : Bool) (site : UDonor row.a r) (actual : Bool)
    (label : actual=true → Displayed row.a (!r)) :
    let C := ctxR s.val
    let P := beforeTail row.a (!r)
    ∃ i ∈ grid w,
      (start w i < (if r then row.a.bd 1 else row.a.bd 5) ∧
        (if r then row.a.bd 1 else row.a.bd 5)<start w i+w.mark.length) ∧
      ∃ c ∈ C.Root, ∃ m d U v pre h post b back J tail rest,
        let hit := C.can (P++v++U)
        let H := P++(GapMid.pw c (if actual then m else 80)++d)++U
        let M := if !r then FreeGroup.invRev w.mark else w.mark
        31≤m ∧ row.a.operand (!r)=P++(GapMid.pw c m++d)++U ∧
        TurnG C H hit P (GapMid.pw c (if actual then m else 80)++d) U c v ∧ TurnG C hit H pre h post b back ∧
        C.HatOcc P (GapMid.pw c (if actual then m else 80)++d) U pre h post ∧ b.length=c.length ∧ (if actual then 54 else n-101)*c.length<h.length ∧ h.length<(n-(if actual then 33 else 60))*c.length ∧
        row.a.rawWord (!r)=J++M++tail ∧ pre=J++M++rest ∧ J.length=(readerMark row.a (!r) i).lo := by
  obtain ⟨j,mj,l,lg,t,tg,lt,left,right,c,hc,m,d,U,v,pre,h,post,b,back,many,word,turn,ret,hat,bl,low,high,cp,clear⟩ :=
    return_clearance_for odd floor row r site actual label
  obtain ⟨rawL,rawR⟩ := central_raw row lg tg left right
  have gap := mark_spacing w lt
  have pos := mark_pos w
  have ⟨_,jl,jh⟩ := Finset.mem_filter.mp mj
  obtain ⟨eq0,eq6⟩ := bd_ends row.a
  have pq := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have rawE : row.a.cuts.rawEnd=row.a.cuts.raw+(row.a.cuts.qq-row.a.cuts.pp) := rfl
  have q (j : ℕ) : w.q≤start w j := by unfold start;omega
  have e := (Finset.mem_filter.mp (Finset.mem_filter.mp mj).1).2
  cases r
  · refine ⟨t,tg,right,c,hc,m,d,U,v,pre,h,post,b,back,?_⟩
    have read := UnpreparedAndEmpty.raw_read row tg (by omega) rawR true
    change visible w (row.a.bd 0)≤_ at jl
    change _≤visible w (row.a.bd 1) at jh
    rw [eq0] at jl;unfold visible at jl jh
    have first := q j
    simp only [Bool.not_false,Bool.false_eq_true,ite_false] at cp clear
    obtain ⟨J,tail,rest,z,p,ind⟩ := retained cp (Nat.sub_le ..) (by change _≤_;simp only [readerMark,ite_true,Bool.false_eq_true,ite_false] <;> omega)
      (by simp only [readerMark,Layout.rawWord,FreeGroup.invRev_length,ite_true,ite_false,Bool.false_eq_true] <;> omega) ret.hA
      (by simp only [readerMark,rawPos,ite_true,Bool.false_eq_true,ite_false] at clear ⊢ <;> omega) read
    exact ⟨J,tail,rest,many,word,turn,ret,hat,bl,low,high,z,p,ind⟩
  · refine ⟨l,lg,left,c,hc,m,d,U,v,pre,h,post,b,back,?_⟩
    have read := UnpreparedAndEmpty.raw_read row lg rawL (by omega) false
    change visible w (row.a.bd 5)≤_ at jl
    change _≤visible w (row.a.bd 6) at jh
    rw [eq6] at jh;unfold visible at jl jh
    have first := q j
    simp only [Bool.not_true,ite_true] at cp clear
    obtain ⟨J,tail,rest,z,p,ind⟩ := retained cp (Nat.sub_le ..) (by simp only [readerMark,ite_true,Bool.false_eq_true,ite_false] <;> omega)
      (by simp only [readerMark,Layout.rawWord,FreeGroup.invRev_length,ite_true,ite_false,Bool.false_eq_true] <;> omega) ret.hA
      (by simp only [readerMark,rawPos,ite_true,Bool.false_eq_true,ite_false] at clear ⊢ <;> omega) read
    exact ⟨J,tail,rest,many,word,turn,ret,hat,bl,low,high,z,p,ind⟩

theorem protected_mark (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (r : Bool) (site : UDonor row.a r) :
    let C := ctxR s.val
    let P := beforeTail row.a (!r)
    ∃ i ∈ grid w,
      (start w i < (if r then row.a.bd 1 else row.a.bd 5) ∧
        (if r then row.a.bd 1 else row.a.bd 5)<start w i+w.mark.length) ∧
      ∃ c ∈ C.Root, ∃ m d U v pre h post b back J tail rest,
        let hit := C.can (P++v++U)
        let H := P++(GapMid.pw c 80++d)++U
        let M := if !r then FreeGroup.invRev w.mark else w.mark
        31≤m ∧ row.a.operand (!r)=P++(GapMid.pw c m++d)++U ∧
        TurnG C H hit P (GapMid.pw c 80++d) U c v ∧ TurnG C hit H pre h post b back ∧
        b.length=c.length ∧ (n-101)*c.length<h.length ∧ h.length<(n-60)*c.length ∧
        row.a.rawWord (!r)=J++M++tail ∧ pre=J++M++rest ∧ J.length=(readerMark row.a (!r) i).lo := by
  obtain ⟨i,gi,sp,c,hc,m,d,U,v,pre,h,post,b,back,J,T,R,many,word,tr,ret,_,bl,lo,hi,z,p,idx⟩ := protected_mark_for odd floor row r site false (by simp)
  exact ⟨i,gi,sp,c,hc,m,d,U,v,pre,h,post,b,back,J,T,R,many,word,tr,ret,bl,lo,hi,z,p,idx⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
