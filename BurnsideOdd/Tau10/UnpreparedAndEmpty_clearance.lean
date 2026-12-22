import BurnsideOdd.Tau10.UnpreparedAndEmpty_prefix
import BurnsideOdd.Tau10.UnpreparedAndEmpty_grid

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem central_labels (row : RealizedRow w false) :
    ∃ l ∈ grid w, ∃ t ∈ grid w, l<t ∧
      start w l<row.a.bd 1 ∧ row.a.bd 1<start w l+w.mark.length ∧
      start w t<row.a.bd 5 ∧ row.a.bd 5<start w t+w.mark.length := by
  obtain ⟨l,lg,leq,ll,lh⟩ := cut_has_mark row (c:=row.a.bd 1) (by simp [chargeable])
  obtain ⟨t,tg,teq,tl,th⟩ := cut_has_mark row (c:=row.a.bd 5) (by simp [chargeable])
  have slots := (unprepared_data row).2.1
  have flat := slot_dead row.a 3 (by simp [Spelling.words]) (by simp [slots,Spelling.words])
  have cs := congrArg (fun q : Tuple => q.2.2.2.1) row.counts
  have one := (unprepared_tally row).2.2.1
  change row.b.sides=(row.a.slot 1).live+(row.a.slot 3).live at cs
  have mid : row.a.bd 1<row.a.bd 5 := by
    have eq : row.a.bd 2=row.a.bd 5 := by simp [Layout.bd,slots,Spelling.words]
    change row.b.sides=bit (visible w (row.a.bd 1)<visible w (row.a.bd 2))+_ at cs
    rw [flat,eq] at cs
    unfold bit visible at cs;split at cs <;> omega
  have ne : l≠t := by intro eq;rw [eq,teq] at leq;have := Option.some.inj leq;omega
  refine ⟨l,lg,t,tg,?_,ll,lh,tl,th⟩
  by_contra! bad
  have := mark_spacing w (show t<l by omega);omega

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
private theorem after_pair (floor : 377≤n) {a : Layout w} (r : Bool) {I : Span}
    {hit pre h post : Wd m} (form : hit=pre++h++post) (fr : (ctxR s.val).IsFrac h)
    (room : w.q≤I.lo ∧ I.hi≤stop w) (raw : a.cuts.raw≤I.lo ∧ I.lo≤I.hi ∧ I.hi≤a.cuts.rawEnd)
    (two : 1<(I.marks w).card) {z : ℕ} (common : (a.rawWord r).take z <+: hit)
    (zfit : z≤(a.rawWord r).length) (toHit : z≤pre.length+h.length)
    (far : (inSpan a r I).hi≤z) : (inSpan a r I).lo<pre.length := by
  by_contra! early
  let lo := (inSpan a r I).lo
  let hi := (inSpan a r I).hi
  have cut : seg (a.rawWord r) lo hi=seg hit lo hi := by
    obtain ⟨tail,e⟩ := common
    unfold S71d.seg
    rw [←e,List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,Nat.min_eq_left far]
  have sub : seg (a.rawWord r) lo hi <:+: h := by
    rw [cut,←GapMid.seg_eq form];exact seg_sub hit early (by dsimp [hi];omega)
  have read := inward_read a r I raw.1 raw.2.1 raw.2.2
  exact two.not_ge (read_housing floor room.1 room.2 r read (by
    obtain ⟨b,hb,frac⟩ := fr
    exact ⟨b,hb,S47.frac_sub frac sub⟩))

private theorem housed_pair {j i : ℕ} {I : Span} (ne : j≠i)
    (a : j ∈ I.marks w) (b : i ∈ I.marks w) : 1<(I.marks w).card := by
  by_contra! one;exact ne (Finset.card_le_one.mp one j a i b)

theorem return_clearance_for (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (r : Bool) (site : UDonor row.a r) (actual : Bool)
    (label : actual=true → Displayed row.a (!r)) :
    let C := ctxR s.val
    let P := beforeTail row.a (!r)
    let Z := row.a.rawWord (!r)
    ∃ j ∈ (row.a.arm r).marks w, ∃ l ∈ grid w, ∃ t ∈ grid w, l<t ∧
      (start w l<row.a.bd 1 ∧ row.a.bd 1<start w l+w.mark.length) ∧
      (start w t<row.a.bd 5 ∧ row.a.bd 5<start w t+w.mark.length) ∧
      ∃ c ∈ C.Root, ∃ m d U v pre h post b back,
        let H := P++(GapMid.pw c (if actual then m else 80)++d)++U
        let hit := C.can (P++v++U)
        31≤m ∧ row.a.operand (!r)=P++(GapMid.pw c m++d)++U ∧
        TurnG C H hit P (GapMid.pw c (if actual then m else 80)++d) U c v ∧
        TurnG C hit H pre h post b back ∧ C.HatOcc P (GapMid.pw c (if actual then m else 80)++d) U pre h post ∧ b.length=c.length ∧
        (if actual then 54 else n-101)*c.length<h.length ∧ h.length<(n-(if actual then 33 else 60))*c.length ∧
        Z.take (Z.length-(readerMark row.a r j).lo) <+: hit ∧
        rawPos row.a (!r) (if r then start w t else start w l+w.mark.length)<pre.length := by
  obtain ⟨l,lg,t,tg,lt,ll,lh,tl,th⟩ := central_labels row
  obtain ⟨j,mj,c,hc,m,d,U,v,pre,h,post,b,back,many,word,turn,copy,reach,ret,hat,bl,lower,upper⟩ :=
    unprepared_prefix_for odd floor row r site actual label
  refine ⟨j,mj,l,lg,t,tg,lt,⟨ll,lh⟩,⟨tl,th⟩,c,hc,m,d,U,v,pre,h,post,b,back,many,word,turn,ret,hat,bl,lower,upper,copy,?_⟩
  have ⟨jg,jlo,jhi⟩ := Finset.mem_filter.mp mj
  have jt := (Finset.mem_filter.mp jg).2
  have lh' := (Finset.mem_filter.mp lg).2
  have th' := (Finset.mem_filter.mp tg).2
  have gap := mark_spacing w lt
  have ql (i : ℕ) : w.q≤start w i := by unfold start;omega
  have pq := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have b1 := bd_mono row.a (by decide : 0≤1)
  have b5 := bd_mono row.a (by decide : 5≤6)
  obtain ⟨b0,b6⟩ := bd_ends row.a
  rw [b0] at b1;rw [b6] at b5
  have pos := mark_pos w
  have rawE : row.a.cuts.rawEnd=row.a.cuts.raw+(row.a.cuts.qq-row.a.cuts.pp) := rfl
  cases r
  · let I : Span := ⟨start w j,start w l+w.mark.length⟩
    change visible w (row.a.bd 0) ≤ start w j at jlo
    change start w j+w.mark.length ≤ visible w (row.a.bd 1) at jhi
    rw [b0] at jlo
    unfold visible at jlo jhi
    have first := ql j;have mid := ql l
    have edge : start w j+w.mark.length≤row.a.bd 1 := by omega
    have ne : j≠l := by rintro rfl;omega
    have order : j<l := by
      by_contra! bad;have := mark_spacing w (show l<j by omega);omega
    have sep := mark_spacing w order
    have rawj : row.a.cuts.raw≤start w j := by omega
    apply after_pair floor true ret.hA ret.max.1 (I:=I) ⟨first,lh'⟩
      ⟨rawj,by dsimp [I];omega,by dsimp [I];omega⟩
      (housed_pair ne (Finset.mem_filter.mpr ⟨jg,le_rfl,by dsimp [I];omega⟩)
        (Finset.mem_filter.mpr ⟨lg,by dsimp [I];omega,le_rfl⟩)) copy (Nat.sub_le ..) reach
    simp [inSpan,rawPos,I,Layout.rawWord,readerMark]
  · let I : Span := ⟨start w t,start w j+w.mark.length⟩
    change visible w (row.a.bd 5) ≤ start w j at jlo
    change start w j+w.mark.length ≤ visible w (row.a.bd 6) at jhi
    rw [b6] at jhi;unfold visible at jlo jhi
    have first := ql j;have mid := ql t
    have edge : row.a.bd 5≤start w j := by omega
    have ne : t≠j := by rintro rfl;omega
    have order : t<j := by
      by_contra! bad;have := mark_spacing w (show j<t by omega);omega
    have sep := mark_spacing w order
    have rawj : start w j+w.mark.length≤row.a.cuts.rawEnd := by omega
    apply after_pair floor false ret.hA ret.max.1 (I:=I) ⟨mid,jt⟩
      ⟨by dsimp [I];omega,by dsimp [I];omega,rawj⟩
      (housed_pair ne (Finset.mem_filter.mpr ⟨tg,le_rfl,by dsimp [I];omega⟩)
        (Finset.mem_filter.mpr ⟨jg,by dsimp [I];omega,le_rfl⟩)) copy (Nat.sub_le ..) reach
    simp only [inSpan,rawPos,I,Layout.rawWord,readerMark,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
