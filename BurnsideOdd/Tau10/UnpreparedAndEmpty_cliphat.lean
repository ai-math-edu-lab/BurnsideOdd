import BurnsideOdd.Tau10.UnpreparedAndEmpty_singleton

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem before_central (row : RealizedRow w false) (r : Bool) {i j : ℕ}
    (mi : i∈(row.a.arm (!r)).marks w) (gj : j∈grid w)
    (split : start w j<(if r then row.a.bd 1 else row.a.bd 5) ∧
      (if r then row.a.bd 1 else row.a.bd 5)<start w j+w.mark.length) :
    (readerMark row.a (!r) i).hi≤(readerMark row.a (!r) j).lo ∧
    seg (row.a.rawWord (!r)) (readerMark row.a (!r) i).lo (readerMark row.a (!r) i).hi =
      (if !r then FreeGroup.invRev w.mark else w.mark) := by
  obtain ⟨gi,left,right⟩ := Finset.mem_filter.mp mi
  have inside := (Finset.mem_filter.mp gi).2
  have jj := (Finset.mem_filter.mp gj).2
  have v := mark_pos w
  have qi (z : ℕ) : w.q≤start w z := by unfold start;omega
  have b1 := qi i
  have b2 := qi j
  obtain ⟨lo,hi⟩ := bd_ends row.a
  have ar := congrArg (fun t : Tuple => t.2.2.1) row.counts
  have live := live_pair row.a (ar.symm.trans (unprepared_tally row).2.1)
  have le := live false
  have re := live true
  change visible w (row.a.bd 0)<visible w (row.a.bd 1) at le
  change visible w (row.a.bd 5)<visible w (row.a.bd 6) at re
  rw [lo] at le;rw [hi] at re
  have pq := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have endp : row.a.cuts.rawEnd=row.a.cuts.raw+(row.a.cuts.qq-row.a.cuts.pp) := rfl
  obtain ⟨u,gu,v',gv,ord₀,ll,lh,rc⟩ := central_labels row
  have lc := And.intro ll lh
  have gaps := mark_spacing w ord₀
  have ⟨outerL,outerR⟩ := central_raw row gu gv lc rc
  cases r
  · change visible w (row.a.bd 5)≤_ at left
    change _≤visible w (row.a.bd 6) at right
    rw [hi] at right;unfold visible at left right le re
    have ord : j < i := by by_contra! bad;have := start_mono w bad;dsimp at split;omega
    have dis := mark_spacing w ord
    have same : v'=j := split_unique rc split
    subst v'
    exact ⟨by simp only [readerMark,Bool.not_false,ite_true];dsimp at split;omega,
      UnpreparedAndEmpty.raw_read row gi (by dsimp at split;omega) (by omega) true⟩
  · change visible w (row.a.bd 0)≤_ at left
    change _≤visible w (row.a.bd 1) at right
    rw [lo] at left;unfold visible at left right le re
    have ord : i < j := by by_contra! bad;have := start_mono w bad;dsimp at split;omega
    have dis := mark_spacing w ord
    have same : u=j := split_unique lc split
    subst u
    exact ⟨by simp only [readerMark,Bool.not_true,Bool.false_eq_true,ite_false];omega,
      UnpreparedAndEmpty.raw_read row gi (by omega) (by dsimp at split;omega) false⟩

open private facing_tenth from BurnsideOdd.Tau10.UnpreparedAndEmpty_prefix in
theorem clip_hats (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false) (r : Bool)
    (site : UDonor row.a r) {i : ℕ} (mi : i∈(row.a.arm (!r)).marks w)
    {L z S : Wd m} (og : (ctxR s.val).LongOcc 53 (row.a.rawWord (!r)) L z S)
    (before : L.length+z.length≤(readerMark row.a (!r) i).lo) :
    ∃ fixedS rawP fixedP hat rawS fixedR,
      row.a.operand (!r)=L++z++fixedS ∧
      (ctxR s.val).HatOcc L z S rawP hat rawS ∧ (ctxR s.val).HatOcc L z fixedS fixedP hat fixedR := by
  let C := ctxR s.val
  obtain ⟨j,gj,split,c,hc,m,d,U,v,pre,h,post,b,back,J,t,rest,many,word,turn,ret,bl,low,high,raw,stored,index⟩ :=
    protected_mark odd floor row r site
  let M := if !r then FreeGroup.invRev w.mark else w.mark
  have ⟨earlier,mark⟩ := before_central row r mi gj split
  change _=M at mark
  change row.a.rawWord (!r)=J++M++t at raw
  change pre=J++M++rest at stored
  have ⟨a,ha,Q,mq⟩ := facing_tenth row floor r
  have mform : M=Q++GapMid.pw a 10 := by cases r <;> simpa [M] using mq
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have cap := (unprepared_tally row).2.1
  have ar := congrArg (fun t : Tuple => t.2.2.1) row.counts
  have edge := arm_edge row.a (live_pair row.a (ar.symm.trans cap)) (!r)
  have ci := mark_coords row.a (!r) mi
  have pos := mark_pos w
  obtain ⟨Jh,rp,hp,hat,sr,sh,front,wHat,hHat⟩ := common_guard odd floor row (!r) hc many word og (by omega)
  have len : (L++z).length≤J.length := by rw [List.length_append];omega
  have sub : L++z <+: J := List.prefix_of_prefix_length_le (og.1 ▸ (List.prefix_append _ S))
    (raw ▸ ((List.prefix_append J M).trans (List.prefix_append _ t))) len
  obtain ⟨X,cut⟩ := sub
  have orig : row.a.rawWord (!r)=L++z++X++(M++t) := by rw [raw,←cut];simp only [List.append_assoc]
  have suff : S=X++M++t := List.append_cancel_left (as:=L++z) (by rw [←og.1,orig];simp only [List.append_assoc])
  have xm : M <:+: X := by
    rw [←mark,←GapMid.seg_eq orig]
    apply seg_sub _ (by rw [List.length_append];omega) ?_
    have := congrArg List.length cut
    simp only [List.length_append] at this ⊢;omega
  have sep : C.Sep X := ⟨GapMid.pw a 10,a,ha,⟨10,List.infix_refl _⟩,
    (mform ▸ (List.suffix_append Q _).isInfix).trans xm,by rw [GapMid.length_pw];rfl⟩
  have canX : row.a.cuts.X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) := row.a.cuts.win.1.2.2.2.1.1.2.2.2.2.1
  have scan : row.a.rawWord (!r) ∈ S47.SCan C ((n:ℚ)-115) := by
    cases r
    · change FreeGroup.invRev row.a.cuts.X ∈ _
      simpa only [ctxR_winv] using GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) canX
    · exact canX
  have std := ctxR_std s.val (by decide) (by omega)
  have hyp := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  obtain ⟨b₀,hb,fb,price⟩ := og.2.2
  have lim := scan.2 b₀ hb z ⟨L,S,og.1.symm⟩ fb
  have reserve : z.length+31*b₀.length≤n*b₀.length := by
    have : (z.length:ℚ)+31*b₀.length≤(n:ℚ)*b₀.length := by nlinarith [Nat.cast_nonneg (α:=ℚ) b₀.length]
    exact_mod_cast this
  obtain ⟨P,g,S',rawHat⟩ := ax.hatOcc_exists (og.1 ▸ scan.1) og.2.1 hb fb (by change 11*_≤_;omega)
    (by change _+2*(10*_)≤n*_;omega)
  obtain ⟨N,nn,s'⟩ := protected_next std (by change 52≤53;decide) hyp og
    (Q:=[]) (first:=X) (rest:=M++t) (by simpa only [List.nil_append,List.append_assoc] using suff) sep rawHat
  let F := X++Q
  let R := Jh++(GapMid.pw c 80++d)++U
  have rawH : C.HatOcc L z (F++GapMid.pw a 10++t) P g S' := by
    simpa only [suff,mform,F,List.append_assoc] using rawHat
  have rpre : pre=L++z++F++GapMid.pw a 10++rest := by
    simp only [stored,←cut,mform,F,List.append_assoc]
  have ret' := ret
  rw [ret.hA,rpre] at ret'
  have hh : beforeTail row.a (!r)++(GapMid.pw c 80++d)++U=L++z++R := by
    simp only [front,R,List.append_assoc]
  obtain ⟨_,same⟩ := square_hats ax rfl rfl floor ha ret' hh (by change (n-101)*b.length<h.length;rwa [bl]) (by change h.length<(n-60)*b.length;rwa [bl]) hb fb (by omega)
    reserve rawH hHat (B:=N++Q) (by simpa only [mform,List.append_assoc] using s') (by simp [nn])
  refine ⟨_,P,rp,g,S',sr,?_,rawHat,same.symm ▸ wHat⟩
  rw [word,front];simp only [List.append_assoc]

end BurnsideOdd.TenRows.UnpreparedAndEmpty
