import BurnsideOdd.Tau10.UnpreparedAndEmpty_shared

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private tail_read from BurnsideOdd.Tau10.RowConstruction_donor in
theorem onset_lower (floor : 377≤n) (row : RealizedRow w false) (r : Bool) (site : UDonor row.a r)
    {P z S : Wd m} (oc : (ctxR s.val).LongOcc 53 (row.a.operand (!r)) P z S)
    (start : row.a.armOrigin (!r)≤P.length) : (beforeTail row.a (!r)).length≤P.length := by
  by_contra! early
  let C := ctxR s.val
  let o := !r
  let A := row.a.operand o
  let B := beforeTail row.a o
  let L := armPrefix row.a o
  let T := (s.val.dec (k+1) row.a.ops.A row.a.ops.B).X
  let D := donorSide row.a o
  have sp := (unprepared_data row).2
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨slots,_,aw,bw,tri,_⟩ := sp
  have part : B=L++D := by cases r <;> simp [B,L,D,o,beforeTail,armPrefix,donorSide,slots,FreeGroup.invRev_append]
  have word : A=B++T := by
    cases r
    · change FreeGroup.invRev row.a.ops.B=_
      rw [bw];simp only [B,T,o,Bool.not_false,beforeTail,ite_true,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
    · exact aw
  have sh : S47.Short C 10 D := by
    cases r
    · simpa only [C,D,donorSide,o,Bool.not_false,ite_true,ctxR_S,ctxR_winv] using
        LayLarge.short_winv s.val ax (S47.side_short ax ⟨_,_,_,tri,Or.inr (Or.inl rfl)⟩)
    · exact S47.side_short ax ⟨_,_,_,tri,Or.inl rfl⟩
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have live := live_pair row.a (ar.symm.trans (unprepared_tally row).2.1)
  have edge := arm_edge row.a live o
  have band := band_twelve row.a floor row.hypotheses.1 o true (live _)
  change S47.Short C 12 (seg A (row.a.armOrigin o) _) at band
  change L.length=_ at edge
  have dseg : seg A L.length B.length=D := by
    have eq : A=L++D++T := by rw [word,part]
    simpa only [part,List.length_append] using GapMid.seg_eq eq
  rw [←edge] at band
  have short : S47.Short C 22 (seg A P.length B.length) := by
    apply S47.Short.infix (X:=seg A (row.a.armOrigin o) B.length)
    · change S47.Short C (12+10) _
      rw [←GapMid.seg_append A (by omega : row.a.armOrigin o≤L.length)
        (by rw [part,List.length_append];omega : L.length≤B.length)
        (by rw [word];simp : B.length≤A.length),dseg]
      exact band.append sh
    · exact seg_sub A start le_rfl
  obtain ⟨b,hb,fr,big⟩ := oc.2.2
  have rd : FracPower b (seg A P.length (P.length+z.length)) := by rw [GapMid.seg_eq oc.1];exact fr
  have cap := piece ax hb rd rfl short le_rfl (by rw [word];simp)
  let j := P.length+z.length-B.length
  have zl : P.length+z.length≤A.length := by change _≤(row.a.operand (!r)).length;rw [oc.1];simp
  have al := congrArg List.length word
  simp only [List.length_append] at al
  change P.length<B.length at early
  have reads := tail_read word oc hb fr early (L:=j) (by dsimp [j];omega)
    (by dsimp [j];omega) (by dsimp [j];omega)
  have donor := donor_reads row.a (unprepared_data row).2 r site
  have conflict := fixed_suffix row.a floor (unprepared_data row).2
  cases r
  · exact conflict ⟨donor,reads⟩
  · exact conflict ⟨reads,donor⟩

theorem onset_or_later (floor : 377≤n) (row : RealizedRow w false) (r : Bool) (site : UDonor row.a r)
    {P z S c d U : Wd m} {l : ℕ} (hc : c∈(ctxR s.val).Root) (many : 31≤l) (pd : d <+: c)
    (word : row.a.operand (!r)=beforeTail row.a (!r)++(GapMid.pw c l++d)++U)
    (oc : (ctxR s.val).LongOcc 53 (row.a.operand (!r)) P z S)
    (start : row.a.armOrigin (!r)≤P.length) :
    P.length=(beforeTail row.a (!r)).length ∨ (beforeTail row.a (!r)).length+20*c.length<P.length := by
  have le := onset_lower floor row r site oc start
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl eq.symm
  obtain ⟨b,hb,fr,big⟩ := oc.2.2
  let B := beforeTail row.a (!r)
  let u := GapMid.pw c l++d
  have sub : FracPower c u := by
    obtain ⟨t,ct⟩ := pd
    refine ⟨l+1,[],t,?_⟩
    simp only [List.nil_append,u,List.append_assoc,ct,←S71d.pow_succ_eq']
  have fc : FracPower c (seg (row.a.operand (!r)) B.length (B.length+u.length)) := by
    rw [GapMid.seg_eq word];exact sub
  have bound := stop10 (hyps s.val (by omega) (by decide) (by omega)).1 rfl oc.1
    (List.prefix_refl z) oc.2.1 hb fr (by omega) hc lt fc
  have sz := Nat.mul_le_mul_right c.length many
  simp only [u,List.length_append,GapMid.length_pw] at bound
  exact Or.inr (by change B.length+20*c.length<P.length;omega)

end BurnsideOdd.TenRows.UnpreparedAndEmpty
