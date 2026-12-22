import BurnsideOdd.Tau10.UnpreparedAndEmpty_later

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Sp12X WindowBranches L510

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private outer_before from BurnsideOdd.Tau10.UnpreparedAndEmpty_cliprows in
theorem clipped_edge (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (test : USite .marked row ∨ USite .twoClips row) :
    ∃ r, UDonor row.a r ∧ row.a.clipped (!r) ∧ ∃ i∈(row.a.arm (!r)).marks w,
      let o := !r
      let C := ctxR s.val
      let P := beforeTail row.a o
      ∃ L z S S' c, c∈C.Root ∧ ∃ m d U, 31≤m ∧ d <+: c ∧ d.length<c.length ∧
        row.a.operand o=P++(GapMid.pw c m++d)++U ∧ C.MaxOcc P (GapMid.pw c m++d) U ∧
        C.LongOcc 53 (row.a.rawWord o) L z S ∧ C.LongOcc 53 (row.a.operand o) L z S' ∧
        L.length+z.length≤(readerMark row.a o i).lo ∧ SharedGuard row.a o L.length ∧
        (∀ (f : Bool) j v, OccAt C 53 (if f then row.a.operand o else row.a.rawWord o) j v →
          L.length<j → (readerMark row.a o i).hi≤j) ∧
        ∀ q, succOf L.length (TState.ofWord C 53 (row.a.operand o)).labels=some q →
          q=P.length ∨ (P.length+20*c.length<q ∧ ¬(TState.ofWord C 53 (row.a.operand o)).EssNonIso C L.length q) := by
  classical
  obtain ⟨r,site,cl,i,mi,unt,⟨L₀,z₀,S₀,D,tr,cut,_⟩,all⟩ := clipped_singletons odd floor row test
  let o := !r
  let C := ctxR s.val
  let I := readerMark row.a o i
  let word := fun f : Bool => if f then row.a.operand o else row.a.rawWord o
  let seen := fun j => ∃ f v, OccAt C 53 (word f) j v
  let g := Nat.findGreatest seen (I.hi-1)
  have old : seen L₀.length := ⟨false,z₀,L₀,S₀,tr.1,rfl⟩
  have oc := outer_before row.a o cl
  have ci := mark_coords row.a o mi
  have mp := mark_pos w
  have eq := congrArg List.length cut
  simp only [List.length_take,List.length_append] at eq
  have fi : L₀.length<I.hi := by change _<(readerMark row.a o i).hi;change _≤_ at oc;change _=_+_+_ at eq;dsimp [o] at *;omega
  have ok := Nat.findGreatest_spec (by omega : L₀.length≤I.hi-1) old
  have gr : g<I.hi := by have := Nat.findGreatest_le (P:=seen) (n:=I.hi-1);dsimp only [g];omega
  have lim (f : Bool) (j v) (occ : OccAt C 53 (word f) j v) (lt : g<j) : I.hi≤j := by
    by_contra! pre
    have le : j≤g := Nat.le_findGreatest (by omega : j≤I.hi-1) (show seen j from ⟨f,v,occ⟩)
    omega
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have edge := arm_edge row.a (live_pair row.a (ar.symm.trans (unprepared_tally row).2.1)) o
  obtain ⟨f,z,L,S,occ,idx⟩ := ok
  change L.length=g at idx
  have stop := (unt f L z S occ).resolve_right (by change ¬I.hi≤L.length;omega)
  change L.length+z.length≤(readerMark row.a o i).lo at stop
  have early : L.length+z.length<(armPrefix row.a o).length := by dsimp [I] at *;omega
  obtain ⟨⟨Q,raw⟩,⟨Q',fixed⟩⟩ := arm_prefixes row.a o
  have both : ∃ S S', C.LongOcc 53 (row.a.rawWord o) L z S ∧ C.LongOcc 53 (row.a.operand o) L z S' := by
    cases f
    · change C.LongOcc 53 (row.a.rawWord o) L z S at occ
      obtain ⟨S',p⟩ := L519.longOcc_common_prefix (R':=Q') (raw ▸ occ) early
      exact ⟨S,S',occ,fixed ▸ p⟩
    · change C.LongOcc 53 (row.a.operand o) L z S at occ
      obtain ⟨S',p⟩ := L519.longOcc_common_prefix (R':=Q) (fixed ▸ occ) early
      exact ⟨S',S,raw ▸ p,occ⟩
  obtain ⟨Sr,Sf,hr,hf⟩ := both
  have sh := physical_shared odd floor row.a o hr early (all L z Sr hr (by change L.length<I.hi;omega))
  have sp := (unprepared_data row).2
  have donor := donor_reads row.a sp r site
  let T := (s.val.dec (k+1) row.a.ops.A row.a.ops.B).X
  have no : ¬Reads31 C (beforeTail row.a o) T := by
    have hx := fixed_suffix row.a floor sp
    cases r
    · exact fun h => hx ⟨donor,h⟩
    · exact fun h => hx ⟨h,donor⟩
  obtain ⟨b,hb,v,J,j,_,room,long,read⟩ := donor
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨c,hc,m,d,U,_,many,pd,proper,_,form,mx⟩ := receiver_line ax rfl no hb room long (S47.frac_sub read (List.suffix_append _ _).isInfix)
  have op : row.a.operand o=beforeTail row.a o++T := by
    obtain ⟨_,_,aw,bw,_⟩ := sp
    cases r
    · change FreeGroup.invRev row.a.ops.B=_;rw [bw];simp only [o,T,beforeTail,Bool.not_false,ite_true,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
    · exact aw
  have formW : row.a.operand o=beforeTail row.a o++(GapMid.pw c m++d)++U := by rw [op,form];simp only [List.append_assoc]
  have can : row.a.operand o∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact inverse_fixed row.a odd floor
    · exact row.a.ops.fixedA
  have ⟨hyp,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor can
  refine ⟨r,site,cl,i,mi,L,z,Sr,Sf,c,hc,m,d,U,many,pd,proper,formW,mx,hr,hf,stop,sh,
    fun f j v occ lt => lim f j v occ (idx ▸ lt),?_⟩
  intro q succ
  obtain ⟨v,P,R,oc,qi⟩ := OccAt.of_label ax hyp (succOf_mem _ succ)
  have qlt := ofWord_succOf_lt _ (TState.ofWord_sorted ax hyp) succ
  have after := lim true q v ⟨P,R,oc,qi⟩ (idx ▸ qlt)
  have alt := onset_or_later floor row r site hc many pd formW oc (by change row.a.armOrigin o≤P.length;dsimp only [I] at after;omega)
  rw [qi] at alt
  exact alt.imp_right fun later => ⟨later,later_isolated odd floor row r mi hc many formW hf stop succ (by omega)⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
