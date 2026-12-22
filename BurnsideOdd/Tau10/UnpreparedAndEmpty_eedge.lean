import BurnsideOdd.Tau10.UnpreparedAndEmpty_elater

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Sp12X WindowBranches L510

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def ClipEdgeAt (row : RealizedRowX w true) (r : Bool) (e₁ e₂ : Wd m) : Prop :=
  ∃ i∈(row.a.arm (!r)).marks w,
      let o := !r
      let C := ctxR s.val
      let P := prepFront row.a.cuts e₁ e₂ o
      ∃ L z S S' c, c∈C.Root ∧ ∃ m d U, 31≤m ∧ d <+: c ∧
        row.a.operand o=P++(GapMid.pw c m++d)++U ∧
        C.LongOcc 53 (row.a.rawWord o) L z S ∧ C.LongOcc 53 (row.a.operand o) L z S' ∧
        L.length+z.length≤(readerMark row.a o i).lo ∧ SharedGuard row.a o L.length ∧
        (∀ (f : Bool) j v, OccAt C 53 (if f then row.a.operand o else row.a.rawWord o) j v →
          L.length<j → (readerMark row.a o i).hi≤j) ∧
        ∀ q, succOf L.length (TState.ofWord C 53 (row.a.operand o)).labels=some q →
          q=P.length ∨ (P.length+20*c.length<q ∧ ¬(TState.ofWord C 53 (row.a.operand o)).EssNonIso C L.length q)

open private outer_before from BurnsideOdd.Tau10.UnpreparedAndEmpty_cliprows in
theorem counted_edge_at (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) (r : Bool) (e₁ e₂ : Wd m)
    (prot : ProtectedE row.a r (prepFront row.a.cuts e₁ e₂ (!r)))
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩)
    (cl : row.a.clipped (!r)) (mark : ClipMarkAt row r e₁ e₂) : ClipEdgeAt row r e₁ e₂ := by
  classical
  obtain ⟨c,hc,m,d,U,i,many,pd,mi,unt,formW,starts⟩ := mark
  have live := live_pair row.a ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key))
  have old := original_p row.a (empty_data row.toRealizedRow e key).1
  obtain ⟨L₀,z₀,S₀,D,tr,cut,_⟩ := facing_at_cut row.a floor old (!r) (live _)
  have all (L z S : Wd _) (oc : (ctxR s.val).LongOcc 53 (row.a.rawWord (!r)) L z S)
      (early : L.length<(readerMark row.a (!r) i).hi) : SameHat row.a (!r) L z S :=
    prepared_clip_hats odd floor row.toRealizedRow e key slots r prot mi oc ((unt false L z S oc).resolve_right early.not_ge)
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
  have edge := arm_edge row.a live o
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
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have can : row.a.operand o∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact inverse_fixed row.a odd floor
    · exact row.a.ops.fixedA
  have ⟨hyp,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor can
  refine ⟨i,mi,L,z,Sr,Sf,c,hc,m,d,U,many,pd,formW,hr,hf,stop,sh,
    fun f j v occ lt => lim f j v occ (idx ▸ lt),?_⟩
  intro q succ
  obtain ⟨v,P,R,oc,qi⟩ := OccAt.of_label ax hyp (succOf_mem _ succ)
  have qlt := ofWord_succOf_lt _ (TState.ofWord_sorted ax hyp) succ
  have after := lim true q v ⟨P,R,oc,qi⟩ (idx ▸ qlt)
  have alt := starts _ _ _ oc (by change row.a.armOrigin o≤P.length;dsimp only [I] at after;omega)
  rw [qi] at alt
  exact alt.imp_right fun later => ⟨later,prepared_later odd floor row.toRealizedRow e key slots r mi hc many formW hf stop succ (by omega)⟩

theorem counted_edge (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true)
    (key : (row.kind,Budget.tuple row.b)=(.E,0,2,2,1,0,6)) :
    ∃ r e₁ e₂, ProtectedE row.a r (prepFront row.a.cuts e₁ e₂ (!r)) ∧
      row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩ ∧ row.a.clipped (!r) ∧ ∃ i∈(row.a.arm (!r)).marks w,
      let o := !r
      let C := ctxR s.val
      let P := prepFront row.a.cuts e₁ e₂ o
      ∃ L z S S' c, c∈C.Root ∧ ∃ m d U, 31≤m ∧ d <+: c ∧
        row.a.operand o=P++(GapMid.pw c m++d)++U ∧
        C.LongOcc 53 (row.a.rawWord o) L z S ∧ C.LongOcc 53 (row.a.operand o) L z S' ∧
        L.length+z.length≤(readerMark row.a o i).lo ∧ SharedGuard row.a o L.length ∧
        (∀ (f : Bool) j v, OccAt C 53 (if f then row.a.operand o else row.a.rawWord o) j v →
          L.length<j → (readerMark row.a o i).hi≤j) ∧
        ∀ q, succOf L.length (TState.ofWord C 53 (row.a.operand o)).labels=some q →
          q=P.length ∨ (P.length+20*c.length<q ∧ ¬(TState.ofWord C 53 (row.a.operand o)).EssNonIso C L.length q) := by
  obtain ⟨r,e₁,e₂,prot,slots,_,mark⟩ := counted_two_clip_mark odd floor row key
  have clct := (congrArg (fun q : Tuple => q.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.1) key)
  have cl : row.a.clipped (!r) := by
    change bit _ + bit _=2 at clct
    cases r <;> unfold bit at clct <;> split_ifs at clct <;> first | assumption | omega
  exact ⟨r,e₁,e₂,prot,slots,cl,counted_edge_at odd floor row 2 key r e₁ e₂ prot slots cl mark⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
