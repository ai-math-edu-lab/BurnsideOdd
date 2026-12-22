import BurnsideOdd.Tau10.UnpreparedAndEmpty_period

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

def Incident (a : Layout w) (r : Bool) (b : Wd m) : Prop :=
  ∃ j ∈ (a.arm r).marks w, ∃ P u S, (ctxR s.val).LongOcc 53 (a.operand r) P u S ∧
    b∈(ctxR s.val).Root ∧ FracPower b u ∧ 53*b.length≤u.length ∧
    P.length≤(readerMark a r j).lo ∧ a.armOrigin r+(a.arm r).size≤P.length+u.length ∧
    a.armOrigin r≤P.length ∧ ∃ i ∈ (a.arm r).marks w,
      (if r then i=j+1 else j=i+1) ∧ (readerMark a r i).lo<P.length ∧
      P.length<(readerMark a r i).hi ∧ ∀ z∈(a.arm r).marks w, if r then j≤z else z≤j

theorem Incident.located {a : Layout w} {b : Wd m} {r} (h : Incident a r b) : Located a r b := by
  obtain ⟨j,mj,P,u,S,oc,hb,f,big,beg,last,origin,_⟩ := h
  exact ⟨j,mj,P,u,S,oc,hb,f,big,beg,last,origin⟩

private theorem incident_two (odd : n%2=1) (floor : 377 ≤ n) {a : Layout w}
    (tight : Tight s.val w.V) (sp : PreparedSpelling a.cuts a.ops a.p true)
    (both : ∀ z, a.clipped z) (t : Trims a) (sum : net t false+net t true=6) :
    ∃ r b, Incident a r b := by
  obtain ⟨ac,nc⟩ := arm_caps a odd floor tight (original_p a sp) t
  have cap (r : Bool) : net t r ≤ 4 := by simpa only [both,ite_true] using ac r
  have l := cap false
  have h := cap true
  have many (r : Bool) : 1 < ((a.arm r).marks w).card := by
    have := net_add_debit a t r; cases r <;> omega
  have four : ∃ r, net t r=4 := by
    rcases no_both_inner a floor tight both t many (empty4_readers floor sp) with nil|nil
    · have := nc false (both false) nil; exact ⟨true,by omega⟩
    · have := nc true (both true) nil; exact ⟨false,by omega⟩
  obtain ⟨r,four⟩ := four
  have size := net_add_debit a t r
  let last := (last_three a r (by omega)).some
  obtain ⟨f,P,u,S,oc,lo,pen,far,reach⟩ := four_mark_high a odd floor tight (original_p a sp) t r (both r) four last
  have i := mark_coords a r last.pen
  have j := mark_coords a r last.last
  have cuts := two_cuts a both r
  have early : P.length<(armPrefix a r).length := by rw [cuts.edge]; omega
  cases f
  · exact False.elim ((many (!r)).not_ge (raw_opposite a floor tight both r oc (by omega) early))
  · obtain ⟨b,hb,fr,big⟩ := oc.2.2
    exact ⟨r,b,last.j,last.last,P,u,S,oc,hb,fr,big,far,reach,by omega,last.i,last.pen,by cases r <;> exact last.order.1,lo,pen,last.inner⟩

theorem incident_anchor (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (t : Trims a) (alive : arms a=2) (r : Bool) (anch : ¬a.clipped r) (two : net t r=2) :
    ∃ b, Incident a r b := by
  have card : ((a.arm r).marks w).card=2 := by simpa only [net,debit,if_neg anch,Finset.card_empty,Nat.sub_zero] using two
  obtain ⟨p,eq⟩ := consecutive_marks (a.arm r) 1 card
  let i := if r then p+1 else p
  let j := if r then p else p+1
  have mem {z} : z ∈ (a.arm r).marks w ↔ p≤z ∧ z≤p+1 := by rw [eq,Finset.mem_Icc]
  have mp := mem.mpr (show p≤p ∧ p≤p+1 by omega)
  have ms := mem.mpr (show p≤p+1 ∧ p+1≤p+1 by omega)
  have mi : i ∈ (a.arm r).marks w := by cases r <;> first | exact mp | exact ms
  have mj : j ∈ (a.arm r).marks w := by cases r <;> first | exact ms | exact mp
  have edge := arm_edge a (live_pair a alive) r
  obtain ⟨q,u,b,⟨P,S,oc,sz⟩,hit,cross,root,fr,big⟩ := anchored_high a odd floor tight old r anch edge mi
  have ci := mark_coords a r mi
  have cj := mark_coords a r mj
  have step := start_step w p
  have lap := lap_length w
  have lj := (Finset.mem_filter.mp mp).2
  have ls := (Finset.mem_filter.mp ms).2
  have lt : (readerMark a r i).hi≤(readerMark a r j).lo := by
    cases r <;> simp only [i,j,offset,ite_true,ite_false,Bool.false_eq_true] at ci cj ⊢ <;> omega
  have reach : (readerMark a r j).hi≤P.length+u.length := by omega
  have lo : (readerMark a r i).lo<P.length := by
    by_contra! before
    exact pair_not_housed a floor r mp ms oc before reach
  refine ⟨b,j,mj,P,u,S,oc,root,fr,by omega,by omega,by omega,by omega,i,mi,by cases r <;> rfl,lo,by omega,?_⟩
  intro z mz
  have bz := mem.mp mz
  cases r <;> first | exact bz.1 | exact bz.2

theorem incident_mixed (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (t : Trims a) (alive : arms a=2) (r : Bool) (cl : a.clipped r) (anch : ¬a.clipped (!r))
    (four : net t r=4) : ∃ b, Incident a r b := by
  have counts := net_add_debit a t r
  let h := (last_three a r (by omega)).some
  obtain ⟨f,P,u,S,oc,lo,pen,far,reach⟩ := four_mark_high a odd floor tight old t r cl four h
  have ci := mark_coords a r h.pen
  have cj := mark_coords a r h.last
  have edge := arm_edge a (live_pair a alive) r
  cases f
  · exact False.elim (mixed_no_raw a floor tight old r cl anch (live_pair a alive) oc (by omega) (by omega))
  · obtain ⟨b,hb,fr,big⟩ := oc.2.2
    exact ⟨b,h.j,h.last,P,u,S,oc,hb,fr,big,far,reach,by omega,h.i,h.pen,by cases r <;> exact h.order.1,lo,pen,h.inner⟩

theorem incident_location (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V)
    (sp : PreparedSpelling a.cuts a.ops a.p true) (two : arms a=2) (t : Trims a)
    (sat : net t false+net t true=2+2*clips a) : ∃ r b, Incident a r b := by
  have old := original_p a sp
  have blocked := empty4_readers floor sp
  by_cases both : ∀ r,a.clipped r
  · apply incident_two odd floor tight sp both t
    simpa [clips,bit,both] using sat
  push_neg at both
  obtain ⟨r,anch⟩ := both
  have ac := (arm_caps a odd floor tight old t).1 r
  simp only [anch,ite_false] at ac
  have mirror : net t r+net t (!r)=net t false+net t true := by cases r <;> simp [Nat.add_comm]
  by_cases pos : 0<net t r
  · have cap := other_cap a odd floor tight old two t r anch pos blocked
    refine ⟨r,incident_anchor a odd floor tight old t two r anch ?_⟩
    by_cases cl : a.clipped (!r) <;> simp only [cl,ite_true,ite_false] at cap
    · have ce : clips a=1 := by cases r <;> simp_all [clips,bit]
      omega
    · omega
  by_cases cl : a.clipped (!r)
  · have ce : clips a=1 := by cases r <;> simp_all [clips,bit]
    exact ⟨!r,incident_mixed a odd floor tight old t two _ cl (by simpa using anch) (by omega)⟩
  · have ce : clips a=0 := by cases r <;> simp_all [clips,bit]
    exact ⟨!r,incident_anchor a odd floor tight old t two _ cl (by omega)⟩

theorem incident_donor (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) :
    ∃ r b, Incident row.a r b ∧ (w.G=[] → b.length≠(w.a₀++w.a₁).length) := by
  have sp := (empty_data row e key).1
  have counts := row.counts
  rw [(Prod.mk.inj key).2] at counts
  simp only [Prod.mk.injEq] at counts
  obtain ⟨_,cl,ar,_,_,mk⟩ := counts
  change e=clips row.a at cl
  obtain ⟨r,b,loc⟩ := incident_location row.a odd floor row.hypotheses.1 sp ar.symm row.trims (cl ▸ mk.symm)
  refine ⟨r,b,loc,fun gap eq => ?_⟩
  obtain ⟨u,v,rot,lower⟩ := located_recount floor row r loc.located gap eq sp ar.symm
  let a' := translatedLayout floor row.hypotheses.1 row.a rot
  let sp' := translated_prepared floor row.hypotheses.1 rot sp
  let t := (trims_exist a').some
  have cap := pair_cap a' odd floor row.hypotheses.1 (original_p a' sp') ar.symm t (empty4_readers floor sp')
  change net t false+net t true ≤ 2+2*clips row.a at cap
  have := lower t
  omega

theorem incident_period (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) :
    ∃ r b, Incident row.a r b ∧
      9*(w.a₀++w.a₁).length+w.a₀.length < b.length ∧ b.length < 10*(w.a₀++w.a₁).length := by
  obtain ⟨r,b,loc,empty⟩ := incident_donor odd floor row e key
  obtain ⟨rt,f⟩ := donor_gap floor row e key r loc.located
  let t := if r then FreeGroup.invRev b else b
  let a := w.a₀++w.a₁
  have len : t.length=b.length := by cases r <;> simp [t]
  have fm : FracPower t w.mark := S47.frac_sub f (by cases r;exact (List.prefix_append _ _).isInfix;exact (List.suffix_append _ _).isInfix)
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hr : a ∈ (ctxR s.val).Root := w.pre.2.2.1.1
  have mark : w.mark=GapMid.pw a 10++w.a₀ := by change _=GapMid.pw _ 10++_;rw [←row.ten]
  have fa : FracPower a w.mark := by
    refine ⟨11,[],w.a₁,?_⟩
    rw [List.nil_append,mark,List.append_assoc]
    change GapMid.pw a 10++a=GapMid.pw a 11
    exact (S71d.pow_succ_eq' a 10).symm
  have up : t.length<10*a.length := length_lt_of_cor_4_6
    (fun j => ax.cor_4_6 a hr _ (ax.root_rotate t rt j)) (S47.frac_sub fm
      (mark ▸ (List.prefix_append _ _).isInfix))
  have ne (j : ℕ) : t≠a.rotate j := by
    intro rot
    have bl := congrArg List.length rot
    simp only [List.length_rotate,len] at bl
    change FracPower t _ at f
    rw [rot] at f
    have ff := GapMid.frac_rotate j f
    rcases w.pre.2.2.1.2.2.2.2 with g|mx
    · exact empty g bl
    · apply empty _ bl
      cases r
      · exact (mx.2 [] w.G List.nil_suffix (List.prefix_refl _) (by simpa using ff)).2
      · exact (mx.2 w.G [] (List.suffix_refl _) List.nil_prefix (by simpa using ff)).1
  obtain ⟨M,sub⟩ := fa
  have lim := remark_7_2_length (ax.root_primitive a hr) (ax.root_primitive t rt) ne sub fm
  have ml : w.mark.length=10*a.length+w.a₀.length := by rw [mark,List.length_append,GapMid.length_pw]
  change ∃ r b, _
  exact ⟨r,b,loc,by change 9*a.length+_ < _;omega,by change b.length<10*a.length;omega⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
