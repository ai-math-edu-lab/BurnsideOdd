import BurnsideOdd.Tau10.RowConstruction_lastmarks

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem guard_before_origin (floor : 377 ≤ n) (old : Original a) (r : Bool) (live : (a.arm r).lo<(a.arm r).hi) :
    ∃ P u S, Turned s.val (tieCR s.val) (a.rawWord r) P u S ∧ P.length≤a.armOrigin r := by
  have gd := guards a floor old r live
  cases r
  · obtain ⟨P,u,S,tr,le,_⟩ := gd
    exact ⟨P,u,S,tr,by change P.length≤a.cuts.pp+_; omega⟩
  · obtain ⟨P,u,S,tr,le,_⟩ := gd
    let ax := (hyps s.val (by omega) (by decide) (by omega)).1
    have sc := a.cuts.win.1.2.2.2.1.1.2.2.2.2.1
    have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) sc
    have len := congrArg List.length tr.1.1
    simp only [List.length_append] at len
    obtain ⟨_,b6⟩ := bd_ends a
    have endp : (a.arm true).hi ≤ a.cuts.rawEnd := by
      change visible w (a.bd 6) ≤ a.cuts.rawEnd
      change visible w (a.bd 5) < visible w (a.bd 6) at live
      rw [b6] at live ⊢; unfold visible at *; omega
    unfold ProductCuts.rawEnd at endp
    have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
    change ∃ P u S, Turned s.val (tieCR s.val) (FreeGroup.invRev a.cuts.X) P u S ∧ _
    refine ⟨FreeGroup.invRev S,FreeGroup.invRev u,FreeGroup.invRev P,⟨?_,?_⟩,?_⟩
    · simpa only [ctxR_winv] using longOcc_winv ax tr.1
    · rw [FreeGroup.invRev_length]; simpa only [ctxR_winv] using (GapMid.turned_winv s.val (by decide) (by omega) H tr.1).mp tr.2
    · rw [FreeGroup.invRev_length]; change S.length ≤ a.cuts.X.length-(a.cuts.pp+((a.arm true).hi-a.cuts.raw)); omega

theorem four_mark_high (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V) (old : Original a)
    (t : Trims a) (r : Bool) (cl : a.clipped r) (four : net t r=4) (h : LastThree a r) :
    ∃ (f : Bool) (P u S : Wd m), (ctxR s.val).LongOcc 53 (if f then a.operand r else a.rawWord r) P u S ∧
      (readerMark a r h.i).lo<P.length ∧ P.length<(readerMark a r h.i).hi ∧
      P.length≤(readerMark a r h.j).lo ∧ a.armOrigin r+(a.arm r).size ≤ P.length+u.length := by
  obtain ⟨H,Y,M,G,root,pat,mlen,pz,pa,th,pen,last⟩ := last_pattern a floor r h
  obtain ⟨tp,te,ts⟩ := mark_coords a r h.third
  obtain ⟨ip,ie,is⟩ := mark_coords a r h.pen
  obtain ⟨jp,je,js⟩ := mark_coords a r h.last
  have len := mark_pos w
  have live : (a.arm r).lo<(a.arm r).hi := by have := (Finset.mem_filter.mp h.last).2; omega
  obtain ⟨g,v,Sg,tr,before⟩ := guard_before_origin a floor old r live
  have scan : a.rawWord r ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) := by
    have sc := a.cuts.win.1.2.2.2.1.1.2.2.2.2.1
    change a.cuts.X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) at sc
    cases r
    · exact sc
    · change FreeGroup.invRev a.cuts.X ∈ _
      simpa only [ctxR_winv] using GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) sc
  have fixed : a.operand r ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r; exact a.ops.fixedA; exact inverse_fixed a odd floor
  obtain ⟨W,mem,b,u,oc,beforePen,afterThird⟩ := LayoutReduction.prefix_pair_hit10 s.val s.property.1 odd floor pat
    (K:=2) (j:=0) (by decide) pz pa scan fixed tr (by omega)
  simp only [Nat.zero_add,Nat.one_mul,Nat.zero_mul,Nat.add_zero] at beforePen afterThird
  obtain ⟨f,word⟩ : ∃ f : Bool, W=if f then a.operand r else a.rawWord r := by
    rcases List.mem_cons.mp mem with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,List.mem_singleton.mp e⟩
  obtain ⟨R,frame⟩ : H++Pat Y M 2 <+: W := by rw [word]; cases f; exact pz; exact pa
  obtain ⟨P,S,hh,atb⟩ := oc
  let O := a.armOrigin r
  let E := O+(a.arm r).size
  have size := net_add_debit a t r
  have near : O<b := by
    by_contra! outward
    let d := min E (b+u.length)-max O b
    have entry : a.entry r false d := ⟨f,P,u,S,word ▸ hh,by change P.length≤O ∧ O<P.length+u.length; dsimp only [O] at *; omega,
      by change d=min E _-max O _; rw [atb],by dsimp only [d,E,O] at *; omega⟩
    have reach := (t.maxOuter r cl).2 d entry
    have paid : offset a r h.t ≤ t.outer r := by dsimp only [d,E,O] at reach; omega
    let others : Finset ℕ := {h.i,h.j,h.t}
    have sub : (a.arm r).marks w ⊆ debit t r ∪ others := by
      intro z hz; apply Finset.mem_union.mpr
      by_cases ex : z=h.i ∨ z=h.j ∨ z=h.t
      · exact Or.inr (by simpa [others] using ex)
      · push Not at ex
        exact Or.inl (charged_of_cover a cl hz ((h.prior z hz ex.1 ex.2.1 ex.2.2).trans paid))
    have bound := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    have c1 := Finset.card_insert_le h.i ({h.j,h.t}:Finset ℕ)
    have c2 := Finset.card_insert_le h.j ({h.t}:Finset ℕ)
    simp only [Finset.card_singleton] at c2
    dsimp only [others] at bound; omega
  have beyond : E<P.length+u.length := by
    by_contra! inside
    have sh := oriented_band a floor tight r f live
    rw [←word] at sh
    obtain ⟨c,hc,fr,big⟩ := hh.2.2
    have sub : u <:+: seg W O E := by rw [←GapMid.seg_eq hh.1]; exact seg_sub _ (atb ▸ near.le) inside
    exact big.not_gt (sh c hc u sub fr)
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have oc : OccAt (ctxR s.val) 53 W b u := ⟨P,S,hh,atb⟩
  have far : H.length+(2*Y.length+M.length) ≤ b+u.length := by dsimp only [E,O] at beyond; omega
  have ml := pat.w_le
  have yl := pat.t_le
  have after : H.length<b := by
    by_contra! early
    have lim := Loc4.occ_leftK ax pat (by decide : 1≤2) frame.symm oc early
    omega
  have narrow := Inert.occ_rightK ax pat frame.symm oc after.le far
  exact ⟨f,P,u,S,word ▸ hh,by omega,by omega,by omega,beyond.le⟩

end BurnsideOdd.TenRows.RowConstruction
