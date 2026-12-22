import BurnsideOdd.Tau10.EqualityRows_factor

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def TwoPowers {α : Type*} (C : RankCtx α) (U : List α) :=
  ∃ a ∈ C.Root, ∃ G, GapMid.pw a 10 ++ G ++ GapMid.pw a 10 <:+: U

private theorem mirrored {α : Type*} {C : RankCtx α} (ax : C.Axioms) {U : List α} (h : TwoPowers C U) :
    TwoPowers C (winv C.inv U) := by
  obtain ⟨a,ha,G,sub⟩ := h
  exact ⟨_,ax.root_inv _ ha,winv C.inv G,by
    simpa only [winv_append,GapMid.pw,winv_pow,List.append_assoc] using Loc4.winv_inf C.inv sub⟩

private theorem frame (a : Layout w) (floor : 377≤n) {I : Span}
    (many : 1<(I.marks w).card) (lo : a.cuts.raw≤I.lo) (hi : I.hi≤a.cuts.rawEnd) :
    TwoPowers (ctxR s.val) (seg a.cuts.X (rawPos a I.lo) (rawPos a I.hi)) := by
  let f := (I.marks w).orderEmbOfCardLe (k:=2) many
  have mem (i : Fin 2) : f i ∈ I.marks w := Finset.orderEmbOfCardLe_mem _ _ _
  obtain ⟨_,l,_⟩ := Finset.mem_filter.mp (mem 0)
  obtain ⟨g,_,t⟩ := Finset.mem_filter.mp (mem 1)
  change I.lo ≤ start w (f 0) at l
  change start w (f 1)+w.mark.length ≤ I.hi at t
  have inc : f 0 < f 1 := f.strictMono (by decide)
  have ord := marks_order (w:=w) inc
  have e1 := Nat.mul_le_mul_right w.V.length (show f 0+1 ≤ f 1 by omega)
  have z : start w (f 0+1)+w.mark.length ≤ start w (f 1)+w.mark.length := by unfold start;omega
  have read := pattern_read (w:=w) (f 0) 1 (z.trans (Finset.mem_filter.mp g).2)
  have sub := seg_sub (output w) l (z.trans t)
  rw [read] at sub
  rw [raw_read a lo (by omega) hi]
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have D := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  obtain ⟨L,R,split⟩ := D.pow
  rw [Pat,GapMid.pw,D.eq] at sub
  simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,List.flatten_nil,List.append_nil] at sub
  refine ⟨_,D.root,R++w.G++L,List.IsInfix.trans ?_ sub⟩
  use L,R
  change L ++ (GapMid.pw (w.a₀++w.a₁) 10 ++ (R++w.G++L) ++ GapMid.pw (w.a₀++w.a₁) 10) ++ R=w.mark++w.G++w.mark
  change L++GapMid.pw (w.a₀++w.a₁) 10++R=w.mark at split
  rw [←split];simp only [List.append_assoc]

def nearEdge (a : Layout w) (d : Bool) := if d then a.cuts.X.length-a.cuts.qq else a.cuts.pp

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
open private reverse_cover from BurnsideOdd.Tau10.EqualityRows_view in
theorem separated_anchor {p} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b)
    (cl : r.b.clips=0) (sep : cut r.a 1 < cut r.a 5) {d : Bool}
    (many : 1<((r.a.arm d).marks w).card) :
    ArmView r.a d ∧ r.a.armOrigin d=nearEdge r.a d ∧
    TwoPowers (ctxR s.val) (seg (r.a.rawWord d) (nearEdge r.a d) (survivor r.a d).length) := by
  let a := r.a
  let g := a.cuts
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have live (b : Bool) : (facing a b).lo < (facing a b).hi := by
    have nc : ¬a.clipped b := by intro yes; have e := c.2.1; cases b <;> simp [bit,yes,cl,a] at * <;> omega
    have eq := (facing_equality r full).1 b
    change (facing a b).live+bit (a.clipped b)=1 at eq
    by_contra no
    simp [Span.live,bit,nc,no] at eq
  have rawStart := live false
  have rawEnd := live true
  change visible w g.s₀ < visible w g.raw at rawStart
  change visible w g.rawEnd < visible w g.s₃ at rawEnd
  unfold visible at rawStart rawEnd
  have e0 : w.q < g.raw := by omega
  have e6 : g.rawEnd < stop w := by omega
  obtain ⟨le1,le5,le6,_⟩ := r.actual
  have st := g.win.1.2.2.2.1.2.1.1
  have pq : g.pp≤g.qq := st.2.2.1
  have qX : g.qq≤g.X.length := st.2.2.2.1
  have endraw : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  have pos (v) (l : g.raw≤v) (t : v≤g.rawEnd) : visible w v=v := by unfold visible;omega
  have b0 : cut a 0=g.raw := by rw [cut,bd0];change visible w g.raw=g.raw;exact pos _ le_rfl (by omega)
  have b6 : cut a 6=g.rawEnd := by rw [cut,bd6];change visible w g.rawEnd=g.rawEnd;exact pos _ (by omega) le_rfl
  have b1 : cut a 1=a.bd 1 := pos _ le1 (le5.trans le6)
  have b5 : cut a 5=a.bd 5 := pos _ (le1.trans le5) le6
  have pp0 : rawPos a g.raw=g.pp := by simp [rawPos,g]
  have qq6 : rawPos a g.rawEnd=g.qq := by change g.pp+(g.rawEnd-g.raw)=g.qq;omega
  have pair : cut a 1 < cut a 5 := sep
  have bound (i) : g.raw ≤ a.bd i ∧ a.bd i≤g.rawEnd := by
    change _ ≤ g.raw+(min _ g.qq-g.pp) ∧ _; change _ ∧ g.raw+(min _ g.qq-g.pp)≤g.rawEnd;omega
  have un (i) : cut a i=a.bd i := pos _ (bound i).1 (bound i).2
  simp only [un] at pair
  have thin := clipped_stream r floor (b:=g.raw) (e:=g.rawEnd) le_rfl (by omega) le_rfl e0.le e6.le
  rw [pp0,qq6] at thin
  change 1<((a.arm d).marks w).card at many
  have nonempty := Finset.card_pos.mp (show 0<((a.arm d).marks w).card by omega)
  obtain ⟨i,mem⟩ := nonempty
  have mk := (Finset.mem_filter.mp mem).2
  have length := mark_positive (w:=w)
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  cases d
  · change cut a 0 ≤ start w i ∧ start w i+w.mark.length ≤ cut a 1 at mk
    rw [b0,b1] at mk
    have b : a.bd 1=project g a.p.near.length := by simp [Layout.bd,Spelling.words,g]
    have n := pair.trans_le (bound 5).2
    have lower := mk.1
    have upper := mk.2
    rw [b] at upper n
    have v : rawPos a (cut a 1)=a.p.near.length := by rw [b1,b]; unfold project at upper n ⊢
                                                      change g.pp+(_-g.raw)=_;omega
    have cov := housed_nonfraction a floor many (show g.raw≤cut a 0 by omega) (show cut a 1≤g.rawEnd by rw [b1];exact (bound 1).2)
    have powers := frame a floor many (show g.raw≤cut a 0 by omega) (show cut a 1≤g.rawEnd by rw [b1];exact (bound 1).2)
    change ¬(ctxR s.val).IsFrac (seg g.X (rawPos a (cut a 0)) (rawPos a (cut a 1))) at cov
    change TwoPowers _ (seg g.X (rawPos a (cut a 0)) (rawPos a (cut a 1))) at powers
    rw [b0,pp0,v] at cov powers
    have org : a.armOrigin false=g.pp := by change rawPos a (cut a 0)=_;rw [b0,pp0]
    have vv : g.pp+(cut a 1-g.raw)=a.p.near.length := v
    have bound' := (bound 1).2
    change ArmView a false ∧ _ ∧ _
    refine ⟨⟨?_,?_,?_,?_⟩,org,powers⟩
    · change a.armOrigin false+(cut a 1-cut a 0)=a.p.near.length;rw [org,b0,vv]
    · change a.p.near.length≤g.qq;omega
    · rwa [org]
    · rwa [org]
  · change cut a 5 ≤ start w i ∧ start w i+w.mark.length ≤ cut a 6 at mk
    rw [b5,b6] at mk
    let t := g.X.length-a.p.far.length
    have far : a.p.far.length≤g.X.length := by simp [g,a.spell,Spelling.words];omega
    have b : a.bd 5=project g t := by
      simp [Layout.bd,t,g,a.spell,Spelling.words];congr 1 <;> omega
    have lo : g.raw<a.bd 5 := by
      have := (bound 1).1;omega
    have hi : a.bd 5<g.rawEnd := by omega
    rw [b] at lo hi
    have v : rawPos a (cut a 5)=t := by rw [b5,b];unfold project at lo hi ⊢;change g.pp+(_-g.raw)=_;omega
    have rev : g.X.length-t=a.p.far.length := by dsimp [t];omega
    have cov := housed_nonfraction a floor many (show g.raw≤cut a 5 by rw [b5];exact (bound 5).1) (show cut a 6≤g.rawEnd by omega)
    have pow := frame a floor many (show g.raw≤cut a 5 by rw [b5];exact (bound 5).1) (show cut a 6≤g.rawEnd by omega)
    change ¬(ctxR s.val).IsFrac (seg g.X (rawPos a (cut a 5)) (rawPos a (cut a 6))) at cov
    change TwoPowers _ (seg g.X (rawPos a (cut a 5)) (rawPos a (cut a 6))) at pow
    rw [b6,qq6,v] at cov pow
    have org : a.armOrigin true=g.X.length-g.qq := by change g.X.length-rawPos a (cut a 6)=_;rw [b6,qq6]
    have vv : g.pp+(cut a 5-g.raw)=t := v
    have ord : t≤g.qq := by have := (bound 5).2;omega
    have fg := reverse_cover ax (X:=g.X) ord qX
    rw [rev] at fg
    have pow' := mirrored ax pow
    rw [←fg] at pow'
    change ArmView a true ∧ _ ∧ _
    refine ⟨⟨?_,?_,?_,?_⟩,org,by simpa [nearEdge,Layout.rawWord,survivor] using pow'⟩
    · change a.armOrigin true+(cut a 6-cut a 5)=(FreeGroup.invRev a.p.far).length
      rw [org,b6,FreeGroup.invRev_length,←rev];omega
    · change (FreeGroup.invRev a.p.far).length≤g.X.length-g.pp;rw [FreeGroup.invRev_length,←rev];omega
    · have sh := LayLarge.short_winv s.val ax thin
      rw [←reverse_cover ax pq qX] at sh
      rwa [org]
    · simp only [org,Layout.rawWord,survivor,ite_true,FreeGroup.invRev_length]
      rw [fg]
      intro hf
      exact cov (by simpa only [winv_winv ax.inv_inv] using ax.isFrac_winv hf)

theorem anchor_view {p} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b)
    (cl : r.b.clips=0) (side : r.b.sides=2) {d : Bool}
    (many : 1<((r.a.arm d).marks w).card) :
    ArmView r.a d ∧ r.a.armOrigin d=nearEdge r.a d ∧
    TwoPowers (ctxR s.val) (seg (r.a.rawWord d) (nearEdge r.a d) (survivor r.a d).length) :=
  separated_anchor r floor full cl (two_separated r side) many

end

end BurnsideOdd.TenRows.EqualityRows
