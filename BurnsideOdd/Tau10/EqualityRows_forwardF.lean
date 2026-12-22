import BurnsideOdd.Tau10.EqualityRows_one

namespace BurnsideOdd.TenRows.EqualityRows

open RankCtx Classical WindowBranches RankR Ind S71 S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem sides_live {p} (r : RealizedRow w p) (hs : r.b.sides=2) :
    cut r.a 1<cut r.a 2 ∧ cut r.a 3<cut r.a 4 := by
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have eq := ct.2.2.2.1
  change _=(if cut r.a 1<cut r.a 2 then 1 else 0)+(if cut r.a 3<cut r.a 4 then 1 else 0) at eq
  split at eq <;> split at eq <;> first | exact ⟨by assumption,by assumption⟩ | omega

open private bd0 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem arm_cut_left {p} (r : RealizedRow w p) (full : Full r.b)
    (interior : cut r.a 1<stop w) : ∃ i, chosenCut r.a i=cut r.a 1 ∧ Cross w (cut r.a 1) i := by
  by_cases live : cut r.a 0 < cut r.a 1
  · exact cut_cross r full 0 (by decide) live interior
  have eq : cut r.a 0=cut r.a 1 := le_antisymm (cut_mono _ (by decide)) (by omega)
  have nc : ¬r.a.clipped false := by
    intro cl
    change r.a.cuts.raw<w.q ∧ w.q<r.a.bd 1 at cl
    have h := eq
    unfold cut at h interior
    rw [bd0] at h
    unfold visible at h interior
    omega
  have lim := (facing_equality r full).1 false
  have pos : (facing r.a false).lo < (facing r.a false).hi := by
    by_contra h
    simp [Span.live,bit,nc,h] at lim
  have edge : (facing r.a false).hi = cut r.a 1 := by rw [←eq];simp [facing,Layout.span,cut,bd0]
  have mem : facing r.a false∈r.a.pieces := by simp [Layout.pieces,facing]
  obtain ⟨i,⟨hi,cut'⟩,_⟩ := boundary_label r full (List.mem_filter.mpr ⟨mem,decide_eq_true pos⟩) (edge ▸ interior)
  rw [edge] at cut'
  have sp := chosen_spec _ hi
  exact ⟨i,cut',(Finset.mem_filter.mp hi).1,cut' ▸ sp.2.1,cut' ▸ sp.2.2.1⟩

theorem two_side_pattern {p} (r : RealizedRow w p) (full : Full r.b)
    (sides : r.b.sides=2) (periodic : r.b.periodic=1)
    {d e ρ : Wd m} (spell : r.a.p=⟨r.a.cuts.left,d,[],e,ρ,r.a.cuts.right⟩)
    (mid : r.a.cuts.middle=d++e++ρ) :
    Pat (w.V.rotate w.kr) w.mark 2 <:+: r.a.cuts.middle := by
  let a := r.a
  let z := fun i => visible w (a.bd i)
  have ⟨h1,h3⟩ := sides_live r sides
  change z 1 < z 2 at h1
  change z 3 < z 4 at h3
  have eq : z 2=z 3 := by simp [z,a,Layout.bd,spell,Spelling.words]
  have lim (i : ℕ) : z i ≤ stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  have lbound (i : ℕ) : w.q ≤ z i := le_max_left ..
  have house := (saturated r full).2.1.trans periodic
  have empty : (a.slot 2).marks w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have b := (Finset.mem_filter.mp hi).2
    change z 2≤start w i ∧ start w i+w.mark.length≤z 3 at b
    have := mark_positive (w:=w)
    omega
  change (((a.slot 2).marks w) ∪ ((a.slot 4).marks w)).card=1 at house
  rw [empty,Finset.empty_union] at house
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<((a.slot 4).marks w).card by omega)
  have b := (Finset.mem_filter.mp hj).2
  change z 4≤start w j ∧ start w j+w.mark.length≤z 5 at b
  have mark := mark_positive (w:=w)
  obtain ⟨t,et,_,st,tt⟩ := arm_cut_left r full (show cut r.a 1 < stop w by change z 1 < _;have := lim 5;omega)
  obtain ⟨u,eu,_,su,tu⟩ := cut_cross r full 1 (by decide) h1 (by change z 2 < _;have := lim 5;omega)
  obtain ⟨v,ev,_,sv,tv⟩ := cut_cross r full 3 (by decide) h3 (by change z 4 < _;have := lim 5;omega)
  change chosenCut _ t=z 1 at et
  change chosenCut _ u=z 2 at eu
  change chosenCut _ v=z 4 at ev
  change _ < z 1 at st
  change z 1 < _ at tt
  change _ < z 2 at su
  change z 2 < _ at tu
  change _ < z 4 at sv
  change z 4 < _ at tv
  have tu' : t<u := by
    by_contra! ge
    rcases ge.eq_or_lt with E|lt
    · subst E; omega
    · have := marks_order (w:=w) lt; omega
  have uv' : u<v := by
    by_contra! ge
    rcases ge.eq_or_lt with E|lt
    · subst E; omega
    · have := marks_order (w:=w) lt; omega
  have vj : v<j := by
    by_contra! ge
    rcases ge.eq_or_lt with E|lt
    · subst E; omega
    · have := marks_order (w:=w) lt; omega
  have low : z 1 ≤ start w (t+1) := by have := marks_order (w:=w) (show t < t+1 by omega); omega
  have high : start w (t+1+2)+w.mark.length ≤ z 5 := by
    have le := Nat.mul_le_mul_right w.V.length (show t+1+2 ≤ j by omega)
    unfold start at b ⊢; omega
  have pp := pattern_read (w:=w) (t+1) 2 (high.trans (lim 5))
  let x := (a.p.words.take 1).flatten.length
  let y := (a.p.words.take 5).flatten.length
  have ord := marks_order (w:=w) (show t+1 < t+1+2 by omega)
  have sub := parent_read a (x:=x) (y:=y)
    ⟨(lbound 1).trans low,high.trans (lim 5),by omega⟩ low high
  rw [pp] at sub
  have orig : a.cuts.X = a.cuts.left ++ a.cuts.middle ++ a.cuts.right :=
    a.cuts.win.1.2.2.2.1.1.2.2.2.2.2.1.1
  have bound : x=a.cuts.left.length := by simp [x,a,spell,Spelling.words]
  have end' : y=a.cuts.left.length+a.cuts.middle.length := by
    simp [y,a,spell,mid,Spelling.words,List.append_assoc]
  rwa [bound,end',GapMid.seg_eq orig] at sub

open private short_frac_no_three three_free_no_three from BurnsideOdd.Tau11.LayoutPrepared_t3w in
theorem exclude_two_side_forward {p} (r : RealizedRow w p) (floor : 377≤n)
    (full : Full r.b) (sides : r.b.sides=2) (per : r.b.periodic=1)
    (h : PrepInput r.a.cuts r.a.ops) {pre d e ρ : Wd m}
    (left : h.P = r.a.cuts.left++pre) (mid : r.a.cuts.middle=d++e++ρ)
    (spell : r.a.p=⟨r.a.cuts.left,d,[],e,ρ,r.a.cuts.right⟩)
    (tail : ρ <:+ h.u) (right : ρ=[] ∨ r.a.cuts.right=h.S)
    (piece : PieceT (ctxR s.val) h.a h.u h.S r.a.cuts.left d e (ρ++r.a.cuts.right) pre) : False := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have triple := two_side_pattern r full sides per spell mid
  have side : (r.a.slot 1).lo < (r.a.slot 1).hi := (sides_live r sides).1
  rcases piece with ⟨D₂,D₃,t,E₁,E₂,tri,old,_,tri'⟩ | ⟨nil,_⟩
  · have sd : (ctxR s.val).Side D₃ := ⟨_,_,_,tri,Or.inr (Or.inr rfl)⟩
    have se : (ctxR s.val).Side e := ⟨_,_,_,tri',Or.inr (Or.inr rfl)⟩
    have hit : w.mark <:+: ρ := by
      by_contra fail
      apply three_free_no_three pat.eq _ _ fail (mid ▸ triple)
      · intro hd
        exact GapMid.side_noPow s.val ax sd (show d <+: D₃ from ⟨t,old.symm⟩).isInfix
          pat.root (pat.pow.trans hd)
      · intro he
        exact GapMid.side_noPow s.val ax se (List.infix_refl _) pat.root (pat.pow.trans he)
    have rgt := right.resolve_left (fun nil => by
      have len := hit.length_le; rw [nil,List.length_nil] at len
      have := mark_positive (w:=w); omega)
    obtain ⟨_,_,_,_,_,_,_,orig,tg,_⟩ := h.seam
    let T := setData s.val (D0 s.val)
    have can : h.P++h.u++h.S ∈ T.Can (k+1) := tg.hA ▸ tg.can
    have maxL : ∀ (P : Wd m) (z : Fin m × Bool), h.P=P++[z] → ¬FracPower h.a ([z]++h.u) := by
      intro P z eq f
      exact List.cons_ne_nil _ _ (tg.max.2 [z] [] P h.S eq (by simp) ⟨_,tg.root,by simpa using f⟩).1
    have compl : TurnCompl n h.a h.u h.v := by
      rcases tg.compl with ⟨z,ez,ev⟩ | pos
      · exact Or.inl (by rw [ev,ctxR_inv,TowerGlue.winv_linv,FreeGroup.invRev_invRev]; exact ez)
      · exact Or.inr pos.1
    have big : 10*h.a.length ≤ h.u.length := by
      have := Nat.mul_le_mul_right h.a.length (show 10≤n-115 by omega)
      have := h.deep
      omega
    have output' : r.a.cuts.X=(r.a.cuts.left++d++e)++ρ++h.S := by
      rw [orig,mid,rgt]; simp only [List.append_assoc]
    obtain ⟨N,line⟩ := h.phase
    obtain ⟨exc,lit⟩ := LayoutStages.marked_forward_remnant T le_rfl (RankR.ih3 s.val (by omega))
      (by decide) tg.root pat.root can line big maxL compl (tg.hB.symm.trans output') tail
      (pat.pow.trans hit)
    have word := (tg.hB.trans lit).symm.trans orig
    rw [left,rgt] at word
    have middle : pre++h.v=r.a.cuts.middle :=
      List.append_cancel_left (by simpa only [List.append_assoc] using List.append_cancel_right word :
        r.a.cuts.left++(pre++h.v)=r.a.cuts.left++r.a.cuts.middle)
    have oldSide : (ctxR s.val).Side pre := ⟨_,_,_,tri,Or.inl rfl⟩
    exact short_frac_no_three ax pat (S47.side_short ax oldSide) tg.root
      (S47.frac_sub (S47h.compl_fracPower tg.compl) (show h.v <:+ h.u from ⟨_,exc.symm⟩).isInfix)
      (middle ▸ triple)
  · have z := slot_nil r.a (i:=1) (by simp [spell,Spelling.words,nil])
    simp [Span.live,bit,side] at z

end

end BurnsideOdd.TenRows.EqualityRows
