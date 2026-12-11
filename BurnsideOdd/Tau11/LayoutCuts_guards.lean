import BurnsideOdd.Tau11.LayoutCuts_factors

namespace BurnsideOdd.LayoutCuts
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

private theorem occupied {z : ℕ → ℕ} {h i j : ℕ} {clip : Prop}
    (eq : EqualEnd clip (Sp12D.inside z h 10 i j).card) (hc : clip) :
    ∃ k, i ≤ z k ∧ z k+h ≤ j := by
  have n := eq.1 hc
  have pos : 0 < (Sp12D.inside z h 10 i j).card := by omega
  obtain ⟨k,mem⟩ := Finset.card_pos.mp pos
  exact ⟨k,(Finset.mem_filter.mp mem).2⟩

namespace Seam
variable (c : Seam g A B)

theorem recut_lengths :
    c.l ≤ c.d ∧ c.d ≤ c.p ∧ c.p ≤ c.e ∧
    c.e + (P719.dQ c.E₃ c.E₁ c.E₂).length = g.left.length+g.middle.length := by
  have sizes := congrArg List.length c.split
  obtain ⟨_,_,_,_,_,_,_,word,_⟩ := c.selected
  have orig := congrArg List.length word
  simp only [List.length_append] at sizes orig
  simp only [l,d,p,e,armL,center,List.length_append] at *
  omega

theorem positive_copy (pos : c.Positioned) : g.pp < c.l ∧ c.e < g.qq := by
  obtain ⟨_,_,_,_,_,lo,hi,_⟩ := pos
  exact ⟨lo,hi⟩

theorem restored_left :
    seg g.X g.left.length c.l = P719.lcp c.D₃ c.D₁ := by
  have word : g.X = g.left ++ P719.lcp c.D₃ c.D₁ ++
      (c.sideL ++ c.center ++ c.sideR ++ c.armR) := by
    simpa only [armL,List.append_assoc] using c.split
  simpa only [l,armL,List.length_append] using GapMid.seg_eq word

theorem restored_right :
    seg g.X c.e (g.left.length+g.middle.length) = P719.dQ c.E₃ c.E₁ c.E₂ := by
  have word : g.X = (c.armL ++ c.sideL ++ c.center ++ c.sideR) ++
      P719.dQ c.E₃ c.E₁ c.E₂ ++ g.right := by
    simpa only [armR,List.append_assoc] using c.split
  rw [←c.recut_lengths.2.2.2]
  have eq := GapMid.seg_eq word
  simpa only [e,p,d,l,List.length_append,Nat.add_assoc] using eq

theorem raw_nonfraction (floor : 413 ≤ n) (pos : c.Positioned) :
    ¬ (ctxR s.val).IsFrac (seg g.X g.pp g.qq) := by
  rintro ⟨b,hb,frac⟩
  obtain ⟨_,_,_,_,j,lo,hi,_,stop,L,_,_,_,_,R⟩ := pos
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨_,_,endOut,raw⟩ := raw_coordinates g
  let a := markStart w (j+1)
  let b' := markStart w (j+3)
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have afterL : rawCut g c.l ≤ a := by
    have h := L.2
    dsimp only [a,markStart] at *
    simp only [Nat.add_mul,Nat.one_mul] at *
    omega
  have beforeR : b' ≤ rawCut g c.e := by
    have h := R.1
    simp only [b',markStart,Nat.add_mul] at h ⊢
    omega
  have left : g.raw ≤ a := by dsimp [rawCut] at afterL; omega
  have right : b' ≤ g.rawEnd := by dsimp [rawCut,ProductCuts.rawEnd] at *; omega
  have h0 : w.q ≤ a := by dsimp [a,markStart]; omega
  have h1 : b' ≤ w.q+11*w.V.length := by simp only [b',markStart,Nat.add_mul] at stop ⊢; omega
  let piece := seg (output w) a b'
  have fb : FracPower b piece := S47.frac_sub frac (raw ▸ seg_sub (output w) left right)
  have fv : FracPower w.V piece := by
    refine ⟨11,?_⟩
    change piece <:+: GapMid.pw w.V 11
    rw [←(window_word w).1]
    exact seg_sub _ h0 h1
  have limit := S71b.frac_window_lt_two ax w.pre.2.1.1
    (fun h => w.pre.2.1.2.2.2 ((mem_root s.val).1 h)) pat.root pat.powY hb fv fb
  have delta : a+2*w.V.length = b' := by dsimp [a,b',markStart]; simp only [Nat.add_mul]; omega
  have size := GapMid.length_seg (output w) (show a ≤ b' by omega) (right.trans endOut)
  change (seg (output w) a b').length < 2*w.V.length at limit
  omega

theorem left_guard (floor : 413 ≤ n) (pos : c.Positioned) :
    ∃ P u S D, Turned s.val (tieCR s.val) g.X P u S ∧ (ctxR s.val).Side D ∧
      S = D ++ g.X.drop g.pp ∧ P.length+u.length+D.length = g.pp ∧ P++u <+: A := by
  have st := g.win.1.2.2.2.1.2.1
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨late,_,hcount,_,j,lo,hi,_,end4,L,_,_,_,_,_⟩ := pos
  have get : ∃ P u S D, Turned s.val (tieCR s.val) g.X P u S ∧ (ctxR s.val).Side D ∧
      S = D ++ g.X.drop g.pp := by
    rcases late with flank | clip
    · exact g.guards.1.1.2.resolve_right (Nat.not_le.mpr flank)
    · apply st.2 _ (by omega)
      by_contra! old
      obtain ⟨i,h1,h2⟩ := occupied hcount clip
      have mark := housed_mark g i (a:=g.pp) le_rfl (b:=c.l) (by omega)
        (by dsimp [rawCut]; simp only [Nat.sub_self,Nat.add_zero]; omega) h2 (by
          have h := L.2
          simp only [markStart,Nat.add_mul] at h end4
          omega) lo.le
      have hsub : seg g.X g.pp c.l <:+: P719.lcp c.D₃ c.D₁ := by
        rw [←c.restored_left]
        exact seg_sub _ old le_rfl
      have ax := (hyps s.val (by omega) (by decide) (by omega)).1
      have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
      exact side_noPow s.val ax c.two.side_D₃ (P719.lcp_prefix_left _ _).isInfix pat.root
        ((pat.pow.trans mark).trans hsub)
  obtain ⟨P,u,S,D,on,side,tail⟩ := get
  have size := congrArg List.length on.1.1
  rw [tail] at size
  simp only [List.length_append,List.length_drop] at size
  have len : P.length+u.length+D.length = g.pp := by omega
  have pu : P++u <+: g.X := ⟨S,on.1.1.symm⟩
  have arm : c.armL <+: g.X := ⟨_,by simpa only [List.append_assoc] using c.split.symm⟩
  have shr := List.prefix_of_prefix_length_le pu arm (by change (P++u).length ≤ c.l; rw [List.length_append]; omega)
  obtain ⟨_,_,_,_,_,pre,_,_,_,eA,_⟩ := c.selected
  have armP : c.armL <+: c.P := by
    rw [c.two.hL]
    exact (List.prefix_append_right_inj _).mpr (P719.lcp_prefix_right _ _)
  have pA : c.P <+: A := (by rw [eA,List.append_assoc]; exact List.prefix_append _ _ : c.P <+: w.left).trans pre
  exact ⟨P,u,S,D,on,side,tail,len,(shr.trans armP).trans pA⟩

theorem right_guard (floor : 413 ≤ n) (pos : c.Positioned) :
    ∃ P u S, Turned s.val (tieCR s.val) g.X P u S ∧ g.qq ≤ P.length ∧
      SideBit s.val (seg g.X g.qq P.length) ∧ u++S <:+ B := by
  have st := g.win.1.2.2.2.1
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨ld,dp,pe,er⟩ := c.recut_lengths
  have bad := c.raw_nonfraction floor pos
  obtain ⟨_,ends,_,hcount,j,lo,hi,_⟩ := pos
  have guards := g.guards.1.1.1
  have gd : ∃ P u S, Turned s.val (tieCR s.val) g.X P u S ∧
      (g.pp < P.length → g.qq ≤ P.length ∧ SideBit s.val (seg g.X g.qq P.length)) ∧
      (g.qq ≤ P.length ∨ (P.length ≤ g.qq ∧ g.qq ≤ P.length+u.length ∧
        ∃ b ∈ (ctxR s.val).Root, FracPower b (seg g.X P.length g.qq))) := by
    rcases ends with flank | clip
    · exact guards.resolve_right (Nat.not_le.mpr flank)
    · rcases st.2.2.1 with h | empty | short
      · exact h
      · omega
      obtain ⟨i,h1,h2⟩ := occupied hcount clip
      have mark := housed_mark g i (a:=c.e) (by omega) (b:=g.qq) le_rfl h1
        (by change _ ≤ g.rawEnd; exact le_trans h2 (min_le_right _ _))
        (h2.trans (min_le_left _ _)) hi.le
      have sub : seg g.X c.e g.qq <:+: P719.dQ c.E₃ c.E₁ c.E₂ := by
        rw [← c.restored_right]
        exact seg_sub _ le_rfl short
      have ax := (hyps s.val (by omega) (by decide) (by omega)).1
      have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
      have side : (ctxR s.val).Side c.E₂ := ⟨_,_,_,c.two.triE,Or.inr (Or.inl rfl)⟩
      exact (side_noPow s.val ax side (P719.dQ_suffix _ _ _).isInfix pat.root
        ((pat.pow.trans mark).trans sub)).elim
  obtain ⟨P,u,S,on,gap,loc⟩ := gd
  have afterPP : g.pp < P.length := by
    by_contra! bef
    rcases loc with past | ⟨_,_,b,root,fr⟩
    · omega
    exact bad ⟨b,root,S47.frac_sub fr (seg_sub _ bef le_rfl)⟩
  obtain ⟨afterQQ,side⟩ := gap afterPP
  have isSuffix : u++S <:+ g.X := ⟨P,by simpa only [List.append_assoc] using on.1.1.symm⟩
  have arm : c.armR <:+ g.X := ⟨c.armL++c.sideL++c.center++c.sideR,by
    simpa only [List.append_assoc] using c.split.symm⟩
  have size := congrArg List.length on.1.1
  have old := congrArg List.length c.split
  change _ = _ at old
  simp only [List.length_append] at size
  have old' : g.X.length = c.e+c.armR.length := by
    simpa only [e,p,d,l,List.length_append,Nat.add_assoc] using old
  have shr := List.suffix_of_suffix_length_le isSuffix arm (by rw [List.length_append]; omega)
  obtain ⟨_,_,_,_,_,_,suf,_,_,_,eB,_⟩ := c.selected
  have armP : c.armR <:+ c.S := by
    obtain ⟨t,eq⟩ := P719.dQ_suffix c.E₃ c.E₁ c.E₂
    exact ⟨t,by rw [c.two.hR,←eq]; simp only [armR,List.append_assoc]⟩
  have pB : c.S <:+ B := (by rw [eB]; exact List.suffix_append _ _ : c.S <:+ w.right).trans suf
  exact ⟨P,u,S,on,afterQQ,side,(shr.trans armP).trans pB⟩

end Seam
end BurnsideOdd.LayoutCuts
