import BurnsideOdd.Tau10.EqualityRows_common

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

open private bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem original_visible (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1) : twoOriginal r.a.cuts := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,mid,_,sp⟩ := ordinary_only r floor full kind sides per
  split at sp
  · assumption
  · have src := r.source
    rw [kind] at src
    obtain ⟨l,_,_,u⟩ := active_middle r src.2.1 sides
    change cut r.a 0 < cut r.a 1 at l
    change cut r.a 5 < cut r.a 6 at u
    constructor
    · simpa [cut,Layout.bd,Spelling.words,sp,project] using l
    · rw [cut,cut,bd6] at u
      simpa [Layout.bd,Spelling.words,sp,mid,Nat.add_assoc] using u

namespace Ordinary

variable (c : Ordinary g A B)

theorem original_left (orig : twoOriginal g) (lo : g.pp<c.l) (hi : c.e<g.qq) :
    ∃ P u S D, Turned s.val (tieCR s.val) g.X P u S ∧ (ctxR s.val).Side D ∧
      S = D ++ g.X.drop g.pp ∧ P.length+u.length+D.length = g.pp ∧ P++u <+: A := by
  have st := g.win.1.2.2.2.1.2.1
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  have ⟨left,right⟩ := orig
  have before : g.pp < g.left.length := by dsimp [visible,project] at left;omega
  have get := st.2 before (by omega)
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

theorem original_right (orig : twoOriginal g) (lo : g.pp<c.l) (hi : c.e<g.qq) (bad : ¬(ctxR s.val).IsFrac (seg g.X g.pp g.qq)) :
    ∃ P u S, Turned s.val (tieCR s.val) g.X P u S ∧ g.qq ≤ P.length ∧
      SideBit s.val (seg g.X g.qq P.length) ∧ u++S <:+ B := by
  have st := g.win.1.2.2.2.1
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨ld,dp,pe,er⟩ := c.recut_lengths
  obtain ⟨_,right⟩ := orig
  have after : g.left.length+g.middle.length < g.qq := by
    dsimp [visible,project,ProductCuts.rawEnd] at right;omega
  have gd := st.2.2.1.resolve_right (fun H => by rcases H with H|H <;> omega)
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

end Ordinary

theorem original_guard_L (c : Ordinary g A B) (odd : n%2=1) (floor : 377 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned) (orig : twoOriginal g) (lo : g.pp<c.l) (hi : c.e<g.qq) (f : FactorTurn s A c.P c.x c.b) :
    ∃ P u S D S', Turned s.val (tieCR s.val) g.X P u S ∧ (ctxR s.val).Side D ∧
      S = D ++ g.X.drop g.pp ∧ P.length+u.length+D.length = g.pp ∧ P ++ u <+: A ∧
      (ctxR s.val).LongOcc 53 f.W P u S' := by
  obtain ⟨P,u,S,D,on,side,tail,len,pA⟩ := c.original_left orig lo hi
  obtain ⟨r, hW⟩ := left_common c odd floor tight pos f
  have occ : (ctxR s.val).LongOcc 53 (commonL c ++ (c.sideR ++ c.armR)) P u S := by
    rw [← commonL_X c]; exact on.1
  have hlt : P.length + u.length < (commonL c).length := by
    simp only [commonL, List.length_append, Ordinary.l] at lo ⊢
    omega
  obtain ⟨S',occ'⟩ := L519.longOcc_common_prefix (R' := r) occ hlt
  exact ⟨P,u,S,D,S',on,side,tail,len,pA,hW ▸ occ'⟩

theorem original_guard_R (c : Ordinary g A B) (odd : n%2=1) (floor : 377 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned)
    (orig : twoOriginal g) (lo : g.pp<c.l) (hi : c.e<g.qq) (bad : ¬(ctxR s.val).IsFrac (seg g.X g.pp g.qq))
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    ∃ P u S S', Turned s.val (tieCR s.val) g.X P u S ∧ g.qq ≤ P.length ∧
      SideBit s.val (seg g.X g.qq P.length) ∧ u ++ S <:+ B ∧
      Turned s.val (tieCR s.val) (inverseWord s g.X) (inverseWord s S) (inverseWord s u)
        (inverseWord s P) ∧
      inverseWord s S ++ inverseWord s u <+: inverseWord s B ∧
      (ctxR s.val).LongOcc 53 f.W (inverseWord s S) (inverseWord s u) S' := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨P,u,S,on,afterQQ,sideBit,suf⟩ := c.original_right orig lo hi bad
  have suf0 := suf
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n; linarith) (scanX g)
  have onI : Turned s.val (tieCR s.val) (inverseWord s g.X) (inverseWord s S) (inverseWord s u)
      (inverseWord s P) :=
    ⟨longOcc_winv ax on.1, by
      rw [inverseWord, winv_length]
      exact (GapMid.turned_winv s.val (by decide) (by omega) H on.1).mp on.2⟩
  obtain ⟨t, ht⟩ := suf
  have pre : inverseWord s S ++ inverseWord s u <+: inverseWord s B :=
    ⟨inverseWord s t, by rw [← ht]; simp only [inverseWord, winv_append, List.append_assoc]⟩
  obtain ⟨r, hW⟩ := right_common c odd floor tight pos f
  have occ : (ctxR s.val).LongOcc 53 (commonR c ++ inverseWord s (c.armL ++ c.sideL))
      (inverseWord s S) (inverseWord s u) (inverseWord s P) := by
    rw [← commonR_X c]; exact onI.1
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  have sz := congrArg List.length c.split
  have so := congrArg List.length on.1.1
  simp only [List.length_append] at sz so
  have hlt : (inverseWord s S).length + (inverseWord s u).length < (commonR c).length := by
    simp only [commonR, inverseWord, winv_length, List.length_append]
    simp only [Ordinary.e, Ordinary.p, Ordinary.d, Ordinary.l,
      List.length_append] at hi ld dp pe sz
    omega
  obtain ⟨S',occ'⟩ := L519.longOcc_common_prefix (R' := r) occ hlt
  exact ⟨P,u,S,S',on,afterQQ,sideBit,suf0,onI,pre,hW ▸ occ'⟩

end BurnsideOdd.TenRows.EqualityRows
