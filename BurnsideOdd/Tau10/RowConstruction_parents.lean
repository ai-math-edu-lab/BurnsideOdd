import BurnsideOdd.Tau10.RowConstruction_layout

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {o : Operands w} {p : Spelling m}

structure Parents (w : WindowBranches.Window s) (p : Spelling m) : Prop where
  first : SideBit s.val p.side₁
  second : SideBit s.val p.side₂
  ordinary : (ctxR s.val).IsFrac p.ordinary
  forward : (ctxR s.val).IsFrac p.forward
  exclusive : p.ordinary = [] ∨ p.forward = []

private theorem sideBit₃ {x y z : Wd m} (tri : (ctxR s.val).Tri x y z) : SideBit s.val z :=
  Or.inr ⟨z,⟨x,y,z,tri,Or.inr (Or.inr rfl)⟩,List.infix_refl _⟩

theorem parents_u (u : UnpreparedSpelling g o p) : Parents w p := by
  obtain ⟨rfl,_,_,_,tri,_⟩ := u
  have nil : (ctxR s.val).IsFrac [] := ⟨_,w.pre.2.2.1.1,0,List.nil_infix⟩
  exact ⟨sideBit₃ tri,Or.inl rfl,nil,nil,Or.inl rfl⟩

theorem parents_p (floor : 377 ≤ n) {flag} (sp : PreparedSpelling g o p flag) :
    Parents w p := by
  obtain ⟨h,branch⟩ := sp
  obtain ⟨_,_,_,_,_,_,_,_,turn,_⟩ := h.seam
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have nil : (ctxR s.val).IsFrac [] := ⟨_,turn.root,0,List.nil_infix⟩
  have vf : (ctxR s.val).IsFrac h.v := by
    rcases turn.compl with low | ⟨_,N,pref⟩
    · exact ⟨_,ax.root_inv _ turn.root,n,(show h.v <+: (List.replicate n (winv (ctxR s.val).inv h.a)).flatten
            from ⟨_,low.append_winv⟩).isInfix⟩
    · exact ⟨_,turn.root,N,pref.isInfix⟩
  rcases branch with ⟨_,_,_,_,rfl,_⟩ | ⟨d₁,d₂,d₃,rem,e₁,e₂,e₃,_,_,_,_,T,_,_,spell⟩ |
    ⟨pre,d,e,ρ,_,_,rfl,_,frac,_,_,_,piece,_⟩
  · exact ⟨Or.inl rfl,Or.inl rfl,vf,nil,Or.inr rfl⟩
  · obtain ⟨b,hb,fb⟩ := vf
    rw [T.hv] at fb
    split at spell <;> subst p
    · obtain ⟨_,_,_,_,_,_,fq,_⟩ := CLPREP.type2_strip_both' (L:=g.left) (R:=g.right) fb
        (S47.side_short ax ⟨_,_,_,T.triD,Or.inl rfl⟩)
        (S47.side_short ax ⟨_,_,_,T.triE,Or.inr (Or.inl rfl)⟩)
      have stripped {i j z : Wd m} (t : (ctxR s.val).Tri i j z) : SideBit s.val (P719.dM z i j) :=
        Or.inr ⟨z,⟨i,j,z,t,Or.inr (Or.inr rfl)⟩,_,_,(P719.decomp z i j).symm⟩
      exact ⟨stripped T.triD,stripped T.triE,⟨b,hb,fq⟩,nil,Or.inr rfl⟩
    · exact ⟨sideBit₃ T.triD,sideBit₃ T.triE,⟨b,hb,S47.frac_sub fb ⟨d₂,e₁,rfl⟩⟩,nil,Or.inr rfl⟩
  · refine ⟨?_,?_,nil,⟨h.a,turn.root,frac⟩,Or.inl rfl⟩
    · rcases piece with ⟨z,D,t,e₁,e₂,tri,Dd,_,_⟩ | ⟨eq,_⟩
      · exact Or.inr ⟨D,⟨_,_,_,tri,Or.inr (Or.inr rfl)⟩,(show d <+: D from ⟨t,Dd.symm⟩).isInfix⟩
      · exact Or.inl eq
    · rcases piece with ⟨_,_,_,_,_,_,_,_,tri⟩ | ⟨_,_,_,_,_,_,_,_,tri,_⟩ <;> exact sideBit₃ tri

end BurnsideOdd.TenRows.RowConstruction
