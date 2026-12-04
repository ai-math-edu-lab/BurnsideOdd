import BurnsideOdd.Sp12XLayout

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Ind GapMid Sp12C Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

def SeamSavings (A' B' X L M R : Wd m) (gL gR : ℕ) : Prop :=
  (gL=0 ∧ gR=0) ∨
  ∃ P w S a v Y x Q y, SeamInput T A' B' X P w S a v Y x Q y ∧
    Cuts (ctxR T) P w S a L M R ∧
    (0<gL → ∃ D, P=L++D ∧ P719a.SideBitC (ctxR T) D) ∧
    (0<gR → ∃ D, S=D++R ∧ P719a.SideBitC (ctxR T) D)

private theorem side_slot (ax : (ctxR T).Axioms) {w : Wd m} (bit : P719a.SideBitC (ctxR T) w) :
    PS (ctxR T) w := by
  right
  intro a ha
  rcases bit with rfl | ⟨s,hs,sub⟩
  · exact pw_nil_free (List.ne_nil_of_length_pos (ax.root_primitive a ha).length_pos) (by decide)
  · exact side_noPow T ax hs sub ha

theorem middle_price {A B A' E B' X L M R : Wd m} (hk : 1≤k) (hn : 449≤n)
    (inst : Inst T (tieCR T) (T.dec k) A B A' E B') (anch : Anchor12 T A' E B' X L M R) :
    ∃ (pieces : List (Wd m)) (gL gR : ℕ), M=pieces.flatten ∧
      (∀ u∈pieces, PS (ctxR T) u) ∧ gL≤1 ∧ gR≤1 ∧ pieces.length≤1+gL+gR ∧
      SeamSavings T A' B' X L M R gL gR := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  by_cases same : M=E
  · subst E
    have ok : PS (ctxR T) M := Or.inr (fun c hc => E_noPow T hk (by omega) ax inst.1.2.2.2.2.1 hc)
    exact ⟨[M],0,0,by simp,by simpa using ok,by decide,by decide,by simp,Or.inl ⟨rfl,rfl⟩⟩
  obtain h | ⟨P,w,S,a,v,Y,x,Q,y,d,_,_,cuts⟩ := anch.2.2.2.2.2
  · exact (same h.2.2.1).elim
  have data := cuts
  rcases cuts with ⟨D,E',U,V',F,b,el,er,dl,dr,word,hu,hf,hb,fv,_,_⟩ |
      ⟨U,F,ρ,word,hu,hf,hρ,ll,rr,_⟩
  · have ps : PS (ctxR T) V' := Or.inl ⟨b,hb,fv⟩
    exact ⟨[U,V',F],1,1,by simpa using word,by
      simpa using And.intro (side_slot T ax hu) (And.intro ps (side_slot T ax hf)),le_rfl,le_rfl,by simp,
      Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,data,fun _ => ⟨D,el,dl⟩,fun _ => ⟨E',er,dr⟩⟩⟩
  · have psU := side_slot T ax hu
    have psF := side_slot T ax (Or.inr ⟨F,hf,List.infix_refl _⟩)
    have psR : PS (ctxR T) ρ := Or.inl ⟨a,d.turn.root,S47.frac_sub (S47h.compl_fracPower d.turn.compl) hρ.isInfix⟩
    have left (ne : U≠[]) : ∃ D, P=L++D ∧ P719a.SideBitC (ctxR T) D := by
      obtain ⟨D,hd,e⟩ := ll ne
      exact ⟨D,e,Or.inr ⟨D,hd,List.infix_refl _⟩⟩
    have right (ne : ρ≠[]) : ∃ D, S=D++R ∧ P719a.SideBitC (ctxR T) D :=
      ⟨[],by simpa using (rr ne).symm,Or.inl rfl⟩
    by_cases ul : U=[]
    · by_cases tl : ρ=[]
      · exact ⟨[F],0,0,by simpa [ul,tl] using word,by simpa using psF,by decide,by decide,by simp,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨[F,ρ],0,1,by simpa [ul] using word,by simpa using And.intro psF psR,by decide,le_rfl,by simp,
          Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,data,by omega,fun _ => right tl⟩⟩
    · by_cases tl : ρ=[]
      · exact ⟨[U,F],1,0,by simpa [tl] using word,by simpa using And.intro psU psF,le_rfl,by decide,by simp,
          Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,data,fun _ => left ul,by omega⟩⟩
      · exact ⟨[U,F,ρ],1,1,by simpa using word,by simpa using And.intro psU (And.intro psF psR),
          le_rfl,le_rfl,by simp,Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,data,fun _ => left ul,fun _ => right tl⟩⟩

end BurnsideOdd.Sp12Y
