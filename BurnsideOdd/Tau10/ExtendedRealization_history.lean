import BurnsideOdd.Tau10.ExtendedRealization_stretch
import BurnsideOdd.Tau10.RowConstruction_selection
import BurnsideOdd.Tau10.RowConstruction_grid

namespace BurnsideOdd.TenRows.ExtendedRealization

open RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E Sp12AO

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem history_from_gapX (floor : 377 ≤ n) (g : ProductCuts w)
    (left : K7L.LandLS s.val (tieCR s.val) g.X g.left (output w) g.s₀ g.pp g.sL)
    (right : K7L.LandRS s.val (tieCR s.val) g.X g.left g.middle (output w) g.s₃ g.pp g.qq g.sR)
    (rec : GapRecord s.val (tieCR s.val) g.X g.left g.middle (output w) g.sL g.sR g.s₀ g.s₃ g.pp g.qq) :
    ∃ ed : EditHistory g, SelectedNext ed := by
  obtain ⟨q,B,J,bound,result,ok,hist,beginning,before,afterGap,retained,ending⟩ := rec
  obtain ⟨i,_,lo,hi⟩ := raw_four w floor g
  have pos := mark_pos w
  have mono : start w i ≤ start w (i+3) := by unfold start; rw [Nat.add_mul]; omega
  have nonempty : g.pp < g.qq := by unfold ProductCuts.rawEnd at hi; omega
  refine ⟨⟨q,B,J,bound,ok,?_,result,beginning,before,afterGap,ending,left,right⟩,retained⟩
  intro j hj _
  obtain ⟨P₀,x₀,P,x,c,y,S,b₀,b₁,a,v,L,d₁,d₂,e₁,e₂,R,h₀,h₁,root,compl,tri,res,e,sid⟩ := hist j hj
  refine ⟨P₀,x₀,P,x,c,y,S,b₀,b₁,a,v,L,d₁,d₂,e₁,e₂,R,h₀,h₁,root,compl,tri,res,?_,?_⟩
  · intro eq
    have pp := (before (by omega)).2.2
    rw [show J-1=j by omega] at pp
    simpa only [pp] using e
  · intro eq startBefore
    subst j
    have qq := (afterGap hj).1
    rw [qq]
    apply sid
    · by_cases z : J=0
      · simp [z] at qq ⊢
        omega
      · have pp := (before (by omega)).2.2
        simp only [z,ite_false] at qq ⊢
        rwa [← pp,← qq]
    · by_cases z : J=0
      · simp [z]; omega
      · have pp := (before (by omega)).2.2
        simpa only [z,ite_false,← pp] using startBefore

theorem select_historyX (floor : 377 ≤ n) (given : ProductCuts w) {X l mid r : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115))
    (anc : AnchorD s.val 115 w.left w.side w.right X l mid r)
    (can : output w = canRw s.val (tieCR s.val) X)
    (seam : w.prepared → SeamE s.val w.left w.side w.right X l mid r) :
    ∃ g : ProductCuts w, (g.X,g.left,g.middle,g.right) = (X,l,mid,r) ∧ ∃ ed : EditHistory g, SelectedNext ed := by
  obtain ⟨inst,nr,data,word,noLong⟩ := w.pre
  obtain ⟨b,e,j,j',p,q,L,R,hj,hj',many,inside,rightBound,rightFrac,leftFl,leftFrac,
      rightS,st,edL,edR,rg,lg,ls,rs,lL,lR,record⟩ :=
    gap_stretchBounds_holds s.val (tieCR s.val) (s.val.dec (k+1))
      (κ := (n:ℚ)-115) (by decide) (by omega) (by norm_num)
      w.A w.B w.left w.side w.right w.V w.a₀ w.a₁ w.G w.kr w.mm 10 w.L w.R X l mid r
      inst nr data word (by decide) scan anc.1 anc.2.1 anc.2.2.1 can
      (noRemHitW_of_noLong s.val (tieCR s.val) noLong)
  have fw : FreeWin s.val (s.val.dec (k+1)) 115 w.A w.B w.left w.side w.right w.V
      w.a₀ w.a₁ w.G w.kr w.mm 10 w.L w.R X l mid r := ⟨inst,nr,data,word,scan,anc,can,noLong⟩
  let g : ProductCuts w := ⟨X,l,mid,r,b,e,p,q,L,R,
    ⟨⟨w.pre,given.win.1.2.1,given.win.1.2.2.1,
      ⟨fw,st,rightS,leftFl,rightBound,rightFrac,leftFrac,j,j',hj,hj',many,inside⟩,
      fun hp => seamZ_of_E s.val (seam hp)⟩,edL,edR,seam⟩,⟨⟨⟨rg,lg⟩,ls⟩,rs⟩⟩
  exact ⟨g,rfl,history_from_gapX floor g lL lR record⟩

theorem history_existsX (floor : 377 ≤ n) (g : ProductCuts w) :
    ∃ g' : ProductCuts w, (g'.X,g'.left,g'.middle,g'.right) = (g.X,g.left,g.middle,g.right) ∧
      ∃ ed : EditHistory g', SelectedNext ed := by
  obtain ⟨fw,_⟩ := g.win.1.2.2.2.1
  obtain ⟨_,_,_,_,scan,anc,can,_⟩ := fw
  exact select_historyX floor g scan anc can g.win.2.2.2

end BurnsideOdd.TenRows.ExtendedRealization
