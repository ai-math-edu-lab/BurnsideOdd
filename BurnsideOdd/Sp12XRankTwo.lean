import BurnsideOdd.Sp12XCount
import BurnsideOdd.Letter6B

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind GapMid Sp12C S47h Final RunCls

variable {m n : ℕ}

theorem rankTwo_middle (s : Final5.Stage3 m n 12 1) (odd : n%2=1) (hn : 449 ≤ n)
    {A B A' E B' : Wd m} (inst : Inst s.val (tieCR s.val) (s.val.dec 1) A B A' E B')
    (prod : ProdInst s.val (s.val.dec 1) A' E B') :
    Letter6.MidPoorData' s.val A' E B' ((n:ℚ)-137) := by
  let T := s.val
  by_cases bad : Prep T A' E B'
  · obtain ⟨X,P,w,S,a,v,Y,x,Q,y,scan,can,d⟩ :=
      prepared_input T s.property.1 odd hn inst prod bad
    obtain ⟨L,m₁,m₂,m₃,R,eq,lp,rs,h₁,h₂,h₃⟩ :=
      Letter6.turn_poor' T s.property.1 (s.property.2.2 rfl) odd (by decide) (by omega) d.turn
    exact ⟨X,L,m₁,m₂,m₃,R,scan,eq,h₁,h₂,h₃,lp.trans ((List.prefix_append _ _).trans d.left),
      rs.trans ((List.suffix_append _ _).trans d.right),can⟩
  · have scan : A' ++ E ++ B' ∈ S47.SCan (ctxR T) ((n:ℚ)-137) := not_not.mp bad
    have can := R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T (T.dec 1) (by decide) (by omega)
      odd s.property.1 _ (S47.scan_mono (by change (n:ℚ)-137 ≤ n-(9*(12:ℚ)+5); linarith) scan)
    obtain ⟨A₀,B₀,hA,hB,_,e,_⟩ := prod
    have i2 := Final.comp_ih2 T (T.dec 1) (by decide) (by omega)
    have thin := s.property.2.1.2 rfl A₀ B₀ (i2 hA) (i2 hB)
    rw [e] at thin
    exact ⟨_,A',E,[],[],B',scan,by simp,thin.2.2,Or.inl P719a.lr_nil,P719a.lr_nil,
      List.prefix_refl _,List.suffix_refl _,can⟩

def RankTwoRunCover (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf →
    ProdInst s.val (s.val.dec 1) A' E B' →
    (13 ≤ mm ∨ Tight s.val V) → Letter6.MidPoorData' s.val A' E B' ((n:ℚ)-137) →
    FiveNine (ctxR s.val) (GapMid.pw V 12)

theorem rankTwoProduct_of_runCover (odd : n%2=1) (hn : 449 ≤ n)
    (cover : RankTwoRunCover m n) : RankTwoProduct m n 12 := by
  intro s A B A' E B' V a₀ a₁ G pre suf kr mm _ _ _ _ _ _ _ _ _ _ win mark
  have h := win.1
  have middle := rankTwo_middle s odd hn h.1 win.2.1
  exact rankTwo_no_cover s.val hn h.2.1 h.2.2.1 (cover s h win.2.1 mark middle)

end BurnsideOdd.Sp12X
