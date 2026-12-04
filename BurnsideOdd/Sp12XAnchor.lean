import BurnsideOdd.Sp12XSeam

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind GapMid Sp12C S47h Final RunCls

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

structure SeamInput (A' B' X P w S a v Y x Q y : Wd m) : Prop where
  turn : TurnG (ctxR T) Y X P w S a v
  left : P ++ x <+: A'
  right : y ++ S <:+ B'
  split : w = x ++ Q ++ y
  short : S47.Short (ctxR T) 48 Q
  left_le : (x.length : ℚ) ≤ ((n : ℚ)/2+37)*a.length
  right_le : (y.length : ℚ) ≤ ((n : ℚ)/2+37)*a.length
  long : 12*a.length ≤ w.length

theorem prepared_input (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    {A B A' E B' : Wd m} (inst : Inst T (tieCR T) (T.dec k) A B A' E B')
    (prod : ProdInst T (T.dec k) A' E B') (bad : Prep T A' E B') :
    ∃ X P w S a v Y x Q y, X ∈ S47.SCan (ctxR T) ((n:ℚ)-137) ∧
      Cw T (T.dec k) A' E B' = canRw T (tieCR T) X ∧ SeamInput T A' B' X P w S a v Y x Q y := by
  obtain ⟨A₀,B₀,hA,hB,rfl,rfl,rfl⟩ := prod
  obtain ⟨c,hc,xa,xb,hxa,hxb,hf,hlt,_,_⟩ :=
    N37.S.GapMid.seamThrough_d T (tieCR T) (T.dec k)
      (N37.hyp_tieCRB T (by decide) (by omega) odd spec) (by decide) (by omega) 137
      (by omega) inst.1 bad
  obtain ⟨X,_,_,_,P,x,t,w,S,y,u,a,v,Y,Q,scan,_,_,_,can,ae,be,_,_,_,_,tg,ha,_,_,_,_,sum,lx,ly,_,
    eq,short,_⟩ := FinWide.seam_shapeZ T (by decide) 137 (by decide) (by omega) (by omega) odd spec
      hA hB ⟨c,hc,xa,xb,hxa,hxb,hf,hlt⟩
  have i2 := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨_,_,_,_,ec⟩ := T.ih10 k le_rfl A₀ B₀ (i2 hA) (i2 hB)
  refine ⟨X,P,w,S,a,v,Y,x,Q,y,scan,?_,tg,⟨t,ae.symm⟩,⟨u,by rw [be,List.append_assoc]⟩,
    eq,short,by convert lx using 1 <;> push_cast <;> ring,by convert ly using 1 <;> push_cast <;> ring,?_⟩
  · rw [← can]
    change (rankData T (tieCR T) (T.dec k)).can _ = (DF T).can _
    rw [Final.comp_can_ext T (T.dec k) (A₀ ++ B₀), ec]
  · have hnq : (449:ℚ) ≤ n := by exact_mod_cast hn
    have low : (12:ℚ)*a.length ≤ ((n:ℚ)-137-4*12)*a.length :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hl : (12:ℚ)*a.length ≤ (x.length:ℚ)+y.length := low.trans sum.le
    have hl' : 12*a.length ≤ x.length+y.length := by exact_mod_cast hl
    rw [eq]; simp only [List.length_append]; omega

def Anchor12 (A' E B' X L M R : Wd m) : Prop :=
  X ∈ S47.SCan (ctxR T) ((n:ℚ)-137) ∧ Cw T (T.dec k) A' E B' = canRw T (tieCR T) X ∧
  X = L ++ M ++ R ∧ L <+: A' ∧ R <:+ B' ∧
  ((¬ Prep T A' E B' ∧ L=A' ∧ M=E ∧ R=B') ∨
   ∃ P w S a v Y x Q y, SeamInput T A' B' X P w S a v Y x Q y ∧
    L <+: P ∧ R <:+ S ∧ Cuts (ctxR T) P w S a L M R)

theorem product_anchor (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    {A B A' E B' : Wd m} (inst : Inst T (tieCR T) (T.dec k) A B A' E B')
    (prod : ProdInst T (T.dec k) A' E B') : ∃ X L M R, Anchor12 T A' E B' X L M R := by
  by_cases bad : Prep T A' E B'
  · obtain ⟨X,P,w,S,a,v,Y,x,Q,y,scan,can,d⟩ := prepared_input T spec odd hn inst prod bad
    obtain ⟨L,M,R,eq,lp,rs,cuts⟩ := turn_cuts T hn d.turn d.long
    exact ⟨X,L,M,R,scan,can,eq,lp.trans ((List.prefix_append _ _).trans d.left),
      rs.trans ((List.suffix_append _ _).trans d.right),
      Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,lp,rs,cuts⟩⟩
  · have scan : A' ++ E ++ B' ∈ S47.SCan (ctxR T) ((n:ℚ)-137) := not_not.mp bad
    have can := R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T (T.dec k) (by decide) (by omega)
      odd spec _ (S47.scan_mono (by change (n:ℚ)-137 ≤ n-(9*(12:ℚ)+5); linarith) scan)
    exact ⟨_,A',E,B',scan,can,rfl,List.prefix_refl _,List.suffix_refl _,Or.inl ⟨bad,rfl,rfl,rfl⟩⟩

theorem seam_lengths {A' B' X P w S a v Y x Q y L M R : Wd m}
    (d : SeamInput T A' B' X P w S a v Y x Q y) (cuts : Cuts (ctxR T) P w S a L M R)
    (short : S47.Short (ctxR T) 26 M) (hn : 449 ≤ n) :
    n*a.length < w.length + 50*a.length ∧
    179*a.length < 2*x.length ∧ 179*a.length < 2*y.length := by
  have ha := d.turn.root
  have ap := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive a ha).length_pos
  have hw : n*a.length < w.length + 50*a.length := by
    rcases cuts with ⟨_,_,U,v',F,b,_,_,_,_,eq,_,_,hb,hf,bl,big⟩ |
      ⟨_,_,_,_,_,_,_,_,_,big⟩
    · have sub : v' <:+: M := ⟨U,F,eq.symm⟩
      have lt := short b hb v' sub hf
      rw [bl] at lt
      change n*a.length < _ at big
      omega
    · change n*a.length < _ at big
      omega
  have fq : FracPower a Q := S47.frac_sub (S47h.compl_fracPower d.turn.compl) ⟨x,y,d.split.symm⟩
  have qlt := d.short a ha Q (List.infix_refl _) fq
  refine ⟨hw,?_⟩
  rw [d.split] at hw
  simp only [List.length_append] at hw
  have bound := Nat.mul_le_mul_right a.length hn
  have lx := d.left_le
  have ly := d.right_le
  have hwq : (n:ℚ)*a.length < x.length + Q.length + y.length + 50*a.length := by exact_mod_cast hw
  have qlt' : (Q.length:ℚ) < 48*a.length := by exact_mod_cast qlt
  have floor' : (449:ℚ)*a.length ≤ n*a.length := by exact_mod_cast bound
  constructor
  · exact_mod_cast (show (179:ℚ)*a.length < 2*x.length by nlinarith)
  · exact_mod_cast (show (179:ℚ)*a.length < 2*y.length by nlinarith)

end BurnsideOdd.Sp12X
