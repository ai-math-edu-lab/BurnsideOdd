import BurnsideOdd.FinWideD
import BurnsideOdd.LemF12C3

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12C

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def ProdInst (A'' E B'' : Wd m) : Prop :=
  ∃ A B : Wd m, A ∈ (rankData T (tieCR T) dec).Can ∧ B ∈ (rankData T (tieCR T) dec).Can ∧
    (T.dec k A B).A' = A'' ∧ (T.dec k A B).D₃ = E ∧ (T.dec k A B).B' = B''

def PrefInst (A'' E B'' : Wd m) : Prop :=
  B'' = [] ∧ ∃ A A₁ E₁ : Wd m, A ∈ (rankData T (tieCR T) dec).Can ∧ A₁ <+: A ∧
    CanTriAt n τ T.Rel k k E₁ [] E ∧ A₁ = A'' ++ E₁ ∧ T.can k A₁ = A'' ++ E

theorem act_iff (A'' E B'' : Wd m) :
    P719a.Act T (rankData T (tieCR T) dec) A'' E B'' ↔
      ProdInst T dec A'' E B'' ∨ PrefInst T dec A'' E B'' := Iff.rfl

def Prep (A'' E B'' : Wd m) : Prop :=
  A'' ++ E ++ B'' ∉ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ))

def Win (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ) (X L₀ M R₀ : Wd m)
    (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m) : Prop :=
  FreeWin T dec (11*τ+5) A B A'' E B'' V a₀ a₁ G kr mm τ L R X L₀ M R₀ ∧
  Align.StretchE T (tieCR T) X L₀ M (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁ ∧
  CoreWide.RightS T X L₀ M pp qq ∧
  s₀ ≤ q0 T dec A'' E B'' L + 2*V.length ∧
  q0 T dec A'' E B'' L + τ*V.length ≤ s₃ + 2*V.length ∧
  (s₃ ≤ q0 T dec A'' E B'' L + τ*V.length → ∃ b ∈ (ctxR T).Root,
    FracPower b (S71d.seg (Cw T dec A'' E B'') s₃ (q0 T dec A'' E B'' L + τ*V.length))) ∧
  (q0 T dec A'' E B'' L < s₀ → ∃ b ∈ (ctxR T).Root,
    FracPower b (S71d.seg (Cw T dec A'' E B'') (q0 T dec A'' E B'' L) s₀)) ∧
  ∃ J₀ J₁ : ℕ, J₀ ≤ J₁ ∧ J₁ ≤ τ - 1 ∧ τ - 1 ≤ J₁ - J₀ + 3 ∧
    ∀ j, J₀ ≤ j → j < J₁ → s₀ ≤ q0 T dec A'' E B'' L + kr % V.length + j * V.length ∧
      q0 T dec A'' E B'' L + kr % V.length + j * V.length + (w0 a₀ a₁ mm).length ≤ s₃

def ProdWin (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ) (X L₀ M R₀ : Wd m)
    (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m) : Prop :=
  Pre T (tieCR T) (T.dec k) A B A'' E B'' V a₀ a₁ G kr mm τ L R ∧
  ProdInst T (T.dec k) A'' E B'' ∧ ¬ PrefInst T (T.dec k) A'' E B'' ∧
  Win T (T.dec k) A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
  (Prep T A'' E B'' → FinWide.SeamZ T A'' X L₀ M)

end Defs

def LowFalse (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ),
    Pre s.val (tieCR s.val) (s.val.dec (k+1)) A B A'' E B'' V a₀ a₁ G kr mm τ L R →
    (τ + 1 ≤ mm ∨ Tight s.val V) → False

def PrefixCase (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ),
    Pre s.val (tieCR s.val) (s.val.dec (k+1)) A B A'' E B'' V a₀ a₁ G kr mm τ L R →
    (τ + 1 ≤ mm ∨ Tight s.val V) →
    PrefInst s.val (s.val.dec (k+1)) A'' E B'' → False

def RankTwoProduct (m n τ : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n τ (0+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
    ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
    (τ + 1 ≤ mm ∨ Tight s.val V) → False

def ThickProduct (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
    ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
    τ + 1 ≤ mm → False

def TightRow (m n τ : ℕ) (row : Prop → Prop → Prop → Prop) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
    ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
    Tight s.val V →
    row (Prep s.val A'' E B'') (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀)
      (s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length) → False

def TightUnprepNone (m n τ : ℕ) : Prop := TightRow m n τ (fun p l i => ¬ p ∧ ¬ l ∧ ¬ i)

def TightUnprepOne (m n τ : ℕ) : Prop :=
  TightRow m n τ (fun p l i => ¬ p ∧ ((l ∧ ¬ i) ∨ (¬ l ∧ i)))

def TightUnprepBoth (m n τ : ℕ) : Prop := TightRow m n τ (fun p l i => ¬ p ∧ l ∧ i)

def TightPrepNone (m n τ : ℕ) : Prop := TightRow m n τ (fun p l i => p ∧ ¬ l ∧ ¬ i)

def TightPrepOne (m n τ : ℕ) : Prop :=
  TightRow m n τ (fun p l i => p ∧ ((l ∧ ¬ i) ∨ (¬ l ∧ i)))

def TightPrepBoth (m n τ : ℕ) : Prop := TightRow m n τ (fun p l i => p ∧ l ∧ i)

section Data

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem win_data (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) dec A B A'' E B'' V a₀ a₁ G kr mm τ L R) :
    ∃ (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
      Win T dec A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
      (Prep T A'' E B'' → FinWide.SeamZ T A'' X L₀ M) := by
  obtain ⟨inst,nr,data,word,noLong⟩ := pre
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have anchor : ∃ X L₀ M R₀ : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) ∧
      Cw T dec A'' E B'' = canRw T (tieCR T) X ∧
      AnchorD T (11*τ+5) A'' E B'' X L₀ M R₀ ∧
      (Prep T A'' E B'' → FinWide.SeamZ T A'' X L₀ M) := by
    by_cases bad : Prep T A'' E B''
    · obtain ⟨X,L₀,M,R₀,scan,can,anc,sx⟩ := FinWide.seamDataZ_holds T dec (by omega) hn hodd hT inst bad
      exact ⟨X,L₀,M,R₀,scan,can,anc,fun _ => sx⟩
    · have base : A'' ++ E ++ B'' ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) :=
        not_not.mp bad
      have ed : (((11*τ+5 : ℕ)) : ℚ) = 11*(τ : ℚ)+5 := by push_cast; ring
      have hκ : (n : ℚ) - ((11*τ+5 : ℕ) : ℚ) ≤ (n : ℚ)-(9*(τ : ℚ)+5) := by
        rw [ed]; have : (0:ℚ) ≤ τ := Nat.cast_nonneg τ; linarith
      have can := R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T dec (by omega) hn hodd
        hT _ (S47.scan_mono hκ base)
      exact ⟨A'' ++ E ++ B'', A'', E, B'', base, can,
        ⟨rfl,List.prefix_refl _,List.suffix_refl _,Or.inl ⟨base,rfl,rfl,rfl⟩⟩,
        fun h => absurd base h⟩
  obtain ⟨X,L₀,M,R₀,scan,can,anc,sx⟩ := anchor
  have fw : FreeWin T dec (11*τ+5) A B A'' E B'' V a₀ a₁ G kr mm τ L R X L₀ M R₀ :=
    ⟨inst,nr,data,word,scan,anc,can,noLong⟩
  obtain ⟨s₀,s₃,J₀,J₁,pp,qq,S₀,S₁,hJ0,hJ1,hJ3,hin,rightBound,rightFrac,leftFl,leftFrac,
      rightS,stE⟩ :=
    CoreWider.cWider_stretchBounds_holds T (tieCR T) dec (CoreBroad.altLeftSides m n τ)
      (κ := (n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) (by omega) (by omega)
      (by linarith) A B A'' E B'' V a₀ a₁ G kr mm τ L R X L₀ M R₀ inst nr data word
      (by omega) scan anc.1 anc.2.1 anc.2.2.1 can (noRemHitW_of_noLong T (tieCR T) noLong)
  exact ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,
    ⟨fw,stE,rightS,leftFl,rightBound,rightFrac,leftFrac,J₀,J₁,hJ0,hJ1,hJ3,hin⟩,sx⟩

end Data

theorem lowFalse_of_cases {m n τ : ℕ} (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (pref : PrefixCase m n τ) (two : RankTwoProduct m n τ) (thick : ThickProduct m n τ)
    (u0 : TightUnprepNone m n τ) (u1 : TightUnprepOne m n τ) (u2 : TightUnprepBoth m n τ)
    (p0 : TightPrepNone m n τ) (p1 : TightPrepOne m n τ) (p2 : TightPrepBoth m n τ) :
    LowFalse m n τ := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm pre choice
  by_cases hpre : PrefInst s.val (s.val.dec (k+1)) A'' E B''
  · exact pref k s A B A'' E B'' V a₀ a₁ G L R kr mm pre choice hpre
  have prod : ProdInst s.val (s.val.dec (k+1)) A'' E B'' :=
    ((act_iff s.val (s.val.dec (k+1)) A'' E B'').1 pre.1.2.1).resolve_right hpre
  obtain ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,win,sx⟩ :=
    win_data s.val (s.val.dec (k+1)) hτ hodd hn s.property.1 pre
  have pw : ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ :=
    ⟨pre,prod,hpre,win,sx⟩
  rcases k with _ | k
  · exact two s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw choice
  rcases choice with hthick | htight
  · exact thick k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw hthick
  by_cases hp : Prep s.val A'' E B'' <;>
    by_cases hl : q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ <;>
    by_cases hi : s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length
  · exact p2 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw htight
      ⟨hp,hl,hi⟩
  · exact p1 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw htight
      ⟨hp,Or.inl ⟨hl,hi⟩⟩
  · exact p1 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw htight
      ⟨hp,Or.inr ⟨hl,hi⟩⟩
  · exact p0 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw htight
      ⟨hp,hl,hi⟩
  · exact u2 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw htight
      ⟨hp,hl,hi⟩
  · exact u1 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw htight
      ⟨hp,Or.inl ⟨hl,hi⟩⟩
  · exact u1 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw htight
      ⟨hp,Or.inr ⟨hl,hi⟩⟩
  · exact u0 k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw htight
      ⟨hp,hl,hi⟩

theorem space718_of_lowFalse {m n τ : ℕ} (h : LowFalse m n τ) : R557.Space718 m n τ := by
  intro k s A B A'' E B'' V a₀ a₁ X₁ L R kr mm T dec pre choice
  exact (h k s A B A'' E B'' V a₀ a₁ X₁ L R kr mm pre choice).elim

theorem space718_of_cases {m n τ : ℕ} (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (pref : PrefixCase m n τ) (two : RankTwoProduct m n τ) (thick : ThickProduct m n τ)
    (u0 : TightUnprepNone m n τ) (u1 : TightUnprepOne m n τ) (u2 : TightUnprepBoth m n τ)
    (p0 : TightPrepNone m n τ) (p1 : TightPrepOne m n τ) (p2 : TightPrepBoth m n τ) :
    R557.Space718 m n τ :=
  space718_of_lowFalse (lowFalse_of_cases hτ hodd hn pref two thick u0 u1 u2 p0 p1 p2)

theorem space718_12_of_cases {m n : ℕ} (hodd : n % 2 = 1) (hn : 449 ≤ n)
    (pref : PrefixCase m n 12) (two : RankTwoProduct m n 12) (thick : ThickProduct m n 12)
    (u0 : TightUnprepNone m n 12) (u1 : TightUnprepOne m n 12) (u2 : TightUnprepBoth m n 12)
    (p0 : TightPrepNone m n 12) (p1 : TightPrepOne m n 12) (p2 : TightPrepBoth m n 12) :
    R557.Space718 m n 12 :=
  space718_of_cases (by norm_num) hodd (by omega) pref two thick u0 u1 u2 p0 p1 p2

end BurnsideOdd.Sp12C
