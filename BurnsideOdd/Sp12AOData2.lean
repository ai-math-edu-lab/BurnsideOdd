import BurnsideOdd.Sp12AOStretch2
import BurnsideOdd.Sp12AOData

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12E

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def GuardsS2 (A'' E B'' V L X L₀ M : Wd m) (s₀ s₃ pp qq : ℕ) : Prop :=
  GuardsS T dec A'' E B'' V L X L₀ s₀ s₃ pp qq ∧ RightSp T (tieCR T) X L₀ M pp qq

end Defs

section Data

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem win_dataS2 (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) dec A B A'' E B'' V a₀ a₁ G kr mm τ L R) :
    ∃ (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
      Win T dec A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
      EditL T (tieCR T) X L₀ (Cw T dec A'' E B'') s₀ pp S₀ ∧
      EditR T (tieCR T) X L₀ M (Cw T dec A'' E B'') s₃ qq S₁ ∧
      (Prep T A'' E B'' → SeamE T A'' E B'' X L₀ M R₀) ∧
      GuardsS2 T dec A'' E B'' V L X L₀ M s₀ s₃ pp qq := by
  obtain ⟨inst,nr,data,word,noLong⟩ := pre
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have anchor : ∃ X L₀ M R₀ : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) ∧
      Cw T dec A'' E B'' = canRw T (tieCR T) X ∧
      AnchorD T (11*τ+5) A'' E B'' X L₀ M R₀ ∧
      (Prep T A'' E B'' → SeamE T A'' E B'' X L₀ M R₀) := by
    by_cases bad : Prep T A'' E B''
    · obtain ⟨X,L₀,M,R₀,scan,can,anc,sx⟩ := seamDataE_holds T dec (by omega) hn hodd hT inst bad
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
      rightS,stE,edL,edR,rg,lg,ls,rs⟩ :=
    cWiderS2_stretchBounds_holds T (tieCR T) dec (altLeftSides2 m n τ)
      (κ := (n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) (by omega) (by omega)
      (by linarith) A B A'' E B'' V a₀ a₁ G kr mm τ L R X L₀ M R₀ inst nr data word
      (by omega) scan anc.1 anc.2.1 anc.2.2.1 can (noRemHitW_of_noLong T (tieCR T) noLong)
  exact ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,
    ⟨fw,stE,rightS,leftFl,rightBound,rightFrac,leftFrac,J₀,J₁,hJ0,hJ1,hJ3,hin⟩,edL,edR,sx,
    ⟨⟨rg,lg⟩,ls⟩,rs⟩

theorem prodWinES2_exists (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) (T.dec k) A B A'' E B'' V a₀ a₁ G kr mm τ L R)
    (prod : ProdInst T (T.dec k) A'' E B'') (npref : ¬ PrefInst T (T.dec k) A'' E B'') :
    ∃ (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
      ProdWinE T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
      GuardsS2 T (T.dec k) A'' E B'' V L X L₀ M s₀ s₃ pp qq := by
  obtain ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,win,edL,edR,sx,g⟩ := win_dataS2 T (T.dec k) hτ hodd hn hT pre
  exact ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,⟨⟨pre,prod,npref,win,fun h => seamZ_of_E T (sx h)⟩,
    edL,edR,sx⟩,g⟩

end Data

end BurnsideOdd.Sp12AO
