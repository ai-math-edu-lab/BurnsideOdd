import BurnsideOdd.Tau11.LayoutKernel_stretch
import BurnsideOdd.Tau11.LayoutKernel_term
import BurnsideOdd.Tau11.LayoutBlock_main

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open S47 S47h P719a AnchS Sp12E CLB3

section Data

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12AO

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem win_dataL (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) dec A B A'' E B'' V a₀ a₁ G kr mm τ L R) :
    ∃ (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
      Win T dec A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
      EditL T (tieCR T) X L₀ (Cw T dec A'' E B'') s₀ pp S₀ ∧
      EditR T (tieCR T) X L₀ M (Cw T dec A'' E B'') s₃ qq S₁ ∧
      (Prep T A'' E B'' → SeamE T A'' E B'' X L₀ M R₀) ∧
      GuardsS2 T dec A'' E B'' V L X L₀ M s₀ s₃ pp qq ∧
      (Prep T A'' E B'' → SeamET T A'' E B'' X L₀ M R₀) ∧
      K7L.LandLS T (tieCR T) X L₀ (Cw T dec A'' E B'') s₀ pp S₀ ∧
      K7L.LandRS T (tieCR T) X L₀ M (Cw T dec A'' E B'') s₃ pp qq S₁ := by
  obtain ⟨inst,nr,data,word,noLong⟩ := pre
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have anchor : ∃ X L₀ M R₀ : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) ∧
      Cw T dec A'' E B'' = canRw T (tieCR T) X ∧
      AnchorD T (11*τ+5) A'' E B'' X L₀ M R₀ ∧
      (Prep T A'' E B'' → SeamET T A'' E B'' X L₀ M R₀) := by
    by_cases bad : Prep T A'' E B''
    · obtain ⟨X,L₀,M,R₀,scan,can,anc,sx⟩ := seamDataET_holds T dec (by omega) hn hodd hT inst bad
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
      rightS,stE,edL,edR,rg,lg,ls,rs,landL,landR⟩ :=
    K7L.cWiderL_stretchBounds_holds T (tieCR T) dec (altLeftSides2 m n τ)
      (κ := (n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) (by omega) (by omega)
      (by linarith) A B A'' E B'' V a₀ a₁ G kr mm τ L R X L₀ M R₀ inst nr data word
      (by omega) scan anc.1 anc.2.1 anc.2.2.1 can (noRemHitW_of_noLong T (tieCR T) noLong)
  exact ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,
    ⟨fw,stE,rightS,leftFl,rightBound,rightFrac,leftFrac,J₀,J₁,hJ0,hJ1,hJ3,hin⟩,edL,edR,
    fun h => seamE_of_T T (sx h), ⟨⟨⟨rg,lg⟩,ls⟩,rs⟩, sx, landL, landR⟩

theorem prodWinES2_existsL (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) (T.dec k) A B A'' E B'' V a₀ a₁ G kr mm τ L R)
    (prod : ProdInst T (T.dec k) A'' E B'') (npref : ¬ PrefInst T (T.dec k) A'' E B'') :
    ∃ (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
      ProdWinE T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
      GuardsS2 T (T.dec k) A'' E B'' V L X L₀ M s₀ s₃ pp qq ∧
      (Prep T A'' E B'' → SeamET T A'' E B'' X L₀ M R₀) ∧
      K7L.LandLS T (tieCR T) X L₀ (Cw T (T.dec k) A'' E B'') s₀ pp S₀ ∧
      K7L.LandRS T (tieCR T) X L₀ M (Cw T (T.dec k) A'' E B'') s₃ pp qq S₁ := by
  obtain ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,win,edL,edR,sx,g,sxT,lL,lR⟩ :=
    win_dataL T (T.dec k) hτ hodd hn hT pre
  exact ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,⟨⟨pre,prod,npref,win,fun h => seamZ_of_E T (sx h)⟩,
    edL,edR,sx⟩,g,sxT,lL,lR⟩

end Data

section Cuts

open RankCtx RankR Ind GapMid RunCls Sp12C S71 Sp12D AssemblyGeometry CLPREP CLPROT

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem landedCuts_exist (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g₀ : AssemblyGeometry.ProductCuts w) :
    ∃ g : AssemblyGeometry.ProductCuts w,
      (w.prepared → SeamET s.val w.left w.side w.right g.X g.left g.middle g.right) ∧
      LandL w g ∧ LandR w g := by
  obtain ⟨X, l, M, r, b, e, p, q, L, R, win, gd, sxT, lL, lR⟩ := prodWinES2_existsL s.val
    (by decide) odd (by omega) s.property.1 w.pre g₀.win.1.2.1 g₀.win.1.2.2.1
  refine ⟨⟨X, l, M, r, b, e, p, q, L, R, win, gd⟩, sxT, ?_, ?_⟩
  · rcases lL with h | ⟨h1, h2, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  · rcases lR with h | ⟨h1, h2, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩

theorem b3Trace11_rebuiltL (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (ne : Nonempty (AssemblyGeometry.ProductCuts w)) (tight : Tight s.val w.V) (prep : w.prepared) :
    ∃ (g : AssemblyGeometry.ProductCuts w) (P wd S a v W₁ W₂ W₃ W₄ : Wd m)
      (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄),
      B3TraceU w g P wd S a v W₁ W₂ W₃ W₄ ∧ B3Trace11 w g P wd S a v W₁ W₂ W₃ W₄ ∧
        RemBound (n := n) a wd W₄ ∧ LandL w g ∧ LandR w g ∧
        CLONE.ClipLRes w g W₁ W₂ W₃ W₄ ∧ CLONE.ClipRRes w g W₁ W₂ W₃ W₄ := by
  obtain ⟨g₀⟩ := ne
  obtain ⟨g, hT, lL, lR⟩ := landedCuts_exist odd floor w g₀
  obtain ⟨P, wd, S, a, v, W₁, W₂, W₃, W₄, slot, tr, bd⟩ := tracedSlotX floor w g hT tight prep
  exact ⟨g, P, wd, S, a, v, W₁, W₂, W₃, W₄, slot, tr, b3Trace11_of_U tr, bd, lL, lR,
    clipLRes_land w g odd floor slot lR, clipRRes_land w g odd floor slot lL⟩

end Cuts

end BurnsideOdd.CLK7
