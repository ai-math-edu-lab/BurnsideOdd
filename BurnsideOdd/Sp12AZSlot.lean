import BurnsideOdd.Sp12AZTurn
import BurnsideOdd.Sp12EF
import BurnsideOdd.Sp12AOData2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h

def RemL {α : Type*} (C : RankCtx α) (w a W₄ : List α) : Prop :=
  W₄ ≠ [] → C.n * a.length < w.length + 2 * C.τ * a.length

section Shapes

variable {α : Type*}

theorem shape_of_typeR {C : RankCtx α} (hC : C.Axioms) {Y X P w S a v L₀ M R₀ : List α}
    (t : TurnG C Y X P w S a v) (h : TurnTypeR C P L₀ M R₀ w S a v) :
    ∃ W₁ W₂ W₃ W₄, Slots C M W₁ W₂ W₃ W₄ ∧
      (ShapeA C P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨ ShapeB3 C P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB4 C P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨ ShapeC C P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) ∧
      RemL C w a W₄ := by
  have ha := t.root
  have hnil : ∃ b ∈ C.Root, FracPower b ([] : List α) := ⟨a, ha, ⟨0, List.nil_infix⟩⟩
  have hvf : ∃ b ∈ C.Root, FracPower b v := by
    rcases t.compl with hv | hv
    · have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
      exact ⟨winv C.inv a, hC.root_inv a ha, ⟨C.n, hvb.isInfix⟩⟩
    · obtain ⟨-, N, hN⟩ := hv
      exact ⟨a, ha, ⟨N, hN.isInfix⟩⟩
  rcases h with ⟨hL, hM, hR, hge, hch⟩ | ⟨D₁, D₂, D₃, v', E₁, E₂, E₃, T2, hM⟩ |
    ⟨p, Q₁, Q₂, ρ, hP, hM, hR, hor, hρw, hfρ, hwl, hpt, hbig⟩
  · exact ⟨[], v, [], [], ⟨by simp [hM], Or.inl rfl, Or.inl rfl, hvf, hnil⟩,
      Or.inl (Or.inl ⟨hL, hM, hR, hge, hch, rfl, rfl, rfl, rfl⟩), fun h => absurd rfl h⟩
  · obtain ⟨b, hb, hfb⟩ := hvf
    exact ⟨D₃, v', E₃, [], ⟨by simp [hM],
      Or.inr ⟨D₃, ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩,
      Or.inr ⟨E₃, ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩,
      ⟨b, hb, S47.frac_sub hfb ⟨D₂, E₁, T2.hv.symm⟩⟩, hnil⟩,
      Or.inl (Or.inr (Or.inl ⟨D₁, D₂, E₁, E₂, T2, hM, rfl⟩)), fun h => absurd rfl h⟩
  · have sQ : P719a.SideBitC C Q₁ ∧ P719a.SideBitC C Q₂ := by
      rcases hpt with ⟨D₂, D₃, t', E₁, E₂, triD, hD₃, hne, triE⟩ |
        ⟨rfl, e', D₁, D₂, D₃, E₁, E₂, triD, triE, -, -⟩
      · exact ⟨Or.inr ⟨D₃, ⟨p, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩, ⟨[], t', by rw [hD₃]; simp⟩⟩,
          Or.inr ⟨Q₂, ⟨E₁, E₂, Q₂, triE, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩⟩
      · exact ⟨Or.inl rfl, Or.inr ⟨Q₂, ⟨E₁, E₂, Q₂, triE, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩⟩
    have sl : Slots C M Q₁ [] Q₂ ρ := ⟨by simp [hM], sQ.1, sQ.2, hnil, ⟨a, ha, hfρ⟩⟩
    by_cases hρ : ρ = []
    · subst hρ
      have hpt' : PieceT C a w S L₀ Q₁ Q₂ R₀ p := by simpa using hpt
      rcases hpt' with ⟨D₂, D₃, t', E₁, E₂, triD, hD₃, hne, triE⟩ |
        ⟨hQ₁, e', D₁, D₂, D₃, E₁, E₂, triD, triE, hpe, he' | ⟨K, s, hK, hs, hsS, hsl, hj⟩⟩
      · exact ⟨Q₁, [], Q₂, [], sl, Or.inr (Or.inl ⟨p, D₂, D₃, t', E₁, E₂, hP, by simp [hM], rfl,
          rfl, hR, hwl, triD, hD₃, hne, triE⟩), fun h => absurd rfl h⟩
      · exact ⟨Q₁, [], Q₂, [], sl, Or.inr (Or.inr (Or.inl ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP,
          by simp [hM, hQ₁], hQ₁, rfl, rfl, hR, hwl, triD, triE, hpe, he'⟩)), fun h => absurd rfl h⟩
      · exact ⟨Q₁, [], Q₂, [], sl, Or.inr (Or.inr (Or.inr ⟨p, e', D₁, D₂, D₃, E₁, E₂, K, s, hP,
          by simp [hM, hQ₁], hQ₁, rfl, rfl, hR, hwl, triD, triE, hpe, hK, hs, hsS, hsl, hj⟩)), fun h => absurd rfl h⟩
    · have hRS : R₀ = S := hor.resolve_left hρ
      exact ⟨Q₁, [], Q₂, ρ, sl, Or.inl (Or.inr (Or.inr ⟨p, hP, by simp [hM], rfl, hRS, hρ, hρw,
        hfρ, hwl, hpt⟩)), fun _ => hbig⟩

end Shapes

section Win

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem prepSlot_existsR (hτ : 12 ≤ τ) (hn : 36*τ+17 ≤ n) {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    {X L₀ M R₀ : Wd m} {s₀ s₃ pp qq : ℕ} {S₀ S₁ : Wd m}
    (pw : ProdWinE T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁)
    (sr : Prep T A'' E B'' → SeamER T A'' E B'' X L₀ M R₀)
    (ht : Tight T V) (hp : Prep T A'' E B'') :
    ∃ P w S a v W₁ W₂ W₃ W₄ : Wd m,
      PrepSlot T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ ∧
      Sp12E.Shape T P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧ RemL (ctxR T) w a W₄ := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨A₀, B₀, P, x, t, w, S, y, u, a, v, Y, Q, hS⟩ := sr hp
  have hS' := hS
  obtain ⟨-, -, -, -, -, -, -, -, tg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htype⟩ := hS'
  obtain ⟨W₁, W₂, W₃, W₄, sl, sh, rl⟩ := shape_of_typeR hC tg htype
  exact ⟨P, w, S, a, v, W₁, W₂, W₃, W₄, ⟨pw, ht, hp, ⟨A₀, B₀, x, t, y, u, Y, Q, seamEW_of_R T hS⟩, sl⟩,
    sh, rl⟩

end Win

section Data

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem win_dataR2 (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) dec A B A'' E B'' V a₀ a₁ G kr mm τ L R) :
    ∃ (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
      Win T dec A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
      EditL T (tieCR T) X L₀ (Cw T dec A'' E B'') s₀ pp S₀ ∧
      EditR T (tieCR T) X L₀ M (Cw T dec A'' E B'') s₃ qq S₁ ∧
      (Prep T A'' E B'' → SeamER T A'' E B'' X L₀ M R₀) ∧
      Sp12AO.GuardsS2 T dec A'' E B'' V L X L₀ M s₀ s₃ pp qq := by
  obtain ⟨inst,nr,data,word,noLong⟩ := pre
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have anchor : ∃ X L₀ M R₀ : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) ∧
      Cw T dec A'' E B'' = canRw T (tieCR T) X ∧
      AnchorD T (11*τ+5) A'' E B'' X L₀ M R₀ ∧
      (Prep T A'' E B'' → SeamER T A'' E B'' X L₀ M R₀) := by
    by_cases bad : Prep T A'' E B''
    · obtain ⟨X,L₀,M,R₀,scan,can,anc,sx⟩ := seamDataR_holds T dec (by omega) hn hodd hT inst bad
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
    Sp12AO.cWiderS2_stretchBounds_holds T (tieCR T) dec (Sp12AO.altLeftSides2 m n τ)
      (κ := (n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) (by omega) (by omega)
      (by linarith) A B A'' E B'' V a₀ a₁ G kr mm τ L R X L₀ M R₀ inst nr data word
      (by omega) scan anc.1 anc.2.1 anc.2.2.1 can (noRemHitW_of_noLong T (tieCR T) noLong)
  exact ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,
    ⟨fw,stE,rightS,leftFl,rightBound,rightFrac,leftFrac,J₀,J₁,hJ0,hJ1,hJ3,hin⟩,edL,edR,sx,
    ⟨⟨rg,lg⟩,ls⟩,rs⟩

theorem prodWinR2_exists (hτ : 6 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) (T.dec k) A B A'' E B'' V a₀ a₁ G kr mm τ L R)
    (prod : ProdInst T (T.dec k) A'' E B'') (npref : ¬ PrefInst T (T.dec k) A'' E B'') :
    ∃ (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
      ProdWinE T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
      Sp12AO.GuardsS2 T (T.dec k) A'' E B'' V L X L₀ M s₀ s₃ pp qq ∧
      (Prep T A'' E B'' → SeamER T A'' E B'' X L₀ M R₀) := by
  obtain ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,win,edL,edR,sx,g⟩ := win_dataR2 T (T.dec k) hτ hodd hn hT pre
  exact ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,⟨⟨pre,prod,npref,win,fun h => seamZ_of_E T (seamE_of_R T (sx h))⟩,
    edL,edR,fun h => seamE_of_R T (sx h)⟩,g,sx⟩

end Data

end BurnsideOdd.Sp12AZ
