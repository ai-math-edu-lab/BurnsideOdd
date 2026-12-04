import BurnsideOdd.Letter6C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718

section Lists

variable {α : Type*}

theorem infix_seg_split {L P : List α} {i j : ℕ} (h : P <:+: S71d.seg L i j) (hP : P ≠ []) :
    ∃ U W, L = U ++ P ++ W ∧ i ≤ U.length ∧ U.length + P.length ≤ j := by
  obtain ⟨s, t, hst⟩ := h
  unfold S71d.seg at hst
  have hlen := congrArg List.length hst
  simp only [List.length_append, List.length_drop, List.length_take] at hlen
  have hPl : 0 < P.length := List.length_pos_of_ne_nil hP
  have hij : i ≤ j := by omega
  have hiL : i ≤ L.length := by omega
  refine ⟨L.take i ++ s, t ++ L.drop j, ?_, ?_, ?_⟩
  · have e1 : L.take j = L.take i ++ (L.take j).drop i := by
      conv_lhs => rw [← List.take_append_drop i (L.take j)]
      rw [List.take_take, Nat.min_eq_left hij]
    calc L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
      _ = _ := by rw [e1, ← hst]; simp only [List.append_assoc]
  · simp only [List.length_append, List.length_take]; omega
  · simp only [List.length_append, List.length_take]; omega

theorem count_one {st : ℕ → ℕ} {ℓ : ℕ}
    {J₀ J₁ K s₀ s₃ : ℕ} (hin : ∀ j, J₀ ≤ j → j < J₁ → s₀ ≤ st j ∧ st j + ℓ ≤ s₃)
    (h : ∀ j, j + K < J₁ → s₀ ≤ st j → st (j + K) + ℓ ≤ s₃ → False) : J₁ ≤ J₀ + K := by
  by_contra hJ
  exact h J₀ (by omega) (hin J₀ le_rfl (by omega)).1 (hin (J₀ + K) (by omega) (by omega)).2

theorem fin_count {N J₀ J₁ K N₀ : ℕ} (h1 : J₁ ≤ N - 1) (h3 : N - 1 ≤ J₁ - J₀ + 3)
    (hJK : J₁ ≤ J₀ + K) (hKN : K + 4 ≤ N₀) : N ≤ N₀ := by omega

end Lists

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

noncomputable abbrev Cw (A'' E B'' : Wd m) : Wd m := cZ T (RankR.tieCR T) dec A'' E B''

noncomputable abbrev q0 (A'' E B'' L₁ : Wd m) : ℕ := off T (RankR.tieCR T) dec A'' E B'' + L₁.length

abbrev w0 (a₀ a₁ : Wd m) (mm : ℕ) : Wd m := GapMid.pw (a₀ ++ a₁) mm ++ a₀

def FreeWin (d : ℕ) (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr mm N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m) :
    Prop :=
  Inst T (RankR.tieCR T) dec A B A'' E B'' ∧ NonRoot T V ∧ R78Data T V a₀ a₁ X₁ kr mm ∧
    P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁ ∧
    X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) ∧ AnchorD T d A'' E B'' X L₀ Mm R₀ ∧
    Cw T dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X ∧
    ¬ LongIn T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁) (q0 T dec A'' E B'' L₁ + N * V.length)

def Layout (X L₀ Mm C : Wd m) (s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ : ℕ) (S₀ Xp S₁ : Wd m) : Prop :=
  S71d.seg C s₀ s₁ = S₀ ++ S71d.seg X g₀ g₁ ∧ SideBit T S₀ ∧ g₁ ≤ L₀.length ∧
    (g₀ < g₁ → ∃ P u S, Turned T (RankR.tieCR T) X P u S ∧ P.length + u.length ≤ g₀) ∧
    S71d.seg C s₁ s₂ <:+: Mm ∧
    S71d.seg C s₂ s₃ = S71d.seg X h₀ h₁ ++ Xp ++ S₁ ∧ SideBit T S₁ ∧
    (Xp = [] ∨ ∃ c ∈ (RankR.ctxR T).Root, FracPower c Xp) ∧
    L₀.length + Mm.length ≤ h₀ ∧
    (h₀ < h₁ → ∃ P u S, Turned T (RankR.tieCR T) X P u S ∧
      L₀.length + Mm.length ≤ P.length ∧ h₁ ≤ P.length ∧ (Xp = [] ∨ (h₁ = P.length ∧
        ∃ e, Xp = S71d.seg X h₁ e ∧ e ≤ P.length + u.length ∧ e ≤ X.length)))

def FreeCross (d K : ℕ) (Pos : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr mm N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m)
    (s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ : ℕ) (S₀ Xp S₁ U W : Wd m),
    FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ →
    Layout T X L₀ Mm (Cw T dec A'' E B'') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ →
    Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ W →
    Pos U.length (U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length)
      (min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length))
      (min (max s₁ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length))
      (min (max s₂ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length))
      (min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length)) → False

def FreeCrossL (d K : ℕ) : Prop :=
  FreeCross T dec d K fun x y t₀ t₁ t₂ _ => t₀ ≤ x ∧ x < t₁ ∧ t₁ < y ∧ y ≤ t₂

def FreeCrossR (d K : ℕ) : Prop :=
  FreeCross T dec d K fun x y _ t₁ t₂ t₃ => t₁ ≤ x ∧ x < t₂ ∧ t₂ < y ∧ y ≤ t₃

def FreeCrossB (d K : ℕ) : Prop :=
  FreeCross T dec d K fun x y t₀ t₁ t₂ t₃ => t₀ ≤ x ∧ x < t₁ ∧ t₂ < y ∧ y ≤ t₃

def LongWin (d : ℕ) (A B A'' E B'' V : Wd m) (N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m) : Prop :=
  Inst T (RankR.tieCR T) dec A B A'' E B'' ∧ NonRoot T V ∧ R78 (RankR.ctxR T) V ∧
    P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁ ∧
    X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) ∧ AnchorD T d A'' E B'' X L₀ Mm R₀ ∧
    (RankR.ctxR T).WordHyp (5 * τ + 3) X ∧
    Cw T dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X ∧
    LongIn T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁) (q0 T dec A'' E B'' L₁ + N * V.length)

def ReachL (C : Wd m) (q₀ e : ℕ) : Prop := ZoneSide T C q₀ e

def ReachR (C : Wd m) (q₁ e : ℕ) : Prop :=
  ZoneSide T (winv (RankR.ctxR T).inv C) (C.length - q₁) (C.length - e)

def LongKind (d Mb : ℕ) (Kind : Wd m → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (A B A'' E B'' V : Wd m) (N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m) (p M : ℕ) (u : Wd m),
    LongWin T dec d A B A'' E B'' V N L₁ R₁ X L₀ Mm R₀ → 1 ≤ M →
    Fam T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁) (q0 T dec A'' E B'' L₁ + N * V.length)
      V.length p M u →
    Kind (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁) (q0 T dec A'' E B'' L₁ + N * V.length)
      p (p + (M - 1) * V.length) (p + (M - 1) * V.length + u.length) (p + u.length) →
    M ≤ Mb

def ChainRunL (d Mc : ℕ) : Prop :=
  LongKind T dec d Mc fun C q₀ _ _ pl _ _ => ReachL T C q₀ pl

def ChainRunR (d Mc : ℕ) : Prop :=
  LongKind T dec d Mc fun C _ q₁ _ _ _ pe => ReachR T C q₁ pe

def StraddleRun (d Ms : ℕ) : Prop :=
  LongKind T dec d Ms fun C q₀ q₁ p pl e pe =>
    ReachL T C q₀ p ∧ ReachR T C q₁ e ∧ ¬ ReachL T C q₀ pl ∧ ¬ ReachR T C q₁ pe

def OneEndRunL (d Mo : ℕ) : Prop :=
  LongKind T dec d Mo fun C q₀ q₁ p pl e _ =>
    ReachL T C q₀ p ∧ ¬ ReachL T C q₀ pl ∧ ¬ ReachR T C q₁ e

def OneEndRunR (d Mo : ℕ) : Prop :=
  LongKind T dec d Mo fun C q₀ q₁ p _ e pe =>
    ReachR T C q₁ e ∧ ¬ ReachR T C q₁ pe ∧ ¬ ReachL T C q₀ p

def UnreachedRun (d Mb : ℕ) : Prop :=
  LongKind T dec d Mb fun C q₀ q₁ p _ e _ => ¬ ReachL T C q₀ p ∧ ¬ ReachR T C q₁ e

end Defs

end RunCls

end BurnsideOdd
