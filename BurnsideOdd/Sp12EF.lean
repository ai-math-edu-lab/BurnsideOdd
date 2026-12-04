import BurnsideOdd.Sp12ED
import BurnsideOdd.Sp12EE
import BurnsideOdd.Sp12DE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12E

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D S47h

section Shapes

variable {α : Type*}

def Slots (C : RankCtx α) (M W₁ W₂ W₃ W₄ : List α) : Prop :=
  M = W₁ ++ W₂ ++ W₃ ++ W₄ ∧ P719a.SideBitC C W₁ ∧ P719a.SideBitC C W₃ ∧
  (∃ b ∈ C.Root, FracPower b W₂) ∧ (∃ b ∈ C.Root, FracPower b W₄)

def ShapeA (C : RankCtx α) (P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : List α) : Prop :=
  (L₀ = P ∧ M = v ∧ R₀ = S ∧ (C.n + C.τ) * a.length ≤ w.length ∧ ComplHigh C a w v ∧
    W₁ = [] ∧ W₂ = v ∧ W₃ = [] ∧ W₄ = []) ∨
  (∃ D₁ D₂ E₁ E₂, C.Type2 P S v L₀ D₁ D₂ W₁ W₂ E₁ E₂ W₃ R₀ ∧ M = W₁ ++ W₂ ++ W₃ ∧ W₄ = []) ∨
  (∃ p, P = L₀ ++ p ∧ M = W₁ ++ W₃ ++ W₄ ∧ W₂ = [] ∧ R₀ = S ∧ W₄ ≠ [] ∧ W₄ <:+ w ∧
    FracPower a W₄ ∧ w.length < (C.n + C.τ) * a.length ∧ PieceT C a w S L₀ W₁ W₃ (W₄ ++ R₀) p)

def ShapeB3 (C : RankCtx α) (P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : List α) : Prop :=
  ∃ p D₂ D₃ t E₁ E₂, P = L₀ ++ p ∧ M = W₁ ++ W₃ ∧ W₂ = [] ∧ W₄ = [] ∧ R₀ <:+ S ∧
    w.length < (C.n + C.τ) * a.length ∧ C.Tri p D₂ D₃ ∧ D₃ = W₁ ++ t ∧ W₁ ≠ [] ∧ C.Tri E₁ E₂ W₃

def ShapeB4 (C : RankCtx α) (P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : List α) : Prop :=
  ∃ p e' D₁ D₂ D₃ E₁ E₂, P = L₀ ++ p ∧ M = W₃ ∧ W₁ = [] ∧ W₂ = [] ∧ W₄ = [] ∧ R₀ <:+ S ∧
    w.length < (C.n + C.τ) * a.length ∧ C.Tri D₁ D₂ D₃ ∧ C.Tri E₁ E₂ W₃ ∧ p = e' ++ D₁ ∧
    e' <+: E₁

def ShapeC (C : RankCtx α) (P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : List α) : Prop :=
  ∃ p e' D₁ D₂ D₃ E₁ E₂ K s, P = L₀ ++ p ∧ M = W₃ ∧ W₁ = [] ∧ W₂ = [] ∧ W₄ = [] ∧ R₀ <:+ S ∧
    w.length < (C.n + C.τ) * a.length ∧ C.Tri D₁ D₂ D₃ ∧ C.Tri E₁ E₂ W₃ ∧ p = e' ++ D₁ ∧
    e' ++ D₃ = E₁ ++ K ∧ s <:+ w ∧ s ++ S = winv C.inv K ++ E₂ ++ R₀ ∧
    s.length + C.n * a.length < w.length + C.τ * a.length ∧
    ∀ (U W : List α) (c : α), L₀ ++ E₁ = U ++ [c] → E₂ ++ R₀ = C.inv c :: W → False

theorem shapeA_slots {C : RankCtx α} {P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : List α}
    (h : ShapeA C P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) : W₄ = [] ∨ W₂ = [] := by
  rcases h with ⟨-, -, -, -, -, -, -, -, h⟩ | ⟨-, -, -, -, -, -, h⟩ | ⟨-, -, -, h, -⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

end Shapes

section Win

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

noncomputable def cw (A'' E B'' V L : Wd m) (x : ℕ) : ℕ :=
  clamp (q0 T dec A'' E B'' L) (q0 T dec A'' E B'' L + τ * V.length) x

def mPos (s₀ pp qq : ℕ) (S₀ : Wd m) (x : ℕ) : ℕ := s₀ + S₀.length + (max pp (min x qq) - pp)

noncomputable def armL (A'' E B'' V a₀ a₁ L L₀ : Wd m) (kr mm s₀ pp qq : ℕ) (S₀ : Wd m) : ℕ :=
  coresIn T dec A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length)
    (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)))

noncomputable def armR (A'' E B'' V a₀ a₁ L L₀ M : Wd m) (kr mm s₀ pp qq : ℕ) (S₀ : Wd m) : ℕ :=
  coresIn T dec A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp))
    (s₀ + S₀.length + (qq - pp))

def AnchL (A'' E B'' L : Wd m) (s₀ : ℕ) (S₀ : Wd m) : Prop :=
  q0 T dec A'' E B'' L ≤ s₀ + S₀.length

def AnchR (A'' E B'' V L : Wd m) (s₀ pp qq : ℕ) (S₀ : Wd m) : Prop :=
  s₀ + S₀.length + (qq - pp) ≤ q0 T dec A'' E B'' L + τ * V.length

def ArmsVis (A'' E B'' V L L₀ M : Wd m) (s₀ pp qq : ℕ) (S₀ : Wd m) : Prop :=
  cw T dec A'' E B'' V L (s₀ + S₀.length) <
      cw T dec A'' E B'' V L (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) ∧
    cw T dec A'' E B'' V L (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp)) <
      cw T dec A'' E B'' V L (s₀ + S₀.length + (qq - pp))

def MidFull (A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ : Wd m) (s₀ pp qq : ℕ) (S₀ : Wd m) : Prop :=
  cw T dec A'' E B'' V L (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) <
      cw T dec A'' E B'' V L (mPos s₀ pp qq S₀ (L₀.length + W₁.length)) ∧
    cw T dec A'' E B'' V L (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length)) <
      cw T dec A'' E B'' V L (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length)) ∧
    (cw T dec A'' E B'' V L (mPos s₀ pp qq S₀ (L₀.length + W₁.length)) <
        cw T dec A'' E B'' V L (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length)) ∨
      cw T dec A'' E B'' V L (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length)) <
        cw T dec A'' E B'' V L (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp)))

def PrepSlot (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ) (X L₀ M R₀ : Wd m)
    (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  ProdWinE T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧ Tight T V ∧
  Prep T A'' E B'' ∧
  (∃ A₀ B₀ x t y u Y Q : Wd m, SeamEW T A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q) ∧
  Slots (ctxR T) M W₁ W₂ W₃ W₄

def Shape (P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  ShapeA (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨ ShapeB3 (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
    ShapeB4 (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨ ShapeC (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄

end Win

section Caps

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem anchored_capsP (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R X L₀ M R₀ S₀ S₁ : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    (pw : ProdWin T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁)
    (ht : Tight T V) :
    (AnchL T (T.dec k) A'' E B'' L s₀ S₀ →
      armL T (T.dec k) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ ≤ 3) ∧
    (AnchR T (T.dec k) A'' E B'' V L s₀ pp qq S₀ →
      armR T (T.dec k) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 3) := by
  obtain ⟨pre, prod, npref, win, sx⟩ := pw
  obtain ⟨fw,stE,rightS,leftFl,rightBound,rightFrac,leftFrac,-⟩ := win
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨inst,nr,data,word,-,-,can,noLong⟩ := id fw
  have same := tight_mm T ht data
  subst mm
  have hVl : 0 < V.length := nr.1.length_pos
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := data.2.2.2.1
  have wle : (w0 a₀ a₁ τ).length ≤ V.length := by
    have h := congrArg List.length eqY
    rw [yl, List.length_append] at h
    omega
  have word' : P719.mid (rankData T (tieCR T) (T.dec k)) A'' E B'' =
      L ++ GapMid.pw V (τ-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := CoreWide.block_of_midWide T (T.dec k) kr hVl word'
  have op : U.length = q0 T (T.dec k) A'' E B'' L + kr % V.length := offset
  have rm := Nat.mod_lt kr hVl
  have spellAt : ∀ j K, j + K + 1 ≤ τ - 1 →
      S71d.seg (Cw T (T.dec k) A'' E B'') (U.length + j * V.length)
        (U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length) =
          Pat (V.rotate kr) (w0 a₀ a₁ τ) K := by
    intro j K h
    obtain ⟨S, hS, hl⟩ := CoreWide.core_word frame eqY h
    have e := GapMid.seg_eq hS
    rwa [hl, yl] at e
  have lp : (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length = 3 * V.length + (w0 a₀ a₁ τ).length := by
    rw [length_pat, yl]
  have hz : ∀ j, (fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length) (j+1) =
      (fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length) j + V.length :=
    fun j => by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have zin : ∀ j, j ≤ τ - 2 → q0 T (T.dec k) A'' E B'' L ≤ U.length + j * V.length ∧
      U.length + j * V.length + (w0 a₀ a₁ τ).length ≤ q0 T (T.dec k) A'' E B'' L + τ * V.length := by
    intro j hj
    have := Nat.mul_le_mul_right V.length hj
    have hsplit : (τ - 2) * V.length + 2 * V.length = τ * V.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have e3 : ∀ j, (j + 3) * V.length = j * V.length + 3 * V.length := fun j => Nat.add_mul _ _ _
  refine ⟨fun anch => ?_, fun anch => ?_⟩
  · unfold armL coresIn
    apply inside_card_le (K := 3) hz
    intro j hj h1 h2
    have zi := zin j (by omega)
    have zi3 := zin (j+3) hj
    have := e3 j
    have u1 : s₀ + S₀.length ≤ U.length + j * V.length := by
      simp only [clamp] at h1; omega
    have u2 : U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤
        s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)) := by
      simp only [clamp] at h2; omega
    exact CoreWide.left_at T (T.dec k) hT hodd (by omega) hn (d := 11*τ+5) (by omega) ht fw stE
      (s₁ := s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) rfl (spellAt j 3 (by omega))
      anch (by omega) (by omega) (by omega)
  · unfold armR coresIn
    apply inside_card_le (K := 3) hz
    intro j hj h1 h2
    have zi := zin j (by omega)
    have zi3 := zin (j+3) hj
    have := e3 j
    have c1 : pp ≤ WinLow.cut1 L₀ pp qq := by unfold WinLow.cut1; exact le_max_left _ _
    have c2 : WinLow.cut1 L₀ pp qq ≤ WinLow.cut2 L₀ M pp qq := by
      unfold WinLow.cut2; exact le_max_left _ _
    have u1 : s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp) ≤ U.length + j * V.length := by
      simp only [clamp] at h1; omega
    have u2 : U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤
        s₀ + S₀.length + (qq - pp) := by
      simp only [clamp] at h2; omega
    exact CoreWide.right_at T (T.dec k) hT hodd (by omega) hn (d := 11*τ+5) (by omega) ht fw stE
      rightS (s₁ := s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)))
      (s₂ := s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)) +
        (WinLow.cut2 L₀ M pp qq - WinLow.cut1 L₀ pp qq)) rfl rfl (spellAt j 3 (by omega))
      (by omega) (by omega) (by omega) anch

end Caps

def PrepAnchorTwo (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length) →
    (AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
      armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ ≤ 2) ∧
    (AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
      armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 2)

def PrepClipFour (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    (¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length →
      armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ ≤ 5 ∧
      (armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = 5 →
        LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm)) ∧
    (¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
      q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ →
      armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 5 ∧
      (armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 5 →
        RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr))

def PrepJoint (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    ShapeC (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length) →
    ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
    ¬ (((AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ ∧
          2 ≤ armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀) ∨
        (¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ ∧
          (5 ≤ armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ ∨
            (4 ≤ armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ ∧
              ¬ LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm)))) ∧
      ((AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ ∧
          2 ≤ armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀) ∨
        (¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ ∧
          (5 ≤ armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ∨
            (4 ≤ armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ∧
              ¬ RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr)))))

def PrepNoFlank (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    ¬ q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ →
    ¬ s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length →
    (¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
      armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ ≤ 5) ∧
    (¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
      armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 5) ∧
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ → ∀ base : ℕ,
      ((ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧ base = 2) ∨
        (ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧ base = 4) ∨
        ((ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
          ShapeC (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) ∧ base = 5)) →
      (AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
          armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ base) ∧
      ((AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ ↔
          ¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀) →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
          armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ base + 2) ∧
      (¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        ¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
            armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ base + 4 ∧
          (armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
              armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = base + 4 →
            LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm ∧
              RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr)))

end BurnsideOdd.Sp12E
