import BurnsideOdd.Prop719Act

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open Ind S71d

section Words

variable {α : Type*}

abbrev pw (Y : List α) (K : ℕ) : List α := (List.replicate K Y).flatten

theorem pw_succ (Y : List α) (K : ℕ) : pw Y (K + 1) = Y ++ pw Y K := by
  simp [pw, List.replicate_succ]

theorem pw_succ' (Y : List α) (K : ℕ) : pw Y (K + 1) = pw Y K ++ Y := by
  simp [pw, List.replicate_succ', List.flatten_append]

theorem pw_add (Y : List α) (j l : ℕ) : pw Y (j + l) = pw Y j ++ pw Y l := by
  show (List.replicate (j + l) Y).flatten = _
  rw [List.replicate_add, List.flatten_append]

theorem length_pw (Y : List α) (K : ℕ) : (pw Y K).length = K * Y.length :=
  length_flatten_replicate K Y

theorem pw_shift (P S : List α) (N : ℕ) : pw (P ++ S) (N + 1) = P ++ pw (S ++ P) N ++ S := by
  induction N with
  | zero => simp [pw]
  | succ N ih =>
    rw [pw_succ, ih, pw_succ]
    simp [List.append_assoc]

theorem pw_rotate (V : List α) (kr N : ℕ) :
    pw V (N + 1) = V.take (kr % V.length) ++ pw (V.rotate kr) N ++ V.drop (kr % V.length) := by
  have h := pw_shift (V.take (kr % V.length)) (V.drop (kr % V.length)) N
  rw [List.take_append_drop] at h
  rw [h, List.rotate_eq_drop_append_take_mod]

def Pat (Y w₀ : List α) (w : ℕ) : List α := pw Y w ++ w₀

theorem seg_eq {C U M W : List α} (h : C = U ++ M ++ W) :
    seg C U.length (U.length + M.length) = M := by
  subst h
  unfold seg
  rw [List.take_left' (by simp), List.drop_left' rfl]

theorem pat_in_seg {C U W Y w₀ X₁ : List α} {K : ℕ} (hC : C = U ++ pw Y K ++ W)
    (hY : Y = w₀ ++ X₁) {j w s s' : ℕ} (hjw : j + w < K)
    (hs : s ≤ U.length + j * Y.length)
    (hs' : U.length + j * Y.length + (w * Y.length + w₀.length) ≤ s') :
    Pat Y w₀ w <:+: seg C s s' := by
  obtain ⟨l, rfl⟩ : ∃ l, K = j + (w + (l + 1)) := ⟨K - j - w - 1, by omega⟩
  have hY' : ∀ Z : List α, Y ++ Z = w₀ ++ (X₁ ++ Z) := fun Z => by
    rw [hY, List.append_assoc]
  have e : C = (U ++ pw Y j) ++ Pat Y w₀ w ++ (X₁ ++ pw Y l ++ W) := by
    rw [hC, pw_add, pw_add, pw_succ]
    simp only [Pat, List.append_assoc, hY']
  have h := seg_eq e
  rw [← h]
  apply seg_sub
  · simp only [List.length_append, length_pw]; omega
  · simp only [List.length_append, length_pw, Pat]; omega

theorem pw_infix_of_le (a : List α) {τ mm : ℕ} (h : τ ≤ mm) (a₀ : List α) :
    pw a τ <:+: pw a mm ++ a₀ := by
  obtain ⟨l, rfl⟩ : ∃ l, mm = τ + l := ⟨mm - τ, by omega⟩
  rw [pw_add, List.append_assoc]
  exact (List.prefix_append _ _).isInfix

end Words

section Count

theorem count_core {st : ℕ → ℕ} {c ℓ : ℕ} (hper : ∀ j, st (j + 1) = st j + c) (hℓ : ℓ ≤ c)
    {J₀ J₁ wL f wR s₀ s₁ s₂ s₃ : ℕ}
    (hin : ∀ j, J₀ ≤ j → j < J₁ → s₀ ≤ st j ∧ st j + ℓ ≤ s₃)
    (h0 : ∀ j, j + wL < J₁ → s₀ ≤ st j → st (j + wL) + ℓ ≤ s₁ → False)
    (hF : ∀ j, j + f < J₁ → s₁ ≤ st j → st (j + f) + ℓ ≤ s₂ → False)
    (h1 : ∀ j, j + wR < J₁ → s₂ ≤ st j → st (j + wR) + ℓ ≤ s₃ → False) :
    J₁ ≤ J₀ + wL + f + wR + 2 := by
  by_contra hJ
  have a0 := (hin J₀ le_rfl (by omega)).1
  have b1 : s₁ < st (J₀ + wL) + ℓ := by
    by_contra h'
    exact h0 J₀ (by omega) a0 (by omega)
  have e1 := hper (J₀ + wL)
  have b2 : s₂ < st (J₀ + wL + 1 + f) + ℓ := by
    by_contra h'
    exact hF (J₀ + wL + 1) (by omega) (by omega) (by omega)
  have e2 := hper (J₀ + wL + 1 + f)
  have c3 := (hin (J₀ + wL + 1 + f + 1 + wR) (by omega) (by omega)).2
  exact h1 (J₀ + wL + 1 + f + 1) (by omega) (by omega) c3

end Count

section Concrete

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

noncomputable def cZ (A'' E B'' : Wd m) : Wd m :=
  (RankR.rankData T tieW dec).can (A'' ++ E ++ B'')

noncomputable def off (A'' E B'' : Wd m) : ℕ :=
  (P719.lcp (cZ T tieW dec A'' E B'') A'').length

def NonRoot (V : Wd m) : Prop :=
  Primitive V ∧ V ∈ T.toTower.Cycl k ∧
    (∀ j, 1 ≤ j → j ≤ k → (List.replicate n V).flatten ∉ T.Rel j) ∧
    (List.replicate n V).flatten ∉ RankR.relDef T

def LongIn (C : Wd m) (q₀ q₁ : ℕ) : Prop :=
  ∃ L u R a : Wd m, C = L ++ u ++ R ∧ (RankR.ctxR T).MaxOcc L u R ∧ a ∈ (RankR.ctxR T).Root ∧
    FracPower a u ∧ (5 * τ + 3) * a.length ≤ u.length ∧ q₀ < L.length ∧
    L.length + u.length < q₁

def Inst (A B A'' E B'' : Wd m) : Prop :=
  P719.Hyp719 T (RankR.rankData T tieW dec) A B A'' E B'' ∧
    P719a.Act T (RankR.rankData T tieW dec) A'' E B'' ∧
    (RankR.rankData T tieW dec).can (A'' ++ E ++ B'') ≠ A'' ++ E ++ B''

def R78Data (V a₀ a₁ X₁ : Wd m) (kr mm : ℕ) : Prop :=
  a₀ ++ a₁ ∈ (RankR.ctxR T).Root ∧ a₁ ≠ [] ∧ τ ≤ mm ∧
    V.rotate kr = pw (a₀ ++ a₁) mm ++ a₀ ++ X₁ ∧
    (X₁ = [] ∨ MaxIn (FracPower (a₀ ++ a₁)) X₁ (pw (a₀ ++ a₁) mm ++ a₀) X₁)

def Layout (C Y w₀ : Wd m) (p c N Bd : ℕ) : Prop :=
  ∃ s₀ s₁ s₂ s₃ J₀ J₁ wL f wR : ℕ, wL + f + wR ≤ Bd ∧ J₀ ≤ J₁ ∧ J₁ ≤ N - 1 ∧
    N - 1 ≤ J₁ - J₀ + 3 ∧
    (∀ j, J₀ ≤ j → j < J₁ → s₀ ≤ p + j * c ∧ p + j * c + w₀.length ≤ s₃) ∧
    ¬ Pat Y w₀ wL <:+: seg C s₀ s₁ ∧ ¬ Pat Y w₀ f <:+: seg C s₁ s₂ ∧
    ¬ Pat Y w₀ wR <:+: seg C s₂ s₃

theorem block_of_mid {A'' E B'' V L₁ R₁ : Wd m} {N : ℕ} (kr : ℕ) (hV : 0 < V.length)
    (hw : P719.mid (RankR.rankData T tieW dec) A'' E B'' = L₁ ++ pw V (N + 1) ++ R₁) :
    ∃ U W : Wd m, cZ T tieW dec A'' E B'' = U ++ pw (V.rotate kr) N ++ W ∧
      U.length = off T tieW dec A'' E B'' + L₁.length + kr % V.length := by
  have hd : kr % V.length < V.length := Nat.mod_lt _ hV
  have e := P719.decomp (cZ T tieW dec A'' E B'') A'' B''
  have hm : P719.dM (cZ T tieW dec A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T tieW dec) A'' E B'' := rfl
  rw [hm, hw, pw_rotate V kr N] at e
  refine ⟨P719.lcp (cZ T tieW dec A'' E B'') A'' ++ L₁ ++ V.take (kr % V.length),
    V.drop (kr % V.length) ++ R₁ ++ P719.dQ (cZ T tieW dec A'' E B'') A'' B'', ?_, ?_⟩
  · refine e.trans ?_
    simp only [List.append_assoc]
  · simp only [List.length_append, List.length_take, off]
    omega

end Concrete

end GapMid

end BurnsideOdd
