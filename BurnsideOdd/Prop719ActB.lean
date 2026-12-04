import BurnsideOdd.Prop719Act
import BurnsideOdd.IH13C
import BurnsideOdd.IH13Two

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719a

open Ind RankR S71d Final

variable {m n τ k : ℕ}

section Top

def Cor714LetterAt : {k : ℕ} → TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞) → Prop
  | 0, T => Cor714Letter T
  | _ + 1, _ => True

structure Remaining4 {k : ℕ} (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)) : Prop where
  prop719 : Prop719Act T (Final.DF T)
  ih11Two : k = 0 → IH11C T
  cor714Letter : Cor714LetterAt T

end Top

section Gaps

theorem canEqAt_ext (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) :
    P719.CanEqAt T (tieCR T) dec ((n : ℚ) - (9 * (τ : ℚ) + 5)) := fun _ hZ =>
  lemma622_ext T (tieCR T) dec (hyp_tieCR T hτ hn hodd hT) (l617_tieCR T (by omega) (by omega) hT)
    (tieCorrEx_tieCR_done T hτ (by omega) hodd hT (rank1Sides_of_eq T (by omega) (by omega)))
    (by omega) (by omega) hZ

theorem prop719Act_of_gaps4 (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k)
    (G : GapSeamAtAct T (tieCR T) (T.dec k) ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    (G2 : GapMidAct T (Final.DF T) (CyclFree T (Final.DF T))) : Prop719Act T (Final.DF T) := by
  have hκ : (n : ℚ) - (9 * (τ : ℚ) + 5) + 7 * (τ : ℚ) + 4 ≤ n := by
    have : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    linarith
  exact prop719Act_rankR T (tieCR T) (T.dec k) hτ (by omega)
    (gapClauseAct_of_seamAtAct T (tieCR T) (T.dec k) hτ (by omega) hκ
      (canEqAt_ext T (T.dec k) hτ hn hodd hT) G) G2

end Gaps

section Seam

theorem infix_append_cases {α : Type*} {x L M : List α} (h : x <:+: L ++ M) :
    x <:+: L ∨ x <:+: M ∨ ∃ xl xm, x = xl ++ xm ∧ xl <:+ L ∧ xm <+: M := by
  obtain ⟨s, t, hst⟩ := h
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', hL, hxt⟩ | ⟨c', -, hM⟩
  · rcases List.append_eq_append_iff.mp hxt with ⟨a'', ha', -⟩ | ⟨c', hx, hM⟩
    · exact Or.inl ⟨s, a'', by rw [hL, ha']; simp⟩
    · exact Or.inr (Or.inr ⟨a', c', hx, ⟨s, hL.symm⟩, ⟨t, hM.symm⟩⟩)
  · exact Or.inr (Or.inl ⟨c', t, by rw [hM]; simp⟩)

theorem suffix_append_cases {α : Type*} {y L M : List α} (h : y <:+ L ++ M) :
    y <:+ M ∨ ∃ yl, yl <:+ L ∧ y = yl ++ M := by
  obtain ⟨s, hs⟩ := h
  rcases List.append_eq_append_iff.mp hs with ⟨a', hL, hy⟩ | ⟨c', -, hM⟩
  · exact Or.inr ⟨a', ⟨s, hL.symm⟩, hy⟩
  · exact Or.inl ⟨c', hM.symm⟩

theorem frac_left {c u v : Wd m} (h : FracPower c (u ++ v)) : FracPower c u := by
  simpa using P719.frac_take h u.length

theorem frac_right {c u v : Wd m} (h : FracPower c (u ++ v)) : FracPower c v := by
  simpa using P719.frac_drop h u.length

theorem seam_through (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
    (dec : Wd m → Wd m → Dec10 m) (H : Sec6.Hyp (ctx6 T tieW)) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 14 ≤ n) {A B A'' E B'' : Wd m}
    (hH : P719.Hyp719 T (rankData T tieW dec) A B A'' E B'')
    (hZ : A'' ++ E ++ B'' ∉ S47.SCan (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5))) :
    ∃ c ∈ (ctxR T).Root, ∃ xa xb : Wd m, xa <:+ A'' ∧ xb <+: B'' ∧
      FracPower c (xa ++ E ++ xb) ∧
      ((n : ℚ) - (9 * (τ : ℚ) + 5)) * c.length < ((xa ++ E ++ xb).length : ℚ) ∧
      ((n : ℚ) / 2 - 13 * (τ : ℚ) - 6) * c.length < (xa.length : ℚ) ∧
      ((n : ℚ) / 2 - 13 * (τ : ℚ) - 6) * c.length < (xb.length : ℚ) := by
  obtain ⟨hA, hB, hpA, hsB, hE, hW⟩ := hH
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hlam := P719.Can_sub_lam_H T tieW dec H
  have bA := (hlam hA).2.infix hpA.isInfix
  have bB := (hlam hB).2.infix hsB.isInfix
  have sE : S47.Short (ctxR T) τ E := P719.short_of_freeMod T (by omega) (by omega) hE
  have hnb : ¬ S47.Bounded (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5)) (A'' ++ E ++ B'') :=
    fun hb => hZ ⟨by rw [ctxR_Can]; exact hW, hb⟩
  unfold S47.Bounded at hnb
  push Not at hnb
  obtain ⟨c, hc, x, hx, hf, hlt⟩ := hnb
  have c0' : (0 : ℚ) < (c.length : ℚ) := by exact_mod_cast S47.root_pos hC hc
  set L : ℚ := (c.length : ℚ) with hL
  have c0 : (0 : ℚ) < L := c0'
  have hnq : (36 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have hτq : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hτL : 0 ≤ (τ : ℚ) * L := mul_nonneg (by linarith) c0.le
  have hnL : 0 ≤ (n : ℚ) * L := mul_nonneg (by linarith) c0.le
  have gap : 0 ≤ ((n : ℚ) / 2 - 13 * (τ : ℚ) - 6) * L := mul_nonneg (by linarith) c0.le
  have LA : ∀ y, y <:+: A'' → FracPower c y → (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * τ + 1) * L :=
    fun y hy hfy => bA c hc y hy hfy
  have LB : ∀ y, y <:+: B'' → FracPower c y → (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * τ + 1) * L :=
    fun y hy hfy => bB c hc y hy hfy
  have LE : ∀ y, y <:+: E → FracPower c y → (y.length : ℚ) < τ * L := fun y hy hfy => by
    have := sE c hc y hy hfy
    rw [hL]
    exact_mod_cast this
  have hy0 : ∀ y : Wd m, (0 : ℚ) ≤ y.length := fun y => Nat.cast_nonneg _
  rcases infix_append_cases hx with h1 | h1 | ⟨y1, y2, rfl, hy1, hy2⟩
  · exfalso
    rcases infix_append_cases h1 with h2 | h2 | ⟨z1, z2, rfl, hz1, hz2⟩
    · have := LA x h2 hf; linarith
    · have := LE x h2 hf; linarith
    · have e1 := LA z1 hz1.isInfix (frac_left hf)
      have e2 := LE z2 hz2.isInfix (frac_right hf)
      rw [List.length_append] at hlt
      push_cast at hlt
      linarith
  · exfalso
    have := LB x h1 hf; linarith
  · rcases suffix_append_cases hy1 with h3 | ⟨xa, hxa, rfl⟩
    · exfalso
      have e1 := LE y1 h3.isInfix (frac_left hf)
      have e2 := LB y2 hy2.isInfix (frac_right hf)
      rw [List.length_append] at hlt
      push_cast at hlt
      linarith
    · have fE : FracPower c E := frac_right (frac_left hf)
      have e1 := LE E (List.infix_refl E) fE
      have e2 := LB y2 hy2.isInfix (frac_right hf)
      have e3 := LA xa hxa.isInfix (frac_left (frac_left hf))
      refine ⟨c, hc, xa, y2, hxa, hy2, hf, hlt, ?_, ?_⟩
      · rw [List.length_append, List.length_append] at hlt
        push_cast at hlt
        linarith
      · rw [List.length_append, List.length_append] at hlt
        push_cast at hlt
        linarith

def SeamProd (T : TowerFull m n τ 0 (k : ℕ∞)) (κ : ℚ) : Prop :=
  ∀ A B M : Wd m, A ∈ (DF T).Can → B ∈ (DF T).Can →
    (∃ c ∈ (ctxR T).Root, ∃ xa xb : Wd m, xa <:+ (T.dec k A B).A' ∧ xb <+: (T.dec k A B).B' ∧
      FracPower c (xa ++ (T.dec k A B).D₃ ++ xb) ∧
      κ * c.length < ((xa ++ (T.dec k A B).D₃ ++ xb).length : ℚ)) →
    (DF T).can (A ++ B) ≠ (T.dec k A B).A' ++ M ++ (T.dec k A B).B'

theorem gapSeamAtAct_of_prod (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k)
    (G : SeamProd T ((n : ℚ) - (9 * (τ : ℚ) + 5))) :
    GapSeamAtAct T (tieCR T) (T.dec k) ((n : ℚ) - (9 * (τ : ℚ) + 5)) := by
  intro A B A'' E B'' M hH hAct hZ hc
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨c, hc', xa, xb, hxa, hxb, hf, hlt, -, hlb⟩ :=
    seam_through T (tieCR T) (T.dec k) (hyp_tieCR T hτ hn hodd hT) hτ (by omega) hH hZ
  rcases hAct with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | ⟨rfl, -⟩
  · subst e1 e2 e3
    apply G A0 B0 M hA0 hB0 ⟨c, hc', xa, xb, hxa, hxb, hf, hlt⟩
    have i2 := comp_ih2 T (T.dec k) hτ (by omega)
    obtain ⟨-, -, -, -, ec⟩ := T.ih10 k le_rfl A0 B0 (i2 hA0) (i2 hB0)
    rw [comp_can_ext T (T.dec k) (A0 ++ B0), ec]
    exact hc
  · exfalso
    rw [List.prefix_nil.mp hxb, List.length_nil, Nat.cast_zero] at hlb
    have c0 : (0 : ℚ) < c.length := by exact_mod_cast S47.root_pos hC hc'
    have hnq : (38 * (τ : ℚ) + 18) ≤ n := by exact_mod_cast hn
    have : 0 ≤ ((n : ℚ) / 2 - 13 * (τ : ℚ) - 6) * c.length := mul_nonneg (by linarith) c0.le
    linarith

end Seam

end P719a

end BurnsideOdd
