import BurnsideOdd.Tau10.RowConstruction_suffix

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h

theorem type4_incompatible {dL dR l r k₁ : ℕ} (dr : 0 < dR)
    (overlap : min l r < 11 * min dL dR) (fw : min l r < dL + dR)
    (left : 10 * dL < l) (right : 20 * dR < r) (lk : l ≤ k₁)
    (endsInside : l < k₁ → 31 * dL ≤ l)
    (tailSide : k₁ < r → r - k₁ < 10 * dR) : False := by
  have ml := Nat.min_le_left dL dR
  have mr := Nat.min_le_right dL dR
  by_cases order : r ≤ l
  · rw [Nat.min_eq_right order] at overlap
    omega
  · rw [Nat.min_eq_left (by omega : l ≤ r)] at overlap fw
    by_cases inside : l < k₁
    · have := endsInside inside
      omega
    · have := tailSide (by omega)
      omega

theorem type4_at_cancel {α : Type*} {C : RankCtx α} (ax : C.Axioms) (tau : C.τ = 10)
    {a b K K₁ D₃ : List α} {x y : α} (different : x ≠ y)
    (ha : a ∈ C.Root) (hb : b ∈ C.Root) (spell : K = K₁ ++ D₃)
    (side : S47.Short C 10 D₃) {l r : ℕ}
    (lk : l ≤ K₁.length) (rk : r ≤ K.length)
    (fl : FracPower a ([x] ++ K.take l)) (fr : FracPower b ([y] ++ K.take r))
    (left : 10*a.length < l) (right : 20*b.length < r)
    (endsInside : l < K₁.length → 31*a.length ≤ l) : False := by
  let h := min l r
  have ll := congrArg List.length spell
  rw [List.length_append] at ll
  have hl : (K.take h).length = h := by rw [List.length_take]; dsimp [h]; omega
  have shrink {c : List α} {z : α} {i : ℕ}
      (f : FracPower c ([z] ++ K.take i)) (le : h ≤ i) : FracPower c ([z] ++ K.take h) :=
    S47.frac_sub f ((List.prefix_append_right_inj [z]).mpr (List.take_prefix_take_left le)).isInfix
  have f := shrink fl (Nat.min_le_left ..)
  have g := shrink fr (Nat.min_le_right ..)
  have af := S47.frac_sub f (List.suffix_append _ _).isInfix
  have bf := S47.frac_sub g (List.suffix_append _ _).isInfix
  have noeq (eq : a.length = b.length) : False := by
    have enough : a.length ≤ (K.take h).length := by rw [hl]; dsimp [h]; omega
    have s := TurnProp.period_suffix f g eq (ax.root_primitive a ha).length_pos enough le_rfl
    exact different (by simpa using s.eq_of_length rfl)
  apply type4_incompatible (ax.root_primitive b hb).length_pos (l := l) (r := r) (k₁ := K₁.length)
    (dL := a.length) (dR := b.length) _ _ left right lk endsInside
  · intro past
    have pf := S47.frac_sub fr (List.suffix_append _ _).isInfix
    rw [spell,List.take_append,List.take_of_length_le (by omega : K₁.length ≤ r)] at pf
    have small := side b hb _ (List.take_prefix (r-K₁.length) D₃).isInfix
      (S47.frac_sub pf (List.suffix_append _ _).isInfix)
    rw [List.length_take, Nat.min_eq_left (by omega : r-K₁.length ≤ D₃.length)] at small
    exact small
  · by_contra! bad
    by_cases order : a.length ≤ b.length
    · apply noeq (ax.root_length_eq ha hb af bf ?_).symm
      rw [tau, hl]; rwa [Nat.min_eq_left order] at bad
    · apply noeq (ax.root_length_eq hb ha bf af ?_)
      rw [tau, hl]; rwa [Nat.min_eq_right (by omega : b.length ≤ a.length)] at bad
  · by_contra! bad
    obtain ⟨i, eq⟩ := common_frac_power (ax.root_primitive a ha) (ax.root_primitive b hb)
      af bf (by rw [hl]; dsimp [h]; omega)
    apply noeq
    rw [eq, List.length_rotate]

end BurnsideOdd.TenRows.RowConstruction
