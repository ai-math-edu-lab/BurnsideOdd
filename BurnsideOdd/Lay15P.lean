import BurnsideOdd.Lay15O

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx S71 S71b

section Lap

variable {α : Type*} {C : RankCtx α}

theorem rot_take {f y : List α} (hf : 0 < f.length) (h : FracPower f y) (hl : f.length ≤ y.length) :
    ∃ k, y.take f.length = f.rotate k := by
  obtain ⟨r, hr⟩ := h.letters
  refine ⟨r, ?_⟩
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i f.length with hi | hi
  · rw [List.getElem?_take_of_lt hi, hr i (by omega), List.getElem?_rotate hi]
    unfold pw
    rw [Nat.add_comm r i]
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
      List.getElem?_eq_none (by rw [List.length_rotate]; omega)]

theorem pow_prefix (hC : C.Axioms) {f y : List α} (hf : f ∈ C.Root) (h : FracPower f y)
    (hl : C.τ * f.length ≤ y.length) :
    ∃ d ∈ C.Root, d.length = f.length ∧ (List.replicate C.τ d).flatten <+: y := by
  have fpos : 0 < f.length := (hC.root_primitive f hf).length_pos
  rcases Nat.eq_zero_or_pos C.τ with h0 | hτ
  · exact ⟨f, hf, rfl, by rw [h0]; simp⟩
  have hfy : f.length ≤ y.length := by
    have := Nat.mul_le_mul_right f.length (show 1 ≤ C.τ from hτ); omega
  obtain ⟨k, hk⟩ := rot_take fpos h hfy
  refine ⟨f.rotate k, hC.root_rotate f hf k, List.length_rotate _ _, ?_⟩
  have hpre := prefix_take_pow fpos hfy h
  rw [hk] at hpre
  have hτy : C.τ ≤ y.length := by
    have := Nat.mul_le_mul_left C.τ (show 1 ≤ f.length from fpos); omega
  have hsub : (List.replicate C.τ (f.rotate k)).flatten <+:
      (List.replicate y.length (f.rotate k)).flatten := by
    rw [show y.length = C.τ + (y.length - C.τ) by omega, List.replicate_add, List.flatten_append]
    exact List.prefix_append _ _
  apply List.prefix_of_prefix_length_le hsub hpre
  rw [length_flatten_replicate, List.length_rotate]; exact hl

theorem two_pow (hC : C.Axioms) {f y : List α} (hf : f ∈ C.Root) (h : FracPower f y)
    (hl : 2 * (C.τ * f.length) ≤ y.length) :
    ∃ d₁ ∈ C.Root, ∃ d₂ ∈ C.Root,
      (List.replicate C.τ d₁).flatten ++ (List.replicate C.τ d₂).flatten <+: y := by
  obtain ⟨d₁, hd₁, ld₁, ⟨y', hy'⟩⟩ := pow_prefix hC hf h (by omega)
  have l1 : ((List.replicate C.τ d₁).flatten).length = C.τ * f.length := by
    rw [length_flatten_replicate, ld₁, Nat.mul_comm]
  have fy' : FracPower f y' := S71.fracPower_infix h ⟨(List.replicate C.τ d₁).flatten, [], by
    rw [← hy']; simp⟩
  have hl' : C.τ * f.length ≤ y'.length := by
    have := congrArg List.length hy'
    rw [List.length_append] at this; omega
  obtain ⟨d₂, hd₂, -, ⟨y'', hy''⟩⟩ := pow_prefix hC hf fy' hl'
  refine ⟨d₁, hd₁, d₂, hd₂, ⟨y'', ?_⟩⟩
  rw [← hy', ← hy'']; simp only [List.append_assoc]

def LapDense (C : RankCtx α) (X : List α) : Prop :=
  ∃ d₁ ∈ C.Root, ∃ d₂ ∈ C.Root, ∃ M : List α,
    (List.replicate C.τ d₁).flatten ++ M ++ (List.replicate C.τ d₂).flatten <:+: X

set_option maxHeartbeats 1600000 in
theorem lap_short_of_sparse (hC : C.Axioms) {X f p : List α} (hX : Primitive X)
    (hXR : X ∉ C.Root) (hsp : ¬ LapDense C X) (hf : f ∈ C.Root) (hpX : FracPower X p)
    (hpf : FracPower f p) : p.length < (3 * C.τ + 1) * f.length := by
  by_contra hlong
  push Not at hlong
  have hXl := hX.length_pos
  have fpos : 0 < f.length := (hC.root_primitive f hf).length_pos
  have hXlong : 3 * (C.τ * f.length) < X.length := by
    by_contra hshort
    push Not at hshort
    obtain ⟨k', hk'⟩ := common_frac_power hX (hC.root_primitive f hf) hpX hpf (by
      have : (3 * C.τ + 1) * f.length = 3 * (C.τ * f.length) + f.length := by ring
      omega)
    apply hXR
    rw [rotate_back hXl hk']
    exact hC.root_rotate f hf _
  obtain ⟨r, hr⟩ := hpX.letters
  set L := 3 * (C.τ * f.length) with hL
  have hLp : L ≤ p.length := by
    have : (3 * C.τ + 1) * f.length = 3 * (C.τ * f.length) + f.length := by ring
    omega
  set r0 := r % X.length with hr0
  have r0lt : r0 < X.length := Nat.mod_lt _ hXl
  have hrd := Nat.div_add_mod r X.length
  have readX : ∀ t, r0 + t < X.length → t < p.length → p[t]? = X[r0 + t]? := by
    intro t h1 h2
    rw [hr t h2]
    unfold pw
    congr 1
    rw [Nat.add_mod, ← hr0, Nat.mod_eq_of_lt (Nat.mod_lt t hXl |> fun _ => by omega : t < X.length),
      Nat.mod_eq_of_lt h1]
  have readX' : ∀ t, X.length ≤ r0 + t → r0 + t < 2 * X.length → t < p.length →
      p[t]? = X[r0 + t - X.length]? := by
    intro t h1 h1' h2
    rw [hr t h2]
    unfold pw
    congr 1
    have e : r + t = X.length * (r / X.length + 1) + (r0 + t - X.length) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have frac_p : ∀ {q : List α}, q <:+: p → FracPower f q := fun hq => S71.fracPower_infix hpf hq
  apply hsp
  by_cases nocross : L ≤ X.length - r0
  ·
    have hin : p.take L <:+: X := by
      apply infix_of_getElem (o := r0) (by rw [List.length_take]; omega)
      intro t ht
      rw [List.length_take] at ht
      rw [List.getElem?_take_of_lt (by omega), readX t (by omega) (by omega)]
    obtain ⟨d₁, hd₁, d₂, hd₂, hpre⟩ := two_pow hC hf (frac_p (List.take_prefix L p).isInfix)
      (by rw [List.length_take]; omega)
    exact ⟨d₁, hd₁, d₂, hd₂, [], by simpa only [List.append_nil] using hpre.isInfix.trans hin⟩
  set c := X.length - r0 with hc
  have cL : c < L := by omega
  set x := p.take c with hx
  set y := (p.drop c).take (L - c) with hy
  have lx : x.length = c := by rw [hx, List.length_take]; omega
  have ly : y.length = L - c := by rw [hy, List.length_take, List.length_drop]; omega
  have xsuf : x = X.drop r0 := by
    apply List.ext_getElem?
    intro t
    rcases Nat.lt_or_ge t c with ht | ht
    · rw [hx, List.getElem?_take_of_lt ht, readX t (by omega) (by omega), List.getElem?_drop]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_drop]; omega)]
  have ypre : y = X.take (L - c) := by
    apply List.ext_getElem?
    intro t
    rcases Nat.lt_or_ge t (L - c) with ht | ht
    · rw [hy, List.getElem?_take_of_lt ht, List.getElem?_drop,
        readX' (c + t) (by omega) (by omega) (by omega), List.getElem?_take_of_lt ht]
      congr 1; omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
  have fx : FracPower f x := frac_p (List.take_prefix _ _).isInfix
  have fy : FracPower f y := frac_p ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
  have xX : x <:+: X := by rw [xsuf]; exact (List.drop_suffix _ _).isInfix
  have yX : y <:+: X := by rw [ypre]; exact (List.take_prefix _ _).isInfix
  by_cases bx : 2 * (C.τ * f.length) ≤ x.length
  · obtain ⟨d₁, hd₁, d₂, hd₂, hpre⟩ := two_pow hC hf fx bx
    exact ⟨d₁, hd₁, d₂, hd₂, [], by simpa only [List.append_nil] using hpre.isInfix.trans xX⟩
  by_cases bY : 2 * (C.τ * f.length) ≤ y.length
  · obtain ⟨d₁, hd₁, d₂, hd₂, hpre⟩ := two_pow hC hf fy bY
    exact ⟨d₁, hd₁, d₂, hd₂, [], by simpa only [List.append_nil] using hpre.isInfix.trans yX⟩
  have L3 : L = 3 * (C.τ * f.length) := hL
  obtain ⟨d₁, hd₁, -, ⟨y₂, hy₂⟩⟩ := pow_prefix hC hf fy (by omega)
  obtain ⟨d₂, hd₂, -, ⟨x₂, hx₂⟩⟩ := pow_prefix hC hf fx (by omega)
  have eX : X = X.take (L - c) ++ (X.drop (L - c)).take (r0 - (L - c)) ++ X.drop r0 := by
    conv_lhs => rw [← List.take_append_drop (L - c) X]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop (r0 - (L - c)) (X.drop (L - c))]
    rw [List.drop_drop, show L - c + (r0 - (L - c)) = r0 by omega]
  obtain ⟨mid, hmid⟩ : ∃ mid, mid = (X.drop (L - c)).take (r0 - (L - c)) := ⟨_, rfl⟩
  rw [← hmid] at eX
  refine ⟨d₁, hd₁, d₂, hd₂, y₂ ++ mid, ⟨[], x₂, ?_⟩⟩
  conv_rhs => rw [eX]
  rw [← ypre, ← xsuf, ← hy₂, ← hx₂]
  simp only [List.nil_append, List.append_assoc]

theorem lap_short_46 (hC : C.Axioms) (h15 : C.τ = 15) {X f p : List α} (hX : Primitive X)
    (hXR : X ∉ C.Root) (hsp : ¬ LapDense C X) (hf : f ∈ C.Root) (hpX : FracPower X p)
    (hpf : FracPower f p) : p.length < 46 * f.length := by
  have := lap_short_of_sparse hC hX hXR hsp hf hpX hpf
  rw [h15] at this; exact this

end Lap

end BurnsideOdd.Lay15
