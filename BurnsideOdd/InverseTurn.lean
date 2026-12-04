import BurnsideOdd.Commute

namespace BurnsideOdd

variable {α : Type*}

theorem append_rotate_pow {c₀ t : List α} {M : ℕ} (hc₀ : 0 < c₀.length)
    (ht : t <+: (List.replicate M c₀).flatten) (n : ℕ) :
    t ++ (List.replicate n (c₀.rotate t.length)).flatten =
      (List.replicate n c₀).flatten ++ t := by
  have hl1 : (List.replicate n (c₀.rotate t.length)).flatten.length = n * c₀.length := by
    rw [length_flatten_replicate, List.length_rotate]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i (n * c₀.length + t.length) with hi | hi
  · rw [getElem?_pow_append_prefix n ht hi]
    rcases Nat.lt_or_ge i t.length with h | h
    · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h, pw_eq_of_prefix ht h]
    · have h2 : i - t.length < (List.replicate n (c₀.rotate t.length)).flatten.length := by
        rw [hl1]
        omega
      rw [List.getElem?_append_right h, List.getElem?_eq_getElem h2,
        ← getElem?_flatten_replicate n _ (List.getElem?_eq_getElem h2), pw_rotate hc₀,
        show t.length + (i - t.length) = i by omega]
  · have h1 : (t ++ (List.replicate n (c₀.rotate t.length)).flatten).length ≤ i := by
      rw [List.length_append, hl1]
      omega
    have h2 : ((List.replicate n c₀).flatten ++ t).length ≤ i := by
      rw [List.length_append, length_flatten_replicate]
      omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.cls_pow (hC : C.Axioms) (c : List α) (k : ℕ) :
    C.cls (List.replicate k c).flatten = C.cls c ^ k := by
  induction k with
  | zero =>
    have e : (List.replicate 0 c).flatten = [] := rfl
    rw [e, hC.cls_nil, pow_zero]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, hC.cls_append, ih, pow_succ']

theorem Axioms.inverse_turn (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hv : C.IsCompl a u v) (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    {P x y S t ŵ : List α} {N : ℕ}
    (hPx : L' ++ D₃ = P ++ x) (hyS : E₃ ++ R' = y ++ S)
    (ht : t ++ x = (List.replicate N (winv C.inv a)).flatten ++ D₂)
    (hŵ : C.IsCompl ((winv C.inv a).rotate t.length) (x ++ v' ++ y) ŵ) :
    C.can (P ++ ŵ ++ S) = L ++ u ++ R := by
  have hc₀l := (hC.root_primitive _ (hC.root_inv a ha)).length_pos
  have hpow : (List.replicate N (winv C.inv a)).flatten ++ D₂ <+:
      (List.replicate (N + C.n) (winv C.inv a)).flatten := by
    refine ⟨v' ++ E₁ ++ winv C.inv u, ?_⟩
    rw [flatten_replicate_add, ← hv.append_winv, T.hv]
    simp
  have htx : t <+: (List.replicate N (winv C.inv a)).flatten ++ D₂ := ⟨x, ht⟩
  have htp : t <+: (List.replicate (N + C.n) (winv C.inv a)).flatten := htx.trans hpow
  have hword := append_rotate_pow hc₀l htp C.n
  have F1 := congrArg C.cls hPx
  have F2 := congrArg C.cls hyS
  have F3 := congrArg C.cls T.hL
  have F3' := congrArg C.cls T.hR
  have F4 := hC.tri_cls _ _ _ T.triD
  have F4' := hC.tri_cls _ _ _ T.triE
  have F5 := congrArg C.cls T.hv
  have F5' := hC.cls_compl hv
  have F6 := congrArg C.cls ht
  have F7 := congrArg C.cls hword
  have F8 : C.cls (winv C.inv a) ^ C.n = (C.cls (List.replicate C.n a).flatten)⁻¹ := by
    rw [← hC.cls_pow, ← winv_pow, hC.cls_winv]
  have FBase := hC.cls_compl hŵ
  simp only [hC.cls_append, hC.cls_pow] at F1 F2 F3 F3' F5 F6 F7 FBase
  have hp : C.cls P = C.cls L' * C.cls D₃ * (C.cls x)⁻¹ := eq_mul_inv_of_mul_eq F1.symm
  have hS : C.cls S = (C.cls y)⁻¹ * (C.cls E₃ * C.cls R') := eq_inv_mul_of_mul_eq F2.symm
  have hX : C.cls x = (C.cls t)⁻¹ * (C.cls (winv C.inv a) ^ N * C.cls D₂) :=
    eq_inv_mul_of_mul_eq F6
  have hq : C.cls ((winv C.inv a).rotate t.length) ^ C.n =
      (C.cls t)⁻¹ * (C.cls (winv C.inv a) ^ C.n * C.cls t) := eq_inv_mul_of_mul_eq F7
  have hU : C.cls u =
      (C.cls (winv C.inv a) ^ C.n)⁻¹ * (C.cls D₂ * C.cls v' * C.cls E₁) := by
    rw [← F5, F5', F8]
    group
  rw [← hC.can_of_mem _ hA]
  apply hC.can_eq_of_cls
  simp only [hC.cls_append]
  rw [FBase, hS, hp, hq, hX, F3, F3', hU, ← F4, ← F4']
  group

end RankCtx

end BurnsideOdd
