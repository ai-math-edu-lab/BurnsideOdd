import BurnsideOdd.Sp12CC

namespace BurnsideOdd.Sp12X

variable {α : Type*}

open RankCtx RankR S71 GapMid Sp12C

def Passes (C : RankCtx α) (U : List α) : Prop :=
  (∃ b ∈ C.Root, GapMid.pw b 12 <:+: U) ∧ ∀ c ∈ C.Root, ¬ FracPower c U

theorem passing_of_prefix {C : RankCtx α} (hC : C.Axioms) (hτ : C.τ = 12)
    {Y a : List α} (prim : Primitive Y) (ha : a ∈ C.Root)
    (pref : GapMid.pw a 13 <+: Y) : ∃ i, Passes C (Y.rotate i) := by
  classical
  have ap := (hC.root_primitive a ha).length_pos
  have yp := prim.length_pos
  obtain ⟨tail, ht⟩ := pref
  have len : 13 * a.length < Y.length := by
    have l := congrArg List.length ht
    simp only [List.length_append, length_flatten_replicate] at l
    by_contra! small
    have et : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [et, List.append_nil] at ht
    have := prim a 13 ht.symm
    omega
  have mismatch : ∃ j, BurnsideOdd.pw Y j ≠ BurnsideOdd.pw a j := by
    by_contra! same
    exact prim.minimal_period a.length ap (by omega) fun i => by
      rw [same, same i, pw_add_length]
  let h := Nat.find mismatch
  have bad : BurnsideOdd.pw Y h ≠ BurnsideOdd.pw a h := Nat.find_spec mismatch
  have before (i : ℕ) (hi : i < h) : BurnsideOdd.pw Y i = BurnsideOdd.pw a i :=
    not_not.mp (Nat.find_min mismatch hi)
  have lo : 13 * a.length ≤ h := by
    by_contra! early
    apply bad
    rw [pw_of_lt (by omega : h < Y.length), ← ht,
      List.getElem?_append_left (by simpa only [length_flatten_replicate] using early),
      S71.getElem?_pow early]
  let s := h - 13 * a.length
  let b := a.rotate s
  have endpt : s + 13 * a.length = h := by dsimp [s]; omega
  have bl : b.length = a.length := List.length_rotate _ _
  have hb := hC.root_rotate a ha s
  have get (i : ℕ) (hi : i < Y.length) :
      (Y.rotate s)[i]? = BurnsideOdd.pw Y (s+i) := by
    rw [← pw_of_lt (by simpa using hi : i < (Y.rotate s).length), pw_rotate yp]
  have power : GapMid.pw b 13 <:+: Y.rotate s := by
    apply S71b.infix_of_getElem (o := 0)
    · simp only [Nat.zero_add, length_flatten_replicate, List.length_rotate, bl]; omega
    · intro i hi
      rw [length_flatten_replicate, bl] at hi
      rw [Nat.zero_add, get i (by omega), before _ (by omega),
        S71.getElem?_pow (by rwa [bl]), pw_rotate ap]
  refine ⟨s, ⟨b, hb, ?_⟩, ?_⟩
  · exact (List.prefix_append (GapMid.pw b 12) b).isInfix.trans (by
      rw [← GapMid.pw_succ']; exact power)
  · intro c hc frac
    obtain ⟨j, hj⟩ := LeftEntry.root_of_pow_succ hC (by omega) hb hc frac (by rwa [hτ])
    have cl : c.length = a.length := by
      have eq := congrArg List.length hj
      simp only [List.length_rotate] at eq
      exact eq.symm
    have eq := frac.period (12*a.length) (by rw [List.length_rotate, cl]; omega)
    rw [cl, show 12*a.length + a.length = 13*a.length by omega,
      get _ (by omega), get _ len, endpt, before _ (by omega)] at eq
    apply bad
    rw [← eq, ← endpt, show s + 13*a.length = (s + 12*a.length) + a.length by omega,
      pw_add_length]

theorem thick_passing {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (hn : 449 ≤ n) {V a₀ a₁ G : Wd m} {kr mm : ℕ}
    (nr : NonRoot T V) (mark : R78Data T V a₀ a₁ G kr mm) (thick : 13 ≤ mm) :
    ∃ i, Passes (ctxR T) (V.rotate i) := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have pref : GapMid.pw (a₀ ++ a₁) 13 <+: V.rotate kr := by
    rw [mark.2.2.2.1, show mm = 13 + (mm-13) by omega, GapMid.pw_add]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  obtain ⟨j, hj⟩ := passing_of_prefix hC rfl (S71.primitive_rotate nr.1 kr) mark.1 pref
  exact ⟨kr+j, by rwa [List.rotate_rotate] at hj⟩

end BurnsideOdd.Sp12X
