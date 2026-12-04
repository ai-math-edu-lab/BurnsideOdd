import BurnsideOdd.Section72l
import BurnsideOdd.Cut34
import BurnsideOdd.Section71k
import BurnsideOdd.Assembly

namespace BurnsideOdd

namespace Final

open Ind RankR

variable {m n τ k : ℕ}

section L622

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

theorem prop520_wh (hτ : 4 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    (tie_corr : TieCorrEx T tieW) {A B : Wd m} {q : ℚ}
    (hA : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (7 * (τ : ℚ) + 4)))
    (hB : B ∈ S47.SCan (ctxR T) ((n : ℚ) - (7 * (τ : ℚ) + 4)))
    (ht : turnR (ctxR T) A B q) (hq : (τ : ℚ) + 1 ≤ q) : canRw T tieW A = canRw T tieW B := by
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have HA := wordHyp_of_bounded T (by omega) (by linarith) hA
  have HB := wordHyp_of_bounded T (by omega) (by linarith) hB
  obtain ⟨L, u, R, a, v, t, -, rfl⟩ := ht
  have hal : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos hC t.root
  have hv : (ctxR T).IsCompl a u v := by
    rcases t.compl with h | h
    · exact h
    · exfalso
      have hb := hA.2 a t.root u ⟨L, R, t.hA.symm⟩ h.fracPower
      have hl : u.length = n * a.length + v.length := h.length
      have hl' : (u.length : ℚ) = n * a.length + v.length := by exact_mod_cast hl
      have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
      have v0 : (0 : ℚ) ≤ v.length := Nat.cast_nonneg _
      nlinarith
  have hl : (τ + 1) * a.length ≤ u.length := by
    rw [le_div_iff₀ hal] at hq
    exact_mod_cast hq
  have hst : (ctxR T).TurnStep A _ := ⟨L, u, R, a, v, t.hA, t.max, t.root, hv, hl, t.hB⟩
  obtain ⟨h1, h2, h3⟩ := thr_ok hτ (by omega : 32 * τ + 14 ≤ n)
  obtain ⟨u', e, Down, Up, corr, htie⟩ := tie_corr A _ HA HB hst
  exact RankCtx.prop_5_20_word hC HA HB h1 h2 h3 corr htie

theorem lemma622_ext (H : Sec6.Hyp (ctx6 T tieW)) (L6 : Sec6.Lemma617Input (ctx6 T tieW))
    (tie_corr : TieCorrEx T tieW) (hτ : 4 ≤ τ) (hn : 34 * τ + 14 ≤ n) {A : Wd m}
    (hA : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5))) :
    (rankData T tieW dec).can A = canRw T tieW A := by
  have hnq : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have hτq : (4 : ℚ) ≤ τ := by exact_mod_cast hτ
  rw [can_eq_canFull T tieW dec H]
  obtain ⟨A', hA', hp⟩ := H.lem471 ((n : ℚ) - (9 * (τ : ℚ) + 5)) (ctx6 T tieW).lam A
    H.cst.lam_lo (by show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 ≤ _; linarith)
    (by show _ ≤ (n : ℚ) - 7 * (τ : ℚ) - 3; linarith) hA
  rw [H.canFull_eq L6 hA' (H.path_eqvN hp)]
  show canRw T tieW A' = canRw T tieW A
  have e : (n : ℚ) - (9 * (τ : ℚ) + 5) + (ctx6 T tieW).eps = (n : ℚ) - (7 * (τ : ℚ) + 4) := by
    show (n : ℚ) - (9 * (τ : ℚ) + 5) + (2 * (τ : ℚ) + 1) = _
    ring
  rw [e] at hp
  have key : ∀ X Y, (ctx6 T tieW).Path (fun q => (ctx6 T tieW).lam - (ctx6 T tieW).eps < q)
      (S47.SCan (ctxR T) ((n : ℚ) - (7 * (τ : ℚ) + 4))) X Y → canRw T tieW X = canRw T tieW Y := by
    intro X Y h
    induction h with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨hX, hY, q, hq, ht⟩ := hst
      refine ih.trans (prop520_wh T tieW hτ hn tie_corr hX hY ht ?_)
      have : (ctx6 T tieW).lam - (ctx6 T tieW).eps = (n : ℚ) / 2 + τ := by
        show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 - (2 * (τ : ℚ) + 1) = _
        ring
      rw [this] at hq
      linarith
  exact (key A A' hp).symm

theorem lemma622_at (H : Sec6.Hyp (ctx6 T tieW)) (L6 : Sec6.Lemma617Input (ctx6 T tieW))
    (tie_corr : TieCorrEx T tieW) (hτ : 4 ≤ τ) (hn : 34 * τ + 14 ≤ n) {A : Wd m}
    (hA : A ∈ S72c.SCanAt (setData T (rankData T tieW dec)).toTower (n - (9 * τ + 5)) k) :
    (setData T (rankData T tieW dec)).can (k + 1) A = canRw T tieW A := by
  have h := scanAt_sub T tieW dec hA
  have e : (((n - (9 * τ + 5) : ℕ)) : ℚ) = (n : ℚ) - (9 * (τ : ℚ) + 5) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [e] at h
  rw [show (setData T (rankData T tieW dec)).can (k + 1) = (rankData T tieW dec).can from
    setData_can_succ T _]
  exact lemma622_ext T tieW dec H L6 tie_corr hτ hn h

end L622

end Final

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

structure Long725P (T : Tower m n τ δ R) (i t : ℕ) (A : Wd m) (k : ℕ) (a u Rw : Wd m) :
    Prop where
  root : a ∈ Rt T (i + 1)
  frac : FracPower a u
  long : t * a.length < u.length
  maxl : ∀ (K : ℕ) (a' u' : Wd m), a' ∈ Rt T (i + 1) → FracPower a' u' →
    u' <:+: (List.replicate K A).flatten → t * a'.length < u'.length →
    u'.length ≤ u.length
  occ : ∃ K : ℕ, u <:+: (List.replicate K A).flatten
  shape : A.rotate k = u ++ Rw ∨ (Rw = [] ∧ A.length < u.length ∧ A.rotate k <+: u)

def LongLenP (T : Tower m n τ δ R) (i t : ℕ) (A : Wd m) (ℓ : ℕ) : Prop :=
  ∃ (K : ℕ) (a u : Wd m), a ∈ Rt T (i + 1) ∧ FracPower a u ∧
    u <:+: (List.replicate K A).flatten ∧ t * a.length < u.length ∧ u.length = ℓ

theorem exists_longP (T : Tower m n τ δ R) {i t : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {A : Wd m} (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (hμ : 2 ≤ t)
    (h : ¬ ∀ K, 1 ≤ K → Bounded T (i + 1) t (List.replicate K A).flatten) :
    ∃ (k : ℕ) (a u Rw : Wd m), Long725P T i t A k a u Rw := by
  classical
  have hAne : A ≠ [] := ne_nil_of_pow_not_mem hAn
  have hApos : 0 < A.length := List.length_pos_iff.mpr hAne
  have hbound : ∀ ℓ, LongLenP T i t A ℓ → ℓ ≤ 2 * A.length := by
    rintro ℓ ⟨K, a, u, ha, hu, hin, hl, rfl⟩
    have h1 := long_lt T hC hAn ha hu hin
    have h2 : 2 * a.length ≤ t * a.length := Nat.mul_le_mul_right _ hμ
    omega
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀, LongLenP T i t A ℓ₀ := by
    push Not at h
    obtain ⟨K, -, hK⟩ := h
    unfold S72c.Bounded at hK
    push Not at hK
    obtain ⟨a, u, ha, hu, hin, hl⟩ := hK
    exact ⟨u.length, K, a, u, ha, hu, hin, hl, rfl⟩
  have hspec := Nat.findGreatest_spec (hbound ℓ₀ hℓ₀) hℓ₀
  obtain ⟨K, a, u, ha, hu, hin, hl, hlen⟩ := hspec
  have hmax : ∀ (K' : ℕ) (a' u' : Wd m), a' ∈ Rt T (i + 1) → FracPower a' u' →
      u' <:+: (List.replicate K' A).flatten → t * a'.length < u'.length →
      u'.length ≤ u.length := by
    intro K' a' u' ha' hu' hin' hl'
    have hL : LongLenP T i t A u'.length := ⟨K', a', u', ha', hu', hin', hl', rfl⟩
    rw [hlen]
    exact Nat.le_findGreatest (hbound _ hL) hL
  obtain ⟨ρ, hρ⟩ := FracPower.letters (a := A) (u := u) ⟨K, hin⟩
  have hpre : u <+: (List.replicate u.length (A.rotate ρ)).flatten :=
    prefix_pow_of_letters (by rw [List.length_rotate]; exact hApos)
      (fun j hj => by rw [hρ j hj, pw_rotate hApos])
  have hupos : 0 < u.length := by omega
  have hpre2 : A.rotate ρ <+: (List.replicate u.length (A.rotate ρ)).flatten := by
    have h1 := TowerFull.pow_prefix_le (a := A.rotate ρ) (show 1 ≤ u.length by omega)
    rwa [S41.pow_one] at h1
  rcases Nat.lt_or_ge A.length u.length with hlt | hge
  · refine ⟨ρ, a, u, [], ⟨ha, hu, hl, hmax, ⟨K, hin⟩, Or.inr ⟨rfl, hlt, ?_⟩⟩⟩
    exact List.prefix_of_prefix_length_le hpre2 hpre (by rw [List.length_rotate]; omega)
  · obtain ⟨Rw, hRw⟩ := List.prefix_of_prefix_length_le hpre hpre2
      (by rw [List.length_rotate]; exact hge)
    exact ⟨ρ, a, u, Rw, ⟨ha, hu, hl, hmax, ⟨K, hin⟩, Or.inl hRw.symm⟩⟩

theorem toLong725 {T : Tower m n τ δ R} {i t : ℕ} {A : Wd m} {k : ℕ} {a u Rw : Wd m}
    (L : Long725P T i t A k a u Rw) (ht : t ≤ mu n τ - τ)
    (hl : (mu n τ - τ) * a.length < u.length) : Long725 T i A k a u Rw :=
  ⟨L.root, L.frac, hl, fun K a' u' ha hf hin hl' =>
    L.maxl K a' u' ha hf hin (lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) hl'), L.occ, L.shape⟩

theorem maxR_of_longP (T : Tower m n τ δ R) {i t : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {A : Wd m} {k : ℕ} {a u Rw : Wd m} (L : Long725P T i t A k a u Rw)
    (hsh : A.rotate k = u ++ Rw) (hμ : τ + 1 ≤ t) :
    ∀ x : Wd m, x <+: Rw → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (u ++ x) := by
  rintro x ⟨t', ht⟩ hx ⟨c, hc, hf⟩
  have hl : (τ + 1) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ hμ) L.long.le
  have hca : c.length = a.length :=
    hC.root_length_eq L.root hc L.frac (S47.frac_sub hf ⟨[], x, by simp⟩) hl
  have hin : u ++ x <:+: (List.replicate 2 A).flatten := by
    rw [S41.pow_two]
    refine List.IsInfix.trans ?_ (rotate_infix_sq A k)
    rw [hsh]
    exact ⟨[], t', by rw [← ht]; simp⟩
  have h1 := L.maxl 2 c (u ++ x) hc hf hin (by
    rw [hca, List.length_append]; have := L.long; omega)
  rw [List.length_append] at h1
  exact hx (List.eq_nil_of_length_eq_zero (by omega))

theorem maxL_of_longP (T : Tower m n τ δ R) {i t : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {A : Wd m} {k : ℕ} {a u Rw : Wd m} (L : Long725P T i t A k a u Rw)
    (hsh : A.rotate k = u ++ Rw) (hμ : τ + 1 ≤ t) :
    ∀ x : Wd m, x <:+ Rw → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (x ++ u) := by
  rintro x ⟨t', ht⟩ hx ⟨c, hc, hf⟩
  have hl : (τ + 1) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ hμ) L.long.le
  have hca : c.length = a.length :=
    hC.root_length_eq L.root hc L.frac (S47.frac_sub hf ⟨x, [], by simp⟩) hl
  have hin : x ++ u <:+: (List.replicate 3 A).flatten := by
    refine List.IsInfix.trans ?_ (rot_pow_infix A k 2)
    rw [S41.pow_two, hsh]
    exact ⟨u ++ t', Rw, by rw [← ht]; simp [List.append_assoc]⟩
  have h1 := L.maxl 3 c (x ++ u) hc hf hin (by
    rw [hca, List.length_append]; have := L.long; omega)
  rw [List.length_append] at h1
  exact hx (List.eq_nil_of_length_eq_zero (by omega))

end S72e

end BurnsideOdd
