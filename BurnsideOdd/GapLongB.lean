import BurnsideOdd.GapOld
import BurnsideOdd.GapSeam

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Case2

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

def Fam (W : Wd m) (q₀ q₁ c p M : ℕ) (u : Wd m) : Prop :=
  q₀ < p ∧ p + (M - 1) * c + u.length < q₁ ∧
    ∀ j, j < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + j * c) u

theorem family_of_long (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n)
    {A'' E B'' V L₁ R₁ a₀ a₁ X₁ : Wd m} {kr mm N : ℕ} (hV : NonRoot T V)
    (hR : R78Data T V a₀ a₁ X₁ kr mm) (hN : 3 ≤ N)
    (hw : P719.mid (RankR.rankData T tieW dec) A'' E B'' = L₁ ++ pw V N ++ R₁)
    (hl : LongIn T (cZ T tieW dec A'' E B'') (off T tieW dec A'' E B'' + L₁.length)
        (off T tieW dec A'' E B'' + L₁.length + N * V.length)) :
    ∃ (p : ℕ) (u : Wd m), Fam T (cZ T tieW dec A'' E B'') (off T tieW dec A'' E B'' + L₁.length)
      (off T tieW dec A'' E B'' + L₁.length + N * V.length) V.length p (N - 2) u := by
  obtain ⟨L, u, R, a, hCe, hmax, ha, hfrac, hmeas, h1, h2⟩ := hl
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn hτ hτn).1
  have hVl := hV.1.length_pos
  have e := P719.decomp (cZ T tieW dec A'' E B'') A'' B''
  have hm : P719.dM (cZ T tieW dec A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T tieW dec) A'' E B'' := rfl
  rw [hm, hw] at e
  have hPre : (P719.lcp (cZ T tieW dec A'' E B'') A'' ++ L₁).length =
      off T tieW dec A'' E B'' + L₁.length := by
    simp only [List.length_append, off]
  have hA : cZ T tieW dec A'' E B'' = (P719.lcp (cZ T tieW dec A'' E B'') A'' ++ L₁) ++
      (List.replicate N V).flatten ++ (R₁ ++ P719.dQ (cZ T tieW dec A'' E B'') A'' B'') := by
    refine e.trans ?_
    simp only [List.append_assoc]
  generalize off T tieW dec A'' E B'' + L₁.length = q₀ at hPre h1 h2 ⊢
  generalize P719.lcp (cZ T tieW dec A'' E B'') A'' ++ L₁ = Pre at hPre hA
  generalize R₁ ++ P719.dQ (cZ T tieW dec A'' E B'') A'' B'' = Post at hA
  generalize cZ T tieW dec A'' E B'' = Z at hA hCe ⊢
  have ho : OccAt (RankR.ctxR T) (5 * τ + 3) Z L.length u :=
    ⟨L, R, ⟨hCe, hmax, a, ha, hfrac, hmeas⟩, rfl⟩
  have hak : (List.replicate (RankR.ctxR T).τ (a₀ ++ a₁)).flatten <:+: V.rotate kr := by
    rw [RankR.ctxR_τ, hR.2.2.2.1]
    exact (pw_infix_of_le (a₀ ++ a₁) hR.2.2.1 a₀).trans (List.prefix_append _ _).isInfix
  have hXR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  have hsub : seg Z L.length (L.length + u.length) <:+:
      seg Z Pre.length (Pre.length + (List.replicate N V).flatten.length) :=
    seg_sub Z (by rw [hPre]; omega) (by rw [hPre, length_flatten_replicate]; omega)
  rw [seg_eq hCe, seg_eq hA] at hsub
  have hlt := frac_window_lt_two hC hV.1 hXR hR.1 hak ha ⟨N, hsub⟩ hfrac
  obtain ⟨d, hd⟩ : ∃ d, d = (L.length - (q₀ + 1)) % V.length := ⟨_, rfl⟩
  have hdlt : d < V.length := by rw [hd]; exact Nat.mod_lt _ hVl
  obtain ⟨t, ht⟩ : ∃ t, L.length = q₀ + 1 + d + V.length * t := by
    refine ⟨(L.length - (q₀ + 1)) / V.length, ?_⟩
    have := Nat.mod_add_div (L.length - (q₀ + 1)) V.length
    rw [← hd] at this
    omega
  have hN3 : (N - 3) * V.length + 3 * V.length = N * V.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hN]
  refine ⟨q₀ + 1 + d, u, by omega, ?_, fun j hj => ?_⟩
  · rw [show N - 2 - 1 = N - 3 by omega]
    omega
  · have hj' : j * V.length ≤ (N - 3) * V.length := Nat.mul_le_mul_right _ (by omega)
    refine ho.shift hA (by rw [hPre]; exact h1) (by rw [hPre]; exact h2) (by rw [hPre]; omega)
      (by rw [hPre]; omega) ?_
    rw [ht, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_left]

theorem params (hn : 36 * τ + 16 ≤ n) :
    (∀ p, RankR.mSeq p = 1 ∨ RankR.mSeq p = 2) ∧ RankR.thr n τ 2 ≤ RankR.thr n τ 1 ∧
    (RankR.ctxR T).n + (6 * (RankR.ctxR T).S + 4 * (RankR.ctxR T).τ + 6) ≤
      RankR.thr n τ 2 + 2 ∧
    RankR.thr n τ 2 + 2 * ((RankR.ctxR T).S + (RankR.ctxR T).τ + 1) ≤ RankR.thr n τ 1 ∧
    (∀ i p, 0 < p → ¬ ∀ j, j ≤ p → RankR.mSeq (i + j) = RankR.mSeq (i + j + p)) := by
  have h2 := RankR.thr_lam2 (τ := τ) hn
  refine ⟨m_mem, by omega, ?_, ?_, fun i p hp => m_BBb_free i p hp⟩
  · show n + (6 * τ + 4 * τ + 6) ≤ RankR.thr n τ 2 + 2
    unfold RankR.thr
    simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
    omega
  · show RankR.thr n τ 2 + 2 * (τ + τ + 1) ≤ RankR.thr n τ 1
    omega

end Case2

end GapMid

end BurnsideOdd
