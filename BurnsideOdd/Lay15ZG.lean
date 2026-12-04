import BurnsideOdd.Lay15ZF

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 3200000 in
theorem left_isolated_false (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A Z V a₀ a₁ G P u S : Wd m} {kr x N : ℕ}
    (can : A ∈ (rankData T (tieCR T) dec).Can)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 1)
    (ux : P.length + u.length ≤ x) (xN : x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length ≤ N)
    (preA : Z.take N <+: A) (hNZ : N ≤ Z.length)
    (noZ : ∀ i v, OccAt (ctxR T) (5*τ+3) Z i v → P.length < i → i < N → False)
    (noA : ∀ i v, OccAt (ctxR T) (5*τ+3) A i v → P.length < i → i < N → False) : False := by
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  have D : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T ax nr data
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Z.take N := ⟨_, rfl⟩
  have lQ : Q.length = N := by rw [hQ, List.length_take]; omega
  have eZ : Z = Q ++ Z.drop N := by rw [hQ, List.take_append_drop]
  obtain ⟨A₁, hA₁⟩ := preA
  rw [← hQ] at hA₁
  have eA : A = Q ++ A₁ := hA₁.symm
  obtain ⟨F, hF⟩ : ∃ F, F = S71d.seg Z (P.length + u.length) N := ⟨_, rfl⟩
  have hQF : Q = P ++ u ++ F := by
    have e := S71d.take_seg Z (show P.length + u.length ≤ N by omega)
    have tp : Z.take (P.length + u.length) = P ++ u := by
      conv_lhs => rw [turn.1.1]
      rw [List.append_assoc P u S]
      rw [show P.length + u.length = (P ++ u).length by simp]
      rw [← List.append_assoc]; exact List.take_left
    rw [hQ, ← e, tp, hF]
  have hSF : S = F ++ Z.drop N := by
    have h2 := turn.1.1
    conv_lhs at h2 => rw [eZ, hQF]
    have : P ++ u ++ (F ++ Z.drop N) = P ++ u ++ S := by
      rw [← h2]; simp only [List.append_assoc]
    exact (List.append_cancel_left this).symm
  have hQX : Q = Z.take x ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 1 ++
      S71d.seg Z (x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) N := by
    have full := eq_of_seg spell (by omega)
    have e1 := S71d.take_seg Z (show x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length ≤ N by omega)
    have e2 : Z.take (x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
        Z.take x ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 1 := by
      have e3 := S71d.take_seg Z (show x ≤ x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length by omega)
      rw [← e3, spell]
    rw [hQ, ← e1, e2]
  have lx : (Z.take x).length = x := by rw [List.length_take]; omega
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HA, fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have HZ' : (ctxR T).WordHyp (5*τ+3) ((P ++ u ++ F) ++ Z.drop N) := by rw [← hQF, ← eZ]; exact HZ
  have HA' : (ctxR T).WordHyp (5*τ+3) ((P ++ u ++ F) ++ A₁) := by rw [← hQF, ← eA]; exact HA
  have hu : (ctxR T).LongOcc (5*τ+3) ((P ++ u ++ F) ++ Z.drop N) P u (F ++ Z.drop N) := by
    have h := turn.1
    rw [hSF] at h
    rwa [← hQF, ← eZ]
  have lPuF : (P ++ u ++ F).length = N := by rw [← hQF, lQ]
  have key := compare_two T hτ hn D (P := P) (u := u) (F := F) (R := Z.drop N) (R' := A₁)
    (Pre := Z.take x)
    (X := S71d.seg Z (x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) N)
    (by rw [← hQF, hQX]) (by rw [lx]; omega) HZ' HA' hu
    (by
      intro i v hov h1 h2
      rw [← hQF, ← eZ] at hov
      exact noZ i v hov h1 (by rw [lPuF] at h2; omega))
    (by
      intro J hJ f sf
      rw [lPuF]
      by_contra hf
      push Not at hf
      rcases hJ with rfl | rfl
      · obtain ⟨z, hz⟩ := OccAt.of_label ax HZ' (succOf_mem _ sf)
        have lt := ofWord_succOf_lt _ (TState.ofWord_sorted ax HZ') sf
        rw [← hQF, ← eZ] at hz
        exact noZ f z hz lt hf
      · obtain ⟨z, hz⟩ := OccAt.of_label ax HA' (succOf_mem _ sf)
        have lt := ofWord_succOf_lt _ (TState.ofWord_sorted ax HA') sf
        rw [← hQF, ← eA] at hz
        exact noA f z hz lt hf)
  rw [← hQF, ← eZ, ← eA, fix] at key
  exact List.not_mem_nil (key.mp turn.2)

end BurnsideOdd.Lay15
