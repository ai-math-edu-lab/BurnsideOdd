import BurnsideOdd.FinWideC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.FinWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def SeamZ4 (A'' Z L M : Wd m) : Prop :=
  ∃ (P x t w S y a v Y Q : Wd m), S47h.TurnG (ctxR T) Y Z P w S a v ∧ A'' = P ++ x ++ t ∧
    L <+: P ∧ a ∈ (ctxR T).Root ∧ FracPower a w ∧ (ctxR T).MaxOcc P w S ∧ w = x ++ Q ++ y ∧
    S47.Short (ctxR T) (4 * τ) Q ∧
    (x.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length ∧
    (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length ∧
    ∃ E₁ x₁ D₁ t₁ t₂ ρ : Wd m, P = L ++ E₁ ++ x₁ ++ D₁ ∧ (ctxR T).Side E₁ ∧
      P719a.SideBitC (ctxR T) D₁ ∧ M = t₁ ++ t₂ ++ ρ ∧ P719a.SideBitC (ctxR T) t₁ ∧
      P719a.SideBitC (ctxR T) t₂ ∧ FracPower a ρ ∧
      (ρ ≠ [] → FracPower (winv (ctxR T).inv a) x₁) ∧
      (ctxR T).n * a.length < w.length + 2 * (ctxR T).τ * a.length

theorem seamZ_exit (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr : ℕ}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr τ τ L₁ R₁ Z L M R) (ht : Tight T V)
    (Mper : FracPower (V.rotate kr) M) (sx : SeamZ T A' Z L M) :
    SeamExit T A L ∨ SeamZ4 T A' Z L M := by
  obtain ⟨inst,nr,data,_,_,_,_,_⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨Ps, xs, ts, ws, Ss, ys, as, vs, Ys, Qs, tg, hA'', hLP, has, hfw, hmax, hw, hQs, lx, ly,
    hshape⟩ := sx
  have aspos : 0 < as.length := (hC.root_primitive _ has).length_pos
  have fQ : FracPower as Qs := S47.frac_sub hfw ⟨xs, ys, by rw [hw]⟩
  have hQl : Qs.length < 4*τ*as.length := hQs as has Qs (List.infix_refl _) fQ
  have hwl : ws.length = xs.length + Qs.length + ys.length := by
    rw [hw]; simp only [List.length_append]
  have xlong (hbig : n * as.length < ws.length + 2 * τ * as.length) :
      (τ+1)*as.length ≤ xs.length := by
    have hnq : ((36 : ℚ)*τ+17) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℚ) * as.length) < ws.length + 2*τ*as.length := by exact_mod_cast hbig
    have h3 : ((Qs.length : ℕ) : ℚ) < 4*(τ:ℚ)*as.length := by exact_mod_cast hQl
    have h4 : ((ws.length : ℕ) : ℚ) = xs.length + Qs.length + ys.length := by exact_mod_cast hwl
    have h5 : (0:ℚ) < as.length := by exact_mod_cast aspos
    have h6 : ((τ:ℚ)+1)*as.length ≤ xs.length := by nlinarith
    exact_mod_cast h6
  rcases hshape with ⟨D₁, D₃, v', E₃, bb, hM, hPs, sD1, sD3, sE3, hbb, fv, lbb, hnw⟩ |
    ⟨p, hPs, sp, hbig⟩ | ⟨E₁, x₁, D₁, t₁, t₂, ρ, hPs, sE1, sD1, hM, s1, s2, fρ, hx1, hbig⟩
  · left
    have fvY : FracPower (V.rotate kr) v' :=
      S71.fracPower_infix Mper (by rw [hM]; exact ⟨D₃, E₃, rfl⟩)
    have hv' : v'.length < (τ+2)*as.length := by
      by_contra! big
      exact not_tight_of_frac T hC nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hbb fvY fv
        (by rw [lbb]; exact big) ht
    rw [ctxR_n, ctxR_τ] at hnw
    have hx : (τ+1)*as.length ≤ xs.length := by
      have hnq : ((36 : ℚ)*τ+17) ≤ n := by exact_mod_cast hn
      have h1 : ((n : ℚ) * as.length) < ws.length + v'.length + 2*τ*as.length := by
        exact_mod_cast hnw
      have h2 : ((v'.length : ℕ) : ℚ) < ((τ:ℚ)+2)*as.length := by exact_mod_cast hv'
      have h3 : ((Qs.length : ℕ) : ℚ) < 4*(τ:ℚ)*as.length := by exact_mod_cast hQl
      have h4 : ((ws.length : ℕ) : ℚ) = xs.length + Qs.length + ys.length := by exact_mod_cast hwl
      have h5 : (0:ℚ) < as.length := by exact_mod_cast aspos
      have h6 : ((τ:ℚ)+1)*as.length ≤ xs.length := by nlinarith
      exact_mod_cast h6
    exact exit_of_turn T hC inst.1.2.2.1 hA'' hPs sD1 tg.hA hmax
      (show ws = xs ++ (Qs ++ ys) by rw [hw, List.append_assoc]) has hfw hx
  · left
    rw [ctxR_n, ctxR_τ] at hbig
    exact exit_of_turn' T hC inst.1.2.2.1 hA'' hPs sp tg.hA hmax
      (show ws = xs ++ (Qs ++ ys) by rw [hw, List.append_assoc]) has hfw (xlong hbig)
  · right
    exact ⟨Ps, xs, ts, ws, Ss, ys, as, vs, Ys, Qs, tg, hA'', hLP, has, hfw, hmax, hw, hQs, lx, ly,
      E₁, x₁, D₁, t₁, t₂, ρ, hPs, sE1, sD1, hM, s1, s2, fρ, hx1, hbig⟩

end BurnsideOdd.FinWide
