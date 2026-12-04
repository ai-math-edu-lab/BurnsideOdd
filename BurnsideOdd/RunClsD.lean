import BurnsideOdd.RunClsC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718

section Core2

variable {α : Type*}

theorem cross_core2 {C U W Y w₀ X₁ : List α} {K a b c t₀ t₁ t₂ t₃ : ℕ} (hY : Y = w₀ ++ X₁)
    (hC : C = U ++ Pat Y w₀ K ++ W) (habc : a + 1 + b + 1 + c ≤ K) (h0 : t₀ ≤ U.length)
    (hy : U.length + (Pat Y w₀ K).length ≤ t₃)
    (cA : ¬ Pat Y w₀ a <:+: S71d.seg C t₀ t₁) (cB : ¬ Pat Y w₀ b <:+: S71d.seg C t₁ t₂)
    (cC : ¬ Pat Y w₀ c <:+: S71d.seg C t₂ t₃) : False := by
  have hYl : Y.length = w₀.length + X₁.length := by rw [hY, List.length_append]
  by_cases hA : U.length + (Pat Y w₀ a).length ≤ t₁
  · apply cA
    have e : C = U ++ Pat Y w₀ a ++ (X₁ ++ Pat Y w₀ (K - a - 1) ++ W) := by
      rw [hC, pat_pre hY (a := a) (K := K) (by omega)]; simp only [List.append_assoc]
    rw [← GapMid.seg_eq e]
    exact S71d.seg_sub _ h0 hA
  · have e : C = (U ++ GapMid.pw Y (a + 1)) ++ Pat Y w₀ (K - (a + 1)) ++ W := by
      rw [hC, pat_suf Y w₀ (show a + 1 ≤ K by omega)]; simp only [List.append_assoc]
    have hPa := GapMid.length_pat Y w₀ a
    have hPK := GapMid.length_pat Y w₀ K
    have hPK' := GapMid.length_pat Y w₀ (K - (a + 1))
    have hpw := GapMid.length_pw Y (a + 1)
    have e1 : (a + 1) * Y.length = a * Y.length + Y.length := Nat.succ_mul _ _
    have e2 : (a + 1) * Y.length + (K - (a + 1)) * Y.length = K * Y.length := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    exact cross_core (a := b) (b := c) hY e (by omega)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) cB cC

end Core2

section Both

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem freeCrossB_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 19 ≤ K) :
    FreeCrossB T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ U W
    hFW hLay hUW hpos
  obtain ⟨c0, cM, c1⟩ := side_facts T dec hk hT hodd hτ hn hd hFW hLay
  obtain ⟨hx0, -, -, hy2⟩ := hpos
  exact cross_core2 (a := 7) (b := 3) (c := 7) hFW.2.2.1.2.2.2.1 hUW (by omega) hx0 hy2 c0 cM c1

end Both

end RunCls

end BurnsideOdd
