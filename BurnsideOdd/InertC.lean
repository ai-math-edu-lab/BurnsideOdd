import BurnsideOdd.InertB
import BurnsideOdd.SeamShape

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Inert

open RankCtx L510 S71 S71b S71c Blk Loc4

variable {α : Type*}

section Pattern

variable {C : RankCtx α} {θ : ℕ} {Y w₀ X₁ a : List α}

theorem pat_window (hY : Y = w₀ ++ X₁) {K i j : ℕ} (hij : i + j ≤ K) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) :
    ∃ R₂, W = (Pre ++ GapMid.pw Y i) ++ GapMid.Pat Y w₀ j ++ R₂ := by
  rw [RunCls.pat_suf Y w₀ (show i ≤ K by omega)] at hW
  rcases Nat.lt_or_ge j (K - i) with h | h
  · rw [RunCls.pat_pre hY h] at hW
    exact ⟨X₁ ++ GapMid.Pat Y w₀ (K - i - j - 1) ++ R, by rw [hW]; simp only [List.append_assoc]⟩
  · have h' : K - i = j := by omega
    rw [h'] at hW
    exact ⟨R, by rw [hW]; simp only [List.append_assoc]⟩

theorem strongIso_win (D : PatD C Y w₀ X₁ a) {K i : ℕ} (hi : i + 2 ≤ K) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) {lo hi' : ℕ}
    (hlo : lo ≤ Pre.length + i * Y.length)
    (hhi : Pre.length + i * Y.length + (2 * Y.length + w₀.length) ≤ hi') (hW' : hi' ≤ W.length) :
    C.StrongIsoIn (win W lo (hi' - lo)) := by
  obtain ⟨R₂, hR₂⟩ := pat_window D.eq hi hW
  have h2 := win_of_eq hR₂
  simp only [List.length_append, GapMid.length_pw, GapMid.length_pat] at h2
  apply strongIso_mono (strongIso_pat2 D)
  rw [← h2]
  exact win_sub W hlo (by omega) (by omega)

theorem sep_win (hSτ : C.S ≤ C.τ) (D : PatD C Y w₀ X₁ a) {K i : ℕ} (hi : i ≤ K)
    {W Pre R : List α} (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) {lo hi' : ℕ}
    (hlo : lo ≤ Pre.length + i * Y.length) (hhi : Pre.length + i * Y.length + w₀.length ≤ hi')
    (hW' : hi' ≤ W.length) : C.Sep (win W lo (hi' - lo)) := by
  obtain ⟨R₂, hR₂⟩ := pat_window D.eq (j := 0) (by omega : i + 0 ≤ K) hW
  have e0 : GapMid.Pat Y w₀ 0 = w₀ := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hR₂
  have h2 := win_of_eq hR₂
  simp only [List.length_append, GapMid.length_pw] at h2
  obtain ⟨s, t, hst⟩ := D.pow
  have hsep : C.Sep w₀ := by
    rw [← hst]; exact sep_of_pow hSτ D.root
  apply sep_mono hsep
  rw [← h2]
  exact win_sub W hlo (by omega) (by omega)

theorem occ_rightK (hC : C.Axioms) (D : PatD C Y w₀ X₁ a) {K : ℕ} {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) {b : ℕ} {v : List α} (ho : OccAt C θ W b v)
    (hb : Pre.length ≤ b) (hend : Pre.length + (K * Y.length + w₀.length) ≤ b + v.length) :
    Pre.length + (K * Y.length + w₀.length) < b + Y.length + C.τ * a.length := by
  by_contra hcon
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hpY := Loc4H.frac_winK D hW (s := b) (L := Pre.length + (K * Y.length + w₀.length) - b)
    hb (by omega)
  have hvW := ho.end_le
  have hpc : FracPower c (win W b (Pre.length + (K * Y.length + w₀.length) - b)) := by
    apply S71.fracPower_infix hfc
    rw [← ho.win]
    exact win_sub W le_rfl (by omega) hvW
  have hak : (List.replicate C.τ a).flatten <:+: Y.rotate 0 := by
    rw [List.rotate_zero]; exact D.powY
  have hlt := S71b.frac_window_lt hC D.prim D.notRoot D.root hak hc hpY hpc
  rw [win_length (by omega)] at hlt
  omega

end Pattern

section Members

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {Y w₀ X₁ a : List α}

def InertOcc (C : RankCtx α) (lam m : ℕ → ℕ) (v : List α) : Prop :=
  ∀ c ∈ C.Root, FracPower c v → ∀ j, lam (m j) * c.length + 2 * v.length +
    2 * ((3 * C.S + C.τ + 1) * c.length) ≤ 2 * (C.n * c.length)

end Members

section Transfer

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {Y w₀ X₁ a : List α}

theorem occAt_back {X R R' : List α} {b : ℕ} {v : List α} (ho : OccAt C θ (X ++ R') b v)
    (hlt : b + v.length < X.length) : OccAt C θ (X ++ R) b v := by
  obtain ⟨P', S', hl', hP'⟩ := ho
  have hE : EndIn C θ (X ++ R') X b := ⟨v, S', by rw [← hP', hl'.prefix_eq]; exact hl', hlt⟩
  obtain ⟨v', S'', hv', hlt'⟩ := hE.transfer (R' := R)
  have hbA : b ≤ (X ++ R).length := by simp only [List.length_append]; omega
  have ho' : OccAt C θ (X ++ R) b v' := ⟨_, _, hv', by rw [List.length_take]; omega⟩
  have e := occAt_common ho' hlt' ⟨P', S', hl', hP'⟩
  rw [e]
  exact ho'

end Transfer

end Inert

end BurnsideOdd
