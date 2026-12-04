import BurnsideOdd.RunClsHC
import BurnsideOdd.DeepZG
import BurnsideOdd.P719Count
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.RunClsB
import BurnsideOdd.RunClsD
import BurnsideOdd.NLow2C
import BurnsideOdd.Rank2N

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718

section Tight

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def Tight (V : Wd m) : Prop :=
  ∀ c ∈ (RankR.ctxR T).Root, ∀ j : ℕ, ¬ GapMid.pw c (τ + 1) <:+: V.rotate j

theorem r78Data_of_cyc_succ (hC : (RankR.ctxR T).Axioms) {V c : Wd m}
    (hc : c ∈ (RankR.ctxR T).Root) {j : ℕ} (h : GapMid.pw c (τ + 1) <:+: V.rotate j) :
    ∃ (a₀ a₁ X₁ : Wd m) (kr mm : ℕ), GapMid.R78Data T V a₀ a₁ X₁ kr mm ∧ τ + 1 ≤ mm := by
  obtain ⟨i, k', mm, a₀, a₁, X₁, hrot, ha₁, hmm, hX₁, hmax⟩ :=
    remark_7_8 (hC.root_primitive c hc) (by omega : 1 ≤ τ + 1) h
  exact ⟨a₀, a₁, X₁, k', mm,
    ⟨by rw [← hrot]; exact hC.root_rotate c hc i, ha₁, by omega, hX₁, hmax⟩, hmm⟩

theorem tight_mm {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ} (ht : Tight T V)
    (hR : GapMid.R78Data T V a₀ a₁ X₁ kr mm) : mm = τ := by
  have h1 := hR.2.2.1
  by_contra hne
  apply ht _ hR.1 kr
  rw [hR.2.2.2.1]
  exact (GapMid.pw_infix_of_le _ (by omega : τ + 1 ≤ mm) a₀).trans
    (List.prefix_append _ _).isInfix

theorem r78_choice (hC : (RankR.ctxR T).Axioms) {V : Wd m} (h78 : R78 (RankR.ctxR T) V) :
    ∃ (a₀ a₁ X₁ : Wd m) (kr mm : ℕ), GapMid.R78Data T V a₀ a₁ X₁ kr mm ∧
      (τ + 1 ≤ mm ∨ Tight T V) := by
  by_cases ht : Tight T V
  · obtain ⟨a₀, a₁, X₁, kr, mm, ha, ha₁, hmm, hrot, hmax⟩ := h78
    exact ⟨a₀, a₁, X₁, kr, mm, ⟨ha, ha₁, hmm, hrot, hmax⟩, Or.inr ht⟩
  · simp only [Tight, not_forall, not_not] at ht
    obtain ⟨c, hc, j, h⟩ := ht
    obtain ⟨a₀, a₁, X₁, kr, mm, hR, hm⟩ := r78Data_of_cyc_succ T hC hc h
    exact ⟨a₀, a₁, X₁, kr, mm, hR, Or.inl hm⟩

theorem not_tight_of_frac (hC : (RankR.ctxR T).Axioms) {V : Wd m} (hVp : Primitive V)
    (hVR : V ∉ (RankR.ctxR T).Root) (kr : ℕ) {c p : Wd m} (hc : c ∈ (RankR.ctxR T).Root)
    (hpY : FracPower (V.rotate kr) p) (hpc : FracPower c p)
    (hl : (τ + 2) * c.length ≤ p.length) : ¬ Tight T V := by
  intro ht
  have hcl := S47.root_pos hC hc
  have hYp : Primitive (V.rotate kr) := S71.primitive_rotate hVp kr
  have hVl := hVp.length_pos
  have hYl : (V.rotate kr).length = V.length := List.length_rotate _ _
  by_cases hlong : (V.rotate kr).length + c.length ≤ p.length
  · obtain ⟨j, hj⟩ := common_frac_power hYp (hC.root_primitive c hc) hpY hpc (by omega)
    have e1 : V.rotate kr = c.rotate _ := rotate_back (by omega) hj
    have hYR : V.rotate kr ∈ (RankR.ctxR T).Root := by rw [e1]; exact hC.root_rotate c hc _
    have e2 : V = (V.rotate kr).rotate _ := rotate_back hVl rfl
    exact hVR (by rw [e2]; exact hC.root_rotate _ hYR _)
  · have hpow : GapMid.pw c (τ + 1) <:+: p :=
      GapMid.pow_infix_of_frac hcl hpc (by rw [show τ + 1 + 1 = τ + 2 by omega]; exact hl)
    have hpl : (GapMid.pw c (τ + 1)).length ≤ (V.rotate kr).length := by
      rw [GapMid.length_pw]
      have e := Nat.add_mul (τ + 1) 1 c.length
      have e2 : (τ + 2) * c.length = (τ + 1) * c.length + c.length := by
        rw [show τ + 2 = τ + 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨t, htt⟩ := Rank2.cyc_of_short (S71.fracPower_infix hpY hpow) hpl
    rw [List.rotate_rotate] at htt
    exact ht c hc _ htt

theorem not_tight_of_occ (hC : (RankR.ctxR T).Axioms) {V : Wd m} (hVp : Primitive V)
    (hVR : V ∉ (RankR.ctxR T).Root) (kr : ℕ) {θ : ℕ} (hθ : τ + 2 ≤ θ) {W : Wd m} {b : ℕ}
    {v : Wd m} (ho : OccAt (RankR.ctxR T) θ W b v) (hv : FracPower (V.rotate kr) v) :
    ¬ Tight T V := by
  obtain ⟨c, hc, hfc, hlc⟩ := ho.root
  exact not_tight_of_frac T hC hVp hVR kr hc hv hfc
    (le_trans (Nat.mul_le_mul_right _ hθ) hlc)

end Tight

end RunCls

end BurnsideOdd
