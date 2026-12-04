import BurnsideOdd.TwoWideD
import BurnsideOdd.AnchorS
import BurnsideOdd.N37D
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Qify
import BurnsideOdd.P725B

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.TwoWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

section Gen

variable {α : Type*} {C : RankCtx α}

theorem pow_prefix_len (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root)
    (hw : FracPower c w) {N : ℕ} (hl : N * c.length ≤ w.length) :
    ∃ c' ∈ C.Root, c'.length = c.length ∧ (List.replicate N c').flatten <+: w := by
  have hal := (hC.root_primitive c hc).length_pos
  obtain ⟨ρ, hρ⟩ := hw.letters
  have hl' : (c.rotate ρ).length = c.length := List.length_rotate _ _
  have hpre : w <+: (List.replicate w.length (c.rotate ρ)).flatten :=
    prefix_pow_of_letters (by rw [hl']; exact hal)
      (fun i hi => by rw [hρ i hi, pw_rotate hal])
  have h2 : N * 1 ≤ N * c.length := Nat.mul_le_mul_left _ hal
  have hτk : N ≤ w.length := by omega
  have hp1 : (List.replicate N (c.rotate ρ)).flatten <+:
      (List.replicate w.length (c.rotate ρ)).flatten := by
    obtain ⟨d, hd⟩ : ∃ d, w.length = N + d := ⟨w.length - N, by omega⟩
    rw [hd, flatten_replicate_add]
    exact List.prefix_append _ _
  have hlen : (List.replicate N (c.rotate ρ)).flatten.length ≤ w.length := by
    rw [length_flatten_replicate, hl']
    omega
  exact ⟨c.rotate ρ, hC.root_rotate _ hc _, hl', List.prefix_of_prefix_length_le hp1 hpre hlen⟩

end Gen

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem exit_of_turn (hC : (ctxR T).Axioms) {A A'' L Ps D₁ x t Y w S Qy a : Wd m}
    (hAA : A'' <+: A) (hA'' : A'' = Ps ++ x ++ t) (hPs : Ps = L ++ D₁) (hD : (ctxR T).Side D₁)
    (hY : Y = Ps ++ w ++ S) (hmax : (ctxR T).MaxOcc Ps w S) (hw : w = x ++ Qy)
    (ha : a ∈ (ctxR T).Root) (hfw : FracPower a w) (hx : (τ+1) * a.length ≤ x.length) :
    SeamExit T A L := by
  obtain ⟨tA, htA⟩ := hAA
  have hA : A = Ps ++ x ++ (t ++ tA) := by rw [← htA, hA'']; simp only [List.append_assoc]
  have fx : FracPower a x := S47.frac_sub hfw ⟨[], Qy, by rw [hw]; simp⟩
  obtain ⟨P₀, x', w', S₀, hP, hS, hmax1⟩ :=
    RankCtx.exists_maxOcc (ctxR T) ⟨a, ha, fx⟩ Ps (t ++ tA)
  obtain ⟨a₁, ha₁, fa₁⟩ := hmax1.1
  have apos := (hC.root_primitive a ha).length_pos
  have a1pos := (hC.root_primitive a₁ ha₁).length_pos
  have fa₁x : FracPower a₁ x := S47.frac_sub fa₁ ⟨x', w', rfl⟩
  obtain ⟨c', hc', lc', hpre⟩ := pow_prefix_len hC ha fx (N := (ctxR T).τ)
    (by rw [ctxR_τ]; nlinarith)
  have fpow : FracPower a₁ (List.replicate (ctxR T).τ c').flatten :=
    S47.frac_sub fa₁x hpre.isInfix
  have la1 : a₁.length < (ctxR T).τ * c'.length :=
    length_lt_of_cor_4_6 (fun j => hC.cor_4_6 c' hc' _ (hC.root_rotate a₁ ha₁ j)) fpow
  rw [ctxR_τ, lc'] at la1
  have hsum : a.length + a₁.length ≤ x.length := by nlinarith
  obtain ⟨j, hj⟩ := common_frac_power (hC.root_primitive a ha) (hC.root_primitive a₁ ha₁) fx fa₁x
    (by omega)
  have la : a₁.length = a.length := by rw [hj, List.length_rotate]
  have x'nil : x' = [] := by
    by_contra hne
    have g := S47.frac_glue (x₁ := x') (x₂ := x) a1pos la
      (S47.frac_sub fa₁ (⟨[], w', by simp⟩ : x' ++ x <:+: x' ++ x ++ w'))
      (show FracPower a (x ++ Qy) by rw [← hw]; exact hfw) (by rw [la]; nlinarith)
    have hfr : (ctxR T).IsFrac (x' ++ w ++ []) := by
      rw [hw, List.append_nil, ← List.append_assoc]; exact ⟨a₁, ha₁, g⟩
    exact hne (hmax.2 x' [] P₀ S hP (by simp) hfr).1
  subst x'nil
  have hP₀ : P₀ = Ps := by rw [hP, List.append_nil]
  subst hP₀
  refine ⟨P₀.length, ?_, ?_, ?_, Or.inr ⟨P₀, [] ++ x ++ w', S₀, ?_, rfl, hmax1⟩⟩
  · rw [hPs, List.length_append]; omega
  · rw [hA]; simp only [List.length_append]; omega
  · have e : S71d.seg A L.length P₀.length = D₁ := by
      have := GapMid.seg_eq (C := A) (U := L) (M := D₁) (W := x ++ (t ++ tA))
        (by rw [hA, hPs]; simp only [List.append_assoc])
      rw [hPs, List.length_append]; exact this
    rw [e]
    exact (S47.side_short hC hD).mono (by rw [ctxR_S]; omega)
  · rw [hA, hS]; simp only [List.nil_append, List.append_assoc]

end BurnsideOdd.TwoWide
