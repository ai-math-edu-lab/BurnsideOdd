import BurnsideOdd.TwoWideH

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.TwoWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem exit_of_turn' (hC : (ctxR T).Axioms) {A A'' L Ps D₁ x t Y w S Qy a : Wd m}
    (hAA : A'' <+: A) (hA'' : A'' = Ps ++ x ++ t) (hPs : Ps = L ++ D₁) (hD : S47.Short (ctxR T) (3*τ) D₁)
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
    exact hD
  · rw [hA, hS]; simp only [List.nil_append, List.append_assoc]

variable (dec : Wd m → Wd m → Dec10 m)

end BurnsideOdd.TwoWide
