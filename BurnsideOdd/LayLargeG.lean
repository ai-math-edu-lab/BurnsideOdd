import BurnsideOdd.LayLarge
import BurnsideOdd.LayLargeE
import BurnsideOdd.LayLargeF

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h

section Words

variable {α : Type*}

theorem two_cores_split {w g t₁ t₂ : List α} (h : w ++ g ++ w <:+: t₁ ++ t₂) :
    w <:+: t₁ ∨ w <:+: t₂ := by
  obtain ⟨s, e, hse⟩ := h
  have hl := congrArg List.length hse
  simp only [List.length_append] at hl
  by_cases h1 : s.length + w.length ≤ t₁.length
  · left
    have hp : s ++ w <+: t₁ ++ t₂ := ⟨g ++ w ++ e, by rw [← hse]; simp only [List.append_assoc]⟩
    have hp' : s ++ w <+: t₁ :=
      List.prefix_of_prefix_length_le hp (List.prefix_append _ _) (by simp; omega)
    exact (List.infix_append s w []).trans (by simpa using hp'.isInfix)
  · right
    have hs : w ++ e <:+ t₁ ++ t₂ := ⟨s ++ w ++ g, by rw [← hse]; simp only [List.append_assoc]⟩
    have hs' : w ++ e <:+ t₂ :=
      List.suffix_of_suffix_length_le hs (List.suffix_append _ _) (by simp; omega)
    exact (List.prefix_append w e).isInfix.trans hs'.isInfix

end Words

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

end BurnsideOdd.LayLarge
