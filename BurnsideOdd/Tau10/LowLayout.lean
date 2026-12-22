import BurnsideOdd.Sp12C

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace BurnsideOdd.Sp12C

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls

theorem lowFalse_of_space718 {m n τ : ℕ} (hτ : 7 ≤ τ) (space : R557.Space718 m n τ) :
    LowFalse m n τ := by
  intro k s A B A'' E B'' V a₀ a₁ X₁ L₁ R₁ kr mm pre choice
  let T := s.val
  let dec := T.dec (k+1)
  obtain ⟨hi,hNR,hR,hw',hl⟩ := pre
  obtain ⟨s₀,s₁,s₂,s₃,J₀,J₁,wL,f,wR,hB,hJ,hJ1,hJ3,hin,h0,hF,h1⟩ :=
    space k s A B A'' E B'' V a₀ a₁ X₁ L₁ R₁ kr mm ⟨hi,hNR,hR,hw',hl⟩ choice
  have hrot := hR.2.2.2.1
  have hVl := hNR.1.length_pos
  have hw'' : P719.mid (RankR.rankData T (tieCR T) dec) A'' E B'' =
      L₁ ++ GapMid.pw V (τ - 1 + 1) ++ R₁ := by rw [Nat.sub_add_cancel (by omega)]; exact hw'
  obtain ⟨U, W, hC, hU⟩ := block_of_mid T (tieCR T) dec kr hVl hw''
  change ∀ j, J₀ ≤ j → j < J₁ → s₀ ≤ off T (tieCR T) dec A'' E B'' + L₁.length +
    kr % V.length + j * V.length ∧ off T (tieCR T) dec A'' E B'' + L₁.length +
    kr % V.length + j * V.length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length ≤ s₃ at hin
  change ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) _ <:+: _ at h0 hF h1
  generalize hp : off T (tieCR T) dec A'' E B'' + L₁.length + kr % V.length = p at hU hin
  generalize hw₀ : GapMid.pw (a₀ ++ a₁) mm ++ a₀ = w₀ at hrot hin h0 hF h1
  generalize hYg : V.rotate kr = Y at hrot hC h0 hF h1
  have hYl : Y.length = V.length := by rw [← hYg]; exact List.length_rotate _ _
  have hYw : Y.length = w₀.length + X₁.length := by rw [hrot, List.length_append]
  have hℓ : w₀.length ≤ V.length := by omega
  have key : ∀ j w s s', j + w < J₁ → s ≤ p + j * V.length →
      p + (j + w) * V.length + w₀.length ≤ s' →
        Pat Y w₀ w <:+: S71d.seg (cZ T (tieCR T) dec A'' E B'') s s' := by
    intro j w s s' hjw hs hs'
    have e1 : (j + w) * V.length = j * V.length + w * V.length := Nat.add_mul _ _ _
    refine pat_in_seg (K := τ - 1) (j := j) (w := w) hC hrot (by omega) ?_ ?_
    · rw [hU, hYl]; exact hs
    · rw [hU, hYl]; omega
  have hcount := count_core (st := fun j => p + j * V.length) (c := V.length)
    (ℓ := w₀.length) (fun j => by simp only [Nat.add_mul, Nat.one_mul]; omega) hℓ
    (J₀ := J₀) (J₁ := J₁) (wL := wL) (f := f) (wR := wR) hin
    (fun j hj hs hs' => h0 (key j wL s₀ s₁ hj hs hs'))
    (fun j hj hs hs' => hF (key j f s₁ s₂ hj hs hs'))
    (fun j hj hs hs' => h1 (key j wR s₂ s₃ hj hs hs'))
  omega

end BurnsideOdd.Sp12C
