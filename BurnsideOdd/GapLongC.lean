import BurnsideOdd.GapLongB
import BurnsideOdd.GapOld
import BurnsideOdd.GapSeam
import BurnsideOdd.MidPiece

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Named

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

def RemHitW (X Cw : Wd m) (q₀ q₁ : ℕ) : Prop :=
  ∃ L f R a : Wd m, Cw = L ++ f ++ R ∧ (RankR.ctxR T).MaxOcc L f R ∧
    a ∈ (RankR.ctxR T).Root ∧ FracPower a f ∧ (5 * τ + 3) * a.length ≤ f.length ∧
    q₀ < L.length ∧ L.length + f.length < q₁ ∧
    ∃ P u S : Wd m, Turned T tieW X P u S ∧
      (FracPower a u ∨ FracPower (winv (RankR.ctxR T).inv a) u)

theorem longIn_of_remHitW {X Cw : Wd m} {q₀ q₁ : ℕ} (h : RemHitW T tieW X Cw q₀ q₁) :
    LongIn T Cw q₀ q₁ := by
  obtain ⟨L, f, R, a, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨L, f, R, a, h1, h2, h3, h4, h5, h6, h7⟩

theorem noRemHitW_of_noLong {X Cw : Wd m} {q₀ q₁ : ℕ} (h : ¬ LongIn T Cw q₀ q₁) :
    ¬ RemHitW T tieW X Cw q₀ q₁ :=
  fun hr => h (longIn_of_remHitW T tieW hr)

end Named

section Count

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

theorem pat3_of_noPow {F Y w₀ a : Wd m} (ha : a <:+: w₀) (hF : ¬ a <:+: F) :
    ¬ Pat Y w₀ 3 <:+: F :=
  fun h => hF (ha.trans ((List.suffix_append _ _).isInfix.trans h))

theorem count_window {A'' E B'' V L₁ R₁ a₀ a₁ X₁ : Wd m} {kr mm N : ℕ}
    (hVl : 0 < V.length) (hN : 1 ≤ N) (hR : R78Data T V a₀ a₁ X₁ kr mm)
    (hw : P719.mid (RankR.rankData T tieW dec) A'' E B'' = L₁ ++ pw V N ++ R₁)
    {s₀ s₁ s₂ s₃ J₀ J₁ wL f wR e : ℕ} (hJ1 : J₁ ≤ N - 1) (hJ3 : N - 1 ≤ J₁ - J₀ + e)
    (hin : ∀ j, J₀ ≤ j → j < J₁ →
        s₀ ≤ off T tieW dec A'' E B'' + L₁.length + kr % V.length + j * V.length ∧
        off T tieW dec A'' E B'' + L₁.length + kr % V.length + j * V.length +
          (pw (a₀ ++ a₁) mm ++ a₀).length ≤ s₃)
    (h0 : ¬ Pat (V.rotate kr) (pw (a₀ ++ a₁) mm ++ a₀) wL <:+: seg (cZ T tieW dec A'' E B'') s₀ s₁)
    (hF : ¬ Pat (V.rotate kr) (pw (a₀ ++ a₁) mm ++ a₀) f <:+: seg (cZ T tieW dec A'' E B'') s₁ s₂)
    (h1 : ¬ Pat (V.rotate kr) (pw (a₀ ++ a₁) mm ++ a₀) wR <:+: seg (cZ T tieW dec A'' E B'') s₂ s₃) :
    N ≤ wL + f + wR + e + 3 := by
  have hrot := hR.2.2.2.1
  have hw'' : P719.mid (RankR.rankData T tieW dec) A'' E B'' =
      L₁ ++ pw V (N - 1 + 1) ++ R₁ := by rw [Nat.sub_add_cancel hN]; exact hw
  obtain ⟨U, W, hC, hU⟩ := block_of_mid T tieW dec kr hVl hw''
  generalize hp : off T tieW dec A'' E B'' + L₁.length + kr % V.length = p at hU hin
  generalize hw₀ : pw (a₀ ++ a₁) mm ++ a₀ = w₀ at hrot hin h0 hF h1
  generalize hYg : V.rotate kr = Y at hrot hC h0 hF h1
  have hYl : Y.length = V.length := by rw [← hYg]; exact List.length_rotate _ _
  have hYw : Y.length = w₀.length + X₁.length := by rw [hrot, List.length_append]
  have hℓ : w₀.length ≤ V.length := by omega
  have key : ∀ j w s s', j + w < J₁ → s ≤ p + j * V.length →
      p + (j + w) * V.length + w₀.length ≤ s' →
        Pat Y w₀ w <:+: seg (cZ T tieW dec A'' E B'') s s' := by
    intro j w s s' hjw hs hs'
    have e1 : (j + w) * V.length = j * V.length + w * V.length := Nat.add_mul _ _ _
    refine pat_in_seg (K := N - 1) (j := j) (w := w) hC hrot (by omega) ?_ ?_
    · rw [hU, hYl]; exact hs
    · rw [hU, hYl]; omega
  have hcount := count_core (st := fun j => p + j * V.length) (c := V.length)
    (ℓ := w₀.length) (fun j => by simp only [Nat.add_mul, Nat.one_mul]; omega) hℓ
    (J₀ := J₀) (J₁ := J₁) (wL := wL) (f := f) (wR := wR) hin
    (fun j hj hs hs' => h0 (key j wL s₀ s₁ hj hs hs'))
    (fun j hj hs hs' => hF (key j f s₁ s₂ hj hs hs'))
    (fun j hj hs hs' => h1 (key j wR s₂ s₃ hj hs hs'))
  omega

end Count

end GapMid

end BurnsideOdd
