import BurnsideOdd.TwoPowY
import BurnsideOdd.TwoPowB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TwoPowY

open RankCtx L510 S71 S71b S71c Blk Inert Loc4 TwoPow

variable {α : Type*}

def ResTH (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (A A' : List α) (a₀ x e₁ f₁ : ℕ) : Prop :=
  ∀ kind seq σ, (TState.ofWord C θ A).Cand C lam m kind seq σ → seq[0]? = some a₀ →
    ∀ ut v, seq.getLast? = some ut → ut ∈ σ → OccAt C θ A ut v → ut ≤ x →
      e₁ < ut + v.length → ¬ Dying.InertAt C lam m (seq.length - 1) v →
      ∀ q, succOf ut (TState.ofWord C θ A').labels = some q → x < q → q < f₁ →
      ∀ z B, (TState.ofWord C θ A').Side C σ ut z B →
        Cmp kind (2 * z.length) (lam (m (seq.length - 1)) * B) →
        NearT kind (2 * z.length) (lam (m (seq.length - 1)) * B) (8 * (C.S * B)) →
        HatSep C ((TState.ofWord C θ A').run C (σ.erase ut)) ut q

theorem resT_of_resTH {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {A A' : List α}
    {a₀ x e₁ f₁ : ℕ} (hC : C.Axioms) (H : C.WordHyp θ A) (H' : C.WordHyp θ A')
    (hres : ResTH C θ lam m A A' a₀ x e₁ f₁) : ResT C θ lam m A A' a₀ x e₁ f₁ := by
  intro kind seq σ hc h0 ut v hlast hσ hov h1 h2 hni q hq hxq hqf z B hz hcmp hnear
  have hsep := hres kind seq σ hc h0 ut v hlast hσ hov h1 h2 hni q hq hxq hqf z B hz hcmp hnear
  have hS1 := H'.S_pos
  have hSle := H'.S_le
  have hτS := H'.τ_le
  have hs := TState.ofWord_invG hC H'
  have hnd := TState.ofWord_nodup hC H'
  have hBd := TState.ofWord_bounded hC H'
  have hsort := TState.ofWord_sorted hC H
  have hsort' := TState.ofWord_sorted hC H'
  have hseqs : seq.Pairwise (· < ·) := hsort.sublist hc.common.consecutive.sublist
  have hlt : ut < q := ofWord_succOf_lt _ hsort' hq
  have hqσ : q ∉ σ := fun hmq => by
    have := le_of_getLast hseqs hlast (hc.common.sub q hmq)
    omega
  have hσq : (q :: σ).Nodup := List.nodup_cons.mpr ⟨hqσ, hc.common.nodup⟩
  have hutl : ut ∈ (TState.ofWord C θ A').labels := succOf_mem_self _ hq
  obtain ⟨P, x', k, y, S, b, ho⟩ := TState.occ_exists hs hutl
  have hμ := hBd ut hutl P x' k y S b ho
  obtain ⟨z', B', hz'⟩ := TState.side_exists hC hS1 hSle hτS hs hnd hBd hutl hσq
  obtain ⟨e1, e2⟩ := side_succ_eq hC hS1 hSle hτS _ hs hnd hq hc.common.nodup hσ hqσ ho hμ
    hsep hz hz'
  rw [e1, e2] at hz'
  exact ⟨z, B, hz', hcmp⟩

section DefH

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

open Ind GapMid L718 RunCls Dying

def TwoPowHatL (d : ℕ) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m)
    (s₀ s₃ pp qq : ℕ) (S₀ S₁ P u S : Wd m) (x : ℕ),
    Tight T V → A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) →
    FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr τ N L₁ R₁ X L₀ Mm R₀ →
    WinLow.Stretch T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁ →
    pp ≤ x → x < pp + (V.rotate kr).length →
    x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ qq →
    q0 T dec A'' E B'' L₁ ≤ s₀ + S₀.length + (x - pp) →
    s₀ + S₀.length + (x - pp) + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤
      q0 T dec A'' E B'' L₁ + N * V.length →
    Turned T (RankR.tieCR T) X P u S → P.length + u.length ≤ x →
    x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ L₀.length →
    L₀.length < x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length →
    X = X.take x ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 ++
      X.drop (x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) →
    (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → x < b →
      b + v.length < x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length → False) →
    ResTH (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq X A P.length x
      (x + (V.rotate kr).length) (x + (4 * (V.rotate kr).length + (w0 a₀ a₁ τ).length))

end DefH

end TwoPowY

end BurnsideOdd
