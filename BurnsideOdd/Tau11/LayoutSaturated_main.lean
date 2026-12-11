import BurnsideOdd.Tau11.LayoutSaturated_lit
import BurnsideOdd.Tau11.LayoutSaturated_cen
import BurnsideOdd.Tau11.LayoutProtected_recutPA
import BurnsideOdd.Tau11.LayoutKernel_lit
import BurnsideOdd.Tau11.LayoutPrepared_threemarks
import BurnsideOdd.Tau11.LayoutProtected_main
import BurnsideOdd.Tau11.LayoutKernel_joint
import BurnsideOdd.Tau11.LayoutKernel_final
import BurnsideOdd.Tau11.LayoutBlock_main
import BurnsideOdd.Tau11.LayoutProtected_final

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLSAT2

open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry CLPREP CLPROT CLK7 CLB3

section Defs
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

def HighLiteral (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (P wd S a v W₁ W₂ W₃ W₄ : Wd m) :
    Prop :=
  ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
    g.middle = W₁ ++ W₂ ++ W₃ → W₄ = [] → ComplHigh (ctxR s.val) a wd v →
    CLPROT.CenMark w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) →
    g.X = P ++ v ++ S

end Defs

section Main
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem lap_lt {P S v L D₁ D₂ D₃ v' E₁ E₂ E₃ R wd a : Wd m}
    (ty : (ctxR s.val).Type2 P S v L D₁ D₂ D₃ v' E₁ E₂ E₃ R) (hc : (ctxR s.val).IsCompl a wd v) :
    wd.length < n * a.length := by
  obtain ⟨w', h1, h2⟩ := hc
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  have lv := congrArg List.length ty.hv
  have ne := List.length_pos_of_ne_nil ty.hne
  rw [ctxR_n] at l1
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, winv_length] at l1 l2 lv
  omega

theorem lap_ge {wd a v : Wd m} (hc : ComplHigh (ctxR s.val) a wd v) : n * a.length ≤ wd.length := by
  have l1 := congrArg List.length hc.1
  rw [ctxR_n] at l1
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul] at l1
  omega

theorem satType2R_of (odd : n % 2 = 1) (floor : 413 ≤ n) {w : AssemblyGeometry.Window s}
    {g : AssemblyGeometry.ProductCuts w} {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two0 : natArms w g W₁ W₂ W₃ W₄ = 2)
    (high : HighLiteral w g P wd S a v W₁ W₂ W₃ W₄) :
    SatType2R (strongSat'' m n) w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro D₁ D₂ E₁ E₂ ty hM h4 sat
  have per := CLPROT.recutPerArm_of odd floor w g slot two0
    (fun D₁ D₂ E₁ E₂ ty hM h4 sat => by subst h4; exact cenMark_of_sat odd floor slot ty hM sat)
  subst h4
  obtain ⟨A₀, B₀, x, t₀, y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hZ, tg, -⟩ := seam
  rcases tg.compl with hc | hc
  · exact Or.inl (ordinary_of_sat odd floor slot ty hM sat per (lap_lt ty hc))
  · exfalso
    have hX := high D₁ D₂ E₁ E₂ ty hM rfl hc (cenMark_of_sat odd floor slot ty hM sat)
    have hge := lap_ge hc
    obtain ⟨-, N, hN⟩ := hc
    exact literal_false odd floor slot hX ⟨a, tg.root, ⟨N, hN.isInfix⟩⟩ two0
      (fun a2 => CLPROT.literalArmProtect_of (w := w) (g := g) odd floor slot
        (CLK7.anchZeroLit11_of odd floor w g slot) hX hge two0 a2)

end Main

def HighLiteralLeaf (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 11 (k+1+1)) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m), Slot w g P wd S a v W₁ W₂ W₃ W₄ → ¬ w.passing →
    B3TraceU w g P wd S a v W₁ W₂ W₃ W₄ → HighLiteral w g P wd S a v W₁ W₂ W₃ W₄

end BurnsideOdd.CLSAT2
