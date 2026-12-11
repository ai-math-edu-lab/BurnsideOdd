import BurnsideOdd.Tau11.LayoutBlock_seam
import BurnsideOdd.Tau11.LayoutProtected_main

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLB3

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry CLPREP CLPROT

theorem rightTrace_of_rtc {m n τ K : ℕ} (T : TowerFull m n τ 0 (K : ℕ∞)) {a u Rr Rt : Wd m}
    (h : RTC (ctxR T) a u Rr Rt) : LossStageNs.RightTrace T K a u Rr Rt := by
  obtain ⟨D₁, D₂, D₃, E₁, E₂, E₃, K', s', t1, t2, hK, hs, hp⟩ := h
  rw [ctxR_Tri] at t1 t2
  rw [ctxR_inv, TowerGlue.winv_linv] at hs hp
  rw [ctxR_n] at hp
  exact ⟨D₁, D₂, D₃, E₁, E₂, E₃, K', s', t1, t2, hK, hs, hp⟩

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

def B3TraceU (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (P wd S a v W₁ W₂ W₃ W₄ : Wd m) :
    Prop :=
  ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ →
    LossStageNs.RightTrace s.val (k+1+1) a wd S g.right

theorem b3Trace11_of_U {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w}
    {P wd S a v W₁ W₂ W₃ W₄ : Wd m} (h : B3TraceU w g P wd S a v W₁ W₂ W₃ W₄) :
    B3Trace11 w g P wd S a v W₁ W₂ W₃ W₄ :=
  fun _ hb _ => h hb

def RemBound (a wd W₄ : Wd m) : Prop :=
  W₄ ≠ [] → n * a.length < wd.length + 22 * a.length

theorem tracedSlotX (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (hT : w.prepared → SeamET s.val w.left w.side w.right g.X g.left g.middle g.right)
    (tight : Tight s.val w.V) (prep : w.prepared) :
    ∃ (P wd S a v W₁ W₂ W₃ W₄ : Wd m), Slot w g P wd S a v W₁ W₂ W₃ W₄ ∧
      B3TraceU w g P wd S a v W₁ W₂ W₃ W₄ ∧ RemBound (n := n) a wd W₄ := by
  have hC : (ctxR s.val).Axioms := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, B₀, P, x, t, wd, S, y, u, a, v, Y, Q, hS, htT⟩ := hT prep
  have hS' := hS
  obtain ⟨-, -, -, -, -, -, -, -, tg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hS'
  obtain ⟨W₁, W₂, W₃, W₄, sl, sh, tr, bd⟩ := shape_of_typeT hC tg htT
  refine ⟨P, wd, S, a, v, W₁, W₂, W₃, W₄,
    ⟨⟨g.win, tight, prep, ⟨A₀, B₀, x, t, y, u, Y, Q, hS⟩, sl⟩, sh⟩,
    fun hb => rightTrace_of_rtc s.val (tr hb), fun h4 => ?_⟩
  have := bd h4
  rw [ctxR_n, ctxR_τ] at this
  omega

end BurnsideOdd.CLB3
