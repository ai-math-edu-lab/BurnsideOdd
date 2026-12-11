import BurnsideOdd.Tau11.LayoutSaturated_main
import BurnsideOdd.Tau11.LossStage

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLSAT2

open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S71d S47h Sp12D Sp12E AssemblyGeometry CLPREP CLPROT

theorem literal_of_tower {m n τ K : ℕ} (T : TowerFull m n τ 0 (K : ℕ∞)) (hn : 1 ≤ n)
    {a c P wd S v Y X : Wd m} (tg : TurnG (ctxR T) Y X P wd S a v)
    (hc : ComplHigh (ctxR T) a wd v) (hcr : c ∈ (ctxR T).Root)
    (hit : GapMid.pw c τ <:+: v) : X = P ++ v ++ S := by
  have h3 := setData_ih3 hn T (D0 T) (relSpec0 T)
  have old : P ++ wd ++ S ∈ (setData T (D0 T)).Can K := by
    rw [setData_Can_of_le T (D0 T) le_rfl, ← ctxR_Can T, ← tg.hA]; exact tg.can
  obtain ⟨N, hN⟩ := hc.prefix
  have rel : (List.replicate n c).flatten ∈ (setData T (D0 T)).Rel (K+1) := by
    rw [setData_rel_succ]; exact (mem_root T).mp hcr
  have ex := LossStageNs.literal_excess (setData T (D0 T)) (i := K) le_rfl h3 old hN hc.1 rel hit
  rw [tg.hB, ctxR_can T, ← setData_can_of_le T (D0 T) le_rfl]
  exact ex

section Main
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

set_option maxHeartbeats 1600000 in
theorem highLiteral_of (odd : n % 2 = 1) (floor : 413 ≤ n) {w : AssemblyGeometry.Window s}
    {g : AssemblyGeometry.ProductCuts w} {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) : HighLiteral w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro D₁ D₂ E₁ E₂ ty hM h4 hc cen
  subst h4
  obtain ⟨c, hcMid, h1, h2, h3⟩ := cen
  have tight : Tight s.val w.V := slot.1.2.1
  have hdec := (dslot_recut floor slot ty hM).1
  obtain ⟨A₀, B₀, x, t₀, y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hZ, tg, -⟩ := seam
  let d := pwin w g tight
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have ds : d.start c = w.q + w.kr % w.V.length + c * w.V.length := rfl
  have dc : d.c = g.s₀ + g.sL.length := rfl
  have db : d.b = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  have dev : d.ev = w.q + 11 * w.V.length := rfl
  have dw : d.w = w.mark := rfl
  have pq := d.stretch.1.2.2.1
  have dpp0 : d.pp = g.pp := rfl
  have dqq0 : d.qq = g.qq := rfl
  rw [dpp0, dqq0] at pq
  simp only [c1D, c2D, cutAt, mPos, CLPROT.zf] at h1 h2 h3
  have wpos : 0 < w.mark.length := by
    have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have len := pat.t_le
    have pos := (ax.root_primitive _ pat.root).length_pos
    change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
    omega
  have fits : d.start c + (Pat d.Y d.w 0).length ≤ d.ev := by
    rw [GapMid.pat_zero, ds, dev, dw]; exact h3
  have sp := d.pat_spell floor fits
  rw [GapMid.pat_zero] at sp
  have lo' : d.c ≤ d.start c := by rw [dc, ds]; omega
  have hi' : d.start c + d.w.length ≤ d.b := by rw [ds, db, dw]; omega
  have al := (d.align lo' hi').symm.trans sp
  have dX : d.X = g.X := rfl
  rw [dpp0, dX, dc, ds, dw] at al
  have sg : S71d.seg g.X ((recutL g D₁ W₁).length + (recut1 D₁ D₂ W₁).length)
      ((recutL g D₁ W₁).length + (recut1 D₁ D₂ W₁).length + (recut2 D₁ D₂ E₁ W₁ W₂ W₃).length) =
      recut2 D₁ D₂ E₁ W₁ W₂ W₃ := by
    have := GapMid.seg_eq (show g.X = (recutL g D₁ W₁ ++ recut1 D₁ D₂ W₁) ++ recut2 D₁ D₂ E₁ W₁ W₂ W₃ ++
        (recut3 E₁ E₂ W₃ ++ [] ++ recutR g E₁ E₂ W₃) by rw [hdec]; simp only [List.append_assoc])
    simpa only [List.length_append] using this
  have markIn : w.mark <:+: recut2 D₁ D₂ E₁ W₁ W₂ W₃ := by
    rw [← al, ← sg]
    apply S71d.seg_sub <;> omega
  have recIn : recut2 D₁ D₂ E₁ W₁ W₂ W₃ <:+: v := by
    obtain ⟨u1, hu1⟩ := P719.dQ_suffix W₁ D₁ D₂
    obtain ⟨v1, hv1⟩ := P719.lcp_prefix_right W₃ E₁
    refine ⟨u1, v1, ?_⟩
    rw [ty.hv]
    conv_rhs => rw [← hu1, ← hv1]
    simp only [recut2, List.append_assoc]
  have data := w.pre.2.2.1
  have pin : GapMid.pw (w.a₀ ++ w.a₁) 11 <:+: w.mark := pw_infix_of_le (w.a₀ ++ w.a₁) data.2.2.1 w.a₀
  exact literal_of_tower s.val (by omega) tg hc data.1 (pin.trans (markIn.trans recIn))

end Main

theorem highLiteralLeaf_of {m n : ℕ} (odd : n % 2 = 1) (floor : 413 ≤ n) : HighLiteralLeaf m n :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ slot _ _ => highLiteral_of odd floor slot

end BurnsideOdd.CLSAT2
