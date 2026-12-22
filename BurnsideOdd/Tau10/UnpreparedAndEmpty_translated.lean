import BurnsideOdd.Tau10.UnpreparedAndEmpty_regrid
import BurnsideOdd.Tau10.RowConstruction_jointcaps

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

noncomputable def translatedWindow (tight : Tight s.val w.V) {u v : Wd m} {h : ℕ}
    (rot : R78Data s.val w.V u v [] h 10) : WindowBranches.Window s :=
  ⟨w.A,w.B,w.left,w.side,w.right,w.V,u,v,[],w.L,w.R,h,10,
   ⟨w.pre.1,w.pre.2.1,rot,w.pre.2.2.2⟩,Or.inr tight⟩

theorem translatedWin (floor : 377 ≤ n) (g : ProductCuts w) {u v : Wd m} {h : ℕ}
    (rot : R78Data s.val w.V u v [] h 10) :
    ProdWinE s.val w.A w.B w.left w.side w.right w.V u v [] w.L w.R
      h 10 g.X g.left g.middle g.right g.s₀ g.s₃ g.pp g.qq g.sL g.sR := by
  obtain ⟨⟨pre,prod,pref,⟨fw,st,ri,l,r,rf,lf,_⟩,seam⟩,edit⟩ := g.win
  refine ⟨⟨⟨pre.1,pre.2.1,rot,pre.2.2.2⟩,prod,pref,
    ⟨⟨fw.1,fw.2.1,rot,fw.2.2.2⟩,st,ri,l,r,rf,lf,?_⟩,seam⟩,edit⟩
  let d := w.V.length
  let j := h%d
  have dj : j<d := Nat.mod_lt _ w.pre.2.1.1.length_pos
  have ml : (w0 u v 10).length=d := by
    have := congrArg List.length rot.2.2.2.1
    simpa only [List.length_rotate,List.append_nil] using this.symm
  change g.s₀ ≤ w.q+2*d at l
  change w.q+10*d ≤ g.s₃+2*d at r
  change ∃ x y : ℕ, x≤y ∧ y≤9 ∧ 9≤y-x+3 ∧ ∀ i, x ≤ i → i<y →
    g.s₀≤w.q+j+i*d ∧ w.q+j+i*d+(w0 u v 10).length≤g.s₃
  rw [ml]
  by_cases near : g.s₀ ≤ w.q+j+d
  · refine ⟨1,7,by decide,by decide,by decide,fun i lo hi => ?_⟩
    have := Nat.mul_le_mul_right d (show i≤6 by omega)
    have := Nat.mul_le_mul_right d lo
    omega
  have far : w.q+j+8*d ≤ g.s₃ := by
    by_contra! bad
    have lF := lf (by change w.q<g.s₀; omega)
    have rF := rf (by change g.s₃≤w.q+10*d; omega)
    have stle : g.s₀ ≤ stop w := by unfold stop; dsimp only [d] at l; omega
    exact Sp12D.twoEnd_contra s.val (by decide) floor w.pre.2.1 rot (N:=10)
      (by decide) (RowConstruction.window_segment w).1 (RowConstruction.window_segment w).2
      (x:=g.s₀) (y:=g.s₃) (by change w.q+j+(w0 u v 10).length≤g.s₀; omega)
      stle lF bad.le rF
  refine ⟨2,8,by decide,by decide,by decide,fun i lo hi => ?_⟩
  have := Nat.mul_le_mul_right d (show i≤7 by omega)
  have := Nat.mul_le_mul_right d lo
  omega

noncomputable def translatedLayout (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (a : Layout w) {u v : Wd m} {h : ℕ} (rot : R78Data s.val w.V u v [] h 10) :
    Layout (translatedWindow (w:=w) tight rot) := by
  let g : ProductCuts (translatedWindow (w:=w) tight rot) :=
    ⟨a.cuts.X,a.cuts.left,a.cuts.middle,a.cuts.right,a.cuts.s₀,a.cuts.s₃,a.cuts.pp,a.cuts.qq,
      a.cuts.sL,a.cuts.sR,translatedWin floor a.cuts rot,a.cuts.guards⟩
  let o : Operands (translatedWindow (w:=w) tight rot) :=
    ⟨a.ops.A,a.ops.B,a.ops.fixedA,a.ops.fixedB,a.ops.selector⟩
  let e : EditHistory g := ⟨a.edits.initial,a.edits.block,a.edits.gap,a.edits.bound,
    a.edits.ok,a.edits.facingTurn,a.edits.result,a.edits.beginning,a.edits.before,a.edits.afterGap,
    a.edits.ending,a.edits.leftLanding,a.edits.rightLanding⟩
  exact ⟨g,o,e,a.p,a.spell,a.sharedL,a.sharedR,a.copy,a.endSide⟩

theorem translated_prepared (floor : 377 ≤ n) (tight : Tight s.val w.V)
    {a : Layout w} {u v : Wd m} {h : ℕ} (rot : R78Data s.val w.V u v [] h 10)
    (sp : PreparedSpelling a.cuts a.ops a.p true) :
    let a' := translatedLayout floor tight a rot
    PreparedSpelling a'.cuts a'.ops a'.p true := by
  obtain ⟨p,alt⟩ := sp
  exact ⟨⟨p.P,p.x,p.t,p.u,p.S,p.y,p.z,p.a,p.v,p.Y,p.core,p.seam,p.deep,p.phase⟩,alt⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
