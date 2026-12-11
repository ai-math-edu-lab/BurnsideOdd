import BurnsideOdd.Tau11.LayoutClip_charge
import BurnsideOdd.Tau11.LayoutPrepared_strong2

namespace BurnsideOdd.LayoutClip
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts LayoutOrdinary

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

def ChargeL (c : LayoutCuts.Seam g A B) : Prop :=
  (g.raw < w.q ∧ w.q < rawCut g c.l) →
    (Sp12D.inside (markStart w) w.mark.length 10 (max g.raw w.q) (rawCut g c.l)).card = 2 →
    ¬ CLPREP.LE w

def ChargeR (c : LayoutCuts.Seam g A B) : Prop :=
  (rawCut g c.e < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd) →
    (Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd)).card = 2 →
    ¬ CLPREP.RE w ∧ ¬ (rawCut g c.e ≤ markStart w 10 ∧
      markStart w 10 + w.mark.length ≤ min (w.q+11*w.V.length) g.rawEnd)

theorem from_placement'' (o : CLPREP.OrdinaryPlacement'' w g A B) :
    ∃ c : LayoutCuts.Seam g A B, Placed c ∧ ChargeL c ∧ ChargeR c := by
  obtain ⟨P,x,t,u,S,y,r,b,v,Y,Q,D₁,D₂,D₃,P₀,E₁,E₂,E₃,seam,below,two,mid,f1,f2,el,er,j,
    a1,a2,a3,a4,a5,a6,a7,a8,aBase,aMid,a11,a12⟩ := o
  let c : LayoutCuts.Seam g A B := ⟨P,x,t,u,S,y,r,b,v,Y,Q,D₁,D₂,D₃,P₀,E₁,E₂,E₃,seam,below,two,mid⟩
  have pos : Placed c := by
    simp only [Placed, LayoutOrdinary.PosAt, LayoutCuts.Seam.l, LayoutCuts.Seam.armL, List.length_append,
      LayoutCuts.Seam.d, LayoutCuts.Seam.p, LayoutCuts.Seam.e, LayoutCuts.Seam.sideL, LayoutCuts.Seam.sideR,
      LayoutCuts.Seam.center, c, rawCut, markStart]
    simp only [List.length_append] at f1 f2 el er a1 a2 a4 a6 a7 a8 aBase aMid a11 a12
    exact ⟨f1, f2, el.1, er.1, j, ⟨a1,a2,a3,a4,a7,a8,aBase,aMid,a11,a12⟩, a5, a6⟩
  refine ⟨c, pos, ?_, ?_⟩
  · simp only [ChargeL, LayoutCuts.Seam.l, LayoutCuts.Seam.armL, List.length_append, c, rawCut,
      markStart]
    simp only [List.length_append] at el
    exact el.2
  · simp only [ChargeR, LayoutCuts.Seam.l, LayoutCuts.Seam.armL, List.length_append,
      LayoutCuts.Seam.d, LayoutCuts.Seam.p, LayoutCuts.Seam.e, LayoutCuts.Seam.sideL, LayoutCuts.Seam.sideR,
      LayoutCuts.Seam.center, c, rawCut, markStart]
    simp only [List.length_append] at er
    exact er.2

theorem clipL'' (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c) (chL : ChargeL c) {j : ℕ} (pa : PosAt c j)
    (hend : markStart w (j+4) + w.mark.length ≤ g.rawEnd)
    (f : FactorTurn s A c.P c.x c.b) {P u S D : Wd m}
    (on : Turned s.val (tieCR s.val) g.X P u S) (len : P.length+u.length+D.length = g.pp)
    (flank : ¬ w.q < g.s₀) :
    ClipRest s g.X f.W (commonL c) P :=
  clipL0 odd floor tight c pl pa hend f on len flank
    (fun h le => chL (pl.1.resolve_left flank) h le)

theorem clipR'' (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c) (chR : ChargeR c) {j : ℕ} (pa : PosAt c j)
    (hraw : g.raw ≤ markStart w j)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {P u S : Wd m} (on : Turned s.val (tieCR s.val) g.X P u S) (hqq : g.qq ≤ P.length)
    (flank : ¬ g.s₃ < w.q + 11*w.V.length) :
    ClipRest s (inverseWord s g.X) f.W (commonR c) (inverseWord s S) :=
  clipR0 odd floor tight c pl pa hraw f on hqq flank
    (fun h => chR (pl.2.1.resolve_left flank) h)

end BurnsideOdd.LayoutClip
